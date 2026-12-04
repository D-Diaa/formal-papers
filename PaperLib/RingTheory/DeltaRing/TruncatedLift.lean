module

public import PaperLib.RingTheory.DeltaRing.PDerivation

/-!
# Truncated Frobenius Lifts Modulo `p^2` and Ramification Obstructions

In mixed-characteristic commutative algebra and prismatic cohomology, a `δ`-ring structure on a
`p`-torsion-free ring `R` requires a global Frobenius lift `R →+* R`, whereas lifting Frobenius
merely modulo `p^2` (`R →+* R ⧸ (p^2)`) corresponds to a relative Joyal–Buium `p`-derivation
into `R ⧸ (p)`. This file develops the theory of truncated Frobenius lifts modulo `p^2`, their
equivalence with `p`-derivations modulo `p` over `p`-torsion-free rings, and the universal
ramification obstruction showing that no ring containing a `p`-ramified uniformizer `π^e`
(`e ≥ 2`) admits a Frobenius lift modulo `p^2`, a `p`-derivation modulo `p`, or a `δ`-ring
structure.

## Main declarations

* `DeltaRing.q₂₁`, `DeltaRing.q₂₁_def`, `DeltaRing.q₂₁_mk`, `DeltaRing.q₂₁_comp_mk`,
  `DeltaRing.q₂₁_surjective`: canonical quotient projection `R ⧸ (p^2) →+* R ⧸ (p)`.
* `DeltaRing.mulP`, `DeltaRing.mulP_mk`, `DeltaRing.mulP_mul_mulP`, `DeltaRing.q₂₁_mulP`,
  `DeltaRing.mul_mulP`, `DeltaRing.mulP_mul`, `DeltaRing.q₂₁_eq_zero_iff_exists_mulP`,
  `DeltaRing.mulP_injective_of_isSMulRegular`: multiplication-by-`p` additive map
  `R ⧸ (p) →+ R ⧸ (p^2)` and its square-zero module properties.
* `DeltaRing.IsFrobeniusLiftModSq`, `DeltaRing.isFrobeniusLiftModSq_def`,
  `DeltaRing.isFrobeniusLiftModSq_iff_sub_mem_span_p`,
  `DeltaRing.isFrobeniusLiftModSq_iff_exists_mulP`, `DeltaRing.frobeniusLiftModSq`,
  `DeltaRing.isFrobeniusLiftModSq_frobeniusLiftModSq`: predicate for truncated Frobenius lifts
  `R →+* R ⧸ (p^2)` and canonical realization from any `DeltaRing p R`.
* `PDerivation.toFrobeniusLiftModSq`, `PDerivation.isFrobeniusLiftModSq_toFrobeniusLiftModSq`,
  `PDerivation.ofFrobeniusLiftModSq`, `DeltaRing.equivPDerivationModP`:
  correspondence and `p`-torsion-free bijection between truncated Frobenius lifts modulo `p^2`
  and `PDerivation p (Ideal.Quotient.mk (Ideal.span {(p : R)}))`.
* `DeltaRing.sq_dvd_natCast_of_isFrobeniusLiftModSq_of_mem`,
  `DeltaRing.sq_dvd_natCast_of_isFrobeniusLiftModSq`,
  `DeltaRing.sq_dvd_natCast_of_isFrobeniusLiftModSq_of_associated`,
  `DeltaRing.isUnit_natCast_of_isFrobeniusLiftModSq`,
  `DeltaRing.isUnit_natCast_of_pDerivation_modP_of_ramified`,
  `DeltaRing.subsingleton_of_pDerivation_modP_of_ramified`,
  `DeltaRing.isUnit_natCast_of_deltaRing_of_ramified`,
  `DeltaRing.subsingleton_of_deltaRing_of_ramified`,
  `DeltaRing.not_isFrobeniusLiftModSq_of_ramified`,
  `DeltaRing.isEmpty_frobLiftModSq_of_ramified`,
  `DeltaRing.isEmpty_pDerivation_modP_of_ramified`,
  `DeltaRing.isEmpty_deltaRing_of_ramified`,
  `DeltaRing.isEmpty_frobLiftModSq_of_dvr_ramified`,
  `DeltaRing.isEmpty_pDerivation_modP_of_dvr_ramified`,
  `DeltaRing.isEmpty_deltaRing_of_dvr_ramified`: universal ramification obstruction theorem,
  torsion-free-free `p`-derivation/completeness corollaries, and discrete valuation ring
  specializations.
* `DeltaRing.exists_isFrobeniusLiftModSq_int`,
  `DeltaRing.exists_not_isFrobeniusLiftModSq_polynomial`,
  `DeltaRing.isEmpty_frobLiftModSq_adjoinRoot_X_sq_sub_p`,
  `DeltaRing.isEmpty_pDerivation_modP_adjoinRoot_X_sq_sub_p`,
  `DeltaRing.isEmpty_deltaRing_adjoinRoot_X_sq_sub_p`: nontrivial positive witness on `ℤ`,
  non-tautology witness on `ℤ[X]`, and nontrivial ramified negative witness on `ℤ[√p]`.
-/

@[expose] public section

namespace DeltaRing

section QuotientAndMulP

/-- Canonical reduction homomorphism `R ⧸ (p^2) →+* R ⧸ (p)`. -/
def q₂₁ (p : ℕ) (R : Type*) [CommRing R] :
    R ⧸ Ideal.span {(p : R) ^ 2} →+* R ⧸ Ideal.span {(p : R)} :=
  Ideal.Quotient.factor
    (Ideal.span_singleton_le_span_singleton.mpr (dvd_pow_self (p : R) (by decide : 2 ≠ 0)))

/-- Function-level characterization of `DeltaRing.q₂₁`. -/
theorem q₂₁_def (p : ℕ) (R : Type*) [CommRing R] :
    ⇑(q₂₁ p R) =
      Ideal.Quotient.factor
        (Ideal.span_singleton_le_span_singleton.mpr (dvd_pow_self (p : R) (by decide : 2 ≠ 0))) :=
  rfl

/-- Reduction of a residue class modulo `p^2` along `DeltaRing.q₂₁`. -/
@[simp, grind =]
theorem q₂₁_mk (p : ℕ) (R : Type*) [CommRing R] (x : R) :
    q₂₁ p R (Ideal.Quotient.mk (Ideal.span {(p : R) ^ 2}) x) =
      Ideal.Quotient.mk (Ideal.span {(p : R)}) x := rfl

/-- Composing the quotient map modulo `p^2` with `DeltaRing.q₂₁` yields the quotient map
modulo `p`. -/
@[simp]
theorem q₂₁_comp_mk (p : ℕ) (R : Type*) [CommRing R] :
    (q₂₁ p R).comp (Ideal.Quotient.mk (Ideal.span {(p : R) ^ 2})) =
      Ideal.Quotient.mk (Ideal.span {(p : R)}) := by
  ext x
  exact q₂₁_mk p R x

/-- The canonical projection `DeltaRing.q₂₁ p R` is surjective. -/
theorem q₂₁_surjective (p : ℕ) (R : Type*) [CommRing R] : Function.Surjective (q₂₁ p R) :=
  Ideal.Quotient.factor_surjective
    (Ideal.span_singleton_le_span_singleton.mpr (dvd_pow_self (p : R) (by decide : 2 ≠ 0)))

/-- Multiplication-by-`p` additive homomorphism `R ⧸ (p) →+ R ⧸ (p^2)` lifting `x ↦ p * x`
modulo `p^2`. -/
def mulP (p : ℕ) (R : Type*) [CommRing R] :
    R ⧸ Ideal.span {(p : R)} →+ R ⧸ Ideal.span {(p : R) ^ 2} :=
  QuotientAddGroup.lift (Ideal.span {(p : R)}).toAddSubgroup
    { toFun := fun x ↦ Ideal.Quotient.mk (Ideal.span {(p : R) ^ 2}) ((p : R) * x)
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [mul_add] }
    fun x hx ↦ by
      rw [Submodule.mem_toAddSubgroup, Ideal.mem_span_singleton] at hx
      rcases hx with ⟨r, rfl⟩
      change Ideal.Quotient.mk (Ideal.span {(p : R) ^ 2}) ((p : R) * ((p : R) * r)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨r, by ring⟩

/-- Evaluation of `DeltaRing.mulP` on a residue class modulo `p`. -/
@[simp, grind =]
theorem mulP_mk (p : ℕ) (R : Type*) [CommRing R] (x : R) :
    mulP p R (Ideal.Quotient.mk (Ideal.span {(p : R)}) x) =
      Ideal.Quotient.mk (Ideal.span {(p : R) ^ 2}) ((p : R) * x) := rfl

/-- The image of `DeltaRing.mulP` is a square-zero ideal in `R ⧸ (p^2)`. -/
@[simp, grind =]
theorem mulP_mul_mulP (p : ℕ) (R : Type*) [CommRing R]
    (a b : R ⧸ Ideal.span {(p : R)}) :
    mulP p R a * mulP p R b = 0 := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [mulP_mk, mulP_mk, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact ⟨x * y, by ring⟩

/-- Composing `DeltaRing.mulP` with the projection `DeltaRing.q₂₁` vanishes identically. -/
@[simp, grind =]
theorem q₂₁_mulP (p : ℕ) (R : Type*) [CommRing R] (a : R ⧸ Ideal.span {(p : R)}) :
    q₂₁ p R (mulP p R a) = 0 := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [mulP_mk, q₂₁_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact ⟨x, rfl⟩

/-- Left `R`-action compatibility between multiplication in `R ⧸ (p^2)` and `DeltaRing.mulP`. -/
@[simp, grind =]
theorem mul_mulP (p : ℕ) (R : Type*) [CommRing R] (x : R)
    (a : R ⧸ Ideal.span {(p : R)}) :
    Ideal.Quotient.mk (Ideal.span {(p : R) ^ 2}) x * mulP p R a =
      mulP p R (Ideal.Quotient.mk (Ideal.span {(p : R)}) x * a) := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [mulP_mk, ← map_mul, ← map_mul, mulP_mk,
    show x * ((p : R) * y) = (p : R) * (x * y) by ring]

/-- Right `R`-action compatibility between multiplication in `R ⧸ (p^2)` and `DeltaRing.mulP`. -/
@[simp, grind =]
theorem mulP_mul (p : ℕ) (R : Type*) [CommRing R] (a : R ⧸ Ideal.span {(p : R)})
    (x : R) :
    mulP p R a * Ideal.Quotient.mk (Ideal.span {(p : R) ^ 2}) x =
      mulP p R (a * Ideal.Quotient.mk (Ideal.span {(p : R)}) x) := by
  rw [mul_comm, mul_mulP, mul_comm]

/-- The kernel of `DeltaRing.q₂₁ p R` equals the image of `DeltaRing.mulP p R`. -/
theorem q₂₁_eq_zero_iff_exists_mulP {p : ℕ} {R : Type*} [CommRing R]
    {y : R ⧸ Ideal.span {(p : R) ^ 2}} :
    q₂₁ p R y = 0 ↔ ∃ d : R ⧸ Ideal.span {(p : R)}, y = mulP p R d := by
  constructor
  · intro hy
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [q₂₁_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hy
    rcases hy with ⟨s, rfl⟩
    exact ⟨Ideal.Quotient.mk (Ideal.span {(p : R)}) s, (mulP_mk p R s).symm⟩
  · rintro ⟨d, rfl⟩
    exact q₂₁_mulP p R d

/-- When `(p : R)` is scalar-regular on `R`, `DeltaRing.mulP p R` is injective. -/
theorem mulP_injective_of_isSMulRegular {p : ℕ} {R : Type*} [CommRing R]
    (hp : IsSMulRegular R (p : R)) : Function.Injective (mulP p R) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [mulP_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at ha
  rcases ha with ⟨r, hr⟩
  have hmul : (p : R) * x = (p : R) * ((p : R) * r) := by
    calc
      (p : R) * x = (p : R) ^ 2 * r := hr
      _ = (p : R) * ((p : R) * r) := by ring
  have hx : x = (p : R) * r := hp (by simpa only [smul_eq_mul] using hmul)
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact ⟨r, hx⟩

end QuotientAndMulP

section IsFrobeniusLiftModSq

/-- A ring homomorphism `φ : R →+* R ⧸ (p^2)` is a truncated Frobenius lift modulo `p^2` at `p`
if reducing `φ x` modulo `p` recovers `(x mod p)^p` for every `x : R`. -/
def IsFrobeniusLiftModSq (p : ℕ) {R : Type*} [CommRing R]
    (φ : R →+* R ⧸ Ideal.span {(p : R) ^ 2}) : Prop :=
  ∀ x : R, q₂₁ p R (φ x) = Ideal.Quotient.mk (Ideal.span {(p : R)}) x ^ p

/-- Definitional characterization of `DeltaRing.IsFrobeniusLiftModSq`. -/
theorem isFrobeniusLiftModSq_def {p : ℕ} {R : Type*} [CommRing R]
    (φ : R →+* R ⧸ Ideal.span {(p : R) ^ 2}) :
    IsFrobeniusLiftModSq p φ ↔
      ∀ x : R, q₂₁ p R (φ x) = Ideal.Quotient.mk (Ideal.span {(p : R)}) x ^ p := Iff.rfl

/-- Characterization of `DeltaRing.IsFrobeniusLiftModSq` by divisibility of `y - x ^ p` by `p`
for every representative `y` of `φ x`. -/
theorem isFrobeniusLiftModSq_iff_sub_mem_span_p {p : ℕ} {R : Type*} [CommRing R]
    {φ : R →+* R ⧸ Ideal.span {(p : R) ^ 2}} :
    IsFrobeniusLiftModSq p φ ↔
      ∀ x y : R, Ideal.Quotient.mk (Ideal.span {(p : R) ^ 2}) y = φ x →
        y - x ^ p ∈ Ideal.span {(p : R)} := by
  constructor
  · intro hφ x y hy
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, ← hφ x, ← hy, q₂₁_mk,
      sub_self]
  · intro h x
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (φ x)
    have hmem := h x y hy
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sub_eq_zero] at hmem
    rw [← hy, q₂₁_mk, hmem]

/-- Characterization of `DeltaRing.IsFrobeniusLiftModSq` via existence of a residue class
`d : R ⧸ (p)` satisfying `φ x = q₂ (x ^ p) + mulP p R d`. -/
theorem isFrobeniusLiftModSq_iff_exists_mulP {p : ℕ} {R : Type*} [CommRing R]
    {φ : R →+* R ⧸ Ideal.span {(p : R) ^ 2}} :
    IsFrobeniusLiftModSq p φ ↔
      ∀ x : R, ∃ d : R ⧸ Ideal.span {(p : R)},
        φ x = Ideal.Quotient.mk (Ideal.span {(p : R) ^ 2}) (x ^ p) + mulP p R d := by
  constructor
  · intro hφ x
    have hker : q₂₁ p R (φ x - Ideal.Quotient.mk (Ideal.span {(p : R) ^ 2}) (x ^ p)) = 0 := by
      rw [map_sub, q₂₁_mk, map_pow, hφ x, sub_self]
    obtain ⟨d, hd⟩ := q₂₁_eq_zero_iff_exists_mulP.mp hker
    exact ⟨d, eq_add_of_sub_eq' hd⟩
  · intro h x
    obtain ⟨d, hd⟩ := h x
    rw [hd, map_add, q₂₁_mk, map_pow, q₂₁_mulP, add_zero]

/-- The canonical truncated Frobenius lift `R →+* R ⧸ (p^2)` attached to any `DeltaRing p R`. -/
def frobeniusLiftModSq (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] [DeltaRing p R] :
    R →+* R ⧸ Ideal.span {(p : R) ^ 2} :=
  (Ideal.Quotient.mk (Ideal.span {(p : R) ^ 2})).comp (frobeniusLift p)

/-- Function-level characterization of `DeltaRing.frobeniusLiftModSq`. -/
theorem frobeniusLiftModSq_def (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] [DeltaRing p R] :
    frobeniusLiftModSq p R =
      (Ideal.Quotient.mk (Ideal.span {(p : R) ^ 2})).comp (frobeniusLift p) := rfl

/-- Pointwise evaluation of `DeltaRing.frobeniusLiftModSq`. -/
@[simp, grind =]
theorem frobeniusLiftModSq_apply {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [DeltaRing p R]
    (x : R) :
    frobeniusLiftModSq p R x =
      Ideal.Quotient.mk (Ideal.span {(p : R) ^ 2}) (frobeniusLift p x) := rfl

/-- Every `DeltaRing p R` produces a truncated Frobenius lift modulo `p^2`. -/
theorem isFrobeniusLiftModSq_frobeniusLiftModSq (p : ℕ) [Fact p.Prime] (R : Type*)
    [CommRing R] [DeltaRing p R] :
    IsFrobeniusLiftModSq p (frobeniusLiftModSq p R) := by
  intro x
  have hp0 : Ideal.Quotient.mk (Ideal.span {(p : R)}) (p : R) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  rw [frobeniusLiftModSq_apply, q₂₁_mk, frobeniusLift_apply, map_add, map_mul, hp0, zero_mul,
    add_zero, map_pow]

end IsFrobeniusLiftModSq

end DeltaRing

namespace PDerivation

section TruncatedLiftCorrespondence

/-- The truncated Frobenius lift `R →+* R ⧸ (p^2)` attached to a relative `p`-derivation
`D : PDerivation p (Ideal.Quotient.mk (Ideal.span {(p : R)}))`. -/
def toFrobeniusLiftModSq {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (D : PDerivation p (Ideal.Quotient.mk (Ideal.span {(p : R)}))) :
    R →+* R ⧸ Ideal.span {(p : R) ^ 2} where
  toFun x :=
    Ideal.Quotient.mk (Ideal.span {(p : R) ^ 2}) (x ^ p) + DeltaRing.mulP p R (D x)
  map_zero' := by
    rw [zero_pow (Fact.out : p.Prime).ne_zero, _root_.map_zero, D.map_zero, _root_.map_zero,
      add_zero]
  map_one' := by
    rw [one_pow, _root_.map_one, D.map_one, _root_.map_zero, add_zero]
  map_add' x y := by
    rw [DeltaRing.add_pow_eq_add_pow_add_p_mul_carry, _root_.map_add, _root_.map_add,
      ← DeltaRing.mulP_mk p R (DeltaRing.carry p x y),
      DeltaRing.map_carry p (Ideal.Quotient.mk (Ideal.span {(p : R)})), D.map_add, _root_.map_sub,
      _root_.map_add]
    ring
  map_mul' x y := by
    have hp0 : (p : R ⧸ Ideal.span {(p : R)}) = 0 := by
      rw [← _root_.map_natCast (Ideal.Quotient.mk (Ideal.span {(p : R)})),
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_singleton _)
    rw [mul_pow, _root_.map_mul, D.map_mul, hp0, zero_mul, zero_mul, add_zero, _root_.map_add,
      ← _root_.map_pow (Ideal.Quotient.mk (Ideal.span {(p : R)})),
      ← _root_.map_pow (Ideal.Quotient.mk (Ideal.span {(p : R)})),
      ← DeltaRing.mul_mulP, ← DeltaRing.mul_mulP]
    calc
      Ideal.Quotient.mk (Ideal.span {(p : R) ^ 2}) (x ^ p) *
            Ideal.Quotient.mk (Ideal.span {(p : R) ^ 2}) (y ^ p) +
          (Ideal.Quotient.mk (Ideal.span {(p : R) ^ 2}) (x ^ p) * DeltaRing.mulP p R (D y) +
            Ideal.Quotient.mk (Ideal.span {(p : R) ^ 2}) (y ^ p) * DeltaRing.mulP p R (D x)) =
        (Ideal.Quotient.mk (Ideal.span {(p : R) ^ 2}) (x ^ p) + DeltaRing.mulP p R (D x)) *
          (Ideal.Quotient.mk (Ideal.span {(p : R) ^ 2}) (y ^ p) + DeltaRing.mulP p R (D y)) := by
        rw [add_mul, mul_add, mul_add, DeltaRing.mulP_mul_mulP, add_zero]
        ring

/-- Function-level characterization of `PDerivation.toFrobeniusLiftModSq`. -/
theorem toFrobeniusLiftModSq_def {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (D : PDerivation p (Ideal.Quotient.mk (Ideal.span {(p : R)}))) :
    ⇑D.toFrobeniusLiftModSq =
      fun x ↦ Ideal.Quotient.mk (Ideal.span {(p : R) ^ 2}) (x ^ p) + DeltaRing.mulP p R (D x) :=
  rfl

/-- Pointwise evaluation of `PDerivation.toFrobeniusLiftModSq`. -/
@[simp, grind =]
theorem toFrobeniusLiftModSq_apply {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (D : PDerivation p (Ideal.Quotient.mk (Ideal.span {(p : R)}))) (x : R) :
    D.toFrobeniusLiftModSq x =
      Ideal.Quotient.mk (Ideal.span {(p : R) ^ 2}) (x ^ p) + DeltaRing.mulP p R (D x) := rfl

/-- The ring homomorphism `D.toFrobeniusLiftModSq` is a truncated Frobenius lift modulo `p^2`. -/
theorem isFrobeniusLiftModSq_toFrobeniusLiftModSq {p : ℕ} [Fact p.Prime] {R : Type*}
    [CommRing R] (D : PDerivation p (Ideal.Quotient.mk (Ideal.span {(p : R)}))) :
    DeltaRing.IsFrobeniusLiftModSq p D.toFrobeniusLiftModSq :=
  DeltaRing.isFrobeniusLiftModSq_iff_exists_mulP.mpr fun x ↦ ⟨D x, rfl⟩

/-- When `(p : R)` is scalar-regular on `R`, `PDerivation.toFrobeniusLiftModSq` is injective. -/
theorem toFrobeniusLiftModSq_injective_of_isSMulRegular {p : ℕ} [Fact p.Prime] {R : Type*}
    [CommRing R] (hp : IsSMulRegular R (p : R)) :
    Function.Injective (toFrobeniusLiftModSq (p := p) (R := R)) := by
  intro D₁ D₂ h
  ext x
  have hx := congrArg (fun f ↦ f x) h
  simp only [toFrobeniusLiftModSq_apply, add_right_inj] at hx
  exact DeltaRing.mulP_injective_of_isSMulRegular hp hx

/-- Reconstruction of a relative `p`-derivation into `R ⧸ (p)` from any truncated Frobenius lift
`φ : R →+* R ⧸ (p^2)` when `(p : R)` is scalar-regular on `R`. -/
noncomputable def ofFrobeniusLiftModSq {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (hp : IsSMulRegular R (p : R)) (φ : R →+* R ⧸ Ideal.span {(p : R) ^ 2})
    (hφ : DeltaRing.IsFrobeniusLiftModSq p φ) :
    PDerivation p (Ideal.Quotient.mk (Ideal.span {(p : R)})) :=
  let d : R → R ⧸ Ideal.span {(p : R)} :=
    fun x ↦ (DeltaRing.isFrobeniusLiftModSq_iff_exists_mulP.mp hφ x).choose
  have hd : ∀ x : R,
      φ x = Ideal.Quotient.mk (Ideal.span {(p : R) ^ 2}) (x ^ p) + DeltaRing.mulP p R (d x) :=
    fun x ↦ (DeltaRing.isFrobeniusLiftModSq_iff_exists_mulP.mp hφ x).choose_spec
  { toFun := d
    map_zero' := by
      apply DeltaRing.mulP_injective_of_isSMulRegular hp
      have h0 := hd 0
      rw [_root_.map_zero, zero_pow (Fact.out : p.Prime).ne_zero, _root_.map_zero, zero_add] at h0
      rw [← h0, _root_.map_zero]
    map_one' := by
      apply DeltaRing.mulP_injective_of_isSMulRegular hp
      have h1 := hd 1
      rw [_root_.map_one, one_pow, _root_.map_one] at h1
      rw [_root_.map_zero]
      exact left_eq_add.mp h1
    map_add' := fun x y ↦ by
      apply DeltaRing.mulP_injective_of_isSMulRegular hp
      have hxy := hd (x + y)
      rw [_root_.map_add, hd x, hd y, DeltaRing.add_pow_eq_add_pow_add_p_mul_carry,
        _root_.map_add, _root_.map_add, ← DeltaRing.mulP_mk p R (DeltaRing.carry p x y),
        DeltaRing.map_carry p (Ideal.Quotient.mk (Ideal.span {(p : R)}))] at hxy
      rw [_root_.map_sub, _root_.map_add]
      linear_combination -hxy
    map_mul' := fun x y ↦ by
      apply DeltaRing.mulP_injective_of_isSMulRegular hp
      have hxy := hd (x * y)
      have hp0 : (p : R ⧸ Ideal.span {(p : R)}) = 0 := by
        rw [← _root_.map_natCast (Ideal.Quotient.mk (Ideal.span {(p : R)})),
          Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span (Set.mem_singleton _)
      rw [_root_.map_mul, hd x, hd y, mul_pow, _root_.map_mul, add_mul, mul_add, mul_add,
        DeltaRing.mulP_mul_mulP, add_zero] at hxy
      rw [hp0, zero_mul, zero_mul, add_zero, _root_.map_add,
        ← _root_.map_pow (Ideal.Quotient.mk (Ideal.span {(p : R)})),
        ← _root_.map_pow (Ideal.Quotient.mk (Ideal.span {(p : R)})),
        ← DeltaRing.mul_mulP, ← DeltaRing.mul_mulP]
      linear_combination -hxy }

/-- `DeltaRing.mulP` applied to `PDerivation.ofFrobeniusLiftModSq` recovers
`φ x - q₂ (x ^ p)`. -/
theorem mulP_ofFrobeniusLiftModSq {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (hp : IsSMulRegular R (p : R)) (φ : R →+* R ⧸ Ideal.span {(p : R) ^ 2})
    (hφ : DeltaRing.IsFrobeniusLiftModSq p φ) (x : R) :
    DeltaRing.mulP p R (ofFrobeniusLiftModSq hp φ hφ x) =
      φ x - Ideal.Quotient.mk (Ideal.span {(p : R) ^ 2}) (x ^ p) := by
  have h : φ x = Ideal.Quotient.mk (Ideal.span {(p : R) ^ 2}) (x ^ p) +
      DeltaRing.mulP p R (ofFrobeniusLiftModSq hp φ hφ x) :=
    (DeltaRing.isFrobeniusLiftModSq_iff_exists_mulP.mp hφ x).choose_spec
  linear_combination -h

/-- Applying `PDerivation.toFrobeniusLiftModSq` to `PDerivation.ofFrobeniusLiftModSq`
recovers `φ`. -/
@[simp, grind =]
theorem toFrobeniusLiftModSq_ofFrobeniusLiftModSq {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (hp : IsSMulRegular R (p : R)) (φ : R →+* R ⧸ Ideal.span {(p : R) ^ 2})
    (hφ : DeltaRing.IsFrobeniusLiftModSq p φ) :
    (ofFrobeniusLiftModSq hp φ hφ).toFrobeniusLiftModSq = φ := by
  ext x
  rw [toFrobeniusLiftModSq_apply, mulP_ofFrobeniusLiftModSq]
  ring

/-- Applying `PDerivation.ofFrobeniusLiftModSq` to `D.toFrobeniusLiftModSq` recovers `D`. -/
@[simp, grind =]
theorem ofFrobeniusLiftModSq_toFrobeniusLiftModSq {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (hp : IsSMulRegular R (p : R))
    (D : PDerivation p (Ideal.Quotient.mk (Ideal.span {(p : R)}))) :
    ofFrobeniusLiftModSq hp D.toFrobeniusLiftModSq
      (isFrobeniusLiftModSq_toFrobeniusLiftModSq D) = D := by
  apply toFrobeniusLiftModSq_injective_of_isSMulRegular hp
  exact toFrobeniusLiftModSq_ofFrobeniusLiftModSq hp D.toFrobeniusLiftModSq
    (isFrobeniusLiftModSq_toFrobeniusLiftModSq D)

end TruncatedLiftCorrespondence

end PDerivation

namespace DeltaRing

section EquivPDerivationModP

/-- Canonical bijection between truncated Frobenius lifts `R →+* R ⧸ (p^2)` and relative
Joyal–Buium `p`-derivations `PDerivation p (Ideal.Quotient.mk (Ideal.span {(p : R)}))` when
`(p : R)` is scalar-regular on `R`. -/
noncomputable def equivPDerivationModP (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R]
    (hp : IsSMulRegular R (p : R)) :
    {φ : R →+* R ⧸ Ideal.span {(p : R) ^ 2} // IsFrobeniusLiftModSq p φ} ≃
      PDerivation p (Ideal.Quotient.mk (Ideal.span {(p : R)})) where
  toFun φ := PDerivation.ofFrobeniusLiftModSq hp φ.1 φ.2
  invFun D := ⟨D.toFrobeniusLiftModSq, PDerivation.isFrobeniusLiftModSq_toFrobeniusLiftModSq D⟩
  left_inv φ := Subtype.ext (PDerivation.toFrobeniusLiftModSq_ofFrobeniusLiftModSq hp φ.1 φ.2)
  right_inv D := PDerivation.ofFrobeniusLiftModSq_toFrobeniusLiftModSq hp D

/-- Underlying formula for `DeltaRing.equivPDerivationModP`. -/
theorem equivPDerivationModP_def (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R]
    (hp : IsSMulRegular R (p : R))
    (φ : {φ : R →+* R ⧸ Ideal.span {(p : R) ^ 2} // IsFrobeniusLiftModSq p φ}) :
    equivPDerivationModP p R hp φ = PDerivation.ofFrobeniusLiftModSq hp φ.1 φ.2 := rfl

/-- Applying `DeltaRing.equivPDerivationModP` agrees with `PDerivation.ofFrobeniusLiftModSq`. -/
@[simp, grind =]
theorem equivPDerivationModP_apply {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (hp : IsSMulRegular R (p : R))
    (φ : {φ : R →+* R ⧸ Ideal.span {(p : R) ^ 2} // IsFrobeniusLiftModSq p φ}) :
    equivPDerivationModP p R hp φ = PDerivation.ofFrobeniusLiftModSq hp φ.1 φ.2 := rfl

/-- The inverse of `DeltaRing.equivPDerivationModP` maps `D` to `D.toFrobeniusLiftModSq`. -/
@[simp, grind =]
theorem equivPDerivationModP_symm_apply {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (hp : IsSMulRegular R (p : R))
    (D : PDerivation p (Ideal.Quotient.mk (Ideal.span {(p : R)}))) :
    ((equivPDerivationModP p R hp).symm D : R →+* R ⧸ Ideal.span {(p : R) ^ 2}) =
      D.toFrobeniusLiftModSq := rfl

/-- For any `DeltaRing p R`, `DeltaRing.frobeniusLiftModSq p R` coincides with the truncated
Frobenius lift attached to `(DeltaRing.equivPDerivation p R inferInstance).map q₁`. -/
theorem frobeniusLiftModSq_eq_toFrobeniusLiftModSq (p : ℕ) [Fact p.Prime] (R : Type*)
    [CommRing R] [DeltaRing p R] :
    frobeniusLiftModSq p R =
      ((equivPDerivation p R inferInstance).map
        (Ideal.Quotient.mk (Ideal.span {(p : R)}))).toFrobeniusLiftModSq := by
  ext x
  rw [frobeniusLiftModSq_apply, frobeniusLift_apply, map_add,
    PDerivation.toFrobeniusLiftModSq_apply, PDerivation.map_apply, equivPDerivation_apply,
    mulP_mk]

end EquivPDerivationModP

section RamificationObstruction

private theorem map_pow_eq_zero_of_isFrobeniusLiftModSq {p : ℕ} [Fact p.Prime] {R : Type*}
    [CommRing R] {e : ℕ} (he : 2 ≤ e) {π : R} (hπp : π ^ e ∈ Ideal.span {(p : R)})
    {φ : R →+* R ⧸ Ideal.span {(p : R) ^ 2}} (hφ : IsFrobeniusLiftModSq p φ) :
    φ (π ^ e) = 0 := by
  have hp_prime : p.Prime := Fact.out
  obtain ⟨d, hd⟩ := isFrobeniusLiftModSq_iff_exists_mulP.mp hφ π
  rw [map_pow, hd, add_comm, add_pow]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hke : k ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk1
  · have hk_zero : k = 0 := by omega
    subst hk_zero
    simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one]
    rw [← map_pow (Ideal.Quotient.mk (Ideal.span {(p : R) ^ 2})), ← pow_mul,
      mul_comm p e, pow_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    rw [Ideal.mem_span_singleton] at hπp
    rcases hπp with ⟨r, hr⟩
    have hdvd : (p : R) ^ 2 ∣ (p : R) ^ p := pow_dvd_pow (p : R) hp_prime.two_le
    have hpow : (π ^ e) ^ p = (p : R) ^ p * r ^ p := by rw [hr, mul_pow]
    rw [hpow]
    exact hdvd.trans (dvd_mul_right _ _)
  · simp only [pow_one, Nat.choose_one_right]
    rw [← map_pow (Ideal.Quotient.mk (Ideal.span {(p : R) ^ 2})), ← pow_mul, mulP_mul]
    have hpe : e ≤ p * (e - 1) := by
      have hp2 : 2 ≤ p := hp_prime.two_le
      calc
        e ≤ 2 * (e - 1) := by omega
        _ ≤ p * (e - 1) := Nat.mul_le_mul_right (e - 1) hp2
    have hmem : π ^ (p * (e - 1)) ∈ Ideal.span {(p : R)} := by
      have hmul : p * (e - 1) = e + (p * (e - 1) - e) := by omega
      rw [hmul, pow_add]
      exact Ideal.mul_mem_right _ _ hπp
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, mul_zero, map_zero, zero_mul]
  · have hk2 : 2 ≤ k := by omega
    have hpow_zero : mulP p R d ^ k = 0 := by
      have hsum : k = 2 + (k - 2) := by omega
      rw [hsum, pow_add, pow_two (mulP p R d), mulP_mul_mulP, zero_mul]
    rw [hpow_zero, zero_mul, zero_mul]

/-- Universal ramification obstruction: if `e ≥ 2`, `π ^ e ∈ Ideal.span {(p : R)}`, and
`(p : R) ∈ Ideal.span {π ^ e}`, then the existence of any truncated Frobenius lift
`φ : R →+* R ⧸ (p^2)` forces `(p : R) ^ 2 ∣ (p : R)` in `R`. -/
theorem sq_dvd_natCast_of_isFrobeniusLiftModSq_of_mem {p : ℕ} [Fact p.Prime] {R : Type*}
    [CommRing R] {e : ℕ} (he : 2 ≤ e) {π : R} (hπp : π ^ e ∈ Ideal.span {(p : R)})
    (hpπ : (p : R) ∈ Ideal.span {π ^ e}) {φ : R →+* R ⧸ Ideal.span {(p : R) ^ 2}}
    (hφ : IsFrobeniusLiftModSq p φ) : (p : R) ^ 2 ∣ (p : R) := by
  have hpi_e_zero : φ (π ^ e) = 0 := map_pow_eq_zero_of_isFrobeniusLiftModSq he hπp hφ
  rw [Ideal.mem_span_singleton] at hpπ
  rcases hpπ with ⟨s, hs⟩
  have hphi_p : φ (p : R) = 0 := by
    calc
      φ (p : R) = φ (π ^ e * s) := congrArg φ hs
      _ = φ (π ^ e) * φ s := map_mul φ (π ^ e) s
      _ = 0 := by rw [hpi_e_zero, zero_mul]
  have hq : Ideal.Quotient.mk (Ideal.span {(p : R) ^ 2}) (p : R) = 0 :=
    (map_natCast (Ideal.Quotient.mk (Ideal.span {(p : R) ^ 2})) p).trans
      ((map_natCast φ p).symm.trans hphi_p)
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq)

/-- Universal ramification obstruction for `Ideal.span {(p : R)} = Ideal.span {π ^ e}` with
`e ≥ 2`. -/
theorem sq_dvd_natCast_of_isFrobeniusLiftModSq {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    {e : ℕ} (he : 2 ≤ e) {π : R} (hspan : Ideal.span {(p : R)} = Ideal.span {π ^ e})
    {φ : R →+* R ⧸ Ideal.span {(p : R) ^ 2}} (hφ : IsFrobeniusLiftModSq p φ) :
    (p : R) ^ 2 ∣ (p : R) :=
  sq_dvd_natCast_of_isFrobeniusLiftModSq_of_mem he
    (by rw [hspan]; exact Ideal.subset_span (Set.mem_singleton _))
    (by rw [← hspan]; exact Ideal.subset_span (Set.mem_singleton _)) hφ

/-- Universal ramification obstruction under `Associated (p : R) (π ^ e)` with `e ≥ 2`. -/
theorem sq_dvd_natCast_of_isFrobeniusLiftModSq_of_associated {p : ℕ} [Fact p.Prime] {R : Type*}
    [CommRing R] {e : ℕ} (he : 2 ≤ e) {π : R} (hass : Associated (p : R) (π ^ e))
    {φ : R →+* R ⧸ Ideal.span {(p : R) ^ 2}} (hφ : IsFrobeniusLiftModSq p φ) :
    (p : R) ^ 2 ∣ (p : R) := by
  obtain ⟨u, hu⟩ := hass
  refine sq_dvd_natCast_of_isFrobeniusLiftModSq_of_mem (π := π) he ?_ ?_ hφ
  · rw [Ideal.mem_span_singleton]
    exact ⟨(u : R), hu.symm⟩
  · rw [Ideal.mem_span_singleton]
    refine ⟨(u⁻¹ : Rˣ), ?_⟩
    calc
      (p : R) = (p : R) * (u : R) * (u⁻¹ : Rˣ) := by
        rw [mul_assoc, Units.mul_inv, mul_one]
      _ = π ^ e * (u⁻¹ : Rˣ) := by rw [hu]

/-- Over a `p`-torsion-free ring `R`, any truncated Frobenius lift modulo `p^2` under
`Ideal.span {(p : R)} = Ideal.span {π ^ e}` (`e ≥ 2`) forces `IsUnit (p : R)`. -/
theorem isUnit_natCast_of_isFrobeniusLiftModSq {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (hp : IsSMulRegular R (p : R)) {e : ℕ} (he : 2 ≤ e) {π : R}
    (hspan : Ideal.span {(p : R)} = Ideal.span {π ^ e})
    {φ : R →+* R ⧸ Ideal.span {(p : R) ^ 2}} (hφ : IsFrobeniusLiftModSq p φ) :
    IsUnit (p : R) := by
  obtain ⟨u, hu⟩ := sq_dvd_natCast_of_isFrobeniusLiftModSq he hspan hφ
  have hmul : (p : R) * 1 = (p : R) * ((p : R) * u) := by
    calc
      (p : R) * 1 = (p : R) := mul_one _
      _ = (p : R) ^ 2 * u := hu
      _ = (p : R) * ((p : R) * u) := by ring
  have h1 : 1 = (p : R) * u := hp (by simpa only [smul_eq_mul] using hmul)
  exact IsUnit.of_mul_eq_one u h1.symm

/-- Torsion-free-free ramification obstruction for relative `p`-derivations modulo `p`: for ANY
commutative ring `R` (without `IsSMulRegular`), if `2 ≤ e` and
`Ideal.span {(p : R)} = Ideal.span {π ^ e}`, then the existence of any
`D : PDerivation p (Ideal.Quotient.mk (Ideal.span {(p : R)}))` forces `IsUnit (p : R)` (via
`1 = D p = D (p ^ 2 * x) = 0` in `R ⧸ (p)`). -/
theorem isUnit_natCast_of_pDerivation_modP_of_ramified {p : ℕ} [Fact p.Prime] {R : Type*}
    [CommRing R] {e : ℕ} (he : 2 ≤ e) {π : R}
    (hspan : Ideal.span {(p : R)} = Ideal.span {π ^ e})
    (D : PDerivation p (Ideal.Quotient.mk (Ideal.span {(p : R)}))) :
    IsUnit (p : R) := by
  have hp_prime : p.Prime := Fact.out
  obtain ⟨x, hx⟩ := sq_dvd_natCast_of_isFrobeniusLiftModSq he hspan
    (PDerivation.isFrobeniusLiftModSq_toFrobeniusLiftModSq D)
  have hp_quot : (p : R ⧸ Ideal.span {(p : R)}) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : R)})), Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hDp_one : D (p : R) = 1 := by
    rw [D.apply_natCast_p hp_prime, hp_quot, zero_pow (Nat.sub_ne_zero_of_lt hp_prime.one_lt),
      sub_zero]
  have hDp_zero : D (p : R) = 0 := by
    have hmul_eq : (p : R) = (p : R) * ((p : R) * x) := by
      calc
        (p : R) = (p : R) ^ 2 * x := hx
        _ = (p : R) * ((p : R) * x) := by ring
    have hq_p : Ideal.Quotient.mk (Ideal.span {(p : R)}) (p : R) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    have hq_px : Ideal.Quotient.mk (Ideal.span {(p : R)}) ((p : R) * x) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _)))
    calc
      D (p : R) = D ((p : R) * ((p : R) * x)) := congrArg D hmul_eq
      _ = Ideal.Quotient.mk (Ideal.span {(p : R)}) (p : R) ^ p * D ((p : R) * x) +
            Ideal.Quotient.mk (Ideal.span {(p : R)}) ((p : R) * x) ^ p * D (p : R) +
            (p : R ⧸ Ideal.span {(p : R)}) * D (p : R) * D ((p : R) * x) := D.map_mul _ _
      _ = 0 := by
        rw [hq_p, hq_px, hp_quot, zero_pow hp_prime.ne_zero, zero_mul, zero_mul, zero_mul,
          add_zero, add_zero]
  have h10 : (1 : R ⧸ Ideal.span {(p : R)}) = 0 := hDp_one.symm.trans hDp_zero
  have h1mem : (1 : R) ∈ Ideal.span {(p : R)} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_one]
    exact h10
  rw [Ideal.mem_span_singleton] at h1mem
  exact isUnit_of_dvd_one h1mem

/-- Under `p`-adic completeness (`IsAdicComplete (Ideal.span {(p : R)}) R`), any ramified
relation `Ideal.span {(p : R)} = Ideal.span {π ^ e}` (`e ≥ 2`) together with a
`PDerivation p (Ideal.Quotient.mk (Ideal.span {(p : R)}))` forces `Subsingleton R` (without
requiring `IsSMulRegular R (p : R)`). -/
theorem subsingleton_of_pDerivation_modP_of_ramified {p : ℕ} [Fact p.Prime] {R : Type*}
    [CommRing R] [IsAdicComplete (Ideal.span {(p : R)}) R] {e : ℕ} (he : 2 ≤ e) {π : R}
    (hspan : Ideal.span {(p : R)} = Ideal.span {π ^ e})
    (D : PDerivation p (Ideal.Quotient.mk (Ideal.span {(p : R)}))) :
    Subsingleton R := by
  have hu : IsUnit (p : R) := isUnit_natCast_of_pDerivation_modP_of_ramified he hspan D
  have htop : Ideal.span {(p : R)} = ⊤ := Ideal.span_singleton_eq_top.mpr hu
  refine ⟨fun a b ↦ ?_⟩
  rw [← sub_eq_zero]
  refine IsHausdorff.haus (I := Ideal.span {(p : R)}) (M := R) inferInstance (a - b) fun n ↦ ?_
  rw [htop, Ideal.top_pow, smul_eq_mul, Ideal.top_mul]
  exact SModEq.top

/-- Any `DeltaRing p R` satisfying a ramified relation `Ideal.span {(p : R)} = Ideal.span {π ^ e}`
(`e ≥ 2`) forces `IsUnit (p : R)` (without requiring `IsSMulRegular R (p : R)`). -/
theorem isUnit_natCast_of_deltaRing_of_ramified {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    [DeltaRing p R] {e : ℕ} (he : 2 ≤ e) {π : R}
    (hspan : Ideal.span {(p : R)} = Ideal.span {π ^ e}) :
    IsUnit (p : R) :=
  isUnit_natCast_of_pDerivation_modP_of_ramified he hspan
    ((equivPDerivation p R inferInstance).map (Ideal.Quotient.mk (Ideal.span {(p : R)})))

/-- Any `p`-adically complete `DeltaRing p R` satisfying a ramified relation
`Ideal.span {(p : R)} = Ideal.span {π ^ e}` (`e ≥ 2`) collapses to `Subsingleton R` (without
requiring `IsSMulRegular R (p : R)`). -/
theorem subsingleton_of_deltaRing_of_ramified {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    [IsAdicComplete (Ideal.span {(p : R)}) R] [DeltaRing p R] {e : ℕ} (he : 2 ≤ e) {π : R}
    (hspan : Ideal.span {(p : R)} = Ideal.span {π ^ e}) :
    Subsingleton R :=
  subsingleton_of_pDerivation_modP_of_ramified he hspan
    ((equivPDerivation p R inferInstance).map (Ideal.Quotient.mk (Ideal.span {(p : R)})))

/-- No truncated Frobenius lift modulo `p^2` exists on a `p`-torsion-free ring `R` whenever
`Ideal.span {(p : R)} = Ideal.span {π ^ e}` with `e ≥ 2` and `¬ IsUnit (p : R)`. -/
theorem not_isFrobeniusLiftModSq_of_ramified {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (hp : IsSMulRegular R (p : R)) {e : ℕ} (he : 2 ≤ e) {π : R}
    (hspan : Ideal.span {(p : R)} = Ideal.span {π ^ e}) (hnu : ¬ IsUnit (p : R))
    (φ : R →+* R ⧸ Ideal.span {(p : R) ^ 2}) :
    ¬ IsFrobeniusLiftModSq p φ := fun hφ ↦
  hnu (isUnit_natCast_of_isFrobeniusLiftModSq hp he hspan hφ)

/-- Empty subtype of truncated Frobenius lifts modulo `p^2` under ramification. -/
theorem isEmpty_frobLiftModSq_of_ramified {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (hp : IsSMulRegular R (p : R)) {e : ℕ} (he : 2 ≤ e) {π : R}
    (hspan : Ideal.span {(p : R)} = Ideal.span {π ^ e}) (hnu : ¬ IsUnit (p : R)) :
    IsEmpty {φ : R →+* R ⧸ Ideal.span {(p : R) ^ 2} // IsFrobeniusLiftModSq p φ} :=
  ⟨fun φ ↦ not_isFrobeniusLiftModSq_of_ramified hp he hspan hnu φ.1 φ.2⟩

/-- Nonexistence of relative `p`-derivations modulo `p` under ramification (requiring only
`¬ IsUnit (p : R)`). -/
theorem isEmpty_pDerivation_modP_of_ramified {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    {e : ℕ} (he : 2 ≤ e) {π : R} (hspan : Ideal.span {(p : R)} = Ideal.span {π ^ e})
    (hnu : ¬ IsUnit (p : R)) :
    IsEmpty (PDerivation p (Ideal.Quotient.mk (Ideal.span {(p : R)}))) :=
  ⟨fun D ↦ hnu (isUnit_natCast_of_pDerivation_modP_of_ramified he hspan D)⟩

/-- Nonexistence of `δ`-ring structures at `p` under ramification (requiring only
`¬ IsUnit (p : R)`). -/
theorem isEmpty_deltaRing_of_ramified {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    {e : ℕ} (he : 2 ≤ e) {π : R} (hspan : Ideal.span {(p : R)} = Ideal.span {π ^ e})
    (hnu : ¬ IsUnit (p : R)) :
    IsEmpty (DeltaRing p R) :=
  ⟨fun _ ↦ hnu (isUnit_natCast_of_deltaRing_of_ramified he hspan)⟩

private theorem dvr_ramified_aux {p : ℕ} {R : Type*} [CommRing R] [IsDomain R] {e : ℕ}
    (he : 2 ≤ e) {π : R} (hπ : Irreducible π)
    (hspan : Ideal.span {(p : R)} = Ideal.span {π ^ e}) :
    IsSMulRegular R (p : R) ∧ ¬ IsUnit (p : R) := by
  have hpi_pow_ne : π ^ e ≠ 0 := pow_ne_zero e hπ.ne_zero
  have hp_ne : (p : R) ≠ 0 := by
    intro hp0
    have hmem : π ^ e ∈ Ideal.span {(0 : R)} := by
      rw [← hp0, hspan]
      exact Ideal.subset_span (Set.mem_singleton _)
    rw [Ideal.span_singleton_zero, Ideal.mem_bot] at hmem
    exact hpi_pow_ne hmem
  have hp_reg : IsSMulRegular R (p : R) := fun _ _ h ↦
    mul_left_cancel₀ hp_ne (by simpa only [smul_eq_mul] using h)
  have hnu : ¬ IsUnit (p : R) := by
    intro hu
    have htop : Ideal.span {π ^ e} = ⊤ := by
      rw [← hspan, Ideal.span_singleton_eq_top]
      exact hu
    rw [Ideal.span_singleton_eq_top] at htop
    have huπ : IsUnit π := isUnit_of_dvd_unit (dvd_pow_self π (by omega : e ≠ 0)) htop
    exact hπ.not_isUnit huπ
  exact ⟨hp_reg, hnu⟩

/-- Integral-domain specialization (in particular, DVRs): an integral domain with an irreducible
element `π` and ramification index `e ≥ 2` admits no truncated Frobenius lift modulo `p^2`. -/
theorem isEmpty_frobLiftModSq_of_dvr_ramified {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    [IsDomain R] {e : ℕ} (he : 2 ≤ e) {π : R}
    (hπ : Irreducible π) (hspan : Ideal.span {(p : R)} = Ideal.span {π ^ e}) :
    IsEmpty {φ : R →+* R ⧸ Ideal.span {(p : R) ^ 2} // IsFrobeniusLiftModSq p φ} :=
  have ⟨hp_reg, hnu⟩ := dvr_ramified_aux he hπ hspan
  isEmpty_frobLiftModSq_of_ramified hp_reg he hspan hnu

/-- Integral-domain specialization (in particular, DVRs): an integral domain with an irreducible
element `π` and ramification index `e ≥ 2` admits no relative `p`-derivation modulo `p`. -/
theorem isEmpty_pDerivation_modP_of_dvr_ramified {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    [IsDomain R] {e : ℕ} (he : 2 ≤ e) {π : R}
    (hπ : Irreducible π) (hspan : Ideal.span {(p : R)} = Ideal.span {π ^ e}) :
    IsEmpty (PDerivation p (Ideal.Quotient.mk (Ideal.span {(p : R)}))) :=
  have ⟨_, hnu⟩ := dvr_ramified_aux he hπ hspan
  isEmpty_pDerivation_modP_of_ramified he hspan hnu

/-- Integral-domain specialization (in particular, DVRs): an integral domain with an irreducible
element `π` and ramification index `e ≥ 2` admits no `δ`-ring structure at `p`. -/
theorem isEmpty_deltaRing_of_dvr_ramified {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    [IsDomain R] {e : ℕ} (he : 2 ≤ e) {π : R}
    (hπ : Irreducible π) (hspan : Ideal.span {(p : R)} = Ideal.span {π ^ e}) :
    IsEmpty (DeltaRing p R) :=
  have ⟨_, hnu⟩ := dvr_ramified_aux he hπ hspan
  isEmpty_deltaRing_of_ramified he hspan hnu

end RamificationObstruction

section Witnesses

/-- Positive witness on `ℤ`: the nontrivial ring `ℤ` admits a truncated Frobenius lift modulo
`p^2` at every prime `p`. -/
theorem exists_isFrobeniusLiftModSq_int (p : ℕ) [Fact p.Prime] :
    Nontrivial ℤ ∧
      ∃ φ : ℤ →+* ℤ ⧸ Ideal.span {(p : ℤ) ^ 2}, IsFrobeniusLiftModSq p φ :=
  ⟨inferInstance, frobeniusLiftModSq p ℤ, isFrobeniusLiftModSq_frobeniusLiftModSq p ℤ⟩

/-- The quadratic extension `ℤ[√p] := AdjoinRoot (X ^ 2 - C (p : ℤ))` is nontrivial. -/
theorem nontrivial_adjoinRoot_X_sq_sub_p (p : ℕ) :
    Nontrivial (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (p : ℤ))) := by
  have hmon : (Polynomial.X ^ 2 - Polynomial.C (p : ℤ)).Monic :=
    Polynomial.monic_X_pow_sub_C (p : ℤ) (by decide : 2 ≠ 0)
  rw [AdjoinRoot.nontrivial_iff_of_monic hmon, Polynomial.degree_eq_natDegree hmon.ne_zero,
    Polynomial.natDegree_X_pow_sub_C]
  decide

/-- In `ℤ[√p] := AdjoinRoot (X ^ 2 - C (p : ℤ))`, `(p : _)` is scalar-regular. -/
theorem isSMulRegular_adjoinRoot_X_sq_sub_p (p : ℕ) [Fact p.Prime] :
    IsSMulRegular (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (p : ℤ)))
      (p : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (p : ℤ))) := by
  intro x y hxy
  have hsub :
      (p : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (p : ℤ))) * (y - x) = 0 := by
    simpa only [smul_eq_mul, mul_sub, sub_eq_zero] using hxy.symm
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (y - x)
  change AdjoinRoot.mk (Polynomial.X ^ 2 - Polynomial.C (p : ℤ)) g = y - x at hg
  rw [← hg] at hsub
  have hmul :
      AdjoinRoot.mk (Polynomial.X ^ 2 - Polynomial.C (p : ℤ))
        (Polynomial.C (p : ℤ) * g) = 0 := by
    simpa only [map_mul, map_natCast, AdjoinRoot.mk_C, eq_intCast, Int.cast_natCast] using hsub
  rw [AdjoinRoot.mk_eq_zero] at hmul
  rcases hmul with ⟨h, hh⟩
  have hred :
      Polynomial.map (Int.castRingHom (ZMod p)) (Polynomial.C (p : ℤ) * g) =
        Polynomial.map (Int.castRingHom (ZMod p))
          ((Polynomial.X ^ 2 - Polynomial.C (p : ℤ)) * h) :=
    congrArg (Polynomial.map (Int.castRingHom (ZMod p))) hh
  have hpZ : Int.castRingHom (ZMod p) (p : ℤ) = 0 := by simp
  rw [Polynomial.map_mul, Polynomial.map_C, hpZ, map_zero, zero_mul, Polynomial.map_mul,
    Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, hpZ,
    map_zero, sub_zero] at hred
  have hx2 : (Polynomial.X ^ 2 : Polynomial (ZMod p)) ≠ 0 :=
    pow_ne_zero 2 Polynomial.X_ne_zero
  have hmap_h : Polynomial.map (Int.castRingHom (ZMod p)) h = 0 :=
    (mul_eq_zero.mp hred.symm).resolve_left hx2
  have hdvd_h : Polynomial.C (p : ℤ) ∣ h := by
    have hcoeff : ∀ n : ℕ, (p : ℤ) ∣ h.coeff n := fun n ↦ by
      have hn := congrArg (fun q ↦ q.coeff n) hmap_h
      rw [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast,
        ZMod.intCast_zmod_eq_zero_iff_dvd] at hn
      exact hn
    refine ⟨∑ n ∈ h.support, Polynomial.monomial n (h.coeff n / (p : ℤ)), ?_⟩
    ext n
    rw [Polynomial.coeff_C_mul]
    change h.coeff n = (p : ℤ) * (Polynomial.lcoeff ℤ n) _
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply,
      Finset.sum_ite_eq', Polynomial.mem_support_iff, ne_eq]
    split_ifs with h0
    · rw [h0, mul_zero]
    · exact (Int.mul_ediv_cancel' (hcoeff n)).symm
  rcases hdvd_h with ⟨h', rfl⟩
  have hCp_ne : (Polynomial.C (p : ℤ) : Polynomial ℤ) ≠ 0 :=
    Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hg_dvd : Polynomial.X ^ 2 - Polynomial.C (p : ℤ) ∣ g := by
    refine ⟨h', mul_left_cancel₀ hCp_ne ?_⟩
    linear_combination hh
  have hyx : y - x = 0 := by
    rw [← hg]
    exact AdjoinRoot.mk_eq_zero.mpr hg_dvd
  exact (sub_eq_zero.mp hyx).symm

/-- In `ℤ[√p] := AdjoinRoot (X ^ 2 - C (p : ℤ))`, `(p : _)` is not a unit. -/
theorem not_isUnit_natCast_adjoinRoot_X_sq_sub_p (p : ℕ) [Fact p.Prime] :
    ¬ IsUnit (p : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (p : ℤ))) := by
  let ψ : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (p : ℤ)) →+* ZMod p :=
    AdjoinRoot.lift (Int.castRingHom (ZMod p)) 0 (by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_C, zero_pow (by decide : 2 ≠ 0), eq_intCast, Int.cast_natCast,
        ZMod.natCast_self, sub_zero])
  intro hu
  have hu' : IsUnit (ψ (p : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (p : ℤ)))) := hu.map ψ
  rw [map_natCast, ZMod.natCast_self] at hu'
  exact not_isUnit_zero hu'

/-- In `ℤ[√p] := AdjoinRoot (X ^ 2 - C (p : ℤ))`, `root ^ 2 = (p : _)` and hence
`Ideal.span {(p : _)} = Ideal.span {root ^ 2}`. -/
theorem span_natCast_eq_span_root_sq_adjoinRoot_X_sq_sub_p (p : ℕ) :
    Ideal.span {(p : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (p : ℤ)))} =
      Ideal.span {AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (p : ℤ)) ^ 2} := by
  have hroot : AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (p : ℤ)) ^ 2 =
      (p : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (p : ℤ))) := by
    have h0 : AdjoinRoot.mk (Polynomial.X ^ 2 - Polynomial.C (p : ℤ))
        (Polynomial.X ^ 2 - Polynomial.C (p : ℤ)) = 0 := AdjoinRoot.mk_self
    rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, eq_intCast, Int.cast_natCast] at h0
    exact sub_eq_zero.mp h0
  rw [hroot]

/-- Negative ramified witness: `ℤ[√p]` admits no truncated Frobenius lift modulo `p^2`. -/
theorem isEmpty_frobLiftModSq_adjoinRoot_X_sq_sub_p (p : ℕ) [Fact p.Prime] :
    IsEmpty
      {φ : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (p : ℤ)) →+*
          AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (p : ℤ)) ⧸
            Ideal.span {(p : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (p : ℤ))) ^ 2} //
        IsFrobeniusLiftModSq p φ} :=
  isEmpty_frobLiftModSq_of_ramified (isSMulRegular_adjoinRoot_X_sq_sub_p p) (le_refl 2)
    (span_natCast_eq_span_root_sq_adjoinRoot_X_sq_sub_p p)
    (not_isUnit_natCast_adjoinRoot_X_sq_sub_p p)

/-- Negative ramified witness: `ℤ[√p]` admits no relative `p`-derivation modulo `p`. -/
theorem isEmpty_pDerivation_modP_adjoinRoot_X_sq_sub_p (p : ℕ) [Fact p.Prime] :
    IsEmpty
      (PDerivation p
        (Ideal.Quotient.mk
          (Ideal.span {(p : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (p : ℤ)))}))) :=
  isEmpty_pDerivation_modP_of_ramified (le_refl 2)
    (span_natCast_eq_span_root_sq_adjoinRoot_X_sq_sub_p p)
    (not_isUnit_natCast_adjoinRoot_X_sq_sub_p p)

/-- Negative ramified witness: `ℤ[√p]` admits no `δ`-ring structure at `p`. -/
theorem isEmpty_deltaRing_adjoinRoot_X_sq_sub_p (p : ℕ) [Fact p.Prime] :
    IsEmpty (DeltaRing p (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (p : ℤ)))) :=
  isEmpty_deltaRing_of_ramified (le_refl 2)
    (span_natCast_eq_span_root_sq_adjoinRoot_X_sq_sub_p p)
    (not_isUnit_natCast_adjoinRoot_X_sq_sub_p p)

/-- Non-tautology witness on `ℤ[X]`: the constant-term reduction homomorphism `f ↦ f(0) mod p^2`
fails `DeltaRing.IsFrobeniusLiftModSq p`. -/
theorem exists_not_isFrobeniusLiftModSq_polynomial (p : ℕ) [Fact p.Prime] :
    Nontrivial (Polynomial ℤ) ∧
      ∃ φ : Polynomial ℤ →+* Polynomial ℤ ⧸ Ideal.span {(p : Polynomial ℤ) ^ 2},
        ¬ IsFrobeniusLiftModSq p φ := by
  let q₂ : Polynomial ℤ →+* Polynomial ℤ ⧸ Ideal.span {(p : Polynomial ℤ) ^ 2} :=
    Ideal.Quotient.mk _
  let φ : Polynomial ℤ →+* Polynomial ℤ ⧸ Ideal.span {(p : Polynomial ℤ) ^ 2} :=
    (q₂.comp (Int.castRingHom (Polynomial ℤ))).comp (Polynomial.evalRingHom (0 : ℤ))
  refine ⟨inferInstance, φ, fun hφ ↦ ?_⟩
  have hX := hφ Polynomial.X
  have h0 : φ Polynomial.X = 0 := by simp [φ]
  rw [h0, map_zero, eq_comm, ← map_pow, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton] at hX
  rcases hX with ⟨g, hg⟩
  have hev := congrArg (Polynomial.eval 1) hg
  simp only [Polynomial.eval_pow, Polynomial.eval_X, one_pow, Polynomial.eval_mul,
    Polynomial.eval_natCast] at hev
  exact (Fact.out : p.Prime).not_dvd_one (Int.ofNat_dvd_left.mp ⟨g.eval 1, hev⟩)

end Witnesses

end DeltaRing
