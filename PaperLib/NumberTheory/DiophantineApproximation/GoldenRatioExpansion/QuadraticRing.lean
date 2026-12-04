module

public import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# The Quadratic Ring `ℤ[φ]`, Galois Conjugation, and Norm Integrality

This module develops the arithmetic of the real quadratic subring `ℤ[φ] ⊆ ℝ` generated over `ℤ`
by the golden ratio `φ = (1 + √5) / 2`, where `ψ = (1 - √5) / 2 = -φ⁻¹` denotes its algebraic
conjugate.

Modeled as the `Subring ℝ` carrier
`PaperLib.Real.goldenIntSubring = (Algebra.adjoin ℤ {φ}).toSubring`, every element `z ∈ ℤ[φ]`
admits a unique integral representation `z = a + b * φ` with `a, b ∈ ℤ`, extracted by the
coordinate maps `PaperLib.Real.goldenIntCoordA` and `PaperLib.Real.goldenIntCoordB`. Because
`φ⁻¹ = φ - 1 ∈ ℤ[φ]`, the subring `ℤ[φ]` is closed under arbitrary integer powers `φ ^ k`
(`k ∈ ℤ`). Sending `a + b * φ ↦ a + b * ψ` defines an injective ring homomorphism
`PaperLib.Real.goldenIntConj : goldenIntSubring →+* ℝ` that fixes `ℤ` and maps `φ ^ k` to
`ψ ^ k` for all `k ∈ ℤ`. Its associated integral trace
`PaperLib.Real.goldenIntTrace z = 2 * a + b` and integral norm
`PaperLib.Real.goldenIntNorm z = a ^ 2 + a * b - b ^ 2` satisfy
`(goldenIntTrace z : ℝ) = z + σ(z)` and `(goldenIntNorm z : ℝ) = z * σ(z)`, yielding the unit
lower bound `1 ≤ |z * σ(z)|` for every nonzero `z ∈ ℤ[φ]` together with finiteness of all
subsets of `ℤ[φ]` with bounded real and conjugate archimedean absolute values.

## Main declarations

* `PaperLib.Real.goldenIntSubring`, `PaperLib.Real.goldenIntSubring_def`,
  `PaperLib.Real.goldenRatio_mem_goldenIntSubring`, `PaperLib.Real.inv_goldenRatio_eq_sub_one`,
  `PaperLib.Real.inv_goldenRatio_mem_goldenIntSubring`,
  `PaperLib.Real.goldenRatio_zpow_mem_goldenIntSubring`,
  `PaperLib.Real.add_mul_goldenRatio_mem_goldenIntSubring`:
  the quadratic subring `ℤ[φ] ⊆ ℝ` and its closure under `φ`, `φ⁻¹ = φ - 1`, and integer powers
  `φ ^ k`.
* `PaperLib.Real.add_mul_goldenRatio_eq_zero_iff`, `PaperLib.Real.add_mul_goldenConj_eq_zero_iff`,
  `PaperLib.Real.add_mul_goldenRatio_eq_iff`, `PaperLib.Real.add_mul_goldenConj_eq_iff`,
  `PaperLib.Real.mem_goldenIntSubring_iff`,
  `PaperLib.Real.existsUnique_int_coords_of_mem_goldenIntSubring`:
  uniqueness of `ℤ`-linear coordinates in `ℤ + ℤ * φ` and `ℤ + ℤ * ψ`, and characterization of
  membership in `ℤ[φ]`.
* `PaperLib.Real.goldenIntCoordA`, `PaperLib.Real.goldenIntCoordB`,
  `PaperLib.Real.goldenIntCoordA_def`, `PaperLib.Real.goldenIntCoordB_def`,
  `PaperLib.Real.goldenIntSubring_coe_eq_coords`, `PaperLib.Real.goldenIntSubring_ext_iff`,
  `PaperLib.Real.goldenIntCoordA_mk_add_mul`, `PaperLib.Real.goldenIntCoordB_mk_add_mul`,
  `PaperLib.Real.goldenIntCoordA_intCast`, `PaperLib.Real.goldenIntCoordB_intCast`:
  unique `ℤ`-basis coordinate maps on `ℤ[φ]` and their ring-operation formulas.
* `PaperLib.Real.goldenIntConj`, `PaperLib.Real.goldenIntConj_def`,
  `PaperLib.Real.goldenIntConj_mk_add_mul`, `PaperLib.Real.goldenIntConj_intCast`,
  `PaperLib.Real.goldenIntConj_natCast`, `PaperLib.Real.goldenIntConj_goldenRatio`,
  `PaperLib.Real.goldenIntConj_inv_goldenRatio`, `PaperLib.Real.goldenIntConj_injective`,
  `PaperLib.Real.goldenIntConj_eq_zero_iff`, `PaperLib.Real.goldenIntConj_zpow`:
  the Galois conjugation ring homomorphism `σ : ℤ[φ] →+* ℝ`, its injectivity, and its action
  `σ(φ ^ k) = ψ ^ k`.
* `PaperLib.Real.goldenIntTrace`, `PaperLib.Real.goldenIntTrace_def`,
  `PaperLib.Real.coe_goldenIntTrace`, `PaperLib.Real.goldenIntTrace_mk_add_mul`,
  `PaperLib.Real.goldenIntTrace_goldenRatio`:
  the integral trace on `ℤ[φ]` satisfying `(goldenIntTrace z : ℝ) = z + σ(z)` and its additive
  laws.
* `PaperLib.Real.goldenIntNorm`, `PaperLib.Real.goldenIntNorm_def`,
  `PaperLib.Real.coe_goldenIntNorm`, `PaperLib.Real.goldenIntNorm_mk_add_mul`,
  `PaperLib.Real.goldenIntNorm_goldenRatio`, `PaperLib.Real.goldenIntNorm_mul`,
  `PaperLib.Real.goldenIntNorm_eq_zero_iff`, `PaperLib.Real.abs_goldenIntNorm_zpow`,
  `PaperLib.Real.one_le_abs_goldenIntNorm`, `PaperLib.Real.one_le_abs_mul_goldenIntConj`:
  the multiplicative integral norm `a ^ 2 + a * b - b ^ 2` on `ℤ[φ]` and the sharp unit lower
  bound `1 ≤ |z * σ(z)|` for `z ≠ 0`.
* `PaperLib.Real.finite_goldenIntSubring_of_abs_le`: finiteness of
  `{z : goldenIntSubring | |(z : ℝ)| ≤ C ∧ |goldenIntConj z| ≤ C}` for every `C : ℝ`.

## References

* J.-P. Allouche and J. Shallit, *Automatic Sequences: Theory, Applications, Generalizations*,
  Cambridge University Press, 2003, doi:10.1017/cbo9780511546563.
* M. Baake and U. Grimm, *Aperiodic Order*, Encyclopedia of Mathematics and its Applications,
  vol. 149, Cambridge University Press, 2013, doi:10.1017/cbo9781139025256.
* G. Bergman, *A Number System with an Irrational Base*, Mathematics Magazine, 1957,
  doi:10.1080/19300980.1957.12467541.
* C. Frougny and B. Solomyak, *Finite beta-expansions*, Ergodic Theory and Dynamical Systems,
  1992, doi:10.1017/s0143385700007057.
* G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed., Oxford
  University Press, 2008, doi:10.1093/oso/9780199219858.001.0001.
* K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed.,
  Graduate Texts in Mathematics, vol. 84, Springer-Verlag, New York, 1990,
  doi:10.1007/978-1-4757-2103-4.
-/

public section

noncomputable section

namespace PaperLib.Real

open _root_.Real

/-! ### Subring carrier, unique `ℤ`-basis, and Laurent-power closure -/

/-- The real quadratic subring `ℤ[φ] ⊆ ℝ` generated over `ℤ` by the golden ratio
`Real.goldenRatio`. -/
def goldenIntSubring : Subring ℝ :=
  (Algebra.adjoin ℤ ({Real.goldenRatio} : Set ℝ)).toSubring

/-- Unfolding identity for `PaperLib.Real.goldenIntSubring` as the underlying subring of
`Algebra.adjoin ℤ {Real.goldenRatio}`. -/
theorem goldenIntSubring_def :
    goldenIntSubring = (Algebra.adjoin ℤ ({Real.goldenRatio} : Set ℝ)).toSubring := by
  rfl

/-- The golden ratio `φ` belongs to `ℤ[φ]`. -/
theorem goldenRatio_mem_goldenIntSubring : Real.goldenRatio ∈ goldenIntSubring :=
  Algebra.self_mem_adjoin_singleton ℤ Real.goldenRatio

/-- The reciprocal of the golden ratio satisfies `φ⁻¹ = φ - 1`. -/
theorem inv_goldenRatio_eq_sub_one : Real.goldenRatio⁻¹ = Real.goldenRatio - 1 := by
  rw [inv_goldenRatio, ← one_sub_goldenConj]
  ring

/-- The inverse `φ⁻¹` of the golden ratio belongs to `ℤ[φ]`. -/
theorem inv_goldenRatio_mem_goldenIntSubring : Real.goldenRatio⁻¹ ∈ goldenIntSubring := by
  rw [inv_goldenRatio_eq_sub_one]
  exact goldenIntSubring.sub_mem goldenRatio_mem_goldenIntSubring goldenIntSubring.one_mem

/-- Every integer power `φ ^ k` (`k ∈ ℤ`) of the golden ratio belongs to `ℤ[φ]`. -/
theorem goldenRatio_zpow_mem_goldenIntSubring (k : ℤ) :
    Real.goldenRatio ^ k ∈ goldenIntSubring := by
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [zpow_natCast]
    exact goldenIntSubring.pow_mem goldenRatio_mem_goldenIntSubring n
  · rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact goldenIntSubring.pow_mem inv_goldenRatio_mem_goldenIntSubring n

/-- Every `ℤ`-linear combination `a + b * φ` belongs to `ℤ[φ]`. -/
theorem add_mul_goldenRatio_mem_goldenIntSubring (a b : ℤ) :
    (a : ℝ) + (b : ℝ) * Real.goldenRatio ∈ goldenIntSubring :=
  goldenIntSubring.add_mem (intCast_mem goldenIntSubring a)
    (goldenIntSubring.mul_mem (intCast_mem goldenIntSubring b) goldenRatio_mem_goldenIntSubring)

private theorem add_mul_eq_zero_iff_of_irrational {x : ℝ} (hx : Irrational x) {a b : ℤ} :
    (a : ℝ) + (b : ℝ) * x = 0 ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hb : b = 0 := by
      by_contra hb0
      have hb_real : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb0
      apply hx ⟨(-a : ℚ) / (b : ℚ), ?_⟩
      push_cast
      rw [div_eq_iff hb_real]
      linarith
    subst hb
    simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_eq_zero] at h
    exact ⟨h, rfl⟩
  · rintro ⟨rfl, rfl⟩
    simp

private theorem add_mul_eq_iff_of_irrational {x : ℝ} (hx : Irrational x) {a b a' b' : ℤ} :
    (a : ℝ) + (b : ℝ) * x = (a' : ℝ) + (b' : ℝ) * x ↔ a = a' ∧ b = b' := by
  rw [← sub_eq_zero,
    show (a : ℝ) + (b : ℝ) * x - ((a' : ℝ) + (b' : ℝ) * x) =
      ((a - a' : ℤ) : ℝ) + ((b - b' : ℤ) : ℝ) * x by push_cast; ring,
    add_mul_eq_zero_iff_of_irrational hx, sub_eq_zero, sub_eq_zero]

/-- An integral combination `a + b * φ` vanishes if and only if `a = 0` and `b = 0`. -/
theorem add_mul_goldenRatio_eq_zero_iff {a b : ℤ} :
    (a : ℝ) + (b : ℝ) * Real.goldenRatio = 0 ↔ a = 0 ∧ b = 0 :=
  add_mul_eq_zero_iff_of_irrational goldenRatio_irrational

/-- An integral combination `a + b * ψ` vanishes if and only if `a = 0` and `b = 0`. -/
theorem add_mul_goldenConj_eq_zero_iff {a b : ℤ} :
    (a : ℝ) + (b : ℝ) * Real.goldenConj = 0 ↔ a = 0 ∧ b = 0 :=
  add_mul_eq_zero_iff_of_irrational goldenConj_irrational

/-- Integral linear combinations `a + b * φ` have unique `ℤ`-coordinates `(a, b)`. -/
theorem add_mul_goldenRatio_eq_iff {a b a' b' : ℤ} :
    (a : ℝ) + (b : ℝ) * Real.goldenRatio = (a' : ℝ) + (b' : ℝ) * Real.goldenRatio ↔
      a = a' ∧ b = b' :=
  add_mul_eq_iff_of_irrational goldenRatio_irrational

/-- Integral linear combinations `a + b * ψ` have unique `ℤ`-coordinates `(a, b)`. -/
theorem add_mul_goldenConj_eq_iff {a b a' b' : ℤ} :
    (a : ℝ) + (b : ℝ) * Real.goldenConj = (a' : ℝ) + (b' : ℝ) * Real.goldenConj ↔
      a = a' ∧ b = b' :=
  add_mul_eq_iff_of_irrational goldenConj_irrational

/-- A real number belongs to `ℤ[φ]` if and only if it is of the form `a + b * φ` for integers
`a, b : ℤ`. -/
theorem mem_goldenIntSubring_iff {x : ℝ} :
    x ∈ goldenIntSubring ↔ ∃ a b : ℤ, x = (a : ℝ) + (b : ℝ) * Real.goldenRatio := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · change x ∈ Algebra.adjoin ℤ ({Real.goldenRatio} : Set ℝ) at hx
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
    · intro y hy
      rw [Set.mem_singleton_iff] at hy
      exact ⟨0, 1, by simp [hy]⟩
    · intro m
      exact ⟨m, 0, by simp⟩
    · rintro y z _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
      exact ⟨a + c, b + d, by push_cast; ring⟩
    · rintro y z _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
      refine ⟨a * c + b * d, a * d + b * c + b * d, ?_⟩
      push_cast
      calc
        ((a : ℝ) + (b : ℝ) * Real.goldenRatio) * ((c : ℝ) + (d : ℝ) * Real.goldenRatio) =
            (a : ℝ) * (c : ℝ) + ((a : ℝ) * (d : ℝ) + (b : ℝ) * (c : ℝ)) * Real.goldenRatio +
              (b : ℝ) * (d : ℝ) * Real.goldenRatio ^ 2 := by ring
        _ = (a : ℝ) * (c : ℝ) + (b : ℝ) * (d : ℝ) +
            ((a : ℝ) * (d : ℝ) + (b : ℝ) * (c : ℝ) + (b : ℝ) * (d : ℝ)) * Real.goldenRatio := by
          rw [goldenRatio_sq]; ring
  · rintro ⟨a, b, rfl⟩
    exact add_mul_goldenRatio_mem_goldenIntSubring a b

/-- Every element `x ∈ ℤ[φ]` admits a unique pair `(a, b) : ℤ × ℤ` such that
`x = a + b * φ`. -/
theorem existsUnique_int_coords_of_mem_goldenIntSubring {x : ℝ} (hx : x ∈ goldenIntSubring) :
    ∃! p : ℤ × ℤ, x = (p.1 : ℝ) + (p.2 : ℝ) * Real.goldenRatio := by
  obtain ⟨a, b, rfl⟩ := mem_goldenIntSubring_iff.mp hx
  refine ⟨(a, b), rfl, ?_⟩
  rintro ⟨a', b'⟩ h
  obtain ⟨rfl, rfl⟩ := add_mul_goldenRatio_eq_iff.mp h.symm
  rfl

/-- The unique constant-term integer coordinate `a` in the decomposition `z = a + b * φ` of
`z ∈ ℤ[φ]`. -/
noncomputable def goldenIntCoordA (z : goldenIntSubring) : ℤ :=
  (existsUnique_int_coords_of_mem_goldenIntSubring z.2).choose.1

/-- The unique `φ`-coefficient integer coordinate `b` in the decomposition `z = a + b * φ` of
`z ∈ ℤ[φ]`. -/
noncomputable def goldenIntCoordB (z : goldenIntSubring) : ℤ :=
  (existsUnique_int_coords_of_mem_goldenIntSubring z.2).choose.2

/-- Unfolding identity for `PaperLib.Real.goldenIntCoordA`. -/
theorem goldenIntCoordA_def (z : goldenIntSubring) :
    goldenIntCoordA z = (existsUnique_int_coords_of_mem_goldenIntSubring z.2).choose.1 := by
  rfl

/-- Unfolding identity for `PaperLib.Real.goldenIntCoordB`. -/
theorem goldenIntCoordB_def (z : goldenIntSubring) :
    goldenIntCoordB z = (existsUnique_int_coords_of_mem_goldenIntSubring z.2).choose.2 := by
  rfl

/-- Every `z : goldenIntSubring` expands in `ℝ` as
`goldenIntCoordA z + goldenIntCoordB z * φ`. -/
theorem goldenIntSubring_coe_eq_coords (z : goldenIntSubring) :
    (z : ℝ) = (goldenIntCoordA z : ℝ) + (goldenIntCoordB z : ℝ) * Real.goldenRatio :=
  (existsUnique_int_coords_of_mem_goldenIntSubring z.2).choose_spec.1

/-- Two elements of `ℤ[φ]` are equal if and only if both of their `ℤ`-coordinates agree. -/
theorem goldenIntSubring_ext_iff {z w : goldenIntSubring} :
    z = w ↔ goldenIntCoordA z = goldenIntCoordA w ∧ goldenIntCoordB z = goldenIntCoordB w := by
  rw [Subtype.ext_iff, goldenIntSubring_coe_eq_coords z, goldenIntSubring_coe_eq_coords w,
    add_mul_goldenRatio_eq_iff]

/-- Extracting `goldenIntCoordA` from an explicit `ℤ`-linear combination `a + b * φ`. -/
@[simp, grind =]
theorem goldenIntCoordA_mk_add_mul (a b : ℤ)
    (h : (a : ℝ) + (b : ℝ) * Real.goldenRatio ∈ goldenIntSubring) :
    goldenIntCoordA ⟨(a : ℝ) + (b : ℝ) * Real.goldenRatio, h⟩ = a :=
  (add_mul_goldenRatio_eq_iff.mp
    (goldenIntSubring_coe_eq_coords ⟨(a : ℝ) + (b : ℝ) * Real.goldenRatio, h⟩).symm).1

/-- Extracting `goldenIntCoordB` from an explicit `ℤ`-linear combination `a + b * φ`. -/
@[simp, grind =]
theorem goldenIntCoordB_mk_add_mul (a b : ℤ)
    (h : (a : ℝ) + (b : ℝ) * Real.goldenRatio ∈ goldenIntSubring) :
    goldenIntCoordB ⟨(a : ℝ) + (b : ℝ) * Real.goldenRatio, h⟩ = b :=
  (add_mul_goldenRatio_eq_iff.mp
    (goldenIntSubring_coe_eq_coords ⟨(a : ℝ) + (b : ℝ) * Real.goldenRatio, h⟩).symm).2

/-- The constant coordinate of an integer cast `m : ℤ[φ]` is `m`. -/
@[simp, grind =]
theorem goldenIntCoordA_intCast (m : ℤ) : goldenIntCoordA (m : goldenIntSubring) = m := by
  have hm : (m : goldenIntSubring) =
      ⟨(m : ℝ) + (0 : ℤ) * Real.goldenRatio, add_mul_goldenRatio_mem_goldenIntSubring m 0⟩ := by
    ext
    simp
  rw [hm, goldenIntCoordA_mk_add_mul]

/-- The `φ`-coordinate of an integer cast `m : ℤ[φ]` is `0`. -/
@[simp, grind =]
theorem goldenIntCoordB_intCast (m : ℤ) : goldenIntCoordB (m : goldenIntSubring) = 0 := by
  have hm : (m : goldenIntSubring) =
      ⟨(m : ℝ) + (0 : ℤ) * Real.goldenRatio, add_mul_goldenRatio_mem_goldenIntSubring m 0⟩ := by
    ext
    simp
  rw [hm, goldenIntCoordB_mk_add_mul]

@[simp, grind =]
theorem goldenIntCoordA_zero : goldenIntCoordA 0 = 0 := by
  simpa using goldenIntCoordA_intCast 0

@[simp, grind =]
theorem goldenIntCoordB_zero : goldenIntCoordB 0 = 0 := by
  simpa using goldenIntCoordB_intCast 0

@[simp, grind =]
theorem goldenIntCoordA_one : goldenIntCoordA 1 = 1 := by
  simpa using goldenIntCoordA_intCast 1

@[simp, grind =]
theorem goldenIntCoordB_one : goldenIntCoordB 1 = 0 := by
  simpa using goldenIntCoordB_intCast 1

@[simp, grind =]
theorem goldenIntCoordA_natCast (n : ℕ) : goldenIntCoordA (n : goldenIntSubring) = n := by
  simpa using goldenIntCoordA_intCast (n : ℤ)

@[simp, grind =]
theorem goldenIntCoordB_natCast (n : ℕ) : goldenIntCoordB (n : goldenIntSubring) = 0 := by
  simpa using goldenIntCoordB_intCast (n : ℤ)

@[simp, grind =]
theorem goldenIntCoordA_goldenRatio :
    goldenIntCoordA ⟨Real.goldenRatio, goldenRatio_mem_goldenIntSubring⟩ = 0 := by
  have hφ : (⟨Real.goldenRatio, goldenRatio_mem_goldenIntSubring⟩ : goldenIntSubring) =
      ⟨(0 : ℤ) + (1 : ℤ) * Real.goldenRatio, add_mul_goldenRatio_mem_goldenIntSubring 0 1⟩ := by
    ext
    simp
  rw [hφ, goldenIntCoordA_mk_add_mul]

@[simp, grind =]
theorem goldenIntCoordB_goldenRatio :
    goldenIntCoordB ⟨Real.goldenRatio, goldenRatio_mem_goldenIntSubring⟩ = 1 := by
  have hφ : (⟨Real.goldenRatio, goldenRatio_mem_goldenIntSubring⟩ : goldenIntSubring) =
      ⟨(0 : ℤ) + (1 : ℤ) * Real.goldenRatio, add_mul_goldenRatio_mem_goldenIntSubring 0 1⟩ := by
    ext
    simp
  rw [hφ, goldenIntCoordB_mk_add_mul]

private theorem goldenIntCoord_add_eq (z w : goldenIntSubring) :
    ((z + w : goldenIntSubring) : ℝ) =
      ((goldenIntCoordA z + goldenIntCoordA w : ℤ) : ℝ) +
        ((goldenIntCoordB z + goldenIntCoordB w : ℤ) : ℝ) * Real.goldenRatio := by
  rw [Subring.coe_add, goldenIntSubring_coe_eq_coords z, goldenIntSubring_coe_eq_coords w]
  push_cast
  ring

@[simp, grind =]
theorem goldenIntCoordA_add (z w : goldenIntSubring) :
    goldenIntCoordA (z + w) = goldenIntCoordA z + goldenIntCoordA w :=
  (add_mul_goldenRatio_eq_iff.mp
    ((goldenIntSubring_coe_eq_coords (z + w)).symm.trans (goldenIntCoord_add_eq z w))).1

@[simp, grind =]
theorem goldenIntCoordB_add (z w : goldenIntSubring) :
    goldenIntCoordB (z + w) = goldenIntCoordB z + goldenIntCoordB w :=
  (add_mul_goldenRatio_eq_iff.mp
    ((goldenIntSubring_coe_eq_coords (z + w)).symm.trans (goldenIntCoord_add_eq z w))).2

private theorem goldenIntCoord_neg_eq (z : goldenIntSubring) :
    ((-z : goldenIntSubring) : ℝ) =
      ((-goldenIntCoordA z : ℤ) : ℝ) + ((-goldenIntCoordB z : ℤ) : ℝ) * Real.goldenRatio := by
  rw [NegMemClass.coe_neg, goldenIntSubring_coe_eq_coords z]
  push_cast
  ring

@[simp, grind =]
theorem goldenIntCoordA_neg (z : goldenIntSubring) :
    goldenIntCoordA (-z) = -goldenIntCoordA z :=
  (add_mul_goldenRatio_eq_iff.mp
    ((goldenIntSubring_coe_eq_coords (-z)).symm.trans (goldenIntCoord_neg_eq z))).1

@[simp, grind =]
theorem goldenIntCoordB_neg (z : goldenIntSubring) :
    goldenIntCoordB (-z) = -goldenIntCoordB z :=
  (add_mul_goldenRatio_eq_iff.mp
    ((goldenIntSubring_coe_eq_coords (-z)).symm.trans (goldenIntCoord_neg_eq z))).2

@[simp, grind =]
theorem goldenIntCoordA_sub (z w : goldenIntSubring) :
    goldenIntCoordA (z - w) = goldenIntCoordA z - goldenIntCoordA w := by
  rw [sub_eq_add_neg, goldenIntCoordA_add, goldenIntCoordA_neg, ← sub_eq_add_neg]

@[simp, grind =]
theorem goldenIntCoordB_sub (z w : goldenIntSubring) :
    goldenIntCoordB (z - w) = goldenIntCoordB z - goldenIntCoordB w := by
  rw [sub_eq_add_neg, goldenIntCoordB_add, goldenIntCoordB_neg, ← sub_eq_add_neg]

private theorem goldenIntCoord_mul_eq (z w : goldenIntSubring) :
    ((z * w : goldenIntSubring) : ℝ) =
      ((goldenIntCoordA z * goldenIntCoordA w + goldenIntCoordB z * goldenIntCoordB w : ℤ) : ℝ) +
        ((goldenIntCoordA z * goldenIntCoordB w + goldenIntCoordB z * goldenIntCoordA w +
            goldenIntCoordB z * goldenIntCoordB w : ℤ) : ℝ) * Real.goldenRatio := by
  rw [Subring.coe_mul, goldenIntSubring_coe_eq_coords z, goldenIntSubring_coe_eq_coords w]
  push_cast
  calc
    ((goldenIntCoordA z : ℝ) + (goldenIntCoordB z : ℝ) * Real.goldenRatio) *
        ((goldenIntCoordA w : ℝ) + (goldenIntCoordB w : ℝ) * Real.goldenRatio) =
        (goldenIntCoordA z : ℝ) * (goldenIntCoordA w : ℝ) +
          ((goldenIntCoordA z : ℝ) * (goldenIntCoordB w : ℝ) +
            (goldenIntCoordB z : ℝ) * (goldenIntCoordA w : ℝ)) * Real.goldenRatio +
          (goldenIntCoordB z : ℝ) * (goldenIntCoordB w : ℝ) * Real.goldenRatio ^ 2 := by ring
    _ = _ := by rw [goldenRatio_sq]; ring

@[simp, grind =]
theorem goldenIntCoordA_mul (z w : goldenIntSubring) :
    goldenIntCoordA (z * w) =
      goldenIntCoordA z * goldenIntCoordA w + goldenIntCoordB z * goldenIntCoordB w :=
  (add_mul_goldenRatio_eq_iff.mp
    ((goldenIntSubring_coe_eq_coords (z * w)).symm.trans (goldenIntCoord_mul_eq z w))).1

@[simp, grind =]
theorem goldenIntCoordB_mul (z w : goldenIntSubring) :
    goldenIntCoordB (z * w) =
      goldenIntCoordA z * goldenIntCoordB w + goldenIntCoordB z * goldenIntCoordA w +
        goldenIntCoordB z * goldenIntCoordB w :=
  (add_mul_goldenRatio_eq_iff.mp
    ((goldenIntSubring_coe_eq_coords (z * w)).symm.trans (goldenIntCoord_mul_eq z w))).2

/-! ### Galois conjugation and integral trace -/

/-- The Galois conjugation ring homomorphism `σ : ℤ[φ] →+* ℝ` sending `a + b * φ` to
`a + b * ψ`. -/
noncomputable def goldenIntConj : goldenIntSubring →+* ℝ where
  toFun z := (goldenIntCoordA z : ℝ) + (goldenIntCoordB z : ℝ) * Real.goldenConj
  map_one' := by simp
  map_mul' z w := by
    simp only [goldenIntCoordA_mul, goldenIntCoordB_mul, Int.cast_add, Int.cast_mul]
    calc
      (goldenIntCoordA z : ℝ) * (goldenIntCoordA w : ℝ) +
          (goldenIntCoordB z : ℝ) * (goldenIntCoordB w : ℝ) +
          ((goldenIntCoordA z : ℝ) * (goldenIntCoordB w : ℝ) +
            (goldenIntCoordB z : ℝ) * (goldenIntCoordA w : ℝ) +
            (goldenIntCoordB z : ℝ) * (goldenIntCoordB w : ℝ)) * Real.goldenConj =
        (goldenIntCoordA z : ℝ) * (goldenIntCoordA w : ℝ) +
          ((goldenIntCoordA z : ℝ) * (goldenIntCoordB w : ℝ) +
            (goldenIntCoordB z : ℝ) * (goldenIntCoordA w : ℝ)) * Real.goldenConj +
          (goldenIntCoordB z : ℝ) * (goldenIntCoordB w : ℝ) * (Real.goldenConj + 1) := by ring
      _ = ((goldenIntCoordA z : ℝ) + (goldenIntCoordB z : ℝ) * Real.goldenConj) *
          ((goldenIntCoordA w : ℝ) + (goldenIntCoordB w : ℝ) * Real.goldenConj) := by
        rw [← goldenConj_sq]; ring
  map_zero' := by simp
  map_add' z w := by
    simp only [goldenIntCoordA_add, goldenIntCoordB_add, Int.cast_add]
    ring

/-- Unfolding formula for `PaperLib.Real.goldenIntConj` in terms of `ℤ`-coordinates and
`Real.goldenConj`. -/
theorem goldenIntConj_def (z : goldenIntSubring) :
    goldenIntConj z = (goldenIntCoordA z : ℝ) + (goldenIntCoordB z : ℝ) * Real.goldenConj := by
  rfl

/-- Evaluating `goldenIntConj` on an explicit `ℤ`-linear combination `a + b * φ` gives
`a + b * ψ`. -/
@[simp, grind =]
theorem goldenIntConj_mk_add_mul (a b : ℤ)
    (h : (a : ℝ) + (b : ℝ) * Real.goldenRatio ∈ goldenIntSubring) :
    goldenIntConj ⟨(a : ℝ) + (b : ℝ) * Real.goldenRatio, h⟩ =
      (a : ℝ) + (b : ℝ) * Real.goldenConj := by
  rw [goldenIntConj_def, goldenIntCoordA_mk_add_mul, goldenIntCoordB_mk_add_mul]

/-- Galois conjugation `σ : ℤ[φ] →+* ℝ` fixes every integer `m : ℤ`. -/
theorem goldenIntConj_intCast (m : ℤ) : goldenIntConj (m : goldenIntSubring) = (m : ℝ) :=
  map_intCast goldenIntConj m

/-- Galois conjugation `σ : ℤ[φ] →+* ℝ` fixes every natural number `n : ℕ`. -/
theorem goldenIntConj_natCast (n : ℕ) : goldenIntConj (n : goldenIntSubring) = (n : ℝ) :=
  map_natCast goldenIntConj n

/-- Galois conjugation sends `φ` to `ψ`. -/
@[simp, grind =]
theorem goldenIntConj_goldenRatio :
    goldenIntConj ⟨Real.goldenRatio, goldenRatio_mem_goldenIntSubring⟩ = Real.goldenConj := by
  rw [goldenIntConj_def, goldenIntCoordA_goldenRatio, goldenIntCoordB_goldenRatio]
  simp

/-- Galois conjugation sends `φ⁻¹` to `ψ⁻¹`. -/
@[grind =]
theorem goldenIntConj_inv_goldenRatio :
    goldenIntConj ⟨Real.goldenRatio⁻¹, inv_goldenRatio_mem_goldenIntSubring⟩ =
      Real.goldenConj⁻¹ := by
  have hinv : (⟨Real.goldenRatio⁻¹, inv_goldenRatio_mem_goldenIntSubring⟩ : goldenIntSubring) =
      ⟨(-1 : ℤ) + (1 : ℤ) * Real.goldenRatio, add_mul_goldenRatio_mem_goldenIntSubring (-1) 1⟩ := by
    refine Subtype.ext ?_
    change Real.goldenRatio⁻¹ = ((-1 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) * Real.goldenRatio
    rw [inv_goldenRatio_eq_sub_one]
    push_cast
    ring
  rw [hinv, goldenIntConj_mk_add_mul, inv_goldenConj, ← one_sub_goldenRatio]
  push_cast
  ring

/-- The Galois conjugation homomorphism `σ : ℤ[φ] →+* ℝ` is injective. -/
theorem goldenIntConj_injective : Function.Injective goldenIntConj := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  rw [goldenIntConj_def, add_mul_goldenConj_eq_zero_iff] at hz
  ext
  rw [goldenIntSubring_coe_eq_coords, hz.1, hz.2]
  simp

/-- For `z ∈ ℤ[φ]`, `goldenIntConj z = 0` if and only if `z = 0`. -/
@[simp, grind =]
theorem goldenIntConj_eq_zero_iff {z : goldenIntSubring} : goldenIntConj z = 0 ↔ z = 0 :=
  map_eq_zero_iff goldenIntConj goldenIntConj_injective

/-- Galois conjugation sends every integer power `φ ^ k` (`k ∈ ℤ`) to `ψ ^ k`. -/
@[simp, grind =]
theorem goldenIntConj_zpow (k : ℤ) :
    goldenIntConj ⟨Real.goldenRatio ^ k, goldenRatio_zpow_mem_goldenIntSubring k⟩ =
      Real.goldenConj ^ k := by
  have hpow (n : ℕ) :
      goldenIntConj ⟨Real.goldenRatio ^ n,
          goldenIntSubring.pow_mem goldenRatio_mem_goldenIntSubring n⟩ =
        Real.goldenConj ^ n := by
    have hmk :
        (⟨Real.goldenRatio ^ n,
            goldenIntSubring.pow_mem goldenRatio_mem_goldenIntSubring n⟩ : goldenIntSubring) =
          (⟨Real.goldenRatio, goldenRatio_mem_goldenIntSubring⟩ : goldenIntSubring) ^ n := by
      ext
      rfl
    rw [hmk, map_pow, goldenIntConj_goldenRatio]
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · simp_rw [zpow_natCast]
    exact hpow n
  · have hmul :
        (⟨Real.goldenRatio ^ (-(n : ℤ)), goldenRatio_zpow_mem_goldenIntSubring (-(n : ℤ))⟩ :
            goldenIntSubring) *
          ⟨Real.goldenRatio ^ n,
            goldenIntSubring.pow_mem goldenRatio_mem_goldenIntSubring n⟩ = 1 := by
      ext
      simp only [Subring.coe_mul, OneMemClass.coe_one, zpow_neg, zpow_natCast]
      exact inv_mul_cancel₀ (pow_ne_zero n goldenRatio_ne_zero)
    have hconj := congrArg goldenIntConj hmul
    rw [map_mul, map_one, hpow n] at hconj
    refine mul_right_cancel₀ (pow_ne_zero n goldenConj_ne_zero) ?_
    rw [hconj, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero n goldenConj_ne_zero)]

/-- The integral trace `2 * a + b ∈ ℤ` of an element `z = a + b * φ ∈ ℤ[φ]`. -/
noncomputable def goldenIntTrace (z : goldenIntSubring) : ℤ :=
  2 * goldenIntCoordA z + goldenIntCoordB z

/-- Unfolding identity for `PaperLib.Real.goldenIntTrace`. -/
theorem goldenIntTrace_def (z : goldenIntSubring) :
    goldenIntTrace z = 2 * goldenIntCoordA z + goldenIntCoordB z := by
  rfl

/-- Cast to `ℝ`, the integral trace `goldenIntTrace z` equals `(z : ℝ) + goldenIntConj z`. -/
theorem coe_goldenIntTrace (z : goldenIntSubring) :
    (goldenIntTrace z : ℝ) = (z : ℝ) + goldenIntConj z := by
  rw [goldenIntTrace_def, goldenIntSubring_coe_eq_coords, goldenIntConj_def]
  push_cast
  calc
    2 * (goldenIntCoordA z : ℝ) + (goldenIntCoordB z : ℝ) =
        2 * (goldenIntCoordA z : ℝ) +
          (goldenIntCoordB z : ℝ) * (Real.goldenRatio + Real.goldenConj) := by
      rw [goldenRatio_add_goldenConj, mul_one]
    _ = (goldenIntCoordA z : ℝ) + (goldenIntCoordB z : ℝ) * Real.goldenRatio +
        ((goldenIntCoordA z : ℝ) + (goldenIntCoordB z : ℝ) * Real.goldenConj) := by ring

@[simp, grind =]
theorem goldenIntTrace_mk_add_mul (a b : ℤ)
    (h : (a : ℝ) + (b : ℝ) * Real.goldenRatio ∈ goldenIntSubring) :
    goldenIntTrace ⟨(a : ℝ) + (b : ℝ) * Real.goldenRatio, h⟩ = 2 * a + b := by
  rw [goldenIntTrace_def, goldenIntCoordA_mk_add_mul, goldenIntCoordB_mk_add_mul]

/-- The integral trace of `φ` in `ℤ[φ]` equals `1`. -/
@[simp, grind =]
theorem goldenIntTrace_goldenRatio :
    goldenIntTrace ⟨Real.goldenRatio, goldenRatio_mem_goldenIntSubring⟩ = 1 := by
  rw [goldenIntTrace_def, goldenIntCoordA_goldenRatio, goldenIntCoordB_goldenRatio]
  ring

@[simp, grind =]
theorem goldenIntTrace_zero : goldenIntTrace 0 = 0 := by
  rw [goldenIntTrace_def, goldenIntCoordA_zero, goldenIntCoordB_zero]
  ring

@[simp, grind =]
theorem goldenIntTrace_one : goldenIntTrace 1 = 2 := by
  rw [goldenIntTrace_def, goldenIntCoordA_one, goldenIntCoordB_one]
  ring

@[simp, grind =]
theorem goldenIntTrace_intCast (m : ℤ) : goldenIntTrace (m : goldenIntSubring) = 2 * m := by
  rw [goldenIntTrace_def, goldenIntCoordA_intCast, goldenIntCoordB_intCast, add_zero]

@[simp, grind =]
theorem goldenIntTrace_natCast (n : ℕ) : goldenIntTrace (n : goldenIntSubring) = 2 * (n : ℤ) := by
  rw [goldenIntTrace_def, goldenIntCoordA_natCast, goldenIntCoordB_natCast, add_zero]

@[simp, grind =]
theorem goldenIntTrace_add (z w : goldenIntSubring) :
    goldenIntTrace (z + w) = goldenIntTrace z + goldenIntTrace w := by
  rw [goldenIntTrace_def, goldenIntCoordA_add, goldenIntCoordB_add, goldenIntTrace_def,
    goldenIntTrace_def]
  ring

@[simp, grind =]
theorem goldenIntTrace_neg (z : goldenIntSubring) : goldenIntTrace (-z) = -goldenIntTrace z := by
  rw [goldenIntTrace_def, goldenIntCoordA_neg, goldenIntCoordB_neg, goldenIntTrace_def]
  ring

@[simp, grind =]
theorem goldenIntTrace_sub (z w : goldenIntSubring) :
    goldenIntTrace (z - w) = goldenIntTrace z - goldenIntTrace w := by
  rw [sub_eq_add_neg, goldenIntTrace_add, goldenIntTrace_neg, ← sub_eq_add_neg]

/-! ### Norm integrality and unit lower bound -/

/-- The integral norm `a ^ 2 + a * b - b ^ 2 ∈ ℤ` of an element `z = a + b * φ ∈ ℤ[φ]`. -/
noncomputable def goldenIntNorm (z : goldenIntSubring) : ℤ :=
  goldenIntCoordA z ^ 2 + goldenIntCoordA z * goldenIntCoordB z - goldenIntCoordB z ^ 2

/-- Unfolding identity for `PaperLib.Real.goldenIntNorm`. -/
theorem goldenIntNorm_def (z : goldenIntSubring) :
    goldenIntNorm z =
      goldenIntCoordA z ^ 2 + goldenIntCoordA z * goldenIntCoordB z - goldenIntCoordB z ^ 2 := by
  rfl

/-- Cast to `ℝ`, the integral norm `goldenIntNorm z` equals `(z : ℝ) * goldenIntConj z`. -/
theorem coe_goldenIntNorm (z : goldenIntSubring) :
    (goldenIntNorm z : ℝ) = (z : ℝ) * goldenIntConj z := by
  rw [goldenIntNorm_def, goldenIntSubring_coe_eq_coords, goldenIntConj_def]
  push_cast
  calc
    (goldenIntCoordA z : ℝ) ^ 2 + (goldenIntCoordA z : ℝ) * (goldenIntCoordB z : ℝ) -
        (goldenIntCoordB z : ℝ) ^ 2 =
      (goldenIntCoordA z : ℝ) ^ 2 +
        (goldenIntCoordA z : ℝ) * (goldenIntCoordB z : ℝ) *
          (Real.goldenRatio + Real.goldenConj) +
        (goldenIntCoordB z : ℝ) ^ 2 * (Real.goldenRatio * Real.goldenConj) := by
      rw [goldenRatio_add_goldenConj, goldenRatio_mul_goldenConj]
      ring
    _ = ((goldenIntCoordA z : ℝ) + (goldenIntCoordB z : ℝ) * Real.goldenRatio) *
        ((goldenIntCoordA z : ℝ) + (goldenIntCoordB z : ℝ) * Real.goldenConj) := by ring

/-- Explicit quadratic-form formula for `goldenIntNorm` on `a + b * φ`. -/
@[simp, grind =]
theorem goldenIntNorm_mk_add_mul (a b : ℤ)
    (h : (a : ℝ) + (b : ℝ) * Real.goldenRatio ∈ goldenIntSubring) :
    goldenIntNorm ⟨(a : ℝ) + (b : ℝ) * Real.goldenRatio, h⟩ = a ^ 2 + a * b - b ^ 2 := by
  rw [goldenIntNorm_def, goldenIntCoordA_mk_add_mul, goldenIntCoordB_mk_add_mul]

/-- The integral norm of `φ` in `ℤ[φ]` equals `-1`, witnessing sharpness of the unit lower bound
`1 ≤ |goldenIntNorm z|`. -/
@[simp, grind =]
theorem goldenIntNorm_goldenRatio :
    goldenIntNorm ⟨Real.goldenRatio, goldenRatio_mem_goldenIntSubring⟩ = -1 := by
  rw [goldenIntNorm_def, goldenIntCoordA_goldenRatio, goldenIntCoordB_goldenRatio]
  ring

@[simp, grind =]
theorem goldenIntNorm_zero : goldenIntNorm 0 = 0 := by
  rw [goldenIntNorm_def, goldenIntCoordA_zero, goldenIntCoordB_zero]
  ring

@[simp, grind =]
theorem goldenIntNorm_one : goldenIntNorm 1 = 1 := by
  rw [goldenIntNorm_def, goldenIntCoordA_one, goldenIntCoordB_one]
  ring

@[simp, grind =]
theorem goldenIntNorm_intCast (m : ℤ) : goldenIntNorm (m : goldenIntSubring) = m ^ 2 := by
  rw [goldenIntNorm_def, goldenIntCoordA_intCast, goldenIntCoordB_intCast]
  ring

@[simp, grind =]
theorem goldenIntNorm_natCast (n : ℕ) : goldenIntNorm (n : goldenIntSubring) = (n : ℤ) ^ 2 := by
  rw [goldenIntNorm_def, goldenIntCoordA_natCast, goldenIntCoordB_natCast]
  ring

@[simp, grind =]
theorem goldenIntNorm_neg (z : goldenIntSubring) : goldenIntNorm (-z) = goldenIntNorm z := by
  rw [goldenIntNorm_def, goldenIntCoordA_neg, goldenIntCoordB_neg, goldenIntNorm_def]
  ring

/-- The integral norm on `ℤ[φ]` is multiplicative. -/
@[simp, grind =]
theorem goldenIntNorm_mul (z w : goldenIntSubring) :
    goldenIntNorm (z * w) = goldenIntNorm z * goldenIntNorm w := by
  apply Int.cast_injective (α := ℝ)
  push_cast
  rw [coe_goldenIntNorm, coe_goldenIntNorm, coe_goldenIntNorm, Subring.coe_mul, map_mul]
  ring

@[simp, grind =]
theorem goldenIntNorm_pow (z : goldenIntSubring) (n : ℕ) :
    goldenIntNorm (z ^ n) = goldenIntNorm z ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, goldenIntNorm_mul, ih, pow_succ]

/-- For `z ∈ ℤ[φ]`, `goldenIntNorm z = 0` if and only if `z = 0`. -/
@[simp, grind =]
theorem goldenIntNorm_eq_zero_iff {z : goldenIntSubring} : goldenIntNorm z = 0 ↔ z = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ goldenIntNorm_zero⟩
  have hcoe : ((goldenIntNorm z : ℤ) : ℝ) = 0 := by exact_mod_cast h
  rw [coe_goldenIntNorm, mul_eq_zero] at hcoe
  rcases hcoe with hz | hσz
  · exact Subtype.ext hz
  · exact goldenIntConj_eq_zero_iff.mp hσz

/-- Every integer power `φ ^ k` (`k ∈ ℤ`) has unit integral norm `|goldenIntNorm (φ ^ k)| = 1`. -/
@[simp, grind =]
theorem abs_goldenIntNorm_zpow (k : ℤ) :
    |goldenIntNorm ⟨Real.goldenRatio ^ k, goldenRatio_zpow_mem_goldenIntSubring k⟩| = 1 := by
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_abs, Int.cast_one, coe_goldenIntNorm, goldenIntConj_zpow]
  have hprod :
      Real.goldenRatio ^ k * Real.goldenConj ^ k = (Real.goldenRatio * Real.goldenConj) ^ k :=
    (mul_zpow Real.goldenRatio Real.goldenConj k).symm
  change |Real.goldenRatio ^ k * Real.goldenConj ^ k| = 1
  rw [hprod, goldenRatio_mul_goldenConj]
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg <;> simp

/-- Every nonzero element `z ∈ ℤ[φ]` has nonzero integral norm, hence satisfies
`1 ≤ |goldenIntNorm z|`. -/
theorem one_le_abs_goldenIntNorm {z : goldenIntSubring} (hz : z ≠ 0) :
    1 ≤ |goldenIntNorm z| :=
  Int.one_le_abs (goldenIntNorm_eq_zero_iff.not.mpr hz)

/-- Every nonzero element `z ∈ ℤ[φ]` satisfies `1 ≤ |(z : ℝ) * goldenIntConj z|`. -/
theorem one_le_abs_mul_goldenIntConj {z : goldenIntSubring} (hz : z ≠ 0) :
    1 ≤ |(z : ℝ) * goldenIntConj z| := by
  rw [← coe_goldenIntNorm, ← Int.cast_abs]
  exact_mod_cast one_le_abs_goldenIntNorm hz

/-! ### Finiteness of bounded-conjugate subsets -/

/-- For every real bound `C : ℝ`, the set of elements `z ∈ ℤ[φ]` satisfying `|(z : ℝ)| ≤ C` and
`|goldenIntConj z| ≤ C` is finite. -/
theorem finite_goldenIntSubring_of_abs_le (C : ℝ) :
    {z : goldenIntSubring | |(z : ℝ)| ≤ C ∧ |goldenIntConj z| ≤ C}.Finite := by
  by_cases hC : C < 0
  · refine Set.Finite.subset Set.finite_empty ?_
    rintro z ⟨hz, _⟩
    linarith [abs_nonneg (z : ℝ)]
  · push Not at hC
    let N : ℕ := ⌈5 * C⌉₊
    let box : Set (ℤ × ℤ) :=
      ((Finset.Icc (-(N : ℤ)) (N : ℤ)).product (Finset.Icc (-(N : ℤ)) (N : ℤ)) : Set (ℤ × ℤ))
    let coords : goldenIntSubring → ℤ × ℤ := fun z ↦ (goldenIntCoordA z, goldenIntCoordB z)
    have hcoords_inj : Function.Injective coords := by
      intro z w hzw
      exact goldenIntSubring_ext_iff.mpr ⟨congrArg Prod.fst hzw, congrArg Prod.snd hzw⟩
    have himg : coords '' {z : goldenIntSubring | |(z : ℝ)| ≤ C ∧ |goldenIntConj z| ≤ C} ⊆ box := by
      rintro _ ⟨z, ⟨hz, hσz⟩, rfl⟩
      have hsub : (goldenIntCoordB z : ℝ) * √5 = (z : ℝ) - goldenIntConj z := by
        rw [goldenIntSubring_coe_eq_coords z, goldenIntConj_def z, ← goldenRatio_sub_goldenConj]
        ring
      have hsqrt5_ge_one : (1 : ℝ) ≤ √5 := by
        rw [← sqrt_one]
        exact sqrt_le_sqrt (by norm_num)
      have hb_abs : |(goldenIntCoordB z : ℝ)| ≤ 2 * C := by
        have h1 : |(goldenIntCoordB z : ℝ)| * 1 ≤ |(goldenIntCoordB z : ℝ)| * √5 :=
          mul_le_mul_of_nonneg_left hsqrt5_ge_one (abs_nonneg _)
        have h2 : |(goldenIntCoordB z : ℝ)| * √5 = |(z : ℝ) - goldenIntConj z| := by
          rw [← abs_of_nonneg (sqrt_nonneg 5), ← abs_mul, hsub]
        have h3 : |(z : ℝ) - goldenIntConj z| ≤ |(z : ℝ)| + |goldenIntConj z| :=
          abs_sub (z : ℝ) (goldenIntConj z)
        linarith
      have ha_abs : |(goldenIntCoordA z : ℝ)| ≤ 5 * C := by
        have ha_eq : (goldenIntCoordA z : ℝ) =
            (z : ℝ) - (goldenIntCoordB z : ℝ) * Real.goldenRatio := by
          linarith [goldenIntSubring_coe_eq_coords z]
        have h1 : |(goldenIntCoordA z : ℝ)| ≤
            |(z : ℝ)| + |(goldenIntCoordB z : ℝ) * Real.goldenRatio| := by
          rw [ha_eq]
          exact abs_sub (z : ℝ) ((goldenIntCoordB z : ℝ) * Real.goldenRatio)
        have h2 : |(goldenIntCoordB z : ℝ) * Real.goldenRatio| ≤ 4 * C := by
          rw [abs_mul, abs_of_pos goldenRatio_pos]
          nlinarith [goldenRatio_lt_two, abs_nonneg (goldenIntCoordB z : ℝ)]
        linarith
      have hN : 5 * C ≤ (N : ℝ) := Nat.le_ceil (5 * C)
      have ha_bound : (-(N : ℤ) : ℝ) ≤ (goldenIntCoordA z : ℝ) ∧
          (goldenIntCoordA z : ℝ) ≤ ((N : ℤ) : ℝ) := by
        push_cast
        exact abs_le.mp (ha_abs.trans hN)
      have hb_bound : (-(N : ℤ) : ℝ) ≤ (goldenIntCoordB z : ℝ) ∧
          (goldenIntCoordB z : ℝ) ≤ ((N : ℤ) : ℝ) := by
        push_cast
        exact abs_le.mp (by linarith)
      have ha_mem : goldenIntCoordA z ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) :=
        Finset.mem_Icc.mpr ⟨by exact_mod_cast ha_bound.1, by exact_mod_cast ha_bound.2⟩
      have hb_mem : goldenIntCoordB z ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) :=
        Finset.mem_Icc.mpr ⟨by exact_mod_cast hb_bound.1, by exact_mod_cast hb_bound.2⟩
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨ha_mem, hb_mem⟩)
    exact Set.Finite.of_finite_image (Finset.finite_toSet _ |>.subset himg) hcoords_inj.injOn

end PaperLib.Real

end
