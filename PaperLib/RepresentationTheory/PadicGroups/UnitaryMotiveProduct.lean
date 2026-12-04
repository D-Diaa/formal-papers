module

public import PaperLib.RepresentationTheory.PadicGroups.ParahoricHaarIndex
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Instances.Matrix

/-!
# Gross's Motive of a Unitary Group, Good-Prime Point Counts, and Archimedean Volumes

Constructive formalization of B. H. Gross's Artin–Tate motive
`M_G = ⨁_{j=1}^n ℚ(1 - j) ⊗ η_{E/F}^j` attached to a rank-`n` (`n ≥ 2`) unitary group
`G = U_{E/F}(n)` and its simply connected derived subgroup `SU_{E/F}(n)` (Gross 1997, *Asian J.
Math.* **1**, 208–213, Sections 1–4, Macdonald 1980, *Invent. Math.* **56**, 93–94, and Steinberg
1968, *Endomorphisms of Linear Algebraic Groups*), together with unramified hyperspecial matching
to Prasad's local Tamagawa volume formula (Prasad 1989, Theorem 3.7):

1. **Compact unitary matrix groups, Artin–Tate motives, and principal `𝔰𝔩₂` exponents**:
   Connection to Mathlib's `Matrix.unitaryGroup (Fin n) ℂ` and
   `Matrix.specialUnitaryGroup (Fin n) ℂ` via `ComplexUnitaryGroup`,
   `ComplexSpecialUnitaryGroup`, `complexUnitaryDetHom`, `norm_det_complexUnitaryGroup`,
   `det_complexSpecialUnitaryGroup`, `mem_ker_complexUnitaryDetHom_iff`,
   `isCompact_complexUnitaryGroup`, and `isCompact_complexSpecialUnitaryGroup`, plus unbundled
   motivic structures `TateTwistFactor` and `UnitaryArtinTateMotive` with ground configurations,
   principal `SL₂ → GLₙ(ℂ)` adjoint dimension identities, and parity laws
   `frobeniusSign_pow_even`, `frobeniusSign_pow_odd`, and `motiveTwistSummand_parity_dichotomy`.
2. **Good-prime local Euler factors, point-count identities, and Prasad volume matching**:
   Rational and real local Euler factors, Steinberg finite group orders, Gross's normalized
   point-count identities, exact matching `prasadHyperspecial_eq_inv_motiveLFactorReal` with
   `ParahoricHaarIndex.prasadTamagawaVolumeReal` and
   `ParahoricHaarIndex.unitaryLatticeStabilizerVolumeRat`, norm-one torus splitting, strict
   reciprocal Euler bounds, partial Euler products, and logarithmic decay estimates.
3. **Archimedean compact unitary volume and Gross's Gamma factorization**:
   Barnes superfactorial `barnesSuperfactorial`, Macdonald–Gross volume `compactUnitaryVolume`,
   odd-sphere fibration recurrence and product, `Real.Gamma` motivic matching
   `motivicArchimedeanProduct_eq_compactUnitaryVolume`, derived fiber quotient, and closed-form
   evaluations at `n = 2, 3, 4`.
4. **Sharpness of the Barnes superfactorial and quadratic character twist**:
   Rank-two coincidence versus `n ≥ 3` strict inequality `compactUnitaryVolume_lt_naiveTwoPiPow`
   and `compactUnitaryVolume_eq_naiveTwoPiPow_iff`, and strict separation between inert and split
   local `L`-factors.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.Elementwise

namespace RepresentationTheory.PadicGroups.UnitaryMotiveProduct

/-! ### 1. Compact Unitary Matrix Groups, Artin–Tate Motives, and Principal Exponents -/

/-- The compact archimedean unitary matrix group `U(n) = Matrix.unitaryGroup (Fin n) ℂ`. -/
abbrev ComplexUnitaryGroup (n : ℕ) : Type := Matrix.unitaryGroup (Fin n) ℂ

/-- The compact archimedean special unitary matrix group `SU(n) = Matrix.specialUnitaryGroup (Fin
n) ℂ` (`\label{dn05:ump:def:matrix-unitary}`). -/
abbrev ComplexSpecialUnitaryGroup (n : ℕ) : Type := Matrix.specialUnitaryGroup (Fin n) ℂ

/-- The determinant homomorphism `det : U(n) →* unitary ℂ` into the complex norm-one circle. -/
def complexUnitaryDetHom (n : ℕ) : ComplexUnitaryGroup n →* unitary ℂ where
  toFun U := ⟨(U : Matrix (Fin n) (Fin n) ℂ).det, Matrix.det_of_mem_unitary U.2⟩
  map_one' := by
    ext
    simp
  map_mul' U V := by
    ext
    simp [Matrix.det_mul]

/-- Coercion of `complexUnitaryDetHom n U` to `ℂ` recovers the matrix determinant. -/
@[scoped simp] theorem coe_complexUnitaryDetHom (n : ℕ) (U : ComplexUnitaryGroup n) :
    (complexUnitaryDetHom n U : ℂ) = (U : Matrix (Fin n) (Fin n) ℂ).det := rfl

/-- Every matrix in `ComplexUnitaryGroup n` has complex determinant of norm `1`. -/
theorem norm_det_complexUnitaryGroup (n : ℕ) (U : ComplexUnitaryGroup n) :
    ‖(U : Matrix (Fin n) (Fin n) ℂ).det‖ = 1 := by
  have hmem : (U : Matrix (Fin n) (Fin n) ℂ).det ∈ unitary ℂ := Matrix.det_of_mem_unitary U.2
  have hmul : star (U : Matrix (Fin n) (Fin n) ℂ).det * (U : Matrix (Fin n) (Fin n) ℂ).det = 1 :=
    hmem.1
  have hnorm : ‖star (U : Matrix (Fin n) (Fin n) ℂ).det * (U : Matrix (Fin n) (Fin n) ℂ).det‖ =
      ‖(1 : ℂ)‖ := congrArg norm hmul
  rw [norm_mul, norm_star, norm_one] at hnorm
  have hnonneg : 0 ≤ ‖(U : Matrix (Fin n) (Fin n) ℂ).det‖ := norm_nonneg _
  nlinarith

/-- Every matrix in `ComplexSpecialUnitaryGroup n` has determinant `1`. -/
theorem det_complexSpecialUnitaryGroup (n : ℕ) (S : ComplexSpecialUnitaryGroup n) :
    (S : Matrix (Fin n) (Fin n) ℂ).det = 1 := S.2.2

/-- An element of `ComplexUnitaryGroup n` lies in `ker (complexUnitaryDetHom n)` if and only if its
underlying matrix belongs to `Matrix.specialUnitaryGroup (Fin n) ℂ`
(`\label{dn05:ump:prop:matrix-unitary}`). -/
theorem mem_ker_complexUnitaryDetHom_iff (n : ℕ) (U : ComplexUnitaryGroup n) :
    U ∈ (complexUnitaryDetHom n).ker ↔
      (U : Matrix (Fin n) (Fin n) ℂ) ∈ Matrix.specialUnitaryGroup (Fin n) ℂ := by
  rw [MonoidHom.mem_ker, Subtype.ext_iff, coe_complexUnitaryDetHom, OneMemClass.coe_one]
  rw [Matrix.mem_specialUnitaryGroup_iff]
  exact ⟨fun h => ⟨U.2, h⟩, fun h => h.2⟩

/-- The complex unitary group `Matrix.unitaryGroup (Fin n) ℂ` is a compact subset of `Matrix (Fin
n) (Fin n) ℂ` (`\label{dn05:ump:prop:matrix-unitary}`). -/
theorem isCompact_complexUnitaryGroup (n : ℕ) :
    IsCompact (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have hclosed : IsClosed {A : Matrix (Fin n) (Fin n) ℂ | star A * A = 1} :=
      isClosed_eq (continuous_star.mul continuous_id) continuous_const
    have hset : (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) =
        {A : Matrix (Fin n) (Fin n) ℂ | star A * A = 1} := by
      ext A
      exact Matrix.mem_unitaryGroup_iff'
    rw [hset]
    exact hclosed
  · refine isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩
    intro A hA
    exact entrywise_sup_norm_bound_of_unitary hA

/-- The complex special unitary group `Matrix.specialUnitaryGroup (Fin n) ℂ` is a compact subset of
`Matrix (Fin n) (Fin n) ℂ` (`\label{dn05:ump:prop:matrix-unitary}`). -/
theorem isCompact_complexSpecialUnitaryGroup (n : ℕ) :
    IsCompact (Matrix.specialUnitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) := by
  have hdetClosed : IsClosed {A : Matrix (Fin n) (Fin n) ℂ | A.det = 1} :=
    isClosed_eq continuous_id.matrix_det continuous_const
  have hset : (Matrix.specialUnitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) =
      (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) ∩
        {A : Matrix (Fin n) (Fin n) ℂ | A.det = 1} := by
    ext A
    exact Matrix.mem_specialUnitaryGroup_iff
  rw [hset]
  exact (isCompact_complexUnitaryGroup n).inter_right hdetClosed

/-- A single Artin–Tate summand `ℚ(1 - j) ⊗ η_{E/F}^j` indexed by its fundamental invariant degree
`degree`, Tate twist weight `twistWeight`, and effective Frobenius sign `frobeniusSign`
(`\label{dn05:ump:def:artin-tate-motive}`). -/
structure TateTwistFactor where
  /-- Fundamental invariant degree `j` of the principal `𝔰𝔩₂`-summand. -/
  degree : ℕ
  /-- Tate twist weight `1 - j ∈ ℤ` in `ℚ(1 - j) ⊗ η_{E/F}^j`. -/
  twistWeight : ℤ
  /-- Effective Frobenius sign `η_v^j ∈ {1, -1}` on the summand. -/
  frobeniusSign : ℤ

/-- Unbundled well-formedness predicate for a principal Artin–Tate summand `ℚ(1 - j) ⊗ η^j` with `j
≥ 1`, `twistWeight = 1 - j`, and `frobeniusSign ∈ {1, -1}`
(`\label{dn05:ump:def:artin-tate-motive}`). -/
def IsPrincipalTwistFactor (T : TateTwistFactor) : Prop :=
  1 ≤ T.degree ∧ T.twistWeight = 1 - (T.degree : ℤ) ∧
    (T.frobeniusSign = 1 ∨ T.frobeniusSign = -1)

/-- Canonical degree-`1` norm-one torus twist factor `ℚ(0) ⊗ η_{E/F}` at an inert place. -/
def normOneInertTwistFactor : TateTwistFactor :=
  { degree := 1, twistWeight := 0, frobeniusSign := -1 }

/-- Degree-`2` Casimir Tate twist factor `ℚ(-1)` (`\label{dn05:ump:def:artin-tate-motive}`). -/
def casimirTwistFactor : TateTwistFactor := { degree := 2, twistWeight := -1, frobeniusSign := 1 }

/-- Canonical degree-`3` cubic invariant twist factor `ℚ(-2) ⊗ η_{E/F}` at an inert place. -/
def cubicInertTwistFactor : TateTwistFactor :=
  { degree := 3, twistWeight := -2, frobeniusSign := -1 }

/-- Degree-`4` quartic untwisted Tate factor `ℚ(-3)` (`\label{dn05:ump:def:artin-tate-motive}`). -/
def quarticTwistFactor : TateTwistFactor := { degree := 4, twistWeight := -3, frobeniusSign := 1 }

/-- Scoped `Inhabited` instance on `TateTwistFactor` anchored at the Casimir summand `ℚ(-1)`. -/
scoped instance instInhabitedTateTwistFactor : Inhabited TateTwistFactor := ⟨casimirTwistFactor⟩

/-- Specification of Gross's Artin–Tate motive `M_G` attached to `U_{E/F}(n)` (`isDerivedSU =
false`) or its simply connected derived subgroup `SU_{E/F}(n)` (`isDerivedSU = true`) of rank
`rank` with unramified Frobenius eigenvalue `frobeniusSign`
(`\label{dn05:ump:def:artin-tate-motive}`). -/
structure UnitaryArtinTateMotive where
  /-- Rank `n` of the unitary or special unitary group. -/
  rank : ℕ
  /-- Unramified quadratic Frobenius eigenvalue `η_v ∈ {1, -1}`. -/
  frobeniusSign : ℤ
  /-- Boolean flag distinguishing `SU_{E/F}(n)` (`true`) from `U_{E/F}(n)` (`false`). -/
  isDerivedSU : Bool

/-- Unbundled unramified condition `2 ≤ M.rank ∧ (M.frobeniusSign = 1 ∨ M.frobeniusSign = -1)` for
Gross's unitary Artin–Tate motive (`\label{dn05:ump:def:artin-tate-motive}`). -/
def IsUnramifiedUnitaryMotive (M : UnitaryArtinTateMotive) : Prop :=
  2 ≤ M.rank ∧ (M.frobeniusSign = 1 ∨ M.frobeniusSign = -1)

/-- Split rank-`2` unitary motive (`G_v ≅ GL₂`) (`\label{dn05:ump:def:artin-tate-motive}`). -/
def splitUnitaryMotiveRank2 : UnitaryArtinTateMotive :=
  { rank := 2, frobeniusSign := 1, isDerivedSU := false }

/-- Canonical inert rank-`3` unitary motive (`G_v = U₃(𝔽_{q²}/𝔽_q)`). -/
def inertUnitaryMotiveRank3 : UnitaryArtinTateMotive :=
  { rank := 3, frobeniusSign := -1, isDerivedSU := false }

/-- split rank-`4` unitary motive (`G_v ≅ GL₄`) (`\label{dn05:ump:def:artin-tate-motive}`). -/
def splitUnitaryMotiveRank4 : UnitaryArtinTateMotive :=
  { rank := 4, frobeniusSign := 1, isDerivedSU := false }

/-- Canonical inert rank-`3` derived special unitary motive (`G_v = SU₃(𝔽_{q²}/𝔽_q)`). -/
def inertSpecialUnitaryMotiveRank3 : UnitaryArtinTateMotive :=
  { rank := 3, frobeniusSign := -1, isDerivedSU := true }

/-- Scoped `Inhabited` instance on `UnitaryArtinTateMotive` anchored at split rank `2`. -/
scoped instance instInhabitedUnitaryArtinTateMotive : Inhabited UnitaryArtinTateMotive :=
  ⟨splitUnitaryMotiveRank2⟩

/-- Minimum fundamental invariant degree: `2` for `SU_{E/F}(n)` and `1` for `U_{E/F}(n)`. -/
def motiveMinDegree (M : UnitaryArtinTateMotive) : ℕ := if M.isDerivedSU then 2 else 1

/-- Finite index set `{d_min(M), ..., n}` of fundamental invariant degrees of `M`. -/
def motiveDegreeRange (M : UnitaryArtinTateMotive) : Finset ℕ :=
  Finset.Icc (motiveMinDegree M) M.rank

/-- The `j`-th Artin–Tate summand `ℚ(1 - j) ⊗ η_{E/F}^j` of `M`. -/
def motiveTwistSummand (M : UnitaryArtinTateMotive) (j : ℕ) : TateTwistFactor :=
  { degree := j
    twistWeight := 1 - (j : ℤ)
    frobeniusSign := M.frobeniusSign ^ j }

private lemma int_sign_pow_dichotomy {η : ℤ} (hη : η = 1 ∨ η = -1) (j : ℕ) :
    η ^ j = 1 ∨ η ^ j = -1 := by
  induction j with
  | zero =>
    left
    exact pow_zero η
  | succ k ih =>
    rw [pow_succ]
    rcases ih with hk | hk
    · rw [hk, one_mul]
      exact hη
    · rw [hk]
      rcases hη with rfl | rfl
      · right
        norm_num
      · left
        norm_num

/-- `normOneInertTwistFactor` is a principal twist factor. -/
theorem isPrincipalTwistFactor_normOneInert : IsPrincipalTwistFactor normOneInertTwistFactor := by
  refine ⟨by decide, ?_, Or.inr rfl⟩
  decide

/-- `casimirTwistFactor` is a principal twist factor (`\label{dn05:ump:prop:ground-motives}`). -/
theorem isPrincipalTwistFactor_casimir : IsPrincipalTwistFactor casimirTwistFactor := by
  refine ⟨by decide, ?_, Or.inl rfl⟩
  decide

/-- `cubicInertTwistFactor` is a principal twist factor (`\label{dn05:ump:prop:ground-motives}`). -/
theorem isPrincipalTwistFactor_cubicInert : IsPrincipalTwistFactor cubicInertTwistFactor := by
  refine ⟨by decide, ?_, Or.inr rfl⟩
  decide

/-- `quarticTwistFactor` is a principal twist factor (`\label{dn05:ump:prop:ground-motives}`). -/
theorem isPrincipalTwistFactor_quartic : IsPrincipalTwistFactor quarticTwistFactor := by
  refine ⟨by decide, ?_, Or.inl rfl⟩
  decide

/-- `splitUnitaryMotiveRank2` is an unramified unitary motive. -/
theorem isUnramifiedUnitaryMotive_splitRank2 :
    IsUnramifiedUnitaryMotive splitUnitaryMotiveRank2 := ⟨by decide, Or.inl rfl⟩

/-- `inertUnitaryMotiveRank3` is an unramified unitary motive. -/
theorem isUnramifiedUnitaryMotive_inertRank3 :
    IsUnramifiedUnitaryMotive inertUnitaryMotiveRank3 := ⟨by decide, Or.inr rfl⟩

/-- `splitUnitaryMotiveRank4` is an unramified unitary motive. -/
theorem isUnramifiedUnitaryMotive_splitRank4 :
    IsUnramifiedUnitaryMotive splitUnitaryMotiveRank4 := ⟨by decide, Or.inl rfl⟩

/-- `inertSpecialUnitaryMotiveRank3` is an unramified unitary motive. -/
theorem isUnramifiedUnitaryMotive_inertSURank3 :
    IsUnramifiedUnitaryMotive inertSpecialUnitaryMotiveRank3 := ⟨by decide, Or.inr rfl⟩

/-- Every summand `motiveTwistSummand M j` (`j ≥ 1`) of an unramified unitary motive `M` is a
principal twist factor (`\label{dn05:ump:prop:ground-motives}`). -/
theorem isPrincipalTwistFactor_motiveTwistSummand {M : UnitaryArtinTateMotive}
    (hM : IsUnramifiedUnitaryMotive M) {j : ℕ} (hj : 1 ≤ j) :
    IsPrincipalTwistFactor (motiveTwistSummand M j) := ⟨hj, rfl, int_sign_pow_dichotomy hM.2 j⟩

/-- Dimension `2j - 1` of the `j`-th irreducible `𝔰𝔩₂`-summand in `𝔤𝔩ₙ(ℂ)` under a principal `SL₂ →
GLₙ(ℂ)` (`\label{dn05:ump:def:principal-sl2}`). -/
def sl2SummandDim (j : ℕ) : ℕ := 2 * j - 1

/-- Group dimension `∑_{j ∈ I(M)} (2j - 1)` read off from the principal `𝔰𝔩₂`-summands of `M`. -/
def motiveManifoldDim (M : UnitaryArtinTateMotive) : ℕ :=
  ∑ j ∈ motiveDegreeRange M, sl2SummandDim j

/-- Sum of fundamental invariant degrees `D(n) = ∑_{j=1}^n j`. -/
def fundamentalDegreeSum (n : ℕ) : ℕ := ∑ j ∈ Finset.Icc 1 n, j

/-- Number of positive roots `N⁺(n) = n(n - 1) / 2` in type `A_{n-1}`. -/
def rootPairCount (n : ℕ) : ℕ := n * (n - 1) / 2

/-- The `j = 1` principal `𝔰𝔩₂`-summand has dimension `1` (`\label{dn05:ump:def:principal-sl2}`). -/
@[scoped simp] theorem sl2SummandDim_one : sl2SummandDim 1 = 1 := rfl

/-- Minimum fundamental degree of `U_{E/F}(n)` equals `1` (`\label{dn05:ump:def:principal-sl2}`). -/
@[scoped simp] theorem motiveMinDegree_unitary (n : ℕ) (η : ℤ) :
    motiveMinDegree { rank := n, frobeniusSign := η, isDerivedSU := false } = 1 := rfl

/-- Minimum fundamental degree of `SU_{E/F}(n)` equals `2`. -/
@[scoped simp] theorem motiveMinDegree_specialUnitary (n : ℕ) (η : ℤ) :
    motiveMinDegree { rank := n, frobeniusSign := η, isDerivedSU := true } = 2 := rfl

private lemma icc_one_succ (n : ℕ) : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
  ext x
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

private lemma icc_one_eq_insert_icc_two {n : ℕ} (hn : 1 ≤ n) :
    Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
  ext x
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

/-- Principal `𝔰𝔩₂` adjoint decomposition for `U(n)`: `∑_{j=1}^n (2j - 1) = n²`. -/
theorem sum_sl2SummandDim_unitary (n : ℕ) : (∑ j ∈ Finset.Icc 1 n, sl2SummandDim j) = n ^ 2 := by
  induction n with
  | zero =>
    simp
  | succ k ih =>
    rw [icc_one_succ, Finset.sum_insert]
    · rw [ih]
      unfold sl2SummandDim
      have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [hsub]
      ring
    · simp

/-- Principal `𝔰𝔩₂` adjoint decomposition for `SU(n)`: `∑_{j=2}^n (2j - 1) = n² - 1` for `n ≥ 1`
(`\label{dn05:ump:thm:principal-sl2}`). -/
theorem sum_sl2SummandDim_specialUnitary {n : ℕ} (hn : 1 ≤ n) :
    (∑ j ∈ Finset.Icc 2 n, sl2SummandDim j) = n ^ 2 - 1 := by
  have htot : (∑ j ∈ Finset.Icc 1 n, sl2SummandDim j) = n ^ 2 := sum_sl2SummandDim_unitary n
  rw [icc_one_eq_insert_icc_two hn, Finset.sum_insert] at htot
  · rw [sl2SummandDim_one] at htot
    omega
  · simp

/-- `motiveManifoldDim M` evaluates to `n² - 1` for `SU_{E/F}(n)` and `n²` for `U_{E/F}(n)`. -/
theorem motiveManifoldDim_eq {M : UnitaryArtinTateMotive} (hM : IsUnramifiedUnitaryMotive M) :
    motiveManifoldDim M = if M.isDerivedSU then M.rank ^ 2 - 1 else M.rank ^ 2 := by
  have hn1 : 1 ≤ M.rank := le_trans (by decide) hM.1
  unfold motiveManifoldDim motiveDegreeRange motiveMinDegree
  cases M.isDerivedSU
  · simp [sum_sl2SummandDim_unitary]
  · simp [sum_sl2SummandDim_specialUnitary hn1]

/-- Twice the fundamental degree sum satisfies `2 * ∑_{j=1}^n j = n * (n + 1)`. -/
theorem two_mul_fundamentalDegreeSum (n : ℕ) : 2 * fundamentalDegreeSum n = n * (n + 1) := by
  induction n with
  | zero =>
    unfold fundamentalDegreeSum
    simp
  | succ k ih =>
    unfold fundamentalDegreeSum at ih ⊢
    rw [icc_one_succ, Finset.sum_insert]
    · rw [Nat.mul_add, ih]
      ring
    · simp

/-- Closed form `∑_{j=1}^n j = n * (n + 1) / 2` for the fundamental invariant degrees of `U(n)`. -/
theorem fundamentalDegreeSum_eq_div (n : ℕ) : fundamentalDegreeSum n = n * (n + 1) / 2 := by
  have h2 : 2 * fundamentalDegreeSum n = n * (n + 1) := two_mul_fundamentalDegreeSum n
  omega

/-- Root-and-degree partition of `dim U(n)`: `n(n - 1)/2 + ∑_{j=1}^n j = n²` for `n ≥ 1`. -/
theorem rootPairCount_add_fundamentalDegreeSum {n : ℕ} (hn : 1 ≤ n) :
    rootPairCount n + fundamentalDegreeSum n = n ^ 2 := by
  rw [fundamentalDegreeSum_eq_div]
  unfold rootPairCount
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk : 1 ≤ k := by omega
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_add_of_le' hk
    have hleft : (m + 1 + (m + 1)) * (m + 1 + (m + 1) - 1) = 2 * ((m + 1) * (2 * m + 1)) := by
      have hsub : m + 1 + (m + 1) - 1 = 2 * m + 1 := by omega
      rw [hsub]
      ring
    have hright : (m + 1 + (m + 1)) * (m + 1 + (m + 1) + 1) = 2 * ((m + 1) * (2 * m + 3)) := by
      ring
    rw [hleft, hright, Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide)]
    ring
  · have hleft : (2 * k + 1) * (2 * k + 1 - 1) = 2 * (k * (2 * k + 1)) := by
      have hsub : 2 * k + 1 - 1 = 2 * k := by omega
      rw [hsub]
      ring
    have hright : (2 * k + 1) * (2 * k + 1 + 1) = 2 * ((2 * k + 1) * (k + 1)) := by
      ring
    rw [hleft, hright, Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide)]
    ring

/-- Even powers of an unramified Frobenius sign `η ∈ {1, -1}` are identically `1`. -/
theorem frobeniusSign_pow_even {η : ℤ} (hη : η = 1 ∨ η = -1) (k : ℕ) : η ^ (2 * k) = 1 := by
  rw [pow_mul]
  rcases hη with rfl | rfl
  · norm_num
  · norm_num

/-- Odd powers of an unramified Frobenius sign `η ∈ {1, -1}` equal `η`. -/
theorem frobeniusSign_pow_odd {η : ℤ} (hη : η = 1 ∨ η = -1) (k : ℕ) : η ^ (2 * k + 1) = η := by
  rw [pow_add, pow_one, frobeniusSign_pow_even hη k, one_mul]

/-- Alternating quadratic twist law on `M_G`: even-degree summands are untwisted (`+1`) while
odd-degree summands carry the quadratic character `η_{E/F}` (`M.frobeniusSign`)
(`\label{dn05:ump:thm:principal-sl2}`). -/
theorem motiveTwistSummand_parity_dichotomy {M : UnitaryArtinTateMotive}
    (hM : IsUnramifiedUnitaryMotive M) (j : ℕ) :
    (Even j → (motiveTwistSummand M j).frobeniusSign = 1) ∧
      (Odd j → (motiveTwistSummand M j).frobeniusSign = M.frobeniusSign) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨k, rfl⟩
    change M.frobeniusSign ^ (k + k) = 1
    have h2k : k + k = 2 * k := by ring
    rw [h2k]
    exact frobeniusSign_pow_even hM.2 k
  · rintro ⟨k, rfl⟩
    exact frobeniusSign_pow_odd hM.2 k

/-! ### 2. Good-Prime Local Euler Factors and Normalized Point Counts -/

/-- Rational inverse local Euler factor `1 - η / q^j` (`\label{dn05:ump:def:local-euler}`). -/
def localInverseEulerFactorRat (q : ℕ) (η : ℤ) (j : ℕ) : ℚ := 1 - (η : ℚ) / (q : ℚ) ^ j

/-- Rational local Euler factor `L_q(j, η) = (1 - η / q^j)⁻¹`. -/
def localEulerFactorRat (q : ℕ) (η : ℤ) (j : ℕ) : ℚ := (localInverseEulerFactorRat q η j)⁻¹

/-- Rational inverse motive `L`-factor `∏_{j ∈ I(M)} (1 - η_v^j q^{-j})` of `M^\vee(1)`. -/
def motiveInverseLFactorRat (M : UnitaryArtinTateMotive) (q : ℕ) : ℚ :=
  ∏ j ∈ motiveDegreeRange M, localInverseEulerFactorRat q (M.frobeniusSign ^ j) j

/-- Rational motive `L`-factor `L_q(M^\vee(1)) = ∏_{j ∈ I(M)} (1 - η_v^j q^{-j})⁻¹`. -/
def motiveLFactorRat (M : UnitaryArtinTateMotive) (q : ℕ) : ℚ :=
  ∏ j ∈ motiveDegreeRange M, localEulerFactorRat q (M.frobeniusSign ^ j) j

/-- Real inverse local Euler factor `1 - η / q^j` (`\label{dn05:ump:def:local-euler}`). -/
noncomputable def localInverseEulerFactorReal (q : ℕ) (η : ℤ) (j : ℕ) : ℝ :=
  1 - (η : ℝ) / (q : ℝ) ^ j

/-- Real local Euler factor `L_q(j, η) = (1 - η / q^j)⁻¹` (`\label{dn05:ump:def:local-euler}`). -/
noncomputable def localEulerFactorReal (q : ℕ) (η : ℤ) (j : ℕ) : ℝ :=
  (localInverseEulerFactorReal q η j)⁻¹

/-- Real inverse motive `L`-factor `∏_{j ∈ I(M)} (1 - η_v^j q^{-j})` of `M^\vee(1)`. -/
noncomputable def motiveInverseLFactorReal (M : UnitaryArtinTateMotive) (q : ℕ) : ℝ :=
  ∏ j ∈ motiveDegreeRange M, localInverseEulerFactorReal q (M.frobeniusSign ^ j) j

/-- Real motive `L`-factor `L_q(M^\vee(1)) = ∏_{j ∈ I(M)} (1 - η_v^j q^{-j})⁻¹`. -/
noncomputable def motiveLFactorReal (M : UnitaryArtinTateMotive) (q : ℕ) : ℝ :=
  ∏ j ∈ motiveDegreeRange M, localEulerFactorReal q (M.frobeniusSign ^ j) j

/-- Steinberg's finite unitary group order `|G_v(𝔽_q)| = q^{n(n-1)/2} ∏_{j=1}^n (q^j - η^j)`. -/
def finiteUnitaryOrderInt (n q : ℕ) (η : ℤ) : ℤ :=
  (q : ℤ) ^ rootPairCount n * ∏ j ∈ Finset.Icc 1 n, ((q : ℤ) ^ j - η ^ j)

/-- Steinberg's finite special unitary group order `|SUₙ(𝔽_q)| = q^{n(n-1)/2} ∏_{j=2}^n (q^j -
η^j)` (`\label{dn05:ump:def:local-euler}`). -/
def finiteSpecialUnitaryOrderInt (n q : ℕ) (η : ℤ) : ℤ :=
  (q : ℤ) ^ rootPairCount n * ∏ j ∈ Finset.Icc 2 n, ((q : ℤ) ^ j - η ^ j)

/-- Finite-set partial Euler product `∏_{q ∈ S} L_q(M^\vee(1))` over good places. -/
noncomputable def partialEulerProductReal (M : UnitaryArtinTateMotive) (S : Finset ℕ) : ℝ :=
  ∏ q ∈ S, motiveLFactorReal M q

/-- Rational-to-real cast of `localInverseEulerFactorRat`. -/
@[scoped simp] theorem cast_localInverseEulerFactorRat (q : ℕ) (η : ℤ) (j : ℕ) :
    ((localInverseEulerFactorRat q η j : ℚ) : ℝ) = localInverseEulerFactorReal q η j := by
  unfold localInverseEulerFactorRat localInverseEulerFactorReal
  push_cast
  rfl

/-- Rational-to-real cast of `localEulerFactorRat` (`\label{dn05:ump:lem:local-euler-pos}`). -/
@[scoped simp] theorem cast_localEulerFactorRat (q : ℕ) (η : ℤ) (j : ℕ) :
    ((localEulerFactorRat q η j : ℚ) : ℝ) = localEulerFactorReal q η j := by
  unfold localEulerFactorRat localEulerFactorReal
  rw [Rat.cast_inv, cast_localInverseEulerFactorRat]

/-- Rational-to-real cast of `motiveInverseLFactorRat` (`\label{dn05:ump:lem:local-euler-pos}`). -/
@[scoped simp] theorem cast_motiveInverseLFactorRat (M : UnitaryArtinTateMotive) (q : ℕ) :
    ((motiveInverseLFactorRat M q : ℚ) : ℝ) = motiveInverseLFactorReal M q := by
  unfold motiveInverseLFactorRat motiveInverseLFactorReal
  push_cast
  refine Finset.prod_congr rfl ?_
  intro j _
  exact cast_localInverseEulerFactorRat q (M.frobeniusSign ^ j) j

/-- Rational-to-real cast of `motiveLFactorRat` (`\label{dn05:ump:lem:local-euler-pos}`). -/
@[scoped simp] theorem cast_motiveLFactorRat (M : UnitaryArtinTateMotive) (q : ℕ) :
    ((motiveLFactorRat M q : ℚ) : ℝ) = motiveLFactorReal M q := by
  unfold motiveLFactorRat motiveLFactorReal
  push_cast
  refine Finset.prod_congr rfl ?_
  intro j _
  exact cast_localEulerFactorRat q (M.frobeniusSign ^ j) j

private lemma two_le_pow_of_two_le {q j : ℕ} (hq : 2 ≤ q) (hj : 1 ≤ j) :
    (2 : ℝ) ≤ (q : ℝ) ^ j := by
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hpow : (q : ℝ) ^ 1 ≤ (q : ℝ) ^ j := by
    refine pow_le_pow_right₀ ?_ hj
    linarith
  rw [pow_one] at hpow
  exact le_trans hqR hpow

/-- Strict positivity `0 < 1 - η / q^j` for `q ≥ 2`, `η ∈ {1, -1}`, and `j ≥ 1`. -/
theorem localInverseEulerFactorReal_pos {q : ℕ} (hq : 2 ≤ q) {η : ℤ} (hη : η = 1 ∨ η = -1)
    {j : ℕ} (hj : 1 ≤ j) :
    0 < localInverseEulerFactorReal q η j := by
  have hpow2 : (2 : ℝ) ≤ (q : ℝ) ^ j := two_le_pow_of_two_le hq hj
  have hpow_pos : (0 : ℝ) < (q : ℝ) ^ j := by linarith
  unfold localInverseEulerFactorReal
  rcases hη with rfl | rfl
  · have hdiv_lt : ((1 : ℤ) : ℝ) / (q : ℝ) ^ j < 1 := by
      rw [Int.cast_one, div_lt_one hpow_pos]
      linarith
    linarith
  · have hdiv_nonneg : 0 ≤ (1 : ℝ) / (q : ℝ) ^ j := by positivity
    rw [Int.cast_neg, Int.cast_one, neg_div]
    linarith

/-- Strict positivity `0 < L_q(j, η)` for `q ≥ 2`, `η ∈ {1, -1}`, and `j ≥ 1`. -/
theorem localEulerFactorReal_pos {q : ℕ} (hq : 2 ≤ q) {η : ℤ} (hη : η = 1 ∨ η = -1)
    {j : ℕ} (hj : 1 ≤ j) :
    0 < localEulerFactorReal q η j := by
  unfold localEulerFactorReal
  exact inv_pos.mpr (localInverseEulerFactorReal_pos hq hη hj)

private lemma one_le_mem_motiveDegreeRange {M : UnitaryArtinTateMotive} {j : ℕ}
    (hj : j ∈ motiveDegreeRange M) : 1 ≤ j := by
  unfold motiveDegreeRange motiveMinDegree at hj
  rw [Finset.mem_Icc] at hj
  by_cases hSU : M.isDerivedSU = true
  · simp only [hSU, ↓reduceIte] at hj
    omega
  · simp only [hSU] at hj
    exact hj.1

/-- Strict positivity of `motiveInverseLFactorReal M q` for unramified `M` and `q ≥ 2`. -/
theorem motiveInverseLFactorReal_pos {M : UnitaryArtinTateMotive}
    (hM : IsUnramifiedUnitaryMotive M) {q : ℕ} (hq : 2 ≤ q) :
    0 < motiveInverseLFactorReal M q := by
  unfold motiveInverseLFactorReal
  refine Finset.prod_pos ?_
  intro j hj
  exact localInverseEulerFactorReal_pos hq (int_sign_pow_dichotomy hM.2 j)
    (one_le_mem_motiveDegreeRange hj)

/-- Strict positivity of `motiveLFactorReal M q` for unramified `M` and `q ≥ 2`. -/
theorem motiveLFactorReal_pos {M : UnitaryArtinTateMotive}
    (hM : IsUnramifiedUnitaryMotive M) {q : ℕ} (hq : 2 ≤ q) :
    0 < motiveLFactorReal M q := by
  unfold motiveLFactorReal
  refine Finset.prod_pos ?_
  intro j hj
  exact localEulerFactorReal_pos hq (int_sign_pow_dichotomy hM.2 j)
    (one_le_mem_motiveDegreeRange hj)

/-- Exact reciprocal relation `(motiveLFactorReal M q)⁻¹ = motiveInverseLFactorReal M q`. -/
theorem motiveLFactorReal_inv_eq_inverseLFactorReal (M : UnitaryArtinTateMotive) (q : ℕ) :
    (motiveLFactorReal M q)⁻¹ = motiveInverseLFactorReal M q := by
  unfold motiveLFactorReal motiveInverseLFactorReal localEulerFactorReal
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl ?_
  intro j _
  exact inv_inv _

private lemma int_q_pow_sub_sign_pos {q : ℕ} (hq : 2 ≤ q) {η : ℤ} (hη : η = 1 ∨ η = -1)
    {j : ℕ} (hj : 1 ≤ j) :
    0 < (q : ℤ) ^ j - η ^ j := by
  have hqZ : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
  have hpow : (2 : ℤ) ≤ (q : ℤ) ^ j := by
    have hp1 : (q : ℤ) ^ 1 ≤ (q : ℤ) ^ j := pow_le_pow_right₀ (by omega) hj
    rw [pow_one] at hp1
    omega
  rcases int_sign_pow_dichotomy hη j with hs | hs
  · rw [hs]
    omega
  · rw [hs]
    omega

/-- Strict positivity of Steinberg's finite unitary order `|G_v(𝔽_q)| > 0` for `n ≥ 2` and `q ≥ 2`
(`\label{dn05:ump:lem:local-euler-pos}`). -/
theorem finiteUnitaryOrderInt_pos {n q : ℕ} (hn : 2 ≤ n) (hq : 2 ≤ q)
    {η : ℤ} (hη : η = 1 ∨ η = -1) :
    0 < finiteUnitaryOrderInt n q η := by
  have hn1 : 1 ≤ n := le_trans (by decide) hn
  unfold finiteUnitaryOrderInt
  refine mul_pos ?_ ?_
  · have hqpos : (0 : ℤ) < (q : ℤ) := by omega
    exact pow_pos hqpos _
  · rw [icc_one_eq_insert_icc_two hn1, Finset.prod_insert (by simp)]
    refine mul_pos (int_q_pow_sub_sign_pos hq hη (le_refl 1)) ?_
    refine Finset.prod_pos ?_
    intro j hj
    rw [Finset.mem_Icc] at hj
    exact int_q_pow_sub_sign_pos hq hη (by omega)

/-- Strict positivity of Steinberg's finite special unitary order `|SUₙ(𝔽_q)| > 0` for `n ≥ 2` and
`q ≥ 2` (`\label{dn05:ump:lem:local-euler-pos}`). -/
theorem finiteSpecialUnitaryOrderInt_pos {n q : ℕ} (hn : 2 ≤ n) (hq : 2 ≤ q)
    {η : ℤ} (hη : η = 1 ∨ η = -1) :
    0 < finiteSpecialUnitaryOrderInt n q η := by
  have hmem2 : 2 ∈ Finset.Icc 2 n := Finset.mem_Icc.mpr ⟨le_refl 2, hn⟩
  unfold finiteSpecialUnitaryOrderInt
  refine mul_pos ?_ ?_
  · have hqpos : (0 : ℤ) < (q : ℤ) := by omega
    exact pow_pos hqpos _
  · rw [← Finset.insert_erase hmem2, Finset.prod_insert (by simp)]
    refine mul_pos (int_q_pow_sub_sign_pos hq hη (by decide)) ?_
    refine Finset.prod_pos ?_
    intro j hj
    have hj_mem : j ∈ Finset.Icc 2 n := Finset.mem_of_mem_erase hj
    rw [Finset.mem_Icc] at hj_mem
    exact int_q_pow_sub_sign_pos hq hη (by omega)

/-- Gross's good-prime unitary point-count identity over `ℚ` (Gross 1997, Proposition 1.7 and
Theorem 2.6): `q^{-n²} |G_v(𝔽_q)| = ∏_{j=1}^n (1 - η^j q^{-j})`. -/
theorem unitary_pointCount_eq_motiveInverseLFactorRat {n q : ℕ} (hn : 2 ≤ n) (hq : 2 ≤ q) (η : ℤ) :
    (finiteUnitaryOrderInt n q η : ℚ) / (q : ℚ) ^ (n ^ 2) =
      motiveInverseLFactorRat { rank := n, frobeniusSign := η, isDerivedSU := false } q := by
  have hn1 : 1 ≤ n := le_trans (by decide) hn
  have hq0 : (q : ℚ) ≠ 0 := by
    have hq2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
    linarith
  have hterm : ∀ j : ℕ, ((q : ℚ) ^ j - (η : ℚ) ^ j) =
      (q : ℚ) ^ j * localInverseEulerFactorRat q (η ^ j) j := by
    intro j
    unfold localInverseEulerFactorRat
    have hqj0 : (q : ℚ) ^ j ≠ 0 := pow_ne_zero j hq0
    push_cast
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hqj0]
  have hcast : (finiteUnitaryOrderInt n q η : ℚ) =
      (q : ℚ) ^ (n ^ 2) *
        motiveInverseLFactorRat { rank := n, frobeniusSign := η, isDerivedSU := false } q := by
    unfold finiteUnitaryOrderInt motiveInverseLFactorRat motiveDegreeRange motiveMinDegree
    simp only [Bool.false_eq_true, ↓reduceIte]
    push_cast
    conv_lhs =>
      arg 2
      rw [Finset.prod_congr rfl (fun j _ => hterm j)]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← mul_assoc, ← pow_add]
    change (q : ℚ) ^ (rootPairCount n + fundamentalDegreeSum n) * _ = _
    rw [rootPairCount_add_fundamentalDegreeSum hn1]
  rw [hcast, mul_div_cancel_left₀ _ (pow_ne_zero (n ^ 2) hq0)]

/-- Gross's good-prime unitary point-count and local `L`-factor identity over `ℝ`
(`\label{dn05:ump:thm:good-prime-point-count}`): `q^{-n²} |G_v(𝔽_q)| = L_q(M_{U(n)}^\vee(1))⁻¹
= ∏_{j=1}^n L_q(j, η^j)⁻¹`. -/
theorem unitary_pointCount_eq_inv_motiveLFactorReal {n q : ℕ} (hn : 2 ≤ n) (hq : 2 ≤ q) (η : ℤ) :
    (finiteUnitaryOrderInt n q η : ℝ) / (q : ℝ) ^ (n ^ 2) =
      (motiveLFactorReal { rank := n, frobeniusSign := η, isDerivedSU := false } q)⁻¹ ∧
      (motiveLFactorReal { rank := n, frobeniusSign := η, isDerivedSU := false } q)⁻¹ =
        ∏ j ∈ Finset.Icc 1 n, (localEulerFactorReal q (η ^ j) j)⁻¹ := by
  refine ⟨?_, ?_⟩
  · have hrat := congrArg (fun x : ℚ => (x : ℝ))
      (unitary_pointCount_eq_motiveInverseLFactorRat hn hq η)
    push_cast at hrat
    rw [cast_motiveInverseLFactorRat] at hrat
    rw [hrat, motiveLFactorReal_inv_eq_inverseLFactorReal]
  · unfold motiveLFactorReal motiveDegreeRange motiveMinDegree
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Finset.prod_inv_distrib]

/-- Good-prime simply connected special unitary point-count and local `L`-factor identity over `ℝ`
(`\label{dn05:ump:thm:good-prime-point-count}`): `q^{-(n² - 1)} |SUₙ(𝔽_q)| =
L_q(M_{SU(n)}^\vee(1))⁻¹ = ∏_{j=2}^n L_q(j, η^j)⁻¹`. -/
theorem specialUnitary_pointCount_eq_inv_motiveLFactorReal {n q : ℕ} (hn : 2 ≤ n) (hq : 2 ≤ q)
    (η : ℤ) :
    (finiteSpecialUnitaryOrderInt n q η : ℝ) / (q : ℝ) ^ (n ^ 2 - 1) =
      (motiveLFactorReal { rank := n, frobeniusSign := η, isDerivedSU := true } q)⁻¹ ∧
      (motiveLFactorReal { rank := n, frobeniusSign := η, isDerivedSU := true } q)⁻¹ =
        ∏ j ∈ Finset.Icc 2 n, (localEulerFactorReal q (η ^ j) j)⁻¹ := by
  have hn1 : 1 ≤ n := le_trans (by decide) hn
  have hq0 : (q : ℝ) ≠ 0 := by
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hsum2 : rootPairCount n + (∑ j ∈ Finset.Icc 2 n, j) = n ^ 2 - 1 := by
    have htot := rootPairCount_add_fundamentalDegreeSum hn1
    unfold fundamentalDegreeSum at htot
    rw [icc_one_eq_insert_icc_two hn1, Finset.sum_insert (by simp)] at htot
    omega
  refine ⟨?_, ?_⟩
  · rw [motiveLFactorReal_inv_eq_inverseLFactorReal]
    unfold finiteSpecialUnitaryOrderInt motiveInverseLFactorReal motiveDegreeRange motiveMinDegree
    simp only [↓reduceIte]
    push_cast
    have hterm : ∀ j : ℕ, ((q : ℝ) ^ j - (η : ℝ) ^ j) =
        (q : ℝ) ^ j * localInverseEulerFactorReal q (η ^ j) j := by
      intro j
      unfold localInverseEulerFactorReal
      have hqj0 : (q : ℝ) ^ j ≠ 0 := pow_ne_zero j hq0
      push_cast
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hqj0]
    conv_lhs =>
      arg 1
      arg 2
      rw [Finset.prod_congr rfl (fun j _ => hterm j)]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← mul_assoc, ← pow_add, hsum2]
    exact mul_div_cancel_left₀ _ (pow_ne_zero (n ^ 2 - 1) hq0)
  · unfold motiveLFactorReal motiveDegreeRange motiveMinDegree
    simp only [↓reduceIte]
    rw [Finset.prod_inv_distrib]

/-- Exact norm-one torus splitting of local motive `L`-factors: `L_q(M_{U(n)}^\vee(1)) = L_q(1, η)
* L_q(M_{SU(n)}^\vee(1))` (`\label{dn05:ump:thm:good-prime-point-count}`). -/
theorem normOneTorus_motiveLFactor_splitting {n q : ℕ} (hn : 2 ≤ n) (η : ℤ) :
    motiveLFactorReal { rank := n, frobeniusSign := η, isDerivedSU := false } q =
      localEulerFactorReal q η 1 *
        motiveLFactorReal { rank := n, frobeniusSign := η, isDerivedSU := true } q := by
  have hn1 : 1 ≤ n := le_trans (by decide) hn
  unfold motiveLFactorReal motiveDegreeRange motiveMinDegree
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [icc_one_eq_insert_icc_two hn1, Finset.prod_insert (by simp), pow_one]

/-- Exact finite-group order splitting `|G_v(𝔽_q)| = (q - η) * |SUₙ(𝔽_q)|`. -/
theorem finiteUnitaryOrderInt_eq_torus_mul_specialUnitary {n : ℕ} (hn : 2 ≤ n) (q : ℕ) (η : ℤ) :
    finiteUnitaryOrderInt n q η = ((q : ℤ) - η) * finiteSpecialUnitaryOrderInt n q η := by
  have hn1 : 1 ≤ n := le_trans (by decide) hn
  unfold finiteUnitaryOrderInt finiteSpecialUnitaryOrderInt
  rw [icc_one_eq_insert_icc_two hn1, Finset.prod_insert (by simp), pow_one, pow_one]
  ring

/-- Gross–Prasad unramified hyperspecial volume matching (Gross 1997, Proposition 4.3, Prasad
1989, Theorem 3.7): at split and inert places, Prasad's local Tamagawa volume of a hyperspecial
parahoric subgroup of `SU_{E/F}(n)` equals `L_q(M_{SU(n)}^\vee(1))⁻¹`, and the full unitary
lattice stabilizer volume equals `L_q(M_{U(n)}^\vee(1))⁻¹`. -/
theorem prasadHyperspecial_eq_inv_motiveLFactorReal {n q : ℕ} (hn : 2 ≤ n) (hq : 2 ≤ q) (ε : ℤ) :
    ParahoricHaarIndex.prasadTamagawaVolumeReal
        (ParahoricHaarIndex.splitHyperspecialFacet n q) =
        (motiveLFactorReal { rank := n, frobeniusSign := 1, isDerivedSU := true } q)⁻¹ ∧
      ParahoricHaarIndex.prasadTamagawaVolumeReal
        (ParahoricHaarIndex.inertHyperspecialFacet n q) =
        (motiveLFactorReal { rank := n, frobeniusSign := -1, isDerivedSU := true } q)⁻¹ ∧
      (ParahoricHaarIndex.unitaryLatticeStabilizerVolumeRat ε n q : ℝ) =
        (motiveLFactorReal { rank := n, frobeniusSign := ε, isDerivedSU := false } q)⁻¹ := by
  have hpr := ParahoricHaarIndex.prasadVolume_unramifiedHyperspecial_real n q hn hq
  have hustab :=
    (ParahoricHaarIndex.unitaryLatticeStabilizerVolume_eq_prod_fundamentalDegrees ε n q hn hq).2.1
  refine ⟨?_, ?_, ?_⟩
  · rw [hpr.1, motiveLFactorReal_inv_eq_inverseLFactorReal]
    unfold motiveInverseLFactorReal motiveDegreeRange motiveMinDegree localInverseEulerFactorReal
    simp [one_pow]
  · rw [hpr.2, motiveLFactorReal_inv_eq_inverseLFactorReal]
    unfold motiveInverseLFactorReal motiveDegreeRange motiveMinDegree localInverseEulerFactorReal
    simp only [↓reduceIte]
    refine Finset.prod_congr rfl fun j _ => ?_
    push_cast
    rfl
  · have hrat : ParahoricHaarIndex.unitaryLatticeStabilizerVolumeRat ε n q =
        motiveInverseLFactorRat { rank := n, frobeniusSign := ε, isDerivedSU := false } q := by
      rw [hustab]
      unfold motiveInverseLFactorRat motiveDegreeRange motiveMinDegree localInverseEulerFactorRat
      simp only [Bool.false_eq_true, ↓reduceIte, ParahoricHaarIndex.unitaryFundamentalDegree_apply]
      refine Finset.prod_congr rfl fun j _ => ?_
      push_cast
      rfl
    have hreal := congrArg (fun x : ℚ => (x : ℝ)) hrat
    rw [cast_motiveInverseLFactorRat, ← motiveLFactorReal_inv_eq_inverseLFactorReal] at hreal
    exact hreal

private lemma even_odd_euler_pair_lt_one {q : ℕ} (hq : 2 ≤ q) {η : ℤ} (hη : η = 1 ∨ η = -1)
    {k : ℕ} (hk : 1 ≤ k) :
    localInverseEulerFactorReal q (η ^ (2 * k)) (2 * k) *
        localInverseEulerFactorReal q (η ^ (2 * k + 1)) (2 * k + 1) < 1 := by
  rw [frobeniusSign_pow_even hη k, frobeniusSign_pow_odd hη k]
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have h2k_ge : 1 ≤ 2 * k := by omega
  have heven_pos : 0 < localInverseEulerFactorReal q 1 (2 * k) :=
    localInverseEulerFactorReal_pos hq (Or.inl rfl) h2k_ge
  have hodd_le : localInverseEulerFactorReal q η (2 * k + 1) ≤
      1 + 1 / (q : ℝ) ^ (2 * k + 1) := by
    unfold localInverseEulerFactorReal
    rcases hη with rfl | rfl
    · have hnonneg : 0 ≤ (1 : ℝ) / (q : ℝ) ^ (2 * k + 1) := by positivity
      rw [Int.cast_one]
      linarith
    · rw [Int.cast_neg, Int.cast_one, neg_div]
      linarith
  have hmul_le : localInverseEulerFactorReal q 1 (2 * k) *
      localInverseEulerFactorReal q η (2 * k + 1) ≤
        (1 - 1 / (q : ℝ) ^ (2 * k)) * (1 + 1 / (q : ℝ) ^ (2 * k + 1)) := by
    have heven_eq : localInverseEulerFactorReal q 1 (2 * k) = 1 - 1 / (q : ℝ) ^ (2 * k) := by
      unfold localInverseEulerFactorReal
      rw [Int.cast_one]
    rw [heven_eq]
    rw [heven_eq] at heven_pos
    exact mul_le_mul_of_nonneg_left hodd_le (le_of_lt heven_pos)
  have hprod_lt : (1 - 1 / (q : ℝ) ^ (2 * k)) * (1 + 1 / (q : ℝ) ^ (2 * k + 1)) < 1 := by
    have hpow_even_pos : (0 : ℝ) < (q : ℝ) ^ (2 * k) := pow_pos hq_pos _
    have hpow_odd_pos : (0 : ℝ) < (q : ℝ) ^ (2 * k + 1) := pow_pos hq_pos _
    have hdiff : 1 - (1 - 1 / (q : ℝ) ^ (2 * k)) * (1 + 1 / (q : ℝ) ^ (2 * k + 1)) =
        ((q : ℝ) - 1) / (q : ℝ) ^ (2 * k + 1) +
          1 / ((q : ℝ) ^ (2 * k) * (q : ℝ) ^ (2 * k + 1)) := by
      rw [pow_succ]
      field_simp
      ring
    have hdiff_pos : 0 < ((q : ℝ) - 1) / (q : ℝ) ^ (2 * k + 1) +
        1 / ((q : ℝ) ^ (2 * k) * (q : ℝ) ^ (2 * k + 1)) := by
      refine add_pos ?_ ?_
      · exact div_pos (by linarith) hpow_odd_pos
      · exact div_pos zero_lt_one (mul_pos hpow_even_pos hpow_odd_pos)
    linarith
  exact lt_of_le_of_lt hmul_le hprod_lt

private lemma su_inverseLFactor_odd_lt_one {q : ℕ} (hq : 2 ≤ q) {η : ℤ} (hη : η = 1 ∨ η = -1) :
    ∀ k : ℕ, 1 ≤ k →
      (∏ j ∈ Finset.Icc 2 (2 * k + 1), localInverseEulerFactorReal q (η ^ j) j) < 1 := by
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    have hicc : Finset.Icc 2 (2 * (0 + 1) + 1) = {2, 3} := by decide
    rw [hicc, Finset.prod_pair (by decide)]
    exact even_odd_euler_pair_lt_one hq hη (le_refl 1)
  | succ m ih =>
    have hk_prev : 1 ≤ m + 1 := by omega
    have hsplit : Finset.Icc 2 (2 * (m + 1 + 1) + 1) =
        Finset.Icc 2 (2 * (m + 1) + 1) ∪ {2 * (m + 2), 2 * (m + 2) + 1} := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hdisj : Disjoint (Finset.Icc 2 (2 * (m + 1) + 1))
        ({2 * (m + 2), 2 * (m + 2) + 1} : Finset ℕ) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
      omega
    rw [hsplit, Finset.prod_union hdisj, Finset.prod_pair (by omega)]
    have hpos1 : 0 < ∏ j ∈ Finset.Icc 2 (2 * (m + 1) + 1),
        localInverseEulerFactorReal q (η ^ j) j := by
      refine Finset.prod_pos ?_
      intro j hj
      rw [Finset.mem_Icc] at hj
      exact localInverseEulerFactorReal_pos hq (int_sign_pow_dichotomy hη j) (by omega)
    have hpos2 : 0 < localInverseEulerFactorReal q (η ^ (2 * (m + 2))) (2 * (m + 2)) *
        localInverseEulerFactorReal q (η ^ (2 * (m + 2) + 1)) (2 * (m + 2) + 1) := by
      refine mul_pos ?_ ?_
      · exact localInverseEulerFactorReal_pos hq (int_sign_pow_dichotomy hη _) (by omega)
      · exact localInverseEulerFactorReal_pos hq (int_sign_pow_dichotomy hη _) (by omega)
    have hlt1 : (∏ j ∈ Finset.Icc 2 (2 * (m + 1) + 1),
        localInverseEulerFactorReal q (η ^ j) j) < 1 := ih hk_prev
    have hlt2 : localInverseEulerFactorReal q (η ^ (2 * (m + 2))) (2 * (m + 2)) *
        localInverseEulerFactorReal q (η ^ (2 * (m + 2) + 1)) (2 * (m + 2) + 1) < 1 :=
      even_odd_euler_pair_lt_one hq hη (by omega)
    nlinarith

/-- For every `n ≥ 2`, `q ≥ 2`, and `η ∈ {1, -1}`, the special unitary reciprocal local `L`-factor
satisfies `L_q(M_{SU(n)}^\vee(1))⁻¹ < 1` (`\label{dn05:ump:thm:euler-bounds}`). -/
theorem specialUnitary_motiveInverseLFactorReal_lt_one {n q : ℕ} (hn : 2 ≤ n) (hq : 2 ≤ q)
    {η : ℤ} (hη : η = 1 ∨ η = -1) :
    motiveInverseLFactorReal { rank := n, frobeniusSign := η, isDerivedSU := true } q < 1 := by
  unfold motiveInverseLFactorReal motiveDegreeRange motiveMinDegree
  simp only [↓reduceIte]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk1 : 1 ≤ k := by omega
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · have hicc2 : Finset.Icc 2 (1 + 1) = {2} := by decide
      rw [hicc2, Finset.prod_singleton]
      have h2 : (2 : ℕ) = 2 * 1 := rfl
      rw [h2, frobeniusSign_pow_even hη 1]
      unfold localInverseEulerFactorReal
      rw [Int.cast_one]
      have hpos : 0 < (1 : ℝ) / (q : ℝ) ^ (2 * 1) := by
        have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        positivity
      linarith
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := Nat.exists_eq_add_of_le' hk2
      have hsplit : Finset.Icc 2 (m + 2 + (m + 2)) =
          insert (2 * (m + 2)) (Finset.Icc 2 (2 * (m + 1) + 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : 2 * (m + 2) ∉ Finset.Icc 2 (2 * (m + 1) + 1) := by
        rw [Finset.mem_Icc]
        omega
      rw [hsplit, Finset.prod_insert hnotmem]
      have hodd_lt : (∏ j ∈ Finset.Icc 2 (2 * (m + 1) + 1),
          localInverseEulerFactorReal q (η ^ j) j) < 1 :=
        su_inverseLFactor_odd_lt_one hq hη (m + 1) (by omega)
      have hodd_pos : 0 < ∏ j ∈ Finset.Icc 2 (2 * (m + 1) + 1),
          localInverseEulerFactorReal q (η ^ j) j := by
        refine Finset.prod_pos ?_
        intro j hj
        rw [Finset.mem_Icc] at hj
        exact localInverseEulerFactorReal_pos hq (int_sign_pow_dichotomy hη j) (by omega)
      have heven_lt : localInverseEulerFactorReal q (η ^ (2 * (m + 2))) (2 * (m + 2)) < 1 := by
        rw [frobeniusSign_pow_even hη (m + 2)]
        unfold localInverseEulerFactorReal
        rw [Int.cast_one]
        have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        have hpos : 0 < (1 : ℝ) / (q : ℝ) ^ (2 * (m + 2)) := by positivity
        linarith
      have heven_pos : 0 < localInverseEulerFactorReal q (η ^ (2 * (m + 2))) (2 * (m + 2)) :=
        localInverseEulerFactorReal_pos hq (int_sign_pow_dichotomy hη _) (by omega)
      nlinarith
  · have hk1 : 1 ≤ k := by omega
    exact su_inverseLFactor_odd_lt_one hq hη k hk1

/-- Strict two-sided bounds `0 < L_q(M_{U(n)}^\vee(1))⁻¹ < 2` for all `n ≥ 2`, `q ≥ 2`, and `η ∈
{1, -1}` (`\label{dn05:ump:thm:euler-bounds}`). -/
theorem unitary_motiveInverseLFactorReal_bounds {n q : ℕ} (hn : 2 ≤ n) (hq : 2 ≤ q)
    {η : ℤ} (hη : η = 1 ∨ η = -1) :
    0 < (motiveLFactorReal { rank := n, frobeniusSign := η, isDerivedSU := false } q)⁻¹ ∧
      (motiveLFactorReal { rank := n, frobeniusSign := η, isDerivedSU := false } q)⁻¹ < 2 := by
  have hM : IsUnramifiedUnitaryMotive { rank := n, frobeniusSign := η, isDerivedSU := false } :=
    ⟨hn, hη⟩
  have hMU : IsUnramifiedUnitaryMotive { rank := n, frobeniusSign := η, isDerivedSU := true } :=
    ⟨hn, hη⟩
  rw [motiveLFactorReal_inv_eq_inverseLFactorReal]
  refine ⟨motiveInverseLFactorReal_pos hM hq, ?_⟩
  have hn1 : 1 ≤ n := le_trans (by decide) hn
  have hsplit : motiveInverseLFactorReal { rank := n, frobeniusSign := η, isDerivedSU := false } q =
      localInverseEulerFactorReal q η 1 *
        motiveInverseLFactorReal { rank := n, frobeniusSign := η, isDerivedSU := true } q := by
    unfold motiveInverseLFactorReal motiveDegreeRange motiveMinDegree
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [icc_one_eq_insert_icc_two hn1, Finset.prod_insert (by simp), pow_one]
  rw [hsplit]
  have hsu_lt : motiveInverseLFactorReal
      { rank := n, frobeniusSign := η, isDerivedSU := true } q < 1 :=
    specialUnitary_motiveInverseLFactorReal_lt_one hn hq hη
  have hsu_pos : 0 < motiveInverseLFactorReal
      { rank := n, frobeniusSign := η, isDerivedSU := true } q :=
    motiveInverseLFactorReal_pos hMU hq
  have hj1_pos : 0 < localInverseEulerFactorReal q η 1 :=
    localInverseEulerFactorReal_pos hq hη (le_refl 1)
  have hj1_lt : localInverseEulerFactorReal q η 1 < 2 := by
    have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    unfold localInverseEulerFactorReal
    rw [pow_one]
    rcases hη with rfl | rfl
    · rw [Int.cast_one]
      have hpos : 0 < (1 : ℝ) / (q : ℝ) := by positivity
      linarith
    · rw [Int.cast_neg, Int.cast_one, neg_div]
      have hle : (1 : ℝ) / (q : ℝ) ≤ 1 / 2 := by
        refine div_le_div_of_nonneg_left (by norm_num) (by norm_num) hqR
      linarith
  nlinarith

/-- Partial Euler product over the empty set of places equals `1`. -/
@[scoped simp] theorem partialEulerProductReal_empty (M : UnitaryArtinTateMotive) :
    partialEulerProductReal M ∅ = 1 := rfl

/-- Strict positivity of partial Euler products over any finite set of places `q ≥ 2`. -/
theorem partialEulerProductReal_pos {M : UnitaryArtinTateMotive}
    (hM : IsUnramifiedUnitaryMotive M) {S : Finset ℕ} (hS : ∀ q ∈ S, 2 ≤ q) :
    0 < partialEulerProductReal M S := by
  unfold partialEulerProductReal
  refine Finset.prod_pos ?_
  intro q hq
  exact motiveLFactorReal_pos hM (hS q hq)

/-- Disjoint-union multiplicativity of finite partial Euler products. -/
theorem partialEulerProductReal_disjoint_union (M : UnitaryArtinTateMotive) {S₁ S₂ : Finset ℕ}
    (hdisj : Disjoint S₁ S₂) :
    partialEulerProductReal M (S₁ ∪ S₂) =
      partialEulerProductReal M S₁ * partialEulerProductReal M S₂ := by
  unfold partialEulerProductReal
  exact Finset.prod_union hdisj

private lemma real_log_finset_prod (s : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ x ∈ s, f x ≠ 0) :
    Real.log (∏ x ∈ s, f x) = ∑ x ∈ s, Real.log (f x) := by
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a t hat ih =>
    have ha : f a ≠ 0 := hf a (Finset.mem_insert_self a t)
    have ht : ∀ x ∈ t, f x ≠ 0 := fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have hprod_ne : (∏ x ∈ t, f x) ≠ 0 := Finset.prod_ne_zero_iff.mpr ht
    rw [Finset.prod_insert hat, Finset.sum_insert hat, Real.log_mul ha hprod_ne, ih ht]

/-- Logarithmic decomposition `log L_q(M^\vee(1)) = ∑_{j ∈ I(M)} -log(1 - η_v^j q^{-j})` for
unramified `M` and `q ≥ 2` (`\label{dn05:ump:thm:euler-bounds}`). -/
theorem log_motiveLFactorReal_eq_sum {M : UnitaryArtinTateMotive}
    (hM : IsUnramifiedUnitaryMotive M) {q : ℕ} (hq : 2 ≤ q) :
    Real.log (motiveLFactorReal M q) =
      ∑ j ∈ motiveDegreeRange M,
        -Real.log (localInverseEulerFactorReal q (M.frobeniusSign ^ j) j) := by
  unfold motiveLFactorReal
  rw [real_log_finset_prod]
  · refine Finset.sum_congr rfl ?_
    intro j _
    unfold localEulerFactorReal
    exact Real.log_inv _
  · intro j hj
    exact ne_of_gt (localEulerFactorReal_pos hq (int_sign_pow_dichotomy hM.2 j)
      (one_le_mem_motiveDegreeRange hj))

/-- Explicit logarithmic decay `|log L_q(j, η)| ≤ 2 / q^j` for `q ≥ 2`, `η ∈ {1, -1}`, and `j ≥ 1`
(`\label{dn05:ump:thm:euler-bounds}`). -/
theorem abs_log_localEulerFactorReal_le {q : ℕ} (hq : 2 ≤ q) {η : ℤ} (hη : η = 1 ∨ η = -1)
    {j : ℕ} (hj : 1 ≤ j) :
    |Real.log (localEulerFactorReal q η j)| ≤ 2 / (q : ℝ) ^ j := by
  have hpow2 : (2 : ℝ) ≤ (q : ℝ) ^ j := two_le_pow_of_two_le hq hj
  have hpow_pos : (0 : ℝ) < (q : ℝ) ^ j := by linarith
  set x : ℝ := 1 / (q : ℝ) ^ j
  have hx_pos : 0 < x := div_pos zero_lt_one hpow_pos
  have hx_le_half : x ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hpow2
  have h2x_eq : 2 * x = 2 / (q : ℝ) ^ j := by
    change 2 * (1 / (q : ℝ) ^ j) = 2 / (q : ℝ) ^ j
    ring
  unfold localEulerFactorReal localInverseEulerFactorReal
  rcases hη with rfl | rfl
  · rw [Int.cast_one]
    change |Real.log (1 - x)⁻¹| ≤ 2 / (q : ℝ) ^ j
    have h1mx_pos : 0 < 1 - x := by linarith
    have hinv_pos : 0 < (1 - x)⁻¹ := inv_pos.mpr h1mx_pos
    have hinv_ge_one : 1 ≤ (1 - x)⁻¹ := (one_le_inv₀ h1mx_pos).mpr (by linarith)
    have hlog_nonneg : 0 ≤ Real.log (1 - x)⁻¹ := Real.log_nonneg hinv_ge_one
    rw [abs_of_nonneg hlog_nonneg]
    have hub : Real.log (1 - x)⁻¹ ≤ (1 - x)⁻¹ - 1 := Real.log_le_sub_one_of_pos hinv_pos
    have hfrac : (1 - x)⁻¹ - 1 ≤ 2 * x := by
      rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ h1mx_pos]
      nlinarith
    linarith
  · rw [Int.cast_neg, Int.cast_one, neg_div, sub_neg_eq_add]
    change |Real.log (1 + x)⁻¹| ≤ 2 / (q : ℝ) ^ j
    rw [Real.log_inv, abs_neg]
    have h1px_ge_one : 1 ≤ 1 + x := by linarith
    have h1px_pos : 0 < 1 + x := by linarith
    rw [abs_of_nonneg (Real.log_nonneg h1px_ge_one)]
    have hub : Real.log (1 + x) ≤ (1 + x) - 1 := Real.log_le_sub_one_of_pos h1px_pos
    linarith

/-! ### 3. Archimedean Compact Unitary Volume and Gross's Gamma Factorization -/

/-- Barnes superfactorial denominator `∏_{j=1}^{n-1} j!` in the Macdonald–Gross volume of `U(n)`
(`\label{dn05:ump:def:compact-volume}`). -/
def barnesSuperfactorial (n : ℕ) : ℕ := ∏ j ∈ Finset.Icc 1 (n - 1), Nat.factorial j

/-- Zero-indexed Barnes superfactorial `∏_{k=0}^{n-1} k!` over `Finset.range n`. -/
def barnesSuperfactorialRange (n : ℕ) : ℕ := ∏ k ∈ Finset.range n, Nat.factorial k

/-- Canonical Macdonald–Gross compact unitary volume `vol(U(n)) = (2π)^{∑_{j=1}^n j} /
∏_{j=1}^{n-1} j!` (`\label{dn05:ump:def:compact-volume}`). -/
noncomputable def compactUnitaryVolume (n : ℕ) : ℝ :=
  (2 * Real.pi) ^ fundamentalDegreeSum n / (barnesSuperfactorial n : ℝ)

/-- Odd-sphere Macdonald fibration factor `(2π)^j / (j - 1)!`. -/
noncomputable def oddSphereMacdonaldFactor (j : ℕ) : ℝ :=
  (2 * Real.pi) ^ j / (Nat.factorial (j - 1) : ℝ)

/-- Normalized reciprocal Tate complex Gamma factor `(2π)^j / Γ(j)`. -/
noncomputable def tateComplexGammaInv (j : ℕ) : ℝ := (2 * Real.pi) ^ j / Real.Gamma (j : ℝ)

/-- Motivic archimedean Gamma product `∏_{j=1}^n (2π)^j / Γ(j)` attached to `M_{U(n)}^\vee(1)`. -/
noncomputable def motivicArchimedeanProduct (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.Icc 1 n, tateComplexGammaInv j

/-- `barnesSuperfactorial 1 = 1` (`\label{dn05:ump:prop:volume-recurrence}`). -/
@[scoped simp] theorem barnesSuperfactorial_one : barnesSuperfactorial 1 = 1 := rfl

/-- `barnesSuperfactorial 2 = 1` (`\label{dn05:ump:prop:volume-recurrence}`). -/
@[scoped simp] theorem barnesSuperfactorial_two : barnesSuperfactorial 2 = 1 := rfl

/-- Exact equality `∏_{j=1}^{n-1} j! = ∏_{k=0}^{n-1} k!` for all `n ≥ 1` since `0! = 1`. -/
theorem barnesSuperfactorial_eq_range {n : ℕ} (hn : 1 ≤ n) :
    barnesSuperfactorial n = barnesSuperfactorialRange n := by
  unfold barnesSuperfactorial barnesSuperfactorialRange
  have hrange : Finset.range n = insert 0 (Finset.Icc 1 (n - 1)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hrange, Finset.prod_insert (by simp), Nat.factorial_zero, one_mul]

/-- Strict positivity `0 < barnesSuperfactorial n` for all `n ∈ ℕ`
(`\label{dn05:ump:prop:volume-recurrence}`). -/
theorem barnesSuperfactorial_pos (n : ℕ) : 0 < barnesSuperfactorial n := by
  unfold barnesSuperfactorial
  refine Finset.prod_pos ?_
  intro j _
  exact Nat.factorial_pos j

/-- Step recurrence `barnesSuperfactorial (n + 1) = barnesSuperfactorial n * n!` for `n ≥ 1`
(`\label{dn05:ump:prop:volume-recurrence}`). -/
theorem barnesSuperfactorial_succ {n : ℕ} (hn : 1 ≤ n) :
    barnesSuperfactorial (n + 1) = barnesSuperfactorial n * Nat.factorial n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_add_of_le' hn
  unfold barnesSuperfactorial
  simp only [Nat.add_sub_cancel]
  rw [icc_one_succ, Finset.prod_insert (by simp), mul_comm]

/-- Strict positivity `0 < vol(U(n))` for all `n ∈ ℕ`. -/
theorem compactUnitaryVolume_pos (n : ℕ) : 0 < compactUnitaryVolume n := by
  unfold compactUnitaryVolume
  have h2pi : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
  have hden : (0 : ℝ) < (barnesSuperfactorial n : ℝ) := by
    exact_mod_cast barnesSuperfactorial_pos n
  exact div_pos (pow_pos h2pi _) hden

/-- Odd-sphere fibration step `vol(U(n + 1)) = ((2π)^{n + 1} / n!) * vol(U(n))` for `n ≥ 2`
(`\label{dn05:ump:prop:volume-recurrence}`). -/
theorem compactUnitaryVolume_succ {n : ℕ} (hn : 2 ≤ n) : compactUnitaryVolume (n + 1) =
      (2 * Real.pi) ^ (n + 1) / (Nat.factorial n : ℝ) * compactUnitaryVolume n := by
  have hn1 : 1 ≤ n := le_trans (by decide) hn
  have hd : fundamentalDegreeSum (n + 1) = (n + 1) + fundamentalDegreeSum n := by
    unfold fundamentalDegreeSum
    rw [icc_one_succ, Finset.sum_insert (by simp)]
  unfold compactUnitaryVolume
  rw [hd, pow_add, barnesSuperfactorial_succ hn1, Nat.cast_mul]
  have hfn : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have hbs : (barnesSuperfactorial n : ℝ) ≠ 0 := by exact_mod_cast (barnesSuperfactorial_pos n).ne'
  field_simp

/-- Macdonald odd-sphere product formula `vol(U(n)) = ∏_{j=1}^n (2π)^j / (j - 1)!` for `n ≥ 2`
(`\label{dn05:ump:prop:volume-recurrence}`). -/
theorem compactUnitaryVolume_eq_prod_oddSphere {n : ℕ} (hn : 2 ≤ n) :
    compactUnitaryVolume n = ∏ j ∈ Finset.Icc 1 n, oddSphereMacdonaldFactor j := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero =>
    have hicc2 : Finset.Icc 1 (0 + 2) = {1, 2} := by decide
    have hd2 : fundamentalDegreeSum (0 + 2) = 3 := by decide
    unfold compactUnitaryVolume oddSphereMacdonaldFactor
    rw [hicc2, Finset.prod_pair (by decide), hd2, barnesSuperfactorial_two]
    norm_num
    ring
  | succ m ih =>
    have hm2 : 2 ≤ m + 2 := by omega
    have hstep : m + 1 + 2 = (m + 2) + 1 := by omega
    rw [hstep, compactUnitaryVolume_succ hm2, ih hm2]
    conv_rhs => rw [icc_one_succ, Finset.prod_insert (by simp)]
    congr 1

/-- Euler–Tate Gamma evaluation `(2π)^j / Γ(j) = (2π)^j / (j - 1)!` for all `j ≥ 1`
(`\label{dn05:ump:thm:gamma-matching}`). -/
theorem tateComplexGammaInv_eq_oddSphere {j : ℕ} (hj : 1 ≤ j) :
    tateComplexGammaInv j = oddSphereMacdonaldFactor j := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := Nat.exists_eq_add_of_le' hj
  unfold tateComplexGammaInv oddSphereMacdonaldFactor
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial]

/-- Gross's motivic `Real.Gamma` matching theorem (Gross 1997, Sections 3–4):
`∏_{j=1}^n (2π)^j / Γ(j) = (2π)^{n(n+1)/2} / ∏_{j=1}^{n-1} j! = vol(U(n))` for all `n ≥ 2`. -/
theorem motivicArchimedeanProduct_eq_compactUnitaryVolume {n : ℕ} (hn : 2 ≤ n) :
    motivicArchimedeanProduct n =
      (2 * Real.pi) ^ (n * (n + 1) / 2) /
        (∏ j ∈ Finset.Icc 1 (n - 1), (Nat.factorial j : ℝ)) ∧
      motivicArchimedeanProduct n = compactUnitaryVolume n := by
  have heq : motivicArchimedeanProduct n = compactUnitaryVolume n := by
    unfold motivicArchimedeanProduct
    rw [compactUnitaryVolume_eq_prod_oddSphere hn]
    refine Finset.prod_congr rfl ?_
    intro j hj
    rw [Finset.mem_Icc] at hj
    exact tateComplexGammaInv_eq_oddSphere hj.1
  refine ⟨?_, heq⟩
  rw [heq]
  unfold compactUnitaryVolume barnesSuperfactorial
  rw [fundamentalDegreeSum_eq_div, Nat.cast_prod]

/-- Circle-fiber volume quotient `vol(U(n)) / (2π) = (2π)^{n(n+1)/2 - 1} / ∏_{j=1}^{n-1} j!` for
all `n ≥ 2` (`\label{dn05:ump:thm:gamma-matching}`). -/
theorem compactUnitaryVolume_div_two_pi {n : ℕ} (hn : 2 ≤ n) :
    compactUnitaryVolume n / (2 * Real.pi) =
      (2 * Real.pi) ^ (n * (n + 1) / 2 - 1) / (barnesSuperfactorial n : ℝ) := by
  have hd_ge : 1 ≤ n * (n + 1) / 2 := by
    have hprod : 2 ≤ n * (n + 1) := by nlinarith
    omega
  have h2pi_ne : 2 * Real.pi ≠ 0 := by linarith [Real.pi_pos]
  unfold compactUnitaryVolume
  rw [fundamentalDegreeSum_eq_div]
  obtain ⟨k, hk⟩ : ∃ k, n * (n + 1) / 2 = k + 1 := Nat.exists_eq_add_of_le' hd_ge
  rw [hk, Nat.add_sub_cancel, pow_succ, div_div]
  rw [mul_comm (barnesSuperfactorial n : ℝ) (2 * Real.pi)]
  rw [← div_div, mul_div_cancel_right₀ _ h2pi_ne]

/-- Derived `SU(n)` archimedean Gamma product equals `vol(U(n)) / (2π)` for all `n ≥ 2`
(`\label{dn05:ump:thm:gamma-matching}`). -/
theorem derivedMotivicGammaProduct_eq_div_two_pi {n : ℕ} (hn : 2 ≤ n) :
    (∏ j ∈ Finset.Icc 2 n, tateComplexGammaInv j) = compactUnitaryVolume n / (2 * Real.pi) := by
  have hn1 : 1 ≤ n := le_trans (by decide) hn
  have htot := (motivicArchimedeanProduct_eq_compactUnitaryVolume hn).2
  unfold motivicArchimedeanProduct at htot
  rw [icc_one_eq_insert_icc_two hn1, Finset.prod_insert (by simp)] at htot
  have ht1 : tateComplexGammaInv 1 = 2 * Real.pi := by
    unfold tateComplexGammaInv
    simp [Real.Gamma_one]
  rw [ht1] at htot
  have h2pi_ne : 2 * Real.pi ≠ 0 := by linarith [Real.pi_pos]
  rw [← htot, mul_div_cancel_left₀ _ h2pi_ne]

/-- Closed-form volume of `U(2)`: `vol(U(2)) = (2π)^3 = 8π^3`
(`\label{dn05:ump:thm:gamma-matching}`). -/
theorem compactUnitaryVolume_two :
    compactUnitaryVolume 2 = (2 * Real.pi) ^ 3 ∧ compactUnitaryVolume 2 = 8 * Real.pi ^ 3 := by
  have hd2 : fundamentalDegreeSum 2 = 3 := by decide
  unfold compactUnitaryVolume
  rw [hd2, barnesSuperfactorial_two]
  refine ⟨by norm_num, ?_⟩
  norm_num
  ring

/-- Closed-form volume of `U(3)`: `vol(U(3)) = (2π)^6 / 2 = 32π^6`
(`\label{dn05:ump:thm:gamma-matching}`). -/
theorem compactUnitaryVolume_three : compactUnitaryVolume 3 = (2 * Real.pi) ^ 6 / 2 ∧
      compactUnitaryVolume 3 = 32 * Real.pi ^ 6 := by
  have hd3 : fundamentalDegreeSum 3 = 6 := by decide
  have hb3 : barnesSuperfactorial 3 = 2 := by decide
  unfold compactUnitaryVolume
  rw [hd3, hb3]
  refine ⟨by norm_num, ?_⟩
  norm_num
  ring

/-- Closed-form volume of `U(4)`: `vol(U(4)) = (2π)^{10} / 12 = (256 / 3) * π^{10}`
(`\label{dn05:ump:thm:gamma-matching}`). -/
theorem compactUnitaryVolume_four : compactUnitaryVolume 4 = (2 * Real.pi) ^ 10 / 12 ∧
      compactUnitaryVolume 4 = 256 / 3 * Real.pi ^ 10 := by
  have hd4 : fundamentalDegreeSum 4 = 10 := by decide
  have hb4 : barnesSuperfactorial 4 = 12 := by decide
  unfold compactUnitaryVolume
  rw [hd4, hb4]
  refine ⟨by norm_num, ?_⟩
  norm_num
  ring

/-! ### 4. Sharpness of the Barnes Superfactorial and Quadratic Character Twist -/

/-- For every rank `n ≥ 3`, the Barnes superfactorial satisfies `2 ≤ barnesSuperfactorial n`
(`\label{dn05:ump:thm:barnes-sharpness}`). -/
theorem barnesSuperfactorial_ge_two {n : ℕ} (hn : 3 ≤ n) : 2 ≤ barnesSuperfactorial n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero =>
    decide
  | succ m ih =>
    have hm3 : 3 ≤ m + 3 := by omega
    have hstep : m + 1 + 3 = (m + 3) + 1 := by omega
    rw [hstep, barnesSuperfactorial_succ (by omega)]
    have hfac : 1 ≤ Nat.factorial (m + 3) := Nat.factorial_pos (m + 3)
    have hprev : 2 ≤ barnesSuperfactorial (m + 3) := ih hm3
    nlinarith

/-- Rank-two coincidence: at `n = 2`, the un-divided power `(2π)^{n(n+1)/2}` equals `vol(U(2))`
(`\label{dn05:ump:thm:barnes-sharpness}`). -/
theorem naiveTwoPiPow_eq_compactUnitaryVolume_two :
    (2 * Real.pi) ^ (2 * (2 + 1) / 2) = compactUnitaryVolume 2 := by
  have hexp : 2 * (2 + 1) / 2 = 3 := by decide
  rw [hexp, compactUnitaryVolume_two.1]

/-- Higher-rank strict inequality: for every `n ≥ 3`, `vol(U(n)) < (2π)^{n(n+1)/2}`
(`\label{dn05:ump:thm:barnes-sharpness}`). -/
theorem compactUnitaryVolume_lt_naiveTwoPiPow {n : ℕ} (hn : 3 ≤ n) :
    compactUnitaryVolume n < (2 * Real.pi) ^ (n * (n + 1) / 2) := by
  unfold compactUnitaryVolume
  rw [fundamentalDegreeSum_eq_div]
  have h2pi_pos : 0 < (2 * Real.pi) ^ (n * (n + 1) / 2) := by
    refine pow_pos ?_ _
    linarith [Real.pi_pos]
  have hbs_gt_one : (1 : ℝ) < (barnesSuperfactorial n : ℝ) := by
    have hbs2 : (2 : ℝ) ≤ (barnesSuperfactorial n : ℝ) := by
      exact_mod_cast barnesSuperfactorial_ge_two hn
    linarith
  exact div_lt_self h2pi_pos hbs_gt_one

/-- Exact rank characterization: among `n ≥ 2`, `vol(U(n)) = (2π)^{n(n+1)/2}` holds if and only if
`n = 2` (`\label{dn05:ump:thm:barnes-sharpness}`). -/
theorem compactUnitaryVolume_eq_naiveTwoPiPow_iff {n : ℕ} (hn : 2 ≤ n) :
    compactUnitaryVolume n = (2 * Real.pi) ^ (n * (n + 1) / 2) ↔ n = 2 := by
  refine ⟨?_, ?_⟩
  · intro heq
    by_contra hne
    have hn3 : 3 ≤ n := by omega
    have hlt := compactUnitaryVolume_lt_naiveTwoPiPow hn3
    linarith
  · rintro rfl
    exact naiveTwoPiPow_eq_compactUnitaryVolume_two.symm

/-- At every odd degree `2k + 1`, the inert local Euler factor is strictly smaller than the
untwisted split local Euler factor (`\label{dn05:ump:thm:twist-sharpness}`). -/
theorem inert_localEulerFactorReal_lt_split_odd {q : ℕ} (hq : 2 ≤ q) (k : ℕ) :
    localEulerFactorReal q (-1) (2 * k + 1) < localEulerFactorReal q 1 (2 * k + 1) := by
  have hpos_split : 0 < localInverseEulerFactorReal q 1 (2 * k + 1) :=
    localInverseEulerFactorReal_pos hq (Or.inl rfl) (by omega)
  have hlt_inv : localInverseEulerFactorReal q 1 (2 * k + 1) <
      localInverseEulerFactorReal q (-1) (2 * k + 1) := by
    unfold localInverseEulerFactorReal
    rw [Int.cast_one, Int.cast_neg, Int.cast_one, neg_div]
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hpos : 0 < (1 : ℝ) / (q : ℝ) ^ (2 * k + 1) := by positivity
    linarith
  unfold localEulerFactorReal
  exact inv_strictAnti₀ hpos_split hlt_inv

/-- At every even degree `2k`, the inert sign `(-1)^{2k}` and split sign `+1` produce identical
local Euler factors (`\label{dn05:ump:thm:twist-sharpness}`). -/
theorem inert_localEulerFactorReal_eq_split_even (q : ℕ) (k : ℕ) :
    localEulerFactorReal q ((-1 : ℤ) ^ (2 * k)) (2 * k) = localEulerFactorReal q 1 (2 * k) := by
  rw [frobeniusSign_pow_even (Or.inr rfl) k]

private lemma inert_localEulerFactorReal_le_split {q : ℕ} (hq : 2 ≤ q) (j : ℕ) :
    localEulerFactorReal q ((-1 : ℤ) ^ j) j ≤ localEulerFactorReal q (1 ^ j) j := by
  rw [one_pow]
  rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2k : k + k = 2 * k := by ring
    rw [h2k, inert_localEulerFactorReal_eq_split_even q k]
  · rw [frobeniusSign_pow_odd (Or.inr rfl) k]
    exact le_of_lt (inert_localEulerFactorReal_lt_split_odd hq k)

private lemma finset_prod_lt_prod_of_mem_lt {s : Finset ℕ} {f g : ℕ → ℝ}
    (hpos : ∀ x ∈ s, 0 < f x) (hle : ∀ x ∈ s, f x ≤ g x)
    {j₀ : ℕ} (hj₀ : j₀ ∈ s) (hlt : f j₀ < g j₀) :
    (∏ x ∈ s, f x) < ∏ x ∈ s, g x := by
  rw [← Finset.insert_erase hj₀]
  rw [Finset.prod_insert (by simp)]
  rw [Finset.prod_insert (by simp)]
  have hf_erase_pos : 0 < ∏ x ∈ s.erase j₀, f x := by
    refine Finset.prod_pos ?_
    intro x hx
    exact hpos x (Finset.mem_of_mem_erase hx)
  have hg_j₀_pos : 0 < g j₀ := lt_trans (hpos j₀ hj₀) hlt
  have hprod_le : (∏ x ∈ s.erase j₀, f x) ≤ ∏ x ∈ s.erase j₀, g x := by
    refine Finset.prod_le_prod₀ ?_ ?_
    · intro x hx
      exact le_of_lt (hpos x (Finset.mem_of_mem_erase hx))
    · intro x hx
      exact hle x (Finset.mem_of_mem_erase hx)
  calc
    f j₀ * ∏ x ∈ s.erase j₀, f x < g j₀ * ∏ x ∈ s.erase j₀, f x :=
      mul_lt_mul_of_pos_right hlt hf_erase_pos
    _ ≤ g j₀ * ∏ x ∈ s.erase j₀, g x := mul_le_mul_of_nonneg_left hprod_le (le_of_lt hg_j₀_pos)

/-- Quadratic character twist sharpness on `U_{E/F}(n)`: for every `n ≥ 2` and `q ≥ 2`, replacing
`(-1)^j` by `+1` strictly increases (hence alters) `L_q(M_{U(n)}^\vee(1))`
(`\label{dn05:ump:thm:twist-sharpness}`). -/
theorem inert_unitary_motiveLFactorReal_strict_separation {n q : ℕ} (hn : 2 ≤ n) (hq : 2 ≤ q) :
    motiveLFactorReal { rank := n, frobeniusSign := -1, isDerivedSU := false } q <
      motiveLFactorReal { rank := n, frobeniusSign := 1, isDerivedSU := false } q ∧
      motiveLFactorReal { rank := n, frobeniusSign := -1, isDerivedSU := false } q ≠
        motiveLFactorReal { rank := n, frobeniusSign := 1, isDerivedSU := false } q := by
  have hlt : motiveLFactorReal { rank := n, frobeniusSign := -1, isDerivedSU := false } q <
      motiveLFactorReal { rank := n, frobeniusSign := 1, isDerivedSU := false } q := by
    unfold motiveLFactorReal motiveDegreeRange motiveMinDegree
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine finset_prod_lt_prod_of_mem_lt ?_ ?_ (j₀ := 1) ?_ ?_
    · intro j hj
      rw [Finset.mem_Icc] at hj
      exact localEulerFactorReal_pos hq (int_sign_pow_dichotomy (Or.inr rfl) j) hj.1
    · intro j _
      exact inert_localEulerFactorReal_le_split hq j
    · rw [Finset.mem_Icc]
      exact ⟨le_refl 1, by omega⟩
    · simpa using inert_localEulerFactorReal_lt_split_odd hq 0
  exact ⟨hlt, ne_of_lt hlt⟩

/-- Quadratic character twist sharpness on `SU_{E/F}(n)` for `n ≥ 3`: the odd cubic invariant `j =
3` strictly separates the inert and split local `L`-factors for all `q ≥ 2`
(`\label{dn05:ump:thm:twist-sharpness}`). -/
theorem inert_specialUnitary_motiveLFactorReal_strict_separation {n q : ℕ} (hn : 3 ≤ n)
    (hq : 2 ≤ q) :
    motiveLFactorReal { rank := n, frobeniusSign := -1, isDerivedSU := true } q <
      motiveLFactorReal { rank := n, frobeniusSign := 1, isDerivedSU := true } q ∧
      motiveLFactorReal { rank := n, frobeniusSign := -1, isDerivedSU := true } q ≠
        motiveLFactorReal { rank := n, frobeniusSign := 1, isDerivedSU := true } q := by
  have hlt : motiveLFactorReal { rank := n, frobeniusSign := -1, isDerivedSU := true } q <
      motiveLFactorReal { rank := n, frobeniusSign := 1, isDerivedSU := true } q := by
    unfold motiveLFactorReal motiveDegreeRange motiveMinDegree
    simp only [↓reduceIte]
    refine finset_prod_lt_prod_of_mem_lt ?_ ?_ (j₀ := 3) ?_ ?_
    · intro j hj
      rw [Finset.mem_Icc] at hj
      exact localEulerFactorReal_pos hq (int_sign_pow_dichotomy (Or.inr rfl) j) (by omega)
    · intro j _
      exact inert_localEulerFactorReal_le_split hq j
    · rw [Finset.mem_Icc]
      exact ⟨by decide, hn⟩
    · simpa using inert_localEulerFactorReal_lt_split_odd hq 1
  exact ⟨hlt, ne_of_lt hlt⟩

/-- Rank-two special unitary coincidence `SU_{E/F}(2) ≅ SL₂`: at `n = 2`, the inert and split
derived motives have identical local `L`-factors (`\label{dn05:ump:thm:twist-sharpness}`). -/
theorem inert_specialUnitary_motiveLFactorReal_eq_split_two (q : ℕ) :
    motiveLFactorReal { rank := 2, frobeniusSign := -1, isDerivedSU := true } q =
      motiveLFactorReal { rank := 2, frobeniusSign := 1, isDerivedSU := true } q := by
  unfold motiveLFactorReal motiveDegreeRange motiveMinDegree
  simp only [↓reduceIte]
  have hicc : Finset.Icc 2 2 = {2} := by decide
  rw [hicc, Finset.prod_singleton, Finset.prod_singleton]
  norm_num

end RepresentationTheory.PadicGroups.UnitaryMotiveProduct

end
