module

public import PaperLib.Algebra.NonAssociative.MockPoisson.AntiAssociative
public import PaperLib.Algebra.NonAssociative.MockPoisson.MockLie

/-!
# Generalized $\varepsilon$-Poisson, Mock-Poisson, and Generalized Mock-Poisson Algebras

Coordinate-free foundational theory of generalized $\varepsilon$-Poisson algebras, generalized
mock-Poisson algebras ($\varepsilon = -1$), mock-Poisson algebras ($D = 0$), and generalized Poisson
algebras ($\varepsilon = 1$) over arbitrary commutative rings `R`, together with derivation-bracket
constructions and concrete rational witnesses.

## Main definitions

- `PaperLib.LinearMap.IsGenEpsilonPoisson`: sign-parametrized generalized $\varepsilon$-Poisson
  structures.
- `PaperLib.LinearMap.IsGenMockPoisson`: generalized mock-Poisson structures ($\varepsilon = -1$).
- `PaperLib.LinearMap.IsMockPoisson`: ordinary mock-Poisson structures ($D = 0$).
- `PaperLib.LinearMap.IsGenPoisson`: generalized Poisson structures ($\varepsilon = 1$).
- `PaperLib.LinearMap.derivCommBracket`: Cao–Normatov–Omirov–Ruan derivation commutator bracket.
- `PaperLib.LinearMap.antiDerivBracket`: symmetric derivation bracket for generalized mock-Poisson
  algebras.

## Main results

- `PaperLib.LinearMap.IsBilDeriv.restrict`: restriction of a bilinear derivation to a `D`-stable
  bilinear subalgebra.
- `PaperLib.LinearMap.isGenEpsilonPoisson_zero`, `PaperLib.LinearMap.IsGenEpsilonPoisson.restrict`,
  `PaperLib.LinearMap.IsGenEpsilonPoisson.quotient` (and specializations for `IsGenMockPoisson`,
  `IsMockPoisson`, and `IsGenPoisson`): zero structures, subalgebra restrictions, and ideal
  quotients.
- `PaperLib.LinearMap.isGenPoisson_derivCommBracket`,
  `PaperLib.LinearMap.isGenMockPoisson_antiDerivBracket`,
  `PaperLib.LinearMap.IsAntiZinbielMul.isGenMockPoisson_commBracket_antiDerivBracket`:
  derivation-bracket and anti-Zinbiel constructions.
- `PaperLib.LinearMap.isGenMockPoisson_freeACA3Mul_antiDerivBracket`,
  `PaperLib.LinearMap.exists_freeACA3Mul_gradingDeriv_ne_zero`,
  `PaperLib.LinearMap.not_isMockPoisson_freeACA3Mul_antiDerivBracket`,
  `PaperLib.LinearMap.isMockPoisson_zero_nilMockLieRat`,
  `PaperLib.LinearMap.isGenMockPoisson_zero_nilMockLieRat`:
  concrete 7-dimensional non-mock-Poisson witness and 3-dimensional nilpotent witness over `ℚ`.

## References

- D. Burde and A. Fialowski, *Jacobi–Jordan algebras*, Linear Algebra Appl. 459 (2014), 586–594,
  DOI `10.1016/j.laa.2014.07.034`.
- P. Zusmanovich, *Special and exceptional mock-Lie algebras*, Linear Algebra Appl. 518 (2017),
  79–96, DOI `10.1016/j.laa.2016.12.029`.
- L. M. Camacho, I. Kaygorodov, V. Lopatkin, and M. A. M. Salim, *The variety of dual mock-Lie
  algebras*, Commun. Math. 28 (2020), 161–178, DOI `10.2478/cm-2020-0019`.
-/

public section

namespace PaperLib.LinearMap

section BasicDefs

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-! ### 1. Derivation restriction helper -/

/-- Any bilinear derivation `D` leaving a bilinear subalgebra `S` invariant restricts to a
bilinear derivation on `restrictBil M hS`. -/
theorem IsBilDeriv.restrict {M : A →ₗ[R] A →ₗ[R] A} {D : A →ₗ[R] A} (hD : IsBilDeriv M D)
    {S : Submodule R A} (hS : IsBilSubalg M S) (hDS : Submodule.map D S ≤ S) :
    IsBilDeriv (restrictBil M hS)
      (D.restrict fun _ hx ↦ hDS (Submodule.mem_map_of_mem hx)) := by
  rw [isBilDeriv_iff]
  intro x y
  apply Subtype.ext
  simp only [LinearMap.restrict_apply, restrictBil_apply, Submodule.coe_add]
  exact hD.map_mul x.1 y.1

/-! ### 2. Generalized ε-Poisson structures -/

/-- A quadruple `(M, B, D)` on an `R`-module `A` is a *generalized `ε`-Poisson structure* if `M`
is `ε`-commutative and `ε`-associative, `B` is `(-ε)`-commutative and satisfies the Jacobi
identity, `D` is a bilinear derivation of both `M` and `B`, and
`B (M x y) z = ε • M x (B y z) + ε • M (B x z) y + M (M x y) (D z)` holds identically. -/
def IsGenEpsilonPoisson (ε : R) (M B : A →ₗ[R] A →ₗ[R] A) (D : A →ₗ[R] A) : Prop :=
  (∀ x y : A, M x y = ε • M y x) ∧
    (∀ x y z : A, M (M x y) z = ε • M x (M y z)) ∧
    (∀ x y : A, B x y = -(ε • B y x)) ∧
    (∀ x y z : A, LinearMap.cyclicSum (fun a b c ↦ B (B a b) c) x y z = 0) ∧
    IsBilDeriv M D ∧ IsBilDeriv B D ∧
    (∀ x y z : A, B (M x y) z = ε • M x (B y z) + ε • M (B x z) y + M (M x y) (D z))

/-- Definitional unfolding of `PaperLib.LinearMap.IsGenEpsilonPoisson`. -/
theorem isGenEpsilonPoisson_def (ε : R) (M B : A →ₗ[R] A →ₗ[R] A) (D : A →ₗ[R] A) :
    IsGenEpsilonPoisson ε M B D =
      ((∀ x y : A, M x y = ε • M y x) ∧
        (∀ x y z : A, M (M x y) z = ε • M x (M y z)) ∧
        (∀ x y : A, B x y = -(ε • B y x)) ∧
        (∀ x y z : A, LinearMap.cyclicSum (fun a b c ↦ B (B a b) c) x y z = 0) ∧
        IsBilDeriv M D ∧ IsBilDeriv B D ∧
        (∀ x y z : A, B (M x y) z = ε • M x (B y z) + ε • M (B x z) y + M (M x y) (D z))) := by
  rfl

/-- Characterization of `PaperLib.LinearMap.IsGenEpsilonPoisson`. -/
@[grind =]
theorem isGenEpsilonPoisson_iff {ε : R} {M B : A →ₗ[R] A →ₗ[R] A} {D : A →ₗ[R] A} :
    IsGenEpsilonPoisson ε M B D ↔
      (∀ x y : A, M x y = ε • M y x) ∧
        (∀ x y z : A, M (M x y) z = ε • M x (M y z)) ∧
        (∀ x y : A, B x y = -(ε • B y x)) ∧
        (∀ x y z : A, LinearMap.cyclicSum (fun a b c ↦ B (B a b) c) x y z = 0) ∧
        IsBilDeriv M D ∧ IsBilDeriv B D ∧
        (∀ x y z : A, B (M x y) z = ε • M x (B y z) + ε • M (B x z) y + M (M x y) (D z)) := by
  rfl

/-- `ε`-commutativity `M x y = ε • M y x` from `PaperLib.LinearMap.IsGenEpsilonPoisson`. -/
theorem IsGenEpsilonPoisson.mul_comm_eps {ε : R} {M B : A →ₗ[R] A →ₗ[R] A} {D : A →ₗ[R] A}
    (h : IsGenEpsilonPoisson ε M B D) (x y : A) : M x y = ε • M y x := h.1 x y

/-- `ε`-associativity `M (M x y) z = ε • M x (M y z)` from
`PaperLib.LinearMap.IsGenEpsilonPoisson`. -/
theorem IsGenEpsilonPoisson.mul_assoc_eps {ε : R} {M B : A →ₗ[R] A →ₗ[R] A} {D : A →ₗ[R] A}
    (h : IsGenEpsilonPoisson ε M B D) (x y z : A) : M (M x y) z = ε • M x (M y z) := h.2.1 x y z

/-- `(-ε)`-commutativity `B x y = -(ε • B y x)` from `PaperLib.LinearMap.IsGenEpsilonPoisson`. -/
theorem IsGenEpsilonPoisson.bracket_comm_neg_eps {ε : R} {M B : A →ₗ[R] A →ₗ[R] A}
    {D : A →ₗ[R] A} (h : IsGenEpsilonPoisson ε M B D) (x y : A) :
    B x y = -(ε • B y x) := h.2.2.1 x y

/-- Cyclic Jacobi identity `B (B x y) z + B (B y z) x + B (B z x) y = 0` from
`PaperLib.LinearMap.IsGenEpsilonPoisson`. -/
theorem IsGenEpsilonPoisson.bracket_jacobi {ε : R} {M B : A →ₗ[R] A →ₗ[R] A} {D : A →ₗ[R] A}
    (h : IsGenEpsilonPoisson ε M B D) (x y z : A) :
    B (B x y) z + B (B y z) x + B (B z x) y = 0 := h.2.2.2.1 x y z

/-- Bilinear derivation property of `D` for `M` from `PaperLib.LinearMap.IsGenEpsilonPoisson`. -/
theorem IsGenEpsilonPoisson.isBilDeriv_mul {ε : R} {M B : A →ₗ[R] A →ₗ[R] A} {D : A →ₗ[R] A}
    (h : IsGenEpsilonPoisson ε M B D) : IsBilDeriv M D := h.2.2.2.2.1

/-- Bilinear derivation property of `D` for `B` from `PaperLib.LinearMap.IsGenEpsilonPoisson`. -/
theorem IsGenEpsilonPoisson.isBilDeriv_bracket {ε : R} {M B : A →ₗ[R] A →ₗ[R] A} {D : A →ₗ[R] A}
    (h : IsGenEpsilonPoisson ε M B D) : IsBilDeriv B D := h.2.2.2.2.2.1

/-- Generalized `ε`-Poisson compatibility identity from
`PaperLib.LinearMap.IsGenEpsilonPoisson`. -/
theorem IsGenEpsilonPoisson.compat {ε : R} {M B : A →ₗ[R] A →ₗ[R] A} {D : A →ₗ[R] A}
    (h : IsGenEpsilonPoisson ε M B D) (x y z : A) :
    B (M x y) z = ε • M x (B y z) + ε • M (B x z) y + M (M x y) (D z) :=
  h.2.2.2.2.2.2 x y z

/-- The zero structure `(0, 0, 0)` is generalized `ε`-Poisson for every `ε : R`. -/
theorem isGenEpsilonPoisson_zero (ε : R) :
    IsGenEpsilonPoisson ε (0 : A →ₗ[R] A →ₗ[R] A) (0 : A →ₗ[R] A →ₗ[R] A) 0 := by
  exact ⟨fun _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ ↦ by simp,
    fun _ _ _ ↦ by simp [LinearMap.cyclicSum_apply],
    isBilDeriv_zero _, isBilDeriv_zero _, fun _ _ _ ↦ by simp⟩

/-- Restriction of a generalized `ε`-Poisson structure to a `D`-stable two-operator subalgebra.
-/
theorem IsGenEpsilonPoisson.restrict {ε : R} {M B : A →ₗ[R] A →ₗ[R] A} {D : A →ₗ[R] A}
    (h : IsGenEpsilonPoisson ε M B D) {S : Submodule R A} (hS : IsTwoOpSubalgebra M B S)
    (hDS : Submodule.map D S ≤ S) :
    IsGenEpsilonPoisson ε (restrictBil M hS.isBilSubalg_left)
      (restrictBil B hS.isBilSubalg_right)
      (D.restrict fun _ hx ↦ hDS (Submodule.mem_map_of_mem hx)) := by
  refine ⟨fun x y ↦ Subtype.ext ?_, fun x y z ↦ Subtype.ext ?_, fun x y ↦ Subtype.ext ?_,
    fun x y z ↦ Subtype.ext ?_, h.isBilDeriv_mul.restrict hS.isBilSubalg_left hDS,
    h.isBilDeriv_bracket.restrict hS.isBilSubalg_right hDS, fun x y z ↦ Subtype.ext ?_⟩
  · simp only [restrictBil_apply, SetLike.val_smul]; exact h.mul_comm_eps x.1 y.1
  · simp only [restrictBil_apply, SetLike.val_smul]; exact h.mul_assoc_eps x.1 y.1 z.1
  · simp only [restrictBil_apply, Submodule.coe_neg, SetLike.val_smul]
    exact h.bracket_comm_neg_eps x.1 y.1
  · simp only [LinearMap.cyclicSum_apply, Submodule.coe_add, restrictBil_apply, Submodule.coe_zero]
    exact h.bracket_jacobi x.1 y.1 z.1
  · simp only [restrictBil_apply, Submodule.coe_add, SetLike.val_smul, LinearMap.restrict_apply]
    exact h.compat x.1 y.1 z.1

/-- Quotient of a generalized `ε`-Poisson structure by a `D`-stable two-operator ideal. -/
theorem IsGenEpsilonPoisson.quotient {ε : R} {M B : A →ₗ[R] A →ₗ[R] A} {D : A →ₗ[R] A}
    (h : IsGenEpsilonPoisson ε M B D) {I : Submodule R A} (hI : IsTwoOpIdeal M B I)
    (hDI : Submodule.map D I ≤ I) :
    IsGenEpsilonPoisson ε (quotientBil M hI.isBilIdeal_left)
      (quotientBil B hI.isBilIdeal_right)
      (I.mapQ I D (Submodule.map_le_iff_le_comap.mp hDI)) := by
  refine ⟨fun q₁ q₂ ↦ ?_, fun q₁ q₂ q₃ ↦ ?_, fun q₁ q₂ ↦ ?_, fun q₁ q₂ q₃ ↦ ?_,
    h.isBilDeriv_mul.quotient hI.isBilIdeal_left hDI,
    h.isBilDeriv_bracket.quotient hI.isBilIdeal_right hDI, fun q₁ q₂ q₃ ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := I.mkQ_surjective q₁; obtain ⟨y, rfl⟩ := I.mkQ_surjective q₂
    rw [quotientBil_mk_mk, quotientBil_mk_mk, h.mul_comm_eps x y, map_smul]
  · obtain ⟨x, rfl⟩ := I.mkQ_surjective q₁; obtain ⟨y, rfl⟩ := I.mkQ_surjective q₂
    obtain ⟨z, rfl⟩ := I.mkQ_surjective q₃
    rw [quotientBil_mk_mk, quotientBil_mk_mk, quotientBil_mk_mk, quotientBil_mk_mk,
      h.mul_assoc_eps x y z, map_smul]
  · obtain ⟨x, rfl⟩ := I.mkQ_surjective q₁; obtain ⟨y, rfl⟩ := I.mkQ_surjective q₂
    rw [quotientBil_mk_mk, quotientBil_mk_mk, h.bracket_comm_neg_eps x y, map_neg, map_smul]
  · obtain ⟨x, rfl⟩ := I.mkQ_surjective q₁; obtain ⟨y, rfl⟩ := I.mkQ_surjective q₂
    obtain ⟨z, rfl⟩ := I.mkQ_surjective q₃
    simp only [LinearMap.cyclicSum_apply, quotientBil_mk_mk, ← map_add, h.bracket_jacobi x y z,
      map_zero]
  · obtain ⟨x, rfl⟩ := I.mkQ_surjective q₁; obtain ⟨y, rfl⟩ := I.mkQ_surjective q₂
    obtain ⟨z, rfl⟩ := I.mkQ_surjective q₃
    simp only [Submodule.mkQ_apply, Submodule.mapQ_apply, quotientBil_mk]
    exact congrArg Submodule.Quotient.mk (h.compat x y z)

/-! ### 3. Generalized mock-Poisson structures (`ε = -1`) -/

/-- A triple `(M, B, D)` is a *generalized mock-Poisson structure* if it is generalized
`(-1)`-Poisson: `M` is anti-commutative and anti-associative, `B` is a mock-Lie bracket, `D` is a
bilinear derivation of both `M` and `B`, and
`B (M x y) z = -M x (B y z) - M (B x z) y + M (M x y) (D z)`. -/
def IsGenMockPoisson (M B : A →ₗ[R] A →ₗ[R] A) (D : A →ₗ[R] A) : Prop :=
  IsGenEpsilonPoisson (-1) M B D

/-- Definitional unfolding of `PaperLib.LinearMap.IsGenMockPoisson`. -/
theorem isGenMockPoisson_def (M B : A →ₗ[R] A →ₗ[R] A) (D : A →ₗ[R] A) :
    IsGenMockPoisson M B D = IsGenEpsilonPoisson (-1) M B D := by rfl

/-- Characterization of `PaperLib.LinearMap.IsGenMockPoisson`. -/
@[grind =]
theorem isGenMockPoisson_iff {M B : A →ₗ[R] A →ₗ[R] A} {D : A →ₗ[R] A} :
    IsGenMockPoisson M B D ↔
      IsAntiCommAntiAssoc M ∧ IsMockLieBracket B ∧ IsBilDeriv M D ∧ IsBilDeriv B D ∧
        ∀ x y z : A, B (M x y) z = -M x (B y z) - M (B x z) y + M (M x y) (D z) := by
  rw [isGenMockPoisson_def, isGenEpsilonPoisson_iff, isAntiCommAntiAssoc_iff,
    isMockLieBracket_iff]
  simp only [neg_one_smul, neg_neg, ← sub_eq_add_neg]
  exact ⟨fun ⟨hmc, hma, hbc, hbj, hdm, hdb, hcomp⟩ ↦ ⟨⟨hmc, hma⟩, ⟨hbc, hbj⟩, hdm, hdb, hcomp⟩,
    fun ⟨⟨hmc, hma⟩, ⟨hbc, hbj⟩, hdm, hdb, hcomp⟩ ↦ ⟨hmc, hma, hbc, hbj, hdm, hdb, hcomp⟩⟩

/-- Anti-commutativity and anti-associativity of `M` from
`PaperLib.LinearMap.IsGenMockPoisson`. -/
theorem IsGenMockPoisson.isAntiCommAntiAssoc {M B : A →ₗ[R] A →ₗ[R] A} {D : A →ₗ[R] A}
    (h : IsGenMockPoisson M B D) : IsAntiCommAntiAssoc M := (isGenMockPoisson_iff.mp h).1

/-- Mock-Lie bracket property of `B` from `PaperLib.LinearMap.IsGenMockPoisson`. -/
theorem IsGenMockPoisson.isMockLieBracket {M B : A →ₗ[R] A →ₗ[R] A} {D : A →ₗ[R] A}
    (h : IsGenMockPoisson M B D) : IsMockLieBracket B := (isGenMockPoisson_iff.mp h).2.1

/-- Bilinear derivation property of `D` for `M` from `PaperLib.LinearMap.IsGenMockPoisson`. -/
theorem IsGenMockPoisson.isBilDeriv_mul {M B : A →ₗ[R] A →ₗ[R] A} {D : A →ₗ[R] A}
    (h : IsGenMockPoisson M B D) : IsBilDeriv M D := (isGenMockPoisson_iff.mp h).2.2.1

/-- Bilinear derivation property of `D` for `B` from `PaperLib.LinearMap.IsGenMockPoisson`. -/
theorem IsGenMockPoisson.isBilDeriv_bracket {M B : A →ₗ[R] A →ₗ[R] A} {D : A →ₗ[R] A}
    (h : IsGenMockPoisson M B D) : IsBilDeriv B D := (isGenMockPoisson_iff.mp h).2.2.2.1

/-- Generalized mock-Poisson compatibility identity from `PaperLib.LinearMap.IsGenMockPoisson`. -/
theorem IsGenMockPoisson.compat {M B : A →ₗ[R] A →ₗ[R] A} {D : A →ₗ[R] A}
    (h : IsGenMockPoisson M B D) (x y z : A) :
    B (M x y) z = -M x (B y z) - M (B x z) y + M (M x y) (D z) :=
  (isGenMockPoisson_iff.mp h).2.2.2.2 x y z

/-- The zero triple `(0, 0, 0)` is generalized mock-Poisson. -/
theorem isGenMockPoisson_zero :
    IsGenMockPoisson (0 : A →ₗ[R] A →ₗ[R] A) (0 : A →ₗ[R] A →ₗ[R] A) 0 :=
  isGenEpsilonPoisson_zero (-1)

/-- Restriction of a generalized mock-Poisson structure to a `D`-stable two-operator subalgebra. -/
theorem IsGenMockPoisson.restrict {M B : A →ₗ[R] A →ₗ[R] A} {D : A →ₗ[R] A}
    (h : IsGenMockPoisson M B D) {S : Submodule R A} (hS : IsTwoOpSubalgebra M B S)
    (hDS : Submodule.map D S ≤ S) :
    IsGenMockPoisson (restrictBil M hS.isBilSubalg_left) (restrictBil B hS.isBilSubalg_right)
      (D.restrict fun _ hx ↦ hDS (Submodule.mem_map_of_mem hx)) :=
  IsGenEpsilonPoisson.restrict h hS hDS

/-- Quotient of a generalized mock-Poisson structure by a `D`-stable two-operator ideal. -/
theorem IsGenMockPoisson.quotient {M B : A →ₗ[R] A →ₗ[R] A} {D : A →ₗ[R] A}
    (h : IsGenMockPoisson M B D) {I : Submodule R A} (hI : IsTwoOpIdeal M B I)
    (hDI : Submodule.map D I ≤ I) :
    IsGenMockPoisson (quotientBil M hI.isBilIdeal_left) (quotientBil B hI.isBilIdeal_right)
      (I.mapQ I D (Submodule.map_le_iff_le_comap.mp hDI)) :=
  IsGenEpsilonPoisson.quotient h hI hDI

/-! ### 4. Mock-Poisson structures (`D = 0`) -/

/-- A pair `(M, B)` is a *mock-Poisson structure* if `(M, B, 0)` is generalized mock-Poisson. -/
def IsMockPoisson (M B : A →ₗ[R] A →ₗ[R] A) : Prop :=
  IsGenMockPoisson M B 0

/-- Definitional unfolding of `PaperLib.LinearMap.IsMockPoisson`. -/
theorem isMockPoisson_def (M B : A →ₗ[R] A →ₗ[R] A) :
    IsMockPoisson M B = IsGenMockPoisson M B 0 := by rfl

/-- Characterization of `PaperLib.LinearMap.IsMockPoisson`. -/
@[grind =]
theorem isMockPoisson_iff {M B : A →ₗ[R] A →ₗ[R] A} :
    IsMockPoisson M B ↔
      IsAntiCommAntiAssoc M ∧ IsMockLieBracket B ∧
        ∀ x y z : A, B (M x y) z = -M x (B y z) - M (B x z) y := by
  rw [isMockPoisson_def, isGenMockPoisson_iff]
  refine ⟨fun ⟨hm, hb, _, _, hc⟩ ↦ ⟨hm, hb, fun x y z ↦ ?_⟩,
    fun ⟨hm, hb, hc⟩ ↦ ⟨hm, hb, isBilDeriv_zero M, isBilDeriv_zero B, fun x y z ↦ ?_⟩⟩ <;>
    simpa only [LinearMap.zero_apply, map_zero, add_zero] using hc x y z

/-- Anti-commutativity and anti-associativity of `M` from `PaperLib.LinearMap.IsMockPoisson`. -/
theorem IsMockPoisson.isAntiCommAntiAssoc {M B : A →ₗ[R] A →ₗ[R] A}
    (h : IsMockPoisson M B) : IsAntiCommAntiAssoc M := (isMockPoisson_iff.mp h).1

/-- Mock-Lie bracket property of `B` from `PaperLib.LinearMap.IsMockPoisson`. -/
theorem IsMockPoisson.isMockLieBracket {M B : A →ₗ[R] A →ₗ[R] A}
    (h : IsMockPoisson M B) : IsMockLieBracket B := (isMockPoisson_iff.mp h).2.1

/-- Mock-Poisson compatibility identity `B (M x y) z = -M x (B y z) - M (B x z) y`. -/
theorem IsMockPoisson.compat {M B : A →ₗ[R] A →ₗ[R] A} (h : IsMockPoisson M B) (x y z : A) :
    B (M x y) z = -M x (B y z) - M (B x z) y := (isMockPoisson_iff.mp h).2.2 x y z

/-- Every mock-Poisson structure `(M, B)` gives a generalized mock-Poisson structure `(M, B, 0)`.
-/
theorem IsMockPoisson.isGenMockPoisson_zero {M B : A →ₗ[R] A →ₗ[R] A}
    (h : IsMockPoisson M B) : IsGenMockPoisson M B 0 := h

/-- The zero pair `(0, 0)` is mock-Poisson. -/
theorem isMockPoisson_zero :
    IsMockPoisson (0 : A →ₗ[R] A →ₗ[R] A) (0 : A →ₗ[R] A →ₗ[R] A) :=
  isGenMockPoisson_zero

/-- Restriction of a mock-Poisson structure to a two-operator subalgebra. -/
theorem IsMockPoisson.restrict {M B : A →ₗ[R] A →ₗ[R] A} (h : IsMockPoisson M B)
    {S : Submodule R A} (hS : IsTwoOpSubalgebra M B S) :
    IsMockPoisson (restrictBil M hS.isBilSubalg_left) (restrictBil B hS.isBilSubalg_right) := by
  rw [isMockPoisson_iff]
  refine ⟨h.isAntiCommAntiAssoc.restrict hS.isBilSubalg_left,
    h.isMockLieBracket.restrict hS.isBilSubalg_right, fun x y z ↦ Subtype.ext ?_⟩
  simp only [restrictBil_apply, Submodule.coe_sub, Submodule.coe_neg]
  exact h.compat x.1 y.1 z.1

/-- Quotient of a mock-Poisson structure by a two-operator ideal. -/
theorem IsMockPoisson.quotient {M B : A →ₗ[R] A →ₗ[R] A} (h : IsMockPoisson M B)
    {I : Submodule R A} (hI : IsTwoOpIdeal M B I) :
    IsMockPoisson (quotientBil M hI.isBilIdeal_left) (quotientBil B hI.isBilIdeal_right) := by
  rw [isMockPoisson_iff]
  refine ⟨h.isAntiCommAntiAssoc.quotient hI.isBilIdeal_left,
    h.isMockLieBracket.quotient hI.isBilIdeal_right, fun q₁ q₂ q₃ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := I.mkQ_surjective q₁
  obtain ⟨y, rfl⟩ := I.mkQ_surjective q₂
  obtain ⟨z, rfl⟩ := I.mkQ_surjective q₃
  simp only [Submodule.mkQ_apply, quotientBil_mk]
  exact congrArg Submodule.Quotient.mk (h.compat x y z)

/-! ### 5. Generalized Poisson structures (`ε = 1`) -/

/-- A triple `(M, B, D)` is a *generalized Poisson structure* if it is generalized `1`-Poisson: `M`
is commutative and associative, `B` is skew-symmetric and satisfies the cyclic Jacobi identity, `D`
is a bilinear derivation of both `M` and `B`, and
`B (M x y) z = M x (B y z) + M (B x z) y + M (M x y) (D z)`. -/
def IsGenPoisson (M B : A →ₗ[R] A →ₗ[R] A) (D : A →ₗ[R] A) : Prop :=
  IsGenEpsilonPoisson 1 M B D

/-- Definitional unfolding of `PaperLib.LinearMap.IsGenPoisson`. -/
theorem isGenPoisson_def (M B : A →ₗ[R] A →ₗ[R] A) (D : A →ₗ[R] A) :
    IsGenPoisson M B D = IsGenEpsilonPoisson 1 M B D := by rfl

/-- Characterization of `PaperLib.LinearMap.IsGenPoisson`. -/
@[grind =]
theorem isGenPoisson_iff {M B : A →ₗ[R] A →ₗ[R] A} {D : A →ₗ[R] A} :
    IsGenPoisson M B D ↔
      (∀ x y : A, M x y = M y x) ∧ M.IsAssociative ∧ (∀ x y : A, B x y = -B y x) ∧
        (∀ x y z : A, LinearMap.cyclicSum (fun a b c ↦ B (B a b) c) x y z = 0) ∧
        IsBilDeriv M D ∧ IsBilDeriv B D ∧
        (∀ x y z : A, B (M x y) z = M x (B y z) + M (B x z) y + M (M x y) (D z)) := by
  rw [isGenPoisson_def, isGenEpsilonPoisson_iff, LinearMap.isAssociative_iff]
  simp only [one_smul]

/-- Commutativity `M x y = M y x` from `PaperLib.LinearMap.IsGenPoisson`. -/
theorem IsGenPoisson.mul_comm {M B : A →ₗ[R] A →ₗ[R] A} {D : A →ₗ[R] A}
    (h : IsGenPoisson M B D) (x y : A) : M x y = M y x := (isGenPoisson_iff.mp h).1 x y

/-- Associativity `M.IsAssociative` from `PaperLib.LinearMap.IsGenPoisson`. -/
theorem IsGenPoisson.isAssociative {M B : A →ₗ[R] A →ₗ[R] A} {D : A →ₗ[R] A}
    (h : IsGenPoisson M B D) : M.IsAssociative := (isGenPoisson_iff.mp h).2.1

/-- Associativity `M (M x y) z = M x (M y z)` from `PaperLib.LinearMap.IsGenPoisson`. -/
theorem IsGenPoisson.mul_assoc {M B : A →ₗ[R] A →ₗ[R] A} {D : A →ₗ[R] A}
    (h : IsGenPoisson M B D) (x y z : A) : M (M x y) z = M x (M y z) := h.isAssociative x y z

/-- Skew-symmetry `B x y = -B y x` from `PaperLib.LinearMap.IsGenPoisson`. -/
theorem IsGenPoisson.bracket_skew {M B : A →ₗ[R] A →ₗ[R] A} {D : A →ₗ[R] A}
    (h : IsGenPoisson M B D) (x y : A) : B x y = -B y x := (isGenPoisson_iff.mp h).2.2.1 x y

/-- Cyclic Jacobi identity `B (B x y) z + B (B y z) x + B (B z x) y = 0` from
`PaperLib.LinearMap.IsGenPoisson`. -/
theorem IsGenPoisson.bracket_jacobi {M B : A →ₗ[R] A →ₗ[R] A} {D : A →ₗ[R] A}
    (h : IsGenPoisson M B D) (x y z : A) :
    B (B x y) z + B (B y z) x + B (B z x) y = 0 := (isGenPoisson_iff.mp h).2.2.2.1 x y z

/-- Bilinear derivation property of `D` for `M` from `PaperLib.LinearMap.IsGenPoisson`. -/
theorem IsGenPoisson.isBilDeriv_mul {M B : A →ₗ[R] A →ₗ[R] A} {D : A →ₗ[R] A}
    (h : IsGenPoisson M B D) : IsBilDeriv M D := (isGenPoisson_iff.mp h).2.2.2.2.1

/-- Bilinear derivation property of `D` for `B` from `PaperLib.LinearMap.IsGenPoisson`. -/
theorem IsGenPoisson.isBilDeriv_bracket {M B : A →ₗ[R] A →ₗ[R] A} {D : A →ₗ[R] A}
    (h : IsGenPoisson M B D) : IsBilDeriv B D := (isGenPoisson_iff.mp h).2.2.2.2.2.1

/-- Generalized Poisson compatibility identity from `PaperLib.LinearMap.IsGenPoisson`. -/
theorem IsGenPoisson.compat {M B : A →ₗ[R] A →ₗ[R] A} {D : A →ₗ[R] A}
    (h : IsGenPoisson M B D) (x y z : A) :
    B (M x y) z = M x (B y z) + M (B x z) y + M (M x y) (D z) :=
  (isGenPoisson_iff.mp h).2.2.2.2.2.2 x y z

/-- The zero triple `(0, 0, 0)` is generalized Poisson. -/
theorem isGenPoisson_zero :
    IsGenPoisson (0 : A →ₗ[R] A →ₗ[R] A) (0 : A →ₗ[R] A →ₗ[R] A) 0 :=
  isGenEpsilonPoisson_zero 1

/-- Restriction of a generalized Poisson structure to a `D`-stable two-operator subalgebra. -/
theorem IsGenPoisson.restrict {M B : A →ₗ[R] A →ₗ[R] A} {D : A →ₗ[R] A}
    (h : IsGenPoisson M B D) {S : Submodule R A} (hS : IsTwoOpSubalgebra M B S)
    (hDS : Submodule.map D S ≤ S) :
    IsGenPoisson (restrictBil M hS.isBilSubalg_left) (restrictBil B hS.isBilSubalg_right)
      (D.restrict fun _ hx ↦ hDS (Submodule.mem_map_of_mem hx)) :=
  IsGenEpsilonPoisson.restrict h hS hDS

/-- Quotient of a generalized Poisson structure by a `D`-stable two-operator ideal. -/
theorem IsGenPoisson.quotient {M B : A →ₗ[R] A →ₗ[R] A} {D : A →ₗ[R] A}
    (h : IsGenPoisson M B D) {I : Submodule R A} (hI : IsTwoOpIdeal M B I)
    (hDI : Submodule.map D I ≤ I) :
    IsGenPoisson (quotientBil M hI.isBilIdeal_left) (quotientBil B hI.isBilIdeal_right)
      (I.mapQ I D (Submodule.map_le_iff_le_comap.mp hDI)) :=
  IsGenEpsilonPoisson.quotient h hI hDI

end BasicDefs

/-! ### 6. Derivation constructions -/

section DerivationConstructions

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Cao–Normatov–Omirov–Ruan derivation commutator bracket `M (D x) y - M x (D y)` attached to
a bilinear product `M` and endomorphism `D`. -/
def derivCommBracket (M : A →ₗ[R] A →ₗ[R] A) (D : A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A :=
  M.comp D - (M.flip.comp D).flip

/-- Definitional unfolding of `PaperLib.LinearMap.derivCommBracket`. -/
theorem derivCommBracket_def (M : A →ₗ[R] A →ₗ[R] A) (D : A →ₗ[R] A) :
    derivCommBracket M D = M.comp D - (M.flip.comp D).flip := by rfl

/-- Evaluation of `PaperLib.LinearMap.derivCommBracket`:
`derivCommBracket M D x y = M (D x) y - M x (D y)`. -/
@[simp, grind =]
theorem derivCommBracket_apply (M : A →ₗ[R] A →ₗ[R] A) (D : A →ₗ[R] A) (x y : A) :
    derivCommBracket M D x y = M (D x) y - M x (D y) := by rfl

private lemma comm_assoc_right_comm {M : A →ₗ[R] A →ₗ[R] A}
    (hcomm : ∀ x y : A, M x y = M y x) (hass : M.IsAssociative) (x y z : A) :
    M (M x y) z = M (M x z) y := by
  rw [hass x y z, hcomm y z, ← hass x z y]

private lemma comm_assoc_cycle {M : A →ₗ[R] A →ₗ[R] A}
    (hcomm : ∀ x y : A, M x y = M y x) (hass : M.IsAssociative) (x y z : A) :
    M (M x y) z = M (M y z) x := by
  rw [hass x y z, hcomm x (M y z)]

private lemma derivCommBracket_deriv {M : A →ₗ[R] A →ₗ[R] A} {D : A →ₗ[R] A}
    (hD : IsBilDeriv M D) (x y : A) :
    D (derivCommBracket M D x y) = M (D (D x)) y - M x (D (D y)) := by
  simp only [derivCommBracket_apply, map_sub, hD.map_mul]; abel

/-- **Cao–Normatov–Omirov–Ruan derivation commutator construction**: for any commutative associative
bilinear product `M` and bilinear derivation `D` of `M`, `(M, derivCommBracket M D, D)` is a
generalized Poisson structure. -/
theorem isGenPoisson_derivCommBracket {M : A →ₗ[R] A →ₗ[R] A} {D : A →ₗ[R] A}
    (hcomm : ∀ x y : A, M x y = M y x) (hass : M.IsAssociative) (hD : IsBilDeriv M D) :
    IsGenPoisson M (derivCommBracket M D) D := by
  rw [isGenPoisson_iff]
  refine ⟨hcomm, hass, fun x y ↦ ?_, fun x y z ↦ ?_, hD, isBilDeriv_iff.mpr fun x y ↦ ?_,
    fun x y z ↦ ?_⟩
  · simp only [derivCommBracket_apply, hcomm (D x) y, hcomm x (D y), neg_sub]
  · have hb : ∀ a b c : A,
        derivCommBracket M D (derivCommBracket M D a b) c =
          M (M (D (D a)) b) c - M (M a (D (D b))) c -
            M (M (D a) b) (D c) + M (M a (D b)) (D c) := fun a b c ↦ by
      rw [derivCommBracket_apply, derivCommBracket_deriv hD a b]
      simp only [derivCommBracket_apply, map_sub, LinearMap.sub_apply]; abel
    simp only [LinearMap.cyclicSum_apply, hb]
    have h1 : M (M x (D (D y))) z = M (M (D (D y)) z) x := by
      rw [hcomm x (D (D y)), comm_assoc_right_comm hcomm hass]
    have h2 : M (M y (D (D z))) x = M (M (D (D z)) x) y := by
      rw [hcomm y (D (D z)), comm_assoc_right_comm hcomm hass]
    have h3 : M (M z (D (D x))) y = M (M (D (D x)) y) z := by
      rw [hcomm z (D (D x)), comm_assoc_right_comm hcomm hass]
    have h4 : M (M (D x) y) (D z) = M (M y (D z)) (D x) := comm_assoc_cycle hcomm hass _ _ _
    have h5 : M (M (D y) z) (D x) = M (M z (D x)) (D y) := comm_assoc_cycle hcomm hass _ _ _
    have h6 : M (M (D z) x) (D y) = M (M x (D y)) (D z) := comm_assoc_cycle hcomm hass _ _ _
    rw [h1, h2, h3, h4, h5, h6]; abel
  · rw [derivCommBracket_deriv hD]; simp only [derivCommBracket_apply]; abel
  · simp only [derivCommBracket_apply, hD.map_mul, map_add, map_sub, LinearMap.add_apply,
      LinearMap.sub_apply]
    have h1 : M (M x (D z)) y = M (M x y) (D z) := comm_assoc_right_comm hcomm hass x (D z) y
    have h2 : M (M (D x) z) y = M (M (D x) y) z := comm_assoc_right_comm hcomm hass (D x) z y
    have h3 : M x (M (D y) z) = M (M x (D y)) z := (hass x (D y) z).symm
    have h4 : M x (M y (D z)) = M (M x y) (D z) := (hass x y (D z)).symm
    rw [h1, h2, h3, h4]; abel

/-- Symmetric derivation bracket `M (D x) y + M (D y) x` attached to a bilinear product `M` and
endomorphism `D`. -/
def antiDerivBracket (M : A →ₗ[R] A →ₗ[R] A) (D : A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A :=
  M.comp D + (M.comp D).flip

/-- Definitional unfolding of `PaperLib.LinearMap.antiDerivBracket`. -/
theorem antiDerivBracket_def (M : A →ₗ[R] A →ₗ[R] A) (D : A →ₗ[R] A) :
    antiDerivBracket M D = M.comp D + (M.comp D).flip := by rfl

/-- Evaluation of `PaperLib.LinearMap.antiDerivBracket`:
`antiDerivBracket M D x y = M (D x) y + M (D y) x`. -/
@[simp, grind =]
theorem antiDerivBracket_apply (M : A →ₗ[R] A →ₗ[R] A) (D : A →ₗ[R] A) (x y : A) :
    antiDerivBracket M D x y = M (D x) y + M (D y) x := by rfl

private lemma antiDerivBracket_deriv {M : A →ₗ[R] A →ₗ[R] A} (hM : IsAntiCommAntiAssoc M)
    {D : A →ₗ[R] A} (hD : IsBilDeriv M D) (x y : A) :
    D (antiDerivBracket M D x y) = M (D (D x)) y + M (D (D y)) x := by
  simp only [antiDerivBracket_apply, map_add, hD.map_mul]
  have hcancel : M (D x) (D y) + M (D y) (D x) = 0 := by
    rw [hM.antiComm (D x) (D y), neg_add_cancel]
  rw [← add_zero (M (D (D x)) y + M (D (D y)) x), ← hcancel]; abel

/-- **Derivation construction of generalized mock-Poisson algebras**: for any anti-commutative
anti-associative product `M` and bilinear derivation `D` of `M`, `(M, antiDerivBracket M D, D)` is
a generalized mock-Poisson structure. -/
theorem isGenMockPoisson_antiDerivBracket {M : A →ₗ[R] A →ₗ[R] A} {D : A →ₗ[R] A}
    (hM : IsAntiCommAntiAssoc M) (hD : IsBilDeriv M D) :
    IsGenMockPoisson M (antiDerivBracket M D) D := by
  rw [isGenMockPoisson_iff]
  refine ⟨hM, isMockLieBracket_iff.mpr ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩, hD,
    isBilDeriv_iff.mpr fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [antiDerivBracket_apply]; abel
  · have hb : ∀ a b c : A,
        antiDerivBracket M D (antiDerivBracket M D a b) c =
          M (M (D (D a)) b) c + M (M (D (D b)) a) c -
            M (M (D a) b) (D c) - M (M (D b) a) (D c) := fun a b c ↦ by
      rw [antiDerivBracket_apply, antiDerivBracket_deriv hM hD a b]
      simp only [antiDerivBracket_apply, map_add, LinearMap.add_apply]
      rw [hM.antiComm (D c) (M (D a) b), hM.antiComm (D c) (M (D b) a)]; abel
    have hswap13 : ∀ u v w : A, M (M u v) w = -M (M w v) u := fun u v w ↦ by
      rw [hM.triple_cycle u v w, hM.triple_swap_left v w u]
    simp only [LinearMap.cyclicSum_apply, hb]
    rw [hM.triple_swap_right (D (D y)) x z, hM.triple_swap_right (D (D z)) y x,
      hM.triple_swap_right (D (D x)) z y,
      hswap13 (D z) y (D x), hswap13 (D z) x (D y), hswap13 (D x) z (D y)]; abel
  · rw [antiDerivBracket_deriv hM hD]; simp only [antiDerivBracket_apply]
    have hcancel : M (D x) (D y) + M (D y) (D x) = 0 := by
      rw [hM.antiComm (D x) (D y), neg_add_cancel]
    rw [← add_zero (M (D (D x)) y + M (D (D y)) x), ← hcancel]; abel
  · simp only [antiDerivBracket_apply, hD.map_mul, map_add, LinearMap.add_apply]
    have hL : M (D z) (M x y) = -M (M x y) (D z) := hM.antiComm (D z) (M x y)
    have h1 : M x (M (D y) z) = -M (M x (D y)) z := by rw [hM.antiAssoc, neg_neg]
    have h2 : M x (M (D z) y) = M (M x y) (D z) := by
      rw [hM.antiComm (D z) y, map_neg, ← hM.antiAssoc x y (D z)]
    have h3 : M (M (D x) z) y = -M (M (D x) y) z := hM.triple_swap_right (D x) z y
    have h4 : M (M (D z) x) y = M (M x y) (D z) := by
      rw [hM.triple_swap_left (D z) x y, hM.triple_swap_right x (D z) y, neg_neg]
    rw [hL, h1, h2, h3, h4]; abel

/-- Combining the Adashev–Kaygorodov commutator bracket of an anti-Zinbiel product with
`antiDerivBracket` produces a generalized mock-Poisson structure. -/
theorem IsAntiZinbielMul.isGenMockPoisson_commBracket_antiDerivBracket
    {M : A →ₗ[R] A →ₗ[R] A} {D : A →ₗ[R] A} (hM : IsAntiZinbielMul M) (hD : IsBilDeriv M D) :
    IsGenMockPoisson (LinearMap.commBracket M) (antiDerivBracket (LinearMap.commBracket M) D) D :=
  isGenMockPoisson_antiDerivBracket hM.isAntiCommAntiAssoc_commBracket hD.commBracket

end DerivationConstructions

/-! ### 7. Concrete positive and negative witnesses over `ℚ` -/

section Witnesses

/-- The 7-dimensional free anti-commutative anti-associative algebra `freeACA3Mul ℚ` equipped
with `freeACA3GradingDeriv ℚ` and `antiDerivBracket` is a generalized mock-Poisson structure. -/
theorem isGenMockPoisson_freeACA3Mul_antiDerivBracket :
    IsGenMockPoisson (freeACA3Mul ℚ)
      (antiDerivBracket (freeACA3Mul ℚ) (freeACA3GradingDeriv ℚ))
      (freeACA3GradingDeriv ℚ) :=
  isGenMockPoisson_antiDerivBracket (isAntiCommAntiAssoc_freeACA3Mul ℚ)
    (isBilDeriv_freeACA3Mul_gradingDeriv ℚ)

/-- The generalized correction term `(x * y) * D z` is nonzero on `freeACA3Mul ℚ` with
`freeACA3GradingDeriv ℚ`. -/
theorem exists_freeACA3Mul_gradingDeriv_ne_zero :
    ∃ x y z : Fin 7 → ℚ, freeACA3Mul ℚ (freeACA3Mul ℚ x y) (freeACA3GradingDeriv ℚ z) ≠ 0 := by
  let e₀ : Fin 7 → ℚ := Pi.single 0 1
  let e₁ : Fin 7 → ℚ := Pi.single 1 1
  let e₂ : Fin 7 → ℚ := Pi.single 2 1
  refine ⟨e₀, e₁, e₂, fun h0 ↦ ?_⟩
  have h6 : freeACA3Mul ℚ (freeACA3Mul ℚ e₀ e₁) (freeACA3GradingDeriv ℚ e₂) 6 = 0 :=
    congrFun h0 6
  simp [e₀, e₁, e₂] at h6

/-- Separation witness: `(freeACA3Mul ℚ, antiDerivBracket (freeACA3Mul ℚ)
(freeACA3GradingDeriv ℚ))` is not a mock-Poisson structure. -/
theorem not_isMockPoisson_freeACA3Mul_antiDerivBracket :
    ¬ IsMockPoisson (freeACA3Mul ℚ)
      (antiDerivBracket (freeACA3Mul ℚ) (freeACA3GradingDeriv ℚ)) := by
  intro hmp
  obtain ⟨x, y, z, hne⟩ := exists_freeACA3Mul_gradingDeriv_ne_zero
  have hgen := isGenMockPoisson_freeACA3Mul_antiDerivBracket
  have h1 := hmp.compat x y z
  have h2 := hgen.compat x y z
  rw [h1] at h2
  exact hne (add_left_cancel (h2.symm.trans (add_zero _).symm))

/-- The 3-dimensional nilpotent mock-Lie algebra `(0, nilMockLieRat)` over `ℚ` is mock-Poisson. -/
theorem isMockPoisson_zero_nilMockLieRat :
    IsMockPoisson (0 : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)) nilMockLieRat := by
  rw [isMockPoisson_iff]
  refine ⟨isAntiCommAntiAssoc_zero, nilMockLieRat_isMockLieBracket_and_powerSeries.1,
    fun x y z ↦ by simp⟩

/-- The 3-dimensional nilpotent mock-Lie algebra `(0, nilMockLieRat, 0)` over `ℚ` is generalized
mock-Poisson. -/
theorem isGenMockPoisson_zero_nilMockLieRat :
    IsGenMockPoisson (0 : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)) nilMockLieRat 0 :=
  isMockPoisson_zero_nilMockLieRat.isGenMockPoisson_zero

end Witnesses

end PaperLib.LinearMap
