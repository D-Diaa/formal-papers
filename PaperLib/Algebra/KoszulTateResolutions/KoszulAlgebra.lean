module

public import PaperLib.Algebra.KoszulTateResolutions.StrictCommutativity
public import TauCeti.RingTheory.KoszulComplex.Regular

import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorAlgebra.AlgebraMapInv

/-!
# The Koszul Differential Graded Algebra and Regular Sequences

This module constructs the cohomologically graded Koszul differential graded `R`-algebra attached
to an `R`-linear functional `φ : M →ₗ[R] R` on `ExteriorAlgebra R M` (placing `⋀[R]^n M` in
nonpositive degree `-n` with interior contraction `CliffordAlgebra.contractLeft` as degree-`+1`
differential), proves its chain-level and cohomological comparison with the homological Koszul
complex `TauCeti.koszulComplex φ`, establishes that the canonical augmentation to
`R ⧸ Ideal.span (Set.range x)` is a quasi-isomorphism and degreewise negative-degree acyclic for
every weakly regular sequence, and characterizes the single-scalar case together with the explicit
zero-divisor obstruction on `ZMod 4` at `f = 2`.

## Main definitions

- `PaperLib.KoszulTate.koszulGrading`, `PaperLib.KoszulTate.instGradedAlgebraKoszulGrading`,
  `PaperLib.KoszulTate.koszulDGDifferential`, `PaperLib.KoszulTate.koszulDGAugmentation`: the
  Koszul `ℤ`-grading, contraction differential, and canonical augmentation to
  `R ⧸ LinearMap.range φ`.
- `PaperLib.KoszulTate.koszulSeqDifferential`, `PaperLib.KoszulTate.koszulSeqAugmentation`,
  `PaperLib.KoszulTate.koszulScalarDifferential`, `PaperLib.KoszulTate.koszulScalarGen`,
  `PaperLib.KoszulTate.koszulScalarAugmentation`: specializations to a finite sequence
  `x : Fin r → R` and a single scalar `f : R`.
- `PaperLib.KoszulTate.koszulGradingRingZeroEquiv`,
  `PaperLib.KoszulTate.koszulGradingRingNegOneEquiv`,
  `PaperLib.KoszulTate.koszulGradingNegNatEquiv`,
  `PaperLib.KoszulTate.koszulCohomologyZeroEquiv`,
  `PaperLib.KoszulTate.koszulCohomologyNegNatEquiv`,
  `PaperLib.KoszulTate.koszulScalarCohomologyZeroEquiv`,
  `PaperLib.KoszulTate.koszulScalarCohomologyNegOneEquiv`,
  `PaperLib.KoszulTate.zmodFourTwoCohomologyNegOneEquiv`: homogeneous piece and cohomology
  identifications with the homological Koszul complex and single-scalar annihilators.

## Main results

- `PaperLib.KoszulTate.isStrictlyGradedCommutative_koszulGrading`,
  `PaperLib.KoszulTate.isNonpositivelyGraded_koszulGrading`,
  `PaperLib.KoszulTate.isDGAlgebra_koszul`, `PaperLib.KoszulTate.isDGAlgebra_koszulSeq`,
  `PaperLib.KoszulTate.isDGAlgebra_koszulScalar`: DG algebra and strict graded-commutativity
  structures.
- `PaperLib.KoszulTate.exactAt_koszul_neg_succ_iff`,
  `PaperLib.KoszulTate.koszulSeqAugmentation_map_d`,
  `PaperLib.KoszulTate.exists_koszulSeqDifferential_eq_of_isWeaklyRegular`,
  `PaperLib.KoszulTate.isQuasiIso_koszulSeqAugmentation_of_isWeaklyRegular`: exactness comparison,
  negative-degree acyclicity, and quasi-isomorphism theorem for weakly regular sequences.
- `PaperLib.KoszulTate.isQuasiIso_koszulScalarAugmentation_iff`,
  `PaperLib.KoszulTate.isQuasiIso_koszulScalarAugmentation_iff_isSMulRegular`,
  `PaperLib.KoszulTate.zmodFour_two_koszul_obstruction`,
  `PaperLib.KoszulTate.isQuasiIso_koszulScalarAugmentation_int_two`: single-scalar nonzerodivisor
  criterion, `ZMod 4` zero-divisor obstruction, and nontrivial positive witness over `ℤ`.

## References

- L. L. Avramov, *Infinite free resolutions*, Six lectures on commutative algebra, Mod. Birkhäuser
  Class., Birkhäuser, Basel (2010), 1–118, `doi:10.1007/978-3-0346-0329-4_1`.
- W. Bruns and J. Herzog, *Cohen–Macaulay rings*, Cambridge Studies in Advanced Mathematics 39,
  Cambridge University Press (1998), `ISBN 0-521-56674-6`, `doi:10.1017/cbo9780511608681`.
- D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Graduate Texts in
  Mathematics 150, Springer (1995), `doi:10.1007/978-1-4612-5350-1`.
- H. Matsumura, *Commutative Ring Theory*, Cambridge Studies in Advanced Mathematics 8, Cambridge
  University Press (1987), `ISBN 9781139171762`, `doi:10.1017/cbo9781139171762`.
- J. Tate, *Homology of Noetherian rings and local rings*, Illinois J. Math. 1 (1957), 14–27,
  `doi:10.1215/ijm/1255378502`.
- C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press (1994), `doi:10.1017/cbo9781139644136`.
-/

public section

open CategoryTheory
open scoped DirectSum

namespace PaperLib.KoszulTate

open TauCeti PaperLib.Algebra.DifferentialGraded

section KoszulGrading
variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
/-- The cohomological `ℤ`-grading on `ExteriorAlgebra R M` placing `⋀[R]^n M` in degree `-n`. -/
@[expose] def koszulGrading : ℤ → Submodule R (_root_.ExteriorAlgebra R M) :=
  exteriorScaledGrading R M (-1)

/-- Definitional unfolding of `koszulGrading`. -/
theorem koszulGrading_def : koszulGrading R M = exteriorScaledGrading R M (-1) := rfl

/-- `GradedAlgebra` instance on `ExteriorAlgebra R M` for `koszulGrading R M`. -/
noncomputable instance instGradedAlgebraKoszulGrading : GradedAlgebra (koszulGrading R M) :=
  inferInstanceAs (GradedAlgebra (exteriorScaledGrading R M (-1)))
variable {R M}
/-- In degree `-n`, `koszulGrading R M (-n)` equals the `n`-th exterior power `⋀[R]^n M`. -/
@[simp, grind =] theorem koszulGrading_neg_natCast (n : ℕ) :
    koszulGrading R M (-(n : ℤ)) = ⋀[R]^n M := by
  simpa only [koszulGrading_def, mul_neg, mul_one] using
    exteriorScaledGrading_mul_of_ne_zero (R := R) (M := M) (q := -1) (by decide) n

/-- In degree `0`, `koszulGrading R M 0` is the zeroth exterior power `⋀[R]^0 M`. -/
@[simp, grind =] theorem koszulGrading_zero : koszulGrading R M 0 = ⋀[R]^0 M := by
  simpa only [Nat.cast_zero, neg_zero] using koszulGrading_neg_natCast (R := R) (M := M) 0

/-- In degree `-1`, `koszulGrading R M (-1)` is the first exterior power `⋀[R]^1 M`. -/
@[simp, grind =] theorem koszulGrading_neg_one : koszulGrading R M (-1) = ⋀[R]^1 M := by
  simpa only [Nat.cast_one] using koszulGrading_neg_natCast (R := R) (M := M) 1

/-- `koszulGrading R M` vanishes in every strictly positive degree. -/
theorem koszulGrading_of_pos {p : ℤ} (hp : 0 < p) : koszulGrading R M p = ⊥ :=
  exteriorScaledGrading_eq_bot_of_neg_of_pos (q := -1) (by decide) hp

/-- Every generator `ExteriorAlgebra.ι R m` has degree `-1` in `koszulGrading R M`. -/
theorem ι_mem_koszulGrading (m : M) : _root_.ExteriorAlgebra.ι R m ∈ koszulGrading R M (-1) :=
  ι_mem_exteriorScaledGrading (-1) m
variable (R M)
/-- `koszulGrading R M` is strictly graded-commutative over every commutative ring `R`. -/
theorem isStrictlyGradedCommutative_koszulGrading :
    IsStrictlyGradedCommutative (koszulGrading R M) :=
  isStrictlyGradedCommutative_exteriorScaledGrading R M ⟨-1, by ring⟩

/-- `koszulGrading R M` is nonpositively graded. -/
theorem isNonpositivelyGraded_koszulGrading : IsNonpositivelyGraded (koszulGrading R M) :=
  isNonpositivelyGraded_exteriorScaledGrading R M (by decide)

/-- When `M` is a free `R`-module, every homogeneous piece `koszulGrading R M p` is free. -/
instance instFreeKoszulGrading [Module.Free R M] (p : ℤ) : Module.Free R (koszulGrading R M p) := by
  rcases lt_or_ge 0 p with hp | hp
  · exact Module.Free.of_equiv (LinearEquiv.ofEq _ _ (koszulGrading_of_pos hp)).symm
  · set n : ℕ := (-p).toNat
    have hp_eq : p = -(n : ℤ) := by omega
    exact Module.Free.of_equiv
      (LinearEquiv.ofEq _ _ (hp_eq ▸ koszulGrading_neg_natCast (R := R) (M := M) n)).symm
end KoszulGrading

section KoszulDifferentialAndAugmentation
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
/-- The Koszul DG differential on `ExteriorAlgebra R M` attached to `φ : Module.Dual R M`, given by
left interior contraction `CliffordAlgebra.contractLeft` for the zero quadratic form. -/
@[expose] noncomputable def koszulDGDifferential (φ : Module.Dual R M) :
    _root_.ExteriorAlgebra R M →ₗ[R] _root_.ExteriorAlgebra R M :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) φ

/-- Definitional unfolding of `koszulDGDifferential`. -/
theorem koszulDGDifferential_def (φ : Module.Dual R M) :
    koszulDGDifferential φ = CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) φ := by rfl

/-- `koszulDGDifferential φ` maps an exterior generator `ι R m` to `algebraMap R _ (φ m)`. -/
@[simp, grind =] theorem koszulDGDifferential_ι (φ : Module.Dual R M) (m : M) :
    koszulDGDifferential φ (_root_.ExteriorAlgebra.ι R m) = algebraMap R _ (φ m) := by
  rw [koszulDGDifferential_def, CliffordAlgebra.contractLeft_ι]

/-- `koszulDGDifferential φ` vanishes on `1`. -/
@[simp, grind =] theorem koszulDGDifferential_one (φ : Module.Dual R M) :
    koszulDGDifferential φ 1 = 0 := by
  rw [koszulDGDifferential_def, CliffordAlgebra.contractLeft_one]

/-- `koszulDGDifferential φ` vanishes on scalars `algebraMap R _ r`. -/
@[simp, grind =] theorem koszulDGDifferential_algebraMap (φ : Module.Dual R M) (r : R) :
    koszulDGDifferential φ (algebraMap R (_root_.ExteriorAlgebra R M) r) = 0 := by
  rw [koszulDGDifferential_def, CliffordAlgebra.contractLeft_algebraMap]

/-- The Koszul DG differential squares to zero. -/
@[simp, grind =] theorem koszulDGDifferential_sq_zero (φ : Module.Dual R M)
    (x : _root_.ExteriorAlgebra R M) : koszulDGDifferential φ (koszulDGDifferential φ x) = 0 := by
  rw [koszulDGDifferential_def, CliffordAlgebra.contractLeft_contractLeft]

/-- Alternating deletion formula for `koszulDGDifferential φ` on decomposable wedges. -/
theorem koszulDGDifferential_ιMulti (φ : Module.Dual R M) {n : ℕ} (v : Fin (n + 1) → M) :
    koszulDGDifferential φ (_root_.ExteriorAlgebra.ιMulti R (n + 1) v) =
      ∑ i : Fin (n + 1), ((-1 : R) ^ (i : ℕ) * φ (v i)) •
        _root_.ExteriorAlgebra.ιMulti R n (i.removeNth v) := by
  rw [koszulDGDifferential_def, ExteriorAlgebra.contractLeft_ιMulti]

/-- Graded Leibniz rule for `koszulDGDifferential φ` on homogeneous elements of `koszulGrading`. -/
theorem koszulDGDifferential_leibniz (φ : Module.Dual R M) {p : ℤ} {a : _root_.ExteriorAlgebra R M}
    (ha : a ∈ koszulGrading R M p) (b : _root_.ExteriorAlgebra R M) :
    koszulDGDifferential φ (a * b) =
      koszulDGDifferential φ a * b + p.negOnePow • (a * koszulDGDifferential φ b) := by
  rcases lt_or_ge 0 p with hp | hp
  · rw [(isNonpositivelyGraded_koszulGrading R M).eq_zero_of_mem_pos hp ha]; simp
  · set n : ℕ := (-p).toNat
    have hp_eq : p = -(n : ℤ) := by omega
    rw [hp_eq] at ha ⊢
    rw [koszulGrading_neg_natCast] at ha
    rw [koszulDGDifferential_def, CliffordAlgebra.contractLeft_mul,
      ExteriorAlgebra.involute_of_mem_exteriorPower ha, Int.negOnePow_neg, Units.smul_def,
      ← Int.cast_smul_eq_zsmul R, Int.cast_negOnePow_natCast R n, smul_mul_assoc]

/-- `koszulGrading R M` and `koszulDGDifferential φ` form a differential graded `R`-algebra. -/
theorem isDGAlgebra_koszul (φ : Module.Dual R M) :
    IsDGAlgebra (koszulGrading R M) (koszulDGDifferential φ) where
  map_mem {p a} ha := by
    rcases lt_trichotomy 0 p with hp | rfl | hp
    · rw [(isNonpositivelyGraded_koszulGrading R M).eq_zero_of_mem_pos hp ha, map_zero]
      exact zero_mem _
    · rw [koszulGrading_zero] at ha
      rw [koszulDGDifferential_def,
        ExteriorAlgebra.contractLeft_eq_zero_of_mem_exteriorPower_zero φ ha]
      exact zero_mem _
    · set n : ℕ := (-p - 1).toNat
      have hp_eq : p = -((n + 1 : ℕ) : ℤ) := by omega
      have hp1_eq : p + 1 = -(n : ℤ) := by omega
      rw [hp_eq, koszulGrading_neg_natCast] at ha
      rw [hp1_eq, koszulGrading_neg_natCast, koszulDGDifferential_def]
      exact ExteriorAlgebra.contractLeft_mem_exteriorPower φ ha
  sq_zero := koszulDGDifferential_sq_zero φ
  leibniz ha b := koszulDGDifferential_leibniz φ ha b

private theorem algebraMapInv_algebraMap (r : R) :
    _root_.ExteriorAlgebra.algebraMapInv (algebraMap R (_root_.ExteriorAlgebra R M) r) = r := by
  rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]

private theorem algebraMapInv_eq_zero_of_mem_exteriorPower_succ {n : ℕ}
    {x : _root_.ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^(n + 1) M) :
    _root_.ExteriorAlgebra.algebraMapInv x = 0 := by
  rw [_root_.ExteriorAlgebra.exteriorPower, pow_succ'] at hx
  refine Submodule.mul_induction_on hx (fun u hu _ _ ↦ ?_)
    (fun _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
  obtain ⟨m, rfl⟩ := hu
  rw [map_mul, _root_.ExteriorAlgebra.algebraMapInv_ι, zero_mul]

private theorem algebraMapInv_eq_zero_of_mem_koszulGrading_ne_zero {p : ℤ} (hp : p ≠ 0)
    {x : _root_.ExteriorAlgebra R M} (hx : x ∈ koszulGrading R M p) :
    _root_.ExteriorAlgebra.algebraMapInv x = 0 := by
  rcases lt_or_gt_of_ne hp with hp_neg | hp_pos
  · set n : ℕ := (-p - 1).toNat
    have hp_eq : p = -((n + 1 : ℕ) : ℤ) := by omega
    rw [hp_eq, koszulGrading_neg_natCast] at hx
    exact algebraMapInv_eq_zero_of_mem_exteriorPower_succ hx
  · rw [koszulGrading_of_pos hp_pos, Submodule.mem_bot] at hx; rw [hx, map_zero]

private theorem algebraMap_algebraMapInv_of_mem_koszulGrading_zero
    {x : _root_.ExteriorAlgebra R M} (hx : x ∈ koszulGrading R M 0) :
    algebraMap R (_root_.ExteriorAlgebra R M) (_root_.ExteriorAlgebra.algebraMapInv x) = x := by
  rw [koszulGrading_zero, _root_.ExteriorAlgebra.exteriorPower, pow_zero] at hx
  obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hx; rw [algebraMapInv_algebraMap]

/-- The canonical Koszul augmentation morphism from `(koszulGrading R M, koszulDGDifferential φ)` to
`R ⧸ LinearMap.range φ` concentrated in degree `0` with zero differential. -/
noncomputable def koszulDGAugmentation (φ : Module.Dual R M) :
    DGAlgHom (isDGAlgebra_koszul φ)
      (isDGAlgebra_zero (trivialGrading R (R ⧸ LinearMap.range φ))) where
  toGradedAlgHom :=
    { toAlgHom := (Ideal.Quotient.mkₐ R (LinearMap.range φ)).comp
        _root_.ExteriorAlgebra.algebraMapInv
      map_mem {p x} hx := by
        rcases eq_or_ne p 0 with rfl | hp
        · simp
        · rw [mem_trivialGrading_iff]; right
          change Ideal.Quotient.mk (LinearMap.range φ) (_root_.ExteriorAlgebra.algebraMapInv x) = 0
          rw [algebraMapInv_eq_zero_of_mem_koszulGrading_ne_zero hp hx, map_zero] }
  map_d' a := by
    symm
    change Ideal.Quotient.mk (LinearMap.range φ)
        (_root_.ExteriorAlgebra.algebraMapInv (koszulDGDifferential φ a)) = 0
    induction a using DirectSum.Decomposition.inductionOn (koszulGrading R M) with
    | zero => simp
    | add x y ihx ihy => rw [map_add, map_add, map_add, ihx, ihy, add_zero]
    | @homogeneous p x =>
      obtain ⟨u, hu⟩ := x
      change Ideal.Quotient.mk (LinearMap.range φ)
          (_root_.ExteriorAlgebra.algebraMapInv (koszulDGDifferential φ u)) = 0
      rcases eq_or_ne p (-1) with rfl | hp
      · rw [koszulGrading_neg_one] at hu
        rw [← ExteriorAlgebra.ι_ιInv_of_mem_exteriorPower_one hu, koszulDGDifferential_ι,
          algebraMapInv_algebraMap]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr ⟨_, rfl⟩
      · have hmem := (isDGAlgebra_koszul φ).map_mem hu
        rw [algebraMapInv_eq_zero_of_mem_koszulGrading_ne_zero (by omega) hmem, map_zero]

/-- `koszulDGAugmentation φ` sends scalars `algebraMap R _ r` to their quotient class. -/
@[simp, grind =] theorem koszulDGAugmentation_algebraMap (φ : Module.Dual R M) (r : R) :
    koszulDGAugmentation φ (algebraMap R (_root_.ExteriorAlgebra R M) r) =
      Ideal.Quotient.mk (LinearMap.range φ) r := by
  rw [koszulDGAugmentation]
  change Ideal.Quotient.mk (LinearMap.range φ)
      (_root_.ExteriorAlgebra.algebraMapInv (algebraMap R _ r)) = _
  rw [algebraMapInv_algebraMap]

/-- `koszulDGAugmentation φ` vanishes on exterior generators `ι R m`. -/
@[simp, grind =] theorem koszulDGAugmentation_ι (φ : Module.Dual R M) (m : M) :
    koszulDGAugmentation φ (_root_.ExteriorAlgebra.ι R m) = 0 := by
  rw [koszulDGAugmentation]
  change Ideal.Quotient.mk (LinearMap.range φ)
      (_root_.ExteriorAlgebra.algebraMapInv (_root_.ExteriorAlgebra.ι R m)) = 0
  rw [_root_.ExteriorAlgebra.algebraMapInv_ι, map_zero]

/-- `koszulDGAugmentation φ` vanishes on every homogeneous piece of nonzero degree. -/
theorem koszulDGAugmentation_eq_zero_of_mem_ne_zero (φ : Module.Dual R M) {p : ℤ} (hp : p ≠ 0)
    {x : _root_.ExteriorAlgebra R M} (hx : x ∈ koszulGrading R M p) :
    koszulDGAugmentation φ x = 0 := by
  rw [koszulDGAugmentation]
  change Ideal.Quotient.mk (LinearMap.range φ) (_root_.ExteriorAlgebra.algebraMapInv x) = 0
  rw [algebraMapInv_eq_zero_of_mem_koszulGrading_ne_zero hp hx, map_zero]

private noncomputable def trivialGradingQuotientEqDGAlgHom {I J : Ideal R} (hIJ : I = J) :
    DGAlgHom (isDGAlgebra_zero (trivialGrading R (R ⧸ I)))
      (isDGAlgebra_zero (trivialGrading R (R ⧸ J))) where
  toGradedAlgHom :=
    { toAlgHom := (Ideal.quotientEquivAlgOfEq R hIJ).toAlgHom
      map_mem {p x} hx := by
        rcases (mem_trivialGrading_iff R (R ⧸ I)).mp hx with rfl | rfl <;> simp }
  map_d' _ := by simp

private theorem trivialGradingQuotientEqDGAlgHom_apply {I J : Ideal R} (hIJ : I = J) (x : R ⧸ I) :
    trivialGradingQuotientEqDGAlgHom hIJ x = Ideal.quotientEquivAlgOfEq R hIJ x := rfl

private theorem isQuasiIso_trivialGradingQuotientEqDGAlgHom {I J : Ideal R} (hIJ : I = J) :
    DGAlgHom.IsQuasiIso (trivialGradingQuotientEqDGAlgHom hIJ) := by
  subst hIJ
  have hid : trivialGradingQuotientEqDGAlgHom (rfl : I = I) =
      DGAlgHom.id (isDGAlgebra_zero (trivialGrading R (R ⧸ I))) := by
    ext x; obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [trivialGradingQuotientEqDGAlgHom_apply, Ideal.quotientEquivAlgOfEq_mk, DGAlgHom.id_apply]
  rw [hid]; exact DGAlgHom.IsQuasiIso.id _
end KoszulDifferentialAndAugmentation

section SequenceAndScalarSpecializations
variable {R : Type*} [CommRing R]
/-- The Koszul DG differential attached to a finite sequence `x : Fin r → R`. -/
@[expose] noncomputable def koszulSeqDifferential {r : ℕ} (x : Fin r → R) :
    _root_.ExteriorAlgebra R (Fin r → R) →ₗ[R] _root_.ExteriorAlgebra R (Fin r → R) :=
  koszulDGDifferential (Fintype.linearCombination R x)

/-- Definitional unfolding of `koszulSeqDifferential`. -/
theorem koszulSeqDifferential_def {r : ℕ} (x : Fin r → R) :
    koszulSeqDifferential x = koszulDGDifferential (Fintype.linearCombination R x) := rfl

/-- DG algebra structure on `ExteriorAlgebra R (Fin r → R)` for a finite sequence `x`. -/
theorem isDGAlgebra_koszulSeq {r : ℕ} (x : Fin r → R) :
    IsDGAlgebra (koszulGrading R (Fin r → R)) (koszulSeqDifferential x) :=
  isDGAlgebra_koszul (Fintype.linearCombination R x)

/-- Canonical Koszul augmentation to `R ⧸ Ideal.span (Set.range x)` for `x : Fin r → R`. -/
noncomputable def koszulSeqAugmentation {r : ℕ} (x : Fin r → R) :
    DGAlgHom (isDGAlgebra_koszulSeq x)
      (isDGAlgebra_zero (trivialGrading R (R ⧸ Ideal.span (Set.range x)))) :=
  (trivialGradingQuotientEqDGAlgHom (Fintype.range_linearCombination R x)).comp
    (koszulDGAugmentation (Fintype.linearCombination R x))

private theorem koszulSeqAugmentation_apply {r : ℕ} (x : Fin r → R)
    (u : _root_.ExteriorAlgebra R (Fin r → R)) :
    koszulSeqAugmentation x u = Ideal.quotientEquivAlgOfEq R (Fintype.range_linearCombination R x)
      (koszulDGAugmentation (Fintype.linearCombination R x) u) :=
  DGAlgHom.comp_apply (trivialGradingQuotientEqDGAlgHom (Fintype.range_linearCombination R x))
    (koszulDGAugmentation (Fintype.linearCombination R x)) u

/-- `koszulSeqAugmentation x` sends scalars `algebraMap R _ c` to their class modulo `x`. -/
@[simp, grind =] theorem koszulSeqAugmentation_algebraMap {r : ℕ} (x : Fin r → R) (c : R) :
    koszulSeqAugmentation x (algebraMap R (_root_.ExteriorAlgebra R (Fin r → R)) c) =
      Ideal.Quotient.mk (Ideal.span (Set.range x)) c := by
  rw [koszulSeqAugmentation_apply, koszulDGAugmentation_algebraMap, Ideal.quotientEquivAlgOfEq_mk]

/-- `koszulSeqAugmentation x` vanishes on exterior generators `ι R v`. -/
@[simp, grind =] theorem koszulSeqAugmentation_ι {r : ℕ} (x : Fin r → R) (v : Fin r → R) :
    koszulSeqAugmentation x (_root_.ExteriorAlgebra.ι R v) = 0 := by
  rw [koszulSeqAugmentation_apply, koszulDGAugmentation_ι, map_zero]

/-- `koszulSeqAugmentation x` vanishes on every homogeneous piece of nonzero degree. -/
theorem koszulSeqAugmentation_eq_zero_of_mem_ne_zero {r : ℕ} (x : Fin r → R) {p : ℤ} (hp : p ≠ 0)
    {u : _root_.ExteriorAlgebra R (Fin r → R)} (hu : u ∈ koszulGrading R (Fin r → R) p) :
    koszulSeqAugmentation x u = 0 := by
  rw [koszulSeqAugmentation_apply, koszulDGAugmentation_eq_zero_of_mem_ne_zero _ hp hu, map_zero]

/-- `koszulSeqAugmentation x` annihilates every Koszul boundary `koszulSeqDifferential x a`. -/
@[simp, grind =] theorem koszulSeqAugmentation_map_d {r : ℕ} (x : Fin r → R)
    (a : _root_.ExteriorAlgebra R (Fin r → R)) :
    koszulSeqAugmentation x (koszulSeqDifferential x a) = 0 :=
  ((koszulSeqAugmentation x).map_d a).symm

/-- The Koszul DG differential on `ExteriorAlgebra R R` attached to a single scalar `f : R`. -/
@[expose] noncomputable def koszulScalarDifferential (f : R) :
    _root_.ExteriorAlgebra R R →ₗ[R] _root_.ExteriorAlgebra R R :=
  koszulDGDifferential (LinearMap.toSpanSingleton R R f)

/-- Definitional unfolding of `koszulScalarDifferential`. -/
theorem koszulScalarDifferential_def (f : R) :
    koszulScalarDifferential f = koszulDGDifferential (LinearMap.toSpanSingleton R R f) := rfl

/-- DG algebra structure on `ExteriorAlgebra R R` for a single scalar `f : R`. -/
theorem isDGAlgebra_koszulScalar (f : R) :
    IsDGAlgebra (koszulGrading R R) (koszulScalarDifferential f) :=
  isDGAlgebra_koszul (LinearMap.toSpanSingleton R R f)

variable (R) in
/-- The canonical degree-`-1` exterior generator `ι(1)` of `ExteriorAlgebra R R`. -/
def koszulScalarGen : _root_.ExteriorAlgebra R R := _root_.ExteriorAlgebra.ι R 1

variable (R) in
/-- Definitional unfolding of `koszulScalarGen`. -/
theorem koszulScalarGen_def : koszulScalarGen R = _root_.ExteriorAlgebra.ι R 1 := by rfl

variable (R) in
/-- `koszulScalarGen R` lies in degree `-1` of `koszulGrading R R`. -/
theorem koszulScalarGen_mem : koszulScalarGen R ∈ koszulGrading R R (-1) := by
  rw [koszulScalarGen_def]; exact ι_mem_koszulGrading (1 : R)

/-- `koszulScalarDifferential f` sends the generator `koszulScalarGen R` to `algebraMap R _ f`. -/
@[simp, grind =] theorem koszulScalarDifferential_gen (f : R) :
    koszulScalarDifferential f (koszulScalarGen R) = algebraMap R _ f := by
  rw [koszulScalarDifferential_def, koszulScalarGen_def, koszulDGDifferential_ι,
    LinearMap.toSpanSingleton_apply, one_smul]

variable (R) in
/-- The exterior generator `koszulScalarGen R` squares to `0`. -/
@[simp, grind =] theorem koszulScalarGen_mul_self : koszulScalarGen R * koszulScalarGen R = 0 := by
  rw [koszulScalarGen_def]; exact _root_.ExteriorAlgebra.ι_sq_zero 1

private theorem range_toSpanSingleton_eq_span (f : R) :
    LinearMap.range (LinearMap.toSpanSingleton R R f) = Ideal.span {f} := by
  ext r; simp [Ideal.mem_span_singleton, dvd_def, mul_comm, eq_comm]

/-- Canonical Koszul augmentation to `R ⧸ Ideal.span {f}` for a single scalar `f : R`. -/
noncomputable def koszulScalarAugmentation (f : R) :
    DGAlgHom (isDGAlgebra_koszulScalar f)
      (isDGAlgebra_zero (trivialGrading R (R ⧸ Ideal.span {f}))) :=
  (trivialGradingQuotientEqDGAlgHom (range_toSpanSingleton_eq_span f)).comp
    (koszulDGAugmentation (LinearMap.toSpanSingleton R R f))

private theorem koszulScalarAugmentation_apply (f : R) (u : _root_.ExteriorAlgebra R R) :
    koszulScalarAugmentation f u = Ideal.quotientEquivAlgOfEq R (range_toSpanSingleton_eq_span f)
      (koszulDGAugmentation (LinearMap.toSpanSingleton R R f) u) :=
  DGAlgHom.comp_apply (trivialGradingQuotientEqDGAlgHom (range_toSpanSingleton_eq_span f))
    (koszulDGAugmentation (LinearMap.toSpanSingleton R R f)) u

/-- `koszulScalarAugmentation f` sends scalars `algebraMap R _ r` to their class modulo `f`. -/
@[simp, grind =] theorem koszulScalarAugmentation_algebraMap (f r : R) :
    koszulScalarAugmentation f (algebraMap R (_root_.ExteriorAlgebra R R) r) =
      Ideal.Quotient.mk (Ideal.span {f}) r := by
  rw [koszulScalarAugmentation_apply, koszulDGAugmentation_algebraMap,
    Ideal.quotientEquivAlgOfEq_mk]

/-- `koszulScalarAugmentation f` vanishes on the generator `koszulScalarGen R`. -/
@[simp, grind =] theorem koszulScalarAugmentation_gen (f : R) :
    koszulScalarAugmentation f (koszulScalarGen R) = 0 := by
  rw [koszulScalarAugmentation_apply, koszulScalarGen_def, koszulDGAugmentation_ι, map_zero]

/-- `koszulScalarAugmentation f` vanishes on every homogeneous piece of nonzero degree. -/
theorem koszulScalarAugmentation_eq_zero_of_mem_ne_zero (f : R) {p : ℤ} (hp : p ≠ 0)
    {u : _root_.ExteriorAlgebra R R} (hu : u ∈ koszulGrading R R p) :
    koszulScalarAugmentation f u = 0 := by
  rw [koszulScalarAugmentation_apply, koszulDGAugmentation_eq_zero_of_mem_ne_zero _ hp hu, map_zero]

variable (R) in
/-- Rank-`1` `R`-linear isomorphism `R ≃ₗ[R] koszulGrading R R 0` sending `r ↦ algebraMap R _ r`. -/
noncomputable def koszulGradingRingZeroEquiv : R ≃ₗ[R] koszulGrading R R 0 where
  toFun r := ⟨algebraMap R _ r, SetLike.algebraMap_mem_graded _ r⟩
  map_add' x y := Subtype.ext (map_add (algebraMap R _) x y)
  map_smul' c x := Subtype.ext ((Algebra.linearMap R (_root_.ExteriorAlgebra R R)).map_smul c x)
  invFun x := _root_.ExteriorAlgebra.algebraMapInv x.1
  left_inv r := algebraMapInv_algebraMap r
  right_inv x := Subtype.ext (algebraMap_algebraMapInv_of_mem_koszulGrading_zero x.2)

/-- The underlying element of `koszulGradingRingZeroEquiv R r` is `algebraMap R _ r`. -/
@[simp, grind =] theorem coe_koszulGradingRingZeroEquiv_apply (r : R) :
    (koszulGradingRingZeroEquiv R r : _root_.ExteriorAlgebra R R) = algebraMap R _ r := by
  rw [koszulGradingRingZeroEquiv]; rfl

/-- The inverse of `koszulGradingRingZeroEquiv R` evaluates `ExteriorAlgebra.algebraMapInv`. -/
@[simp, grind =] theorem koszulGradingRingZeroEquiv_symm_apply (x : koszulGrading R R 0) :
    (koszulGradingRingZeroEquiv R).symm x = _root_.ExteriorAlgebra.algebraMapInv x.1 := by
  rw [koszulGradingRingZeroEquiv]; rfl

variable (R) in
/-- Rank-`1` `R`-linear isomorphism `R ≃ₗ[R] koszulGrading R R (-1)` sending
`r ↦ r • koszulScalarGen R`. -/
noncomputable def koszulGradingRingNegOneEquiv : R ≃ₗ[R] koszulGrading R R (-1) where
  toFun r := ⟨r • koszulScalarGen R, Submodule.smul_mem _ r (koszulScalarGen_mem R)⟩
  map_add' x y := Subtype.ext (add_smul x y (koszulScalarGen R))
  map_smul' c x := Subtype.ext (mul_smul c x (koszulScalarGen R))
  invFun x := _root_.ExteriorAlgebra.ιInv x.1
  left_inv r := by
    change _root_.ExteriorAlgebra.ιInv (r • koszulScalarGen R) = r
    rw [koszulScalarGen_def, map_smul, _root_.ExteriorAlgebra.ι_leftInverse, smul_eq_mul, mul_one]
  right_inv x := Subtype.ext (by
    have hx : x.1 ∈ ⋀[R]^1 R := koszulGrading_neg_one (R := R) (M := R) ▸ x.2
    change (_root_.ExteriorAlgebra.ιInv x.1) • koszulScalarGen R = x.1
    rw [koszulScalarGen_def, ← LinearMap.map_smul, smul_eq_mul, mul_one,
      ExteriorAlgebra.ι_ιInv_of_mem_exteriorPower_one hx])

/-- The underlying element of `koszulGradingRingNegOneEquiv R r` is `r • koszulScalarGen R`. -/
@[simp, grind =] theorem coe_koszulGradingRingNegOneEquiv_apply (r : R) :
    (koszulGradingRingNegOneEquiv R r : _root_.ExteriorAlgebra R R) = r • koszulScalarGen R := by
  rw [koszulGradingRingNegOneEquiv]; rfl

/-- The inverse of `koszulGradingRingNegOneEquiv R` evaluates `ExteriorAlgebra.ιInv`. -/
@[simp, grind =] theorem koszulGradingRingNegOneEquiv_symm_apply (x : koszulGrading R R (-1)) :
    (koszulGradingRingNegOneEquiv R).symm x = _root_.ExteriorAlgebra.ιInv x.1 := by
  rw [koszulGradingRingNegOneEquiv]; rfl

/-- On `ExteriorAlgebra R R`, `koszulGrading R R p = ⊥` for every `p < -1` (`p ≤ -2`). -/
theorem koszulGrading_ring_eq_bot_of_lt_neg_one {p : ℤ} (hp : p < -1) :
    koszulGrading R R p = ⊥ := by
  set d : ℕ := (-p).toNat
  have hp_eq : p = -(d : ℤ) := by omega
  have hd : Nat.card Unit < d := by rw [Nat.card_unique]; omega
  have hsub : Subsingleton (⋀[R]^d R) :=
    exteriorPower.subsingleton_of_span_eq_top_of_card_lt (Module.Basis.singleton Unit R)
      (Module.Basis.singleton Unit R).span_eq d hd
  rw [hp_eq, koszulGrading_neg_natCast, eq_bot_iff]
  exact fun x hx ↦ congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : ⋀[R]^d R) 0)
end SequenceAndScalarSpecializations

section HomologicalComparison
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable (R M) in
/-- Canonical `R`-linear isomorphism `koszulGrading R M (-n) ≃ₗ[R] ⋀[R]^n M`. -/
def koszulGradingNegNatEquiv (n : ℕ) : koszulGrading R M (-(n : ℤ)) ≃ₗ[R] ⋀[R]^n M :=
  LinearEquiv.ofEq _ _ (koszulGrading_neg_natCast n)

/-- `koszulGradingNegNatEquiv R M n` preserves the underlying element of `ExteriorAlgebra R M`. -/
@[simp, grind =] theorem coe_koszulGradingNegNatEquiv_apply (n : ℕ)
    (x : koszulGrading R M (-(n : ℤ))) :
    (koszulGradingNegNatEquiv R M n x : _root_.ExteriorAlgebra R M) = x := by
  rw [koszulGradingNegNatEquiv]; rfl

/-- The inverse of `koszulGradingNegNatEquiv R M n` preserves the underlying algebra element. -/
@[simp, grind =] theorem coe_koszulGradingNegNatEquiv_symm_apply (n : ℕ) (x : ⋀[R]^n M) :
    ((koszulGradingNegNatEquiv R M n).symm x : _root_.ExteriorAlgebra R M) = x := by
  rw [koszulGradingNegNatEquiv]; rfl

/-- `koszulGradingNegNatEquiv` intertwines `koszulDGDifferential φ` on degree `-(n + 1)` with
`TauCeti.koszulDifferential φ n`. -/
theorem koszulGradingNegNatEquiv_differential (φ : Module.Dual R M) (n : ℕ)
    (x : koszulGrading R M (-((n + 1 : ℕ) : ℤ))) :
    koszulGradingNegNatEquiv R M n
        ⟨koszulDGDifferential φ x.1,
          (show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by omega) ▸
            (isDGAlgebra_koszul φ).map_mem x.2⟩ =
      koszulDifferential φ n (koszulGradingNegNatEquiv R M (n + 1) x) := by
  apply Subtype.ext
  rw [coe_koszulGradingNegNatEquiv_apply, coe_koszulDifferential_apply,
    coe_koszulGradingNegNatEquiv_apply]
  exact congrFun (congrArg DFunLike.coe (koszulDGDifferential_def φ)) x.1

/-- Exactness of `isDGAlgebra_koszul φ` in cohomological degree `-(n + 1)` is equivalent to
exactness of `koszulComplex φ` in homological degree `n + 1`. -/
theorem exactAt_koszul_neg_succ_iff (φ : Module.Dual R M) (n : ℕ) :
    (isDGAlgebra_koszul φ).ExactAt (-((n + 1 : ℕ) : ℤ)) ↔
      (koszulComplex φ).ExactAt (n + 1) := by
  rw [(isDGAlgebra_koszul φ).exactAt_iff_exists_mem, koszulComplex.exactAt_succ_iff]
  have hsub : -((n + 1 : ℕ) : ℤ) - 1 = -((n + 2 : ℕ) : ℤ) := by push_cast; ring
  rw [hsub]
  constructor
  · intro hex z
    refine ⟨fun hz ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
    · have hz0 : koszulDGDifferential φ z.1 = 0 := by
        simpa only [coe_koszulDifferential_apply, Submodule.coe_zero,
          ← koszulDGDifferential_def] using congrArg Subtype.val hz
      obtain ⟨w, hw, hdw⟩ := hex ((koszulGradingNegNatEquiv R M (n + 1)).symm z).2 hz0
      refine ⟨koszulGradingNegNatEquiv R M (n + 2) ⟨w, hw⟩, Subtype.ext ?_⟩
      rw [coe_koszulDifferential_apply, coe_koszulGradingNegNatEquiv_apply,
        ← koszulDGDifferential_def, hdw, coe_koszulGradingNegNatEquiv_symm_apply]
    · rw [← hy, koszulDifferential_koszulDifferential]
  · intro hex z hz hdz
    have hz' : koszulDifferential φ n (koszulGradingNegNatEquiv R M (n + 1) ⟨z, hz⟩) = 0 := by
      apply Subtype.ext
      rw [coe_koszulDifferential_apply, coe_koszulGradingNegNatEquiv_apply, Submodule.coe_zero,
        ← koszulDGDifferential_def, hdz]
    obtain ⟨y, hy⟩ := (hex _).mp hz'
    refine ⟨y.1, ((koszulGradingNegNatEquiv R M (n + 2)).symm y).2, ?_⟩
    simpa only [coe_koszulDifferential_apply, coe_koszulGradingNegNatEquiv_apply,
      ← koszulDGDifferential_def] using congrArg Subtype.val hy

/-- Degree-`0` surjectivity of `koszulDGAugmentation φ` onto `R ⧸ LinearMap.range φ` by cocycles. -/
theorem koszulDGAugmentation_surjective_zero (φ : Module.Dual R M) (s : R ⧸ LinearMap.range φ) :
    ∃ a ∈ koszulGrading R M 0, koszulDGDifferential φ a = 0 ∧ koszulDGAugmentation φ a = s := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective s
  exact ⟨algebraMap R _ r, SetLike.algebraMap_mem_graded _ r,
    koszulDGDifferential_algebraMap φ r, koszulDGAugmentation_algebraMap φ r⟩

/-- Degree-`0` kernel condition for `koszulDGAugmentation φ`: every degree-`0` element killed by
`koszulDGAugmentation φ` is a coboundary of `koszulDGDifferential φ`. -/
theorem mem_range_koszulDGDifferential_of_koszulDGAugmentation_eq_zero (φ : Module.Dual R M)
    {a : _root_.ExteriorAlgebra R M} (ha : a ∈ koszulGrading R M 0)
    (hpa : koszulDGAugmentation φ a = 0) : a ∈ LinearMap.range (koszulDGDifferential φ) := by
  have ha_eq := algebraMap_algebraMapInv_of_mem_koszulGrading_zero ha
  rw [← ha_eq, koszulDGAugmentation_algebraMap, Ideal.Quotient.eq_zero_iff_mem] at hpa
  obtain ⟨m, hm⟩ := hpa
  exact ⟨_root_.ExteriorAlgebra.ι R m, (koszulDGDifferential_ι φ m).trans (hm ▸ ha_eq)⟩

private noncomputable def koszulCohomologyZeroToAlgHom (φ : Module.Dual R M) :
    (isDGAlgebra_koszul φ).cohomologyGrading 0 →ₐ[R] R ⧸ LinearMap.range φ where
  toFun x := (algEquivCohomologyOfZero (trivialGrading R (R ⧸ LinearMap.range φ))).symm
    ((koszulDGAugmentation φ).cohomologyMap x.1)
  map_one' := by simp
  map_mul' _ _ := by simp
  map_zero' := by simp
  map_add' _ _ := by simp
  commutes' r := by
    apply (algEquivCohomologyOfZero (trivialGrading R (R ⧸ LinearMap.range φ))).injective
    rw [AlgEquiv.apply_symm_apply, SetLike.GradeZero.coe_algebraMap, AlgHomClass.commutes,
      AlgHomClass.commutes]

private noncomputable def koszulCohomologyZeroInvAlgHom (φ : Module.Dual R M) :
    R ⧸ LinearMap.range φ →ₐ[R] (isDGAlgebra_koszul φ).cohomologyGrading 0 :=
  Ideal.Quotient.liftₐ (LinearMap.range φ)
    (Algebra.ofId R ((isDGAlgebra_koszul φ).cohomologyGrading 0))
    fun r hr ↦ by
      obtain ⟨m, rfl⟩ := hr
      apply Subtype.ext
      rw [Algebra.ofId_apply, SetLike.GradeZero.coe_algebraMap, Submodule.coe_zero]
      change Ideal.Quotient.mk (isDGAlgebra_koszul φ).boundaries.asIdeal
          ⟨algebraMap R _ (φ m),
            (isDGAlgebra_koszul φ).mem_cycles.mpr ((isDGAlgebra_koszul φ).map_algebraMap (φ m))⟩ = 0
      rw [(isDGAlgebra_koszul φ).quotientMk_eq_zero_iff, (isDGAlgebra_koszul φ).mem_boundaries]
      exact ⟨_root_.ExteriorAlgebra.ι R m, koszulDGDifferential_ι φ m⟩

/-- Canonical `R`-algebra isomorphism `H^0(𝒦_R(φ)) ≃ₐ[R] R ⧸ LinearMap.range φ` induced by
`(koszulDGAugmentation φ).cohomologyMap`. -/
noncomputable def koszulCohomologyZeroEquiv (φ : Module.Dual R M) :
    (isDGAlgebra_koszul φ).cohomologyGrading 0 ≃ₐ[R] R ⧸ LinearMap.range φ :=
  AlgEquiv.ofAlgHom (koszulCohomologyZeroToAlgHom φ) (koszulCohomologyZeroInvAlgHom φ)
    (AlgHom.ext fun s ↦ by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective s
      exact (koszulCohomologyZeroToAlgHom φ).commutes r)
    (AlgHom.ext fun x ↦ by
      obtain ⟨zc, hzc, hmk⟩ := (isDGAlgebra_koszul φ).mem_cohomologyGrading.mp x.2
      let r : R := _root_.ExteriorAlgebra.algebraMapInv zc.1
      have hzc_eq : zc = algebraMap R (isDGAlgebra_koszul φ).cycles r :=
        Subtype.ext (algebraMap_algebraMapInv_of_mem_koszulGrading_zero hzc).symm
      have hx_eq : x = algebraMap R ((isDGAlgebra_koszul φ).cohomologyGrading 0) r := by
        apply Subtype.ext; rw [SetLike.GradeZero.coe_algebraMap, ← hmk, hzc_eq]; rfl
      rw [AlgHom.comp_apply, AlgHom.id_apply, hx_eq, (koszulCohomologyZeroToAlgHom φ).commutes,
        (koszulCohomologyZeroInvAlgHom φ).commutes])

/-- `koszulCohomologyZeroEquiv φ` acts via `(koszulDGAugmentation φ).cohomologyMap` followed by
`(algEquivCohomologyOfZero _).symm`. -/
theorem koszulCohomologyZeroEquiv_apply (φ : Module.Dual R M)
    (x : (isDGAlgebra_koszul φ).cohomologyGrading 0) :
    koszulCohomologyZeroEquiv φ x =
      (algEquivCohomologyOfZero (trivialGrading R (R ⧸ LinearMap.range φ))).symm
        ((koszulDGAugmentation φ).cohomologyMap x.1) := by
  rw [koszulCohomologyZeroEquiv]; rfl

/-- `koszulCohomologyZeroEquiv φ` sends the class of `algebraMap R _ r` to `r mod range φ`. -/
theorem koszulCohomologyZeroEquiv_mk (φ : Module.Dual R M) (r : R) :
    koszulCohomologyZeroEquiv φ
        ⟨Ideal.Quotient.mk (isDGAlgebra_koszul φ).boundaries.asIdeal
          ⟨algebraMap R _ r,
            (isDGAlgebra_koszul φ).mem_cycles.mpr ((isDGAlgebra_koszul φ).map_algebraMap r)⟩,
          (isDGAlgebra_koszul φ).mem_cohomologyGrading.mpr
            ⟨_, SetLike.algebraMap_mem_graded _ r, rfl⟩⟩ =
      Ideal.Quotient.mk (LinearMap.range φ) r :=
  (koszulCohomologyZeroEquiv φ).commutes r

/-- The inverse of `koszulCohomologyZeroEquiv φ` sends `r mod range φ` to `algebraMap R _ r`. -/
@[simp, grind =] theorem koszulCohomologyZeroEquiv_symm_mk (φ : Module.Dual R M) (r : R) :
    (koszulCohomologyZeroEquiv φ).symm (Ideal.Quotient.mk (LinearMap.range φ) r) =
      algebraMap R ((isDGAlgebra_koszul φ).cohomologyGrading 0) r := by
  rw [koszulCohomologyZeroEquiv]; rfl

private theorem scKer_mem_cycles (φ : Module.Dual R M) (n : ℕ)
    (z : LinearMap.ker ((koszulComplex φ).sc' (n + 2) (n + 1) n).g.hom) :
    (show ⋀[R]^(n + 1) M from z.1).1 ∈ (isDGAlgebra_koszul φ).cycles := by
  let zv : ⋀[R]^(n + 1) M := z.1
  have hg : ((koszulComplex φ).d (n + 1) n).hom zv = (0 : ⋀[R]^n M) := z.2
  rw [koszulComplex_d_apply] at hg; rw [(isDGAlgebra_koszul φ).mem_cycles]
  simpa only [coe_koszulDifferential_apply, Submodule.coe_zero, ← koszulDGDifferential_def] using
    congrArg Subtype.val hg

private noncomputable def koszulShortComplexCyclesToDG (φ : Module.Dual R M) (n : ℕ) :
    LinearMap.ker ((koszulComplex φ).sc' (n + 2) (n + 1) n).g.hom →ₗ[R]
      (isDGAlgebra_koszul φ).cycles where
  toFun z := ⟨(show ⋀[R]^(n + 1) M from z.1).1, scKer_mem_cycles φ n z⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

private noncomputable def koszulShortComplexCyclesToCoh (φ : Module.Dual R M) (n : ℕ) :
    LinearMap.ker ((koszulComplex φ).sc' (n + 2) (n + 1) n).g.hom →ₗ[R]
      (isDGAlgebra_koszul φ).cohomologyGrading (-((n + 1 : ℕ) : ℤ)) :=
  ((Ideal.Quotient.mkₐ R (isDGAlgebra_koszul φ).boundaries.asIdeal).toLinearMap.comp
    (koszulShortComplexCyclesToDG φ n)).codRestrict
    ((isDGAlgebra_koszul φ).cohomologyGrading (-((n + 1 : ℕ) : ℤ)))
    fun z ↦ (isDGAlgebra_koszul φ).mem_cohomologyGrading.mpr
      ⟨koszulShortComplexCyclesToDG φ n z,
        (koszulGrading_neg_natCast (R := R) (M := M) (n + 1)).symm ▸
          (show ⋀[R]^(n + 1) M from z.1).2, rfl⟩

private noncomputable def koszulCyclesToShortComplexCycles (φ : Module.Dual R M) (n : ℕ) :
    (isDGAlgebra_koszul φ).cycles →ₗ[R]
      LinearMap.ker ((koszulComplex φ).sc' (n + 2) (n + 1) n).g.hom :=
  ((koszulGradingNegNatEquiv R M (n + 1)).toLinearMap.comp
    ((DFinsupp.lapply (-((n + 1 : ℕ) : ℤ))).comp
      ((DirectSum.decomposeAlgEquiv (koszulGrading R M)).toAlgHom.toLinearMap.comp
        (isDGAlgebra_koszul φ).cycles.val.toLinearMap))).codRestrict
    (LinearMap.ker ((koszulComplex φ).sc' (n + 2) (n + 1) n).g.hom)
    fun z ↦ by
      let zp := DirectSum.decompose (koszulGrading R M) z.1 (-((n + 1 : ℕ) : ℤ))
      let xv : ⋀[R]^(n + 1) M := koszulGradingNegNatEquiv R M (n + 1) zp
      change ((koszulComplex φ).d (n + 1) n).hom xv = (0 : ⋀[R]^n M)
      rw [koszulComplex_d_apply]; apply Subtype.ext
      rw [coe_koszulDifferential_apply, coe_koszulGradingNegNatEquiv_apply, Submodule.coe_zero,
        ← koszulDGDifferential_def]
      simpa only [GradedRing.proj_apply] using
        (isDGAlgebra_koszul φ).isDGLeftModule.map_decompose_eq_zero
          ((isDGAlgebra_koszul φ).mem_cycles.mp z.2) (-((n + 1 : ℕ) : ℤ))

private noncomputable def koszulCohomologyNegSuccToQuot (φ : Module.Dual R M) (n : ℕ) :
    (isDGAlgebra_koszul φ).cohomologyGrading (-((n + 1 : ℕ) : ℤ)) →ₗ[R]
      (LinearMap.ker ((koszulComplex φ).sc' (n + 2) (n + 1) n).g.hom ⧸
        LinearMap.range ((koszulComplex φ).sc' (n + 2) (n + 1) n).moduleCatToCycles) :=
  ((((isDGAlgebra_koszul φ).boundaries.asIdeal.restrictScalars R).liftQ
      ((LinearMap.range ((koszulComplex φ).sc' (n + 2) (n + 1) n).moduleCatToCycles).mkQ.comp
        (koszulCyclesToShortComplexCycles φ n))
      fun z hz ↦ by
        rw [Submodule.restrictScalars_mem, TwoSidedIdeal.mem_asIdeal,
          (isDGAlgebra_koszul φ).mem_boundaries] at hz
        obtain ⟨w₀, hw₀⟩ := hz
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        let w := DirectSum.decompose (koszulGrading R M) w₀ (-((n + 2 : ℕ) : ℤ))
        let y : ((koszulComplex φ).sc' (n + 2) (n + 1) n).X₁ :=
          koszulGradingNegNatEquiv R M (n + 2) w
        refine ⟨y, Subtype.ext (Subtype.ext ?_)⟩
        have hstep := (isDGAlgebra_koszul φ).toIsNonUnitalDGAlgebra.map_decompose
          (-((n + 2 : ℕ) : ℤ)) w₀
        have hshift : -((n + 2 : ℕ) : ℤ) + 1 = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [hshift, hw₀] at hstep
        have hd_eq : (show ⋀[R]^(n + 1) M from
            ((koszulComplex φ).d (n + 2) (n + 1)).hom (koszulGradingNegNatEquiv R M (n + 2) w)) =
            koszulDifferential φ (n + 1) (koszulGradingNegNatEquiv R M (n + 2) w) :=
          koszulComplex_d_apply φ (n + 1) (koszulGradingNegNatEquiv R M (n + 2) w)
        change (show ⋀[R]^(n + 1) M from
            ((koszulComplex φ).d (n + 2) (n + 1)).hom (koszulGradingNegNatEquiv R M (n + 2) w)).1 =
          (DirectSum.decompose (koszulGrading R M) z.1 (-((n + 1 : ℕ) : ℤ)) : _)
        rw [hd_eq, coe_koszulDifferential_apply, coe_koszulGradingNegNatEquiv_apply,
          ← koszulDGDifferential_def]
        exact hstep).comp
    (Submodule.Quotient.restrictScalarsEquiv R
      (isDGAlgebra_koszul φ).boundaries.asIdeal).symm.toLinearMap).comp
    ((isDGAlgebra_koszul φ).cohomologyGrading (-((n + 1 : ℕ) : ℤ))).subtype

private noncomputable def koszulQuotToCohomologyNegSucc (φ : Module.Dual R M) (n : ℕ) :
    (LinearMap.ker ((koszulComplex φ).sc' (n + 2) (n + 1) n).g.hom ⧸
      LinearMap.range ((koszulComplex φ).sc' (n + 2) (n + 1) n).moduleCatToCycles) →ₗ[R]
      (isDGAlgebra_koszul φ).cohomologyGrading (-((n + 1 : ℕ) : ℤ)) :=
  Submodule.liftQ (LinearMap.range ((koszulComplex φ).sc' (n + 2) (n + 1) n).moduleCatToCycles)
    (koszulShortComplexCyclesToCoh φ n)
    (by
      rintro _ ⟨y, rfl⟩
      let yv : ⋀[R]^(n + 2) M := y
      rw [LinearMap.mem_ker]; apply Subtype.ext
      rw [koszulShortComplexCyclesToCoh, LinearMap.codRestrict_apply, Submodule.coe_zero,
        LinearMap.comp_apply, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk,
        (isDGAlgebra_koszul φ).quotientMk_eq_zero_iff, (isDGAlgebra_koszul φ).mem_boundaries]
      refine ⟨yv.1, ?_⟩
      have hd_eq : (show ⋀[R]^(n + 1) M from ((koszulComplex φ).d (n + 2) (n + 1)).hom yv) =
          koszulDifferential φ (n + 1) yv := koszulComplex_d_apply φ (n + 1) yv
      change koszulDGDifferential φ yv.1 =
        (show ⋀[R]^(n + 1) M from ((koszulComplex φ).d (n + 2) (n + 1)).hom yv).1
      rw [hd_eq, coe_koszulDifferential_apply, koszulDGDifferential_def])

private theorem koszulCohomologyNegSuccToQuot_mk (φ : Module.Dual R M) (n : ℕ)
    (zc : (isDGAlgebra_koszul φ).cycles)
    (hzc : Ideal.Quotient.mk (isDGAlgebra_koszul φ).boundaries.asIdeal zc ∈
      (isDGAlgebra_koszul φ).cohomologyGrading (-((n + 1 : ℕ) : ℤ))) :
    koszulCohomologyNegSuccToQuot φ n ⟨Ideal.Quotient.mk _ zc, hzc⟩ =
      Submodule.Quotient.mk (koszulCyclesToShortComplexCycles φ n zc) := rfl

private theorem coe_koszulQuotToCohomologyNegSucc_mk (φ : Module.Dual R M) (n : ℕ)
    (z : LinearMap.ker ((koszulComplex φ).sc' (n + 2) (n + 1) n).g.hom) :
    (koszulQuotToCohomologyNegSucc φ n (Submodule.Quotient.mk z) :
        (isDGAlgebra_koszul φ).Cohomology) =
      Ideal.Quotient.mk (isDGAlgebra_koszul φ).boundaries.asIdeal
        (koszulShortComplexCyclesToDG φ n z) := rfl

private theorem coe_koszulCyclesToShortComplexCycles_apply (φ : Module.Dual R M) (n : ℕ)
    (zc : (isDGAlgebra_koszul φ).cycles) :
    (show ⋀[R]^(n + 1) M from (koszulCyclesToShortComplexCycles φ n zc).1).1 =
      (DirectSum.decompose (koszulGrading R M) zc.1 (-((n + 1 : ℕ) : ℤ)) :
        _root_.ExteriorAlgebra R M) := rfl

private noncomputable def koszulCohomologyNegSuccQuotEquiv (φ : Module.Dual R M) (n : ℕ) :
    (isDGAlgebra_koszul φ).cohomologyGrading (-((n + 1 : ℕ) : ℤ)) ≃ₗ[R]
      (LinearMap.ker ((koszulComplex φ).sc' (n + 2) (n + 1) n).g.hom ⧸
        LinearMap.range ((koszulComplex φ).sc' (n + 2) (n + 1) n).moduleCatToCycles) :=
  LinearEquiv.ofLinearMap (koszulCohomologyNegSuccToQuot φ n) (koszulQuotToCohomologyNegSucc φ n)
    (LinearMap.ext fun q ↦ by
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective
        (LinearMap.range ((koszulComplex φ).sc' (n + 2) (n + 1) n).moduleCatToCycles) q
      let zv : ⋀[R]^(n + 1) M := z.1
      have hz_mem : zv.1 ∈ koszulGrading R M (-((n + 1 : ℕ) : ℤ)) := by
        rw [koszulGrading_neg_natCast]; exact zv.2
      rw [LinearMap.comp_apply, LinearMap.id_apply]
      have hmk : koszulQuotToCohomologyNegSucc φ n (Submodule.Quotient.mk z) =
          ⟨Ideal.Quotient.mk _ (koszulShortComplexCyclesToDG φ n z),
            (coe_koszulQuotToCohomologyNegSucc_mk φ n z) ▸
              (koszulQuotToCohomologyNegSucc φ n (Submodule.Quotient.mk z)).2⟩ :=
        Subtype.ext (coe_koszulQuotToCohomologyNegSucc_mk φ n z)
      rw [hmk, koszulCohomologyNegSuccToQuot_mk]
      congr 1; apply Subtype.ext; apply Subtype.ext
      exact (coe_koszulCyclesToShortComplexCycles_apply φ n
        (koszulShortComplexCyclesToDG φ n z)).trans
        (DirectSum.decompose_of_mem_same (koszulGrading R M) hz_mem))
    (LinearMap.ext fun c ↦ by
      obtain ⟨zc, hzc, hmk⟩ := (isDGAlgebra_koszul φ).mem_cohomologyGrading.mp c.2
      have hc_eq : c = ⟨Ideal.Quotient.mk (isDGAlgebra_koszul φ).boundaries.asIdeal zc,
          hmk.symm ▸ c.2⟩ := Subtype.ext hmk.symm
      rw [LinearMap.comp_apply, LinearMap.id_apply, hc_eq, koszulCohomologyNegSuccToQuot_mk]
      apply Subtype.ext; rw [coe_koszulQuotToCohomologyNegSucc_mk]
      congr 1; apply Subtype.ext
      exact (coe_koszulCyclesToShortComplexCycles_apply φ n zc).trans
        (DirectSum.decompose_of_mem_same (koszulGrading R M) hzc))

private noncomputable def koszulCohomologyNegSuccEquiv (φ : Module.Dual R M) (n : ℕ) :
    (isDGAlgebra_koszul φ).cohomologyGrading (-((n + 1 : ℕ) : ℤ)) ≃ₗ[R]
      (koszulComplex φ).homology (n + 1) :=
  (koszulCohomologyNegSuccQuotEquiv φ n).trans
    (((koszulComplex φ).homologyIsoSc' (n + 2) (n + 1) n (by simp) (by simp) ≪≫
      ((koszulComplex φ).sc' (n + 2) (n + 1) n).moduleCatHomologyIso).symm.toLinearEquiv)

/-- Canonical `R`-linear isomorphism `H^{-n}(𝒦_R(φ)) ≃ₗ[R] H_n(K_•(φ))` for every `n : ℕ`. -/
noncomputable def koszulCohomologyNegNatEquiv (φ : Module.Dual R M) :
    (n : ℕ) → (isDGAlgebra_koszul φ).cohomologyGrading (-(n : ℤ)) ≃ₗ[R] (koszulComplex φ).homology n
  | 0 => (LinearEquiv.ofEq _ _ (by simp)).trans
      ((koszulCohomologyZeroEquiv φ).toLinearEquiv.trans (koszulComplex.homologyZeroEquiv φ).symm)
  | n + 1 => koszulCohomologyNegSuccEquiv φ n
end HomologicalComparison

section RegularAndObstruction
variable {R : Type*} [CommRing R]
/-- **Exactness of the Koszul DG algebra of a weakly regular sequence**: for every weakly
`R`-regular sequence `x : Fin r → R` and every strictly negative degree `q < 0`, any cocycle in
degree `q` is a coboundary from degree `q - 1`. -/
theorem exists_koszulSeqDifferential_eq_of_isWeaklyRegular {r : ℕ} (x : Fin r → R)
    (hx : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x)) (q : ℤ) (hq : q < 0)
    {z : _root_.ExteriorAlgebra R (Fin r → R)} (hz : z ∈ koszulGrading R (Fin r → R) q)
    (hdz : koszulSeqDifferential x z = 0) :
    ∃ b ∈ koszulGrading R (Fin r → R) (q - 1), koszulSeqDifferential x b = z := by
  set k : ℕ := (-q - 1).toNat
  have hq_eq : q = -((k + 1 : ℕ) : ℤ) := by omega
  have hq1_eq : q - 1 = -((k + 2 : ℕ) : ℤ) := by omega
  have hz_pow : z ∈ ⋀[R]^(k + 1) (Fin r → R) := by
    rw [← koszulGrading_neg_natCast]; exact hq_eq ▸ hz
  have hex : Function.Exact (koszulDifferential (Fintype.linearCombination R x) (k + 1))
      (koszulDifferential (Fintype.linearCombination R x) k) :=
    (koszulComplex.exactAt_succ_iff (Fintype.linearCombination R x) k).mp
      (koszulComplex.exactAt_of_isWeaklyRegular x hx k)
  have hdz_pow : koszulDifferential (Fintype.linearCombination R x) k ⟨z, hz_pow⟩ = 0 := by
    apply Subtype.ext
    simpa only [coe_koszulDifferential_apply, Submodule.coe_zero,
      ← koszulDGDifferential_def, ← koszulSeqDifferential_def] using hdz
  obtain ⟨y, hy⟩ := (hex ⟨z, hz_pow⟩).1 hdz_pow
  refine ⟨y.1, ?_, ?_⟩
  · rw [hq1_eq, koszulGrading_neg_natCast]; exact y.2
  · simpa only [coe_koszulDifferential_apply, ← koszulDGDifferential_def,
      ← koszulSeqDifferential_def] using congrArg Subtype.val hy

/-- For every weakly regular sequence `x : Fin r → R`, `koszulSeqAugmentation x` is a
quasi-isomorphism of differential graded `R`-algebras. -/
theorem isQuasiIso_koszulSeqAugmentation_of_isWeaklyRegular {r : ℕ} (x : Fin r → R)
    (hx : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x)) :
    DGAlgHom.IsQuasiIso (koszulSeqAugmentation x) := by
  have hq : DGAlgHom.IsQuasiIso (koszulDGAugmentation (Fintype.linearCombination R x)) := by
    rw [DGAlgHom.isQuasiIso_to_trivialGrading_iff]
    refine ⟨fun p hp ↦ ?_, koszulDGAugmentation_surjective_zero _, fun a ha _ hpa ↦
      mem_range_koszulDGDifferential_of_koszulDGAugmentation_eq_zero _ ha hpa⟩
    rcases lt_or_gt_of_ne hp with hp_neg | hp_pos
    · set k : ℕ := (-p - 1).toNat
      have hp_eq : p = -((k + 1 : ℕ) : ℤ) := by omega
      rw [hp_eq, exactAt_koszul_neg_succ_iff]
      exact koszulComplex.exactAt_of_isWeaklyRegular x hx k
    · exact (isDGAlgebra_koszul _).exactAt_of_pos (isNonpositivelyGraded_koszulGrading R _) hp_pos
  rw [koszulSeqAugmentation]
  exact (isQuasiIso_trivialGradingQuotientEqDGAlgHom
    (Fintype.range_linearCombination R x)).comp hq

/-- Canonical `R`-algebra isomorphism `H^0(𝒦_R(f)) ≃ₐ[R] R ⧸ Ideal.span {f}` for `f : R`. -/
noncomputable def koszulScalarCohomologyZeroEquiv (f : R) :
    (isDGAlgebra_koszulScalar f).cohomologyGrading 0 ≃ₐ[R] R ⧸ Ideal.span {f} :=
  (koszulCohomologyZeroEquiv (LinearMap.toSpanSingleton R R f)).trans
    (Ideal.quotientEquivAlgOfEq R (range_toSpanSingleton_eq_span f))

/-- `koszulScalarCohomologyZeroEquiv f` sends the class of `algebraMap R _ r` to `r mod (f)`. -/
theorem koszulScalarCohomologyZeroEquiv_mk (f r : R) :
    koszulScalarCohomologyZeroEquiv f
        ⟨Ideal.Quotient.mk (isDGAlgebra_koszulScalar f).boundaries.asIdeal
          ⟨algebraMap R _ r,
            (isDGAlgebra_koszulScalar f).mem_cycles.mpr
              ((isDGAlgebra_koszulScalar f).map_algebraMap r)⟩,
          (isDGAlgebra_koszulScalar f).mem_cohomologyGrading.mpr
            ⟨_, SetLike.algebraMap_mem_graded _ r, rfl⟩⟩ =
      Ideal.Quotient.mk (Ideal.span {f}) r :=
  (koszulScalarCohomologyZeroEquiv f).commutes r

/-- The inverse of `koszulScalarCohomologyZeroEquiv f` sends `r mod (f)` to `algebraMap R _ r`. -/
@[simp, grind =] theorem koszulScalarCohomologyZeroEquiv_symm_mk (f r : R) :
    (koszulScalarCohomologyZeroEquiv f).symm (Ideal.Quotient.mk (Ideal.span {f}) r) =
      algebraMap R ((isDGAlgebra_koszulScalar f).cohomologyGrading 0) r :=
  (koszulScalarCohomologyZeroEquiv f).symm.commutes r

private theorem mem_range_koszulScalarDifferential_neg_one_eq_zero (f : R)
    {z : _root_.ExteriorAlgebra R R} (hz : z ∈ koszulGrading R R (-1))
    (hmem : z ∈ LinearMap.range (koszulScalarDifferential f)) : z = 0 := by
  have hproj := (isDGAlgebra_koszulScalar f).isDGLeftModule.decompose_mem_range hmem (-1)
  rw [DirectSum.decompose_of_mem_same (koszulGrading R R) hz] at hproj
  obtain ⟨w₀, hw₀⟩ := hproj
  have hstep := (isDGAlgebra_koszulScalar f).toIsNonUnitalDGAlgebra.map_decompose (-2) w₀
  have hbot : koszulGrading R R (-2) = ⊥ := koszulGrading_ring_eq_bot_of_lt_neg_one (by decide)
  have hw2 : (DirectSum.decompose (koszulGrading R R) w₀ (-2) : _root_.ExteriorAlgebra R R) = 0 :=
    (Submodule.mem_bot R).mp (hbot ▸ (DirectSum.decompose (koszulGrading R R) w₀ (-2)).2)
  rw [hw2, map_zero, show (-2 : ℤ) + 1 = -1 by decide, hw₀,
    DirectSum.decompose_of_mem_same (koszulGrading R R) hz] at hstep
  exact hstep.symm

private theorem ιInv_decompose_neg_one_eq_zero_of_mem_range (f : R)
    {z : _root_.ExteriorAlgebra R R} (hz : z ∈ LinearMap.range (koszulScalarDifferential f)) :
    _root_.ExteriorAlgebra.ιInv
      (DirectSum.decompose (koszulGrading R R) z (-1) : _root_.ExteriorAlgebra R R) = 0 := by
  have hmem := (isDGAlgebra_koszulScalar f).isDGLeftModule.decompose_mem_range hz (-1)
  rw [mem_range_koszulScalarDifferential_neg_one_eq_zero f
    (DirectSum.decompose (koszulGrading R R) z (-1)).2 hmem, map_zero]

private noncomputable def koszulScalarCyclesToKer (f : R) :
    (isDGAlgebra_koszulScalar f).cycles →ₗ[R] LinearMap.ker (LinearMap.mulRight R f) :=
  (_root_.ExteriorAlgebra.ιInv.comp
    ((koszulGrading R R (-1)).subtype.comp
      ((DFinsupp.lapply (-1)).comp
        ((DirectSum.decomposeAlgEquiv (koszulGrading R R)).toAlgHom.toLinearMap.comp
          (isDGAlgebra_koszulScalar f).cycles.val.toLinearMap)))).codRestrict
    (LinearMap.ker (LinearMap.mulRight R f))
    fun z ↦ by
      let zm := DirectSum.decompose (koszulGrading R R) z.1 (-1)
      let r : R := _root_.ExteriorAlgebra.ιInv zm.1
      rw [LinearMap.mem_ker, LinearMap.mulRight_apply]; change r * f = 0
      have hzr : zm.1 = r • koszulScalarGen R := by
        have hm1 : zm.1 ∈ ⋀[R]^1 R := koszulGrading_neg_one (R := R) (M := R) ▸ zm.2
        rw [koszulScalarGen_def, ← LinearMap.map_smul, smul_eq_mul, mul_one,
          ExteriorAlgebra.ι_ιInv_of_mem_exteriorPower_one hm1]
      have hdz : koszulScalarDifferential f zm.1 = 0 := by
        simpa only [GradedRing.proj_apply] using
          (isDGAlgebra_koszulScalar f).isDGLeftModule.map_decompose_eq_zero
            ((isDGAlgebra_koszulScalar f).mem_cycles.mp z.2) (-1)
      rw [hzr, map_smul, koszulScalarDifferential_gen, Algebra.smul_def, ← map_mul] at hdz
      simpa only [algebraMapInv_algebraMap, map_zero] using
        congrArg _root_.ExteriorAlgebra.algebraMapInv hdz

private noncomputable def koszulScalarCohomologyNegOneToKer (f : R) :
    (isDGAlgebra_koszulScalar f).cohomologyGrading (-1) →ₗ[R]
      LinearMap.ker (LinearMap.mulRight R f) :=
  ((((isDGAlgebra_koszulScalar f).boundaries.asIdeal.restrictScalars R).liftQ
      (koszulScalarCyclesToKer f)
      fun z hz ↦ by
        rw [Submodule.restrictScalars_mem, TwoSidedIdeal.mem_asIdeal,
          (isDGAlgebra_koszulScalar f).mem_boundaries] at hz
        rw [LinearMap.mem_ker]
        exact Subtype.ext (ιInv_decompose_neg_one_eq_zero_of_mem_range f hz)).comp
    (Submodule.Quotient.restrictScalarsEquiv R
      (isDGAlgebra_koszulScalar f).boundaries.asIdeal).symm.toLinearMap).comp
    ((isDGAlgebra_koszulScalar f).cohomologyGrading (-1)).subtype

/-- Every scalar `r` annihilating `f` yields a degree-`-1` cycle `r • T` of `𝒦_R(f)`. -/
theorem koszulScalarGen_smul_mem_cycles (f : R) (r : LinearMap.ker (LinearMap.mulRight R f)) :
    r.1 • koszulScalarGen R ∈ (isDGAlgebra_koszulScalar f).cycles := by
  have hrf : r.1 * f = 0 := LinearMap.mem_ker.mp r.2
  rw [(isDGAlgebra_koszulScalar f).mem_cycles, map_smul, koszulScalarDifferential_gen,
    Algebra.smul_def, ← map_mul, hrf, map_zero]

private noncomputable def koszulScalarKerToCycles (f : R) :
    LinearMap.ker (LinearMap.mulRight R f) →ₗ[R] (isDGAlgebra_koszulScalar f).cycles where
  toFun r := ⟨r.1 • koszulScalarGen R, koszulScalarGen_smul_mem_cycles f r⟩
  map_add' x y := Subtype.ext (add_smul x.1 y.1 (koszulScalarGen R))
  map_smul' c x := Subtype.ext (mul_smul c x.1 (koszulScalarGen R))

private noncomputable def koszulScalarKerToCohomologyNegOne (f : R) :
    LinearMap.ker (LinearMap.mulRight R f) →ₗ[R]
      (isDGAlgebra_koszulScalar f).cohomologyGrading (-1) :=
  ((Ideal.Quotient.mkₐ R (isDGAlgebra_koszulScalar f).boundaries.asIdeal).toLinearMap.comp
    (koszulScalarKerToCycles f)).codRestrict
    ((isDGAlgebra_koszulScalar f).cohomologyGrading (-1))
    fun r ↦ (isDGAlgebra_koszulScalar f).mem_cohomologyGrading.mpr
      ⟨koszulScalarKerToCycles f r, Submodule.smul_mem _ r.1 (koszulScalarGen_mem R), rfl⟩

private theorem koszulScalarCohomologyNegOneToKer_mk (f : R)
    (zc : (isDGAlgebra_koszulScalar f).cycles)
    (hzc : Ideal.Quotient.mk (isDGAlgebra_koszulScalar f).boundaries.asIdeal zc ∈
      (isDGAlgebra_koszulScalar f).cohomologyGrading (-1)) :
    (koszulScalarCohomologyNegOneToKer f ⟨Ideal.Quotient.mk _ zc, hzc⟩).1 =
      _root_.ExteriorAlgebra.ιInv
        (DirectSum.decompose (koszulGrading R R) zc.1 (-1) : _root_.ExteriorAlgebra R R) := rfl

private theorem coe_koszulScalarKerToCohomologyNegOne_apply (f : R)
    (r : LinearMap.ker (LinearMap.mulRight R f)) :
    (koszulScalarKerToCohomologyNegOne f r : (isDGAlgebra_koszulScalar f).Cohomology) =
      Ideal.Quotient.mk (isDGAlgebra_koszulScalar f).boundaries.asIdeal
        (koszulScalarKerToCycles f r) := rfl

/-- Canonical `R`-linear isomorphism `H^{-1}(𝒦_R(f)) ≃ₗ[R] LinearMap.ker (LinearMap.mulRight R f)`
for a single scalar `f : R`. -/
noncomputable def koszulScalarCohomologyNegOneEquiv (f : R) :
    (isDGAlgebra_koszulScalar f).cohomologyGrading (-1) ≃ₗ[R]
      LinearMap.ker (LinearMap.mulRight R f) :=
  LinearEquiv.ofLinearMap (koszulScalarCohomologyNegOneToKer f)
    (koszulScalarKerToCohomologyNegOne f)
    (LinearMap.ext fun r ↦ Subtype.ext (by
      have hmem : r.1 • koszulScalarGen R ∈ koszulGrading R R (-1) :=
        Submodule.smul_mem _ r.1 (koszulScalarGen_mem R)
      rw [LinearMap.comp_apply, LinearMap.id_apply]
      have hmk : koszulScalarKerToCohomologyNegOne f r =
          ⟨Ideal.Quotient.mk _ (koszulScalarKerToCycles f r),
            (coe_koszulScalarKerToCohomologyNegOne_apply f r) ▸
              (koszulScalarKerToCohomologyNegOne f r).2⟩ :=
        Subtype.ext (coe_koszulScalarKerToCohomologyNegOne_apply f r)
      rw [hmk, koszulScalarCohomologyNegOneToKer_mk]
      change _root_.ExteriorAlgebra.ιInv
          (DirectSum.decompose (koszulGrading R R) (r.1 • koszulScalarGen R) (-1) :
            _root_.ExteriorAlgebra R R) = r.1
      rw [DirectSum.decompose_of_mem_same (koszulGrading R R) hmem, koszulScalarGen_def,
        map_smul, _root_.ExteriorAlgebra.ι_leftInverse, smul_eq_mul, mul_one]))
    (LinearMap.ext fun c ↦ by
      obtain ⟨zc, hzc, hmk⟩ := (isDGAlgebra_koszulScalar f).mem_cohomologyGrading.mp c.2
      have hc_eq : c = ⟨Ideal.Quotient.mk (isDGAlgebra_koszulScalar f).boundaries.asIdeal zc,
          hmk.symm ▸ c.2⟩ := Subtype.ext hmk.symm
      rw [LinearMap.comp_apply, LinearMap.id_apply, hc_eq]; apply Subtype.ext
      rw [coe_koszulScalarKerToCohomologyNegOne_apply]; congr 1; apply Subtype.ext
      have hzc1 : zc.1 ∈ ⋀[R]^1 R := koszulGrading_neg_one (R := R) (M := R) ▸ hzc
      change (koszulScalarCohomologyNegOneToKer f ⟨Ideal.Quotient.mk _ zc, _⟩).1 •
          koszulScalarGen R = zc.1
      rw [koszulScalarCohomologyNegOneToKer_mk,
        DirectSum.decompose_of_mem_same (koszulGrading R R) hzc, koszulScalarGen_def,
        ← LinearMap.map_smul, smul_eq_mul, mul_one,
        ExteriorAlgebra.ι_ιInv_of_mem_exteriorPower_one hzc1])

/-- The inverse of `koszulScalarCohomologyNegOneEquiv f` sends `r` to the class of
`r • koszulScalarGen R`. -/
@[simp, grind =] theorem coe_koszulScalarCohomologyNegOneEquiv_symm_apply (f : R)
    (r : LinearMap.ker (LinearMap.mulRight R f)) :
    ((koszulScalarCohomologyNegOneEquiv f).symm r : (isDGAlgebra_koszulScalar f).Cohomology) =
      Ideal.Quotient.mk (isDGAlgebra_koszulScalar f).boundaries.asIdeal
        ⟨r.1 • koszulScalarGen R, koszulScalarGen_smul_mem_cycles f r⟩ := by
  rw [koszulScalarCohomologyNegOneEquiv]; rfl

/-- For a single scalar `f : R`, `koszulScalarAugmentation f` is a quasi-isomorphism if and only if
`LinearMap.ker (LinearMap.mulRight R f) = ⊥`. -/
theorem isQuasiIso_koszulScalarAugmentation_iff (f : R) :
    DGAlgHom.IsQuasiIso (koszulScalarAugmentation f) ↔
      LinearMap.ker (LinearMap.mulRight R f) = ⊥ := by
  have hcomp : DGAlgHom.IsQuasiIso (koszulScalarAugmentation f) ↔
      DGAlgHom.IsQuasiIso (koszulDGAugmentation (LinearMap.toSpanSingleton R R f)) := by
    rw [koszulScalarAugmentation]
    exact ⟨fun h ↦ DGAlgHom.IsQuasiIso.of_comp_left
        (isQuasiIso_trivialGradingQuotientEqDGAlgHom (range_toSpanSingleton_eq_span f)) h,
      fun h ↦
        (isQuasiIso_trivialGradingQuotientEqDGAlgHom (range_toSpanSingleton_eq_span f)).comp h⟩
  rw [hcomp, DGAlgHom.isQuasiIso_to_trivialGrading_iff]
  have hexact_iff :
      (∀ n : ℤ, n ≠ 0 → (isDGAlgebra_koszul (LinearMap.toSpanSingleton R R f)).ExactAt n) ↔
        (isDGAlgebra_koszulScalar f).ExactAt (-1) := by
    refine ⟨fun h ↦ h (-1) (by decide), fun h n hn ↦ ?_⟩
    rcases lt_trichotomy n (-1) with hlt | rfl | hgt
    · rw [IsDGAlgebra.exactAt_iff]; intro z hz _
      rw [koszulGrading_ring_eq_bot_of_lt_neg_one hlt, Submodule.mem_bot] at hz
      rw [hz]; exact zero_mem _
    · exact h
    · exact (isDGAlgebra_koszul _).exactAt_of_pos
        (isNonpositivelyGraded_koszulGrading R R) (by omega)
  have hdeg0 : (∀ s : R ⧸ LinearMap.range (LinearMap.toSpanSingleton R R f),
        ∃ a ∈ koszulGrading R R 0,
          koszulDGDifferential (LinearMap.toSpanSingleton R R f) a = 0 ∧
            koszulDGAugmentation (LinearMap.toSpanSingleton R R f) a = s) ∧
      (∀ a ∈ koszulGrading R R 0,
        koszulDGDifferential (LinearMap.toSpanSingleton R R f) a = 0 →
        koszulDGAugmentation (LinearMap.toSpanSingleton R R f) a = 0 →
        a ∈ LinearMap.range (koszulDGDifferential (LinearMap.toSpanSingleton R R f))) :=
    ⟨koszulDGAugmentation_surjective_zero _, fun a ha _ hpa ↦
      mem_range_koszulDGDifferential_of_koszulDGAugmentation_eq_zero _ ha hpa⟩
  rw [and_iff_left hdeg0, hexact_iff,
    (isDGAlgebra_koszulScalar f).exactAt_iff_cohomologyGrading_eq_bot,
    ← Submodule.subsingleton_iff_eq_bot, ← Submodule.subsingleton_iff_eq_bot]
  exact (koszulScalarCohomologyNegOneEquiv f).subsingleton_congr

/-- For a single scalar `f : R`, `koszulScalarAugmentation f` is a quasi-isomorphism if and only if
`f` is a nonzerodivisor (`IsSMulRegular R f`). -/
theorem isQuasiIso_koszulScalarAugmentation_iff_isSMulRegular (f : R) :
    DGAlgHom.IsQuasiIso (koszulScalarAugmentation f) ↔ IsSMulRegular R f := by
  rw [isQuasiIso_koszulScalarAugmentation_iff]
  refine ⟨fun h a b hab ↦ ?_, fun hf ↦ eq_bot_iff.mpr fun r hr ↦ ?_⟩
  · have hsub : a - b ∈ LinearMap.ker (LinearMap.mulRight R f) := by
      change (a - b) * f = 0; have hsmul : f * a = f * b := hab; linear_combination hsmul
    rw [h, Submodule.mem_bot] at hsub; exact sub_eq_zero.mp hsub
  · rw [Submodule.mem_bot]
    exact hf (show f • r = f • (0 : R) by change f * r = f * 0; rw [mul_zero, mul_comm]; exact hr)

private theorem ker_mulRight_zmodFour_two :
    LinearMap.ker (LinearMap.mulRight (ZMod 4) (2 : ZMod 4)) = Ideal.span {(2 : ZMod 4)} := by
  ext x; rw [LinearMap.mem_ker, LinearMap.mulRight_apply, Ideal.mem_span_singleton, dvd_def]
  revert x; decide

/-- Canonical `ZMod 4`-linear isomorphism
`H^{-1}(𝒦_{ZMod 4}(2)) ≃ₗ[ZMod 4] Ideal.span {(2 : ZMod 4)}`. -/
noncomputable def zmodFourTwoCohomologyNegOneEquiv :
    (isDGAlgebra_koszulScalar (2 : ZMod 4)).cohomologyGrading (-1) ≃ₗ[ZMod 4]
      Ideal.span {(2 : ZMod 4)} :=
  (koszulScalarCohomologyNegOneEquiv (2 : ZMod 4)).trans
    (LinearEquiv.ofEq _ _ ker_mulRight_zmodFour_two)

/-- Explicit zero-divisor obstruction on `ZMod 4` at `f = 2`: `2 • T` is a degree-`-1` cocycle that
is not a coboundary, `H^{-1}(𝒦_{ZMod 4}(2)) ≃ₗ[ZMod 4] Ideal.span {2}` is nontrivial, and
`koszulScalarAugmentation (2 : ZMod 4)` is not a quasi-isomorphism. -/
theorem zmodFour_two_koszul_obstruction :
    (2 : ZMod 4) • koszulScalarGen (ZMod 4) ∈ koszulGrading (ZMod 4) (ZMod 4) (-1) ∧
      koszulScalarDifferential (2 : ZMod 4) ((2 : ZMod 4) • koszulScalarGen (ZMod 4)) = 0 ∧
      (2 : ZMod 4) • koszulScalarGen (ZMod 4) ∉
        LinearMap.range (koszulScalarDifferential (2 : ZMod 4)) ∧
      Nontrivial (Ideal.span {(2 : ZMod 4)}) ∧
      Nontrivial ((isDGAlgebra_koszulScalar (2 : ZMod 4)).cohomologyGrading (-1)) ∧
      ¬ DGAlgHom.IsQuasiIso (koszulScalarAugmentation (2 : ZMod 4)) := by
  have hmem : (2 : ZMod 4) • koszulScalarGen (ZMod 4) ∈ koszulGrading (ZMod 4) (ZMod 4) (-1) :=
    Submodule.smul_mem _ _ (koszulScalarGen_mem (ZMod 4))
  have hcocycle :
      koszulScalarDifferential (2 : ZMod 4) ((2 : ZMod 4) • koszulScalarGen (ZMod 4)) = 0 := by
    rw [map_smul, koszulScalarDifferential_gen, Algebra.smul_def, ← map_mul,
      show (2 : ZMod 4) * 2 = 0 by decide, map_zero]
  have hne0 : (2 : ZMod 4) • koszulScalarGen (ZMod 4) ≠ 0 := fun h0 ↦ by
    have hinv := congrArg _root_.ExteriorAlgebra.ιInv h0
    rw [koszulScalarGen_def, map_smul, _root_.ExteriorAlgebra.ι_leftInverse, map_zero,
      smul_eq_mul, mul_one] at hinv
    exact (by decide : (2 : ZMod 4) ≠ 0) hinv
  have hnot_bnd : (2 : ZMod 4) • koszulScalarGen (ZMod 4) ∉
      LinearMap.range (koszulScalarDifferential (2 : ZMod 4)) := fun hb ↦
    hne0 (mem_range_koszulScalarDifferential_neg_one_eq_zero (2 : ZMod 4) hmem hb)
  have hnontriv_span : Nontrivial (Ideal.span {(2 : ZMod 4)}) :=
    ⟨⟨0, zero_mem _⟩, ⟨2, Ideal.subset_span rfl⟩, fun h ↦
      (by decide : (0 : ZMod 4) ≠ 2) (congrArg Subtype.val h)⟩
  have hnontriv : Nontrivial ((isDGAlgebra_koszulScalar (2 : ZMod 4)).cohomologyGrading (-1)) :=
    zmodFourTwoCohomologyNegOneEquiv.symm.injective.nontrivial
  have hnot_qi : ¬ DGAlgHom.IsQuasiIso (koszulScalarAugmentation (2 : ZMod 4)) := by
    rw [isQuasiIso_koszulScalarAugmentation_iff_isSMulRegular]; intro hreg
    exact (by decide : (2 : ZMod 4) ≠ 0)
      (hreg (show (2 : ZMod 4) • (2 : ZMod 4) = (2 : ZMod 4) • 0 by decide))
  exact ⟨hmem, hcocycle, hnot_bnd, hnontriv_span, hnontriv, hnot_qi⟩

/-- Positive non-vacuity witness on a nontrivial ring: over `ℤ`, `koszulScalarAugmentation (2 : ℤ)`
is a quasi-isomorphism of differential graded `ℤ`-algebras. -/
theorem isQuasiIso_koszulScalarAugmentation_int_two :
    DGAlgHom.IsQuasiIso (koszulScalarAugmentation (2 : ℤ)) := by
  rw [isQuasiIso_koszulScalarAugmentation_iff_isSMulRegular]
  intro a b hab; simp only [smul_eq_mul] at hab; omega
end RegularAndObstruction

end PaperLib.KoszulTate
