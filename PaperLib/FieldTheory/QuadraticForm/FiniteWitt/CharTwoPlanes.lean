module

public import PaperLib.Algebra.CharP.ArtinSchreier
public import PaperLib.GroupTheory.FiniteSimpleGroup.AschbacherSpaces
public import PaperLib.LinearAlgebra.CliffordAlgebra.ArfDickson

import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import TauCeti.LinearAlgebra.QuadraticForm.Prod
import TauCeti.LinearAlgebra.QuadraticForm.Radical

/-!
# Characteristic-Two Finite-Field Binary Planes and Double-Elliptic Collapse

This module develops finite-field characteristic-$2$ Artin–Schreier preliminaries and the theory
of standard nondegenerate binary quadratic planes (`hyperbolicPlane` and `ellipticPlane`):

1. **Finite fields of characteristic $2$ (`FiniteField`, `ExpChar`, `Aschbacher`)**: surjectivity of
   squaring `FiniteField.exists_sq_eq_of_charTwo`, exact index-`2` Artin–Schreier quotient
   `ExpChar.natCard_quotient_artinSchreierHom_charTwo`, uniqueness of the nonzero Artin–Schreier
   coset, and proof that `Aschbacher.anisotropicCoeff K` lies outside the Artin–Schreier image and
   represents its unique nonzero coset.
2. **Standard binary planes and double-elliptic collapse**: `QuadraticForm.hyperbolicPlane` and
   `QuadraticForm.ellipticPlane`, nondegeneracy of their polar bilinear forms, anisotropy of
   `ellipticPlane K (Aschbacher.anisotropicCoeff K)`, exact evaluation of
   `QuadraticForm.arfInvariant`, binary symplectic-pair classification, and the universal
   double-elliptic collapse
   `(ellipticPlane K c).prod (ellipticPlane K c) ≃ (hyperbolicPlane K).prod (hyperbolicPlane K)`.

## Main declarations

- `FiniteField.exists_sq_eq_of_charTwo`, `ExpChar.artinSchreierHom_charTwo_apply`,
  `ExpChar.natCard_quotient_artinSchreierHom_charTwo`,
  `ExpChar.eq_of_ne_zero_of_ne_zero_artinSchreier`, `Aschbacher.anisotropicCoeff_spec`,
  `Aschbacher.anisotropicCoeff_notMem_artinSchreier`, `Aschbacher.mk_anisotropicCoeff_ne_zero`,
  `Aschbacher.mk_eq_mk_anisotropicCoeff_of_notMem`.
- `QuadraticForm.hyperbolicPlane`, `QuadraticForm.hyperbolicPlane_def`,
  `QuadraticForm.hyperbolicPlane_apply`, `QuadraticForm.ellipticPlane`,
  `QuadraticForm.ellipticPlane_def`, `QuadraticForm.ellipticPlane_apply`,
  `QuadraticForm.polarBilin_hyperbolicPlane_apply`,
  `QuadraticForm.polarBilin_hyperbolicPlane_nondegenerate`,
  `QuadraticForm.polarBilin_ellipticPlane_eq_hyperbolicPlane`,
  `QuadraticForm.polarBilin_ellipticPlane_nondegenerate`,
  `QuadraticForm.anisotropic_ellipticPlane_anisotropicCoeff`,
  `QuadraticForm.hasSymplecticPolarBasis_hyperbolicPlane`,
  `QuadraticForm.hasSymplecticPolarBasis_ellipticPlane`,
  `QuadraticForm.arfInvariant_hyperbolicPlane`, `QuadraticForm.arfInvariant_ellipticPlane`,
  `QuadraticForm.arfInvariant_ellipticPlane_anisotropicCoeff_ne_zero`,
  `QuadraticForm.isometryEquiv_hyperbolicPlane_or_ellipticPlane_of_polar_eq_one`,
  `QuadraticForm.ellipticProdEquivHyperbolicProd`,
  `QuadraticForm.ellipticProdEquivHyperbolicProd_apply`,
  `QuadraticForm.ellipticProdEquivHyperbolicProd_symm_apply`,
  `QuadraticForm.equivalent_ellipticPlane_prod`.
-/

public section

/-! ### 1. Finite fields of characteristic 2 and Artin–Schreier quotient -/

namespace FiniteField

/-- Over a finite field `K` of characteristic `2`, every element is a square. -/
theorem exists_sq_eq_of_charTwo {K : Type*} [Field K] [Finite K] [CharP K 2] (a : K) :
    ∃ x : K, x ^ 2 = a :=
  (Finite.injective_iff_surjective.mp (CharTwo.sq_injective (R := K))) a

end FiniteField

namespace ExpChar

/-- In characteristic `2`, `artinSchreierHom R 2 x = x ^ 2 + x`. -/
theorem artinSchreierHom_charTwo_apply {R : Type*} [CommRing R] [CharP R 2] (x : R) :
    artinSchreierHom R 2 x = x ^ 2 + x := by
  rw [artinSchreierHom_apply, CharTwo.sub_eq_add]

/-- Over a finite field `K` of characteristic `2`, the Artin–Schreier quotient
`K ⧸ (artinSchreierHom K 2).range` has cardinality `2`. -/
theorem natCard_quotient_artinSchreierHom_charTwo (K : Type*) [Field K] [Finite K]
    [CharP K 2] :
    Nat.card (K ⧸ (artinSchreierHom K 2).range) = 2 := by
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, _, hcard⟩ := FiniteField.card (K := K) 2
  have hrange := natCard_range_artinSchreierHom (K := K) 2 (n := n) hcard
  have hmul : Nat.card (K ⧸ (artinSchreierHom K 2).range) *
      Nat.card (artinSchreierHom K 2).range = 2 ^ (n : ℕ) := by
    have hi := AddSubgroup.index_mul_card (artinSchreierHom K 2).range
    rwa [AddSubgroup.index, Nat.card_eq_fintype_card (α := K), hcard] at hi
  rw [hrange] at hmul
  have hn1 : 1 ≤ (n : ℕ) := n.prop
  have hpow : 2 * 2 ^ ((n : ℕ) - 1) = 2 ^ (n : ℕ) := by
    conv_rhs => rw [← Nat.sub_add_cancel hn1, pow_succ']
  exact Nat.eq_of_mul_eq_mul_right (pow_pos (by decide) _) (hmul.trans hpow.symm)

/-- Over a finite field `K` of characteristic `2`, all nonzero classes in
`K ⧸ (artinSchreierHom K 2).range` coincide. -/
theorem eq_of_ne_zero_of_ne_zero_artinSchreier {K : Type*} [Field K] [Finite K] [CharP K 2]
    {x y : K ⧸ (artinSchreierHom K 2).range} (hx : x ≠ 0) (hy : y ≠ 0) : x = y := by
  classical
  by_contra hxy
  let _ : Fintype (K ⧸ (artinSchreierHom K 2).range) := Fintype.ofFinite _
  have hcard3 : ({0, x, y} : Finset (K ⧸ (artinSchreierHom K 2).range)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using hxy
    · simp [hx.symm, hy.symm]
  have hle : ({0, x, y} : Finset (K ⧸ (artinSchreierHom K 2).range)).card ≤
      Nat.card (K ⧸ (artinSchreierHom K 2).range) := by
    rw [Nat.card_eq_fintype_card]
    exact Finset.card_le_univ _
  rw [natCard_quotient_artinSchreierHom_charTwo, hcard3] at hle
  omega

end ExpChar

namespace Aschbacher

/-- The canonical Artin–Schreier coefficient `anisotropicCoeff K` satisfies
`t ^ 2 - t + anisotropicCoeff K ≠ 0` for all `t : K`. -/
theorem anisotropicCoeff_spec (K : Type*) [Field K] [Finite K] (t : K) :
    t ^ 2 - t + anisotropicCoeff K ≠ 0 :=
  (exists_anisotropic_artin_schreier K).choose_spec t

/-- Over a finite field `K` of characteristic `2`, `anisotropicCoeff K` lies outside the range of
`ExpChar.artinSchreierHom K 2`. -/
theorem anisotropicCoeff_notMem_artinSchreier (K : Type*) [Field K] [Finite K] [CharP K 2] :
    anisotropicCoeff K ∉ (ExpChar.artinSchreierHom K 2).range := by
  rintro ⟨t, ht⟩
  rw [ExpChar.artinSchreierHom_apply] at ht
  exact anisotropicCoeff_spec K t (by rw [← ht, CharTwo.add_self_eq_zero])

/-- Over a finite field `K` of characteristic `2`, the Artin–Schreier coset of
`anisotropicCoeff K` is nonzero. -/
theorem mk_anisotropicCoeff_ne_zero (K : Type*) [Field K] [Finite K] [CharP K 2] :
    QuotientAddGroup.mk' (ExpChar.artinSchreierHom K 2).range (anisotropicCoeff K) ≠ 0 := by
  rw [QuotientAddGroup.mk'_apply, ne_eq, QuotientAddGroup.eq_zero_iff]
  exact anisotropicCoeff_notMem_artinSchreier K

/-- Over a finite field `K` of characteristic `2`, every element outside
`(ExpChar.artinSchreierHom K 2).range` equals `anisotropicCoeff K` in the Artin–Schreier
quotient. -/
theorem mk_eq_mk_anisotropicCoeff_of_notMem {K : Type*} [Field K] [Finite K] [CharP K 2]
    {a : K} (ha : a ∉ (ExpChar.artinSchreierHom K 2).range) :
    QuotientAddGroup.mk' (ExpChar.artinSchreierHom K 2).range a =
      QuotientAddGroup.mk' (ExpChar.artinSchreierHom K 2).range (anisotropicCoeff K) :=
  ExpChar.eq_of_ne_zero_of_ne_zero_artinSchreier
    (by rwa [QuotientAddGroup.mk'_apply, ne_eq, QuotientAddGroup.eq_zero_iff])
    (mk_anisotropicCoeff_ne_zero K)

end Aschbacher

/-! ### 2. Standard binary planes and double-elliptic collapse -/

open QuadraticMap TauCeti.QuadraticMap

namespace QuadraticForm

section BinaryPlanes

/-- The standard hyperbolic plane `Q(x) = x 0 * x 1` on `Fin 2 → K`. -/
def hyperbolicPlane (K : Type*) [CommRing K] : QuadraticForm K (Fin 2 → K) :=
  Aschbacher.hyperbolicQuadraticForm 2 K

/-- Defining formula for `QuadraticForm.hyperbolicPlane`. -/
theorem hyperbolicPlane_def (K : Type*) [CommRing K] :
    hyperbolicPlane K = Aschbacher.hyperbolicQuadraticForm 2 K :=
  hyperbolicPlane.eq_def K

/-- Evaluation formula for `QuadraticForm.hyperbolicPlane`: `hyperbolicPlane K x = x 0 * x 1`. -/
@[simp, grind =]
theorem hyperbolicPlane_apply {K : Type*} [CommRing K] (x : Fin 2 → K) :
    hyperbolicPlane K x = x 0 * x 1 := by
  rw [hyperbolicPlane_def]
  change (∑ i : Fin (2 / 2), QuadraticMap.linMulLin
    (LinearMap.proj (R := K) (φ := fun _ : Fin 2 ↦ K) (⟨2 * i.val, by omega⟩ : Fin 2))
    (LinearMap.proj (R := K) (φ := fun _ : Fin 2 ↦ K)
      (⟨2 * i.val + 1, by omega⟩ : Fin 2))) x = x 0 * x 1
  simp

/-- The standard binary Artin–Schreier norm form `Q(x) = x 0 ^ 2 + x 0 * x 1 + c * x 1 ^ 2`
on `Fin 2 → K`. -/
def ellipticPlane (K : Type*) [CommRing K] (c : K) : QuadraticForm K (Fin 2 → K) :=
  QuadraticMap.sq.comp (LinearMap.proj (R := K) (0 : Fin 2)) +
    QuadraticMap.linMulLin
      (LinearMap.proj (R := K) (0 : Fin 2))
      (LinearMap.proj (R := K) (1 : Fin 2)) +
    c • QuadraticMap.sq.comp (LinearMap.proj (R := K) (1 : Fin 2))

/-- Defining formula for `QuadraticForm.ellipticPlane`. -/
theorem ellipticPlane_def (K : Type*) [CommRing K] (c : K) :
    ellipticPlane K c =
      QuadraticMap.sq.comp (LinearMap.proj (R := K) (0 : Fin 2)) +
        QuadraticMap.linMulLin
          (LinearMap.proj (R := K) (0 : Fin 2))
          (LinearMap.proj (R := K) (1 : Fin 2)) +
        c • QuadraticMap.sq.comp (LinearMap.proj (R := K) (1 : Fin 2)) :=
  ellipticPlane.eq_def K c

/-- Evaluation formula for `QuadraticForm.ellipticPlane`. -/
@[simp, grind =]
theorem ellipticPlane_apply {K : Type*} [CommRing K] (c : K) (x : Fin 2 → K) :
    ellipticPlane K c x = x 0 ^ 2 + x 0 * x 1 + c * x 1 ^ 2 := by
  rw [ellipticPlane_def]
  simp [_root_.sq]

/-- Polar bilinear evaluation of `hyperbolicPlane K`. -/
@[grind =]
theorem polarBilin_hyperbolicPlane_apply {K : Type*} [CommRing K] (x y : Fin 2 → K) :
    (hyperbolicPlane K).polarBilin x y = x 0 * y 1 + x 1 * y 0 := by
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
  simp only [Pi.add_apply, hyperbolicPlane_apply]
  ring

/-- `hyperbolicPlane K` has nondegenerate polar bilinear form over any commutative ring `K`. -/
theorem polarBilin_hyperbolicPlane_nondegenerate (K : Type*) [CommRing K] :
    (hyperbolicPlane K).polarBilin.Nondegenerate := by
  refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
    (QuadraticMap.isSymm_polarBilin (hyperbolicPlane K)).isRefl).mpr fun x hx ↦ ?_
  have h0 := hx ![0, 1]
  have h1 := hx ![1, 0]
  simp only [polarBilin_hyperbolicPlane_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero, zero_add] at h0 h1
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- In characteristic `2`, `(ellipticPlane K c).polarBilin` coincides with
`(hyperbolicPlane K).polarBilin`. -/
@[simp]
theorem polarBilin_ellipticPlane_eq_hyperbolicPlane {K : Type*} [CommRing K] [CharP K 2]
    (c : K) : (ellipticPlane K c).polarBilin = (hyperbolicPlane K).polarBilin := by
  refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
    polarBilin_hyperbolicPlane_apply]
  simp only [Pi.add_apply, ellipticPlane_apply, CharTwo.add_sq]
  calc
    x 0 ^ 2 + y 0 ^ 2 + (x 0 + y 0) * (x 1 + y 1) + c * (x 1 ^ 2 + y 1 ^ 2) -
        (x 0 ^ 2 + x 0 * x 1 + c * x 1 ^ 2) - (y 0 ^ 2 + y 0 * y 1 + c * y 1 ^ 2)
        = x 0 * y 1 + x 1 * y 0 := by ring

/-- In characteristic `2`, `ellipticPlane K c` has nondegenerate polar bilinear form. -/
theorem polarBilin_ellipticPlane_nondegenerate {K : Type*} [CommRing K] [CharP K 2] (c : K) :
    (ellipticPlane K c).polarBilin.Nondegenerate := by
  rw [polarBilin_ellipticPlane_eq_hyperbolicPlane]
  exact polarBilin_hyperbolicPlane_nondegenerate K

/-- Over any finite field `K`, `ellipticPlane K (Aschbacher.anisotropicCoeff K)` is
anisotropic. -/
theorem anisotropic_ellipticPlane_anisotropicCoeff (K : Type*) [Field K] [Finite K] :
    (ellipticPlane K (Aschbacher.anisotropicCoeff K)).Anisotropic := by
  intro x hx
  rw [ellipticPlane_apply] at hx
  by_cases hx1 : x 1 = 0
  · have hx0 : x 0 = 0 := by
      rw [hx1, mul_zero, zero_pow two_ne_zero, mul_zero, add_zero, add_zero, sq_eq_zero_iff] at hx
      exact hx
    ext i; fin_cases i <;> assumption
  · exfalso
    apply Aschbacher.anisotropicCoeff_spec K (-(x 0 / x 1))
    apply mul_left_injective₀ (pow_ne_zero 2 hx1)
    dsimp only
    rw [zero_mul]
    calc
      ((-(x 0 / x 1)) ^ 2 - (-(x 0 / x 1)) + Aschbacher.anisotropicCoeff K) * x 1 ^ 2
          = x 0 ^ 2 + x 0 * x 1 + Aschbacher.anisotropicCoeff K * x 1 ^ 2 := by
            field_simp [hx1]; ring
      _ = 0 := hx

private noncomputable def fin2SymplecticBasis (K : Type*) [CommRing K] :
    Module.Basis (Fin 1 ⊕ Fin 1) K (Fin 2 → K) :=
  (Pi.basisFun K (Fin 2)).reindex
    { toFun := fun i ↦ if i = 0 then .inl 0 else .inr 0
      invFun := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun s ↦ by rcases s with i | i <;> fin_cases i <;> rfl }

private lemma fin2SymplecticBasis_inl_zero (K : Type*) [CommRing K] :
    fin2SymplecticBasis K (.inl 0) = ![1, 0] := by
  ext k; fin_cases k <;> simp [fin2SymplecticBasis]

private lemma fin2SymplecticBasis_inr_zero (K : Type*) [CommRing K] :
    fin2SymplecticBasis K (.inr 0) = ![0, 1] := by
  ext k; fin_cases k <;> simp [fin2SymplecticBasis]

private lemma isSymplecticPolarFrame_hyperbolicPlane (K : Type*) [CommRing K] :
    (hyperbolicPlane K).IsSymplecticPolarFrame
      (fun i ↦ fin2SymplecticBasis K (.inl i))
      (fun i ↦ fin2SymplecticBasis K (.inr i)) := by
  refine ⟨fun i j ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i; fin_cases j
    change QuadraticMap.polar (⇑(hyperbolicPlane K))
      (fin2SymplecticBasis K (.inl 0)) (fin2SymplecticBasis K (.inr 0)) = 1
    rw [fin2SymplecticBasis_inl_zero, fin2SymplecticBasis_inr_zero]
    simpa [QuadraticMap.polarBilin_apply_apply] using
      polarBilin_hyperbolicPlane_apply (K := K) ![1, 0] ![0, 1]
  · fin_cases i; fin_cases j; exact absurd rfl hij
  · fin_cases i; fin_cases j; exact absurd rfl hij

/-- `hyperbolicPlane K` admits a symplectic polar basis over any commutative ring `K`. -/
theorem hasSymplecticPolarBasis_hyperbolicPlane (K : Type*) [CommRing K] :
    (hyperbolicPlane K).HasSymplecticPolarBasis :=
  ⟨1, fin2SymplecticBasis K, isSymplecticPolarFrame_hyperbolicPlane K⟩

/-- In characteristic `2`, `ellipticPlane K c` admits a symplectic polar basis. -/
theorem hasSymplecticPolarBasis_ellipticPlane {K : Type*} [CommRing K] [CharP K 2] (c : K) :
    (ellipticPlane K c).HasSymplecticPolarBasis := by
  refine ⟨1, fin2SymplecticBasis K, ?_⟩
  have hb := isSymplecticPolarFrame_hyperbolicPlane K
  have hpol : ∀ x y, QuadraticMap.polar (ellipticPlane K c) x y =
      QuadraticMap.polar (hyperbolicPlane K) x y := fun x y ↦ by
    simpa only [QuadraticMap.polarBilin_apply_apply] using
      LinearMap.congr_fun
        (LinearMap.congr_fun (polarBilin_ellipticPlane_eq_hyperbolicPlane c) x) y
  simp_rw [isSymplecticPolarFrame_iff, hpol] at hb ⊢
  exact hb

/-- Over a characteristic-`2` integral domain, `hyperbolicPlane K` has Arf invariant `0`. -/
@[simp]
theorem arfInvariant_hyperbolicPlane {K : Type*} [CommRing K] [IsDomain K] [CharP K 2]
    (h : (hyperbolicPlane K).HasSymplecticPolarBasis) :
    (hyperbolicPlane K).arfInvariant h = 0 := by
  rw [arfInvariant_eq_mk h (fin2SymplecticBasis K) (isSymplecticPolarFrame_hyperbolicPlane K),
    CliffordAlgebra.arfScalar_one, fin2SymplecticBasis_inl_zero]
  simp

/-- Over a characteristic-`2` integral domain, `ellipticPlane K c` has Arf invariant `mk' c`. -/
@[simp]
theorem arfInvariant_ellipticPlane {K : Type*} [CommRing K] [IsDomain K] [CharP K 2] (c : K)
    (h : (ellipticPlane K c).HasSymplecticPolarBasis) :
    (ellipticPlane K c).arfInvariant h =
      QuotientAddGroup.mk' (ExpChar.artinSchreierHom K 2).range c := by
  have hfr : (ellipticPlane K c).IsSymplecticPolarFrame
      (fun i ↦ fin2SymplecticBasis K (.inl i))
      (fun i ↦ fin2SymplecticBasis K (.inr i)) := by
    have hb := isSymplecticPolarFrame_hyperbolicPlane K
    have hpol : ∀ x y, QuadraticMap.polar (ellipticPlane K c) x y =
        QuadraticMap.polar (hyperbolicPlane K) x y := fun x y ↦ by
      simpa only [QuadraticMap.polarBilin_apply_apply] using
        LinearMap.congr_fun
          (LinearMap.congr_fun (polarBilin_ellipticPlane_eq_hyperbolicPlane c) x) y
    simp_rw [isSymplecticPolarFrame_iff, hpol] at hb ⊢
    exact hb
  rw [arfInvariant_eq_mk h (fin2SymplecticBasis K) hfr, CliffordAlgebra.arfScalar_one,
    fin2SymplecticBasis_inl_zero, fin2SymplecticBasis_inr_zero]
  simp [ellipticPlane_apply]

/-- Over a finite field `K` of characteristic `2`,
`ellipticPlane K (Aschbacher.anisotropicCoeff K)` has nonzero Arf invariant. -/
theorem arfInvariant_ellipticPlane_anisotropicCoeff_ne_zero
    {K : Type*} [Field K] [Finite K] [CharP K 2]
    (h : (ellipticPlane K (Aschbacher.anisotropicCoeff K)).HasSymplecticPolarBasis) :
    (ellipticPlane K (Aschbacher.anisotropicCoeff K)).arfInvariant h ≠ 0 := by
  rw [arfInvariant_ellipticPlane]
  exact Aschbacher.mk_anisotropicCoeff_ne_zero K

private lemma polar_self_charTwo {K V : Type*} [CommRing K] [CharP K 2]
    [AddCommGroup V] [Module K V] (Q : QuadraticForm K V) (x : V) :
    QuadraticMap.polar Q x x = 0 := by
  rw [QuadraticMap.polar_self, nsmul_eq_mul, Nat.cast_ofNat, CharTwo.two_eq_zero, zero_mul]

private lemma isAlt_polarBilin_charTwo {K V : Type*} [CommRing K] [CharP K 2]
    [AddCommGroup V] [Module K V] (Q : QuadraticForm K V) :
    Q.polarBilin.IsAlt := fun x ↦ by
  rw [QuadraticMap.polarBilin_apply_apply]
  exact polar_self_charTwo Q x

private noncomputable def isometryEquivOfSymplecticPair
    {K : Type*} [Field K] [CharP K 2] {V : Type*} [AddCommGroup V] [Module K V]
    (hdim : Module.finrank K V = 2)
    {Q : QuadraticForm K V} {e f : V} (hpol : QuadraticMap.polar Q e f = 1)
    (Q0 : QuadraticForm K (Fin 2 → K))
    (hQ0 : ∀ x : Fin 2 → K, Q (x 0 • e + x 1 • f) = Q0 x) :
    Q.IsometryEquiv Q0 := by
  have hlin : LinearIndependent K ![e, f] :=
    LinearMap.BilinForm.IsAlt.linearIndependent_pair_of_apply_eq_one
      (isAlt_polarBilin_charTwo Q) (by simpa [QuadraticMap.polar_comm] using hpol)
  have hcard : Fintype.card (Fin 2) = Module.finrank K V := by rw [Fintype.card_fin, hdim]
  let b : Module.Basis (Fin 2) K V := basisOfLinearIndependentOfCardEqFinrank hlin hcard
  exact
    { toLinearEquiv := b.equivFun
      map_app' := fun v ↦ by
        have hv : v = b.equivFun v 0 • e + b.equivFun v 1 • f := by
          have hb0 : b 0 = e := by simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
          have hb1 : b 1 = f := by simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
          have hs := (b.sum_repr v).symm
          rw [Fin.sum_univ_two, hb0, hb1] at hs
          exact hs
        conv_rhs => rw [hv]
        exact (hQ0 (b.equivFun v)).symm }

private lemma eval_smul_pair_charTwo
    {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} {e f : V} (hpol : QuadraticMap.polar Q e f = 1) (x : Fin 2 → K) :
    Q (x 0 • e + x 1 • f) = x 0 ^ 2 * Q e + x 0 * x 1 + x 1 ^ 2 * Q f := by
  rw [QuadraticMap.map_add ⇑Q, Q.map_smul, Q.map_smul, QuadraticMap.polar_smul_left,
    QuadraticMap.polar_smul_right, hpol]
  simp only [smul_eq_mul, mul_one]
  ring

private lemma isometryEquiv_hyperbolicPlane_of_isotropic_pair
    {K : Type*} [Field K] [CharP K 2] {V : Type*} [AddCommGroup V] [Module K V]
    (hdim : Module.finrank K V = 2)
    {Q : QuadraticForm K V} {e f : V} (hpol : QuadraticMap.polar Q e f = 1)
    (he : Q e = 0) (hf : Q f = 0) :
    Nonempty (Q.IsometryEquiv (hyperbolicPlane K)) :=
  ⟨isometryEquivOfSymplecticPair hdim hpol (hyperbolicPlane K) fun x ↦ by
    rw [eval_smul_pair_charTwo hpol, he, hf, hyperbolicPlane_apply]; ring⟩

private lemma isometryEquiv_ellipticPlane_of_norm_pair
    {K : Type*} [Field K] [CharP K 2] {V : Type*} [AddCommGroup V] [Module K V]
    (hdim : Module.finrank K V = 2)
    {Q : QuadraticForm K V} {e f : V} (hpol : QuadraticMap.polar Q e f = 1)
    (c : K) (he : Q e = 1) (hf : Q f = c) :
    Nonempty (Q.IsometryEquiv (ellipticPlane K c)) :=
  ⟨isometryEquivOfSymplecticPair hdim hpol (ellipticPlane K c) fun x ↦ by
    rw [eval_smul_pair_charTwo hpol, he, hf, ellipticPlane_apply]; ring⟩

/-- Every `2`-dimensional quadratic space over a finite field `K` of characteristic `2` carrying a
symplectic pair `e, f` with `polar Q e f = 1` is isometric to `hyperbolicPlane K` if
`Q e * Q f ∈ (ExpChar.artinSchreierHom K 2).range`, and to
`ellipticPlane K (Aschbacher.anisotropicCoeff K)` otherwise. -/
theorem isometryEquiv_hyperbolicPlane_or_ellipticPlane_of_polar_eq_one
    {K V : Type*} [Field K] [Finite K] [CharP K 2] [AddCommGroup V] [Module K V]
    (hdim : Module.finrank K V = 2)
    {Q : QuadraticForm K V} {e f : V} (hpol : QuadraticMap.polar Q e f = 1) :
    (Q e * Q f ∈ (ExpChar.artinSchreierHom K 2).range ∧
        Nonempty (Q.IsometryEquiv (hyperbolicPlane K))) ∨
      (Q e * Q f ∉ (ExpChar.artinSchreierHom K 2).range ∧
        Nonempty (Q.IsometryEquiv (ellipticPlane K (Aschbacher.anisotropicCoeff K)))) := by
  by_cases hQe : Q e = 0
  · refine Or.inl ⟨by simp [hQe], ?_⟩
    let f' := Q f • e + f
    have hpol' : QuadraticMap.polar Q e f' = 1 := by
      rw [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right, polar_self_charTwo,
        smul_eq_mul, mul_zero, zero_add, hpol]
    have hQf' : Q f' = 0 := by
      rw [QuadraticMap.map_add ⇑Q, Q.map_smul, hQe, smul_zero, zero_add,
        QuadraticMap.polar_smul_left, hpol, smul_eq_mul, mul_one, CharTwo.add_self_eq_zero]
    exact isometryEquiv_hyperbolicPlane_of_isotropic_pair hdim hpol' hQe hQf'
  · obtain ⟨r, hr⟩ := FiniteField.exists_sq_eq_of_charTwo (Q e)⁻¹
    have hr_ne : r ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow two_ne_zero] at hr
      exact inv_ne_zero hQe hr.symm
    let e₁ := r • e
    let f₁ := r⁻¹ • f
    have hpol₁ : QuadraticMap.polar Q e₁ f₁ = 1 := by
      rw [QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, hpol, smul_eq_mul,
        smul_eq_mul, mul_one, mul_inv_cancel₀ hr_ne]
    have hQe₁ : Q e₁ = 1 := by
      rw [Q.map_smul, smul_eq_mul, ← _root_.sq, hr, inv_mul_cancel₀ hQe]
    have hQf₁ : Q f₁ = Q e * Q f := by
      rw [Q.map_smul, smul_eq_mul, ← _root_.sq, inv_pow, hr, inv_inv]
    by_cases hmem : Q e * Q f ∈ (ExpChar.artinSchreierHom K 2).range
    · refine Or.inl ⟨hmem, ?_⟩
      obtain ⟨t, ht⟩ := hmem
      rw [ExpChar.artinSchreierHom_charTwo_apply] at ht
      let e₂ := t • e₁ + f₁
      have hQe₂ : Q e₂ = 0 := by
        rw [QuadraticMap.map_add ⇑Q, Q.map_smul, hQe₁, smul_eq_mul, mul_one, hQf₁,
          QuadraticMap.polar_smul_left, hpol₁, smul_eq_mul, mul_one, ← _root_.sq, ← ht,
          ← add_assoc (t ^ 2) (t ^ 2) t, CharTwo.add_self_eq_zero, zero_add,
          CharTwo.add_self_eq_zero]
      have hpol_21 : QuadraticMap.polar Q e₂ e₁ = 1 := by
        rw [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left, polar_self_charTwo,
          smul_eq_mul, mul_zero, zero_add, QuadraticMap.polar_comm, hpol₁]
      let f₂ := e₂ + e₁
      have hQf₂ : Q f₂ = 0 := by
        rw [QuadraticMap.map_add ⇑Q, hQe₂, hQe₁, hpol_21, zero_add, CharTwo.add_self_eq_zero]
      have hpol₂ : QuadraticMap.polar Q e₂ f₂ = 1 := by
        rw [QuadraticMap.polar_add_right, polar_self_charTwo, zero_add, hpol_21]
      exact isometryEquiv_hyperbolicPlane_of_isotropic_pair hdim hpol₂ hQe₂ hQf₂
    · refine Or.inr ⟨hmem, ?_⟩
      set c := Aschbacher.anisotropicCoeff K
      have hqeq := Aschbacher.mk_eq_mk_anisotropicCoeff_of_notMem hmem
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq] at hqeq
      obtain ⟨t, ht⟩ := hqeq
      rw [ExpChar.artinSchreierHom_charTwo_apply, neg_add_eq_sub, CharTwo.sub_eq_add] at ht
      let f₂ := t • e₁ + f₁
      have hpol₂ : QuadraticMap.polar Q e₁ f₂ = 1 := by
        rw [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right, polar_self_charTwo,
          smul_eq_mul, mul_zero, zero_add, hpol₁]
      have hQf₂ : Q f₂ = c := by
        rw [QuadraticMap.map_add ⇑Q, Q.map_smul, hQe₁, smul_eq_mul, mul_one, hQf₁,
          QuadraticMap.polar_smul_left, hpol₁, smul_eq_mul, mul_one, ← _root_.sq]
        calc
          t ^ 2 + Q e * Q f + t = (t ^ 2 + t) + Q e * Q f := by ring
          _ = (c + Q e * Q f) + Q e * Q f := by rw [ht]
          _ = c := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      exact isometryEquiv_ellipticPlane_of_norm_pair hdim hpol₂ c hQe₁ hQf₂

/-- Explicit orthogonal double-elliptic collapse
`(ellipticPlane K c).prod (ellipticPlane K c) ≃ (hyperbolicPlane K).prod (hyperbolicPlane K)`
over any commutative ring `K` of characteristic `2`. -/
def ellipticProdEquivHyperbolicProd (K : Type*) [CommRing K] [CharP K 2] (c : K) :
    ((ellipticPlane K c).prod (ellipticPlane K c)).IsometryEquiv
      ((hyperbolicPlane K).prod (hyperbolicPlane K)) where
  toFun x :=
    (![x.1 0 + c * (x.1 1 + x.2 1), x.1 1 + x.2 1],
     ![x.1 0 + x.2 0 + x.2 1, x.1 0 + x.2 0])
  invFun y :=
    (![y.1 0 + c * y.1 1, y.1 1 + y.2 0 + y.2 1],
     ![y.1 0 + c * y.1 1 + y.2 1, y.2 0 + y.2 1])
  map_add' x y := by
    ext i <;> fin_cases i <;> simp [Pi.add_apply] <;> ring
  map_smul' r x := by
    ext i <;> fin_cases i <;> simp [Pi.smul_apply] <;> ring
  left_inv x := by
    ext i <;> fin_cases i
    · simp [CharTwo.add_self_eq_zero, add_assoc, add_left_comm, add_comm]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have h : ∀ u v w : K, u + w + (v + w) + (v + u) = 0 := fun u v w ↦ by
        calc
          u + w + (v + w) + (v + u) = (u + u) + (v + v) + (w + w) := by ring
          _ = 0 := by simp [CharTwo.add_self_eq_zero]
      calc
        x.1 1 + x.2 1 + (x.1 0 + x.2 0 + x.2 1) + (x.1 0 + x.2 0)
            = x.1 1 + (x.1 0 + x.2 1 + (x.2 0 + x.2 1) + (x.2 0 + x.1 0)) := by ring
        _ = x.1 1 + 0 := by rw [h]
        _ = x.1 1 := add_zero _
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      calc
        x.1 0 + c * (x.1 1 + x.2 1) + c * (x.1 1 + x.2 1) + (x.1 0 + x.2 0)
            = (x.1 0 + x.1 0) + (c * (x.1 1 + x.2 1) + c * (x.1 1 + x.2 1)) + x.2 0 := by ring
        _ = x.2 0 := by simp [CharTwo.add_self_eq_zero]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      calc
        x.1 0 + x.2 0 + x.2 1 + (x.1 0 + x.2 0)
            = (x.1 0 + x.1 0) + (x.2 0 + x.2 0) + x.2 1 := by ring
        _ = x.2 1 := by simp [CharTwo.add_self_eq_zero]
  right_inv y := by
    ext i <;> fin_cases i
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have h1 : y.1 1 + y.2 0 + y.2 1 + (y.2 0 + y.2 1) = y.1 1 := by
        calc
          y.1 1 + y.2 0 + y.2 1 + (y.2 0 + y.2 1)
              = y.1 1 + (y.2 0 + y.2 0) + (y.2 1 + y.2 1) := by ring
          _ = y.1 1 := by simp [CharTwo.add_self_eq_zero]
      rw [h1]
      calc
        y.1 0 + c * y.1 1 + c * y.1 1 = y.1 0 + (c * y.1 1 + c * y.1 1) := by ring
        _ = y.1 0 := by simp [CharTwo.add_self_eq_zero]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      calc
        y.1 1 + y.2 0 + y.2 1 + (y.2 0 + y.2 1)
            = y.1 1 + (y.2 0 + y.2 0) + (y.2 1 + y.2 1) := by ring
        _ = y.1 1 := by simp [CharTwo.add_self_eq_zero]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      calc
        y.1 0 + c * y.1 1 + (y.1 0 + c * y.1 1 + y.2 1) + (y.2 0 + y.2 1)
            = (y.1 0 + y.1 0) + (c * y.1 1 + c * y.1 1) + (y.2 1 + y.2 1) + y.2 0 := by ring
        _ = y.2 0 := by simp [CharTwo.add_self_eq_zero]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      calc
        y.1 0 + c * y.1 1 + (y.1 0 + c * y.1 1 + y.2 1)
            = (y.1 0 + y.1 0) + (c * y.1 1 + c * y.1 1) + y.2 1 := by ring
        _ = y.2 1 := by simp [CharTwo.add_self_eq_zero]
  map_app' x := by
    simp only [QuadraticMap.prod_apply, hyperbolicPlane_apply, ellipticPlane_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hdiff :
        (x.1 0 + c * (x.1 1 + x.2 1)) * (x.1 1 + x.2 1) +
            (x.1 0 + x.2 0 + x.2 1) * (x.1 0 + x.2 0) =
          (x.1 0 ^ 2 + x.1 0 * x.1 1 + c * x.1 1 ^ 2) +
            (x.2 0 ^ 2 + x.2 0 * x.2 1 + c * x.2 1 ^ 2) +
            (2 * (c * (x.1 1 * x.2 1)) + 2 * (x.1 0 * x.2 0) + 2 * (x.1 0 * x.2 1)) := by ring
    simp only [hdiff, CharTwo.two_eq_zero, zero_mul, add_zero]

/-- Forward evaluation formula for `ellipticProdEquivHyperbolicProd`. -/
@[simp, grind =]
theorem ellipticProdEquivHyperbolicProd_apply {K : Type*} [CommRing K] [CharP K 2] (c : K)
    (x : (Fin 2 → K) × (Fin 2 → K)) :
    ellipticProdEquivHyperbolicProd K c x =
      (![x.1 0 + c * (x.1 1 + x.2 1), x.1 1 + x.2 1],
       ![x.1 0 + x.2 0 + x.2 1, x.1 0 + x.2 0]) := by
  rw [ellipticProdEquivHyperbolicProd.eq_def]
  rfl

/-- Inverse evaluation formula for `ellipticProdEquivHyperbolicProd`. -/
@[simp, grind =]
theorem ellipticProdEquivHyperbolicProd_symm_apply {K : Type*} [CommRing K] [CharP K 2] (c : K)
    (y : (Fin 2 → K) × (Fin 2 → K)) :
    (ellipticProdEquivHyperbolicProd K c).symm y =
      (![y.1 0 + c * y.1 1, y.1 1 + y.2 0 + y.2 1],
       ![y.1 0 + c * y.1 1 + y.2 1, y.2 0 + y.2 1]) := by
  rw [ellipticProdEquivHyperbolicProd.eq_def]
  rfl

/-- Equivalence statement for the characteristic-`2` double-elliptic collapse. -/
theorem equivalent_ellipticPlane_prod (K : Type*) [CommRing K] [CharP K 2] (c : K) :
    ((ellipticPlane K c).prod (ellipticPlane K c)).Equivalent
      ((hyperbolicPlane K).prod (hyperbolicPlane K)) :=
  ⟨ellipticProdEquivHyperbolicProd K c⟩

end BinaryPlanes

end QuadraticForm
