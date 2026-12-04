/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Symplectic Panchishkin Filtrations, Upper-Block Cocycles, and Self-Dual Bloch–Kato Selmer Groups

Develops the algebraic and cohomological theory of ordinary four-step symplectic Panchishkin
filtrations, Urban's rescaled symplectic lattices and off-diagonal upper-block `1`-cocycle
extraction, and self-dual Greenberg–Bloch–Kato local conditions on top of
`TauCeti.ContCohomology.SelmerStructure`, proved unconditionally under standard Lean axioms:

1. **Panchishkin filtrations (`SymplecticPanchishkinFiltration`, `IsSelfDualPanchishkin`)**:
   induced nondegenerate pairings `middleSubquotientPairing` on `F₃ / F₁` and `outerStepPairing`
   on `F₁ × (V / F₃)`, and the free rank-four model `stdPanchishkinFiltration4` on `Fin 4 → R`.
2. **Urban's lattice rescaling and upper-block `1`-cocycles**: `urban_symplectic_exponent_balance`
   (`a₀ + a₃ = a₁ + a₂`), `rescaled_lattice_preserves_omega4`, `upperSymplecticMat4_mul_cocycle`,
   `upperSymplecticMat4_preserves_omega4_iff`, `bellaiche_chenevier_diagonal_symmetry_iff`,
   `siegelUnipotentEquivFin3`, `unitriangularMat4_conj`, and cohomology injection
   `extractPanchishkinCocycle_eq_iff_coboundary`.
3. **Self-dual Greenberg–Bloch–Kato Selmer groups**: `LocalTatePairing`, `dualSelmerStructure`,
   `dualSelmerStructure_selmerGroup_eq`, `selmerMap`, `selmerMap_comp`, `selmerMap_ker_eq_range`,
   and `ribet_urban_cocycle_mem_greenbergSymplecticSelmer`.
4. **Sharpness on `Multiplicative ℤ`**: `symplecticZBlock_mem_selmer_and_ne_zero` contrasted with
   `asymmetricZBlock_not_symplectic_and_not_mem_selmer`.

## References

* S. Bloch, K. Kato, *L-functions and Tamagawa numbers of motives*, Grothendieck Festschrift I,
  Prog. Math. 86, Birkhäuser, 1990, pp. 333–400, doi:10.1007/978-0-8176-4574-8_9.
* R. Greenberg, *Iwasawa theory for p-adic representations*, Adv. Stud. Pure Math. 17 (1989),
  97–137, MR1097613, Zbl 0734.11051.
* É. Urban, *Selmer groups and the Eisenstein–Klingen ideal*, Duke Math. J. 106 (2001), 485–525,
  doi:10.1215/S0012-7094-01-10633-9.
* É. Urban, *Sur les représentations p-adiques associées aux représentations cuspidales de
  GSp₄/ℚ*, Compos. Math. 141 (2005), 1447–1476, doi:10.1112/S0010437X05001685.
* J. Bellaïche, G. Chenevier, *Families of Galois representations and Selmer groups*, Astérisque
  324, Soc. Math. France, 2009, ISBN 978-2-85629-264-8, MR2656025, Zbl 1192.11035.
* K. Rubin, *Euler Systems*, Ann. of Math. Stud. 147, Princeton Univ. Press, 2000,
  ISBN 978-0-691-05076-8, MR1749177, Zbl 0977.11001.
-/

public section

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold.BlochKatoSelmer

open LinearMap (BilinForm)
open Matrix TauCeti.ContCohomology

/-! ### 1. Four-Step Symplectic Panchishkin Filtrations and Lagrangian Self-Duality -/

section PanchishkinFiltration

/-- A four-step symplectic Panchishkin filtration `0 ⊆ F₁ ⊆ F₂ ⊆ F₃ ⊆ V` on an `R`-module `V`
equipped with an `R`-bilinear form `ω`. -/
@[ext]
structure SymplecticPanchishkinFiltration (R V : Type*) [CommRing R] [AddCommGroup V]
    [Module R V] where
  /-- First nontrivial filtration step `F₁ ⊆ V`. -/
  F1 : Submodule R V
  /-- Middle Panchishkin Lagrangian step `F₂ ⊆ V`. -/
  F2 : Submodule R V
  /-- Co-isotropic three-quarter step `F₃ ⊆ V`. -/
  F3 : Submodule R V
  /-- Ambient `R`-bilinear pairing `ω` on `V`. -/
  ω : BilinForm R V

/-- Self-duality and Lagrangian orthogonality of a four-step symplectic Panchishkin filtration:
`ω` is alternating, `F₁ ≤ F₂ ≤ F₃`, `F₂⊥ = F₂`, `F₁⊥ = F₃`, and `F₃⊥ = F₁`. -/
@[expose]
def IsSelfDualPanchishkin {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (Φ : SymplecticPanchishkinFiltration R V) : Prop :=
  Φ.ω.IsAlt ∧ Φ.F1 ≤ Φ.F2 ∧ Φ.F2 ≤ Φ.F3 ∧
    Φ.ω.orthogonal Φ.F2 = Φ.F2 ∧ Φ.ω.orthogonal Φ.F1 = Φ.F3 ∧ Φ.ω.orthogonal Φ.F3 = Φ.F1

section AbstractPairings

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {Φ : SymplecticPanchishkinFiltration R V}

/-- In a self-dual Panchishkin filtration, `ω` vanishes identically on `F₂ × F₂` and on
`F₁ × F₃` and `F₃ × F₁`. -/
theorem IsSelfDualPanchishkin.vanishing_on_steps (hΦ : IsSelfDualPanchishkin Φ) :
    Φ.F1 ≤ Φ.F3 ∧ (∀ u ∈ Φ.F2, ∀ v ∈ Φ.F2, Φ.ω u v = 0) ∧
      (∀ u ∈ Φ.F1, ∀ v ∈ Φ.F3, Φ.ω u v = 0 ∧ Φ.ω v u = 0) := by
  rcases hΦ with ⟨halt, h12, h23, hF2, hF1, _⟩
  refine ⟨h12.trans h23, fun u hu v hv ↦ BilinForm.mem_orthogonal_iff.mp (hF2.symm ▸ hv) u hu,
    fun u hu v hv ↦ ?_⟩
  have huv : Φ.ω u v = 0 := BilinForm.mem_orthogonal_iff.mp (hF1.symm ▸ hv) u hu
  exact ⟨huv, (BilinForm.IsAlt.eq_iff halt).mp huv⟩

/-- Induced `R`-bilinear pairing on the middle subquotient `F₃ / F₁`. -/
@[expose]
def middleSubquotientPairing (hΦ : IsSelfDualPanchishkin Φ) :
    BilinForm R (Φ.F3 ⧸ Φ.F1.comap Φ.F3.subtype) :=
  let K1 : Submodule R Φ.F3 := Φ.F1.comap Φ.F3.subtype
  have hvan := hΦ.vanishing_on_steps.2.2
  K1.liftQ
    { toFun := fun x ↦ K1.liftQ (Φ.ω x ∘ₗ Φ.F3.subtype) fun y hy ↦ (hvan y hy x x.2).2
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun q ↦ Submodule.Quotient.induction_on K1 q fun y ↦ by
        change Φ.ω (x₁ + x₂ : V) y = Φ.ω x₁ y + Φ.ω x₂ y
        simp [map_add]
      map_smul' := fun r x ↦ LinearMap.ext fun q ↦ Submodule.Quotient.induction_on K1 q fun y ↦ by
        change Φ.ω (r • (x : V)) y = r • Φ.ω x y
        simp [map_smul] }
    fun x hx ↦ LinearMap.ext fun q ↦
      Submodule.Quotient.induction_on K1 q fun y ↦ (hvan x hx y y.2).1

/-- Evaluation of `middleSubquotientPairing` on quotient classes in `F₃ / F₁`. -/
@[simp]
theorem middleSubquotientPairing_mk (hΦ : IsSelfDualPanchishkin Φ) (x y : Φ.F3) :
    middleSubquotientPairing hΦ (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = Φ.ω x y :=
  rfl

/-- The induced pairing on `F₃ / F₁` is alternating. -/
theorem isAlt_middleSubquotientPairing (hΦ : IsSelfDualPanchishkin Φ) :
    (middleSubquotientPairing hΦ).IsAlt := fun q ↦
  Submodule.Quotient.induction_on _ q fun x ↦ hΦ.1.self_eq_zero x

/-- The induced pairing on `F₃ / F₁` is nondegenerate over any commutative ring `R`. -/
theorem nondegenerate_middleSubquotientPairing (hΦ : IsSelfDualPanchishkin Φ) :
    (middleSubquotientPairing hΦ).Nondegenerate := by
  refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [Submodule.Quotient.mk_eq_zero]
    have hx_orth : (x : V) ∈ Φ.ω.orthogonal Φ.F3 := BilinForm.mem_orthogonal_iff.mpr fun y hy ↦
      (BilinForm.IsAlt.eq_iff hΦ.1).mp (hq (Submodule.Quotient.mk ⟨y, hy⟩))
    exact show (x : V) ∈ Φ.F1 from hΦ.2.2.2.2.2 ▸ hx_orth
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [Submodule.Quotient.mk_eq_zero]
    have hy_orth : (y : V) ∈ Φ.ω.orthogonal Φ.F3 := BilinForm.mem_orthogonal_iff.mpr fun x hx ↦
      hq (Submodule.Quotient.mk ⟨x, hx⟩)
    exact show (y : V) ∈ Φ.F1 from hΦ.2.2.2.2.2 ▸ hy_orth

/-- Induced outer `R`-bilinear pairing `F₁ × (V / F₃) → R`. -/
@[expose]
def outerStepPairing (hΦ : IsSelfDualPanchishkin Φ) :
    Φ.F1 →ₗ[R] (V ⧸ Φ.F3) →ₗ[R] R where
  toFun x := Φ.F3.liftQ (Φ.ω x) fun v hv ↦ (hΦ.vanishing_on_steps.2.2 x x.2 v hv).1
  map_add' x₁ x₂ := LinearMap.ext fun q ↦ Submodule.Quotient.induction_on Φ.F3 q fun v ↦ by
    change Φ.ω (x₁ + x₂ : V) v = Φ.ω x₁ v + Φ.ω x₂ v
    simp [map_add]
  map_smul' r x := LinearMap.ext fun q ↦ Submodule.Quotient.induction_on Φ.F3 q fun v ↦ by
    change Φ.ω (r • (x : V)) v = r • Φ.ω x v
    simp [map_smul]

/-- Evaluation of `outerStepPairing` on `(x, [v]) ∈ F₁ × (V / F₃)`. -/
@[simp]
theorem outerStepPairing_mk (hΦ : IsSelfDualPanchishkin Φ) (x : Φ.F1) (v : V) :
    outerStepPairing hΦ x (Submodule.Quotient.mk v) = Φ.ω x v :=
  rfl

/-- `outerStepPairing` is unconditionally right-separating on `V / F₃`. -/
theorem outerStepPairing_right_separating (hΦ : IsSelfDualPanchishkin Φ) {q : V ⧸ Φ.F3}
    (hq : ∀ x : Φ.F1, outerStepPairing hΦ x q = 0) : q = 0 := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective Φ.F3 q
  rw [Submodule.Quotient.mk_eq_zero, ← hΦ.2.2.2.2.1, BilinForm.mem_orthogonal_iff]
  exact fun u hu ↦ hq ⟨u, hu⟩

/-- `outerStepPairing` is left-separating on `F₁` whenever the ambient pairing `ω` is
nondegenerate. -/
theorem outerStepPairing_left_separating (hΦ : IsSelfDualPanchishkin Φ)
    (hnd : Φ.ω.Nondegenerate) {x : Φ.F1}
    (hx : ∀ q : V ⧸ Φ.F3, outerStepPairing hΦ x q = 0) : x = 0 :=
  Subtype.ext (hnd.1 x fun v ↦ hx (Submodule.Quotient.mk v))

end AbstractPairings

section CanonicalRankFour

/-- Standard antidiagonal symplectic form `ω₄(u, v) = u₀ v₃ + u₁ v₂ - u₂ v₁ - u₃ v₀` on `Fin 4 → R`
over any commutative ring `R`. -/
@[expose]
def stdSymplecticForm4 (R : Type*) [CommRing R] : BilinForm R (Fin 4 → R) :=
  LinearMap.mk₂ R (fun u v ↦ u 0 * v 3 + u 1 * v 2 - u 2 * v 1 - u 3 * v 0)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- Explicit formula for `stdSymplecticForm4`. -/
@[simp]
theorem stdSymplecticForm4_apply {R : Type*} [CommRing R] (u v : Fin 4 → R) :
    stdSymplecticForm4 R u v = u 0 * v 3 + u 1 * v 2 - u 2 * v 1 - u 3 * v 0 :=
  rfl

/-- Canonical four-step coordinate Panchishkin filtration on `Fin 4 → R` with `F₁ = span{e₀}`,
`F₂ = span{e₀, e₁}`, and `F₃ = span{e₀, e₁, e₂}`. -/
@[expose]
def stdPanchishkinFiltration4 (R : Type*) [CommRing R] :
    SymplecticPanchishkinFiltration R (Fin 4 → R) where
  F1 := Submodule.span R {Pi.single 0 1}
  F2 := Submodule.span R {Pi.single 0 1, Pi.single 1 1}
  F3 := Submodule.span R {Pi.single 0 1, Pi.single 1 1, Pi.single 2 1}
  ω := stdSymplecticForm4 R

private lemma mem_stdF1_iff {R : Type*} [CommRing R] (v : Fin 4 → R) :
    v ∈ (stdPanchishkinFiltration4 R).F1 ↔ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 := by
  rw [stdPanchishkinFiltration4, Submodule.mem_span_singleton]
  refine ⟨fun ⟨a, ha⟩ ↦ by subst ha; simp, fun ⟨h1, h2, h3⟩ ↦ ⟨v 0, funext fun i ↦ ?_⟩⟩
  fin_cases i <;> simp [h1, h2, h3]

private lemma mem_stdF2_iff {R : Type*} [CommRing R] (v : Fin 4 → R) :
    v ∈ (stdPanchishkinFiltration4 R).F2 ↔ v 2 = 0 ∧ v 3 = 0 := by
  rw [stdPanchishkinFiltration4, Submodule.mem_span_pair]
  refine ⟨fun ⟨a, b, hab⟩ ↦ by subst hab; simp, fun ⟨h2, h3⟩ ↦ ⟨v 0, v 1, funext fun i ↦ ?_⟩⟩
  fin_cases i <;> simp [h2, h3]

private lemma mem_stdF3_iff {R : Type*} [CommRing R] (v : Fin 4 → R) :
    v ∈ (stdPanchishkinFiltration4 R).F3 ↔ v 3 = 0 := by
  rw [stdPanchishkinFiltration4, Submodule.mem_span_insert]
  refine ⟨fun ⟨a, z, hz, hv⟩ ↦ ?_, fun h3 ↦ ⟨v 0, v 1 • Pi.single 1 1 + v 2 • Pi.single 2 1,
    Submodule.mem_span_pair.mpr ⟨v 1, v 2, rfl⟩, funext fun i ↦ ?_⟩⟩
  · obtain ⟨b, c, rfl⟩ := Submodule.mem_span_pair.mp hz
    subst hv
    simp
  · fin_cases i <;> simp [h3]

/-- `stdSymplecticForm4 R` is nondegenerate over every commutative ring `R`. -/
theorem nondegenerate_stdSymplecticForm4 (R : Type*) [CommRing R] :
    (stdSymplecticForm4 R).Nondegenerate := by
  refine ⟨fun u hu ↦ funext fun i ↦ ?_, fun v hv ↦ funext fun i ↦ ?_⟩
  · fin_cases i
    · simpa using hu (Pi.single 3 1)
    · simpa using hu (Pi.single 2 1)
    · simpa using hu (Pi.single 1 1)
    · simpa using hu (Pi.single 0 1)
  · fin_cases i
    · simpa using hv (Pi.single 3 1)
    · simpa using hv (Pi.single 2 1)
    · simpa using hv (Pi.single 1 1)
    · simpa using hv (Pi.single 0 1)

/-- Over any commutative ring `R`, `stdPanchishkinFiltration4 R` satisfies
`IsSelfDualPanchishkin`. -/
theorem isSelfDualPanchishkin_stdPanchishkinFiltration4 (R : Type*) [CommRing R] :
    IsSelfDualPanchishkin (stdPanchishkinFiltration4 R) := by
  have halt : (stdSymplecticForm4 R).IsAlt := fun u ↦ by simp only [stdSymplecticForm4_apply]; ring
  have h12 : (stdPanchishkinFiltration4 R).F1 ≤ (stdPanchishkinFiltration4 R).F2 := fun v hv ↦
    (mem_stdF2_iff v).mpr ⟨((mem_stdF1_iff v).mp hv).2.1, ((mem_stdF1_iff v).mp hv).2.2⟩
  have h23 : (stdPanchishkinFiltration4 R).F2 ≤ (stdPanchishkinFiltration4 R).F3 := fun v hv ↦
    (mem_stdF3_iff v).mpr ((mem_stdF2_iff v).mp hv).2
  refine ⟨halt, h12, h23, ?_, ?_, ?_⟩
  · ext v
    rw [BilinForm.mem_orthogonal_iff, mem_stdF2_iff]
    refine ⟨fun hv ↦ ⟨?_, ?_⟩, fun ⟨hv2, hv3⟩ u hu ↦ ?_⟩
    · simpa [stdPanchishkinFiltration4] using
        hv (Pi.single 1 1) (Submodule.subset_span (Or.inr rfl))
    · simpa [stdPanchishkinFiltration4] using
        hv (Pi.single 0 1) (Submodule.subset_span (Or.inl rfl))
    · obtain ⟨hu2, hu3⟩ := (mem_stdF2_iff u).mp hu
      simp only [stdPanchishkinFiltration4, stdSymplecticForm4_apply, hu2, hu3, hv2, hv3]
      ring
  · ext v
    rw [BilinForm.mem_orthogonal_iff, mem_stdF3_iff]
    refine ⟨fun hv ↦ ?_, fun hv3 u hu ↦ ?_⟩
    · simpa [stdPanchishkinFiltration4] using
        hv (Pi.single 0 1) (Submodule.subset_span (Set.mem_singleton _))
    · obtain ⟨hu1, hu2, hu3⟩ := (mem_stdF1_iff u).mp hu
      simp only [stdPanchishkinFiltration4, stdSymplecticForm4_apply, hu1, hu2, hu3, hv3]
      ring
  · ext v
    rw [BilinForm.mem_orthogonal_iff, mem_stdF1_iff]
    refine ⟨fun hv ↦ ⟨?_, ?_, ?_⟩, fun ⟨hv1, hv2, hv3⟩ u hu ↦ ?_⟩
    · simpa [stdPanchishkinFiltration4] using
        hv (Pi.single 2 1) (Submodule.subset_span (Or.inr (Or.inr rfl)))
    · simpa [stdPanchishkinFiltration4] using
        hv (Pi.single 1 1) (Submodule.subset_span (Or.inr (Or.inl rfl)))
    · simpa [stdPanchishkinFiltration4] using
        hv (Pi.single 0 1) (Submodule.subset_span (Or.inl rfl))
    · have hu3 := (mem_stdF3_iff u).mp hu
      simp only [stdPanchishkinFiltration4, stdSymplecticForm4_apply, hu3, hv1, hv2, hv3]
      ring

end CanonicalRankFour

end PanchishkinFiltration

/-! ### 2. Urban's Symplectic Lattice Rescaling and Upper-Block 1-Cocycle Extraction -/

section SymplecticBlockCocycle

/-- The `2 × 2` antidiagonal permutation matrix `J₂ = [[0, 1], [1, 0]]`. -/
@[expose]
def antidiag2 (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i.val + j.val = 1 then 1 else 0

/-- `antidiag2` is symmetric (`J₂ᵀ = J₂`). -/
@[simp]
theorem antidiag2_transpose (R : Type*) [CommRing R] :
    (antidiag2 R).transpose = antidiag2 R := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- `antidiag2` is involutive (`J₂ * J₂ = I₂`). -/
@[simp]
theorem antidiag2_mul_self (R : Type*) [CommRing R] :
    antidiag2 R * antidiag2 R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [antidiag2, Matrix.mul_apply, Fin.sum_univ_two]

/-- Flattens four `2 × 2` blocks `(A, B; C, D)` into a `4 × 4` matrix along `finSumFinEquiv`. -/
@[expose]
def blockMat4 {R : Type*} (A B C D : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A B C D)

/-- Standard `4 × 4` antidiagonal symplectic matrix `Ω₄ = [[0, J₂], [-J₂, 0]]`. -/
@[expose]
def omega4Matrix (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  blockMat4 0 (antidiag2 R) (-antidiag2 R) 0

private lemma omega4Matrix_apply (R : Type*) [CommRing R] (i j : Fin 4) :
    omega4Matrix R i j =
      if i = 0 ∧ j = 3 then 1
      else if i = 1 ∧ j = 2 then 1
      else if i = 2 ∧ j = 1 then -1
      else if i = 3 ∧ j = 0 then -1
      else 0 := by
  have h0 : (finSumFinEquiv (m := 2) (n := 2)).symm 0 = Sum.inl 0 := rfl
  have h1 : (finSumFinEquiv (m := 2) (n := 2)).symm 1 = Sum.inl 1 := rfl
  have h2 : (finSumFinEquiv (m := 2) (n := 2)).symm 2 = Sum.inr 0 := rfl
  have h3 : (finSumFinEquiv (m := 2) (n := 2)).symm 3 = Sum.inr 1 := rfl
  fin_cases i <;> fin_cases j <;> simp [omega4Matrix, blockMat4, antidiag2, h0, h1, h2, h3]

/-- Compatibility between `stdSymplecticForm4` and `omega4Matrix`: `ω₄(u, v) = u ⬝ᵥ (Ω₄ *ᵥ v)`. -/
theorem stdSymplecticForm4_eq_dotProduct_omega4Matrix {R : Type*} [CommRing R] (u v : Fin 4 → R) :
    stdSymplecticForm4 R u v = dotProduct u ((omega4Matrix R).mulVec v) := by
  simp only [stdSymplecticForm4_apply, dotProduct, mulVec, Fin.sum_univ_four, omega4Matrix_apply]
  norm_num
  ring

private lemma blockMat4_mul {R : Type*} [CommRing R]
    (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin 2) (Fin 2) R) :
    blockMat4 A₁ B₁ C₁ D₁ * blockMat4 A₂ B₂ C₂ D₂ =
      blockMat4 (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂)
        (C₁ * A₂ + D₁ * C₂) (C₁ * B₂ + D₁ * D₂) := by
  simp only [blockMat4, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply]

private lemma blockMat4_transpose {R : Type*} (A B C D : Matrix (Fin 2) (Fin 2) R) :
    (blockMat4 A B C D).transpose =
      blockMat4 A.transpose C.transpose B.transpose D.transpose := by
  simp only [blockMat4, reindex_apply, transpose_submatrix, fromBlocks_transpose]

private lemma blockMat4_smul {R : Type*} [CommRing R] (r : R) (A B C D : Matrix (Fin 2) (Fin 2) R) :
    r • blockMat4 A B C D = blockMat4 (r • A) (r • B) (r • C) (r • D) := by
  ext i j
  change r • (fromBlocks A B C D ((finSumFinEquiv (m := 2) (n := 2)).symm i)
    ((finSumFinEquiv (m := 2) (n := 2)).symm j)) =
    fromBlocks (r • A) (r • B) (r • C) (r • D) ((finSumFinEquiv (m := 2) (n := 2)).symm i)
      ((finSumFinEquiv (m := 2) (n := 2)).symm j)
  cases (finSumFinEquiv (m := 2) (n := 2)).symm i <;>
    cases (finSumFinEquiv (m := 2) (n := 2)).symm j <;> rfl

private lemma blockMat4_inj {R : Type*} {A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin 2) (Fin 2) R} :
    blockMat4 A₁ B₁ C₁ D₁ = blockMat4 A₂ B₂ C₂ D₂ ↔
      A₁ = A₂ ∧ B₁ = B₂ ∧ C₁ = C₂ ∧ D₁ = D₂ := by
  rw [blockMat4, blockMat4, Equiv.apply_eq_iff_eq, fromBlocks_inj]

/-- Diagonal `4 × 4` lattice-rescaling matrix `diag(ϖ^{a₀}, ϖ^{a₁}, ϖ^{a₂}, ϖ^{a₃})`. -/
@[expose]
def rescaledDiagonal4 {K : Type*} [CommRing K] (ϖ : Kˣ) (a : Fin 4 → ℤ) :
    Matrix (Fin 4) (Fin 4) K :=
  Matrix.diagonal fun i ↦ ((ϖ ^ (a i) : Kˣ) : K)

private lemma zpow_unit_eq_zero_of_nonunit {R K : Type*} [CommRing R] [Nontrivial R] [CommRing K]
    {ι : R →+* K} (hι : Function.Injective ι) {π : R} (hπ : ¬ IsUnit π) {ϖ : Kˣ}
    (hϖ : (ϖ : K) = ι π) {n : ℤ} {u : R} (hu : IsUnit u)
    (heq : ι u = ((ϖ ^ n : Kˣ) : K)) : n = 0 := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = -((k : ℤ) + 1) := ⟨(-n - 1).toNat, by omega⟩
    rcases hu with ⟨u₀, rfl⟩
    have hpow : ((ϖ ^ ((k : ℤ) + 1) : Kˣ) : K) = ι (π ^ (k + 1)) := by
      simp only [zpow_add, zpow_natCast, zpow_one, Units.val_mul, Units.val_pow_eq_pow_val, hϖ,
        map_pow, map_mul, pow_succ]
    have hinv : ι (u₀⁻¹.val : R) = ι (π ^ (k + 1)) := by
      have h1 : ι u₀.val * ι u₀⁻¹.val = 1 := by rw [← map_mul, Units.mul_inv, map_one]
      have h2 : ι u₀.val * ((ϖ ^ ((k : ℤ) + 1) : Kˣ) : K) = 1 := by
        rw [heq, hk, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
      have : Nontrivial K := ⟨⟨ι 0, ι 1, fun h ↦ zero_ne_one (hι h)⟩⟩
      have huK : IsUnit (ι u₀.val) := ⟨⟨ι u₀.val, ι u₀⁻¹.val, h1, by rw [mul_comm, h1]⟩, rfl⟩
      exact (huK.mul_right_inj.mp (h1.trans h2.symm)).trans hpow
    exact False.elim (hπ (isUnit_of_dvd_unit ⟨π ^ k, by
      have := hι hinv; rwa [pow_succ'] at this⟩ u₀⁻¹.isUnit))
  · rfl
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = (k : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
    have hpow : ((ϖ ^ n : Kˣ) : K) = ι (π ^ (k + 1)) := by
      rw [hk]
      simp only [zpow_add, zpow_natCast, zpow_one, Units.val_mul, Units.val_pow_eq_pow_val, hϖ,
        map_pow, map_mul, pow_succ]
    exact False.elim (hπ (isUnit_of_dvd_unit ⟨π ^ k, by
      have := hι (heq.trans hpow); rwa [pow_succ'] at this⟩ hu))

/-- **Urban's Symplectic Exponent Balance Law**: if the rescaled pairing
`diag(ϖ^a)ᵀ Ω₄ diag(ϖ^a)` equals `ϖ^c` times an `R`-unimodular matrix `M` over a commutative ring
`R` injecting into `K` with non-unit uniformizer `π` (`ι π = ϖ`), then `a₀ + a₃ = c = a₁ + a₂`. -/
theorem urban_symplectic_exponent_balance {R K : Type*} [CommRing R] [Nontrivial R] [CommRing K]
    {ι : R →+* K} (hι : Function.Injective ι) {π : R} (hπ : ¬ IsUnit π) {ϖ : Kˣ}
    (hϖ : (ϖ : K) = ι π) (a : Fin 4 → ℤ) (c : ℤ) {M : Matrix (Fin 4) (Fin 4) R}
    (hdet : IsUnit M.det)
    (hscale : (rescaledDiagonal4 ϖ a).transpose * omega4Matrix K * rescaledDiagonal4 ϖ a =
      ((ϖ ^ c : Kˣ) : K) • M.map ι) :
    a 0 + a 3 = c ∧ a 1 + a 2 = c ∧ a 0 + a 3 = a 1 + a 2 := by
  have hentry : ∀ i j : Fin 4,
      ((ϖ ^ (a i) : Kˣ) : K) * omega4Matrix K i j * ((ϖ ^ (a j) : Kˣ) : K) =
        ((ϖ ^ c : Kˣ) : K) * ι (M i j) := fun i j ↦ by
    have hij : ((rescaledDiagonal4 ϖ a).transpose * omega4Matrix K * rescaledDiagonal4 ϖ a) i j =
        ((ϖ ^ c : Kˣ) : K) * ι (M i j) := congr_fun (congr_fun hscale i) j
    simpa only [rescaledDiagonal4, diagonal_transpose, diagonal_mul, mul_diagonal] using hij
  have hzero : ∀ i j : Fin 4, omega4Matrix K i j = 0 → M i j = 0 := fun i j hω ↦ hι <| by
    have h := hentry i j
    rw [hω, mul_zero, zero_mul] at h
    rw [map_zero]
    exact (ϖ ^ c).isUnit.mul_right_inj.mp (by rw [mul_zero]; exact h.symm)
  have hdiv03 : M 0 3 ∣ M.det := by
    rw [Matrix.det_succ_row M 0, Fin.sum_univ_four]
    simp only [hzero 0 0 (by simp [omega4Matrix_apply]), hzero 0 1 (by simp [omega4Matrix_apply]),
      hzero 0 2 (by simp [omega4Matrix_apply]), mul_zero, zero_mul, zero_add]
    exact ⟨-1 * (M.submatrix (Fin.succAbove 0) (Fin.succAbove 3)).det, by norm_num⟩
  have hdiv12 : M 1 2 ∣ M.det := by
    rw [Matrix.det_succ_row M 1, Fin.sum_univ_four]
    simp only [hzero 1 0 (by simp [omega4Matrix_apply]), hzero 1 1 (by simp [omega4Matrix_apply]),
      hzero 1 3 (by simp [omega4Matrix_apply]), mul_zero, zero_mul, zero_add, add_zero]
    exact ⟨-1 * (M.submatrix (Fin.succAbove 1) (Fin.succAbove 2)).det, by norm_num⟩
  have heq03 : ι (M 0 3) = ((ϖ ^ (a 0 + a 3 - c) : Kˣ) : K) := by
    have h := hentry 0 3
    rw [show omega4Matrix K 0 3 = 1 by simp [omega4Matrix_apply], mul_one] at h
    exact (ϖ ^ c).isUnit.mul_right_inj.mp <| by
      rw [← h, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add, add_sub_cancel]
  have heq12 : ι (M 1 2) = ((ϖ ^ (a 1 + a 2 - c) : Kˣ) : K) := by
    have h := hentry 1 2
    rw [show omega4Matrix K 1 2 = 1 by simp [omega4Matrix_apply], mul_one] at h
    exact (ϖ ^ c).isUnit.mul_right_inj.mp <| by
      rw [← h, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add, add_sub_cancel]
  have hc03 : a 0 + a 3 = c := sub_eq_zero.mp
    (zpow_unit_eq_zero_of_nonunit hι hπ hϖ (isUnit_of_dvd_unit hdiv03 hdet) heq03)
  have hc12 : a 1 + a 2 = c := sub_eq_zero.mp
    (zpow_unit_eq_zero_of_nonunit hι hπ hϖ (isUnit_of_dvd_unit hdiv12 hdet) heq12)
  exact ⟨hc03, hc12, hc03.trans hc12.symm⟩

private lemma rescaledDiagonal4_omega4_conj {K : Type*} [CommRing K] (ϖ : Kˣ) {b : Fin 4 → ℤ}
    (hb : b 0 + b 3 = b 1 + b 2) :
    (rescaledDiagonal4 ϖ b).transpose * omega4Matrix K * rescaledDiagonal4 ϖ b =
      ((ϖ ^ (b 0 + b 3) : Kˣ) : K) • omega4Matrix K := by
  ext i j
  change ((rescaledDiagonal4 ϖ b).transpose * omega4Matrix K * rescaledDiagonal4 ϖ b) i j =
    ((ϖ ^ (b 0 + b 3) : Kˣ) : K) * omega4Matrix K i j
  simp only [rescaledDiagonal4, diagonal_transpose, diagonal_mul, mul_diagonal, omega4Matrix_apply]
  fin_cases i <;> fin_cases j <;> norm_num
  · rw [← Units.val_mul, ← zpow_add]
  · rw [← Units.val_mul, ← zpow_add, hb]
  · rw [← Units.val_mul, ← zpow_add, add_comm (b 2) (b 1), hb]
  · rw [← Units.val_mul, ← zpow_add, add_comm (b 3) (b 0)]

/-- When `a₀ + a₃ = a₁ + a₂`, any representation `ρ : G →* M₄(K)` preserving `Ω₄` up to `ι(ν g)`
and conjugated by `rescaledDiagonal4 ϖ a` into `M₄(R)` preserves `Ω₄` over `R` up to `ν g`. -/
theorem rescaled_lattice_preserves_omega4 {G R K : Type*} [Monoid G] [CommRing R] [CommRing K]
    {ι : R →+* K} (hι : Function.Injective ι) (ϖ : Kˣ) {a : Fin 4 → ℤ}
    (hbal : a 0 + a 3 = a 1 + a 2) (ρ : G →* Matrix (Fin 4) (Fin 4) K) (ν : G →* Rˣ)
    (hρ : ∀ g : G, (ρ g).transpose * omega4Matrix K * ρ g = ι (ν g) • omega4Matrix K)
    (ρ_int : G →* Matrix (Fin 4) (Fin 4) R)
    (hstab : ∀ g : G, (ρ_int g).map ι =
      rescaledDiagonal4 ϖ (-a) * ρ g * rescaledDiagonal4 ϖ a) (g : G) :
    (ρ_int g).transpose * omega4Matrix R * ρ_int g = (ν g : R) • omega4Matrix R := by
  have hP := rescaledDiagonal4_omega4_conj ϖ hbal
  have hP_inv : (rescaledDiagonal4 ϖ (-a)).transpose * omega4Matrix K * rescaledDiagonal4 ϖ (-a) =
      ((ϖ ^ (-(a 0 + a 3)) : Kˣ) : K) • omega4Matrix K := by
    have hnbal : (-a) 0 + (-a) 3 = (-a) 1 + (-a) 2 := by simp only [Pi.neg_apply]; omega
    simpa only [Pi.neg_apply, ← neg_add] using rescaledDiagonal4_omega4_conj ϖ hnbal
  have hω_map : ι.mapMatrix (omega4Matrix R) = omega4Matrix K := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [omega4Matrix_apply]
  have hmap_eq : ι.mapMatrix ((ρ_int g).transpose * omega4Matrix R * ρ_int g) =
      ι.mapMatrix ((ν g : R) • omega4Matrix R) := by
    have hsmul : ι.mapMatrix ((ν g : R) • omega4Matrix R) = ι (ν g) • omega4Matrix K := by
      rw [← hω_map]
      ext i j
      exact map_mul ι (ν g : R) (omega4Matrix R i j)
    rw [map_mul, map_mul, RingHom.mapMatrix_apply ι ((ρ_int g).transpose),
      RingHom.mapMatrix_apply ι (ρ_int g), Matrix.transpose_map, hω_map, hstab g, hsmul]
    calc (rescaledDiagonal4 ϖ (-a) * ρ g * rescaledDiagonal4 ϖ a).transpose * omega4Matrix K *
          (rescaledDiagonal4 ϖ (-a) * ρ g * rescaledDiagonal4 ϖ a)
        = (rescaledDiagonal4 ϖ a).transpose * (ρ g).transpose *
            ((rescaledDiagonal4 ϖ (-a)).transpose * omega4Matrix K * rescaledDiagonal4 ϖ (-a)) *
            ρ g * rescaledDiagonal4 ϖ a := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = (((ϖ ^ (-(a 0 + a 3)) : Kˣ) : K) * ι (ν g) * ((ϖ ^ (a 0 + a 3) : Kˣ) : K)) •
            omega4Matrix K := by
          have hmid : (rescaledDiagonal4 ϖ a).transpose * (ρ g).transpose * omega4Matrix K *
              ρ g * rescaledDiagonal4 ϖ a =
              (rescaledDiagonal4 ϖ a).transpose * ((ρ g).transpose * omega4Matrix K * ρ g) *
                rescaledDiagonal4 ϖ a := by simp only [Matrix.mul_assoc]
          rw [hP_inv, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, hmid, hρ g,
            Matrix.mul_smul, Matrix.smul_mul, hP, smul_smul, smul_smul, mul_assoc]
      _ = ι (ν g) • omega4Matrix K := by
          rw [mul_right_comm, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
            one_mul]
  ext i j
  exact hι (congr_fun (congr_fun hmap_eq i) j)

/-- Symplectic contragredient lower-right `2 × 2` block `ν J₂⁻¹ (A⁻¹)ᵀ J₂ = ν J₂ A_invᵀ J₂`. -/
@[expose]
def symplecticDualBlock {R : Type*} [CommRing R] (ν : R) (A_inv : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 2) (Fin 2) R :=
  ν • (antidiag2 R * A_inv.transpose * antidiag2 R)

/-- Block-upper-triangular `4 × 4` matrix `[[A, B], [0, D]]`. -/
@[expose]
def upperSymplecticMat4 {R : Type*} [CommRing R] (A B D : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 4) (Fin 4) R :=
  blockMat4 A B 0 D

/-- **Off-Diagonal Upper-Block 1-Cocycle Law**: if `M(g) = [[A(g), B(g)], [0, D(g)]]` is
multiplicative, then `A` and `D` are multiplicative and `B(g h) = A(g) B(h) + B(g) D(h)`. -/
theorem upperSymplecticMat4_mul_cocycle {G R : Type*} [Monoid G] [CommRing R]
    (A B D : G → Matrix (Fin 2) (Fin 2) R)
    (hmul : ∀ g h : G, upperSymplecticMat4 (A (g * h)) (B (g * h)) (D (g * h)) =
      upperSymplecticMat4 (A g) (B g) (D g) * upperSymplecticMat4 (A h) (B h) (D h)) (g h : G) :
    A (g * h) = A g * A h ∧ D (g * h) = D g * D h ∧ B (g * h) = A g * B h + B g * D h := by
  have h := hmul g h
  rw [upperSymplecticMat4, upperSymplecticMat4, upperSymplecticMat4, blockMat4_mul] at h
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at h
  rcases blockMat4_inj.mp h with ⟨hA, hB, _, hD⟩
  exact ⟨hA, hD, hB⟩

/-- **Block-Upper-Triangular Symplectic Preservation Criterion**: `M = [[A, B], [0, D]]` satisfies
`Mᵀ Ω₄ M = ν Ω₄` if and only if `Aᵀ J₂ D = ν J₂` and `Dᵀ J₂ B` is symmetric. -/
theorem upperSymplecticMat4_preserves_omega4_iff {R : Type*} [CommRing R]
    (A B D : Matrix (Fin 2) (Fin 2) R) (ν : R) :
    (upperSymplecticMat4 A B D).transpose * omega4Matrix R * upperSymplecticMat4 A B D =
        ν • omega4Matrix R ↔
      A.transpose * antidiag2 R * D = ν • antidiag2 R ∧
        (D.transpose * antidiag2 R * B).transpose = D.transpose * antidiag2 R * B := by
  rw [upperSymplecticMat4, omega4Matrix, blockMat4_transpose, blockMat4_mul, blockMat4_mul,
    blockMat4_smul]
  simp only [transpose_zero, Matrix.mul_zero, Matrix.zero_mul, neg_zero, add_zero, zero_add,
    Matrix.mul_neg, Matrix.neg_mul, smul_zero, smul_neg, neg_inj, blockMat4_inj, true_and]
  refine ⟨fun ⟨hAD, _, hDB⟩ ↦ ⟨hAD, ?_⟩, fun ⟨hAD, hsym⟩ ↦ ⟨hAD, ?_, ?_⟩⟩
  · have htr : (B.transpose * antidiag2 R * D).transpose = D.transpose * antidiag2 R * B := by
      rw [transpose_mul, transpose_mul, antidiag2_transpose, transpose_transpose, Matrix.mul_assoc]
    have h0 : B.transpose * antidiag2 R * D = D.transpose * antidiag2 R * B :=
      eq_of_sub_eq_zero (by rw [sub_eq_neg_add]; exact hDB)
    exact (congrArg transpose h0.symm).trans htr
  · have htr : D.transpose * antidiag2 R * A = (A.transpose * antidiag2 R * D).transpose := by
      rw [transpose_mul, transpose_mul, antidiag2_transpose, transpose_transpose, Matrix.mul_assoc]
    rw [htr, hAD, transpose_smul, antidiag2_transpose]
  · have htr : B.transpose * antidiag2 R * D = (D.transpose * antidiag2 R * B).transpose := by
      rw [transpose_mul, transpose_mul, antidiag2_transpose, transpose_transpose, Matrix.mul_assoc]
    rw [htr, hsym, neg_add_cancel]

/-- **Bellaïche–Chenevier Diagonal Symplectic Cocycle Symmetry**: when `A = diag(χ₀, χ₁)` and
`D = diag(δ₀, δ₁)` are diagonal, `M = [[A, B], [0, D]]` preserves `Ω₄` up to `ν` if and only if
`χ₀ δ₁ = ν`, `χ₁ δ₀ = ν`, and `δ₁ M₀₂ = δ₀ M₁₃`. -/
theorem bellaiche_chenevier_diagonal_symmetry_iff {R : Type*} [CommRing R]
    (χ₀ χ₁ δ₀ δ₁ ν : R) (B : Matrix (Fin 2) (Fin 2) R) :
    let A := Matrix.diagonal ![χ₀, χ₁]
    let D := Matrix.diagonal ![δ₀, δ₁]
    let M := upperSymplecticMat4 A B D
    M.transpose * omega4Matrix R * M = ν • omega4Matrix R ↔
      χ₀ * δ₁ = ν ∧ χ₁ * δ₀ = ν ∧ δ₁ * M 0 2 = δ₀ * M 1 3 := by
  intro A D M
  have hM02 : M 0 2 = B 0 0 := rfl
  have hM13 : M 1 3 = B 1 1 := rfl
  rw [hM02, hM13, upperSymplecticMat4_preserves_omega4_iff]
  have hAD : A.transpose * antidiag2 R * D = ν • antidiag2 R ↔ χ₀ * δ₁ = ν ∧ χ₁ * δ₀ = ν := by
    refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h0, h1⟩ ↦ Matrix.ext fun i j ↦ ?_⟩
    · simpa [A, D, antidiag2, Matrix.mul_apply, Fin.sum_univ_two] using
        congr_fun (congr_fun h 0) 1
    · simpa [A, D, antidiag2, Matrix.mul_apply, Fin.sum_univ_two] using
        congr_fun (congr_fun h 1) 0
    · fin_cases i <;> fin_cases j <;>
        simp [A, D, antidiag2, Matrix.mul_apply, Fin.sum_univ_two, h0, h1]
  have hDB : (D.transpose * antidiag2 R * B).transpose = D.transpose * antidiag2 R * B ↔
      δ₁ * B 0 0 = δ₀ * B 1 1 := by
    refine ⟨fun h ↦ ?_, fun h ↦ Matrix.ext fun i j ↦ ?_⟩
    · simpa [D, antidiag2, Matrix.mul_apply, Fin.sum_univ_two] using
        congr_fun (congr_fun h 0) 1
    · fin_cases i <;> fin_cases j <;>
        simp [D, antidiag2, Matrix.mul_apply, Fin.sum_univ_two, h]
  rw [hAD, hDB, and_assoc]

/-- The rank-three Siegel unipotent symmetric submodule
`𝔫_Sp(R) = {X ∈ M₂(R) | (J₂ X)ᵀ = J₂ X} = {X ∈ M₂(R) | X₀₀ = X₁₁}`. -/
@[expose]
def siegelUnipotentSubmodule (R : Type*) [CommRing R] :
    Submodule R (Matrix (Fin 2) (Fin 2) R) where
  carrier := {X | (antidiag2 R * X).transpose = antidiag2 R * X}
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    change (antidiag2 R * (X + Y)).transpose = antidiag2 R * (X + Y)
    rw [Matrix.mul_add, transpose_add, hX, hY]
  smul_mem' r {X} hX := by
    change (antidiag2 R * (r • X)).transpose = antidiag2 R * (r • X)
    rw [Matrix.mul_smul, transpose_smul, hX]

/-- Diagonal-entry characterization of `siegelUnipotentSubmodule`: `X ∈ 𝔫_Sp(R) ↔ X 0 0 = X 1 1`. -/
theorem mem_siegelUnipotentSubmodule_iff {R : Type*} [CommRing R]
    {X : Matrix (Fin 2) (Fin 2) R} :
    X ∈ siegelUnipotentSubmodule R ↔ X 0 0 = X 1 1 := by
  change (antidiag2 R * X).transpose = antidiag2 R * X ↔ X 0 0 = X 1 1
  refine ⟨fun h ↦ ?_, fun h ↦ Matrix.ext fun i j ↦ ?_⟩
  · simpa [antidiag2, Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun h 0) 1
  · fin_cases i <;> fin_cases j <;> simp [antidiag2, Matrix.mul_apply, Fin.sum_univ_two, h]

/-- Explicit `R`-linear isomorphism `𝔫_Sp(R) ≃ₗ[R] (Fin 3 → R)` sending `X` to
`(X 0 0, X 0 1, X 1 0)`. -/
@[expose]
def siegelUnipotentEquivFin3 (R : Type*) [CommRing R] :
    ↥(siegelUnipotentSubmodule R) ≃ₗ[R] (Fin 3 → R) where
  toFun X := ![X.1 0 0, X.1 0 1, X.1 1 0]
  map_add' _ _ := funext fun i ↦ by fin_cases i <;> rfl
  map_smul' _ _ := funext fun i ↦ by fin_cases i <;> rfl
  invFun v := ⟨Matrix.of ![![v 0, v 1], ![v 2, v 0]], mem_siegelUnipotentSubmodule_iff.mpr rfl⟩
  left_inv X := Subtype.ext <| Matrix.ext fun i j ↦ by
    have hdiag := mem_siegelUnipotentSubmodule_iff.mp X.2
    fin_cases i <;> fin_cases j <;> simp [hdiag]
  right_inv v := funext fun i ↦ by fin_cases i <;> rfl

/-- Evaluation of `siegelUnipotentEquivFin3` on coordinate `0`. -/
@[simp]
theorem siegelUnipotentEquivFin3_apply_zero {R : Type*} [CommRing R]
    (X : ↥(siegelUnipotentSubmodule R)) :
    siegelUnipotentEquivFin3 R X 0 = X.1 0 0 :=
  rfl

/-- Upper-unitriangular `4 × 4` matrix `U(S) = [[I₂, S], [0, I₂]]`. -/
@[expose]
def unitriangularMat4 {R : Type*} [CommRing R] (S : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 4) (Fin 4) R :=
  upperSymplecticMat4 1 S 1

/-- `unitriangularMat4 S` preserves `Ω₄` if and only if `S ∈ siegelUnipotentSubmodule R`. -/
theorem unitriangularMat4_symplectic_iff {R : Type*} [CommRing R]
    (S : Matrix (Fin 2) (Fin 2) R) :
    (unitriangularMat4 S).transpose * omega4Matrix R * unitriangularMat4 S = omega4Matrix R ↔
      S ∈ siegelUnipotentSubmodule R := by
  have h1 : omega4Matrix R = (1 : R) • omega4Matrix R := (one_smul R _).symm
  conv_lhs => rhs; rw [h1]
  rw [unitriangularMat4, upperSymplecticMat4_preserves_omega4_iff]
  simp only [transpose_one, Matrix.one_mul, Matrix.mul_one, one_smul, true_and]
  rfl

/-- Conjugating `[[A, B], [0, D]]` by `unitriangularMat4 S` shifts `B` by the exact coboundary
`S D - A S`, with `unitriangularMat4 (-S)` as two-sided inverse. -/
theorem unitriangularMat4_conj {R : Type*} [CommRing R] (S A B D : Matrix (Fin 2) (Fin 2) R) :
    unitriangularMat4 S * unitriangularMat4 (-S) = 1 ∧
      unitriangularMat4 S * upperSymplecticMat4 A B D * unitriangularMat4 (-S) =
        upperSymplecticMat4 A (B + (S * D - A * S)) D := by
  refine ⟨?_, ?_⟩
  · simp only [unitriangularMat4, upperSymplecticMat4, blockMat4_mul, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, neg_add_cancel]
    simp only [blockMat4, fromBlocks_one, reindex_apply, submatrix_one_equiv]
  · simp only [unitriangularMat4, upperSymplecticMat4, blockMat4_mul, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, neg_zero, add_zero, zero_add,
      Matrix.mul_neg]
    exact blockMat4_inj.mpr ⟨rfl, by abel, rfl, rfl⟩

/-- Multiplicative inverse identity for `symplecticDualBlock` when `ν₁ ν₂ = 1` and `Xᵀ Yᵀ = I₂`. -/
theorem symplecticDualBlock_mul_inv {R : Type*} [CommRing R] {ν₁ ν₂ : R} (hν : ν₁ * ν₂ = 1)
    {X Y : Matrix (Fin 2) (Fin 2) R} (hXY : X.transpose * Y.transpose = 1) :
    symplecticDualBlock ν₁ X * symplecticDualBlock ν₂ Y = 1 := by
  rw [symplecticDualBlock, symplecticDualBlock, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hν,
    one_smul]
  calc antidiag2 R * X.transpose * antidiag2 R * (antidiag2 R * Y.transpose * antidiag2 R)
      = antidiag2 R * X.transpose * (antidiag2 R * antidiag2 R) * Y.transpose * antidiag2 R := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [antidiag2_mul_self, Matrix.mul_one, Matrix.mul_assoc _ _ Y.transpose, hXY,
          Matrix.mul_one, antidiag2_mul_self]

/-- Symplectic contragredient `GL₂(R)` unit homomorphism `g ↦ ν(g) J₂ (A(g)⁻¹)ᵀ J₂`. -/
@[expose]
def symplecticDualUnits {G R : Type*} [Monoid G] [CommRing R]
    (ν : G →* Rˣ) (A : G →* (Matrix (Fin 2) (Fin 2) R)ˣ) :
    G →* (Matrix (Fin 2) (Fin 2) R)ˣ where
  toFun g :=
    { val := symplecticDualBlock (ν g).val (A g)⁻¹.val
      inv := symplecticDualBlock (ν g)⁻¹.val (A g).val
      val_inv := symplecticDualBlock_mul_inv (Units.mul_inv (ν g))
        (by rw [← transpose_mul, Units.mul_inv, transpose_one])
      inv_val := symplecticDualBlock_mul_inv (Units.inv_mul (ν g))
        (by rw [← transpose_mul, Units.inv_mul, transpose_one]) }
  map_one' := Units.ext <| by simp [symplecticDualBlock]
  map_mul' g h := Units.ext <| by
    simp only [Units.val_mul, symplecticDualBlock, map_mul, _root_.mul_inv_rev, transpose_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [mul_comm (ν h).val (ν g).val]
    congr 1
    calc antidiag2 R * (((A g)⁻¹.val).transpose * ((A h)⁻¹.val).transpose) * antidiag2 R
        = antidiag2 R * ((A g)⁻¹.val).transpose * (antidiag2 R * antidiag2 R) *
            ((A h)⁻¹.val).transpose * antidiag2 R := by
          rw [antidiag2_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]

/-- Discrete `G`-module carrier on `2 × 2` upper-right blocks with adjoint action
`g • X = A(g) X D(g)⁻¹`. -/
@[ext]
structure UpperBlockModule {G R : Type*} [Monoid G] [CommRing R]
    (A : G →* (Matrix (Fin 2) (Fin 2) R)ˣ) (ν : G →* Rˣ) where
  /-- Underlying `2 × 2` matrix over `R`. -/
  val : Matrix (Fin 2) (Fin 2) R

/-- Discrete `G`-module carrier on the rank-three symmetric Panchishkin submodule `𝔫_Sp(R)`. -/
@[ext]
structure PanchishkinBlockModule {G R : Type*} [Monoid G] [CommRing R]
    (A : G →* (Matrix (Fin 2) (Fin 2) R)ˣ) (ν : G →* Rˣ) where
  /-- Underlying symmetric `2 × 2` matrix in `siegelUnipotentSubmodule R`. -/
  val : ↥(siegelUnipotentSubmodule R)

section BlockModules

variable {G R : Type*} [Monoid G] [CommRing R]
  (A : G →* (Matrix (Fin 2) (Fin 2) R)ˣ) (ν : G →* Rˣ)

instance : Zero (UpperBlockModule A ν) := ⟨⟨0⟩⟩
instance : Add (UpperBlockModule A ν) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance : Neg (UpperBlockModule A ν) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance : Sub (UpperBlockModule A ν) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance : SMul ℕ (UpperBlockModule A ν) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
instance : SMul ℤ (UpperBlockModule A ν) := ⟨fun z x ↦ ⟨z • x.val⟩⟩

instance : AddCommGroup (UpperBlockModule A ν) :=
  Function.Injective.addCommGroup UpperBlockModule.val (fun _ _ ↦ UpperBlockModule.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : TopologicalSpace (UpperBlockModule A ν) := ⊥
instance : DiscreteTopology (UpperBlockModule A ν) := ⟨rfl⟩

instance : SMul G (UpperBlockModule A ν) :=
  ⟨fun g x ↦ ⟨(A g).val * x.val * (symplecticDualUnits ν A g)⁻¹.val⟩⟩

instance : DistribMulAction G (UpperBlockModule A ν) where
  one_smul x := UpperBlockModule.ext <| by
    change (A 1).val * x.val * (symplecticDualUnits ν A 1)⁻¹.val = x.val
    simp only [map_one, inv_one, Units.val_one, Matrix.one_mul, Matrix.mul_one]
  mul_smul g h x := UpperBlockModule.ext <| by
    change (A (g * h)).val * x.val * (symplecticDualUnits ν A (g * h))⁻¹.val =
      (A g).val * ((A h).val * x.val * (symplecticDualUnits ν A h)⁻¹.val) *
        (symplecticDualUnits ν A g)⁻¹.val
    simp only [map_mul, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
  smul_zero g := UpperBlockModule.ext <| by
    change (A g).val * 0 * (symplecticDualUnits ν A g)⁻¹.val = 0
    simp only [Matrix.mul_zero, Matrix.zero_mul]
  smul_add g x y := UpperBlockModule.ext <| by
    change (A g).val * (x.val + y.val) * (symplecticDualUnits ν A g)⁻¹.val =
      (A g).val * x.val * (symplecticDualUnits ν A g)⁻¹.val +
        (A g).val * y.val * (symplecticDualUnits ν A g)⁻¹.val
    rw [Matrix.mul_add, Matrix.add_mul]

instance [TopologicalSpace G] [DiscreteTopology G] :
    ContinuousSMul G (UpperBlockModule A ν) := ⟨continuous_of_discreteTopology⟩

/-- The symplectic adjoint action `X ↦ A(g) X D(g)⁻¹` preserves `siegelUnipotentSubmodule R`. -/
theorem smul_mem_siegelUnipotentSubmodule (g : G) {X : Matrix (Fin 2) (Fin 2) R}
    (hX : X ∈ siegelUnipotentSubmodule R) :
    (A g).val * X * (symplecticDualUnits ν A g)⁻¹.val ∈ siegelUnipotentSubmodule R := by
  change (antidiag2 R * ((A g).val * X * (symplecticDualUnits ν A g)⁻¹.val)).transpose = _
  have hDinv : (symplecticDualUnits ν A g)⁻¹.val =
      (ν g)⁻¹.val • (antidiag2 R * ((A g).val).transpose * antidiag2 R) := rfl
  have hJA : antidiag2 R * (A g).val =
      (ν g).val • (((symplecticDualUnits ν A g)⁻¹.val).transpose * antidiag2 R) := by
    rw [hDinv, transpose_smul, transpose_mul, transpose_mul, antidiag2_transpose,
      transpose_transpose, Matrix.smul_mul, smul_smul, Units.mul_inv, one_smul]
    simp only [Matrix.mul_assoc, antidiag2_mul_self, Matrix.mul_one]
  have hprod : antidiag2 R * ((A g).val * X * (symplecticDualUnits ν A g)⁻¹.val) =
      (ν g).val • (((symplecticDualUnits ν A g)⁻¹.val).transpose * (antidiag2 R * X) *
        (symplecticDualUnits ν A g)⁻¹.val) := by
    calc antidiag2 R * ((A g).val * X * (symplecticDualUnits ν A g)⁻¹.val)
        = (antidiag2 R * (A g).val) * X * (symplecticDualUnits ν A g)⁻¹.val := by
          simp only [Matrix.mul_assoc]
      _ = (ν g).val • (((symplecticDualUnits ν A g)⁻¹.val).transpose * (antidiag2 R * X) *
            (symplecticDualUnits ν A g)⁻¹.val) := by
          rw [hJA, Matrix.smul_mul, Matrix.smul_mul]
          congr 1
          simp only [Matrix.mul_assoc]
  rw [hprod, transpose_smul, transpose_mul, transpose_mul, transpose_transpose, hX]
  congr 1
  simp only [Matrix.mul_assoc]

instance : Zero (PanchishkinBlockModule A ν) := ⟨⟨0⟩⟩
instance : Add (PanchishkinBlockModule A ν) :=
  ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance : Neg (PanchishkinBlockModule A ν) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance : Sub (PanchishkinBlockModule A ν) :=
  ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance : SMul ℕ (PanchishkinBlockModule A ν) :=
  ⟨fun n x ↦ ⟨n • x.val⟩⟩
instance : SMul ℤ (PanchishkinBlockModule A ν) :=
  ⟨fun z x ↦ ⟨z • x.val⟩⟩

instance : AddCommGroup (PanchishkinBlockModule A ν) :=
  Function.Injective.addCommGroup PanchishkinBlockModule.val
    (fun _ _ ↦ PanchishkinBlockModule.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance :
    TopologicalSpace (PanchishkinBlockModule A ν) := ⊥
instance :
    DiscreteTopology (PanchishkinBlockModule A ν) := ⟨rfl⟩

instance : SMul G (PanchishkinBlockModule A ν) :=
  ⟨fun g x ↦ ⟨⟨(A g).val * x.val.1 * (symplecticDualUnits ν A g)⁻¹.val,
    smul_mem_siegelUnipotentSubmodule A ν g x.val.2⟩⟩⟩

instance :
    DistribMulAction G (PanchishkinBlockModule A ν) where
  one_smul x := PanchishkinBlockModule.ext <| Subtype.ext <| by
    change (A 1).val * x.val.1 * (symplecticDualUnits ν A 1)⁻¹.val = x.val.1
    simp only [map_one, inv_one, Units.val_one, Matrix.one_mul, Matrix.mul_one]
  mul_smul g h x := PanchishkinBlockModule.ext <| Subtype.ext <| by
    change (A (g * h)).val * x.val.1 * (symplecticDualUnits ν A (g * h))⁻¹.val =
      (A g).val * ((A h).val * x.val.1 * (symplecticDualUnits ν A h)⁻¹.val) *
        (symplecticDualUnits ν A g)⁻¹.val
    simp only [map_mul, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
  smul_zero g := PanchishkinBlockModule.ext <| Subtype.ext <| by
    change (A g).val * 0 * (symplecticDualUnits ν A g)⁻¹.val = 0
    simp only [Matrix.mul_zero, Matrix.zero_mul]
  smul_add g x y := PanchishkinBlockModule.ext <| Subtype.ext <| by
    change (A g).val * (x.val.1 + y.val.1) * (symplecticDualUnits ν A g)⁻¹.val =
      (A g).val * x.val.1 * (symplecticDualUnits ν A g)⁻¹.val +
        (A g).val * y.val.1 * (symplecticDualUnits ν A g)⁻¹.val
    rw [Matrix.mul_add, Matrix.add_mul]

instance [TopologicalSpace G] [DiscreteTopology G] :
    ContinuousSMul G (PanchishkinBlockModule A ν) := ⟨continuous_of_discreteTopology⟩

/-- Equivariant inclusion `PanchishkinBlockModule A ν →+[G] UpperBlockModule A ν`. -/
@[expose]
def panchishkinBlockIncl : PanchishkinBlockModule A ν →+[G] UpperBlockModule A ν where
  toFun x := ⟨x.val.1⟩
  map_zero' := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Non-abelian upper-block `1`-cocycle relation `B(g h) = A(g) B(h) + B(g) D(h)`. -/
@[expose]
def IsUpperBlockCocycle (B : G → Matrix (Fin 2) (Fin 2) R) : Prop :=
  ∀ g h : G, B (g * h) = (A g).val * B h + B g * (symplecticDualUnits ν A h).val

/-- Pointwise symplectic similitude condition `M(g)ᵀ Ω₄ M(g) = ν(g) Ω₄` for
`M(g) = [[A(g), B(g)], [0, D(g)]]`. -/
@[expose]
def PreservesSymplecticOmega4 (B : G → Matrix (Fin 2) (Fin 2) R) : Prop :=
  ∀ g : G, (upperSymplecticMat4 (A g).val (B g) (symplecticDualUnits ν A g).val).transpose *
    omega4Matrix R * upperSymplecticMat4 (A g).val (B g) (symplecticDualUnits ν A g).val =
    (ν g).val • omega4Matrix R

/-- Extracts a continuous `1`-cocycle in `Z¹(G, UpperBlockModule A ν)` from `B : G → M₂(R)`
satisfying `IsUpperBlockCocycle A ν B`. -/
@[expose]
def extractUpperCocycle [TopologicalSpace G] [DiscreteTopology G]
    (B : G → Matrix (Fin 2) (Fin 2) R) (hcoc : IsUpperBlockCocycle A ν B) :
    Z1 G (UpperBlockModule A ν) :=
  ⟨fun g ↦ ⟨B g * (symplecticDualUnits ν A g)⁻¹.val⟩,
    mem_Z1_iff.mpr ⟨continuous_of_discreteTopology, fun g h ↦ UpperBlockModule.ext <| by
      change B (g * h) * (symplecticDualUnits ν A (g * h))⁻¹.val =
        (A g).val * (B h * (symplecticDualUnits ν A h)⁻¹.val) *
          (symplecticDualUnits ν A g)⁻¹.val + B g * (symplecticDualUnits ν A g)⁻¹.val
      rw [hcoc g h, map_mul, _root_.mul_inv_rev, Units.val_mul, Matrix.add_mul]
      simp only [Matrix.mul_assoc, Units.mul_inv_cancel_left]⟩⟩

/-- Normalizing a symplectic upper block `B` on the right by `D(g)⁻¹` lands inside
`siegelUnipotentSubmodule R`. -/
theorem normalized_mem_siegelUnipotent {B : Matrix (Fin 2) (Fin 2) R} (g : G)
    (hsymp : (upperSymplecticMat4 (A g).val B (symplecticDualUnits ν A g).val).transpose *
      omega4Matrix R * upperSymplecticMat4 (A g).val B (symplecticDualUnits ν A g).val =
      (ν g).val • omega4Matrix R) :
    B * (symplecticDualUnits ν A g)⁻¹.val ∈ siegelUnipotentSubmodule R := by
  let D := symplecticDualUnits ν A g
  have hsym := (upperSymplecticMat4_preserves_omega4_iff _ B D.val (ν g).val).mp hsymp |>.2
  change (antidiag2 R * (B * D⁻¹.val)).transpose = antidiag2 R * (B * D⁻¹.val)
  have hB : B = (B * D⁻¹.val) * D.val := by
    simp only [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  have h1 : (D⁻¹.val).transpose * D.val.transpose = 1 := by
    rw [← transpose_mul, Units.mul_inv, transpose_one]
  have hcongr := congrArg (fun X ↦ (D⁻¹.val).transpose * X * D⁻¹.val) hsym
  have hL : (D⁻¹.val).transpose * (D.val.transpose * antidiag2 R * B).transpose * D⁻¹.val =
      (antidiag2 R * (B * D⁻¹.val)).transpose := by
    conv_lhs => rw [hB]
    have htr : (D.val.transpose * antidiag2 R * (B * D⁻¹.val * D.val)).transpose =
        D.val.transpose * (antidiag2 R * (B * D⁻¹.val)).transpose * D.val := by
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [htr]
    calc (D⁻¹.val).transpose * (D.val.transpose * (antidiag2 R * (B * D⁻¹.val)).transpose * D.val) *
          D⁻¹.val
        = ((D⁻¹.val).transpose * D.val.transpose) *
            (antidiag2 R * (B * D⁻¹.val)).transpose * (D.val * D⁻¹.val) := by
          simp only [Matrix.mul_assoc]
      _ = (antidiag2 R * (B * D⁻¹.val)).transpose := by
          rw [h1, Units.mul_inv, Matrix.one_mul, Matrix.mul_one]
  have hR : (D⁻¹.val).transpose * (D.val.transpose * antidiag2 R * B) * D⁻¹.val =
      antidiag2 R * (B * D⁻¹.val) := by
    calc (D⁻¹.val).transpose * (D.val.transpose * antidiag2 R * B) * D⁻¹.val
        = ((D⁻¹.val).transpose * D.val.transpose) * (antidiag2 R * (B * D⁻¹.val)) := by
          simp only [Matrix.mul_assoc]
      _ = antidiag2 R * (B * D⁻¹.val) := by rw [h1, Matrix.one_mul]
  exact hL.symm.trans (hcongr.trans hR)

/-- Extracts a continuous `1`-cocycle in `Z¹(G, PanchishkinBlockModule A ν)` from any symplectic
upper-block representation. -/
@[expose]
def extractPanchishkinCocycle [TopologicalSpace G] [DiscreteTopology G]
    (B : G → Matrix (Fin 2) (Fin 2) R) (hcoc : IsUpperBlockCocycle A ν B)
    (hsymp : PreservesSymplecticOmega4 A ν B) : Z1 G (PanchishkinBlockModule A ν) :=
  ⟨fun g ↦ ⟨⟨B g * (symplecticDualUnits ν A g)⁻¹.val,
    normalized_mem_siegelUnipotent A ν g (hsymp g)⟩⟩,
    mem_Z1_iff.mpr ⟨continuous_of_discreteTopology, fun g h ↦ PanchishkinBlockModule.ext <|
      Subtype.ext <| congrArg UpperBlockModule.val
        ((mem_Z1_iff.mp (extractUpperCocycle A ν B hcoc).2).2 g h)⟩⟩

/-- **Faithful Injection Modulo Symplectic Coboundaries into `H¹`**: two symplectic upper-block
cocycles `B₁, B₂` represent the same cohomology class in `H¹(G, PanchishkinBlockModule A ν)` if and
only if they differ by `S D(g) - A(g) S` with `S ∈ siegelUnipotentSubmodule R`. -/
theorem extractPanchishkinCocycle_eq_iff_coboundary [TopologicalSpace G] [DiscreteTopology G]
    (B₁ B₂ : G → Matrix (Fin 2) (Fin 2) R)
    (hcoc₁ : IsUpperBlockCocycle A ν B₁) (hsymp₁ : PreservesSymplecticOmega4 A ν B₁)
    (hcoc₂ : IsUpperBlockCocycle A ν B₂) (hsymp₂ : PreservesSymplecticOmega4 A ν B₂) :
    (extractPanchishkinCocycle A ν B₁ hcoc₁ hsymp₁ : H1 G (PanchishkinBlockModule A ν)) =
        (extractPanchishkinCocycle A ν B₂ hcoc₂ hsymp₂ : H1 G (PanchishkinBlockModule A ν)) ↔
      ∃ S ∈ siegelUnipotentSubmodule R, ∀ g : G,
        B₁ g - B₂ g = S * (symplecticDualUnits ν A g).val - (A g).val * S := by
  rw [H1pi_eq_iff, mem_B1_iff]
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨-m.val.1, Submodule.neg_mem _ m.val.2, fun g ↦ ?_⟩,
    fun ⟨S, hS, hdiff⟩ ↦ ⟨⟨⟨-S, Submodule.neg_mem _ hS⟩⟩, fun g ↦ ?_⟩⟩
  · have hg := congrArg (fun z : PanchishkinBlockModule A ν ↦ z.val.1) (hm g)
    change (A g).val * m.val.1 * (symplecticDualUnits ν A g)⁻¹.val - m.val.1 =
      B₁ g * (symplecticDualUnits ν A g)⁻¹.val - B₂ g * (symplecticDualUnits ν A g)⁻¹.val at hg
    have hmul := congrArg (· * (symplecticDualUnits ν A g).val) hg
    simp only [Matrix.sub_mul, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one] at hmul
    rw [← hmul, Matrix.neg_mul, Matrix.mul_neg]
    abel
  · refine PanchishkinBlockModule.ext (Subtype.ext ?_)
    change (A g).val * (-S) * (symplecticDualUnits ν A g)⁻¹.val - (-S) =
      B₁ g * (symplecticDualUnits ν A g)⁻¹.val - B₂ g * (symplecticDualUnits ν A g)⁻¹.val
    have hmul := congrArg (· * (symplecticDualUnits ν A g)⁻¹.val) (hdiff g)
    simp only [Matrix.sub_mul, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] at hmul
    rw [hmul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    abel

end BlockModules

end SymplecticBlockCocycle

/-! ### 3. Self-Dual Greenberg–Bloch–Kato Local Conditions and Selmer Functoriality -/

section BlochKatoSelmer

/-- Bi-additive local Tate / cup-product pairing on an abelian cohomology group `X` with values in
a coefficient ring `A`. -/
@[ext]
structure LocalTatePairing (X A : Type*) [AddCommGroup X] [CommRing A] where
  /-- Underlying bi-additive pairing `X →+ X →+ A`. -/
  pairing : X →+ X →+ A

/-- Right orthogonal complement `L⊥ = {y ∈ X | ∀ x ∈ L, P(x, y) = 0}` of a local condition
subgroup `L ≤ X`. -/
@[expose]
def LocalTatePairing.orthogonal {X A : Type*} [AddCommGroup X] [CommRing A]
    (P : LocalTatePairing X A) (L : AddSubgroup X) : AddSubgroup X where
  carrier := {y | ∀ x ∈ L, P.pairing x y = 0}
  zero_mem' x _ := map_zero (P.pairing x)
  add_mem' {y₁ y₂} hy₁ hy₂ x hx := by rw [map_add, hy₁ x hx, hy₂ x hx, add_zero]
  neg_mem' {y} hy x hx := by rw [map_neg, hy x hx, neg_zero]

/-- Lagrangian self-orthogonality `L⊥ = L` of a local condition subgroup `L ≤ X`. -/
@[expose]
def LocalTatePairing.IsLagrangian {X A : Type*} [AddCommGroup X] [CommRing A]
    (P : LocalTatePairing X A) (L : AddSubgroup X) : Prop :=
  P.orthogonal L = L

/-- Every Lagrangian local condition subgroup `L` (`L⊥ = L`) is isotropic and maximally isotropic
among all self-orthogonal subgroups containing `L`. -/
theorem LocalTatePairing.IsLagrangian.maximal_isotropic {X A : Type*} [AddCommGroup X] [CommRing A]
    {P : LocalTatePairing X A} {L : AddSubgroup X} (hL : P.IsLagrangian L) :
    (∀ x ∈ L, ∀ y ∈ L, P.pairing x y = 0) ∧
      ∀ L' : AddSubgroup X, L ≤ L' → (∀ x ∈ L', ∀ y ∈ L', P.pairing x y = 0) → L' = L := by
  refine ⟨fun x hx y hy ↦ (show y ∈ P.orthogonal L from hL.symm ▸ hy) x hx,
    fun L' hLL' hiso ↦ le_antisymm (fun y hy ↦ ?_) hLL'⟩
  rw [← hL]
  exact fun x hx ↦ hiso x (hLL' hx) y hy

section SelfDualSelmer

variable {G M : Type*} [Monoid G] [TopologicalSpace G] [AddCommGroup M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [DistribMulAction G M] [ContinuousSMul G M]
  {ι : Type*} {H : ι → Type*} [∀ i, Monoid (H i)] [∀ i, TopologicalSpace (H i)]
  {N : ι → Type*} [∀ i, AddCommGroup (N i)] [∀ i, TopologicalSpace (N i)]
  [∀ i, IsTopologicalAddGroup (N i)] [∀ i, DistribMulAction (H i) (N i)]
  [∀ i, ContinuousSMul (H i) (N i)] {A : Type*} [CommRing A]

/-- Dual Selmer structure obtained by replacing each local condition `L_i` with `L_i⊥`. -/
@[expose]
def dualSelmerStructure (𝓕 : SelmerStructure G M H N)
    (P : ∀ i, LocalTatePairing (H1 (H i) (N i)) A) : SelmerStructure G M H N where
  groupHom := 𝓕.groupHom
  coeffHom := 𝓕.coeffHom
  continuous_coeffHom := 𝓕.continuous_coeffHom
  coeffHom_smul := 𝓕.coeffHom_smul
  localCondition i := (P i).orthogonal (𝓕.localCondition i)

/-- Predicate asserting that every local condition of `𝓕` is Lagrangian with respect to `P`. -/
@[expose]
def IsSelfDualSelmerStructure (𝓕 : SelmerStructure G M H N)
    (P : ∀ i, LocalTatePairing (H1 (H i) (N i)) A) : Prop :=
  ∀ i, (P i).IsLagrangian (𝓕.localCondition i)

/-- When `𝓕` is locally Lagrangian at all places, `(dualSelmerStructure 𝓕 P).selmerGroup` equals
`𝓕.selmerGroup`. -/
theorem dualSelmerStructure_selmerGroup_eq (𝓕 : SelmerStructure G M H N)
    (P : ∀ i, LocalTatePairing (H1 (H i) (N i)) A) (hSD : IsSelfDualSelmerStructure 𝓕 P) :
    (dualSelmerStructure 𝓕 P).selmerGroup = 𝓕.selmerGroup := by
  have hloc_eq : ∀ i, (dualSelmerStructure 𝓕 P).localization i = 𝓕.localization i := fun i ↦ by
    rw [SelmerStructure.localization_eq_explicitMap1, SelmerStructure.localization_eq_explicitMap1]
    rfl
  ext c
  rw [SelmerStructure.mem_selmerGroup_iff, SelmerStructure.mem_selmerGroup_iff]
  exact forall_congr' fun i ↦ by
    rw [hloc_eq i]
    change _ ∈ (P i).orthogonal (𝓕.localCondition i) ↔ _
    rw [hSD i]

/-- Any two global Selmer classes of a self-dual Selmer structure are mutually orthogonal at every
place `i`. -/
theorem dualSelmerStructure_local_ortho (𝓕 : SelmerStructure G M H N)
    (P : ∀ i, LocalTatePairing (H1 (H i) (N i)) A) (hSD : IsSelfDualSelmerStructure 𝓕 P)
    {c₁ c₂ : H1 G M} (hc₁ : c₁ ∈ 𝓕.selmerGroup) (hc₂ : c₂ ∈ 𝓕.selmerGroup) (i : ι) :
    (P i).pairing (𝓕.localization i c₁) (𝓕.localization i c₂) = 0 :=
  (hSD i).maximal_isotropic.1 _ ((SelmerStructure.mem_selmerGroup_iff 𝓕).mp hc₁ i) _
    ((SelmerStructure.mem_selmerGroup_iff 𝓕).mp hc₂ i)

end SelfDualSelmer

section Functoriality

variable {G : Type*} [Monoid G] [TopologicalSpace G]
  {ι : Type*} {H : ι → Type*} [∀ i, Monoid (H i)] [∀ i, TopologicalSpace (H i)]
  {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [TopologicalSpace M₁] [IsTopologicalAddGroup M₁]
  [DistribMulAction G M₁] [ContinuousSMul G M₁] [AddCommGroup M₂] [TopologicalSpace M₂]
  [IsTopologicalAddGroup M₂] [DistribMulAction G M₂] [ContinuousSMul G M₂] [AddCommGroup M₃]
  [TopologicalSpace M₃] [IsTopologicalAddGroup M₃] [DistribMulAction G M₃] [ContinuousSMul G M₃]
  {N₁ N₂ N₃ : ι → Type*} [∀ i, AddCommGroup (N₁ i)] [∀ i, TopologicalSpace (N₁ i)]
  [∀ i, IsTopologicalAddGroup (N₁ i)] [∀ i, DistribMulAction (H i) (N₁ i)]
  [∀ i, ContinuousSMul (H i) (N₁ i)] [∀ i, AddCommGroup (N₂ i)] [∀ i, TopologicalSpace (N₂ i)]
  [∀ i, IsTopologicalAddGroup (N₂ i)] [∀ i, DistribMulAction (H i) (N₂ i)]
  [∀ i, ContinuousSMul (H i) (N₂ i)] [∀ i, AddCommGroup (N₃ i)] [∀ i, TopologicalSpace (N₃ i)]
  [∀ i, IsTopologicalAddGroup (N₃ i)] [∀ i, DistribMulAction (H i) (N₃ i)]
  [∀ i, ContinuousSMul (H i) (N₃ i)]

/-- Compatibility of a global equivariant map `f : M₁ →+[G] M₂` and local maps
`f_loc i : N₁ i →+[H i] N₂ i` with Selmer structures `𝓕₁` and `𝓕₂`. -/
@[expose]
def IsCompatibleSelmerMorphism (𝓕₁ : SelmerStructure G M₁ H N₁) (𝓕₂ : SelmerStructure G M₂ H N₂)
    (f : M₁ →+[G] M₂) (f_loc : ∀ i, N₁ i →+[H i] N₂ i) (hf_loc : ∀ i, Continuous (f_loc i)) :
    Prop :=
  (∀ i, 𝓕₁.groupHom i = 𝓕₂.groupHom i) ∧
    (∀ i, (f_loc i).toAddMonoidHom.comp (𝓕₁.coeffHom i) =
      (𝓕₂.coeffHom i).comp f.toAddMonoidHom) ∧
    ∀ i, (𝓕₁.localCondition i).map (explicitCoeff1 (H i) (N₁ i) (f_loc i) (hf_loc i)) ≤
      𝓕₂.localCondition i

private lemma localization_explicitCoeff1_comm
    (𝓕₁ : SelmerStructure G M₁ H N₁) (𝓕₂ : SelmerStructure G M₂ H N₂)
    (f : M₁ →+[G] M₂) (hf : Continuous f) (f_loc : ∀ i, N₁ i →+[H i] N₂ i)
    (hf_loc : ∀ i, Continuous (f_loc i))
    (hcompat : IsCompatibleSelmerMorphism 𝓕₁ 𝓕₂ f f_loc hf_loc) (i : ι) (x : H1 G M₁) :
    𝓕₂.localization i (explicitCoeff1 G M₁ f hf x) =
      explicitCoeff1 (H i) (N₁ i) (f_loc i) (hf_loc i) (𝓕₁.localization i x) := by
  rw [SelmerStructure.localization_eq_explicitMap1, SelmerStructure.localization_eq_explicitMap1,
    explicitCoeff1_eq_explicitMap1, explicitCoeff1_eq_explicitMap1]
  exact explicitMap1_explicitMap1_of_comp_eq G M₁ G M₂ (ContinuousMonoidHom.id G)
    f.toAddMonoidHom hf (fun g m ↦ f.map_smul g m) (H i) (N₂ i) (𝓕₂.groupHom i) (𝓕₂.coeffHom i)
    (𝓕₂.continuous_coeffHom i) (𝓕₂.coeffHom_smul i) (𝓕₁.groupHom i) (𝓕₁.coeffHom i)
    (𝓕₁.continuous_coeffHom i) (𝓕₁.coeffHom_smul i) (ContinuousMonoidHom.id (H i))
    (f_loc i).toAddMonoidHom (hf_loc i) (fun h n ↦ (f_loc i).map_smul h n)
    (ContinuousMonoidHom.ext fun _ ↦ (hcompat.1 i ▸ rfl)) (hcompat.2.1 i).symm x

/-- Induced global Selmer group homomorphism `𝓕₁.selmerGroup →+ 𝓕₂.selmerGroup` attached to a
compatible `G`-equivariant coefficient map `f : M₁ →+[G] M₂`. -/
@[expose]
def selmerMap (𝓕₁ : SelmerStructure G M₁ H N₁) (𝓕₂ : SelmerStructure G M₂ H N₂)
    (f : M₁ →+[G] M₂) (hf : Continuous f) (f_loc : ∀ i, N₁ i →+[H i] N₂ i)
    (hf_loc : ∀ i, Continuous (f_loc i))
    (hcompat : IsCompatibleSelmerMorphism 𝓕₁ 𝓕₂ f f_loc hf_loc) :
    𝓕₁.selmerGroup →+ 𝓕₂.selmerGroup where
  toFun c := ⟨explicitCoeff1 G M₁ f hf c.1, (SelmerStructure.mem_selmerGroup_iff 𝓕₂).mpr fun i ↦ by
    rw [localization_explicitCoeff1_comm 𝓕₁ 𝓕₂ f hf f_loc hf_loc hcompat i c.1]
    exact hcompat.2.2 i ⟨𝓕₁.localization i c.1, 𝓕₁.localization_mem c i, rfl⟩⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' c₁ c₂ := Subtype.ext (map_add _ c₁.1 c₂.1)

/-- Coercion of `selmerMap` to `H¹(G, M₂)` agrees with `explicitCoeff1`. -/
@[simp]
theorem coe_selmerMap (𝓕₁ : SelmerStructure G M₁ H N₁) (𝓕₂ : SelmerStructure G M₂ H N₂)
    (f : M₁ →+[G] M₂) (hf : Continuous f) (f_loc : ∀ i, N₁ i →+[H i] N₂ i)
    (hf_loc : ∀ i, Continuous (f_loc i))
    (hcompat : IsCompatibleSelmerMorphism 𝓕₁ 𝓕₂ f f_loc hf_loc) (c : 𝓕₁.selmerGroup) :
    (selmerMap 𝓕₁ 𝓕₂ f hf f_loc hf_loc hcompat c : H1 G M₂) = explicitCoeff1 G M₁ f hf c.1 :=
  rfl

/-- Composition preserves `IsCompatibleSelmerMorphism` and induces functorial composition on
`selmerMap`. -/
theorem selmerMap_comp (𝓕₁ : SelmerStructure G M₁ H N₁) (𝓕₂ : SelmerStructure G M₂ H N₂)
    (𝓕₃ : SelmerStructure G M₃ H N₃) (f : M₁ →+[G] M₂) (hf : Continuous f)
    (f_loc : ∀ i, N₁ i →+[H i] N₂ i) (hf_loc : ∀ i, Continuous (f_loc i))
    (h₁ : IsCompatibleSelmerMorphism 𝓕₁ 𝓕₂ f f_loc hf_loc)
    (q : M₂ →+[G] M₃) (hq : Continuous q) (q_loc : ∀ i, N₂ i →+[H i] N₃ i)
    (hq_loc : ∀ i, Continuous (q_loc i))
    (h₂ : IsCompatibleSelmerMorphism 𝓕₂ 𝓕₃ q q_loc hq_loc) :
    have h₁₂ : IsCompatibleSelmerMorphism 𝓕₁ 𝓕₃ (q.comp f) (fun i ↦ (q_loc i).comp (f_loc i))
        (fun i ↦ (hq_loc i).comp (hf_loc i)) :=
      ⟨fun i ↦ (h₁.1 i).trans (h₂.1 i),
        fun i ↦ AddMonoidHom.ext fun x ↦
          (congrArg (q_loc i) (DFunLike.congr_fun (h₁.2.1 i) x)).trans
            (DFunLike.congr_fun (h₂.2.1 i) (f x)),
        fun i _ ⟨y, hy, hx⟩ ↦ hx ▸
          (explicitCoeff1_comp (H i) (N₁ i) (f_loc i) (q_loc i) (hf_loc i) (hq_loc i) ▸
            h₂.2.2 i ⟨_, h₁.2.2 i ⟨y, hy, rfl⟩, rfl⟩)⟩
    selmerMap 𝓕₁ 𝓕₃ (q.comp f) (hq.comp hf) (fun i ↦ (q_loc i).comp (f_loc i))
      (fun i ↦ (hq_loc i).comp (hf_loc i)) h₁₂ =
      (selmerMap 𝓕₂ 𝓕₃ q hq q_loc hq_loc h₂).comp (selmerMap 𝓕₁ 𝓕₂ f hf f_loc hf_loc h₁) := by
  intro h₁₂
  ext c : 2
  exact DFunLike.congr_fun (explicitCoeff1_comp G M₁ f q hf hq) c.1

/-- Strict-pullback Selmer descent and injectivity of `selmerMap` when `explicitCoeff1 G M₁ f hf`
is injective. -/
theorem selmerMap_injective_of_strict (𝓕₁ : SelmerStructure G M₁ H N₁)
    (𝓕₂ : SelmerStructure G M₂ H N₂) (f : M₁ →+[G] M₂) (hf : Continuous f)
    (f_loc : ∀ i, N₁ i →+[H i] N₂ i) (hf_loc : ∀ i, Continuous (f_loc i))
    (hcompat : IsCompatibleSelmerMorphism 𝓕₁ 𝓕₂ f f_loc hf_loc)
    (hstrict : ∀ i (y : H1 (H i) (N₁ i)),
      explicitCoeff1 (H i) (N₁ i) (f_loc i) (hf_loc i) y ∈ 𝓕₂.localCondition i →
        y ∈ 𝓕₁.localCondition i) :
    (∀ x : H1 G M₁, x ∈ 𝓕₁.selmerGroup ↔ explicitCoeff1 G M₁ f hf x ∈ 𝓕₂.selmerGroup) ∧
      (Function.Injective (explicitCoeff1 G M₁ f hf) →
        Function.Injective (selmerMap 𝓕₁ 𝓕₂ f hf f_loc hf_loc hcompat)) := by
  refine ⟨fun x ↦ ?_, fun hinj c₁ c₂ heq ↦ Subtype.ext (hinj (congrArg Subtype.val heq))⟩
  rw [SelmerStructure.mem_selmerGroup_iff, SelmerStructure.mem_selmerGroup_iff]
  refine ⟨fun hx i ↦ ?_, fun hx i ↦ hstrict i (𝓕₁.localization i x) ?_⟩
  · rw [localization_explicitCoeff1_comm 𝓕₁ 𝓕₂ f hf f_loc hf_loc hcompat i x]
    exact hcompat.2.2 i ⟨_, hx i, rfl⟩
  · rw [← localization_explicitCoeff1_comm 𝓕₁ 𝓕₂ f hf f_loc hf_loc hcompat i x]
    exact hx i

/-- **Exactness on Kernels of Selmer-Compatible Sequences**: when `𝓕₁` carries the strict pullback
of the local conditions of `𝓕₂` and `ker(explicitCoeff1 q) = range(explicitCoeff1 f)`, global
Selmer groups satisfy `ker(selmerMap q) = range(selmerMap f)`. -/
theorem selmerMap_ker_eq_range (𝓕₁ : SelmerStructure G M₁ H N₁) (𝓕₂ : SelmerStructure G M₂ H N₂)
    (𝓕₃ : SelmerStructure G M₃ H N₃) (f : M₁ →+[G] M₂) (hf : Continuous f)
    (f_loc : ∀ i, N₁ i →+[H i] N₂ i) (hf_loc : ∀ i, Continuous (f_loc i))
    (h₁ : IsCompatibleSelmerMorphism 𝓕₁ 𝓕₂ f f_loc hf_loc)
    (hstrict : ∀ i (y : H1 (H i) (N₁ i)),
      explicitCoeff1 (H i) (N₁ i) (f_loc i) (hf_loc i) y ∈ 𝓕₂.localCondition i →
        y ∈ 𝓕₁.localCondition i)
    (q : M₂ →+[G] M₃) (hq : Continuous q) (q_loc : ∀ i, N₂ i →+[H i] N₃ i)
    (hq_loc : ∀ i, Continuous (q_loc i)) (h₂ : IsCompatibleSelmerMorphism 𝓕₂ 𝓕₃ q q_loc hq_loc)
    (hexact : (explicitCoeff1 G M₂ q hq).ker = (explicitCoeff1 G M₁ f hf).range) :
    (selmerMap 𝓕₂ 𝓕₃ q hq q_loc hq_loc h₂).ker =
      (selmerMap 𝓕₁ 𝓕₂ f hf f_loc hf_loc h₁).range := by
  have hpull := (selmerMap_injective_of_strict 𝓕₁ 𝓕₂ f hf f_loc hf_loc h₁ hstrict).1
  ext c₂
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
  refine ⟨fun hc₂ ↦ ?_, fun ⟨c₁, hc₁⟩ ↦ ?_⟩
  · have hmem : c₂.1 ∈ (explicitCoeff1 G M₁ f hf).range :=
      hexact ▸ AddMonoidHom.mem_ker.mpr (congrArg Subtype.val hc₂)
    rcases hmem with ⟨x₁, hx₁⟩
    exact ⟨⟨x₁, (hpull x₁).mpr (hx₁ ▸ c₂.2)⟩, Subtype.ext hx₁⟩
  · subst hc₁
    exact Subtype.ext (AddMonoidHom.mem_ker.mp (hexact.symm ▸ ⟨c₁.1, rfl⟩))

end Functoriality

section GreenbergSymplectic

/-- Unramified local condition `ker(H¹(G_v, M_v) → H¹(I_v, M_v))` at a place outside `Σ` with
inertia subgroup `I_v ≤ G_v`. -/
@[expose]
def unramifiedLocalCondition (G_v : Type*) [Group G_v] [TopologicalSpace G_v]
    (M_v : Type*) [AddCommGroup M_v] [TopologicalSpace M_v] [IsTopologicalAddGroup M_v]
    [DistribMulAction G_v M_v] [ContinuousSMul G_v M_v] (I_v : Subgroup G_v) :
    AddSubgroup (H1 G_v M_v) :=
  (explicitRes1 G_v M_v I_v).ker

/-- Greenberg Panchishkin ordinary local condition `range(H¹(G_v, F_v) → H¹(G_v, M_v))` induced by
an equivariant Panchishkin submodule `incl : F_v →+[G_v] M_v`. -/
@[expose]
def panchishkinLocalCondition (G_v : Type*) [Monoid G_v] [TopologicalSpace G_v]
    {F_v M_v : Type*} [AddCommGroup F_v] [TopologicalSpace F_v] [IsTopologicalAddGroup F_v]
    [DistribMulAction G_v F_v] [ContinuousSMul G_v F_v] [AddCommGroup M_v] [TopologicalSpace M_v]
    [IsTopologicalAddGroup M_v] [DistribMulAction G_v M_v] [ContinuousSMul G_v M_v]
    (incl : F_v →+[G_v] M_v) (hincl : Continuous incl) :
    AddSubgroup (H1 G_v M_v) :=
  (explicitCoeff1 G_v F_v incl hincl).range

/-- Disjoint-union local decomposition group family over `ι_unram ⊕ ι_ord`. -/
abbrev LocalPlaceGroup.{u} {ι_unram ι_ord : Type*} (G_unram : ι_unram → Type u)
    (G_ord : ι_ord → Type u) : ι_unram ⊕ ι_ord → Type u
  | Sum.inl v => G_unram v
  | Sum.inr w => G_ord w

section LocalPlaceInstances
universe u v w

instance {ι_unram : Type v} {ι_ord : Type w} {G_unram : ι_unram → Type u}
    {G_ord : ι_ord → Type u} [∀ v, Group (G_unram v)] [∀ w, Group (G_ord w)]
    (i : ι_unram ⊕ ι_ord) : Group (LocalPlaceGroup G_unram G_ord i) :=
  match i with
  | Sum.inl v => inferInstanceAs (Group (G_unram v))
  | Sum.inr w => inferInstanceAs (Group (G_ord w))

instance {ι_unram : Type v} {ι_ord : Type w}
    {G_unram : ι_unram → Type u} {G_ord : ι_ord → Type u} [∀ v, TopologicalSpace (G_unram v)]
    [∀ w, TopologicalSpace (G_ord w)] (i : ι_unram ⊕ ι_ord) :
    TopologicalSpace (LocalPlaceGroup G_unram G_ord i) :=
  match i with
  | Sum.inl v => inferInstanceAs (TopologicalSpace (G_unram v))
  | Sum.inr w => inferInstanceAs (TopologicalSpace (G_ord w))

instance {ι_unram : Type v} {ι_ord : Type w}
    {G_unram : ι_unram → Type u} {G_ord : ι_ord → Type u} [∀ v, TopologicalSpace (G_unram v)]
    [∀ v, DiscreteTopology (G_unram v)] [∀ w, TopologicalSpace (G_ord w)]
    [∀ w, DiscreteTopology (G_ord w)] (i : ι_unram ⊕ ι_ord) :
    DiscreteTopology (LocalPlaceGroup G_unram G_ord i) :=
  match i with
  | Sum.inl v => inferInstanceAs (DiscreteTopology (G_unram v))
  | Sum.inr w => inferInstanceAs (DiscreteTopology (G_ord w))

end LocalPlaceInstances

/-- Combined localization homomorphism `LocalPlaceGroup G_unram G_ord i →ₜ* G`. -/
abbrev localPlaceHom.{u} {G : Type*} [Monoid G] [TopologicalSpace G] {ι_unram ι_ord : Type*}
    {G_unram : ι_unram → Type u} [∀ v, Group (G_unram v)] [∀ v, TopologicalSpace (G_unram v)]
    (loc_unram : ∀ v, G_unram v →ₜ* G)
    {G_ord : ι_ord → Type u} [∀ w, Group (G_ord w)] [∀ w, TopologicalSpace (G_ord w)]
    (loc_ord : ∀ w, G_ord w →ₜ* G) : ∀ i, LocalPlaceGroup G_unram G_ord i →ₜ* G
  | Sum.inl v => loc_unram v
  | Sum.inr w => loc_ord w

/-- Global Greenberg–Bloch–Kato Selmer structure on `UpperBlockModule A ν` indexed by unramified
places `v ∈ ι_unram` (with inertia `I v ≤ G_unram v`) and ordinary places `w ∈ ι_ord` (carrying
the `3`-parameter symmetric Panchishkin local condition `PanchishkinBlockModule`). -/
@[expose]
def greenbergSymplecticSelmer.{u} {G R : Type*} [Group G] [TopologicalSpace G]
    [CommRing R] (A : G →* (Matrix (Fin 2) (Fin 2) R)ˣ) (ν : G →* Rˣ)
    {ι_unram ι_ord : Type*}
    {G_unram : ι_unram → Type u} [∀ v, Group (G_unram v)] [∀ v, TopologicalSpace (G_unram v)]
    [∀ v, DiscreteTopology (G_unram v)]
    (loc_unram : ∀ v, G_unram v →ₜ* G) (I : ∀ v, Subgroup (G_unram v))
    {G_ord : ι_ord → Type u} [∀ w, Group (G_ord w)] [∀ w, TopologicalSpace (G_ord w)]
    [∀ w, DiscreteTopology (G_ord w)] (loc_ord : ∀ w, G_ord w →ₜ* G) :
    SelmerStructure G (UpperBlockModule A ν)
      (LocalPlaceGroup G_unram G_ord)
      (fun i ↦ UpperBlockModule
        (A.comp (localPlaceHom loc_unram loc_ord i : LocalPlaceGroup G_unram G_ord i →* G))
        (ν.comp (localPlaceHom loc_unram loc_ord i : LocalPlaceGroup G_unram G_ord i →* G))) where
  groupHom := localPlaceHom loc_unram loc_ord
  coeffHom _ := { toFun := fun x ↦ ⟨x.val⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  continuous_coeffHom _ := continuous_of_discreteTopology
  coeffHom_smul i := match i with | Sum.inl _ => fun _ _ ↦ rfl | Sum.inr _ => fun _ _ ↦ rfl
  localCondition i := match i with
    | Sum.inl v =>
        unramifiedLocalCondition (G_unram v)
          (UpperBlockModule (A.comp (loc_unram v : G_unram v →* G))
            (ν.comp (loc_unram v : G_unram v →* G))) (I v)
    | Sum.inr w =>
        panchishkinLocalCondition (G_ord w)
          (panchishkinBlockIncl (A.comp (loc_ord w : G_ord w →* G))
            (ν.comp (loc_ord w : G_ord w →* G)))
          continuous_of_discreteTopology

/-- **Ribet–Urban Lattice Construction of Unramified/Ordinary Selmer Classes**: if an upper-block
symplectic congruence representation `M(g) = [[A(g), B(g)], [0, D(g)]]` preserves `Ω₄` up to `ν(g)`
and its upper-right block `B` vanishes on inertia `I_v` at all `v ∈ ι_unram`, then its extracted
`H¹` class lands inside the global Greenberg–Bloch–Kato Selmer group. -/
theorem ribet_urban_cocycle_mem_greenbergSymplecticSelmer.{u}
    {G R : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G] [CommRing R]
    (A : G →* (Matrix (Fin 2) (Fin 2) R)ˣ) (ν : G →* Rˣ)
    {ι_unram ι_ord : Type*}
    {G_unram : ι_unram → Type u} [∀ v, Group (G_unram v)] [∀ v, TopologicalSpace (G_unram v)]
    [∀ v, DiscreteTopology (G_unram v)]
    (loc_unram : ∀ v, G_unram v →ₜ* G) (I : ∀ v, Subgroup (G_unram v))
    {G_ord : ι_ord → Type u} [∀ w, Group (G_ord w)] [∀ w, TopologicalSpace (G_ord w)]
    [∀ w, DiscreteTopology (G_ord w)] (loc_ord : ∀ w, G_ord w →ₜ* G)
    (B : G → Matrix (Fin 2) (Fin 2) R)
    (hcoc : IsUpperBlockCocycle A ν B) (hsymp : PreservesSymplecticOmega4 A ν B)
    (hunram : ∀ v (γ : I v), B (loc_unram v γ.1) = 0) :
    (extractUpperCocycle A ν B hcoc : H1 G (UpperBlockModule A ν)) ∈
      (greenbergSymplecticSelmer A ν loc_unram I loc_ord).selmerGroup := by
  rw [SelmerStructure.mem_selmerGroup_iff]
  rintro (v | w)
  · change explicitRes1 _ _ (I v) ((greenbergSymplecticSelmer A ν loc_unram I loc_ord).localization
      (Sum.inl v) (extractUpperCocycle A ν B hcoc)) = 0
    rw [SelmerStructure.localization_eq_explicitMap1, explicitMap1_mk, explicitRes1_mk,
      H1pi_eq_zero_iff, mem_B1_iff]
    refine ⟨0, fun γ ↦ ?_⟩
    rw [smul_zero, sub_self, cocyclesMap1_apply, cocyclesMap1_apply]
    refine UpperBlockModule.ext ?_
    change 0 = B (loc_unram v γ.1) * (symplecticDualUnits ν A (loc_unram v γ.1))⁻¹.val
    rw [hunram v γ, Matrix.zero_mul]
  · change (greenbergSymplecticSelmer A ν loc_unram I loc_ord).localization (Sum.inr w)
      (extractUpperCocycle A ν B hcoc) ∈
      (explicitCoeff1 (G_ord w) _ (panchishkinBlockIncl _ _) continuous_of_discreteTopology).range
    let Aw := A.comp (loc_ord w : G_ord w →* G)
    let νw := ν.comp (loc_ord w : G_ord w →* G)
    have hcoc_w : IsUpperBlockCocycle Aw νw (fun g₁ ↦ B (loc_ord w g₁)) := fun g₁ g₂ ↦ by
      dsimp only; rw [map_mul (loc_ord w)]; exact hcoc (loc_ord w g₁) (loc_ord w g₂)
    have hsymp_w : PreservesSymplecticOmega4 Aw νw (fun g₁ ↦ B (loc_ord w g₁)) :=
      fun g₁ ↦ hsymp (loc_ord w g₁)
    refine ⟨(extractPanchishkinCocycle Aw νw (fun g₁ ↦ B (loc_ord w g₁)) hcoc_w hsymp_w :
      H1 (G_ord w) (PanchishkinBlockModule Aw νw)), ?_⟩
    rw [explicitCoeff1_mk, SelmerStructure.localization_eq_explicitMap1, explicitMap1_mk]
    refine congrArg (H1pi _ _) (Subtype.ext (funext fun g₁ ↦ ?_))
    let 𝓕₀ := greenbergSymplecticSelmer A ν loc_unram I loc_ord
    exact (cocyclesMap1_apply _ _ _ _ _ _ _ _ _ g₁).trans
      (cocyclesMap1_apply _ _ _ _ (𝓕₀.groupHom (Sum.inr w)) (𝓕₀.coeffHom (Sum.inr w))
        (𝓕₀.continuous_coeffHom (Sum.inr w)) (𝓕₀.coeffHom_smul (Sum.inr w))
        (extractUpperCocycle A ν B hcoc) g₁).symm

end GreenbergSymplectic

end BlochKatoSelmer

/-! ### 4. Explicit Sharpness Constructions on `Multiplicative ℤ` -/

section SharpnessConstructions

/-- Explicit symplectic upper-right `2 × 2` block `g ↦ (toAdd g) • I₂` on `Multiplicative ℤ`. -/
@[expose]
def symplecticZBlock (R : Type*) [CommRing R] (g : Multiplicative ℤ) :
    Matrix (Fin 2) (Fin 2) R :=
  ((Multiplicative.toAdd g : ℤ) : R) • 1

/-- Explicit non-symplectic upper-right `2 × 2` block `g ↦ [[toAdd g, 0], [0, 0]]` on
`Multiplicative ℤ` violating the `(0, 2)`–`(1, 3)` Bellaïche–Chenevier symmetry relation. -/
@[expose]
def asymmetricZBlock (R : Type*) [CommRing R] (g : Multiplicative ℤ) :
    Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then ((Multiplicative.toAdd g : ℤ) : R) else 0

section ConcreteZ

private lemma symplecticDualUnits_triv {R : Type*} [CommRing R] (g : Multiplicative ℤ) :
    symplecticDualUnits (1 : Multiplicative ℤ →* Rˣ)
      (1 : Multiplicative ℤ →* (Matrix (Fin 2) (Fin 2) R)ˣ) g = 1 := by
  ext : 1
  simp [symplecticDualUnits, symplecticDualBlock]

private lemma smul_triv_upper {R : Type*} [CommRing R] (g : Multiplicative ℤ)
    (x : UpperBlockModule (1 : Multiplicative ℤ →* (Matrix (Fin 2) (Fin 2) R)ˣ)
      (1 : Multiplicative ℤ →* Rˣ)) : g • x = x := by
  ext : 1
  change (1 : Matrix (Fin 2) (Fin 2) R) * x.val *
    (symplecticDualUnits (1 : Multiplicative ℤ →* Rˣ)
      (1 : Multiplicative ℤ →* (Matrix (Fin 2) (Fin 2) R)ˣ) g)⁻¹.val = x.val
  rw [symplecticDualUnits_triv, inv_one, Units.val_one, Matrix.one_mul, Matrix.mul_one]

/-- `symplecticZBlock R` satisfies the upper-block `1`-cocycle law for the trivial diagonal
characters on `Multiplicative ℤ`. -/
theorem isUpperBlockCocycle_symplecticZBlock (R : Type*) [CommRing R] :
    IsUpperBlockCocycle (1 : Multiplicative ℤ →* (Matrix (Fin 2) (Fin 2) R)ˣ)
      (1 : Multiplicative ℤ →* Rˣ) (symplecticZBlock R) := fun g h ↦ by
  rw [symplecticDualUnits_triv]
  simp only [MonoidHom.one_apply, Units.val_one, Matrix.one_mul, Matrix.mul_one, symplecticZBlock,
    toAdd_mul, Int.cast_add, add_smul]
  abel

/-- `asymmetricZBlock R` satisfies the upper-block `1`-cocycle law for the trivial diagonal
characters on `Multiplicative ℤ`. -/
theorem isUpperBlockCocycle_asymmetricZBlock (R : Type*) [CommRing R] :
    IsUpperBlockCocycle (1 : Multiplicative ℤ →* (Matrix (Fin 2) (Fin 2) R)ˣ)
      (1 : Multiplicative ℤ →* Rˣ) (asymmetricZBlock R) := fun g h ↦ by
  rw [symplecticDualUnits_triv]
  simp only [MonoidHom.one_apply, Units.val_one, Matrix.one_mul, Matrix.mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [asymmetricZBlock, toAdd_mul, Int.cast_add, add_comm]

/-- Over any nontrivial commutative ring `R`, `symplecticZBlock R` defines a genuine symplectic
block-upper-triangular representation on `Multiplicative ℤ` whose `H¹` class is non-zero (not a
coboundary) and belongs to the global Greenberg–Bloch–Kato Selmer group. -/
theorem symplecticZBlock_mem_selmer_and_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    let c : H1 (Multiplicative ℤ)
      (UpperBlockModule (1 : Multiplicative ℤ →* (Matrix (Fin 2) (Fin 2) R)ˣ)
        (1 : Multiplicative ℤ →* Rˣ)) :=
      ↑(extractUpperCocycle 1 1 (symplecticZBlock R) (isUpperBlockCocycle_symplecticZBlock R))
    let 𝓕 := greenbergSymplecticSelmer (1 : Multiplicative ℤ →* (Matrix (Fin 2) (Fin 2) R)ˣ)
      (1 : Multiplicative ℤ →* Rˣ)
      (fun _ : Unit ↦ ContinuousMonoidHom.id (Multiplicative ℤ)) (fun _ ↦ ⊥)
      (fun _ : Unit ↦ ContinuousMonoidHom.id (Multiplicative ℤ))
    PreservesSymplecticOmega4 (1 : Multiplicative ℤ →* (Matrix (Fin 2) (Fin 2) R)ˣ)
        (1 : Multiplicative ℤ →* Rˣ) (symplecticZBlock R) ∧
      c ≠ 0 ∧ c ∈ 𝓕.selmerGroup := by
  intro c 𝓕
  have hsymp : PreservesSymplecticOmega4 (1 : Multiplicative ℤ →* (Matrix (Fin 2) (Fin 2) R)ˣ)
      (1 : Multiplicative ℤ →* Rˣ) (symplecticZBlock R) := fun g ↦ by
    rw [symplecticDualUnits_triv]
    simp only [MonoidHom.one_apply, Units.val_one, one_smul]
    exact (unitriangularMat4_symplectic_iff (symplecticZBlock R g)).mpr
      (mem_siegelUnipotentSubmodule_iff.mpr rfl)
  refine ⟨hsymp, fun hc0 ↦ ?_, ribet_urban_cocycle_mem_greenbergSymplecticSelmer 1 1 _ _ _
    (symplecticZBlock R) (isUpperBlockCocycle_symplecticZBlock R) hsymp fun _ γ ↦ ?_⟩
  · dsimp only [c] at hc0
    rw [H1pi_eq_zero_iff, B1_eq_bot_of_smul_eq_self smul_triv_upper, AddSubgroup.mem_bot] at hc0
    have h1 := congrArg (fun f ↦ (f (Multiplicative.ofAdd 1)).val 0 0) hc0
    simp only [extractUpperCocycle, symplecticDualUnits_triv, inv_one, Units.val_one,
      Matrix.mul_one, symplecticZBlock, toAdd_ofAdd, Int.cast_one, one_smul, Matrix.one_apply_eq,
      Pi.zero_apply] at h1
    exact one_ne_zero h1
  · have hγ : γ.1 = 1 := Subgroup.mem_bot.mp γ.2
    simp only [ContinuousMonoidHom.coe_id, id_eq, hγ, symplecticZBlock, toAdd_one, Int.cast_zero,
      zero_smul]

/-- Over any nontrivial commutative ring `R`, `asymmetricZBlock R` satisfies the exact upper-block
`1`-cocycle law on `Multiplicative ℤ` while violating `(0, 2)`–`(1, 3)` symmetry at `ofAdd 1`,
failing to preserve `Ω₄`, and yielding an `H¹` class outside the Greenberg–Bloch–Kato Selmer
group. -/
theorem asymmetricZBlock_not_symplectic_and_not_mem_selmer (R : Type*) [CommRing R]
    [Nontrivial R] :
    let c : H1 (Multiplicative ℤ)
      (UpperBlockModule (1 : Multiplicative ℤ →* (Matrix (Fin 2) (Fin 2) R)ˣ)
        (1 : Multiplicative ℤ →* Rˣ)) :=
      ↑(extractUpperCocycle 1 1 (asymmetricZBlock R) (isUpperBlockCocycle_asymmetricZBlock R))
    let 𝓕 := greenbergSymplecticSelmer (1 : Multiplicative ℤ →* (Matrix (Fin 2) (Fin 2) R)ˣ)
      (1 : Multiplicative ℤ →* Rˣ)
      (fun _ : Unit ↦ ContinuousMonoidHom.id (Multiplicative ℤ)) (fun _ ↦ ⊥)
      (fun _ : Unit ↦ ContinuousMonoidHom.id (Multiplicative ℤ))
    upperSymplecticMat4 1 (asymmetricZBlock R (Multiplicative.ofAdd 1)) 1 0 2 ≠
        upperSymplecticMat4 1 (asymmetricZBlock R (Multiplicative.ofAdd 1)) 1 1 3 ∧
      ¬ PreservesSymplecticOmega4 (1 : Multiplicative ℤ →* (Matrix (Fin 2) (Fin 2) R)ˣ)
          (1 : Multiplicative ℤ →* Rˣ) (asymmetricZBlock R) ∧
      c ∉ 𝓕.selmerGroup := by
  intro c 𝓕
  have h02 : upperSymplecticMat4 1 (asymmetricZBlock R (Multiplicative.ofAdd 1)) 1 0 2 = 1 := by
    have h0 : (finSumFinEquiv (m := 2) (n := 2)).symm 0 = Sum.inl 0 := rfl
    have h2 : (finSumFinEquiv (m := 2) (n := 2)).symm 2 = Sum.inr 0 := rfl
    simp [upperSymplecticMat4, blockMat4, asymmetricZBlock, h0, h2]
  have h13 : upperSymplecticMat4 1 (asymmetricZBlock R (Multiplicative.ofAdd 1)) 1 1 3 = 0 := by
    have h1 : (finSumFinEquiv (m := 2) (n := 2)).symm 1 = Sum.inl 1 := rfl
    have h3 : (finSumFinEquiv (m := 2) (n := 2)).symm 3 = Sum.inr 1 := rfl
    simp [upperSymplecticMat4, blockMat4, asymmetricZBlock, h1, h3]
  have h10 : asymmetricZBlock R (Multiplicative.ofAdd 1) 0 0 = 1 := by simp [asymmetricZBlock]
  have h11 : asymmetricZBlock R (Multiplicative.ofAdd 1) 1 1 = 0 := by simp [asymmetricZBlock]
  refine ⟨by rw [h02, h13]; exact one_ne_zero, fun hpres ↦ ?_, fun hsel ↦ ?_⟩
  · have hg₁ := hpres (Multiplicative.ofAdd 1)
    rw [symplecticDualUnits_triv] at hg₁
    simp only [MonoidHom.one_apply, Units.val_one, one_smul] at hg₁
    have heq := mem_siegelUnipotentSubmodule_iff.mp
      ((unitriangularMat4_symplectic_iff (asymmetricZBlock R (Multiplicative.ofAdd 1))).mp hg₁)
    rw [h10, h11] at heq
    exact one_ne_zero heq
  · dsimp only [c, 𝓕] at hsel
    rcases (SelmerStructure.mem_selmerGroup_iff _).mp hsel (Sum.inr ()) with ⟨x_ord, hx_ord⟩
    obtain ⟨z_ord, rfl⟩ := QuotientAddGroup.mk_surjective x_ord
    rw [explicitCoeff1_mk, SelmerStructure.localization_eq_explicitMap1, explicitMap1_mk,
      H1pi_eq_iff, mem_B1_iff] at hx_ord
    rcases hx_ord with ⟨m₀, hm₀⟩
    have hc1 := cocyclesMap1_apply _ _ _ _ (ContinuousMonoidHom.id _)
      (panchishkinBlockIncl _ _).toAddMonoidHom continuous_of_discreteTopology
      (fun g m ↦ (panchishkinBlockIncl _ _).map_smul g m) z_ord (Multiplicative.ofAdd 1)
    have hc2 := cocyclesMap1_apply _ _ _ _ (𝓕.groupHom (Sum.inr ())) (𝓕.coeffHom (Sum.inr ()))
      (𝓕.continuous_coeffHom (Sum.inr ())) (𝓕.coeffHom_smul (Sum.inr ()))
      (extractUpperCocycle 1 1 (asymmetricZBlock R) (isUpperBlockCocycle_asymmetricZBlock R))
      (Multiplicative.ofAdd 1)
    have hval : (z_ord.1 (Multiplicative.ofAdd 1)).val.1 =
        asymmetricZBlock R (Multiplicative.ofAdd 1) := by
      have hv := congrArg UpperBlockModule.val
        ((hm₀ (Multiplicative.ofAdd 1)).trans (congrArg₂ (· - ·) hc1 hc2))
      change (1 : Matrix (Fin 2) (Fin 2) R) * m₀.val *
          (symplecticDualUnits 1 1 (Multiplicative.ofAdd 1))⁻¹.val - m₀.val =
        (z_ord.1 (Multiplicative.ofAdd 1)).val.1 - asymmetricZBlock R (Multiplicative.ofAdd 1) *
          (symplecticDualUnits 1 1 (Multiplicative.ofAdd 1))⁻¹.val at hv
      rw [symplecticDualUnits_triv, inv_one, Units.val_one, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_one, sub_self] at hv
      exact sub_eq_zero.mp hv.symm
    have hsym_z := (z_ord.1 (Multiplicative.ofAdd 1)).val.2
    rw [hval] at hsym_z
    have heq := mem_siegelUnipotentSubmodule_iff.mp hsym_z
    rw [h10, h11] at heq
    exact one_ne_zero heq

end ConcreteZ

end SharpnessConstructions

end PaperLib.NumberTheory.Automorphic.SiegelThreefold.BlochKatoSelmer
