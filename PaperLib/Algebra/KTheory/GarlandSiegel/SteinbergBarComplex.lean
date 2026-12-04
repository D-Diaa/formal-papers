/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.VoronoiTorsion.CongruenceThreeFree
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.Localization.AtPrime.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum

/-!
# Unstable Steinberg Presentations, Field Milnor Groups, and Inhomogeneous Bar Homology

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, `0` megatheorems)
the unstable Steinberg presentation, elementary matrix subgroups, degree-two Milnor symbol groups,
discrete-valuation local tame predicates, and inhomogeneous degree-two bar homology underlying
Garland–Siegel and Quillen–Matsumoto algebraic $K_2$:

1. **Bass Stable-Range Row Predicates, Unstable Steinberg Groups, and Elementary Subgroups**:
   `HasBassStab`, `SteinbergGen`, `steinbergRels`, `PureSteinberg`, `steinbergToSpecial`,
   `PureTameKer`, `elemSubgroup`, `weylSteinberg`, `diagSteinberg`, `pureSymElem`, `slPairEmbed`,
   and `pureCongThree` (with `pureCongThree_eq`).
2. **Field Milnor Symbol Groups and DVR Local Tame Predicates**:
   `milnorRelGroup`, `PureMilnor`, `pureMilnorSym`, `locToField`, `locUnitField`, `locResUnit`, and
   `IsLocalTame`.
3. **Inhomogeneous Degree-Two Bar Homology**:
   `barEdgeBdry`, `barFaceBdry`, `barEdge_comp_face`, `BarHomGroup`, `barPairMap`, and `barHomMap`.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField
open PaperLib.Algebra.KTheory.VoronoiTorsion.CongruenceThreeFree
open scoped BigOperators commutatorElement NumberField

namespace PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex

universe u

/-! ### 1. Bass Row Stability, Unstable Steinberg Groups, Milnor Symbols, and Bar Homology -/

/-- Bass stable-range `≤ 2` row predicate on a commutative ring `R`
(`\label{def:gs-sbc-torsion}`). -/
@[expose]
def HasBassStab (R : Type u) [CommRing R] : Prop :=
  ∀ a b c : R, Ideal.span ({a, b, c} : Set R) = ⊤ →
    ∃ s t : R, Ideal.span ({a + s * c, b + t * c} : Set R) = ⊤

/-- Unfolding characterization of `HasBassStab R` (`\label{def:gs-sbc-torsion}`). -/
theorem hasBassStab_iff (R : Type u) [CommRing R] :
    HasBassStab R ↔
      ∀ a b c : R, Ideal.span ({a, b, c} : Set R) = ⊤ →
        ∃ s t : R, Ideal.span ({a + s * c, b + t * c} : Set R) = ⊤ :=
  Iff.rfl

/-! ### 2. Unstable Rank-`N` Steinberg Groups, Elementary Subgroups, and Level-`3` Congruence -/

/-- Off-diagonal elementary generator data `(row, col, neIdx, val)` in rank `N` over `R`
(`\label{def:gs-sbc-steinberg}`). -/
structure SteinbergGen (N : ℕ) (R : Type u) : Type u where
  /-- Row index `i : Fin N`. -/
  row : Fin N
  /-- Column index `j : Fin N`. -/
  col : Fin N
  /-- Off-diagonal witness `row ≠ col`. -/
  neIdx : row ≠ col
  /-- Ring parameter `r : R`. -/
  val : R

/-- Defining Steinberg relation set inside `FreeGroup (SteinbergGen N R)`: additivity in the ring
entry, commutation for non-chained indices, and Chevalley's commutator formula for chained indices
(`\label{def:gs-sbc-steinberg}`). -/
@[expose]
def steinbergRels (N : ℕ) (R : Type u) [CommRing R] :
    Set (FreeGroup (SteinbergGen N R)) :=
  {w | ∃ (i j : Fin N) (hij : i ≠ j) (r s : R),
      w = FreeGroup.of (SteinbergGen.mk i j hij r) *
        FreeGroup.of (SteinbergGen.mk i j hij s) *
        (FreeGroup.of (SteinbergGen.mk i j hij (r + s)))⁻¹} ∪
  {w | ∃ (i j k l : Fin N) (hij : i ≠ j) (hkl : k ≠ l) (_ : j ≠ k) (_ : i ≠ l) (r s : R),
      w = ⁅FreeGroup.of (SteinbergGen.mk i j hij r),
        FreeGroup.of (SteinbergGen.mk k l hkl s)⁆} ∪
  {w | ∃ (i j k : Fin N) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (r s : R),
      w = ⁅FreeGroup.of (SteinbergGen.mk i j hij r),
        FreeGroup.of (SteinbergGen.mk j k hjk s)⁆ *
        (FreeGroup.of (SteinbergGen.mk i k hik (r * s)))⁻¹}

/-- Unstable rank-`N` Steinberg group presented by `steinbergRels N R`
(`\label{def:gs-sbc-steinberg}`). -/
@[expose]
def PureSteinberg (N : ℕ) (R : Type u) [CommRing R] : Type u :=
  PresentedGroup (steinbergRels N R)

/-- Group instance on `PureSteinberg N R` (`\label{def:gs-sbc-steinberg}`). -/
instance instGrpSteinberg (N : ℕ) (R : Type u) [CommRing R] :
    Group (PureSteinberg N R) :=
  inferInstanceAs (Group (PresentedGroup (steinbergRels N R)))

/-- Canonical elementary generator `x_{ij}(r)` inside `PureSteinberg N R`
(`\label{def:gs-sbc-steinberg}`). -/
@[expose]
def steinbergGenOf (N : ℕ) (R : Type u) [CommRing R] {i j : Fin N} (hij : i ≠ j) (r : R) :
    PureSteinberg N R :=
  PresentedGroup.of (SteinbergGen.mk i j hij r)

/-- Elementary transvection matrix in `SL_N(R)` attached to `g : SteinbergGen N R`
(`\label{def:gs-sbc-steinberg}`). -/
@[expose]
def transvecSpecial (N : ℕ) (R : Type u) [CommRing R] (g : SteinbergGen N R) :
    Matrix.SpecialLinearGroup (Fin N) R :=
  ⟨Matrix.transvection g.row g.col g.val,
    Matrix.det_transvection_of_ne g.row g.col g.neIdx g.val⟩

private theorem single_mul_of_ne {N : ℕ} {R : Type u} [CommRing R]
    {i j k l : Fin N} (hjk : j ≠ k) (r s : R) :
    Matrix.single i j r * Matrix.single k l s = 0 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  by_cases hjm : j = m
  · have hkm : k ≠ m := fun h ↦ hjk (hjm.trans h.symm)
    simp [hkm]
  · simp [hjm]

private theorem single_mul_of_eq {N : ℕ} {R : Type u} [CommRing R]
    (i j k : Fin N) (r s : R) :
    Matrix.single i j r * Matrix.single j k s = Matrix.single i k (r * s) := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · by_cases hia : i = a
    · by_cases hkb : k = b
      · simp [hia, hkb]
      · simp [hia, hkb]
    · simp [hia]
  · intro m _ hmj
    have hjm : j ≠ m := hmj.symm
    simp [hjm]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

private theorem transvec_comm_nonchain {N : ℕ} {R : Type u} [CommRing R]
    {i j k l : Fin N} (hjk : j ≠ k) (hil : i ≠ l) (r s : R) :
    Matrix.transvection i j r * Matrix.transvection k l s =
      Matrix.transvection k l s * Matrix.transvection i j r := by
  dsimp only [Matrix.transvection]
  rw [add_mul, one_mul, mul_add, mul_one, single_mul_of_ne hjk r s, add_zero,
    add_mul, one_mul, mul_add, mul_one, single_mul_of_ne hil.symm s r, add_zero]
  abel

private theorem transvec_comm_chain {N : ℕ} {R : Type u} [CommRing R]
    {i j k : Fin N} (_hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (r s : R) :
    Matrix.transvection i k (r * s) *
        (Matrix.transvection j k s * Matrix.transvection i j r) =
      Matrix.transvection i j r * Matrix.transvection j k s := by
  have hba : Matrix.transvection j k s * Matrix.transvection i j r =
      1 + Matrix.single j k s + Matrix.single i j r := by
    dsimp only [Matrix.transvection]
    rw [add_mul, one_mul, mul_add, mul_one, single_mul_of_ne hik.symm s r, add_zero]
    abel
  have hab : Matrix.transvection i j r * Matrix.transvection j k s =
      1 + Matrix.single i j r + Matrix.single j k s + Matrix.single i k (r * s) := by
    dsimp only [Matrix.transvection]
    rw [add_mul, one_mul, mul_add, mul_one, single_mul_of_eq i j k r s]
    abel
  rw [hba, hab]
  dsimp only [Matrix.transvection]
  rw [add_mul, one_mul, mul_add, mul_add, mul_one,
    single_mul_of_ne hjk.symm (r * s) s, single_mul_of_ne hik.symm (r * s) r, add_zero, add_zero]
  abel

/-- Canonical projection homomorphism `PureSteinberg N R →* SL_N(R)` sending `x_{ij}(r)` to the
elementary transvection `1 + single i j r` (`\label{def:gs-sbc-steinberg}`). -/
@[expose]
def steinbergToSpecial (N : ℕ) (R : Type u) [CommRing R] :
    PureSteinberg N R →* Matrix.SpecialLinearGroup (Fin N) R :=
  PresentedGroup.toGroup (f := transvecSpecial N R) (by
    intro w hw
    rcases (hw : w ∈ steinbergRels N R) with
      ((⟨i, j, hij, r, s, rfl⟩ | ⟨i, j, k, l, hij, hkl, hjk, hil, r, s, rfl⟩) |
        ⟨i, j, k, hij, hjk, hik, r, s, rfl⟩)
    · simp only [map_mul, map_inv]
      have h1 : FreeGroup.lift (transvecSpecial N R) (FreeGroup.of (SteinbergGen.mk i j hij r)) =
          transvecSpecial N R (SteinbergGen.mk i j hij r) := by simp
      have h2 : FreeGroup.lift (transvecSpecial N R) (FreeGroup.of (SteinbergGen.mk i j hij s)) =
          transvecSpecial N R (SteinbergGen.mk i j hij s) := by simp
      have h3 : FreeGroup.lift (transvecSpecial N R)
          (FreeGroup.of (SteinbergGen.mk i j hij (r + s))) =
          transvecSpecial N R (SteinbergGen.mk i j hij (r + s)) := by simp
      rw [h1, h2, h3]
      apply mul_inv_eq_one.mpr
      apply Subtype.ext
      exact Matrix.transvection_mul_transvection_same i j hij r s
    · simp only [map_commutatorElement]
      have h1 : FreeGroup.lift (transvecSpecial N R) (FreeGroup.of (SteinbergGen.mk i j hij r)) =
          transvecSpecial N R (SteinbergGen.mk i j hij r) := by simp
      have h2 : FreeGroup.lift (transvecSpecial N R) (FreeGroup.of (SteinbergGen.mk k l hkl s)) =
          transvecSpecial N R (SteinbergGen.mk k l hkl s) := by simp
      rw [h1, h2]
      have hcomm : transvecSpecial N R (SteinbergGen.mk i j hij r) *
            transvecSpecial N R (SteinbergGen.mk k l hkl s) =
          transvecSpecial N R (SteinbergGen.mk k l hkl s) *
            transvecSpecial N R (SteinbergGen.mk i j hij r) :=
        Subtype.ext (transvec_comm_nonchain hjk hil r s)
      rw [commutatorElement_def, hcomm]
      group
    · simp only [map_mul, map_inv, map_commutatorElement]
      have h1 : FreeGroup.lift (transvecSpecial N R) (FreeGroup.of (SteinbergGen.mk i j hij r)) =
          transvecSpecial N R (SteinbergGen.mk i j hij r) := by simp
      have h2 : FreeGroup.lift (transvecSpecial N R) (FreeGroup.of (SteinbergGen.mk j k hjk s)) =
          transvecSpecial N R (SteinbergGen.mk j k hjk s) := by simp
      have h3 : FreeGroup.lift (transvecSpecial N R)
          (FreeGroup.of (SteinbergGen.mk i k hik (r * s))) =
          transvecSpecial N R (SteinbergGen.mk i k hik (r * s)) := by simp
      rw [h1, h2, h3]
      let a := transvecSpecial N R (SteinbergGen.mk i j hij r)
      let b := transvecSpecial N R (SteinbergGen.mk j k hjk s)
      let c := transvecSpecial N R (SteinbergGen.mk i k hik (r * s))
      have hab : a * b = c * (b * a) :=
        Subtype.ext (transvec_comm_chain hij hjk hik r s).symm
      change ⁅a, b⁆ * c⁻¹ = 1
      rw [commutatorElement_def, hab]
      group)

/-- Evaluation of `steinbergToSpecial N R` on `steinbergGenOf` (`\label{def:gs-sbc-steinberg}`).
-/
@[simp]
theorem steinbergToSpecial_gen (N : ℕ) (R : Type u) [CommRing R] {i j : Fin N} (hij : i ≠ j)
    (r : R) :
    (steinbergToSpecial N R (steinbergGenOf N R hij r)).1 = Matrix.transvection i j r := by
  have h : steinbergToSpecial N R (steinbergGenOf N R hij r) =
      transvecSpecial N R (SteinbergGen.mk i j hij r) :=
    PresentedGroup.toGroup.of _
  exact congrArg Subtype.val h

/-- Unstable Steinberg kernel `ker(steinbergToSpecial N R) ≤ PureSteinberg N R`
(`\label{def:gs-sbc-steinberg}`). -/
@[expose]
def PureTameKer (N : ℕ) (R : Type u) [CommRing R] : Subgroup (PureSteinberg N R) :=
  (steinbergToSpecial N R).ker

/-- Membership characterization for `PureTameKer N R` (`\label{def:gs-sbc-steinberg}`). -/
@[simp]
theorem mem_pureTameKer {N : ℕ} {R : Type u} [CommRing R] {x : PureSteinberg N R} :
    x ∈ PureTameKer N R ↔ steinbergToSpecial N R x = 1 :=
  Iff.rfl

/-- Elementary matrix subgroup `E_N(R) = range(steinbergToSpecial N R) ≤ SL_N(R)`
(`\label{def:gs-sbc-steinberg}`). -/
@[expose]
def elemSubgroup (N : ℕ) (R : Type u) [CommRing R] :
    Subgroup (Matrix.SpecialLinearGroup (Fin N) R) :=
  (steinbergToSpecial N R).range

/-- Membership characterization for `elemSubgroup N R` (`\label{def:gs-sbc-steinberg}`). -/
@[simp]
theorem mem_elemSubgroup {N : ℕ} {R : Type u} [CommRing R]
    {g : Matrix.SpecialLinearGroup (Fin N) R} :
    g ∈ elemSubgroup N R ↔ ∃ x : PureSteinberg N R, steinbergToSpecial N R x = g :=
  Iff.rfl

/-- Weyl element `w_{ij}(u) = x_{ij}(u) x_{ji}(-u⁻¹) x_{ij}(u)` in `PureSteinberg N R`
(`\label{def:gs-sbc-symbols}`). -/
@[expose]
def weylSteinberg (N : ℕ) (R : Type u) [CommRing R] {i j : Fin N} (hij : i ≠ j) (u : Rˣ) :
    PureSteinberg N R :=
  steinbergGenOf N R hij (u : R) *
    steinbergGenOf N R hij.symm (-((u⁻¹ : Rˣ) : R)) *
    steinbergGenOf N R hij (u : R)

/-- Diagonal Steinberg element `h_{ij}(u) = w_{ij}(u) w_{ij}(1)⁻¹` in `PureSteinberg N R`
(`\label{def:gs-sbc-symbols}`). -/
@[expose]
def diagSteinberg (N : ℕ) (R : Type u) [CommRing R] {i j : Fin N} (hij : i ≠ j) (u : Rˣ) :
    PureSteinberg N R :=
  weylSteinberg N R hij u * (weylSteinberg N R hij 1)⁻¹

/-- Multiplicative Steinberg symbol `{u, w} = [h_{01}(u), h_{02}(w)]` in `PureSteinberg N R` for
`3 ≤ N` (`\label{def:gs-sbc-symbols}`). -/
@[expose]
def pureSymElem {N : ℕ} (hN : 3 ≤ N) (R : Type u) [CommRing R] (u w : Rˣ) :
    PureSteinberg N R :=
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  let i2 : Fin N := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h
    exact absurd (congrArg Fin.val h) (by norm_num)
  have h02 : i0 ≠ i2 := by
    intro h
    exact absurd (congrArg Fin.val h) (by norm_num)
  ⁅diagSteinberg N R h01 u, diagSteinberg N R h02 w⁆

/-- Upper-left `2 × 2` block embedding `SL_2(R) →* SL_N(R)` (`2 ≤ N`) sending `A` to
`diag(A, I_{N-2})` (`\label{def:gs-sbc-symbols}`). -/
@[expose]
def slPairEmbed {N : ℕ} (hN : 2 ≤ N) (R : Type u) [CommRing R] :
    Matrix.SpecialLinearGroup (Fin 2) R →* Matrix.SpecialLinearGroup (Fin N) R where
  toFun A :=
    let e : Fin 2 ⊕ Fin (N - 2) ≃ Fin N :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hN))
    ⟨Matrix.reindex e e (Matrix.fromBlocks A.1 0 0 1), by
      rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, A.2, Matrix.det_one, mul_one]⟩
  map_one' := by
    apply Subtype.ext
    change (Matrix.reindexAlgEquiv R R _) (Matrix.fromBlocks 1 0 0 1) = 1
    rw [Matrix.fromBlocks_one, map_one]
  map_mul' A B := by
    apply Subtype.ext
    change (Matrix.reindexAlgEquiv R R _) (Matrix.fromBlocks (A.1 * B.1) 0 0 1) =
      (Matrix.reindexAlgEquiv R R _) (Matrix.fromBlocks A.1 0 0 1) *
        (Matrix.reindexAlgEquiv R R _) (Matrix.fromBlocks B.1 0 0 1)
    rw [← map_mul, Matrix.fromBlocks_multiply]
    simp

/-- Principal level-`3` congruence subgroup `Γ_N(𝓞 F, 3) ≤ SL_N(𝓞 F)`
(`\label{def:gs-sbc-symbols}`). -/
@[expose]
def pureCongThree (F : Type u) [Field F] (N : ℕ) :
    Subgroup (Matrix.SpecialLinearGroup (Fin N) (𝓞 F)) :=
  (Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk (Ideal.span {(3 : 𝓞 F)}))).ker

/-- Membership characterization for `pureCongThree F N` (`\label{def:gs-sbc-symbols}`). -/
@[simp]
theorem mem_pureCongThree {F : Type u} [Field F] {N : ℕ}
    {γ : Matrix.SpecialLinearGroup (Fin N) (𝓞 F)} :
    γ ∈ pureCongThree F N ↔
      Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk (Ideal.span {(3 : 𝓞 F)})) γ = 1 :=
  Iff.rfl

/-! ### 3. Field Milnor Symbol Groups and DVR Local Tame Residue Predicates -/

/-- Defining relation subgroup inside `(Kˣ × Kˣ) →₀ ℤ` generated by left/right multiplicativity
and Steinberg elements `(a, 1 - a)` (`\label{def:gs-sbc-milnor}`). -/
@[expose]
def milnorRelGroup (K : Type u) [Field K] : AddSubgroup ((Kˣ × Kˣ) →₀ ℤ) :=
  AddSubgroup.closure
    ({v | ∃ a₁ a₂ b : Kˣ,
        v = Finsupp.single (a₁ * a₂, b) 1 -
          Finsupp.single (a₁, b) 1 - Finsupp.single (a₂, b) 1} ∪
     {v | ∃ a b₁ b₂ : Kˣ,
        v = Finsupp.single (a, b₁ * b₂) 1 -
          Finsupp.single (a, b₁) 1 - Finsupp.single (a, b₂) 1} ∪
     {v | ∃ (a : Kˣ) (ha : (1 : K) - (a : K) ≠ 0),
        v = Finsupp.single (a, Units.mk0 ((1 : K) - (a : K)) ha) 1})

/-- Pure-`Mathlib` degree-two Milnor group `K_2^M(K)` of a field `K`
(`\label{def:gs-sbc-milnor}`). -/
@[expose]
def PureMilnor (K : Type u) [Field K] : Type u :=
  ((Kˣ × Kˣ) →₀ ℤ) ⧸ milnorRelGroup K

/-- Abelian group instance on `PureMilnor K` (`\label{def:gs-sbc-milnor}`). -/
instance instGrpMilnor (K : Type u) [Field K] : AddCommGroup (PureMilnor K) :=
  QuotientAddGroup.Quotient.addCommGroup (milnorRelGroup K)

/-- Canonical Milnor symbol `{a, b}` in `PureMilnor K` (`\label{def:gs-sbc-milnor}`). -/
@[expose]
def pureMilnorSym (K : Type u) [Field K] (a b : Kˣ) : PureMilnor K :=
  QuotientAddGroup.mk' (milnorRelGroup K) (Finsupp.single (a, b) 1)

/-- Canonical ring homomorphism embedding `Localization.AtPrime v.asIdeal` into the fraction field
`K` of `R` (`\label{def:gs-sbc-milnor}`). -/
@[expose]
def locToField (R : Type u) [CommRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    (v : HeightOneSpectrum R) :
    Localization.AtPrime v.asIdeal →+* K :=
  IsLocalization.lift (M := v.asIdeal.primeCompl) (g := algebraMap R K) fun s ↦ by
    have hs0 : (s : R) ≠ 0 := fun h0 ↦ s.2 (h0 ▸ v.asIdeal.zero_mem)
    exact isUnit_iff_ne_zero.mpr
      ((map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hs0)

/-- Induced unit embedding `(Localization.AtPrime v.asIdeal)ˣ →* Kˣ`
(`\label{def:gs-sbc-milnor}`). -/
@[expose]
def locUnitField (R : Type u) [CommRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    (v : HeightOneSpectrum R) :
    (Localization.AtPrime v.asIdeal)ˣ →* Kˣ :=
  Units.map (locToField R K v).toMonoidHom

/-- Residue-unit reduction `(Localization.AtPrime v.asIdeal)ˣ →* (R ⧸ v.asIdeal)ˣ` at a height-one
prime `v` of a Dedekind domain `R` (`\label{def:gs-sbc-milnor}`). -/
@[expose]
def locResUnit (R : Type u) [CommRing R] [IsDedekindDomain R]
    (v : HeightOneSpectrum R) :
    (Localization.AtPrime v.asIdeal)ˣ →* (R ⧸ v.asIdeal)ˣ :=
  have _ : v.asIdeal.IsMaximal := v.isMaximal
  let _ : Field (R ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  let redHom : Localization.AtPrime v.asIdeal →+* R ⧸ v.asIdeal :=
    IsLocalization.lift (M := v.asIdeal.primeCompl) (g := Ideal.Quotient.mk v.asIdeal) fun s ↦
      isUnit_iff_ne_zero.mpr fun h0 ↦ s.2 (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  Units.map redHom.toMonoidHom

/-- Characterizes the local discrete-valuation tame homomorphism
`PureMilnor K →+ Additive (R ⧸ v.asIdeal)ˣ` by vanishing on local unit symbols and residue
evaluation `{u, ϖ} ↦ ū` on irreducible uniformizers (`\label{def:gs-sbc-milnor}`). -/
@[expose]
def IsLocalTame (R : Type u) [CommRing R] [IsDedekindDomain R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    (v : HeightOneSpectrum R) (tame : PureMilnor K →+ Additive (R ⧸ v.asIdeal)ˣ) : Prop :=
  (∀ u₁ u₂ : (Localization.AtPrime v.asIdeal)ˣ,
    tame (pureMilnorSym K (locUnitField R K v u₁) (locUnitField R K v u₂)) = 0) ∧
  (∀ (u : (Localization.AtPrime v.asIdeal)ˣ) (ϖ : Localization.AtPrime v.asIdeal),
    Irreducible ϖ → ∀ hπ : locToField R K v ϖ ≠ 0,
      tame (pureMilnorSym K (locUnitField R K v u) (Units.mk0 (locToField R K v ϖ) hπ)) =
        Additive.ofMul (locResUnit R v u))

/-- Unfolding characterization of `IsLocalTame` (`\label{def:gs-sbc-milnor}`). -/
theorem isLocalTame_iff (R : Type u) [CommRing R] [IsDedekindDomain R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    (v : HeightOneSpectrum R) (tame : PureMilnor K →+ Additive (R ⧸ v.asIdeal)ˣ) :
    IsLocalTame R K v tame ↔
      (∀ u₁ u₂ : (Localization.AtPrime v.asIdeal)ˣ,
        tame (pureMilnorSym K (locUnitField R K v u₁) (locUnitField R K v u₂)) = 0) ∧
      (∀ (u : (Localization.AtPrime v.asIdeal)ˣ) (ϖ : Localization.AtPrime v.asIdeal),
        Irreducible ϖ → ∀ hπ : locToField R K v ϖ ≠ 0,
          tame (pureMilnorSym K (locUnitField R K v u) (Units.mk0 (locToField R K v ϖ) hπ)) =
            Additive.ofMul (locResUnit R v u)) :=
  Iff.rfl

/-! ### 4. Inhomogeneous Degree-Two Bar Homology, Hermitian Cones, and Bounded Chain Steps -/

/-- Degree-two inhomogeneous bar boundary `∂₂[g | h] = [h] - [g * h] + [g]`
(`\label{def:gs-sbc-bar}`). -/
@[expose]
def barEdgeBdry (G : Type u) [Group G] : ((G × G) →₀ ℤ) →+ (G →₀ ℤ) :=
  (Finsupp.linearCombination ℤ fun p : G × G ↦
    Finsupp.single p.2 (1 : ℤ) - Finsupp.single (p.1 * p.2) 1 +
      Finsupp.single p.1 1).toAddMonoidHom

/-- Degree-three inhomogeneous bar boundary
`∂₃[g | h | k] = [h | k] - [g * h | k] + [g | h * k] - [g | h]`
(`\label{def:gs-sbc-bar}`). -/
@[expose]
def barFaceBdry (G : Type u) [Group G] : ((G × G × G) →₀ ℤ) →+ ((G × G) →₀ ℤ) :=
  (Finsupp.linearCombination ℤ fun t : G × G × G ↦
    Finsupp.single (t.2.1, t.2.2) (1 : ℤ) -
      Finsupp.single (t.1 * t.2.1, t.2.2) 1 +
      Finsupp.single (t.1, t.2.1 * t.2.2) 1 -
      Finsupp.single (t.1, t.2.1) 1).toAddMonoidHom

/-- Exactness `barEdgeBdry G ∘ barFaceBdry G = 0` (`\label{def:gs-sbc-bar}`). -/
theorem barEdge_comp_face (G : Type u) [Group G] :
    (barEdgeBdry G).comp (barFaceBdry G) = 0 := by
  refine Finsupp.addHom_ext' fun t ↦ AddMonoidHom.ext_int ?_
  change barEdgeBdry G (barFaceBdry G (Finsupp.single t 1)) = 0
  unfold barEdgeBdry barFaceBdry
  simp only [LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_single, one_smul,
    map_sub, map_add, mul_assoc]
  abel

/-- Degree-two integral group homology `H_2(G, ℤ) = ker(∂₂) ⧸ (im(∂₃) ∩ ker(∂₂))`
(`\label{def:gs-sbc-bar}`). -/
@[expose]
def BarHomGroup (G : Type u) [Group G] : Type u :=
  (barEdgeBdry G).ker ⧸ (barFaceBdry G).range.comap (barEdgeBdry G).ker.subtype

/-- Abelian group structure on `BarHomGroup G` (`\label{def:gs-sbc-bar}`). -/
instance instGrpBarHom (G : Type u) [Group G] : AddCommGroup (BarHomGroup G) :=
  QuotientAddGroup.Quotient.addCommGroup _

/-- Induced map on inhomogeneous `2`-chains along `f : H →* G` (`\label{def:gs-sbc-bar}`). -/
@[expose]
def barPairMap {H G : Type u} [Group H] [Group G] (f : H →* G) :
    ((H × H) →₀ ℤ) →+ ((G × G) →₀ ℤ) :=
  (Finsupp.linearCombination ℤ fun p : H × H ↦
    Finsupp.single (f p.1, f p.2) (1 : ℤ)).toAddMonoidHom

private theorem barEdge_map_comm {H G : Type u} [Group H] [Group G] (f : H →* G) :
    (barEdgeBdry G).comp (barPairMap f) =
      ((Finsupp.linearCombination ℤ fun x : H ↦
        Finsupp.single (f x) (1 : ℤ)).toAddMonoidHom).comp (barEdgeBdry H) := by
  refine Finsupp.addHom_ext' fun p ↦ AddMonoidHom.ext_int ?_
  unfold barEdgeBdry barPairMap
  simp [Finsupp.singleAddHom_apply]

private theorem barFace_map_comm {H G : Type u} [Group H] [Group G] (f : H →* G) :
    (barPairMap f).comp (barFaceBdry H) =
      (barFaceBdry G).comp ((Finsupp.linearCombination ℤ fun t : H × H × H ↦
        Finsupp.single (f t.1, f t.2.1, f t.2.2) (1 : ℤ)).toAddMonoidHom) := by
  refine Finsupp.addHom_ext' fun t ↦ AddMonoidHom.ext_int ?_
  unfold barFaceBdry barPairMap
  simp [Finsupp.singleAddHom_apply]

/-- Covariant functoriality `f_* : BarHomGroup H →+ BarHomGroup G` along a group homomorphism
`f : H →* G` (`\label{def:gs-sbc-bar}`). -/
@[expose]
def barHomMap {H G : Type u} [Group H] [Group G] (f : H →* G) :
    BarHomGroup H →+ BarHomGroup G :=
  let cycleMap : (barEdgeBdry H).ker →+ (barEdgeBdry G).ker :=
    { toFun := fun z ↦ ⟨barPairMap f z.1, by
        rw [AddMonoidHom.mem_ker]
        have hz : barEdgeBdry H z.1 = 0 := z.2
        have hcomm := DFunLike.congr_fun (barEdge_map_comm f) z.1
        change barEdgeBdry G (barPairMap f z.1) = 0
        exact hcomm.trans (by rw [AddMonoidHom.comp_apply, hz, map_zero])⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b ↦ Subtype.ext (map_add _ a.1 b.1) }
  let qMap : (barEdgeBdry H).ker →+ BarHomGroup G :=
    (QuotientAddGroup.mk' ((barFaceBdry G).range.comap (barEdgeBdry G).ker.subtype)).comp cycleMap
  QuotientAddGroup.lift ((barFaceBdry H).range.comap (barEdgeBdry H).ker.subtype) qMap (by
    rintro z ⟨w, hw⟩
    have hw' : barFaceBdry H w = z.1 := hw
    change QuotientAddGroup.mk' ((barFaceBdry G).range.comap (barEdgeBdry G).ker.subtype)
      (cycleMap z) = (0 : (barEdgeBdry G).ker ⧸ _)
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    refine ⟨(Finsupp.linearCombination ℤ fun t : H × H × H ↦
      Finsupp.single (f t.1, f t.2.1, f t.2.2) (1 : ℤ)) w, ?_⟩
    change barFaceBdry G _ = barPairMap f z.1
    rw [← hw']
    exact (DFunLike.congr_fun (barFace_map_comm f) w).symm)


/-- Exact equality `pureCongThree F N = prinCongSubgroup (𝓞 F) N 3` (`\label{prop:gs-sbc-cong}`). -/
theorem pureCongThree_eq (F : Type u) [Field F] (N : ℕ) :
    pureCongThree F N = prinCongSubgroup (𝓞 F) N 3 := by
  ext γ
  simp

/-! ### 5. Concrete Ground Realizations over `ℚ` and `ℤ` -/

/-- Ground witness over `ℚ` and `ℤ` exercising `HasBassStab`, `pureSymElem`, `PureTameKer`,
`slPairEmbed`, `elemSubgroup`, `pureMilnorSym`, `pureCongThree`, `barPairMap`, and `barHomMap`
(`\label{prop:gs-sbc-ground}`). -/
theorem ground_steinberg_bar_complex :
    HasBassStab ℚ ∧
      pureSymElem le_rfl ℤ 1 1 ∈ PureTameKer 3 ℤ ∧
      slPairEmbed (by norm_num : 2 ≤ 3) ℤ 1 ∈ elemSubgroup 3 ℤ ∧
      pureMilnorSym ℚ 1 1 = 0 ∧
      (1 : Matrix.SpecialLinearGroup (Fin 3) (𝓞 ℚ)) ∈ pureCongThree ℚ 3 ∧
      barPairMap (MonoidHom.id PUnit.{1}) 0 = 0 ∧
      barHomMap (MonoidHom.id (PureSteinberg 3 ℤ)) 0 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, (pureCongThree ℚ 3).one_mem, map_zero _, map_zero _⟩
  · rw [hasBassStab_iff]
    intro a b c htop
    by_cases ha : a = 0
    · by_cases hb : a = 0 ∧ b = 0
      · have hc0 : c ≠ 0 := by
          intro hc
          rw [ha, hb.2, hc] at htop
          have h1 : (1 : ℚ) ∈ (⊥ : Ideal ℚ) := by
            have hspan : Ideal.span ({(0 : ℚ)} : Set ℚ) = ⊥ := Ideal.span_singleton_eq_bot.mpr rfl
            have hset : ({(0 : ℚ), 0, 0} : Set ℚ) = {0} := by simp
            rw [hset, hspan] at htop
            rw [htop]
            trivial
          exact one_ne_zero (Ideal.mem_bot.mp h1)
        refine ⟨c⁻¹, 0, ?_⟩
        rw [Ideal.eq_top_iff_one, ha, zero_add, inv_mul_cancel₀ hc0]
        exact Ideal.subset_span (by simp)
      · have hb0 : b ≠ 0 := fun h0 ↦ hb ⟨ha, h0⟩
        refine ⟨0, 0, ?_⟩
        rw [Ideal.eq_top_iff_one]
        have hmem : b ∈ Ideal.span ({a + 0 * c, b + 0 * c} : Set ℚ) :=
          Ideal.subset_span (by simp)
        have h1 := Ideal.mul_mem_left _ b⁻¹ hmem
        rwa [inv_mul_cancel₀ hb0] at h1
    · refine ⟨0, 0, ?_⟩
      rw [Ideal.eq_top_iff_one]
      have hmem : a ∈ Ideal.span ({a + 0 * c, b + 0 * c} : Set ℚ) :=
        Ideal.subset_span (by simp)
      have h1 := Ideal.mul_mem_left _ a⁻¹ hmem
      rwa [inv_mul_cancel₀ ha] at h1
  · have h1 : pureSymElem le_rfl ℤ 1 1 = 1 := by
      unfold pureSymElem diagSteinberg
      simp
    rw [h1]
    exact (PureTameKer 3 ℤ).one_mem
  · rw [map_one]
    exact (elemSubgroup 3 ℤ).one_mem
  · change QuotientAddGroup.mk' (milnorRelGroup ℚ) (Finsupp.single (1, 1) 1) =
      (0 : ((ℚˣ × ℚˣ) →₀ ℤ) ⧸ milnorRelGroup ℚ)
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    have hrel : Finsupp.single ((1 : ℚˣ) * 1, (1 : ℚˣ)) (1 : ℤ) -
        Finsupp.single (1, 1) 1 - Finsupp.single (1, 1) 1 ∈ milnorRelGroup ℚ :=
      AddSubgroup.subset_closure (Or.inl (Or.inl ⟨1, 1, 1, rfl⟩))
    rw [mul_one, sub_self, zero_sub] at hrel
    simpa using (milnorRelGroup ℚ).neg_mem hrel

end PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex

end
