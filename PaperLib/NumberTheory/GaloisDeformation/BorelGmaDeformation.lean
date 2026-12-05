/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaloisDeformation.PseudocharReducibility.TaylorPseudochar
public import PaperLib.NumberTheory.GaloisDeformation.PseudocharReducibility.ReducibilityIdealGma
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Nakayama
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Reducible Borel GMA Deformation Rings and Global Ext1 / Selmer Cotangent Bounds

Extends `PaperLib.NumberTheory.GaloisDeformation.PseudocharReducibility` to universal reducible
Borel `O`-GMA deformation rings for conjugate-self-dual residual pseudorepresentations
`T_bar = chi_1 + ... + chi_r`, bounding reduced cotangent spaces by global `Ext^1` and Bloch-Kato
Selmer dimensions:
1. Conjugate-self-dual residual pseudorepresentations (`resCharSumPseudochar`, `conjDualChar`).
2. Data-only reducible Borel `O`-GMA datum (`ReducibleBorelGmaDeformDatum`), bridges to
   `GenMatrixAlg`, and anti-involution symmetry of pairing ideals and reduced off-diagonal blocks.
3. Global `Ext^1` (`GlobalExt1`), twisted-cocycle bridge, and Bloch-Kato Selmer subspaces.
4. Bellaiche-Chenevier Theorem 1.5.5 injection, derivation-cotangent duality,
   `universalBorelGma_cotangent_dim_le_ext1`, and Nakayama rigidity.
5. Closed 0-binder witnesses and drop-one sharpness counterexamples.

## References
* J. Bellaiche and G. Chenevier, *Families of Galois representations and Selmer groups*,
  Asterisque **324**, SMF (2009), Ch. 1 & 9, MR2656025.
* P. Wake and C. Wang-Erickson, *The rank of Mazur's Eisenstein ideal*,
  Duke Math. J. **169** (2020), no. 1, 31-115, MR4047548.
* R. Taylor, *Galois representations associated to Siegel modular forms of low weight*,
  Duke Math. J. **63** (1991), no. 2, 281-332, MR1115109.
-/

public section

open scoped BigOperators
open PaperLib.NumberTheory.GaloisDeformation.PseudocharReducibility

namespace PaperLib.NumberTheory.GaloisDeformation.BorelGmaDeformation

universe uO uR uK uG uB uP uL

/-! ### 1. Conjugate-Self-Dual Residual Pseudorepresentations -/
section ResidualPseudochar
variable {G : Type uG} [Monoid G] {k : Type uK} [Field k]

/-- Diagonal `r x r` matrix representation attached to residual characters `chi`. -/
@[expose] def diagCharRep {r : ℕ} (chi : Fin r → G →* kˣ) : G →* Matrix (Fin r) (Fin r) k where
  toFun g := Matrix.diagonal fun i ↦ (chi i g : k)
  map_one' := Matrix.ext fun i j ↦ if h : i = j then by subst h; simp else by simp [h]
  map_mul' g₁ g₂ := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i; simp only [map_mul, Units.val_mul]

/-- The `r`-dimensional residual Taylor pseudocharacter `T_bar = chi_1 + ... + chi_r`. -/
@[expose] def resCharSumPseudochar {r : ℕ} (chi : Fin r → G →* kˣ) : TaylorPseudochar G k r :=
  TaylorPseudochar.ofMatrixRep r (diagCharRep chi)

/-- Pointwise evaluation of `resCharSumPseudochar`: `T_bar(g) = sum_i chi_i(g)`. -/
@[scoped simp] theorem resCharSumPseudochar_apply {r : ℕ} (chi : Fin r → G →* kˣ) (g : G) :
    resCharSumPseudochar chi g = ∑ i : Fin r, (chi i g : k) := by
  change Matrix.trace (diagCharRep chi g) = _; simp [diagCharRep, Matrix.trace, Matrix.diag]

/-- Conjugate-dual character `chi^perp(g) = mu(g) * chi(conj g)^{-1}` with multiplier `mu`. -/
@[expose] def conjDualChar (conj : G →* G) (mu chi : G →* kˣ) : G →* kˣ :=
  ⟨⟨fun g ↦ mu g * (chi (conj g))⁻¹, by simp⟩, fun _ _ ↦ by simp only [map_mul, mul_inv]; ac_rfl⟩

/-- Applying `conjDualChar` twice recovers `chi` when `conj` is an involution fixing `mu`. -/
theorem conjDualChar_conjDualChar {conj : G →* G} {mu chi : G →* kˣ}
    (hconj : ∀ g : G, conj (conj g) = g) (hmu : ∀ g : G, mu (conj g) = mu g) :
    conjDualChar conj mu (conjDualChar conj mu chi) = chi := by
  ext g; simp only [conjDualChar, MonoidHom.coe_mk, OneHom.coe_mk, hconj, hmu, mul_inv, inv_inv,
    Units.val_mul]
  have h : (mu g : k) * ((mu g)⁻¹ : kˣ) = 1 := by exact_mod_cast Units.mul_inv (mu g)
  linear_combination (chi g : k) * h

/-- Predicate that `chi : Fin r -> G ->* kˣ` is conjugate-self-dual along index map `tau`. -/
@[expose] def IsConjSelfDualChars {r : ℕ} (conj : G →* G) (mu : G →* kˣ) (tau : Fin r → Fin r)
    (chi : Fin r → G →* kˣ) : Prop :=
  ∀ i : Fin r, conjDualChar conj mu (chi i) = chi (tau i)

/-- Pairwise distinctness predicate for a tuple of residual characters. -/
@[expose] def ArePairwiseDistinctChars {r : ℕ} (chi : Fin r → G →* kˣ) : Prop :=
  ∀ i j : Fin r, i ≠ j → chi i ≠ chi j

/-- Conjugate-self-dual trace identity for `resCharSumPseudochar` under a bijective index map. -/
theorem resCharSumPseudochar_conjSelfDual {r : ℕ} {conj : G →* G} {mu : G →* kˣ}
    {tau : Fin r → Fin r} {chi : Fin r → G →* kˣ} (htau : Function.Bijective tau)
    (hcsd : IsConjSelfDualChars conj mu tau chi) (g : G) :
    resCharSumPseudochar chi g =
      (mu g : k) * ∑ i : Fin r, (((chi i (conj g))⁻¹ : kˣ) : k) := by
  rw [resCharSumPseudochar_apply, Finset.mul_sum]; symm
  refine Fintype.sum_bijective tau htau _ _ fun i ↦ ?_
  simpa [conjDualChar, Units.val_mul] using congrArg (fun f : G →* kˣ ↦ (f g : k)) (hcsd i)

/-- Group-level conjugate-self-dual trace identity `T_bar(g) = mu(g) * T_bar(conj(g)^{-1})`. -/
theorem resCharSumPseudochar_conjSelfDual_group {H : Type uG} [Group H] {r : ℕ}
    {conj : H →* H} {mu : H →* kˣ} {tau : Fin r → Fin r} {chi : Fin r → H →* kˣ}
    (htau : Function.Bijective tau) (hcsd : IsConjSelfDualChars conj mu tau chi) (g : H) :
    resCharSumPseudochar chi g = (mu g : k) * resCharSumPseudochar chi (conj g)⁻¹ := by
  rw [resCharSumPseudochar_conjSelfDual htau hcsd g, resCharSumPseudochar_apply]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by rw [map_inv])

end ResidualPseudochar

/-! ### 2. Data-Only Reducible Borel O-GMA Deformation Datum & Bridges -/
section BorelGmaDatum

/-- Augmentation ideal `ker(R -> k)` of a commutative ring `R` over residue field `k`. -/
@[expose] def borelAugIdeal (R : Type uR) (k : Type uK) [CommRing R] [Field k] [Algebra R k] :
    Ideal R := RingHom.ker (algebraMap R k)

/-- Base augmentation ideal `m_O * R = Ideal.map (algebraMap O R) (ker(O -> k))`. -/
@[expose] def borelBaseAugIdeal (O : Type uO) (R : Type uR) (k : Type uK)
    [CommRing O] [CommRing R] [Field k] [Algebra O R] [Algebra O k] : Ideal R :=
  Ideal.map (algebraMap O R) (borelAugIdeal O k)

/-- Data-only reducible Borel `O`-GMA deformation algebra (Bellaiche-Chenevier 2009, Ch. 1 & 9). -/
structure ReducibleBorelGmaAlgebra
    (O : Type uO) (R : Type uR) (k : Type uK) (G : Type uG)
    [CommRing O] [CommRing R] [Field k] [Monoid G]
    [Algebra O R] [Algebra O k] [Algebra R k]
    (r : ℕ) (B : Fin r → Fin r → Type uB)
    [∀ i j, AddCommGroup (B i j)] [∀ i j, Module R (B i j)] where
  /-- Residual characters `chi_1, ..., chi_r : G ->* kˣ` in Borel order. -/
  resChar : Fin r → G →* kˣ
  /-- Outer involution (complex conjugation) `sigma : G ->* G`. -/
  conjAut : G →* G
  /-- Polarization multiplier character `mu : G ->* kˣ`. -/
  polMult : G →* kˣ
  /-- Index involution `tau : Fin r -> Fin r` pairing `chi_i` with `chi_i^perp`. -/
  indexInv : Fin r → Fin r
  /-- Bilinear GMA multiplication maps `m_{i,h,j} : B i h ->_R B h j ->_R B i j`. -/
  gmaMul : ∀ i h j : Fin r, B i h →ₗ[R] B h j →ₗ[R] B i j
  /-- Diagonal `R`-linear coordinate projections `d_i : B i i ->_R R`. -/
  diagProj : ∀ i : Fin r, B i i →ₗ[R] R
  /-- Adapted diagonal idempotent elements `e_i in B i i`. -/
  diagUnit : ∀ i : Fin r, B i i
  /-- Group representation block coordinates `rho_{i,j}(g) in B i j`. -/
  repCoord : G → ∀ i j : Fin r, B i j
  /-- Block anti-involution `B i j ->_R B (tau j) (tau i)`. -/
  antiInv : ∀ i j : Fin r, B i j →ₗ[R] B (indexInv j) (indexInv i)

/-- Canonical alias for `ReducibleBorelGmaAlgebra` as a reducible Borel GMA deformation datum. -/
abbrev ReducibleBorelGmaDeformDatum := @ReducibleBorelGmaAlgebra

variable {O : Type uO} {R : Type uR} {k : Type uK} {G : Type uG}
  [CommRing O] [CommRing R] [Field k] [Monoid G]
  [Algebra O R] [Algebra O k] [Algebra R k]
  {r : ℕ} {B : Fin r → Fin r → Type uB}
  [∀ i j, AddCommGroup (B i j)] [∀ i j, Module R (B i j)]
private theorem borelBaseAugIdeal_le_borelAugIdeal [IsScalarTower O R k] :
    borelBaseAugIdeal O R k ≤ borelAugIdeal R k :=
  Ideal.map_le_iff_le_comap.mpr fun o ho ↦ by
    change algebraMap R k (algebraMap O R o) = 0
    rw [← IsScalarTower.algebraMap_apply O R k o]; exact ho

/-- Standalone GMA algebra axioms: associativity, diagonal scalar laws, and trace symmetry. -/
@[expose] def IsBorelGmaAlgebra (D : ReducibleBorelGmaDeformDatum O R k G r B) : Prop :=
  (∀ i h l j (x : B i h) (y : B h l) (z : B l j),
    D.gmaMul i l j (D.gmaMul i h l x y) z = D.gmaMul i h j x (D.gmaMul h l j y z)) ∧
  (∀ i : Fin r, D.diagProj i (D.diagUnit i) = 1) ∧
  (∀ i j (x : B i i) (y : B i j), D.gmaMul i i j x y = D.diagProj i x • y) ∧
  (∀ i j (x : B i j) (y : B j j), D.gmaMul i j j x y = D.diagProj j y • x) ∧
  (∀ i j (x : B i j) (y : B j i),
    D.diagProj i (D.gmaMul i j i x y) = D.diagProj j (D.gmaMul j i j y x))

/-- Standalone representation axioms: unitality, GMA multiplicativity, residual diagonals. -/
@[expose] def IsBorelGmaRep (D : ReducibleBorelGmaDeformDatum O R k G r B) : Prop :=
  (∀ i j : Fin r, D.repCoord 1 i j = if h : i = j then h ▸ D.diagUnit i else 0) ∧
  (∀ (g₁ g₂ : G) (i j : Fin r),
    D.repCoord (g₁ * g₂) i j =
      ∑ h : Fin r, D.gmaMul i h j (D.repCoord g₁ i h) (D.repCoord g₂ h j)) ∧
  (∀ (g : G) (i : Fin r), algebraMap R k (D.diagProj i (D.repCoord g i i)) = (D.resChar i g : k))

/-- Standalone conjugate-self-duality anti-involution axioms for `D`. -/
@[expose] def IsConjSelfDualGma (D : ReducibleBorelGmaDeformDatum O R k G r B) : Prop :=
  (∀ i : Fin r, D.indexInv (D.indexInv i) = i) ∧
  (∀ g : G, D.conjAut (D.conjAut g) = g) ∧
  (∀ g : G, D.polMult (D.conjAut g) = D.polMult g) ∧
  IsConjSelfDualChars D.conjAut D.polMult D.indexInv D.resChar ∧
  (∀ i j (x : B i j), HEq (D.antiInv (D.indexInv j) (D.indexInv i) (D.antiInv i j x)) x) ∧
  (∀ i h j (x : B i h) (y : B h j),
    D.antiInv i j (D.gmaMul i h j x y) =
      D.gmaMul (D.indexInv j) (D.indexInv h) (D.indexInv i)
        (D.antiInv h j y) (D.antiInv i h x)) ∧
  (∀ i (x : B i i), D.diagProj (D.indexInv i) (D.antiInv i i x) = D.diagProj i x)

/-- Pairwise `(i, j)` corner trace pairing ideal `I_{i,j}(D) <= R`. -/
@[expose] def blockPairIdeal (D : ReducibleBorelGmaDeformDatum O R k G r B) (i j : Fin r) :
    Ideal R := Ideal.span (Set.range fun p : B i j × B j i ↦ D.diagProj i (D.gmaMul i j i p.1 p.2))

/-- Total reducibility ideal `I_tot(D) = sup_{i != j} I_{i,j}(D) <= R`. -/
@[expose] def totalRedIdeal (D : ReducibleBorelGmaDeformDatum O R k G r B) : Ideal R :=
  ⨆ (i : Fin r) (j : {j : Fin r // i ≠ j}), blockPairIdeal D i j.1

/-- Residual reducibility predicate: `totalRedIdeal D <= borelAugIdeal R k`. -/
@[expose] def IsResidualReducibleGma (D : ReducibleBorelGmaDeformDatum O R k G r B) : Prop :=
  totalRedIdeal D ≤ borelAugIdeal R k

/-- Membership characterization for `blockPairIdeal D i j <= J`. -/
theorem blockPairIdeal_le_iff (D : ReducibleBorelGmaDeformDatum O R k G r B) (i j : Fin r)
    (J : Ideal R) :
    blockPairIdeal D i j ≤ J ↔
      ∀ (x : B i j) (y : B j i), D.diagProj i (D.gmaMul i j i x y) ∈ J :=
  Ideal.span_le.trans ⟨fun h x y ↦ h ⟨(x, y), rfl⟩, fun h _ ⟨⟨x, y⟩, hxy⟩ ↦ hxy ▸ h x y⟩

/-- Membership characterization for `totalRedIdeal D <= J`. -/
theorem totalRedIdeal_le_iff (D : ReducibleBorelGmaDeformDatum O R k G r B) (J : Ideal R) :
    totalRedIdeal D ≤ J ↔ ∀ (i j : Fin r), i ≠ j →
      ∀ (x : B i j) (y : B j i), D.diagProj i (D.gmaMul i j i x y) ∈ J := by
  simp only [totalRedIdeal, iSup_le_iff, Subtype.forall, blockPairIdeal_le_iff]

/-- Symmetry `I_{i,j}(D) = I_{j,i}(D)` from trace symmetry of a valid Borel GMA. -/
theorem blockPairIdeal_symm {D : ReducibleBorelGmaDeformDatum O R k G r B}
    (hAlg : IsBorelGmaAlgebra D) (i j : Fin r) : blockPairIdeal D i j = blockPairIdeal D j i :=
  le_antisymm ((blockPairIdeal_le_iff D _ _ _).mpr fun x y ↦
      hAlg.2.2.2.2 i j x y ▸ Ideal.subset_span ⟨(y, x), rfl⟩)
    ((blockPairIdeal_le_iff D _ _ _).mpr fun x y ↦
      hAlg.2.2.2.2 j i x y ▸ Ideal.subset_span ⟨(y, x), rfl⟩)

/-- `totalRedIdeal D` equals the supremum over upper-triangular pairs `i < j`. -/
theorem totalRedIdeal_eq_iSup_lt {D : ReducibleBorelGmaDeformDatum O R k G r B}
    (hAlg : IsBorelGmaAlgebra D) :
    totalRedIdeal D = ⨆ (i : Fin r) (j : {j : Fin r // i < j}), blockPairIdeal D i j.1 :=
  le_antisymm ((totalRedIdeal_le_iff D _).mpr fun i j hij x y ↦ by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Ideal.mem_iSup_of_mem i
        (Ideal.mem_iSup_of_mem ⟨j, hlt⟩ (Ideal.subset_span ⟨(x, y), rfl⟩))
    · rw [hAlg.2.2.2.2 i j x y]
      exact Ideal.mem_iSup_of_mem j
        (Ideal.mem_iSup_of_mem ⟨i, hgt⟩ (Ideal.subset_span ⟨(y, x), rfl⟩)))
    (iSup_le fun i ↦ iSup_le fun j ↦ le_iSup_of_le i (le_iSup_of_le ⟨j.1, ne_of_lt j.2⟩ le_rfl))

private theorem antiInv_bijective {D : ReducibleBorelGmaDeformDatum O R k G r B}
    (hCsd : IsConjSelfDualGma D) (i j : Fin r) : Function.Bijective (D.antiInv i j) := by
  have hτ := hCsd.1; have hinv := hCsd.2.2.2.2.1
  refine ⟨fun x y hxy ↦ eq_of_heq ((hinv i j x).symm.trans <| by rw [hxy]; exact hinv i j y),
    fun y ↦ ?_⟩
  have h1 : ∀ {i' j' : Fin r} (hi : i' = i) (hj : j' = j) (z : B i' j'),
      ∃ x : B i j, HEq (D.antiInv i j x) (D.antiInv i' j' z) := by
    rintro _ _ rfl rfl z; exact ⟨z, HEq.rfl⟩
  obtain ⟨x, hx⟩ := h1 (hτ i) (hτ j) (D.antiInv (D.indexInv j) (D.indexInv i) y)
  exact ⟨x, eq_of_heq (hx.trans (hinv (D.indexInv j) (D.indexInv i) y))⟩

/-- Conjugate-self-dual symmetry of pairing ideals: `I_{i,j}(D) = I_{tau j, tau i}(D)`. -/
theorem blockPairIdeal_conjSelfDual {D : ReducibleBorelGmaDeformDatum O R k G r B}
    (hAlg : IsBorelGmaAlgebra D) (hCsd : IsConjSelfDualGma D) (i j : Fin r) :
    blockPairIdeal D i j = blockPairIdeal D (D.indexInv j) (D.indexInv i) := by
  have hbij := antiInv_bijective hCsd
  rcases hCsd with ⟨_, _, _, _, _, hmul, hdiag⟩
  refine le_antisymm ((blockPairIdeal_le_iff D _ _ _).mpr fun x y ↦ ?_)
    ((blockPairIdeal_le_iff D _ _ _).mpr fun u v ↦ ?_)
  · rw [← hdiag i (D.gmaMul i j i x y), hmul i j i x y, hAlg.2.2.2.2 (D.indexInv i) (D.indexInv j)]
    exact Ideal.subset_span ⟨(D.antiInv i j x, D.antiInv j i y), rfl⟩
  · obtain ⟨x, rfl⟩ := (hbij i j).2 u; obtain ⟨y, rfl⟩ := (hbij j i).2 v
    rw [← hAlg.2.2.2.2 (D.indexInv i) (D.indexInv j), ← hmul i j i x y, hdiag i]
    exact Ideal.subset_span ⟨(x, y), rfl⟩

/-- Diagonal `R`-linear equivalence `B i i ≃ₗ[R] R` deduced from `IsBorelGmaAlgebra D`. -/
@[expose] def diagLinearEquiv (D : ReducibleBorelGmaDeformDatum O R k G r B)
    (hAlg : IsBorelGmaAlgebra D) (i : Fin r) : B i i ≃ₗ[R] R where
  toLinearMap := D.diagProj i
  invFun s := s • D.diagUnit i
  left_inv x := by
    have h1 := hAlg.2.2.1 i i x (D.diagUnit i); have h2 := hAlg.2.2.2.1 i i x (D.diagUnit i)
    rw [hAlg.2.1 i, one_smul] at h2; exact (h2.symm.trans h1).symm
  right_inv s := by
    change D.diagProj i (s • D.diagUnit i) = s; rw [map_smul, hAlg.2.1 i, smul_eq_mul, mul_one]

/-- Canonical bridge to `PseudocharReducibility.GenMatrixAlg`. -/
@[expose] def toGenMatrixAlg (D : ReducibleBorelGmaDeformDatum O R k G r B)
    (hAlg : IsBorelGmaAlgebra D) : GenMatrixAlg R (Fin r) B :=
  ⟨diagLinearEquiv D hAlg, D.gmaMul, hAlg.1, hAlg.2.2.1, hAlg.2.2.2.1, hAlg.2.2.2.2⟩

/-- Exact match between `totalRedIdeal D` and `(toGenMatrixAlg D hAlg).totalReducibilityIdeal`. -/
theorem totalRedIdeal_eq_toGenMatrixAlg (D : ReducibleBorelGmaDeformDatum O R k G r B)
    (hAlg : IsBorelGmaAlgebra D) :
    totalRedIdeal D = (toGenMatrixAlg D hAlg).totalReducibilityIdeal :=
  le_antisymm ((totalRedIdeal_le_iff D _).mpr fun i j hij x y ↦
      Ideal.subset_span ⟨i, j, hij, x, y, rfl⟩)
    (Ideal.span_le.mpr fun _ ⟨i, j, hij, x, y, h⟩ ↦ h ▸ Ideal.mem_iSup_of_mem i
      (Ideal.mem_iSup_of_mem ⟨j, hij⟩ (Ideal.subset_span ⟨(x, y), rfl⟩)))

/-- Canonical GMA group representation `G ->* GmaElem (toGenMatrixAlg D hAlg)`. -/
@[expose] def toGmaMonoidHom (D : ReducibleBorelGmaDeformDatum O R k G r B)
    (hAlg : IsBorelGmaAlgebra D) (hRep : IsBorelGmaRep D) :
    G →* GmaElem (toGenMatrixAlg D hAlg) :=
  ⟨⟨fun g ↦ ⟨D.repCoord g⟩, GmaElem.ext fun i j ↦ by
    change D.repCoord 1 i j = _; rw [GmaElem.one_entry, hRep.1 i j]
    split_ifs with h <;> [subst h; rfl]; simp [toGenMatrixAlg, diagLinearEquiv]⟩,
   fun g₁ g₂ ↦ GmaElem.ext fun i j ↦ by
    change D.repCoord (g₁ * g₂) i j = _; rw [GmaElem.mul_entry]; exact hRep.2.1 g₁ g₂ i j⟩

/-- The residual trace of `toGmaMonoidHom D hAlg hRep` equals `resCharSumPseudochar D.resChar`. -/
theorem trace_toGmaMonoidHom_mod_augIdeal (D : ReducibleBorelGmaDeformDatum O R k G r B)
    (hAlg : IsBorelGmaAlgebra D) (hRep : IsBorelGmaRep D) (g : G) :
    algebraMap R k ((toGenMatrixAlg D hAlg).trace (toGmaMonoidHom D hAlg hRep g)) =
      resCharSumPseudochar D.resChar g := by
  change algebraMap R k (∑ i : Fin r, D.diagProj i (D.repCoord g i i)) = _
  rw [map_sum, resCharSumPseudochar_apply]
  exact Finset.sum_congr rfl fun i _ ↦ hRep.2.2 g i

end BorelGmaDatum

/-! ### 3. Global Ext1, Bloch-Kato Selmer Subspaces, and Twisted Cocycle Bridge -/
section GlobalExtAndSelmer
variable {G : Type uG} [Monoid G] {k : Type uK} [Field k]

/-- Degree-`1` twisted Hochschild differential `(d^1 c)(g_1, g_2)` for `Hom_k(chi_j, chi_i)`. -/
@[expose] def galDiff1 (chi_i chi_j : G →* kˣ) : (G → k) →ₗ[k] (G × G → k) :=
  ⟨⟨fun c p ↦ (chi_i p.1 : k) * c p.2 - c (p.1 * p.2) + c p.1 * (chi_j p.2 : k),
    fun _ _ ↦ funext fun _ ↦ by simp only [Pi.add_apply]; ring⟩,
   fun _ _ ↦ funext fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring⟩

/-- Twisted `1`-cocycle space `Z^1(G, Hom_k(chi_j, chi_i)) = ker (galDiff1 chi_i chi_j)`. -/
@[expose] def galCocycleSubmod (chi_i chi_j : G →* kˣ) : Submodule k (G → k) :=
  LinearMap.ker (galDiff1 chi_i chi_j)

/-- Membership in `galCocycleSubmod chi_i chi_j` is the twisted `1`-cocycle identity. -/
theorem mem_galCocycleSubmod_iff {chi_i chi_j : G →* kˣ} {c : G → k} :
    c ∈ galCocycleSubmod chi_i chi_j ↔
      ∀ g₁ g₂ : G, c (g₁ * g₂) = (chi_i g₁ : k) * c g₂ + c g₁ * (chi_j g₂ : k) :=
  ⟨fun hc g₁ g₂ ↦ by
    have h : (chi_i g₁ : k) * c g₂ - c (g₁ * g₂) + c g₁ * (chi_j g₂ : k) = 0 :=
      congrFun (LinearMap.mem_ker.mp hc) (g₁, g₂)
    linear_combination -h,
   fun hc ↦ LinearMap.mem_ker.mpr <| funext fun ⟨g₁, g₂⟩ ↦ by
    change (chi_i g₁ : k) * c g₂ - c (g₁ * g₂) + c g₁ * (chi_j g₂ : k) = 0; rw [hc g₁ g₂]; ring⟩

/-- Degree-`0` twisted coboundary differential `(d^0 b)(g) = (chi_j(g) - chi_i(g)) * b`. -/
@[expose] def galDiff0 (chi_i chi_j : G →* kˣ) : k →ₗ[k] (G → k) :=
  ⟨⟨fun b g ↦ ((chi_j g : k) - (chi_i g : k)) * b,
    fun _ _ ↦ funext fun _ ↦ by simp only [Pi.add_apply]; ring⟩,
   fun _ _ ↦ funext fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring⟩

/-- Cochain complex identity `galDiff1 ∘ galDiff0 = 0`. -/
theorem galDiff1_comp_galDiff0 (chi_i chi_j : G →* kˣ) :
    (galDiff1 chi_i chi_j).comp (galDiff0 chi_i chi_j) = 0 :=
  LinearMap.ext fun b ↦ funext fun ⟨g₁, g₂⟩ ↦ by
    change (chi_i g₁ : k) * (((chi_j g₂ : k) - (chi_i g₂ : k)) * b) -
      (((chi_j (g₁ * g₂) : k) - (chi_i (g₁ * g₂) : k)) * b) +
      (((chi_j g₁ : k) - (chi_i g₁ : k)) * b) * (chi_j g₂ : k) = 0
    simp only [map_mul, Units.val_mul]; ring

/-- Twisted `1`-coboundary subspace `B^1(G, Hom_k(chi_j, chi_i)) = range (galDiff0 chi_i chi_j)`. -/
@[expose] def galCoboundSubmod (chi_i chi_j : G →* kˣ) : Submodule k (G → k) :=
  LinearMap.range (galDiff0 chi_i chi_j)

/-- Corestricted coboundary map `k ->_k galCocycleSubmod chi_i chi_j`. -/
@[expose] def coboundToCocycle (chi_i chi_j : G →* kˣ) : k →ₗ[k] galCocycleSubmod chi_i chi_j :=
  LinearMap.codRestrict (galCocycleSubmod chi_i chi_j) (galDiff0 chi_i chi_j) fun b ↦
    LinearMap.mem_ker.mpr <| congrArg (fun f : k →ₗ[k] (G × G → k) ↦ f b)
      (galDiff1_comp_galDiff0 chi_i chi_j)

/-- Global Galois extension group `Ext^1_{k[G]}(chi_j, chi_i) = Z^1 / B^1`. -/
abbrev GlobalExt1 (chi_j chi_i : G →* kˣ) : Type (max uG uK) :=
  galCocycleSubmod chi_i chi_j ⧸ LinearMap.range (coboundToCocycle chi_i chi_j)

/-- Canonical cohomology class projection `Z^1 ->_k GlobalExt1 chi_j chi_i`. -/
@[expose] def ext1Mk (chi_i chi_j : G →* kˣ) :
    galCocycleSubmod chi_i chi_j →ₗ[k] GlobalExt1 chi_j chi_i :=
  (LinearMap.range (coboundToCocycle chi_i chi_j)).mkQ

/-- Vanishing characterization of cohomology classes in `GlobalExt1`. -/
theorem ext1Mk_eq_zero_iff (chi_i chi_j : G →* kˣ) (c : galCocycleSubmod chi_i chi_j) :
    ext1Mk chi_i chi_j c = 0 ↔ (c : G → k) ∈ galCoboundSubmod chi_i chi_j := by
  rw [ext1Mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨fun ⟨b, hb⟩ ↦ ⟨b, congrArg Subtype.val hb⟩, fun ⟨b, hb⟩ ↦ ⟨b, Subtype.ext hb⟩⟩

/-- For `chi_i = chi_j`, `ext1Mk chi chi` is injective (`Ext^1(chi, chi) ≅ Z^1(chi, chi)`). -/
theorem ext1Mk_self_injective (chi : G →* kˣ) : Function.Injective (ext1Mk chi chi) :=
  (injective_iff_map_eq_zero _).mpr fun _ hc ↦ let ⟨_, hb⟩ := (ext1Mk_eq_zero_iff _ _ _).mp hc
    Subtype.ext <| hb.symm.trans <| funext fun g ↦ by
      change ((chi g : k) - (chi g : k)) * _ = 0; ring

/-- Bridge between `galCocycleSubmod` and `PseudocharReducibility.IsTwistedOneCocycle`. -/
theorem mem_galCocycleSubmod_iff_isTwistedOneCocycle (chi_i chi_j : G →* kˣ) (c : G → k) :
    c ∈ galCocycleSubmod chi_i chi_j ↔
      IsTwistedOneCocycle (chi_i * chi_j⁻¹) (fun g ↦ (((chi_j g)⁻¹ : kˣ) : k) * c g) := by
  have hinv : ∀ g₁ g₂ : G, (((chi_j (g₁ * g₂))⁻¹ : kˣ) : k) =
      (((chi_j g₁)⁻¹ : kˣ) : k) * (((chi_j g₂)⁻¹ : kˣ) : k) := fun g₁ g₂ ↦ by
    simp only [map_mul, mul_inv, Units.val_mul]
  have hmul : ∀ g : G, (chi_j g : k) * (((chi_j g)⁻¹ : kˣ) : k) = 1 :=
    fun g ↦ by exact_mod_cast Units.mul_inv (chi_j g)
  rw [mem_galCocycleSubmod_iff]
  constructor <;> intro hc g₁ g₂
  · exact show (((chi_j (g₁ * g₂))⁻¹ : kˣ) : k) * c (g₁ * g₂) =
      (((chi_j g₁)⁻¹ : kˣ) : k) * c g₁ + ((chi_i * chi_j⁻¹) g₁ : k) • ((((chi_j g₂)⁻¹ : kˣ) : k) *
        c g₂) from by
      rw [hinv, hc g₁ g₂, MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul, smul_eq_mul]
      linear_combination (((chi_j g₁)⁻¹ : kˣ) : k) * c g₁ * hmul g₂
  · have h := hc g₁ g₂
    change (((chi_j (g₁ * g₂))⁻¹ : kˣ) : k) * c (g₁ * g₂) = _ at h
    rw [hinv, MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul, smul_eq_mul] at h
    have hm12 := hmul g₁; have hm2 := hmul g₂
    linear_combination (chi_j g₁ : k) * (chi_j g₂ : k) * h + c g₁ * (chi_j g₂ : k) * hm12 +
      ((chi_i g₁ : k) * c g₂ - c (g₁ * g₂)) *
        ((chi_j g₂ : k) * (((chi_j g₂)⁻¹ : kˣ) : k) * hm12 + hm2)

/-- Restriction homomorphism `GlobalExt1 chi_j chi_i ->_k GlobalExt1 (chi_j ∘ ι) (chi_i ∘ ι)`. -/
@[expose] def ext1Restrict {H : Type uL} [Monoid H] (ι : H →* G) (chi_i chi_j : G →* kˣ) :
    GlobalExt1 chi_j chi_i →ₗ[k] GlobalExt1 (chi_j.comp ι) (chi_i.comp ι) :=
  Submodule.mapQ _ _ ⟨⟨fun c ↦ ⟨fun h ↦ c.1 (ι h), mem_galCocycleSubmod_iff.mpr fun h₁ h₂ ↦ by
      rw [map_mul]; exact (mem_galCocycleSubmod_iff.mp c.2) (ι h₁) (ι h₂)⟩, fun _ _ ↦ rfl⟩,
    fun _ _ ↦ rfl⟩ (by rintro c ⟨b, rfl⟩; exact ⟨b, Subtype.ext (funext fun _ ↦ rfl)⟩)

end GlobalExtAndSelmer

/-- Data-only local Bloch-Kato Selmer condition for `Ext^1_{k[G]}(chi_j, chi_i)`. -/
structure SelmerLocalCondition (G : Type uG) (k : Type uK) [Monoid G] [Field k]
    (chi_j chi_i : G →* kˣ) (Places : Type uP) (LocG : Places → Type uL)
    [∀ v, Monoid (LocG v)] where
  /-- Decomposition-group homomorphisms `iota_v : G_v ->* G`. -/
  decompHom : ∀ v : Places, LocG v →* G
  /-- Local Selmer (crystalline / unramified) condition `L_v <= Ext^1_{k[G_v]}(chi_j, chi_i)`. -/
  localSubspace : ∀ v : Places,
    Submodule k (GlobalExt1 (chi_j.comp (decompHom v)) (chi_i.comp (decompHom v)))

section GlobalSelmerSubspace
variable {G : Type uG} [Monoid G] {k : Type uK} [Field k]

/-- Bloch-Kato / local-condition Selmer subspace `H^1_S(G, Hom_k(chi_j, chi_i)) <= GlobalExt1`. -/
@[expose] def SelmerExt1 {chi_j chi_i : G →* kˣ} {Places : Type uP} {LocG : Places → Type uL}
    [∀ v, Monoid (LocG v)] (S : SelmerLocalCondition G k chi_j chi_i Places LocG) :
    Submodule k (GlobalExt1 chi_j chi_i) :=
  ⨅ v : Places, (S.localSubspace v).comap (ext1Restrict (S.decompHom v) chi_i chi_j)

/-- Dimension monotonicity: `finrank_k (SelmerExt1 S) <= finrank_k (GlobalExt1 chi_j chi_i)`. -/
theorem finrank_selmerExt1_le_globalExt1 {chi_j chi_i : G →* kˣ} {Places : Type uP}
    {LocG : Places → Type uL} [∀ v, Monoid (LocG v)]
    (S : SelmerLocalCondition G k chi_j chi_i Places LocG)
    [Module.Finite k (GlobalExt1 chi_j chi_i)] :
    Module.finrank k (SelmerExt1 S) ≤ Module.finrank k (GlobalExt1 chi_j chi_i) :=
  Submodule.finrank_le _

end GlobalSelmerSubspace

/-! ### 4. Reduced Off-Diagonal Blocks, Cotangent Duality, and Universal Cotangent Bounds -/
section ReducedCotangentAndBounds
variable {O : Type uO} {R : Type uR} {k : Type uK} {G : Type uG}
  [CommRing O] [CommRing R] [Field k] [Monoid G]
  [Algebra O R] [Algebra O k] [Algebra R k]
  {r : ℕ} {B : Fin r → Fin r → Type uB}
  [∀ i j, AddCommGroup (B i j)] [∀ i j, Module R (B i j)]

/-- Decomposable intermediate-path submodule `P_{i,j}(D) = sum_{h != i, j} B_{i,h} B_{h,j}`. -/
@[expose] def pathSubmod (D : ReducibleBorelGmaDeformDatum O R k G r B) (i j : Fin r) :
    Submodule R (B i j) := ⨆ (h : {h : Fin r // h ≠ i ∧ h ≠ j}),
  Submodule.span R (Set.range fun p : B i h.1 × B h.1 j ↦ D.gmaMul i h.1 j p.1 p.2)

private theorem gmaMul_mem_pathSubmod (D : ReducibleBorelGmaDeformDatum O R k G r B)
    {i h j : Fin r} (hhi : h ≠ i) (hhj : h ≠ j) (x : B i h) (y : B h j) :
    D.gmaMul i h j x y ∈ pathSubmod D i j :=
  Submodule.mem_iSup_of_mem ⟨h, hhi, hhj⟩ (Submodule.subset_span ⟨(x, y), rfl⟩)

/-- Reduced off-diagonal quotient relation `m_R * B_{i,j} + P_{i,j}(D)`. -/
@[expose] def reducedOffDiagRel (D : ReducibleBorelGmaDeformDatum O R k G r B) (i j : Fin r) :
    Submodule R (B i j) := borelAugIdeal R k • (⊤ : Submodule R (B i j)) ⊔ pathSubmod D i j

/-- Reduced off-diagonal block `B'_{i,j}(D) = B_{i,j} / (m_R B_{i,j} + P_{i,j}(D))`. -/
abbrev ReducedOffDiagBlock (D : ReducibleBorelGmaDeformDatum O R k G r B) (i j : Fin r) :
    Type uB := B i j ⧸ reducedOffDiagRel D i j

/-- Canonical `R`-linear projection `B i j ->_R ReducedOffDiagBlock D i j`. -/
@[expose] def reducedOffDiagMk (D : ReducibleBorelGmaDeformDatum O R k G r B) (i j : Fin r) :
    B i j →ₗ[R] ReducedOffDiagBlock D i j := (reducedOffDiagRel D i j).mkQ

/-- Canonical `k`-module structure on an `R`-module annihilated by `borelAugIdeal R k`. -/
@[expose, instance_reducible] noncomputable def augQuotModuleK {M : Type*} [AddCommGroup M]
    [Module R M] (hsurj : Function.Surjective (algebraMap R k))
    (hann : ∀ a ∈ borelAugIdeal R k, ∀ m : M, a • m = 0) : Module k M :=
  have heq : ∀ {s t : R} (m : M), algebraMap R k s = algebraMap R k t → s • m = t • m :=
    fun {s t} m h ↦ sub_eq_zero.mp <| (sub_smul s t m).symm.trans <|
      hann (s - t) (by change algebraMap R k (s - t) = 0; rw [map_sub, h, sub_self]) m
  { smul := fun c m ↦ Classical.choose (hsurj c) • m
    one_smul := fun m ↦ (heq m ((Classical.choose_spec (hsurj 1)).trans (map_one _).symm)).trans
      (one_smul R m)
    mul_smul := fun c₁ c₂ m ↦ (heq m (by
      rw [Classical.choose_spec (hsurj _), map_mul, Classical.choose_spec (hsurj c₁),
        Classical.choose_spec (hsurj c₂)])).trans (mul_smul _ _ m)
    smul_zero := fun _ ↦ smul_zero _, smul_add := fun _ _ _ ↦ smul_add _ _ _
    add_smul := fun c₁ c₂ m ↦ (heq m (by
      rw [Classical.choose_spec (hsurj _), map_add, Classical.choose_spec (hsurj c₁),
        Classical.choose_spec (hsurj c₂)])).trans (add_smul _ _ m)
    zero_smul := fun m ↦ (heq m ((Classical.choose_spec (hsurj 0)).trans (map_zero _).symm)).trans
      (zero_smul R m) }

/-- Scalar action compatibility: `algebraMap R k s •_k m = s •_R m` under `augQuotModuleK`. -/
theorem augQuotModuleK_smul {M : Type*} [AddCommGroup M] [Module R M]
    (hsurj : Function.Surjective (algebraMap R k))
    (hann : ∀ a ∈ borelAugIdeal R k, ∀ m : M, a • m = 0) (s : R) (m : M) :
    @HSMul.hSMul k M M (@instHSMul k M (augQuotModuleK hsurj hann).toSMul)
      (algebraMap R k s) m = s • m :=
  sub_eq_zero.mp <| (sub_smul _ s m).symm.trans <| hann (_ - s) (by
    change algebraMap R k (_ - s) = 0
    rw [map_sub, Classical.choose_spec (hsurj (algebraMap R k s)), sub_self]) m

/-- Equivalence `(M →ₗ[R] k) ≃ₗ[k] (M →ₗ[k] k)` when `borelAugIdeal R k` annihilates `M`. -/
noncomputable def homREquivDualK {M : Type*} [AddCommGroup M] [Module R M]
    (hsurj : Function.Surjective (algebraMap R k))
    (hann : ∀ a ∈ borelAugIdeal R k, ∀ m : M, a • m = 0) :
    let _ : Module k M := augQuotModuleK hsurj hann
    (M →ₗ[R] k) ≃ₗ[k] (M →ₗ[k] k) :=
  let _ : Module k M := augQuotModuleK hsurj hann
  { toFun := fun f ↦
      { toFun := f, map_add' := f.map_add
        map_smul' := fun c m ↦ by
          obtain ⟨s, rfl⟩ := hsurj c
          rw [augQuotModuleK_smul hsurj hann s m, f.map_smul, Algebra.smul_def,
            RingHom.id_apply, smul_eq_mul] }
    invFun := fun g ↦
      { toFun := g, map_add' := g.map_add
        map_smul' := fun s m ↦ by
          rw [← augQuotModuleK_smul hsurj hann s m, g.map_smul, RingHom.id_apply,
            smul_eq_mul, Algebra.smul_def] }
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Dual injection `(V →ₗ[k] k) →ₗ[k] W` implies `Module.Finite k V` and `finrank k V ≤ finrank`. -/
theorem finrank_le_of_dual_injective {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [Module.Finite k W]
    (Φ : (V →ₗ[k] k) →ₗ[k] W) (hΦ : Function.Injective Φ) :
    Module.Finite k V ∧ Module.finrank k V ≤ Module.finrank k W := by
  have _ : Module.Finite k (V →ₗ[k] k) := Module.Finite.of_injective Φ hΦ
  have hfinV : Module.Finite k V := Module.Finite.of_injective (Module.Dual.eval k V) <|
    (injective_iff_map_eq_zero _).mpr fun v hv ↦ LinearMap.SeparatingLeft.eval (R := k) (M := V)
      v fun f ↦ congrArg (fun φ ↦ φ f) hv
  exact ⟨hfinV,
    Subspace.dual_finrank_eq.symm.trans_le (LinearMap.finrank_le_finrank_of_injective hΦ)⟩

private theorem gmaMul_cast_mid (D : ReducibleBorelGmaDeformDatum O R k G r B)
    (i a b j : Fin r) (hab : a = b) (u : B i a) (v : B a j) :
    D.gmaMul i b j (hab ▸ u) (hab ▸ v) = D.gmaMul i a j u v := by subst hab; rfl

/-- Anti-involution `ReducedOffDiagBlock D i j ≃ₗ[R] ReducedOffDiagBlock D (tau j) (tau i)`. -/
noncomputable def reducedOffDiagBlockAntiInvEquiv
    (D : ReducibleBorelGmaDeformDatum O R k G r B) (hCsd : IsConjSelfDualGma D) (i j : Fin r) :
    ReducedOffDiagBlock D i j ≃ₗ[R] ReducedOffDiagBlock D (D.indexInv j) (D.indexInv i) := by
  have hτ := hCsd.1; have hbij := antiInv_bijective hCsd; have hmul := hCsd.2.2.2.2.2.1
  let e : B i j ≃ₗ[R] B (D.indexInv j) (D.indexInv i) :=
    LinearEquiv.ofBijective (D.antiInv i j) (hbij i j)
  have hfwd : reducedOffDiagRel D i j ≤
      (reducedOffDiagRel D (D.indexInv j) (D.indexInv i)).comap (D.antiInv i j) := by
    refine sup_le (Submodule.smul_le.mpr fun a ha x _ ↦ ?_)
      (iSup_le fun h ↦ Submodule.span_le.mpr ?_)
    · change D.antiInv i j (a • x) ∈ reducedOffDiagRel D _ _
      rw [map_smul]; exact Submodule.mem_sup_left (Submodule.smul_mem_smul ha trivial)
    · rintro _ ⟨⟨x, y⟩, rfl⟩
      change D.antiInv i j (D.gmaMul i h.1 j x y) ∈ reducedOffDiagRel D _ _
      rw [hmul i h.1 j x y]
      exact Submodule.mem_sup_right (gmaMul_mem_pathSubmod D
        (fun he ↦ h.2.2 (by have := congrArg D.indexInv he; rwa [hτ, hτ] at this))
        (fun he ↦ h.2.1 (by have := congrArg D.indexInv he; rwa [hτ, hτ] at this)) _ _)
  have hbwd : reducedOffDiagRel D (D.indexInv j) (D.indexInv i) ≤
      (reducedOffDiagRel D i j).comap e.symm.toLinearMap := by
    refine sup_le (Submodule.smul_le.mpr fun a ha y _ ↦ ?_)
      (iSup_le fun h ↦ Submodule.span_le.mpr ?_)
    · change e.symm (a • y) ∈ reducedOffDiagRel D i j
      rw [map_smul]; exact Submodule.mem_sup_left (Submodule.smul_mem_smul ha trivial)
    · rintro _ ⟨⟨u, v⟩, rfl⟩
      change e.symm (D.gmaMul (D.indexInv j) h.1 (D.indexInv i) u v) ∈ reducedOffDiagRel D i j
      have hτh := hτ h.1
      let e1 := LinearEquiv.ofBijective (D.antiInv (D.indexInv h.1) j) (hbij _ j)
      let e2 := LinearEquiv.ofBijective (D.antiInv i (D.indexInv h.1)) (hbij i _)
      let y := e1.symm (hτh.symm ▸ u); let x := e2.symm (hτh.symm ▸ v)
      have hxy : e (D.gmaMul i (D.indexInv h.1) j x y) =
          D.gmaMul (D.indexInv j) h.1 (D.indexInv i) u v := by
        change D.antiInv i j (D.gmaMul i (D.indexInv h.1) j x y) = _
        rw [hmul i (D.indexInv h.1) j x y,
          show D.antiInv (D.indexInv h.1) j y = hτh.symm ▸ u from e1.apply_symm_apply _,
          show D.antiInv i (D.indexInv h.1) x = hτh.symm ▸ v from e2.apply_symm_apply _]
        exact gmaMul_cast_mid D _ h.1 _ _ hτh.symm u v
      rw [← hxy, e.symm_apply_apply]
      exact Submodule.mem_sup_right (gmaMul_mem_pathSubmod D
        (fun he ↦ h.2.2 (by have := congrArg D.indexInv he; rwa [hτ] at this))
        (fun he ↦ h.2.1 (by have := congrArg D.indexInv he; rwa [hτ] at this)) x y)
  exact
    { toLinearMap := Submodule.mapQ _ _ (D.antiInv i j) hfwd
      invFun := Submodule.mapQ _ _ e.symm.toLinearMap hbwd
      left_inv := fun q ↦ by
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
        change Submodule.Quotient.mk (e.symm (e x)) = Submodule.Quotient.mk x
        rw [e.symm_apply_apply]
      right_inv := fun q ↦ by
        obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
        change Submodule.Quotient.mk (e (e.symm y)) = Submodule.Quotient.mk y
        rw [e.apply_symm_apply] }

/-- Raw `(i, j)` off-diagonal cochain `c_f(g) = f(q_{i,j}(rho_{i,j}(g)))`. -/
@[expose] def offDiagRawCocycle (D : ReducibleBorelGmaDeformDatum O R k G r B) (i j : Fin r)
    (f : ReducedOffDiagBlock D i j →ₗ[R] k) (g : G) : k :=
  f (reducedOffDiagMk D i j (D.repCoord g i j))

/-- Bellaiche-Chenevier Cocycle Law: `offDiagRawCocycle` is a twisted `1`-cocycle (`i ≠ j`). -/
theorem offDiagRawCocycle_mem_cocycle {D : ReducibleBorelGmaDeformDatum O R k G r B}
    (hAlg : IsBorelGmaAlgebra D) (hRep : IsBorelGmaRep D) {i j : Fin r} (hij : i ≠ j)
    (f : ReducedOffDiagBlock D i j →ₗ[R] k) :
    offDiagRawCocycle D i j f ∈ galCocycleSubmod (D.resChar i) (D.resChar j) := by
  rw [mem_galCocycleSubmod_iff]; intro g₁ g₂
  change f (reducedOffDiagMk D i j (D.repCoord (g₁ * g₂) i j)) =
    (D.resChar i g₁ : k) * f (reducedOffDiagMk D i j (D.repCoord g₂ i j)) +
    f (reducedOffDiagMk D i j (D.repCoord g₁ i j)) * (D.resChar j g₂ : k)
  rw [hRep.2.1 g₁ g₂ i j, map_sum, map_sum]
  have hterm : ∀ h : Fin r,
      f (reducedOffDiagMk D i j (D.gmaMul i h j (D.repCoord g₁ i h) (D.repCoord g₂ h j))) =
        if h = i then (D.resChar i g₁ : k) * f (reducedOffDiagMk D i j (D.repCoord g₂ i j))
        else if h = j then f (reducedOffDiagMk D i j (D.repCoord g₁ i j)) * (D.resChar j g₂ : k)
        else 0 := fun h ↦ by
    by_cases hhi : h = i
    · subst hhi; simp only [↓reduceIte, hAlg.2.2.1, map_smul, Algebra.smul_def, hRep.2.2 g₁ h]
    · by_cases hhj : h = j
      · subst hhj; simp only [hhi, ↓reduceIte, hAlg.2.2.2.1, map_smul, Algebra.smul_def,
          hRep.2.2 g₂ h, mul_comm]
      · simp only [hhi, hhj, ↓reduceIte]
        have hmem : D.gmaMul i h j (D.repCoord g₁ i h) (D.repCoord g₂ h j) ∈
            reducedOffDiagRel D i j := Submodule.mem_sup_right (gmaMul_mem_pathSubmod D hhi hhj _ _)
        rw [reducedOffDiagMk, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hmem,
          map_zero]
  simp_rw [hterm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left rfl]; congr 1
  rw [Finset.sum_congr rfl fun x hx ↦ ite_eq_right (Finset.mem_erase.mp hx).1, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]

/-- Canonical `k`-linear map `Hom_R(B'_{i,j}(D), k) ->_k Ext^1_{k[G]}(chi_j, chi_i)`. -/
@[expose] def offDiagExtMap {D : ReducibleBorelGmaDeformDatum O R k G r B}
    (hAlg : IsBorelGmaAlgebra D) (hRep : IsBorelGmaRep D) {i j : Fin r} (hij : i ≠ j) :
    (ReducedOffDiagBlock D i j →ₗ[R] k) →ₗ[k] GlobalExt1 (D.resChar j) (D.resChar i) where
  toFun f := ext1Mk (D.resChar i) (D.resChar j)
    ⟨offDiagRawCocycle D i j f, offDiagRawCocycle_mem_cocycle hAlg hRep hij f⟩
  map_add' _ _ := by rw [← map_add]; congr 1
  map_smul' _ _ := by rw [← map_smul, RingHom.id_apply]; congr 1

/-- Coordinate-spanning hypothesis for off-diagonal block `(i, j)`. -/
@[expose] def IsBlockCoordSpanning (D : ReducibleBorelGmaDeformDatum O R k G r B) (i j : Fin r) :
    Prop :=
  Submodule.span R (Set.range fun g : G ↦ D.repCoord g i j) = ⊤

/-- Adapted idempotent separation hypothesis for off-diagonal pair `(i, j)` in `R[G]`. -/
@[expose] def IsAdaptedIdempSep (D : ReducibleBorelGmaDeformDatum O R k G r B) (i j : Fin r) :
    Prop :=
  ∃ z : MonoidAlgebra R G,
    (∑ g ∈ z.coeff.support, algebraMap R k (z.coeff g) * (D.resChar i g : k) = 1) ∧
    (∑ g ∈ z.coeff.support, algebraMap R k (z.coeff g) * (D.resChar j g : k) = 0) ∧
    ((∑ g ∈ z.coeff.support, z.coeff g • D.repCoord g i j) ∈ reducedOffDiagRel D i j)

/-- Sufficient criterion for `IsAdaptedIdempSep` from a single diagonalized element `g_0`. -/
theorem isAdaptedIdempSep_of_diag_elem {D : ReducibleBorelGmaDeformDatum O R k G r B}
    (hsurj : Function.Surjective (algebraMap R k)) {i j : Fin r} (g₀ : G)
    (hne : (D.resChar i g₀ : k) ≠ (D.resChar j g₀ : k))
    (hzero : D.repCoord g₀ i j ∈ reducedOffDiagRel D i j)
    (h1 : D.repCoord 1 i j ∈ reducedOffDiagRel D i j) :
    IsAdaptedIdempSep D i j := by
  classical
  have hdiff : (D.resChar i g₀ : k) - (D.resChar j g₀ : k) ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨r₁, hr₁⟩ := hsurj (((D.resChar i g₀ : k) - (D.resChar j g₀ : k))⁻¹)
  obtain ⟨r₂, hr₂⟩ := hsurj (-((D.resChar j g₀ : k) *
    ((D.resChar i g₀ : k) - (D.resChar j g₀ : k))⁻¹))
  let z : MonoidAlgebra R G := MonoidAlgebra.single g₀ r₁ + MonoidAlgebra.single 1 r₂
  have hg1 : g₀ ≠ 1 := fun heq ↦ hne (by subst heq; simp)
  have hcoeff : ∀ g, z.coeff g = (if g₀ = g then r₁ else 0) + (if (1 : G) = g then r₂ else 0) :=
    fun g ↦ by
      change (MonoidAlgebra.single g₀ r₁).coeff g + (MonoidAlgebra.single 1 r₂).coeff g = _
      simp [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hsupp : z.coeff.support ⊆ ({g₀, 1} : Finset G) := fun g hg ↦ by
    by_contra hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact Finsupp.mem_support_iff.mp hg (by
      rw [hcoeff, ite_eq_right (Ne.symm hnot.1), ite_eq_right (Ne.symm hnot.2), add_zero])
  have hsum : ∀ chi : G →* kˣ, ∑ g ∈ z.coeff.support, algebraMap R k (z.coeff g) * (chi g : k) =
      algebraMap R k r₁ * (chi g₀ : k) + algebraMap R k r₂ := fun chi ↦ by
    rw [Finset.sum_subset hsupp fun g _ hgn ↦ by
      rw [Finsupp.notMem_support_iff.mp hgn, map_zero, zero_mul], Finset.sum_pair hg1]
    simp [hcoeff, hg1, Ne.symm hg1]
  refine ⟨z, by rw [hsum, hr₁, hr₂]; field_simp [hdiff]; ring,
    by rw [hsum, hr₁, hr₂]; field_simp [hdiff]; ring, ?_⟩
  rw [Finset.sum_subset hsupp fun g _ hgn ↦ by
    rw [Finsupp.notMem_support_iff.mp hgn, zero_smul], Finset.sum_pair hg1]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hzero) (Submodule.smul_mem _ _ h1)

/-- Bellaiche-Chenevier Theorem 1.5.5: spanning and adapted separation imply `offDiagExtMap` inj. -/
theorem offDiagExtMap_injective {D : ReducibleBorelGmaDeformDatum O R k G r B}
    (hAlg : IsBorelGmaAlgebra D) (hRep : IsBorelGmaRep D) {i j : Fin r} (hij : i ≠ j)
    (hspan : IsBlockCoordSpanning D i j) (hsep : IsAdaptedIdempSep D i j) :
    Function.Injective (offDiagExtMap hAlg hRep hij) := by
  rw [injective_iff_map_eq_zero]; intro f hf
  rw [offDiagExtMap, LinearMap.coe_mk, AddHom.coe_mk, ext1Mk_eq_zero_iff] at hf
  rcases hf with ⟨b, hb⟩; rcases hsep with ⟨z, hzi, hzj, hzij⟩
  have hbg : ∀ g, ((D.resChar j g : k) - (D.resChar i g : k)) * b = offDiagRawCocycle D i j f g :=
    fun g ↦ congrFun hb g
  have hzero_z : ∑ g ∈ z.coeff.support, algebraMap R k (z.coeff g) * offDiagRawCocycle D i j f g =
      0 := by
    have hlin : f (reducedOffDiagMk D i j (∑ g ∈ z.coeff.support, z.coeff g • D.repCoord g i j)) =
        ∑ g ∈ z.coeff.support, algebraMap R k (z.coeff g) * offDiagRawCocycle D i j f g := by
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun g _ ↦ by rw [map_smul, map_smul, Algebra.smul_def]; rfl
    rw [← hlin, reducedOffDiagMk, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hzij,
      map_zero]
  have hb_zero : b = 0 := by
    have heval : ∑ g ∈ z.coeff.support, algebraMap R k (z.coeff g) * offDiagRawCocycle D i j f g =
        (∑ g ∈ z.coeff.support, algebraMap R k (z.coeff g) * (D.resChar j g : k) -
         ∑ g ∈ z.coeff.support, algebraMap R k (z.coeff g) * (D.resChar i g : k)) * b := by
      rw [sub_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun g _ ↦ by rw [← hbg g]; ring
    rw [heval, hzj, hzi] at hzero_z; linear_combination -hzero_z
  have hvan : ∀ g : G, f (reducedOffDiagMk D i j (D.repCoord g i j)) = 0 := fun g ↦ by
    have h := hbg g; rw [hb_zero, mul_zero] at h; exact h.symm
  ext y; have hy : y ∈ Submodule.span R (Set.range fun g : G ↦ D.repCoord g i j) := by
    rw [hspan]; trivial
  change f (reducedOffDiagMk D i j y) = 0
  refine Submodule.span_induction (fun _ ⟨g, hg⟩ ↦ hg ▸ hvan g) (by simp)
    (fun _ _ _ _ hu hv ↦ by rw [map_add, map_add, hu, hv, add_zero])
    (fun _ _ _ hu ↦ by rw [map_smul, map_smul, hu, smul_zero]) hy

/-- Local Selmer admissibility predicate for off-diagonal block `(i, j)`. -/
@[expose] def IsOffDiagSelmerAdmissible {D : ReducibleBorelGmaDeformDatum O R k G r B}
    {i j : Fin r} {Places : Type uP} {LocG : Places → Type uL} [∀ v, Monoid (LocG v)]
    (hAlg : IsBorelGmaAlgebra D) (hRep : IsBorelGmaRep D) (hij : i ≠ j)
    (S : SelmerLocalCondition G k (D.resChar j) (D.resChar i) Places LocG) : Prop :=
  ∀ f : ReducedOffDiagBlock D i j →ₗ[R] k, offDiagExtMap hAlg hRep hij f ∈ SelmerExt1 S

/-- **Bellaiche-Chenevier Corollary 1.5.7 (Bloch-Kato Selmer Off-Diagonal Bound)**. -/
theorem finrank_reducedOffDiagDual_le_selmer {D : ReducibleBorelGmaDeformDatum O R k G r B}
    {i j : Fin r} {Places : Type uP} {LocG : Places → Type uL} [∀ v, Monoid (LocG v)]
    (hAlg : IsBorelGmaAlgebra D) (hRep : IsBorelGmaRep D) (hij : i ≠ j)
    (hspan : IsBlockCoordSpanning D i j) (hsep : IsAdaptedIdempSep D i j)
    (S : SelmerLocalCondition G k (D.resChar j) (D.resChar i) Places LocG)
    (hadm : IsOffDiagSelmerAdmissible hAlg hRep hij S)
    [Module.Finite k (SelmerExt1 S)] :
    Module.finrank k (ReducedOffDiagBlock D i j →ₗ[R] k) ≤ Module.finrank k (SelmerExt1 S) :=
  LinearMap.finrank_le_finrank_of_injective (f := LinearMap.codRestrict (SelmerExt1 S)
    (offDiagExtMap hAlg hRep hij) hadm) fun _ _ h ↦
      offDiagExtMap_injective hAlg hRep hij hspan hsep (congrArg Subtype.val h)

/-- `borelAugIdeal R k` annihilates `ReducedOffDiagBlock D i j`. -/
theorem borelAugIdeal_ann_reducedOffDiagBlock (D : ReducibleBorelGmaDeformDatum O R k G r B)
    (i j : Fin r) :
    ∀ a ∈ borelAugIdeal R k, ∀ x : ReducedOffDiagBlock D i j, a • x = 0 := fun a ha x ↦ by
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
  change Submodule.Quotient.mk (a • y) = 0; rw [Submodule.Quotient.mk_eq_zero]
  exact Submodule.mem_sup_left (Submodule.smul_mem_smul ha trivial)

/-- Nakayama rigidity: vanishing `SelmerExt1 S` forces `pathSubmod D i j = ⊤` over a local ring. -/
theorem nakayama_reducedOffDiag_eq_bot [IsLocalRing R]
    {D : ReducibleBorelGmaDeformDatum O R (IsLocalRing.ResidueField R) G r B}
    {i j : Fin r} {Places : Type uP} {LocG : Places → Type uL} [∀ v, Monoid (LocG v)]
    (hAlg : IsBorelGmaAlgebra D) (hRep : IsBorelGmaRep D) (hij : i ≠ j)
    (hspan : IsBlockCoordSpanning D i j) (hsep : IsAdaptedIdempSep D i j)
    (S : SelmerLocalCondition G (IsLocalRing.ResidueField R) (D.resChar j) (D.resChar i)
      Places LocG)
    (hadm : IsOffDiagSelmerAdmissible hAlg hRep hij S)
    [Module.Finite R (B i j)] [Subsingleton (SelmerExt1 S)] :
    pathSubmod D i j = ⊤ := by
  have hzeroDual : ∀ f : ReducedOffDiagBlock D i j →ₗ[R] IsLocalRing.ResidueField R, f = 0 :=
    fun f ↦ offDiagExtMap_injective hAlg hRep hij hspan hsep <|
      (congrArg Subtype.val (Subsingleton.elim
        (⟨offDiagExtMap hAlg hRep hij f, hadm f⟩ : SelmerExt1 S) 0)).trans (map_zero _).symm
  let _ : Module (IsLocalRing.ResidueField R) (ReducedOffDiagBlock D i j) :=
    augQuotModuleK IsLocalRing.residue_surjective (borelAugIdeal_ann_reducedOffDiagBlock D i j)
  have hrel : reducedOffDiagRel D i j = ⊤ := eq_top_iff.mpr fun x _ ↦
    (Submodule.Quotient.mk_eq_zero _).mp <| LinearMap.SeparatingLeft.eval
      (R := IsLocalRing.ResidueField R) (M := ReducedOffDiagBlock D i j) _ fun g ↦ by
        let f := (homREquivDualK IsLocalRing.residue_surjective
          (borelAugIdeal_ann_reducedOffDiagBlock D i j)).symm g
        change f (Submodule.Quotient.mk x) = 0; rw [hzeroDual f]; rfl
  let Q := B i j ⧸ pathSubmod D i j
  have hQ_le : (⊤ : Submodule R Q) ≤ IsLocalRing.maximalIdeal R • (⊤ : Submodule R Q) := by
    intro q _; obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (pathSubmod D i j) q
    rcases Submodule.mem_sup.mp (hrel.symm ▸ Submodule.mem_top : x ∈ reducedOffDiagRel D i j) with
      ⟨u, hu, v, hv, rfl⟩
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero _).mpr hv,
      add_zero]
    rw [borelAugIdeal, IsLocalRing.ResidueField.algebraMap_eq, IsLocalRing.ker_residue] at hu
    have hmap : Submodule.map (pathSubmod D i j).mkQ
        (IsLocalRing.maximalIdeal R • (⊤ : Submodule R (B i j))) ≤
        IsLocalRing.maximalIdeal R • (⊤ : Submodule R Q) := by
      rw [Submodule.map_smul'']; exact Submodule.smul_mono le_rfl le_top
    exact hmap ⟨u, hu, rfl⟩
  have hQ_bot : (⊤ : Submodule R Q) = ⊥ := by
    simpa using Submodule.eq_smul_of_le_smul_of_le_jacobson (I := IsLocalRing.maximalIdeal R)
      (J := (⊥ : Ideal R)) (N := (⊤ : Submodule R Q)) Module.Finite.fg_top hQ_le
      (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top])
  exact eq_top_iff.mpr fun x _ ↦ (Submodule.Quotient.mk_eq_zero _).mp <|
    (Submodule.mem_bot R).mp (hQ_bot ▸ (Submodule.mem_top : (Submodule.Quotient.mk x : Q) ∈ ⊤))

/-! #### Diagonal Reducible Cotangent Space & `universalBorelGma_cotangent_dim_le_ext1` -/

/-- The `k`-vector space of `O`-derivations `Derivation O R k` annihilating `totalRedIdeal D`. -/
@[expose] def ReducedBorelDeriv (D : ReducibleBorelGmaDeformDatum O R k G r B) :
    Submodule k (Derivation O R k) where
  carrier := {d : Derivation O R k | ∀ x ∈ totalRedIdeal D, d x = 0}
  add_mem' hd₁ hd₂ x hx := by simp [hd₁ x hx, hd₂ x hx]
  zero_mem' _ _ := rfl
  smul_mem' c d hd x hx := by change c * d x = 0; rw [hd x hx, mul_zero]

/-- Diagonal reducible cotangent ideal `m_R^2 + m_O R + I_tot(D) <= R`. -/
@[expose] def diagCotangentIdeal (D : ReducibleBorelGmaDeformDatum O R k G r B) : Ideal R :=
  borelAugIdeal R k ^ 2 ⊔ borelBaseAugIdeal O R k ⊔ totalRedIdeal D

/-- Submodule `m_R ∩ (m_R^2 + m_O R + I_tot(D))` inside `borelAugIdeal R k`. -/
@[expose] def diagCotangentSubmod (D : ReducibleBorelGmaDeformDatum O R k G r B) :
    Submodule R (borelAugIdeal R k) :=
  Submodule.comap (borelAugIdeal R k).subtype (diagCotangentIdeal D)

/-- Diagonal reduced cotangent module `m_R / (m_R ∩ (m_R^2 + m_O R + I_tot(D)))`. -/
abbrev DiagReducedCotangent (D : ReducibleBorelGmaDeformDatum O R k G r B) : Type uR :=
  borelAugIdeal R k ⧸ diagCotangentSubmod D

private theorem borelAugIdeal_ann_diagReducedCotangent
    (D : ReducibleBorelGmaDeformDatum O R k G r B) :
    ∀ a ∈ borelAugIdeal R k, ∀ x : DiagReducedCotangent D, a • x = 0 := fun a ha x ↦ by
  obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective (diagCotangentSubmod D) x
  change Submodule.Quotient.mk (a • m) = 0; rw [Submodule.Quotient.mk_eq_zero]
  exact Ideal.mem_sup_left (Ideal.mem_sup_left (by rw [sq]; exact Ideal.mul_mem_mul ha m.2))

private theorem deriv_eq_zero_of_mem_diagCotangentIdeal [IsScalarTower O R k]
    {D : ReducibleBorelGmaDeformDatum O R k G r B} (d : ReducedBorelDeriv D)
    {x : R} (hx : x ∈ diagCotangentIdeal D) : d.1 x = 0 := by
  have h1 : ∀ y ∈ borelAugIdeal R k ^ 2, d.1 y = 0 := fun y hy ↦ by
    rw [sq] at hy
    refine Submodule.mul_induction_on hy (fun a ha b hb ↦ by
      rw [d.1.leibniz, Algebra.smul_def, Algebra.smul_def, show algebraMap R k a = 0 from ha,
        show algebraMap R k b = 0 from hb]; simp)
      fun _ _ hu hv ↦ by rw [map_add, hu, hv, add_zero]
  have h2 : ∀ y ∈ borelBaseAugIdeal O R k, d.1 y = 0 := fun y hy ↦
    Submodule.span_induction (fun _ ⟨o, _, ho⟩ ↦ ho ▸ Derivation.map_algebraMap d.1 o)
      (map_zero d.1) (fun _ _ _ _ hu hv ↦ by rw [map_add, hu, hv, add_zero])
      (fun s u hu_mem hu ↦ by
        change d.1 (s * u) = 0; rw [d.1.leibniz, hu, smul_zero, zero_add, Algebra.smul_def,
          borelBaseAugIdeal_le_borelAugIdeal hu_mem, zero_mul]) hy
  rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
  rcases Submodule.mem_sup.mp ha with ⟨u, hu, v, hv, rfl⟩
  rw [map_add, map_add, h1 u hu, h2 v hv, d.2 b hb, add_zero, add_zero]

/-- Equivalence `ReducedBorelDeriv D ≃ₗ[k] (DiagReducedCotangent D →ₗ[R] k)`. -/
noncomputable def reducedBorelDerivEquivCotangentDual [IsScalarTower O R k]
    (D : ReducibleBorelGmaDeformDatum O R k G r B) (hRed : IsResidualReducibleGma D)
    (hsurjO : Function.Surjective (algebraMap O k)) :
    ReducedBorelDeriv D ≃ₗ[k] (DiagReducedCotangent D →ₗ[R] k) := by
  let liftO : R → O := fun x ↦ Classical.choose (hsurjO (algebraMap R k x))
  have hliftO : ∀ x, algebraMap O k (liftO x) = algebraMap R k x :=
    fun x ↦ Classical.choose_spec (hsurjO (algebraMap R k x))
  have hsubAug : ∀ x : R, x - algebraMap O R (liftO x) ∈ borelAugIdeal R k := fun x ↦ by
    change algebraMap R k _ = 0
    rw [map_sub, ← IsScalarTower.algebraMap_apply O R k, hliftO x, sub_self]
  let mkCot : R → DiagReducedCotangent D :=
    fun x ↦ Submodule.Quotient.mk ⟨x - algebraMap O R (liftO x), hsubAug x⟩
  have hmkCot_eq : ∀ (x : R) (o : O) (hm : x - algebraMap O R o ∈ borelAugIdeal R k),
      mkCot x = Submodule.Quotient.mk ⟨x - algebraMap O R o, hm⟩ := fun x o hm ↦ by
    rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
    have hdiff : o - liftO x ∈ borelAugIdeal O k := by
      change algebraMap O k (o - liftO x) = 0
      rw [map_sub, hliftO x, IsScalarTower.algebraMap_apply O R k o]
      have h0 : algebraMap R k (x - algebraMap O R o) = 0 := hm
      rw [map_sub] at h0; linear_combination -h0
    change (x - algebraMap O R (liftO x)) - (x - algebraMap O R o) ∈ diagCotangentIdeal D
    rw [show (x - algebraMap O R (liftO x)) - (x - algebraMap O R o) =
      algebraMap O R (o - liftO x) by rw [map_sub]; ring]
    exact Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hdiff))
  refine
    { toFun := fun d ↦ Submodule.liftQ (diagCotangentSubmod D)
        ⟨⟨fun m ↦ d.1 m.1, fun m₁ m₂ ↦ d.1.map_add m₁.1 m₂.1⟩, fun s m ↦ by
          change d.1 (s * m.1) = s • d.1 m.1
          rw [d.1.leibniz, show m.1 • d.1 s = 0 from by
            rw [Algebra.smul_def, show algebraMap R k m.1 = 0 from m.2, zero_mul], add_zero]⟩
        (fun m hm ↦ LinearMap.mem_ker.mpr (deriv_eq_zero_of_mem_diagCotangentIdeal d hm))
      invFun := fun f ↦
        ⟨{ toFun := fun x ↦ f (mkCot x)
           map_add' := fun x y ↦ by
             rw [← map_add]; congr 1
             have hm : (x + y) - algebraMap O R (liftO x + liftO y) ∈ borelAugIdeal R k := by
               change algebraMap R k _ = 0
               rw [map_sub, map_add, ← IsScalarTower.algebraMap_apply O R k, map_add, hliftO,
                 hliftO, sub_self]
             rw [hmkCot_eq (x + y) (liftO x + liftO y) hm, ← Submodule.Quotient.mk_add]
             congr 1; apply Subtype.ext
             change x + y - algebraMap O R (liftO x + liftO y) =
               (x - algebraMap O R (liftO x)) + (y - algebraMap O R (liftO y))
             rw [map_add]; ring
           map_smul' := fun c x ↦ by
             have hm : c • x - algebraMap O R (c * liftO x) ∈ borelAugIdeal R k := by
               change algebraMap R k _ = 0
               rw [Algebra.smul_def, map_sub, map_mul, ← IsScalarTower.algebraMap_apply O R k c,
                 ← IsScalarTower.algebraMap_apply O R k (c * liftO x), map_mul, hliftO, sub_self]
             rw [RingHom.id_apply, hmkCot_eq (c • x) (c * liftO x) hm,
               show (Submodule.Quotient.mk ⟨c • x - algebraMap O R (c * liftO x), hm⟩ :
                   DiagReducedCotangent D) = algebraMap O R c • mkCot x from by
                 change _ = Submodule.Quotient.mk (algebraMap O R c •
                   (⟨x - algebraMap O R (liftO x), hsubAug x⟩ : borelAugIdeal R k))
                 congr 1; apply Subtype.ext
                 change c • x - _ = algebraMap O R c * (x - _)
                 rw [Algebra.smul_def, map_mul]; ring,
               f.map_smul, Algebra.smul_def, ← IsScalarTower.algebraMap_apply O R k c,
               ← Algebra.smul_def]
           map_one_eq_zero' := by
             change f (mkCot 1) = 0
             have h1 : (1 : R) - algebraMap O R 1 ∈ borelAugIdeal R k := by simp [borelAugIdeal]
             rw [hmkCot_eq 1 1 h1, show (⟨(1 : R) - algebraMap O R 1, h1⟩ : borelAugIdeal R k) = 0
               from Subtype.ext (by simp), Submodule.Quotient.mk_zero, map_zero]
           leibniz' := fun x y ↦ by
             change f (mkCot (x * y)) = x • f (mkCot y) + y • f (mkCot x)
             rw [← f.map_smul x, ← f.map_smul y, ← map_add]; congr 1
             have hm : x * y - algebraMap O R (liftO x * liftO y) ∈ borelAugIdeal R k := by
               change algebraMap R k _ = 0
               rw [map_sub, map_mul, ← IsScalarTower.algebraMap_apply O R k, map_mul, hliftO,
                 hliftO, sub_self]
             rw [hmkCot_eq (x * y) (liftO x * liftO y) hm, ← sub_eq_zero,
               ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
               ← Submodule.Quotient.mk_add, ← Submodule.Quotient.mk_sub,
               Submodule.Quotient.mk_eq_zero]
             change (x * y - algebraMap O R (liftO x * liftO y)) -
               (x * (y - algebraMap O R (liftO y)) + y * (x - algebraMap O R (liftO x))) ∈
               diagCotangentIdeal D
             rw [show (x * y - algebraMap O R (liftO x * liftO y)) -
               (x * (y - algebraMap O R (liftO y)) + y * (x - algebraMap O R (liftO x))) =
               -((x - algebraMap O R (liftO x)) * (y - algebraMap O R (liftO y))) by
               rw [map_mul]; ring]
             exact Submodule.neg_mem _ (Ideal.mem_sup_left (Ideal.mem_sup_left
               (by rw [sq]; exact Ideal.mul_mem_mul (hsubAug x) (hsubAug y)))) },
         fun x hx ↦ by
           change f (mkCot x) = 0
           have hm : x - algebraMap O R 0 ∈ borelAugIdeal R k := by
             rw [map_zero, sub_zero]; exact hRed hx
           rw [hmkCot_eq x 0 hm, show (Submodule.Quotient.mk ⟨x - algebraMap O R 0, hm⟩ :
               DiagReducedCotangent D) = 0 from (Submodule.Quotient.mk_eq_zero _).mpr (by
             change x - algebraMap O R 0 ∈ diagCotangentIdeal D
             rw [map_zero, sub_zero]; exact Ideal.mem_sup_right hx), map_zero]⟩
      left_inv := fun d ↦ Subtype.ext <| Derivation.ext fun x ↦ by
        change d.1 (x - algebraMap O R (liftO x)) = d.1 x
        rw [map_sub, Derivation.map_algebraMap, sub_zero]
      right_inv := fun f ↦ LinearMap.ext fun q ↦ by
        obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ q
        have hm : m.1 - algebraMap O R 0 ∈ borelAugIdeal R k := by
          rw [map_zero, sub_zero]; exact m.2
        change f (mkCot m.1) = f (Submodule.Quotient.mk m)
        rw [hmkCot_eq m.1 0 hm]; congr 2; apply Subtype.ext; simp
      map_add' := fun _ _ ↦ by ext m; rfl
      map_smul' := fun _ _ ↦ by ext m; rfl }

/-- Infinitesimal diagonal cocycle `g ↦ d(d_i(rho_{i,i}(g)))` attached to `d`. -/
@[expose] def diagDerivCocycle (D : ReducibleBorelGmaDeformDatum O R k G r B) (i : Fin r)
    (d : ReducedBorelDeriv D) (g : G) : k :=
  d.1 (D.diagProj i (D.repCoord g i i))

/-- Every `d ∈ ReducedBorelDeriv D` yields a diagonal twisted `1`-cocycle for `D.resChar i`. -/
theorem diagDerivCocycle_mem_cocycle {D : ReducibleBorelGmaDeformDatum O R k G r B}
    (hAlg : IsBorelGmaAlgebra D) (hRep : IsBorelGmaRep D) (i : Fin r) (d : ReducedBorelDeriv D) :
    diagDerivCocycle D i d ∈ galCocycleSubmod (D.resChar i) (D.resChar i) := by
  rw [mem_galCocycleSubmod_iff]; intro g₁ g₂
  change d.1 (D.diagProj i (D.repCoord (g₁ * g₂) i i)) = _
  rw [hRep.2.1 g₁ g₂ i i, map_sum, map_sum]
  have hterm : ∀ h : Fin r,
      d.1 (D.diagProj i (D.gmaMul i h i (D.repCoord g₁ i h) (D.repCoord g₂ h i))) =
        if h = i then (D.resChar i g₁ : k) * d.1 (D.diagProj i (D.repCoord g₂ i i)) +
          d.1 (D.diagProj i (D.repCoord g₁ i i)) * (D.resChar i g₂ : k) else 0 := fun h ↦ by
    by_cases hhi : h = i
    · subst hhi; rw [ite_eq_left rfl, hAlg.2.2.1, map_smul, smul_eq_mul, d.1.leibniz,
        Algebra.smul_def, Algebra.smul_def, hRep.2.2 g₁ h, hRep.2.2 g₂ h]; ring
    · rw [ite_eq_right hhi]
      exact d.2 _ (Ideal.mem_iSup_of_mem i
        (Ideal.mem_iSup_of_mem ⟨h, Ne.symm hhi⟩ (Ideal.subset_span ⟨(_, _), rfl⟩)))
  simp_rw [hterm]; rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i)]; rfl

/-- Canonical `k`-linear diagonal tangent map into `∀ i, GlobalExt1 (D.resChar i) (D.resChar i)`. -/
@[expose] def diagDerivExtMap {D : ReducibleBorelGmaDeformDatum O R k G r B}
    (hAlg : IsBorelGmaAlgebra D) (hRep : IsBorelGmaRep D) :
    ReducedBorelDeriv D →ₗ[k] (∀ i : Fin r, GlobalExt1 (D.resChar i) (D.resChar i)) where
  toFun d i := ext1Mk (D.resChar i) (D.resChar i)
    ⟨diagDerivCocycle D i d, diagDerivCocycle_mem_cocycle hAlg hRep i d⟩
  map_add' _ _ := funext fun i ↦ by
    change ext1Mk (D.resChar i) (D.resChar i) _ =
      ext1Mk (D.resChar i) (D.resChar i) _ + ext1Mk (D.resChar i) (D.resChar i) _
    rw [← map_add]; congr 1
  map_smul' c _ := funext fun i ↦ by
    change ext1Mk (D.resChar i) (D.resChar i) _ = c • ext1Mk (D.resChar i) (D.resChar i) _
    rw [← map_smul]; congr 1

/-- Universal diagonal generation modulo `totalRedIdeal D`. -/
@[expose] def IsDiagGeneratedModRed (D : ReducibleBorelGmaDeformDatum O R k G r B) : Prop :=
  ∀ x : R, ∃ y ∈ Algebra.adjoin O
      (Set.range fun p : Fin r × G ↦ D.diagProj p.1 (D.repCoord p.2 p.1 p.1)),
    x - y ∈ totalRedIdeal D

/-- Under `IsDiagGeneratedModRed D`, the diagonal tangent map `diagDerivExtMap` is injective. -/
theorem diagDerivExtMap_injective {D : ReducibleBorelGmaDeformDatum O R k G r B}
    (hAlg : IsBorelGmaAlgebra D) (hRep : IsBorelGmaRep D) (hGen : IsDiagGeneratedModRed D) :
    Function.Injective (diagDerivExtMap hAlg hRep) := by
  rw [injective_iff_map_eq_zero]; intro d hd
  have hdiag0 : ∀ (i : Fin r) (g : G), d.1 (D.diagProj i (D.repCoord g i i)) = 0 := fun i g ↦
    congrFun (congrArg Subtype.val
      (ext1Mk_self_injective (D.resChar i) ((congrFun hd i).trans (map_zero _).symm))) g
  have hadj0 : ∀ y ∈ Algebra.adjoin O
      (Set.range fun p : Fin r × G ↦ D.diagProj p.1 (D.repCoord p.2 p.1 p.1)), d.1 y = 0 :=
    fun y hy ↦ Algebra.adjoin_induction (fun _ ⟨⟨i, g⟩, h⟩ ↦ h ▸ hdiag0 i g)
      (fun o ↦ Derivation.map_algebraMap d.1 o)
      (fun _ _ _ _ hu hv ↦ by rw [map_add, hu, hv, add_zero])
      (fun _ _ _ _ hu hv ↦ by rw [d.1.leibniz, hu, hv, smul_zero, smul_zero, add_zero]) hy
  refine Subtype.ext <| Derivation.ext fun x ↦ ?_
  obtain ⟨y, hy, hxy⟩ := hGen x
  have h0 := d.2 (x - y) hxy; rw [map_sub, hadj0 y hy, sub_zero] at h0; exact h0

/-- Local Bloch-Kato Selmer admissibility predicate for diagonal deformations. -/
@[expose] def IsDiagSelmerAdmissible {D : ReducibleBorelGmaDeformDatum O R k G r B}
    {Places : Fin r → Type uP} {LocG : ∀ i, Places i → Type uL} [∀ i v, Monoid (LocG i v)]
    (hAlg : IsBorelGmaAlgebra D) (hRep : IsBorelGmaRep D)
    (S : ∀ i : Fin r, SelmerLocalCondition G k (D.resChar i) (D.resChar i) (Places i) (LocG i)) :
    Prop :=
  ∀ (d : ReducedBorelDeriv D) (i : Fin r), diagDerivExtMap hAlg hRep d i ∈ SelmerExt1 (S i)

/-- Total reduced Borel GMA cotangent space (diagonal cotangent × off-diagonal reduced blocks). -/
abbrev ReducedBorelGmaCotangent (D : ReducibleBorelGmaDeformDatum O R k G r B) :
    Type (max uR uB) :=
  DiagReducedCotangent D × ∀ p : {p : Fin r × Fin r // p.1 ≠ p.2}, ReducedOffDiagBlock D p.1.1 p.1.2

/-- `borelAugIdeal R k` annihilates `ReducedBorelGmaCotangent D`. -/
theorem borelAugIdeal_ann_reducedBorelGmaCotangent (D : ReducibleBorelGmaDeformDatum O R k G r B) :
    ∀ a ∈ borelAugIdeal R k, ∀ x : ReducedBorelGmaCotangent D, a • x = 0 := fun a ha x ↦
  Prod.ext (borelAugIdeal_ann_diagReducedCotangent D a ha x.1)
    (funext fun p ↦ borelAugIdeal_ann_reducedOffDiagBlock D p.1.1 p.1.2 a ha (x.2 p))

/-- Universal reducible Borel GMA cotangent dimension bound by Bloch-Kato Selmer and `Ext^1`. -/
theorem universalBorelGma_cotangent_dim_le_ext1 [IsScalarTower O R k]
    (D : ReducibleBorelGmaDeformDatum O R k G r B)
    (hAlg : IsBorelGmaAlgebra D) (hRep : IsBorelGmaRep D) (hRed : IsResidualReducibleGma D)
    (hsurjO : Function.Surjective (algebraMap O k))
    (hGen : IsDiagGeneratedModRed D)
    (hSpan : ∀ i j : Fin r, i ≠ j → IsBlockCoordSpanning D i j)
    (hSep : ∀ i j : Fin r, i ≠ j → IsAdaptedIdempSep D i j)
    {Places : Fin r → Fin r → Type uP} {LocG : ∀ i j, Places i j → Type uL}
    [∀ i j v, Monoid (LocG i j v)]
    (S : ∀ i j : Fin r,
      SelmerLocalCondition G k (D.resChar j) (D.resChar i) (Places i j) (LocG i j))
    (hDiagAdm : IsDiagSelmerAdmissible hAlg hRep (fun i ↦ S i i))
    (hOffAdm : ∀ (i j : Fin r) (hij : i ≠ j), IsOffDiagSelmerAdmissible hAlg hRep hij (S i j))
    [∀ i j : Fin r, Module.Finite k (GlobalExt1 (D.resChar j) (D.resChar i))] :
    let _ : Module k (ReducedBorelGmaCotangent D) :=
      augQuotModuleK (fun c ↦ let ⟨o, ho⟩ := hsurjO c
        ⟨algebraMap O R o, by rw [← IsScalarTower.algebraMap_apply O R k, ho]⟩)
        (borelAugIdeal_ann_reducedBorelGmaCotangent D)
    Module.Finite k (ReducedBorelGmaCotangent D) ∧
    Module.finrank k (ReducedBorelGmaCotangent D) ≤
      (∑ i : Fin r, Module.finrank k (SelmerExt1 (S i i))) +
        ∑ p : {p : Fin r × Fin r // p.1 ≠ p.2}, Module.finrank k (SelmerExt1 (S p.1.1 p.1.2)) ∧
    Module.finrank k (ReducedBorelGmaCotangent D) ≤
      ∑ i : Fin r, ∑ j : Fin r, Module.finrank k (GlobalExt1 (D.resChar j) (D.resChar i)) := by
  have hsurjR : Function.Surjective (algebraMap R k) := fun c ↦ let ⟨o, ho⟩ := hsurjO c
    ⟨algebraMap O R o, by rw [← IsScalarTower.algebraMap_apply O R k, ho]⟩
  let modCot := augQuotModuleK hsurjR (borelAugIdeal_ann_reducedBorelGmaCotangent D)
  let modDiag := augQuotModuleK hsurjR (borelAugIdeal_ann_diagReducedCotangent D)
  let modOff : ∀ p : {p : Fin r × Fin r // p.1 ≠ p.2},
      Module k (ReducedOffDiagBlock D p.1.1 p.1.2) :=
    fun p ↦ augQuotModuleK hsurjR (borelAugIdeal_ann_reducedOffDiagBlock D p.1.1 p.1.2)
  have hDiagBound : @Module.Finite k (DiagReducedCotangent D) _ _ modDiag ∧
      @Module.finrank k (DiagReducedCotangent D) _ _ modDiag ≤
        ∑ i : Fin r, Module.finrank k (SelmerExt1 (S i i)) := by
    let _ : ∀ i : Fin r, AddCommGroup (SelmerExt1 (S i i)) := fun _ ↦ Submodule.addCommGroup _
    let _ : ∀ i : Fin r, Module k (SelmerExt1 (S i i)) := fun _ ↦ Submodule.module _
    have _ : ∀ i : Fin r, Module.Finite k (SelmerExt1 (S i i)) := fun _ ↦ inferInstance
    let Φd : (@LinearMap k k _ _ (RingHom.id k) (DiagReducedCotangent D) k _ _ modDiag _) →ₗ[k]
        (∀ i : Fin r, SelmerExt1 (S i i)) :=
      { toFun := fun g i ↦
          let d := (reducedBorelDerivEquivCotangentDual D hRed hsurjO).symm
            ((homREquivDualK hsurjR (borelAugIdeal_ann_diagReducedCotangent D)).symm g)
          ⟨diagDerivExtMap hAlg hRep d i, hDiagAdm d i⟩
        map_add' := fun _ _ ↦ funext fun _ ↦ Subtype.ext (by simp)
        map_smul' := fun _ _ ↦ funext fun _ ↦ Subtype.ext (by simp) }
    have hres := @finrank_le_of_dual_injective k _ (DiagReducedCotangent D)
      (∀ i : Fin r, SelmerExt1 (S i i)) _ modDiag Pi.addCommGroup (Pi.module _ _ _)
      Module.Finite.pi Φd fun g₁ g₂ (h : Φd g₁ = Φd g₂) ↦
        (homREquivDualK hsurjR (borelAugIdeal_ann_diagReducedCotangent D)).symm.injective
          ((reducedBorelDerivEquivCotangentDual D hRed hsurjO).symm.injective
            (diagDerivExtMap_injective hAlg hRep hGen (funext fun i ↦
              congrArg (Subtype.val : SelmerExt1 (S i i) → GlobalExt1 (D.resChar i) (D.resChar i))
                (congrFun h i))))
    exact ⟨hres.1, hres.2.trans_eq (Module.finrank_pi_fintype k)⟩
  have hOffBound : ∀ p : {p : Fin r × Fin r // p.1 ≠ p.2},
      @Module.Finite k (ReducedOffDiagBlock D p.1.1 p.1.2) _ _ (modOff p) ∧
      @Module.finrank k (ReducedOffDiagBlock D p.1.1 p.1.2) _ _ (modOff p) ≤
        Module.finrank k (SelmerExt1 (S p.1.1 p.1.2)) := fun p ↦
    let Φo : (@LinearMap k k _ _ (RingHom.id k) (ReducedOffDiagBlock D p.1.1 p.1.2) k _ _
        (modOff p) _) →ₗ[k] SelmerExt1 (S p.1.1 p.1.2) :=
      { toFun := fun g ↦ ⟨offDiagExtMap hAlg hRep p.2 ((homREquivDualK hsurjR _).symm g),
          hOffAdm p.1.1 p.1.2 p.2 _⟩
        map_add' := fun _ _ ↦ Subtype.ext (by simp)
        map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
    @finrank_le_of_dual_injective k _ (ReducedOffDiagBlock D p.1.1 p.1.2)
      (SelmerExt1 (S p.1.1 p.1.2)) _ (modOff p) _ _ _ Φo fun _ _ h ↦
        (homREquivDualK hsurjR _).symm.injective (offDiagExtMap_injective hAlg hRep p.2
          (hSpan p.1.1 p.1.2 p.2) (hSep p.1.1 p.1.2 p.2) (congrArg Subtype.val h))
  let _ : Module k (DiagReducedCotangent D) := modDiag
  let _ : ∀ p : {p : Fin r × Fin r // p.1 ≠ p.2}, Module k (ReducedOffDiagBlock D p.1.1 p.1.2) :=
    modOff
  have _ : Module.Finite k (DiagReducedCotangent D) := hDiagBound.1
  have _ : ∀ p : {p : Fin r × Fin r // p.1 ≠ p.2},
      Module.Finite k (ReducedOffDiagBlock D p.1.1 p.1.2) := fun p ↦ (hOffBound p).1
  let eProd : @LinearEquiv k k _ _ (RingHom.id k) (RingHom.id k) _ _
      (ReducedBorelGmaCotangent D)
      (DiagReducedCotangent D ×
        ∀ p : {p : Fin r × Fin r // p.1 ≠ p.2}, ReducedOffDiagBlock D p.1.1 p.1.2)
      _ _ modCot Prod.instModule :=
    { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun c x ↦ by
        obtain ⟨s, rfl⟩ := hsurjR c
        change @HSMul.hSMul k _ _ (@instHSMul k _ modCot.toSMul) (algebraMap R k s) x =
          (@HSMul.hSMul k _ _ (@instHSMul k _ modDiag.toSMul) (algebraMap R k s) x.1,
           fun p ↦ @HSMul.hSMul k _ _ (@instHSMul k _ (modOff p).toSMul) (algebraMap R k s) (x.2 p))
        rw [augQuotModuleK_smul, augQuotModuleK_smul]
        exact Prod.ext rfl (funext fun p ↦ (augQuotModuleK_smul hsurjR
          (borelAugIdeal_ann_reducedOffDiagBlock D p.1.1 p.1.2) s (x.2 p)).symm) }
  have hSelmer : @Module.finrank k (ReducedBorelGmaCotangent D) _ _ modCot ≤
      (∑ i : Fin r, Module.finrank k (SelmerExt1 (S i i))) +
        ∑ p : {p : Fin r × Fin r // p.1 ≠ p.2}, Module.finrank k (SelmerExt1 (S p.1.1 p.1.2)) := by
    rw [eProd.finrank_eq, Module.finrank_prod, Module.finrank_pi_fintype]
    exact Nat.add_le_add hDiagBound.2 (Finset.sum_le_sum fun p _ ↦ (hOffBound p).2)
  have hGlobal : (∑ i : Fin r, Module.finrank k (SelmerExt1 (S i i))) +
      ∑ p : {p : Fin r × Fin r // p.1 ≠ p.2}, Module.finrank k (SelmerExt1 (S p.1.1 p.1.2)) ≤
      ∑ i : Fin r, ∑ j : Fin r, Module.finrank k (GlobalExt1 (D.resChar j) (D.resChar i)) := by
    refine (Nat.add_le_add (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
        finrank_selmerExt1_le_globalExt1 (S i i))
      (Finset.sum_le_sum (s := Finset.univ) fun (p : {p : Fin r × Fin r // p.1 ≠ p.2}) _ ↦
        finrank_selmerExt1_le_globalExt1 (S p.1.1 p.1.2))).trans_eq ?_
    let f : Fin r × Fin r → ℕ :=
      fun p ↦ Module.finrank k (GlobalExt1 (D.resChar p.2) (D.resChar p.1))
    rw [← Fintype.sum_prod_type', (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun p : Fin r × Fin r ↦ p.1 = p.2) f).symm]
    exact congrArg₂ (· + ·) (Finset.sum_bij (fun i _ ↦ (i, i)) (fun _ _ ↦ by simp)
      (fun _ _ _ _ h ↦ congrArg Prod.fst h)
      (fun p hp ↦ ⟨p.1, Finset.mem_univ _, Prod.ext rfl (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ ↦ rfl)) (Finset.sum_subtype _ (fun _ ↦ by simp) f).symm
  exact ⟨@Module.Finite.equiv k _ _ _ _ _ _ modCot _ eProd.symm, hSelmer, hSelmer.trans hGlobal⟩

end ReducedCotangentAndBounds

/-! ### 5. Closed 0-Binder Ground Witnesses and Drop-One Sharpness Counterexamples -/
section ConcreteWitnessesAndSharpness
/-- Finite affine group `AffGroup n = (ZMod n)ˣ ⋉ ZMod n`. -/
structure AffGroup (n : ℕ) where
  /-- Multiplicative scaling component `u ∈ (ZMod n)ˣ`. -/
  scale : (ZMod n)ˣ
  /-- Additive translation component `t ∈ ZMod n`. -/
  trans : ZMod n
  deriving DecidableEq

/-- Extensionality for `AffGroup n`. -/
@[scoped ext] theorem AffGroup.ext {n : ℕ} {x y : AffGroup n}
    (hs : x.scale = y.scale) (ht : x.trans = y.trans) : x = y := by cases x; cases y; congr

/-- Finite type instance on `AffGroup n` (`NeZero n`). -/
scoped instance instFintypeAffGroup (n : ℕ) [NeZero n] : Fintype (AffGroup n) :=
  Fintype.ofEquiv ((ZMod n)ˣ × ZMod n)
    ⟨fun p ↦ ⟨p.1, p.2⟩, fun x ↦ (x.scale, x.trans), fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Group structure on `AffGroup n`. -/
scoped instance instGroupAffGroup (n : ℕ) : Group (AffGroup n) where
  one := ⟨1, 0⟩
  mul x y := ⟨x.scale * y.scale, x.trans + (x.scale : ZMod n) * y.trans⟩
  inv x := ⟨x.scale⁻¹, -((x.scale⁻¹ : (ZMod n)ˣ) : ZMod n) * x.trans⟩
  mul_assoc x y z := AffGroup.ext (mul_assoc _ _ _) (by
    change x.trans + _ + ((x.scale * y.scale : (ZMod n)ˣ) : ZMod n) * z.trans =
      x.trans + (x.scale : ZMod n) * (y.trans + (y.scale : ZMod n) * z.trans)
    rw [Units.val_mul]; ring)
  one_mul x := AffGroup.ext (one_mul _) (by
    change (0 : ZMod n) + ((1 : (ZMod n)ˣ) : ZMod n) * x.trans = x.trans; simp)
  mul_one x := AffGroup.ext (mul_one _) (by
    change x.trans + (x.scale : ZMod n) * 0 = x.trans; ring)
  inv_mul_cancel x := AffGroup.ext (inv_mul_cancel _) (by
    change -((x.scale⁻¹ : (ZMod n)ˣ) : ZMod n) * x.trans + _ = 0; ring)

/-- Scaling character `chiScale n : AffGroup n ->* (ZMod n)ˣ`. -/
@[expose] def chiScale (n : ℕ) : AffGroup n →* (ZMod n)ˣ := ⟨⟨AffGroup.scale, rfl⟩, fun _ _ ↦ rfl⟩

/-- Trivial character `chiTriv G k : G ->* kˣ`. -/
@[expose] def chiTriv (G : Type*) [Monoid G] (k : Type*) [Field k] : G →* kˣ :=
  ⟨⟨fun _ ↦ 1, rfl⟩, fun _ _ ↦ (one_mul 1).symm⟩

/-- Canonical mod-3 reduction of the scaling character on `AffGroup 9`. -/
@[expose] def chiScale9Mod3 : AffGroup 9 →* (ZMod 3)ˣ :=
  (Units.map (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)).toMonoidHom).comp (chiScale 9)

/-- Canonical mod-3 reduction algebra structure `ZMod 9 ->+* ZMod 3`. -/
scoped instance instAlgebraZMod9ZMod3 : Algebra (ZMod 9) (ZMod 3) :=
  (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)).toAlgebra

/-- `AffGroup 9` conjugate-self-dual rank-2 Borel GMA datum over `ZMod 9` (`I_tot = (3)`). -/
@[expose] def rank2ZMod9BorelDatum :
    ReducibleBorelGmaDeformDatum (ZMod 9) (ZMod 9) (ZMod 3) (AffGroup 9) 2 (fun _ _ ↦ ZMod 9) :=
  { resChar := ![chiScale9Mod3, chiTriv (AffGroup 9) (ZMod 3)]
    conjAut := MonoidHom.id _, polMult := chiScale9Mod3, indexInv := Fin.rev
    gmaMul := fun i h j ↦ if h = i ∨ h = j then LinearMap.mul (ZMod 9) (ZMod 9)
      else (3 : ZMod 9) • LinearMap.mul (ZMod 9) (ZMod 9)
    diagProj := fun _ ↦ LinearMap.id, diagUnit := fun _ ↦ 1
    repCoord := fun g i j ↦ match i, j with
      | 0, 0 => (g.scale : ZMod 9) | 0, 1 => g.trans | 1, 0 => 0 | 1, 1 => 1
    antiInv := fun i j ↦ if i = j then LinearMap.id else -LinearMap.id }

/-- 0-binder realization: `rank2ZMod9BorelDatum` satisfies all Borel GMA, CSD, and spanning laws. -/
theorem rank2ZMod9_borelGma_realization :
    let D := rank2ZMod9BorelDatum
    IsBorelGmaAlgebra D ∧ IsBorelGmaRep D ∧ IsResidualReducibleGma D ∧
      IsConjSelfDualGma D ∧ ArePairwiseDistinctChars D.resChar ∧
      IsBlockCoordSpanning D 0 1 ∧ IsAdaptedIdempSep D 0 1 ∧
      totalRedIdeal D = Ideal.span {(3 : ZMod 9)} ∧
      (∀ (g : AffGroup 9) (i j : Fin 2),
        ∑ h : Fin 2, D.gmaMul i h j (D.repCoord g i h) (D.antiInv (D.indexInv j) (D.indexInv h)
          (D.repCoord g (D.indexInv j) (D.indexInv h))) =
          if i = j then (g.scale : ZMod 9) else 0) := by
  let D := rank2ZMod9BorelDatum
  have hAlg : IsBorelGmaAlgebra D :=
    ⟨fun i h l j x y z ↦ by
      fin_cases i <;> fin_cases h <;> fin_cases l <;> fin_cases j <;>
        simp [D, rank2ZMod9BorelDatum] <;> ring,
     fun _ ↦ rfl,
     fun i j x y ↦ by fin_cases i <;> fin_cases j <;> simp [D, rank2ZMod9BorelDatum],
     fun i j x y ↦ by fin_cases i <;> fin_cases j <;> simp [D, rank2ZMod9BorelDatum, mul_comm],
     fun i j x y ↦ by fin_cases i <;> fin_cases j <;> simp [D, rank2ZMod9BorelDatum] <;> ring⟩
  have hRep : IsBorelGmaRep D :=
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl,
     fun g₁ g₂ i j ↦ by
      rw [Fin.sum_univ_two]; fin_cases i <;> fin_cases j
      · change ((g₁.scale * g₂.scale : (ZMod 9)ˣ) : ZMod 9) =
          (g₁.scale : ZMod 9) * (g₂.scale : ZMod 9) + 3 * (g₁.trans * 0)
        rw [Units.val_mul]; ring
      · change g₁.trans + (g₁.scale : ZMod 9) * g₂.trans =
          (g₁.scale : ZMod 9) * g₂.trans + g₁.trans * 1; ring
      · change (0 : ZMod 9) = 0 * (g₂.scale : ZMod 9) + 1 * 0; ring
      · change (1 : ZMod 9) = 3 * (0 * g₂.trans) + 1 * 1; ring,
     fun g i ↦ by fin_cases i <;> [rfl; exact map_one _]⟩
  have hTot : totalRedIdeal D = Ideal.span {(3 : ZMod 9)} := le_antisymm
    (totalRedIdeal_le_iff D _ |>.mpr fun i j hij x y ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
        (change (3 : ZMod 9) * (x * y) ∈ _; rw [Ideal.mem_span_singleton]; exact ⟨x * y, rfl⟩))
    (Ideal.span_le.mpr <| Set.singleton_subset_iff.mpr <| by
      have hmem : D.diagProj 0 (D.gmaMul 0 1 0 1 1) ∈ totalRedIdeal D :=
        Ideal.mem_iSup_of_mem (0 : Fin 2)
          (Ideal.mem_iSup_of_mem ⟨(1 : Fin 2), by decide⟩ (Ideal.subset_span ⟨(1, 1), rfl⟩))
      simpa [D, rank2ZMod9BorelDatum] using hmem)
  have hRed : IsResidualReducibleGma D := by
    rw [IsResidualReducibleGma, hTot, Ideal.span_le, Set.singleton_subset_iff]
    change ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3) 3 = 0; decide
  have hCsd : IsConjSelfDualGma D :=
    ⟨fun i ↦ by fin_cases i <;> rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun i ↦ by
      fin_cases i
      · ext g; change ((chiScale9Mod3 g * (chiScale9Mod3 g)⁻¹ : (ZMod 3)ˣ) : ZMod 3) = 1; simp
      · ext g; change ((chiScale9Mod3 g * (1 : (ZMod 3)ˣ)⁻¹ : (ZMod 3)ˣ) : ZMod 3) =
          (chiScale9Mod3 g : ZMod 3); simp,
     fun i j x ↦ by fin_cases i <;> fin_cases j <;> simp [D, rank2ZMod9BorelDatum],
     fun i h j x y ↦ by
      fin_cases i <;> fin_cases h <;> fin_cases j <;> simp [D, rank2ZMod9BorelDatum] <;> ring,
     fun i x ↦ by fin_cases i <;> rfl⟩
  have hDist : ArePairwiseDistinctChars D.resChar := fun i j hij heq ↦ by
    have hv := congrArg (fun f : AffGroup 9 →* (ZMod 3)ˣ ↦ (f ⟨-1, 0⟩ : ZMod 3)) heq
    fin_cases i <;> fin_cases j <;> first | exact hij rfl | exact absurd hv (by decide)
  have hSpan : IsBlockCoordSpanning D 0 1 := eq_top_iff.mpr fun x _ ↦ by
    have h1 : (1 : ZMod 9) ∈ Submodule.span (ZMod 9) (Set.range fun g : AffGroup 9 ↦
        D.repCoord g 0 1) := Submodule.subset_span ⟨⟨1, 1⟩, rfl⟩
    simpa using Submodule.smul_mem _ x h1
  have hsurj : Function.Surjective (algebraMap (ZMod 9) (ZMod 3)) := fun c ↦
    ⟨(c.val : ZMod 9), by
      change ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3) (c.val : ZMod 9) = c
      rw [map_natCast, ZMod.natCast_zmod_val]⟩
  exact ⟨hAlg, hRep, hRed, hCsd, hDist, hSpan,
    isAdaptedIdempSep_of_diag_elem hsurj (⟨-1, 0⟩ : AffGroup 9) (by decide)
      (Submodule.zero_mem _) (Submodule.zero_mem _), hTot, fun g i j ↦ by
      rw [Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;>
        simp [rank2ZMod9BorelDatum]; ring⟩

/-- Reusable rank-2 split-zero Borel GMA datum over a field `F` with off-diagonal entry `b`. -/
@[expose] def rank2FieldBorelDatum {H : Type*} [Monoid H] (F : Type*) [Field F]
    (chi0 chi1 : H →* Fˣ) (b : H → F) :
    ReducibleBorelGmaDeformDatum F F F H 2 (fun _ _ ↦ F) :=
  { resChar := ![chi0, chi1], conjAut := MonoidHom.id H, polMult := chi0, indexInv := Fin.rev
    gmaMul := fun i h j ↦ if h = i ∨ h = j then LinearMap.mul F F else 0
    diagProj := fun _ ↦ LinearMap.id, diagUnit := fun _ ↦ 1
    repCoord := fun g i j ↦ match i, j with
      | 0, 0 => (chi0 g : F) | 0, 1 => b g | 1, 0 => 0 | 1, 1 => (chi1 g : F)
    antiInv := fun _ _ ↦ LinearMap.id }

private theorem rank2FieldBorelDatum_props {H : Type*} [Monoid H] {F : Type*} [Field F]
    (chi0 chi1 : H →* Fˣ) (b : H → F) (hb1 : b 1 = 0)
    (hbmul : ∀ g₁ g₂, b (g₁ * g₂) = (chi0 g₁ : F) * b g₂ + b g₁ * (chi1 g₂ : F)) :
    let D := rank2FieldBorelDatum F chi0 chi1 b
    IsBorelGmaAlgebra D ∧ IsBorelGmaRep D ∧ IsResidualReducibleGma D ∧
      reducedOffDiagRel D 0 1 = ⊥ :=
  ⟨⟨fun i h l j x y z ↦ by
      fin_cases i <;> fin_cases h <;> fin_cases l <;> fin_cases j <;>
        simp [rank2FieldBorelDatum] <;> ring,
    fun _ ↦ rfl,
    fun i j x y ↦ by fin_cases i <;> fin_cases j <;> simp [rank2FieldBorelDatum],
    fun i j x y ↦ by fin_cases i <;> fin_cases j <;> simp [rank2FieldBorelDatum, mul_comm],
    fun i j x y ↦ by fin_cases i <;> fin_cases j <;> simp [rank2FieldBorelDatum] <;> ring⟩,
   ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [rank2FieldBorelDatum, hb1],
    fun g₁ g₂ i j ↦ by
      rw [Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [rank2FieldBorelDatum, map_mul, Units.val_mul, hbmul],
    fun g i ↦ by fin_cases i <;> rfl⟩,
   totalRedIdeal_le_iff _ _ |>.mpr fun i j hij x y ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
      simp [rank2FieldBorelDatum, borelAugIdeal],
   eq_bot_iff.mpr <| sup_le (Submodule.smul_le.mpr fun a ha _ _ ↦ by
      rw [show a = 0 from ha, zero_smul]; exact Submodule.zero_mem _)
    (iSup_le fun ⟨h, h1, h2⟩ ↦ by exfalso; fin_cases h <;> [exact h1 rfl; exact h2 rfl])⟩

/-- Drop-one counterexample: dropping `IsAdaptedIdempSep` breaks injectivity of `offDiagExtMap`. -/
theorem sharpness_drop_adaptedIdempSep :
    let G := (ZMod 3)ˣ
    let D := rank2FieldBorelDatum (ZMod 3) (MonoidHom.id G) (chiTriv G (ZMod 3))
      (fun g ↦ (1 : ZMod 3) - (g : ZMod 3))
    ∃ (hAlg : IsBorelGmaAlgebra D) (hRep : IsBorelGmaRep D),
      IsResidualReducibleGma D ∧ IsBlockCoordSpanning D 0 1 ∧
        ¬ Function.Injective (offDiagExtMap hAlg hRep (by decide : (0 : Fin 2) ≠ 1)) := by
  let G := (ZMod 3)ˣ; let b : G → ZMod 3 := fun g ↦ (1 : ZMod 3) - (g : ZMod 3)
  let D := rank2FieldBorelDatum (ZMod 3) (MonoidHom.id G) (chiTriv G (ZMod 3)) b
  obtain ⟨hAlg, hRep, hRed, hRelBot⟩ := rank2FieldBorelDatum_props (MonoidHom.id G)
    (chiTriv G (ZMod 3)) b (by simp [b]) fun g₁ g₂ ↦ by
      change 1 - ((g₁ * g₂ : G) : ZMod 3) = (g₁ : ZMod 3) * (1 - g₂) + (1 - g₁) * 1
      rw [Units.val_mul]; ring
  have hSpan : IsBlockCoordSpanning D 0 1 := eq_top_iff.mpr fun x _ ↦ by
    have h2 : (2 : ZMod 3) ∈ Submodule.span (ZMod 3) (Set.range fun g : G ↦ D.repCoord g 0 1) :=
      Submodule.subset_span ⟨-1, by decide⟩
    have h1 : (1 : ZMod 3) ∈ Submodule.span (ZMod 3) (Set.range fun g : G ↦ D.repCoord g 0 1) := by
      simpa [show (2 : ZMod 3) * 2 = 1 by decide] using Submodule.smul_mem _ (2 : ZMod 3) h2
    simpa using Submodule.smul_mem _ x h1
  let f : ReducedOffDiagBlock D 0 1 →ₗ[ZMod 3] ZMod 3 :=
    Submodule.liftQ _ LinearMap.id (hRelBot.symm ▸ bot_le)
  refine ⟨hAlg, hRep, hRed, hSpan, fun hinj ↦ one_ne_zero (show (1 : ZMod 3) = 0 from ?_)⟩
  have hf0 : f = 0 := hinj <| (ext1Mk_eq_zero_iff _ _ _).mpr ⟨1, funext fun g ↦ by
    change ((1 : ZMod 3) - (g : ZMod 3)) * 1 = 1 - g; ring⟩ |>.trans (map_zero _).symm
  exact show f (reducedOffDiagMk D 0 1 1) = 0 from by rw [hf0]; rfl

/-- Drop-one counterexample: dropping `IsBlockCoordSpanning` breaks `offDiagExtMap` injectivity. -/
theorem sharpness_drop_blockCoordSpanning :
    let G := (ZMod 3)ˣ
    let D := rank2FieldBorelDatum (ZMod 3) (MonoidHom.id G) (chiTriv G (ZMod 3)) (fun _ ↦ 0)
    ∃ (hAlg : IsBorelGmaAlgebra D) (hRep : IsBorelGmaRep D),
      IsResidualReducibleGma D ∧ IsAdaptedIdempSep D 0 1 ∧
        ¬ Function.Injective (offDiagExtMap hAlg hRep (by decide : (0 : Fin 2) ≠ 1)) := by
  let G := (ZMod 3)ˣ
  let D := rank2FieldBorelDatum (ZMod 3) (MonoidHom.id G) (chiTriv G (ZMod 3)) (fun _ ↦ 0)
  obtain ⟨hAlg, hRep, hRed, hRelBot⟩ := rank2FieldBorelDatum_props (MonoidHom.id G)
    (chiTriv G (ZMod 3)) (fun _ ↦ 0) rfl (fun _ _ ↦ by ring)
  let f : ReducedOffDiagBlock D 0 1 →ₗ[ZMod 3] ZMod 3 :=
    Submodule.liftQ _ LinearMap.id (hRelBot.symm ▸ bot_le)
  refine ⟨hAlg, hRep, hRed,
    isAdaptedIdempSep_of_diag_elem Function.surjective_id (-1 : G) (by decide)
      (Submodule.zero_mem _) (Submodule.zero_mem _),
    fun hinj ↦ one_ne_zero (show (1 : ZMod 3) = 0 from ?_)⟩
  have hf0 : f = 0 := hinj <| (ext1Mk_eq_zero_iff _ _ _).mpr ⟨0, funext fun _ ↦ by
    change 0 = f (reducedOffDiagMk D 0 1 0); rw [map_zero, map_zero]⟩ |>.trans (map_zero _).symm
  exact show f (reducedOffDiagMk D 0 1 1) = 0 from by rw [hf0]; rfl

end ConcreteWitnessesAndSharpness

end PaperLib.NumberTheory.GaloisDeformation.BorelGmaDeformation
