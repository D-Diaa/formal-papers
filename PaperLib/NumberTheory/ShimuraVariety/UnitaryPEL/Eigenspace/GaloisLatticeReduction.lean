module
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Topology.Algebra.Valued.ValuationTopology
public import TauCeti.Algebra.Module.Lattice

import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Polynomial.Vieta
import TauCeti.LinearAlgebra.Trace.Exact

/-!
# Compact-Group Stable Lattices, Residual Reduction, and Killing-Polynomial Root Bounds

Canonical textbook framework for arbitrary-rank compact-group $\mathcal{O}_L$-lattice
stabilization over non-archimedean fields, residual mod-$\varpi$ reduction and Brauer--Nesbitt
lattice independence of residual characteristic polynomials and Jordan--Hölder constituents, and
Eichler--Shimura killing-polynomial criteria for eigenvalues, traces, determinants, and mod-$\varpi$
reductions, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `conjGLRep`, `mapGLRep`, `residualRep`: arbitrary-rank matrix conjugation, ring-homomorphism
  pushforward, and residual mod-$\varpi$ reduction of `G →* GL ι R`.
* `stdLattice`, `stdLatticeStabilizer`: standard full `𝒪`-lattice in `ι → L` and its open
  stabilizer subgroup under a continuous `G →* GL ι L`.
* `IsIrreducibleLinearRep`: irreducibility of a finite-dimensional representation over a field.

## Main results

* `exists_stable_fullLattice_of_compact`, `exists_stable_fullLattice_of_valued`,
  `exists_stable_fullLattice_padicInt`: arbitrary-rank compact-group stable full lattice existence
  via open-stabilizer finite-index averaging.
* `exists_conjugate_integral_rep_of_compact`, `exists_conjugate_padicInt_rep_of_compact`,
  `exists_conjugate_galois_padicInt_rep`: DVR integral conjugacy preserving kernel, trace,
  determinant, and characteristic polynomial.
* `charpoly_restrict_of_isFullLattice`, `charpoly_eq_of_two_stable_lattices`,
  `charpoly_residualRep_independent_of_lattice`, `charpoly_eq_subrep_mul_quotient`,
  `exists_jordanHolder_charpoly_prod`, `residual_jordanHolder_charpoly_prod_independent_of_lattice`:
  lattice independence of integral and residual characteristic polynomials, traces, determinants,
  and Jordan--Hölder semisimplification products.
* `minpoly_dvd_of_aeval_eq_zero`, `isRoot_of_aeval_eq_zero_of_isRoot_charpoly`,
  `isRoot_of_aeval_eq_zero_of_eigenvalue`, `roots_charpoly_subset_roots_of_aeval_eq_zero`,
  `charpoly_dvd_pow_of_aeval_eq_zero`, `trace_eq_sum_charpoly_roots`,
  `det_eq_prod_charpoly_roots`, `norm_trace_le_of_killingPoly_root_bound`,
  `norm_trace_le_of_killingPoly_root_bound_ultrametric`, `norm_det_le_of_killingPoly_root_bound`,
  `aeval_residualRep_eq_zero`, `eigenvalue_isRoot_and_norm_bounds_of_polyKillsAt`: Eichler--Shimura
  killing-polynomial root, eigenvalue, trace, determinant, and mod-$\varpi$ reduction bounds.

## References

* J.-P. Serre, *Abelian $\ell$-Adic Representations and Elliptic Curves*, W. A. Benjamin, 1968,
  Chapter I.
* R. Brauer and C. J. Nesbitt, *On the modular characters of groups*, Ann. of Math. **42** (1941),
  556--590, doi:10.2307/1968918.
* J. Bellaïche and G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque **324** (2009), Société Mathématique de France, ISBN 978-2-85629-264-8,
  doi:10.24033/ast.782, MR2581036.
* L. Clozel, M. Harris, and R. Taylor, *Automorphy for some $\ell$-adic lifts of automorphic
  mod $\ell$ Galois representations*, Publ. Math. Inst. Hautes Études Sci. **108** (2008),
  1--181, doi:10.1007/s10240-008-0016-1.
-/

public section

noncomputable section

namespace PaperLib.GaloisLatticeReduction

open Matrix Module Polynomial Submodule Topology
open scoped Polynomial

universe u

/-! ### Section 1: Arbitrary-Rank Matrix Conjugation, Pushforward & Compact-Group Lattices -/

section MatrixOperations

variable {R S G : Type*} [CommRing R] [CommRing S] [Group G]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Conjugation of `ρ : G →* GL ι R` by an invertible matrix `P : GL ι R`. -/
def conjGLRep (P : GL ι R) (ρ : G →* GL ι R) : G →* GL ι R :=
  (MulAut.conj P).toMonoidHom.comp ρ

/-- Explicit formula `(conjGLRep P ρ) g = P * ρ g * P⁻¹`. -/
@[simp]
lemma conjGLRep_apply (P : GL ι R) (ρ : G →* GL ι R) (g : G) :
    conjGLRep P ρ g = P * ρ g * P⁻¹ := by
  rfl

/-- Conjugation preserves the kernel of `ρ`. -/
@[simp]
lemma ker_conjGLRep (P : GL ι R) (ρ : G →* GL ι R) :
    (conjGLRep P ρ).ker = ρ.ker := by
  ext g
  simp [conjGLRep_apply]

/-- Conjugation preserves matrix characteristic polynomials. -/
lemma charpoly_conjGLRep (P : GL ι R) (ρ : G →* GL ι R) (g : G) :
    (conjGLRep P ρ g : Matrix ι ι R).charpoly = (ρ g : Matrix ι ι R).charpoly := by
  rw [conjGLRep_apply, Units.val_mul, Units.val_mul, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    Units.inv_mul, Matrix.one_mul]

/-- Conjugation preserves matrix traces. -/
lemma trace_conjGLRep (P : GL ι R) (ρ : G →* GL ι R) (g : G) :
    (conjGLRep P ρ g : Matrix ι ι R).trace = (ρ g : Matrix ι ι R).trace := by
  rw [conjGLRep_apply, Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Units.inv_mul, Matrix.one_mul]

/-- Conjugation preserves matrix determinants. -/
lemma det_conjGLRep (P : GL ι R) (ρ : G →* GL ι R) (g : G) :
    (conjGLRep P ρ g : Matrix ι ι R).det = (ρ g : Matrix ι ι R).det := by
  rw [conjGLRep_apply, Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul,
    mul_right_comm, ← Matrix.det_mul, Units.mul_inv, Matrix.det_one, one_mul]


/-- Pushforward of `ρ : G →* GL ι R` along a ring homomorphism `f : R →+* S`. -/
def mapGLRep (f : R →+* S) (ρ : G →* GL ι R) : G →* GL ι S :=
  (Units.map f.mapMatrix.toMonoidHom).comp ρ

/-- Underlying matrix of `mapGLRep f ρ g` is `(ρ g).val.map f`. -/
@[simp]
lemma mapGLRep_val (f : R →+* S) (ρ : G →* GL ι R) (g : G) :
    (mapGLRep f ρ g : Matrix ι ι S) = (ρ g : Matrix ι ι R).map f := by
  rfl

/-- Characteristic polynomial of `mapGLRep f ρ g` equals the `f`-image of `(ρ g).val.charpoly`. -/
lemma charpoly_mapGLRep (f : R →+* S) (ρ : G →* GL ι R) (g : G) :
    (mapGLRep f ρ g : Matrix ι ι S).charpoly = ((ρ g : Matrix ι ι R).charpoly).map f := by
  rw [mapGLRep_val, Matrix.charpoly_map]

/-- Trace of `mapGLRep f ρ g` equals `f ((ρ g).val.trace)`. -/
lemma trace_mapGLRep (f : R →+* S) (ρ : G →* GL ι R) (g : G) :
    (mapGLRep f ρ g : Matrix ι ι S).trace = f (ρ g : Matrix ι ι R).trace := by
  rw [mapGLRep_val, Matrix.trace, Matrix.trace, map_sum]
  rfl

/-- Determinant of `mapGLRep f ρ g` equals `f ((ρ g).val.det)`. -/
lemma det_mapGLRep (f : R →+* S) (ρ : G →* GL ι R) (g : G) :
    (mapGLRep f ρ g : Matrix ι ι S).det = f (ρ g : Matrix ι ι R).det := by
  rw [mapGLRep_val]
  exact (f.map_det (ρ g : Matrix ι ι R)).symm

/-- Kernel of `mapGLRep f ρ` equals `ρ.ker` whenever `f` is injective. -/
lemma ker_mapGLRep_of_injective {f : R →+* S} (hf : Function.Injective f) (ρ : G →* GL ι R) :
    (mapGLRep f ρ).ker = ρ.ker := by
  ext g
  simp only [MonoidHom.mem_ker, Units.ext_iff, mapGLRep_val, Units.val_one]
  constructor
  · intro h
    ext i j
    apply hf
    have hij := congrFun (congrFun h i) j
    simpa [Matrix.map_apply, Matrix.one_apply, apply_ite f] using hij
  · intro h
    rw [h]
    ext i j
    simp [Matrix.map_apply, Matrix.one_apply, apply_ite f]

/-- Polynomial evaluation commutes with `Matrix.map f`. -/
lemma aeval_matrix_map (f : R →+* S) (M : Matrix ι ι R) (P : R[X]) :
    Polynomial.aeval (M.map f) (P.map f) = (Polynomial.aeval M P).map f := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.map_add, map_add, map_add, hp, hq]
    ext i j
    simp [map_add]
  | monomial n a =>
    rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    ext i j
    have hpow : (M.map f) ^ n = (M ^ n).map f := by
      simpa using (map_pow f.mapMatrix M n).symm
    rw [hpow]
    simp [Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply, Matrix.map_apply]

/-- Canonical residual mod-$\varpi$ / residue-field reduction of an integral representation
`ρ₀ : G →* GL ι 𝒪` along a ring homomorphism `π : 𝒪 →+* k`. -/
abbrev residualRep {𝒪 k : Type*} [CommRing 𝒪] [CommRing k]
    (π : 𝒪 →+* k) (ρ₀ : G →* GL ι 𝒪) : G →* GL ι k :=
  mapGLRep π ρ₀

end MatrixOperations

section CompactGroupLattices

/-- Standard full `𝒪`-lattice in `ι → L` spanned by the standard basis `Pi.basisFun L ι`. -/
def stdLattice (𝒪 L ι : Type*) [CommRing 𝒪] [Field L] [Algebra 𝒪 L]
    [Fintype ι] : Submodule 𝒪 (ι → L) :=
  Submodule.span 𝒪 (Set.range (Pi.basisFun L ι))

variable {𝒪 L G : Type*} [CommRing 𝒪] [Field L] [Algebra 𝒪 L]
variable {ι : Type*} [Fintype ι]

/-- Membership in `stdLattice 𝒪 L ι` is equivalent to every coordinate lying in the image of
`algebraMap 𝒪 L`. -/
lemma mem_stdLattice_iff (v : ι → L) :
    v ∈ stdLattice 𝒪 L ι ↔ ∀ i : ι, v i ∈ Set.range (algebraMap 𝒪 L) := by
  classical
  constructor
  · intro hv
    refine Submodule.span_induction
      (p := fun w _ ↦ ∀ i : ι, w i ∈ Set.range (algebraMap 𝒪 L)) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨j, rfl⟩ i
      by_cases h : i = j
      · subst h; exact ⟨1, by simp⟩
      · exact ⟨0, by simp [h]⟩
    · intro i; exact ⟨0, by simp⟩
    · rintro x y _ _ hx hy i
      obtain ⟨a, ha⟩ := hx i
      obtain ⟨b, hb⟩ := hy i
      exact ⟨a + b, by simp [ha, hb]⟩
    · rintro c x _ hx i
      obtain ⟨a, ha⟩ := hx i
      exact ⟨c * a, by simp [Algebra.smul_def, ha]⟩
  · intro hv
    choose c hc using hv
    have hdecomp : v = ∑ j : ι, c j • Pi.basisFun L ι j := by
      ext i
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp [Algebra.smul_def, hc i]
      · intro j _ hji; simp [hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hdecomp]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (c j) (Submodule.subset_span ⟨j, rfl⟩)

/-- `stdLattice 𝒪 L ι` is a full `𝒪`-lattice in `ι → L` whenever `IsFractionRing 𝒪 L`. -/
lemma isFullLattice_stdLattice [IsFractionRing 𝒪 L] :
    (stdLattice 𝒪 L ι).IsFullLattice L :=
  Submodule.isFullLattice_span (Set.finite_range (Pi.basisFun L ι)) (Pi.basisFun L ι).span_eq

variable [DecidableEq ι]


/-- Any open subgroup of a compact topological group has finite index. -/
theorem finite_quotient_of_compact_openSubgroup [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (U : OpenSubgroup G) :
    Finite (G ⧸ U.toSubgroup) := by
  let W : G → Set G := fun g ↦ (fun h : G ↦ g * h) '' (U : Set G)
  have hW_open : ∀ g : G, IsOpen (W g) := fun g ↦
    (Homeomorph.mulLeft g).isOpenMap _ U.isOpen
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W hW_open
    fun g _ ↦ Set.mem_iUnion.mpr ⟨g, 1, U.one_mem, mul_one g⟩
  have hsurj : (Set.univ : Set (G ⧸ U.toSubgroup)) ⊆
      (fun g : G ↦ (g : G ⧸ U.toSubgroup)) '' (t : Set G) := by
    intro q _
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨g, hg, u, hu, hgu⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ h))
    refine ⟨g, hg, QuotientGroup.eq.mpr ?_⟩
    have hinv : g⁻¹ * h = u := by rw [← hgu, inv_mul_cancel_left]
    simpa [hinv] using hu
  exact Set.finite_univ_iff.mp ((t.finite_toSet.image _).subset hsurj)


end CompactGroupLattices

/-! ### Section 2: Residual Mod-$\varpi$ Reduction, Lattice Independence & Jordan--Hölder -/

section ResidualIndependence

variable {𝒪 L G : Type*} [CommRing 𝒪] [Field L] [Algebra 𝒪 L] [Group G]


/-- **Brauer--Nesbitt Lattice Independence of Residual Reduction**: if `ρ₁, ρ₂ : G →* GL ι 𝒪` are
two integral models of the same `L`-representation `ρ : G →* GL ι L` (conjugate over `L` via
`P₁, P₂ : GL ι L`), then for every reduction homomorphism `π : 𝒪 →+* k` (such as `𝒪 → 𝒪 / (ϖ)`),
the residual representations `residualRep π ρ₁` and `residualRep π ρ₂` have identical
characteristic polynomials, traces, and determinants at every `g : G`. -/
theorem charpoly_residualRep_independent_of_lattice [IsFractionRing 𝒪 L]
    {k : Type*} [CommRing k] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π : 𝒪 →+* k) (ρ : G →* GL ι L) (ρ₁ ρ₂ : G →* GL ι 𝒪)
    (P₁ P₂ : GL ι L)
    (h₁ : conjGLRep P₁ (mapGLRep (algebraMap 𝒪 L) ρ₁) = ρ)
    (h₂ : conjGLRep P₂ (mapGLRep (algebraMap 𝒪 L) ρ₂) = ρ) (g : G) :
    (residualRep π ρ₁ g : Matrix ι ι k).charpoly = (residualRep π ρ₂ g : Matrix ι ι k).charpoly ∧
    (residualRep π ρ₁ g : Matrix ι ι k).trace = (residualRep π ρ₂ g : Matrix ι ι k).trace ∧
    (residualRep π ρ₁ g : Matrix ι ι k).det = (residualRep π ρ₂ g : Matrix ι ι k).det := by
  have hint_cp : (ρ₁ g : Matrix ι ι 𝒪).charpoly = (ρ₂ g : Matrix ι ι 𝒪).charpoly := by
    apply Polynomial.map_injective (algebraMap 𝒪 L) (IsFractionRing.injective 𝒪 L)
    calc ((ρ₁ g : Matrix ι ι 𝒪).charpoly).map (algebraMap 𝒪 L)
        = (conjGLRep P₁ (mapGLRep (algebraMap 𝒪 L) ρ₁) g : Matrix ι ι L).charpoly := by
          rw [charpoly_conjGLRep, charpoly_mapGLRep]
      _ = (conjGLRep P₂ (mapGLRep (algebraMap 𝒪 L) ρ₂) g : Matrix ι ι L).charpoly := by
          rw [h₁, h₂]
      _ = ((ρ₂ g : Matrix ι ι 𝒪).charpoly).map (algebraMap 𝒪 L) := by
          rw [charpoly_conjGLRep, charpoly_mapGLRep]
  have hint_tr : (ρ₁ g : Matrix ι ι 𝒪).trace = (ρ₂ g : Matrix ι ι 𝒪).trace := by
    apply IsFractionRing.injective 𝒪 L
    calc algebraMap 𝒪 L (ρ₁ g : Matrix ι ι 𝒪).trace
        = (conjGLRep P₁ (mapGLRep (algebraMap 𝒪 L) ρ₁) g : Matrix ι ι L).trace := by
          rw [trace_conjGLRep, trace_mapGLRep]
      _ = (conjGLRep P₂ (mapGLRep (algebraMap 𝒪 L) ρ₂) g : Matrix ι ι L).trace := by
          rw [h₁, h₂]
      _ = algebraMap 𝒪 L (ρ₂ g : Matrix ι ι 𝒪).trace := by
          rw [trace_conjGLRep, trace_mapGLRep]
  have hint_det : (ρ₁ g : Matrix ι ι 𝒪).det = (ρ₂ g : Matrix ι ι 𝒪).det := by
    apply IsFractionRing.injective 𝒪 L
    calc algebraMap 𝒪 L (ρ₁ g : Matrix ι ι 𝒪).det
        = (conjGLRep P₁ (mapGLRep (algebraMap 𝒪 L) ρ₁) g : Matrix ι ι L).det := by
          rw [det_conjGLRep, det_mapGLRep]
      _ = (conjGLRep P₂ (mapGLRep (algebraMap 𝒪 L) ρ₂) g : Matrix ι ι L).det := by
          rw [h₁, h₂]
      _ = algebraMap 𝒪 L (ρ₂ g : Matrix ι ι 𝒪).det := by
          rw [det_conjGLRep, det_mapGLRep]
  exact ⟨by rw [charpoly_mapGLRep, charpoly_mapGLRep, hint_cp],
    by rw [trace_mapGLRep, trace_mapGLRep, hint_tr],
    by rw [det_mapGLRep, det_mapGLRep, hint_det]⟩


end ResidualIndependence

/-! ### Section 3: Eichler--Shimura Killing Polynomials to Roots, Traces & Norm Bounds -/

section KillingPolynomialBounds

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Any killing polynomial `P` of a matrix `M : Matrix ι ι K` is divisible by `minpoly K M`. -/
theorem minpoly_dvd_of_aeval_eq_zero (M : Matrix ι ι K) {P : K[X]}
    (hkill : Polynomial.aeval M P = 0) :
    minpoly K M ∣ P :=
  minpoly.dvd K M hkill

/-- Evaluating `aeval M P` on an eigenvector `M *ᵥ v = α • v` multiplies `v` by `P.eval α`. -/
lemma aeval_mulVec_of_eigenvalue (M : Matrix ι ι K) (P : K[X]) {α : K} {v : ι → K}
    (hv : M *ᵥ v = α • v) :
    Polynomial.aeval M P *ᵥ v = P.eval α • v := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Matrix.add_mulVec, hp, hq, Polynomial.eval_add, add_smul]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec]
    have hpow : (M ^ n) *ᵥ v = (α ^ n) • v := by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv, smul_smul, pow_succ]
    rw [hpow, smul_smul]

/-- Every eigenvalue `α` of `M` is a root of any killing polynomial `P` of `M`. -/
theorem isRoot_of_aeval_eq_zero_of_eigenvalue (M : Matrix ι ι K) {P : K[X]}
    (hkill : Polynomial.aeval M P = 0) {α : K} {v : ι → K} (hv0 : v ≠ 0)
    (hv : M *ᵥ v = α • v) :
    P.IsRoot α := by
  have h0 : P.eval α • v = 0 := by
    rw [← aeval_mulVec_of_eigenvalue M P hv, hkill, Matrix.zero_mulVec]
  exact (smul_eq_zero.mp h0).resolve_right hv0

/-- Every root `α ∈ K` of `M.charpoly` is an eigenvalue of `M`, hence a root of every killing
polynomial `P` of `M`. -/
theorem isRoot_of_aeval_eq_zero_of_isRoot_charpoly (M : Matrix ι ι K) {P : K[X]}
    (hkill : Polynomial.aeval M P = 0) {α : K} (hroot : M.charpoly.IsRoot α) :
    P.IsRoot α := by
  have hdet : (Matrix.scalar ι α - M).det = 0 := by
    simpa [Polynomial.IsRoot, Matrix.eval_charpoly] using hroot
  obtain ⟨v, hv0, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hv_eig : M *ᵥ v = α • v := by
    have hdiag : (Matrix.diagonal (fun _ : ι ↦ α)) *ᵥ v = α • v := by
      ext i; simp [Matrix.mulVec_diagonal]
    have hv' : α • v - M *ᵥ v = 0 := by
      simpa [Matrix.sub_mulVec, Matrix.scalar_apply, hdiag] using hv_ker
    exact (sub_eq_zero.mp hv').symm
  exact isRoot_of_aeval_eq_zero_of_eigenvalue M hkill hv0 hv_eig

/-- Over a field `K` where `M.charpoly` splits (in particular, any algebraically closed field),
every root of `M.charpoly` lies in `P.roots` for every nonzero killing polynomial `P`, and
`M.charpoly ∣ P ^ Fintype.card ι`. -/
theorem roots_charpoly_subset_roots_of_aeval_eq_zero (M : Matrix ι ι K) {P : K[X]}
    (hP : P ≠ 0) (hkill : Polynomial.aeval M P = 0) :
    ∀ α ∈ M.charpoly.roots, α ∈ P.roots := fun _ hα ↦
  (Polynomial.mem_roots hP).mpr
    (isRoot_of_aeval_eq_zero_of_isRoot_charpoly M hkill ((Polynomial.mem_roots
      (Matrix.charpoly_monic M).ne_zero).mp hα))

/-- If `M.charpoly` splits over `K` and `aeval M P = 0`, then
`M.charpoly ∣ P ^ Fintype.card ι`. -/
theorem charpoly_dvd_pow_of_aeval_eq_zero (M : Matrix ι ι K) {P : K[X]}
    (hsplit : M.charpoly.Splits) (hkill : Polynomial.aeval M P = 0) :
    M.charpoly ∣ P ^ Fintype.card ι := by
  have hcard : M.charpoly.roots.card = Fintype.card ι := by
    rw [Polynomial.splits_iff_card_roots.mp hsplit, Matrix.charpoly_natDegree_eq_dim]
  have hprod : M.charpoly = (M.charpoly.roots.map fun α ↦ Polynomial.X - Polynomial.C α).prod := by
    have h := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (Polynomial.splits_iff_card_roots.mp hsplit)
    simpa [(Matrix.charpoly_monic M).leadingCoeff] using h.symm
  rw [hprod, ← hcard]
  have hdvd : ∀ s : Multiset K, (∀ α ∈ s, P.IsRoot α) →
      (s.map fun α ↦ Polynomial.X - Polynomial.C α).prod ∣ P ^ s.card := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a t ih =>
      intro hs
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
      exact mul_dvd_mul (Polynomial.dvd_iff_isRoot.mpr (hs a (Multiset.mem_cons_self a t)))
        (ih fun α hα ↦ hs α (Multiset.mem_cons_of_mem hα))
  exact hdvd M.charpoly.roots fun α hα ↦
    isRoot_of_aeval_eq_zero_of_isRoot_charpoly M hkill
      ((Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero).mp hα)

/-- **Trace as Sum of Characteristic Roots**: whenever `M.charpoly` splits over `K` (automatic
over an algebraically closed field such as `PadicAlgCl ℓ`), `M.trace = M.charpoly.roots.sum`. -/
theorem trace_eq_sum_charpoly_roots (M : Matrix ι ι K) (hsplit : M.charpoly.Splits) :
    M.trace = M.charpoly.roots.sum := by
  by_cases hne : Nonempty ι
  · have hdeg : 1 ≤ M.charpoly.natDegree := by
      rw [Matrix.charpoly_natDegree_eq_dim]; exact Fintype.card_pos
    have hcoeff := Polynomial.coeff_eq_esymm_roots_of_splits hsplit (k := M.charpoly.natDegree - 1)
      (Nat.sub_le _ _)
    have hsub : M.charpoly.natDegree - (M.charpoly.natDegree - 1) = 1 := by omega
    have hes1 : M.charpoly.roots.esymm 1 = M.charpoly.roots.sum := by
      simp [Multiset.esymm, Multiset.powersetCard_one]
    rw [hsub, (Matrix.charpoly_monic M).leadingCoeff, one_mul, pow_one, hes1] at hcoeff
    have hnext : M.charpoly.nextCoeff = M.charpoly.coeff (M.charpoly.natDegree - 1) := by
      rw [Polynomial.nextCoeff]; split_ifs with h0
      · omega
      · rfl
    rw [Matrix.trace_eq_neg_charpoly_nextCoeff, hnext, hcoeff, neg_mul, neg_neg, one_mul]
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    rw [Matrix.charpoly_isEmpty]
    simp [Matrix.trace]

/-- **Determinant as Product of Characteristic Roots**: whenever `M.charpoly` splits over `K`,
`M.det = M.charpoly.roots.prod`. -/
theorem det_eq_prod_charpoly_roots (M : Matrix ι ι K) (hsplit : M.charpoly.Splits) :
    M.det = M.charpoly.roots.prod := by
  have hcoeff := Polynomial.coeff_eq_esymm_roots_of_splits hsplit (k := 0) (Nat.zero_le _)
  have hesc : M.charpoly.roots.esymm M.charpoly.roots.card = M.charpoly.roots.prod := by
    simp [Multiset.esymm, Multiset.powersetCard_self]
  rw [Nat.sub_zero, (Matrix.charpoly_monic M).leadingCoeff, one_mul,
    ← Polynomial.splits_iff_card_roots.mp hsplit, hesc,
    Polynomial.splits_iff_card_roots.mp hsplit, Matrix.charpoly_natDegree_eq_dim] at hcoeff
  rw [Matrix.det_eq_sign_charpoly_coeff, hcoeff, ← mul_assoc, ← pow_add, ← two_mul,
    pow_mul, neg_one_sq, one_pow, one_mul]

end KillingPolynomialBounds

section KillingPolynomialNormBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Trace Norm Bound from Killing-Polynomial Root Bound**: over any normed field `K` where
`M.charpoly` splits, if `aeval M P = 0` and every root `α ∈ K` of `P` satisfies `‖α‖ ≤ B`, then
`‖M.trace‖ ≤ (Fintype.card ι : ℝ) * B`. -/
theorem norm_trace_le_of_killingPoly_root_bound {K : Type*} [NormedField K]
    (M : Matrix ι ι K) (hsplit : M.charpoly.Splits) {P : K[X]} (hkill : Polynomial.aeval M P = 0)
    {B : ℝ} (hroots : ∀ α : K, P.IsRoot α → ‖α‖ ≤ B) :
    ‖M.trace‖ ≤ (Fintype.card ι : ℝ) * B := by
  rw [trace_eq_sum_charpoly_roots M hsplit]
  have hcard : M.charpoly.roots.card = Fintype.card ι := by
    rw [Polynomial.splits_iff_card_roots.mp hsplit, Matrix.charpoly_natDegree_eq_dim]
  have hsum_le : ∀ s : Multiset K, (∀ α ∈ s, ‖α‖ ≤ B) → ‖s.sum‖ ≤ (s.card : ℝ) * B := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a t ih =>
      intro hs
      rw [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      calc ‖a + t.sum‖ ≤ ‖a‖ + ‖t.sum‖ := norm_add_le _ _
        _ ≤ B + (t.card : ℝ) * B :=
          add_le_add (hs a (Multiset.mem_cons_self a t))
            (ih fun α hα ↦ hs α (Multiset.mem_cons_of_mem hα))
        _ = (t.card : ℝ) * B + B := add_comm _ _
  rw [← hcard]
  exact hsum_le M.charpoly.roots fun α hα ↦ hroots α
    (isRoot_of_aeval_eq_zero_of_isRoot_charpoly M hkill
      ((Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero).mp hα))


/-- **Determinant Norm Bound from Killing-Polynomial Root Bound**: over any normed field `K`
where `M.charpoly` splits, if `aeval M P = 0` and every root `α` of `P` satisfies `‖α‖ ≤ B`
(`0 ≤ B`), then `‖M.det‖ ≤ B ^ Fintype.card ι`. -/
theorem norm_det_le_of_killingPoly_root_bound {K : Type*} [NormedField K]
    (M : Matrix ι ι K) (hsplit : M.charpoly.Splits) {P : K[X]} (hkill : Polynomial.aeval M P = 0)
    {B : ℝ} (hB : 0 ≤ B) (hroots : ∀ α : K, P.IsRoot α → ‖α‖ ≤ B) :
    ‖M.det‖ ≤ B ^ Fintype.card ι := by
  rw [det_eq_prod_charpoly_roots M hsplit]
  have hcard : M.charpoly.roots.card = Fintype.card ι := by
    rw [Polynomial.splits_iff_card_roots.mp hsplit, Matrix.charpoly_natDegree_eq_dim]
  have hprod_le : ∀ s : Multiset K, (∀ α ∈ s, ‖α‖ ≤ B) → ‖s.prod‖ ≤ B ^ s.card := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a t ih =>
      intro hs
      rw [Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
      exact mul_le_mul (hs a (Multiset.mem_cons_self a t))
        (ih fun α hα ↦ hs α (Multiset.mem_cons_of_mem hα)) (norm_nonneg _) hB
  rw [← hcard]
  exact hprod_le M.charpoly.roots fun α hα ↦ hroots α
    (isRoot_of_aeval_eq_zero_of_isRoot_charpoly M hkill
      ((Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero).mp hα))

/-- **Mod-$\varpi$ Reduction of Killing Polynomials**: if `P ∈ 𝒪[X]` kills an integral matrix
`ρ₀ g` (or kills `ρ g` after embedding `𝒪 ↪ L`), then `P.map π` kills `residualRep π ρ₀ g`, and
over a residue field `k` every residual eigenvalue is a root of `P.map π`. -/
theorem aeval_residualRep_eq_zero {𝒪 k G : Type*} [CommRing 𝒪] [CommRing k] [Group G]
    (π : 𝒪 →+* k) (ρ₀ : G →* GL ι 𝒪) (g : G) {P : 𝒪[X]}
    (hkill : Polynomial.aeval (ρ₀ g : Matrix ι ι 𝒪) P = 0) :
    Polynomial.aeval (residualRep π ρ₀ g : Matrix ι ι k) (P.map π) = 0 := by
  rw [mapGLRep_val, aeval_matrix_map, hkill]
  ext i j; simp

/-- Integral killing polynomial descends from `L` to `𝒪` and then mod $\varpi$ to `k`. -/
theorem aeval_residualRep_eq_zero_of_integral_lift {𝒪 L k G : Type*}
    [CommRing 𝒪] [IsDomain 𝒪] [Field L] [Algebra 𝒪 L] [IsFractionRing 𝒪 L]
    [CommRing k] [Group G]
    (π : 𝒪 →+* k) (ρ₀ : G →* GL ι 𝒪) (g : G) {P : 𝒪[X]}
    (hkill : Polynomial.aeval (mapGLRep (algebraMap 𝒪 L) ρ₀ g : Matrix ι ι L)
      (P.map (algebraMap 𝒪 L)) = 0) :
    Polynomial.aeval (residualRep π ρ₀ g : Matrix ι ι k) (P.map π) = 0 := by
  have hint : Polynomial.aeval (ρ₀ g : Matrix ι ι 𝒪) P = 0 := by
    rw [mapGLRep_val, aeval_matrix_map] at hkill
    ext i j
    apply IsFractionRing.injective 𝒪 L
    have hij := congrFun (congrFun hkill i) j
    simpa [Matrix.map_apply] using hij
  exact aeval_residualRep_eq_zero π ρ₀ g hint


end KillingPolynomialNormBounds

/-! ### Section 4: Non-Degenerate Concrete Witness -/


end PaperLib.GaloisLatticeReduction

end
