module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.Ideal.Height

import PaperLib.RingTheory.UnimodularRow.TransvectionOrbit
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.KrullDimension.PID

/-!
# Conormal Orientations and Bhatwadekar–Sridharan Euler Class Groups

For an ideal `I` of a commutative ring `A`, the conormal module `I.Cotangent` (`I ⧸ I ^ 2`) is an
`(A ⧸ I)`-module. A **local orientation** of a height-`n` ideal `I` is an `(A ⧸ I)`-generating
`n`-tuple `v : Fin n → I.Cotangent` (or surjective map `(Fin n → A ⧸ I) →ₗ[A ⧸ I] I.Cotangent`)
modulo `TauCeti.elementarySubgroup` (`PaperLib.RingTheory.LocalOrientation`) or
`Matrix.SpecialLinearGroup` (`PaperLib.RingTheory.DasLocalOrientation`). This module proves
`det = 1` and surjective lifting for `TauCeti.elementarySubgroup`, unconditional elementary
invariance of global liftability (`PaperLib.RingTheory.LocalOrientation.IsGlobal`), comaximal
product conormal restriction
(`PaperLib.RingTheory.span_toCotangent_eq_top_of_span_eq_prod_coprime`), the Bhatwadekar–Sridharan
and Das Euler class groups (`PaperLib.RingTheory.EulerClassGroup`,
`PaperLib.RingTheory.DasEulerClassGroup`) and their `SK₁`-isomorphism
(`PaperLib.RingTheory.eulerToDasAddEquiv`), and concrete `[Nontrivial]` and global/non-global
witnesses over `ℤ` at `Ideal.span {(5 : ℤ)}`.

## Main definitions

* `PaperLib.RingTheory.toSpecialLinearOfMemElementary`: canonical lift of an elementary matrix in
  `TauCeti.elementarySubgroup ι R` to `Matrix.SpecialLinearGroup ι R`.
* `PaperLib.RingTheory.vecSMul`: right scalar-matrix multiplication
  `(u, B) ↦ fun j ↦ ∑ i, B i j • u i` on module-valued tuples.
* `PaperLib.RingTheory.conormalLinearEquiv`, `PaperLib.RingTheory.conormalGenSurjectionEquiv`:
  `(A ⧸ I)`-linear isomorphism between conormal `n`-tuples and linear maps, and its restriction to
  generating tuples and surjections.
* `PaperLib.RingTheory.ElementaryOrientationEquiv`, `PaperLib.RingTheory.SLOrientationEquiv`,
  `PaperLib.RingTheory.elementaryOrientationSetoid`, `PaperLib.RingTheory.slOrientationSetoid`,
  `PaperLib.RingTheory.LocalOrientation`, `PaperLib.RingTheory.DasLocalOrientation`,
  `PaperLib.RingTheory.LocalOrientation.toDas`: elementary and special-linear local orientations of
  `I.Cotangent` and their canonical comparison map.
* `PaperLib.RingTheory.IsGloballyLiftableConormal`, `PaperLib.RingTheory.LocalOrientation.IsGlobal`,
  `PaperLib.RingTheory.LocalOrientation.ofGlobalGen`,
  `PaperLib.RingTheory.DasLocalOrientation.ofGlobalGen`,
  `PaperLib.RingTheory.LocalOrientation.ofCoprimeProd`,
  `PaperLib.RingTheory.DasLocalOrientation.ofCoprimeProd`: global liftability and global/comaximal
  orientations.
* `PaperLib.RingTheory.IsAdmissibleEulerIdeal`, `PaperLib.RingTheory.eulerGlobalSubgroup`,
  `PaperLib.RingTheory.EulerClassGroup`, `PaperLib.RingTheory.dasEulerGlobalSubgroup`,
  `PaperLib.RingTheory.DasEulerClassGroup`, `PaperLib.RingTheory.eulerToDasHom`,
  `PaperLib.RingTheory.eulerToDasAddEquiv`, `PaperLib.RingTheory.eulerToDasAddEquivFinOne`:
  admissible height-`n` Euler ideals, the Bhatwadekar–Sridharan and Das Euler class groups, and
  their `SK₁`-comparison maps.
* `PaperLib.RingTheory.intSpanFiveOrientationOne`,
  `PaperLib.RingTheory.intSpanFiveOrientationTwo`: concrete arithmetic witnesses over `ℤ` at
  `Ideal.span {(5 : ℤ)}`.

## Main results

* `PaperLib.RingTheory.elementarySubgroup_eq_bot_of_subsingleton`,
  `PaperLib.RingTheory.map_elementarySubgroup_eq_of_surjective`,
  `PaperLib.RingTheory.det_eq_one_of_mem_elementarySubgroup`,
  `PaperLib.RingTheory.exists_mem_elementarySubgroup_map_eq`: structural properties of
  `TauCeti.elementarySubgroup`.
* `PaperLib.RingTheory.vecSMul_one`, `PaperLib.RingTheory.vecSMul_vecSMul`,
  `PaperLib.RingTheory.linearCombination_vecSMul`, `PaperLib.RingTheory.span_range_vecSMul_gl`:
  associativity, linear-combination intertwining, and `GL`-span invariance for `vecSMul`.
* `PaperLib.RingTheory.LocalOrientation.toDas_surjective`,
  `PaperLib.RingTheory.LocalOrientation.toDas_bijective_of_specialLinear_le_elementary`,
  `PaperLib.RingTheory.LocalOrientation.toDas_bijective_fin_one`: surjectivity and `SK₁`/`n = 1`
  bijectivity of `LocalOrientation.toDas`.
* `PaperLib.RingTheory.span_toCotangent_eq_top_of_span_eq_prod_coprime`,
  `PaperLib.RingTheory.span_toCotangent_eq_top_of_span_eq_iInf_coprime`,
  `PaperLib.RingTheory.ElementaryOrientationEquiv.isGloballyLiftableConormal_iff`,
  `PaperLib.RingTheory.LocalOrientation.isGlobal_iff_exists_ofGlobalGen`: comaximal conormal
  restriction and unconditional elementary invariance of global liftability.
* `PaperLib.RingTheory.isAdmissibleEulerIdeal_of_isPrime`,
  `PaperLib.RingTheory.EulerClassGroup.sum_ofCoprimeProd_eq_zero`,
  `PaperLib.RingTheory.EulerClassGroup.of_eq_zero_of_isGlobal`,
  `PaperLib.RingTheory.EulerClassGroup.lift`, `PaperLib.RingTheory.eulerToDasHom_surjective`,
  `PaperLib.RingTheory.isGlobal_intSpanFiveOrientationOne`,
  `PaperLib.RingTheory.not_isGlobal_intSpanFiveOrientationTwo`,
  `PaperLib.RingTheory.isAdmissibleEulerIdeal_int_span_five`,
  `PaperLib.RingTheory.not_isAdmissibleEulerIdeal_int_bot`: Euler class group vanishing, universal
  property, comparison epimorphism, and concrete arithmetic witnesses over `ℤ`.

## References

* S. M. Bhatwadekar and R. Sridharan, *The Euler class group of a Noetherian ring*,
  Compositio Math. (2000), `doi:10.1023/a:1001872132498`.
* M. K. Das, *The Euler class group of a polynomial algebra*, J. Algebra (2003),
  `doi:10.1016/s0021-8693(03)00240-0`.
* T.-Y. Lam, *Serre's Problem on Projective Modules*, Springer, 2006, `ISBN 978-3-540-23317-6`,
  `doi:10.1007/978-3-540-34575-6` (Chapter VIII, §4–6).
* C. A. Weibel, *The K-book: an introduction to algebraic K-theory*, American Mathematical Society,
  2013, `ISBN 978-0-8218-9132-2`.
-/

public section

namespace PaperLib.RingTheory

open TauCeti

/-! ## Elementary subgroup determinant, surjectivity, and subsingleton triviality -/

section Ring
variable {R S : Type*} [Ring R] [Ring S] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Over any ring `R`, when `ι` is a subsingleton, `TauCeti.elementarySubgroup ι R` is `⊥`. -/
@[simp, grind =]
theorem elementarySubgroup_eq_bot_of_subsingleton [Subsingleton ι] :
    elementarySubgroup ι R = ⊥ :=
  eq_bot_iff.mpr <| elementarySubgroup_le_iff.mpr fun i j hij _ ↦
    False.elim (hij (Subsingleton.elim i j))

/-- Entrywise application of a surjective ring homomorphism maps `TauCeti.elementarySubgroup ι R`
surjectively onto `TauCeti.elementarySubgroup ι S`. -/
theorem map_elementarySubgroup_eq_of_surjective {f : R →+* S} (hf : Function.Surjective f) :
    (elementarySubgroup ι R).map (Units.map ↑(f.mapMatrix (m := ι))) = elementarySubgroup ι S := by
  refine le_antisymm (map_elementarySubgroup_le f) (elementarySubgroup_le_iff.mpr ?_)
  intro i j hij s; obtain ⟨r, rfl⟩ := hf s
  exact ⟨transvectionUnit hij r, transvectionUnit_mem_elementarySubgroup hij r,
    units_map_mapMatrix_transvectionUnit f hij r⟩

end Ring

section CommRing
variable {R S : Type*} [CommRing R] [CommRing S] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Over a commutative ring `R`, every `g ∈ TauCeti.elementarySubgroup ι R` has `det g = 1`. -/
theorem det_eq_one_of_mem_elementarySubgroup {g : GL ι R} (hg : g ∈ elementarySubgroup ι R) :
    Matrix.GeneralLinearGroup.det g = 1 := by
  change g ∈ (Matrix.GeneralLinearGroup.det (n := ι) (R := R)).ker
  exact elementarySubgroup_le_iff.mpr (fun _ _ hij c ↦ det_transvectionUnit hij c) hg

/-- Over a commutative ring `R`, every `g ∈ TauCeti.elementarySubgroup ι R` has matrix `det = 1`. -/
theorem det_coe_eq_one_of_mem_elementarySubgroup {g : GL ι R} (hg : g ∈ elementarySubgroup ι R) :
    (g : Matrix ι ι R).det = 1 := by
  simpa using congrArg Units.val (det_eq_one_of_mem_elementarySubgroup hg)

/-- Canonical lift of `g ∈ TauCeti.elementarySubgroup ι R` to `Matrix.SpecialLinearGroup ι R`. -/
def toSpecialLinearOfMemElementary {g : GL ι R} (hg : g ∈ elementarySubgroup ι R) :
    Matrix.SpecialLinearGroup ι R :=
  ⟨(g : Matrix ι ι R), det_coe_eq_one_of_mem_elementarySubgroup hg⟩

/-- Definitional equality for `PaperLib.RingTheory.toSpecialLinearOfMemElementary`. -/
theorem toSpecialLinearOfMemElementary_def {g : GL ι R} (hg : g ∈ elementarySubgroup ι R) :
    toSpecialLinearOfMemElementary hg =
      ⟨(g : Matrix ι ι R), det_coe_eq_one_of_mem_elementarySubgroup hg⟩ := by rfl

/-- Underlying matrix coercion of `PaperLib.RingTheory.toSpecialLinearOfMemElementary`. -/
@[simp, grind =] theorem coe_toSpecialLinearOfMemElementary {g : GL ι R}
    (hg : g ∈ elementarySubgroup ι R) :
    (toSpecialLinearOfMemElementary hg : Matrix ι ι R) = (g : Matrix ι ι R) := by rfl

/-- Mapping `PaperLib.RingTheory.toSpecialLinearOfMemElementary` back to `GL ι R` recovers `g`. -/
@[simp, grind =] theorem toGL_toSpecialLinearOfMemElementary {g : GL ι R}
    (hg : g ∈ elementarySubgroup ι R) :
    Matrix.SpecialLinearGroup.toGL (toSpecialLinearOfMemElementary hg) = g := by ext i j; rfl

/-- Along a surjective commutative ring homomorphism `f : R →+* S`, every
`g ∈ TauCeti.elementarySubgroup ι S` lifts to `G ∈ TauCeti.elementarySubgroup ι R`. -/
theorem exists_mem_elementarySubgroup_map_eq {f : R →+* S} (hf : Function.Surjective f)
    {g : GL ι S} (hg : g ∈ elementarySubgroup ι S) :
    ∃ G ∈ elementarySubgroup ι R, Matrix.GeneralLinearGroup.map f G = g := by
  have hmem : g ∈ (elementarySubgroup ι R).map (Units.map ↑(f.mapMatrix (m := ι))) := by
    rwa [map_elementarySubgroup_eq_of_surjective hf]
  simpa [Matrix.GeneralLinearGroup.map] using hmem

end CommRing

/-! ## Right scalar-matrix multiplication on module-valued tuples -/

section CommSemiring
variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {ι κ τ : Type*} [Fintype ι]

/-- Right scalar-matrix multiplication `(u, B) ↦ fun j ↦ ∑ i, B i j • u i`. -/
def vecSMul (u : ι → M) (B : Matrix ι κ R) : κ → M := fun j ↦ ∑ i : ι, B i j • u i

/-- Definitional equality for `PaperLib.RingTheory.vecSMul`. -/
theorem vecSMul_def (u : ι → M) (B : Matrix ι κ R) :
    vecSMul u B = fun j ↦ ∑ i : ι, B i j • u i := by rfl

/-- Entrywise evaluation formula for `PaperLib.RingTheory.vecSMul`. -/
@[grind =] theorem vecSMul_apply (u : ι → M) (B : Matrix ι κ R) (j : κ) :
    vecSMul u B j = ∑ i : ι, B i j • u i := by rfl

/-- Right scalar-matrix multiplication by the zero matrix vanishes. -/
@[simp, grind =] theorem vecSMul_zero (u : ι → M) : vecSMul u (0 : Matrix ι κ R) = 0 := by
  ext j; simp [vecSMul_apply]

/-- Multiplying `u : ι → M` on the right by `1 : Matrix ι ι R` leaves `u` fixed. -/
@[simp, grind =] theorem vecSMul_one [DecidableEq ι] (u : ι → M) :
    vecSMul u (1 : Matrix ι ι R) = u := by ext j; simp [vecSMul_apply, Matrix.one_apply]

/-- Right scalar-matrix multiplication is associative with matrix multiplication. -/
theorem vecSMul_vecSMul [Fintype κ] (u : ι → M) (B₁ : Matrix ι κ R) (B₂ : Matrix κ τ R) :
    vecSMul (vecSMul u B₁) B₂ = vecSMul u (B₁ * B₂) := by
  ext l; simp only [vecSMul_apply, Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]

/-- Over `M = R`, `PaperLib.RingTheory.vecSMul` coincides with `Matrix.vecMul`. -/
theorem vecSMul_eq_vecMul (u : ι → R) (B : Matrix ι κ R) :
    vecSMul u B = Matrix.vecMul u B := by
  ext j; simp [vecSMul_apply, Matrix.vecMul, dotProduct, mul_comm]

/-- Intertwining identity between `PaperLib.RingTheory.vecSMul` and precomposition by
`Matrix.toLin' B`. -/
theorem linearCombination_vecSMul [Fintype κ] [DecidableEq κ] (u : ι → M) (B : Matrix ι κ R) :
    Fintype.linearCombination R (vecSMul u B) =
      (Fintype.linearCombination R u).comp (Matrix.toLin' B) := by
  ext j; simp [vecSMul_apply, Fintype.linearCombination_apply, Matrix.mulVec_single, one_smul]

/-- Acting on the right of `u : ι → M` by `g : GL ι R` preserves the `R`-span of its entries. -/
@[simp, grind =] theorem span_range_vecSMul_gl [DecidableEq ι] (u : ι → M) (g : GL ι R) :
    Submodule.span R (Set.range (vecSMul u (g : Matrix ι ι R))) =
      Submodule.span R (Set.range u) := by
  rw [← Fintype.range_linearCombination, ← Fintype.range_linearCombination,
    linearCombination_vecSMul, LinearMap.range_comp]
  have hsurj : Function.Surjective (Matrix.toLin' (g : Matrix ι ι R)) := fun w ↦
    ⟨Matrix.toLin' (Units.val g⁻¹) w, by simp⟩
  rw [LinearMap.range_eq_top.mpr hsurj, Submodule.map_top]

end CommSemiring

/-! ## Conormal generating tuples, surjections, and local orientations -/

universe u

section ConormalOrientations
variable {A : Type u} [CommRing A]

/-- Explicit `(A ⧸ I)`-linear isomorphism between conormal `n`-tuples and linear maps. -/
def conormalLinearEquiv (I : Ideal A) (n : ℕ) :
    (Fin n → I.Cotangent) ≃ₗ[A ⧸ I] ((Fin n → (A ⧸ I)) →ₗ[A ⧸ I] I.Cotangent) where
  toLinearMap := Fintype.bilinearCombination (A ⧸ I) (A ⧸ I)
  invFun φ k := φ (Pi.single k 1)
  left_inv v := by ext k; simp [Fintype.bilinearCombination]
  right_inv φ := by ext k; simp [Fintype.bilinearCombination]

/-- Application formula for `PaperLib.RingTheory.conormalLinearEquiv`. -/
@[simp, grind =] theorem conormalLinearEquiv_apply (I : Ideal A) (n : ℕ) (v : Fin n → I.Cotangent) :
    conormalLinearEquiv I n v = Fintype.linearCombination (A ⧸ I) v := by rfl

/-- Inverse application formula for `PaperLib.RingTheory.conormalLinearEquiv`. -/
@[simp, grind =] theorem conormalLinearEquiv_symm_apply (I : Ideal A) (n : ℕ)
    (φ : (Fin n → (A ⧸ I)) →ₗ[A ⧸ I] I.Cotangent) (k : Fin n) :
    (conormalLinearEquiv I n).symm φ k = φ (Pi.single k 1) := by rfl

/-- Explicit bijection between `(A ⧸ I)`-generating `n`-tuples in `I.Cotangent` and surjective
`(A ⧸ I)`-linear maps `(Fin n → (A ⧸ I)) →ₗ[A ⧸ I] I.Cotangent`. -/
def conormalGenSurjectionEquiv (I : Ideal A) (n : ℕ) :
    {v : Fin n → I.Cotangent // Submodule.span (A ⧸ I) (Set.range v) = ⊤} ≃
      {φ : (Fin n → (A ⧸ I)) →ₗ[A ⧸ I] I.Cotangent // Function.Surjective φ} where
  toFun v := ⟨conormalLinearEquiv I n v.1, by
    rw [conormalLinearEquiv_apply, ← LinearMap.range_eq_top, Fintype.range_linearCombination]
    exact v.2⟩
  invFun φ := ⟨(conormalLinearEquiv I n).symm φ.1, by
    rw [← Fintype.range_linearCombination, LinearMap.range_eq_top]
    simpa [← conormalLinearEquiv_apply] using φ.2⟩
  left_inv v := Subtype.ext ((conormalLinearEquiv I n).left_inv v.1)
  right_inv φ := Subtype.ext ((conormalLinearEquiv I n).right_inv φ.1)

/-- Coercion of `PaperLib.RingTheory.conormalGenSurjectionEquiv` to its underlying linear map. -/
@[simp, grind =] theorem coe_conormalGenSurjectionEquiv_apply (I : Ideal A) (n : ℕ)
    (v : {v : Fin n → I.Cotangent // Submodule.span (A ⧸ I) (Set.range v) = ⊤}) :
    (conormalGenSurjectionEquiv I n v).1 = Fintype.linearCombination (A ⧸ I) v.1 := by rfl

/-- Coercion of `(conormalGenSurjectionEquiv I n).symm` evaluated at index `k`. -/
@[simp, grind =] theorem coe_conormalGenSurjectionEquiv_symm_apply (I : Ideal A) (n : ℕ)
    (φ : {φ : (Fin n → (A ⧸ I)) →ₗ[A ⧸ I] I.Cotangent // Function.Surjective φ}) (k : Fin n) :
    ((conormalGenSurjectionEquiv I n).symm φ).1 k = φ.1 (Pi.single k 1) := by rfl

/-- Left action of `GL (Fin n) (A ⧸ I)` on generating conormal `n`-tuples via
`PaperLib.RingTheory.vecSMul v g⁻¹`. -/
scoped instance instMulActionGLConormalGen (I : Ideal A) (n : ℕ) :
    MulAction (GL (Fin n) (A ⧸ I))
      {v : Fin n → I.Cotangent // Submodule.span (A ⧸ I) (Set.range v) = ⊤} where
  smul g v := ⟨vecSMul v.1 (Units.val g⁻¹), by
    rw [span_range_vecSMul_gl (g := g⁻¹), v.2]⟩
  one_smul v := Subtype.ext (by
    change vecSMul v.1 (Units.val (1 : GL (Fin n) (A ⧸ I))⁻¹) = v.1
    rw [inv_one, Units.val_one, vecSMul_one])
  mul_smul g₁ g₂ v := Subtype.ext (by
    change vecSMul v.1 (Units.val (g₁ * g₂)⁻¹) =
      vecSMul (vecSMul v.1 (Units.val g₂⁻¹)) (Units.val g₁⁻¹)
    rw [mul_inv_rev, Units.val_mul, vecSMul_vecSMul])

/-- Underlying tuple of the `GL (Fin n) (A ⧸ I)` action on generating conormal `n`-tuples. -/
@[simp, grind =] theorem coe_gl_smul_conormalGen (I : Ideal A) (n : ℕ) (g : GL (Fin n) (A ⧸ I))
    (v : {v : Fin n → I.Cotangent // Submodule.span (A ⧸ I) (Set.range v) = ⊤}) :
    (g • v).1 = vecSMul v.1 (Units.val g⁻¹) := by rfl

/-- Elementary orientation equivalence on `Fin n → I.Cotangent` modulo
`TauCeti.elementarySubgroup`. -/
def ElementaryOrientationEquiv {n : ℕ} (I : Ideal A) (u v : Fin n → I.Cotangent) : Prop :=
  ∃ g ∈ elementarySubgroup (Fin n) (A ⧸ I),
    vecSMul u (g : Matrix (Fin n) (Fin n) (A ⧸ I)) = v

/-- Definitional equality for `PaperLib.RingTheory.ElementaryOrientationEquiv`. -/
theorem elementaryOrientationEquiv_def {n : ℕ} (I : Ideal A) (u v : Fin n → I.Cotangent) :
    ElementaryOrientationEquiv I u v = ∃ g ∈ elementarySubgroup (Fin n) (A ⧸ I),
      vecSMul u (g : Matrix (Fin n) (Fin n) (A ⧸ I)) = v := by rfl

/-- Unfolding characterization of `PaperLib.RingTheory.ElementaryOrientationEquiv`. -/
@[grind =] theorem elementaryOrientationEquiv_iff {n : ℕ} {I : Ideal A}
    {u v : Fin n → I.Cotangent} :
    ElementaryOrientationEquiv I u v ↔ ∃ g ∈ elementarySubgroup (Fin n) (A ⧸ I),
      vecSMul u (g : Matrix (Fin n) (Fin n) (A ⧸ I)) = v := by rfl

/-- Surjection formulation of `PaperLib.RingTheory.ElementaryOrientationEquiv` via
`Fintype.linearCombination`. -/
theorem elementaryOrientationEquiv_iff_linearCombination {n : ℕ} {I : Ideal A}
    {u v : Fin n → I.Cotangent} :
    ElementaryOrientationEquiv I u v ↔ ∃ g ∈ elementarySubgroup (Fin n) (A ⧸ I),
      (Fintype.linearCombination (A ⧸ I) u).comp
        (Matrix.toLin' (g : Matrix (Fin n) (Fin n) (A ⧸ I))) =
          Fintype.linearCombination (A ⧸ I) v := by
  refine exists_congr fun g ↦ and_congr_right fun _ ↦ ?_
  rw [← linearCombination_vecSMul]; exact (conormalLinearEquiv I n).injective.eq_iff.symm

/-- Reflexivity of `PaperLib.RingTheory.ElementaryOrientationEquiv`. -/
@[refl] theorem ElementaryOrientationEquiv.refl {n : ℕ} {I : Ideal A} (u : Fin n → I.Cotangent) :
    ElementaryOrientationEquiv I u u := ⟨1, one_mem _, by simp⟩

/-- Symmetry of `PaperLib.RingTheory.ElementaryOrientationEquiv`. -/
@[symm] theorem ElementaryOrientationEquiv.symm {n : ℕ} {I : Ideal A} {u v : Fin n → I.Cotangent}
    (h : ElementaryOrientationEquiv I u v) : ElementaryOrientationEquiv I v u := by
  obtain ⟨g, hg, rfl⟩ := h
  exact ⟨g⁻¹, inv_mem hg, by rw [vecSMul_vecSMul, Units.mul_inv, vecSMul_one]⟩

/-- Transitivity of `PaperLib.RingTheory.ElementaryOrientationEquiv`. -/
@[trans] theorem ElementaryOrientationEquiv.trans {n : ℕ} {I : Ideal A}
    {u v w : Fin n → I.Cotangent} (huv : ElementaryOrientationEquiv I u v)
    (hvw : ElementaryOrientationEquiv I v w) : ElementaryOrientationEquiv I u w := by
  obtain ⟨g₁, hg₁, rfl⟩ := huv; obtain ⟨g₂, hg₂, rfl⟩ := hvw
  exact ⟨g₁ * g₂, mul_mem hg₁ hg₂, by rw [Units.val_mul, vecSMul_vecSMul]⟩

/-- Elementary orientation-equivalent tuples span the same `(A ⧸ I)`-submodule of `I.Cotangent`. -/
theorem ElementaryOrientationEquiv.span_eq {n : ℕ} {I : Ideal A} {u v : Fin n → I.Cotangent}
    (h : ElementaryOrientationEquiv I u v) :
    Submodule.span (A ⧸ I) (Set.range u) = Submodule.span (A ⧸ I) (Set.range v) := by
  obtain ⟨g, _, rfl⟩ := h; exact (span_range_vecSMul_gl u g).symm

/-- At rank `n = 1`, elementary orientation equivalence coincides with equality of `1`-tuples. -/
@[simp, grind =] theorem elementaryOrientationEquiv_fin_one_iff {I : Ideal A}
    {u v : Fin 1 → I.Cotangent} : ElementaryOrientationEquiv I u v ↔ u = v := by
  refine ⟨fun ⟨g, hg, h⟩ ↦ ?_, fun h ↦ h ▸ ElementaryOrientationEquiv.refl u⟩
  rw [elementarySubgroup_eq_bot_of_subsingleton, Subgroup.mem_bot] at hg; simpa [hg] using h

/-- Special-linear orientation equivalence on `Fin n → I.Cotangent` under
`Matrix.SpecialLinearGroup`. -/
def SLOrientationEquiv {n : ℕ} (I : Ideal A) (u v : Fin n → I.Cotangent) : Prop :=
  ∃ s : Matrix.SpecialLinearGroup (Fin n) (A ⧸ I),
    vecSMul u (s : Matrix (Fin n) (Fin n) (A ⧸ I)) = v

/-- Definitional equality for `PaperLib.RingTheory.SLOrientationEquiv`. -/
theorem slOrientationEquiv_def {n : ℕ} (I : Ideal A) (u v : Fin n → I.Cotangent) :
    SLOrientationEquiv I u v = ∃ s : Matrix.SpecialLinearGroup (Fin n) (A ⧸ I),
      vecSMul u (s : Matrix (Fin n) (Fin n) (A ⧸ I)) = v := by rfl

/-- Unfolding characterization of `PaperLib.RingTheory.SLOrientationEquiv`. -/
@[grind =] theorem slOrientationEquiv_iff {n : ℕ} {I : Ideal A}
    {u v : Fin n → I.Cotangent} :
    SLOrientationEquiv I u v ↔ ∃ s : Matrix.SpecialLinearGroup (Fin n) (A ⧸ I),
      vecSMul u (s : Matrix (Fin n) (Fin n) (A ⧸ I)) = v := by rfl

/-- Surjection formulation of `PaperLib.RingTheory.SLOrientationEquiv` via
`Fintype.linearCombination`. -/
theorem slOrientationEquiv_iff_linearCombination {n : ℕ} {I : Ideal A}
    {u v : Fin n → I.Cotangent} :
    SLOrientationEquiv I u v ↔ ∃ s : Matrix.SpecialLinearGroup (Fin n) (A ⧸ I),
      (Fintype.linearCombination (A ⧸ I) u).comp
        (Matrix.toLin' (s : Matrix (Fin n) (Fin n) (A ⧸ I))) =
          Fintype.linearCombination (A ⧸ I) v := by
  refine exists_congr fun s ↦ ?_
  rw [← linearCombination_vecSMul]; exact (conormalLinearEquiv I n).injective.eq_iff.symm

/-- Reflexivity of `PaperLib.RingTheory.SLOrientationEquiv`. -/
@[refl] theorem SLOrientationEquiv.refl {n : ℕ} {I : Ideal A} (u : Fin n → I.Cotangent) :
    SLOrientationEquiv I u u := ⟨1, by simp⟩

/-- Symmetry of `PaperLib.RingTheory.SLOrientationEquiv`. -/
@[symm] theorem SLOrientationEquiv.symm {n : ℕ} {I : Ideal A} {u v : Fin n → I.Cotangent}
    (h : SLOrientationEquiv I u v) : SLOrientationEquiv I v u := by
  obtain ⟨s, rfl⟩ := h
  exact ⟨s⁻¹, by rw [vecSMul_vecSMul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, vecSMul_one]⟩

/-- Transitivity of `PaperLib.RingTheory.SLOrientationEquiv`. -/
@[trans] theorem SLOrientationEquiv.trans {n : ℕ} {I : Ideal A} {u v w : Fin n → I.Cotangent}
    (huv : SLOrientationEquiv I u v) (hvw : SLOrientationEquiv I v w) :
    SLOrientationEquiv I u w := by
  obtain ⟨s₁, rfl⟩ := huv; obtain ⟨s₂, rfl⟩ := hvw
  exact ⟨s₁ * s₂, by rw [Matrix.SpecialLinearGroup.coe_mul, vecSMul_vecSMul]⟩

/-- Special-linearly orientation-equivalent tuples span the same `(A ⧸ I)`-submodule of
`I.Cotangent`. -/
theorem SLOrientationEquiv.span_eq {n : ℕ} {I : Ideal A} {u v : Fin n → I.Cotangent}
    (h : SLOrientationEquiv I u v) :
    Submodule.span (A ⧸ I) (Set.range u) = Submodule.span (A ⧸ I) (Set.range v) := by
  obtain ⟨s, rfl⟩ := h
  exact (span_range_vecSMul_gl u (Matrix.SpecialLinearGroup.toGL s)).symm

/-- Every elementary orientation equivalence implies special-linear orientation equivalence. -/
theorem ElementaryOrientationEquiv.slOrientationEquiv {n : ℕ} {I : Ideal A}
    {u v : Fin n → I.Cotangent} (h : ElementaryOrientationEquiv I u v) :
    SLOrientationEquiv I u v := by
  obtain ⟨g, hg, rfl⟩ := h; exact ⟨toSpecialLinearOfMemElementary hg, rfl⟩

/-- Under `SK₁`-triviality `SL_n(A ⧸ I) ≤ E_n(A ⧸ I)`, `SL` and `E` equivalences coincide. -/
theorem slOrientationEquiv_iff_elementaryOrientationEquiv_of_forall_mem {n : ℕ} {I : Ideal A}
    (hSK1 : ∀ s : Matrix.SpecialLinearGroup (Fin n) (A ⧸ I),
      Matrix.SpecialLinearGroup.toGL s ∈ elementarySubgroup (Fin n) (A ⧸ I))
    {u v : Fin n → I.Cotangent} :
    SLOrientationEquiv I u v ↔ ElementaryOrientationEquiv I u v :=
  ⟨fun ⟨s, hs⟩ ↦ ⟨Matrix.SpecialLinearGroup.toGL s, hSK1 s, hs⟩,
    ElementaryOrientationEquiv.slOrientationEquiv⟩

/-- Every `1 × 1` special linear matrix over a commutative ring lies in
`TauCeti.elementarySubgroup`. -/
theorem toGL_mem_elementarySubgroup_fin_one {R : Type*} [CommRing R]
    (s : Matrix.SpecialLinearGroup (Fin 1) R) :
    Matrix.SpecialLinearGroup.toGL s ∈ elementarySubgroup (Fin 1) R := by
  suffices h1 : Matrix.SpecialLinearGroup.toGL s = 1 by rw [h1]; exact one_mem _
  ext i j; fin_cases i; fin_cases j; simpa [Matrix.det_fin_one] using s.2

/-- At rank `n = 1`, special-linear orientation equivalence coincides with equality of
`1`-tuples. -/
@[simp, grind =] theorem slOrientationEquiv_fin_one_iff {I : Ideal A} {u v : Fin 1 → I.Cotangent} :
    SLOrientationEquiv I u v ↔ u = v := by
  rw [slOrientationEquiv_iff_elementaryOrientationEquiv_of_forall_mem
    toGL_mem_elementarySubgroup_fin_one, elementaryOrientationEquiv_fin_one_iff]

variable (A) in
/-- Setoid on generating `n`-tuples of `I.Cotangent` induced by
`PaperLib.RingTheory.ElementaryOrientationEquiv`. -/
def elementaryOrientationSetoid (n : ℕ) (I : Ideal A) :
    Setoid {v : Fin n → I.Cotangent // Submodule.span (A ⧸ I) (Set.range v) = ⊤} where
  r u v := ElementaryOrientationEquiv I u.1 v.1
  iseqv := ⟨fun u ↦ .refl u.1, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Setoid relation characterization for `PaperLib.RingTheory.elementaryOrientationSetoid`. -/
@[simp, grind =] theorem elementaryOrientationSetoid_rel_iff {n : ℕ} {I : Ideal A}
    {u v : {v : Fin n → I.Cotangent // Submodule.span (A ⧸ I) (Set.range v) = ⊤}} :
    (elementaryOrientationSetoid A n I).r u v ↔ ElementaryOrientationEquiv I u.1 v.1 := by rfl

variable (A) in
/-- Setoid on generating `n`-tuples of `I.Cotangent` induced by
`PaperLib.RingTheory.SLOrientationEquiv`. -/
def slOrientationSetoid (n : ℕ) (I : Ideal A) :
    Setoid {v : Fin n → I.Cotangent // Submodule.span (A ⧸ I) (Set.range v) = ⊤} where
  r u v := SLOrientationEquiv I u.1 v.1
  iseqv := ⟨fun u ↦ .refl u.1, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Setoid relation characterization for `PaperLib.RingTheory.slOrientationSetoid`. -/
@[simp, grind =] theorem slOrientationSetoid_rel_iff {n : ℕ} {I : Ideal A}
    {u v : {v : Fin n → I.Cotangent // Submodule.span (A ⧸ I) (Set.range v) = ⊤}} :
    (slOrientationSetoid A n I).r u v ↔ SLOrientationEquiv I u.1 v.1 := by rfl

variable (A) in
/-- A **local orientation** of `I : Ideal A` in rank `n` modulo `TauCeti.elementarySubgroup`. -/
def LocalOrientation (n : ℕ) (I : Ideal A) : Type u :=
  Quotient (elementaryOrientationSetoid A n I)

variable (A) in
/-- A **special-linear local orientation** of `I : Ideal A` in rank `n` modulo
`Matrix.SpecialLinearGroup (Fin n) (A ⧸ I)`. -/
def DasLocalOrientation (n : ℕ) (I : Ideal A) : Type u :=
  Quotient (slOrientationSetoid A n I)

/-- Quotient class constructor for `PaperLib.RingTheory.LocalOrientation`. -/
def LocalOrientation.mk {n : ℕ} {I : Ideal A} (v : Fin n → I.Cotangent)
    (hv : Submodule.span (A ⧸ I) (Set.range v) = ⊤) : LocalOrientation A n I :=
  Quotient.mk (elementaryOrientationSetoid A n I) ⟨v, hv⟩

/-- Equality criterion in `PaperLib.RingTheory.LocalOrientation`. -/
@[simp, grind =] theorem LocalOrientation.mk_eq_mk_iff {n : ℕ} {I : Ideal A}
    {u v : Fin n → I.Cotangent} (hu : Submodule.span (A ⧸ I) (Set.range u) = ⊤)
    (hv : Submodule.span (A ⧸ I) (Set.range v) = ⊤) :
    LocalOrientation.mk u hu = LocalOrientation.mk v hv ↔ ElementaryOrientationEquiv I u v :=
  Quotient.eq

/-- Quotient induction principle for `PaperLib.RingTheory.LocalOrientation`. -/
@[elab_as_elim] theorem LocalOrientation.ind {n : ℕ} {I : Ideal A}
    {motive : LocalOrientation A n I → Prop}
    (hmk : ∀ (v : Fin n → I.Cotangent) (hv : Submodule.span (A ⧸ I) (Set.range v) = ⊤),
      motive (LocalOrientation.mk v hv)) (ω : LocalOrientation A n I) : motive ω :=
  Quotient.inductionOn ω fun ⟨v, hv⟩ ↦ hmk v hv

/-- `LocalOrientation A n I` is nonempty iff `I.Cotangent` is generated by `n` elements over
`A ⧸ I`. -/
theorem nonempty_localOrientation_iff {n : ℕ} {I : Ideal A} :
    Nonempty (LocalOrientation A n I) ↔
      ∃ v : Fin n → I.Cotangent, Submodule.span (A ⧸ I) (Set.range v) = ⊤ :=
  ⟨fun ⟨ω⟩ ↦ LocalOrientation.ind (fun v hv ↦ ⟨v, hv⟩) ω, fun ⟨v, hv⟩ ↦ ⟨.mk v hv⟩⟩

/-- Quotient class constructor for `PaperLib.RingTheory.DasLocalOrientation`. -/
def DasLocalOrientation.mk {n : ℕ} {I : Ideal A} (v : Fin n → I.Cotangent)
    (hv : Submodule.span (A ⧸ I) (Set.range v) = ⊤) : DasLocalOrientation A n I :=
  Quotient.mk (slOrientationSetoid A n I) ⟨v, hv⟩

/-- Equality criterion in `PaperLib.RingTheory.DasLocalOrientation`. -/
@[simp, grind =] theorem DasLocalOrientation.mk_eq_mk_iff {n : ℕ} {I : Ideal A}
    {u v : Fin n → I.Cotangent} (hu : Submodule.span (A ⧸ I) (Set.range u) = ⊤)
    (hv : Submodule.span (A ⧸ I) (Set.range v) = ⊤) :
    DasLocalOrientation.mk u hu = DasLocalOrientation.mk v hv ↔ SLOrientationEquiv I u v :=
  Quotient.eq

/-- Quotient induction principle for `PaperLib.RingTheory.DasLocalOrientation`. -/
@[elab_as_elim] theorem DasLocalOrientation.ind {n : ℕ} {I : Ideal A}
    {motive : DasLocalOrientation A n I → Prop}
    (hmk : ∀ (v : Fin n → I.Cotangent) (hv : Submodule.span (A ⧸ I) (Set.range v) = ⊤),
      motive (DasLocalOrientation.mk v hv)) (ω : DasLocalOrientation A n I) : motive ω :=
  Quotient.inductionOn ω fun ⟨v, hv⟩ ↦ hmk v hv

/-- `DasLocalOrientation A n I` is nonempty iff `I.Cotangent` is generated by `n` elements over
`A ⧸ I`. -/
theorem nonempty_dasLocalOrientation_iff {n : ℕ} {I : Ideal A} :
    Nonempty (DasLocalOrientation A n I) ↔
      ∃ v : Fin n → I.Cotangent, Submodule.span (A ⧸ I) (Set.range v) = ⊤ :=
  ⟨fun ⟨ω⟩ ↦ DasLocalOrientation.ind (fun v hv ↦ ⟨v, hv⟩) ω, fun ⟨v, hv⟩ ↦ ⟨.mk v hv⟩⟩

/-- Nonemptiness of `DasLocalOrientation A n I` is equivalent to nonemptiness of
`LocalOrientation A n I`. -/
theorem nonempty_dasLocalOrientation_iff_localOrientation {n : ℕ} {I : Ideal A} :
    Nonempty (DasLocalOrientation A n I) ↔ Nonempty (LocalOrientation A n I) :=
  nonempty_dasLocalOrientation_iff.trans nonempty_localOrientation_iff.symm

/-- Canonical comparison map `LocalOrientation A n I → DasLocalOrientation A n I`. -/
def LocalOrientation.toDas {n : ℕ} {I : Ideal A} (ω : LocalOrientation A n I) :
    DasLocalOrientation A n I :=
  Quotient.liftOn ω (fun v ↦ DasLocalOrientation.mk v.1 v.2) fun _ _ h ↦
    (DasLocalOrientation.mk_eq_mk_iff _ _).mpr h.slOrientationEquiv

/-- Action of `PaperLib.RingTheory.LocalOrientation.toDas` on quotient representatives. -/
@[simp, grind =] theorem LocalOrientation.toDas_mk {n : ℕ} {I : Ideal A} (v : Fin n → I.Cotangent)
    (hv : Submodule.span (A ⧸ I) (Set.range v) = ⊤) :
    (LocalOrientation.mk v hv).toDas = DasLocalOrientation.mk v hv := by rfl

/-- The canonical comparison map `PaperLib.RingTheory.LocalOrientation.toDas` is always
surjective. -/
theorem LocalOrientation.toDas_surjective {n : ℕ} {I : Ideal A} :
    Function.Surjective (LocalOrientation.toDas (A := A) (n := n) (I := I)) :=
  DasLocalOrientation.ind fun v hv ↦ ⟨LocalOrientation.mk v hv, LocalOrientation.toDas_mk v hv⟩

/-- Whenever `SL_n(A ⧸ I) ≤ E_n(A ⧸ I)`, `PaperLib.RingTheory.LocalOrientation.toDas` is
bijective. -/
theorem LocalOrientation.toDas_bijective_of_specialLinear_le_elementary {n : ℕ} {I : Ideal A}
    (hSK1 : ∀ s : Matrix.SpecialLinearGroup (Fin n) (A ⧸ I),
      Matrix.SpecialLinearGroup.toGL s ∈ elementarySubgroup (Fin n) (A ⧸ I)) :
    Function.Bijective (LocalOrientation.toDas (A := A) (n := n) (I := I)) := by
  refine ⟨LocalOrientation.ind fun u hu ↦ LocalOrientation.ind fun v hv h ↦ ?_,
    LocalOrientation.toDas_surjective⟩
  simp only [toDas_mk, DasLocalOrientation.mk_eq_mk_iff, LocalOrientation.mk_eq_mk_iff] at h ⊢
  exact (slOrientationEquiv_iff_elementaryOrientationEquiv_of_forall_mem hSK1).mp h

/-- At `n = 1`, `PaperLib.RingTheory.LocalOrientation.toDas` is unconditionally bijective. -/
theorem LocalOrientation.toDas_bijective_fin_one {I : Ideal A} :
    Function.Bijective (LocalOrientation.toDas (A := A) (n := 1) (I := I)) :=
  LocalOrientation.toDas_bijective_of_specialLinear_le_elementary
    toGL_mem_elementarySubgroup_fin_one

end ConormalOrientations

/-! ## Unconditional global liftability and comaximal product conormal restriction -/

section GlobalAndComaximal
variable {A : Type u} [CommRing A]

/-- If `a : Fin n → A` generates `∏ i ∈ s, f i`, then `a k ∈ f j` for every `j ∈ s`. -/
theorem mem_of_span_eq_prod {ι : Type*} {n : ℕ} {s : Finset ι} {f : ι → Ideal A} {a : Fin n → A}
    (ha : Ideal.span (Set.range a) = ∏ i ∈ s, f i) {j : ι} (hj : j ∈ s) (k : Fin n) :
    a k ∈ f j := by
  classical
  have hmem : a k ∈ ∏ i ∈ s, f i := ha ▸ Ideal.subset_span (Set.mem_range_self k)
  rw [← Finset.mul_prod_erase s f hj] at hmem; exact Ideal.mul_le_left hmem

/-- If `a : Fin n → A` generates `∏ I ∈ S, I`, then `a k ∈ J` for every `J ∈ S`. -/
theorem mem_of_span_eq_prod_of_mem {n : ℕ} {S : Finset (Ideal A)} {a : Fin n → A}
    (ha : Ideal.span (Set.range a) = ∏ I ∈ S, I) {J : Ideal A} (hJ : J ∈ S) (k : Fin n) :
    a k ∈ J := mem_of_span_eq_prod ha hJ k

/-- Indexed-family comaximal product conormal restriction on each factor `j ∈ s`. -/
theorem span_toCotangent_eq_top_of_span_eq_prod_coprime_family {ι : Type*} {n : ℕ} {s : Finset ι}
    {f : ι → Ideal A} (hs : ∀ i₁ ∈ s, ∀ i₂ ∈ s, i₁ ≠ i₂ → IsCoprime (f i₁) (f i₂))
    {a : Fin n → A} (ha : Ideal.span (Set.range a) = ∏ i ∈ s, f i) {j : ι} (hj : j ∈ s) :
    Submodule.span (A ⧸ f j)
      (Set.range fun k ↦ (f j).toCotangent ⟨a k, mem_of_span_eq_prod ha hj k⟩) = ⊤ := by
  classical
  let K : Ideal A := ∏ i ∈ s.erase j, f i
  have hprod : ∏ i ∈ s, f i = f j * K := (Finset.mul_prod_erase s f hj).symm
  have hcop : IsCoprime (f j) K := IsCoprime.prod_right fun i hi ↦
    hs j hj i (Finset.mem_of_mem_erase hi) (Finset.mem_erase.mp hi).1.symm
  obtain ⟨u, hu, v, hv, huv⟩ := Ideal.isCoprime_iff_exists.mp hcop
  rw [eq_top_iff]; rintro z -
  obtain ⟨⟨y, hy⟩, rfl⟩ := (f j).toCotangent_surjective z
  have hyv : y * v ∈ Ideal.span (Set.range a) := by rw [ha, hprod]; exact Ideal.mul_mem_mul hy hv
  rw [← Ideal.submodule_span_eq, Finsupp.mem_span_range_iff_exists_finsupp] at hyv
  obtain ⟨c, hc⟩ := hyv
  have hsum_eq : ∑ k : Fin n, c k * a k = y * v := by simpa [Finsupp.sum_fintype] using hc
  have hmem_sum : ∑ k : Fin n, c k * a k ∈ f j :=
    Submodule.sum_mem (f j) fun k _ ↦ Ideal.mul_mem_left (f j) (c k) (mem_of_span_eq_prod ha hj k)
  have hcot_eq : (f j).toCotangent ⟨y, hy⟩ =
      (f j).toCotangent ⟨∑ k : Fin n, c k * a k, hmem_sum⟩ := by
    rw [(f j).toCotangent_eq]
    have hdiff : (y : A) - ∑ k : Fin n, c k * a k = y * u := by
      calc y - ∑ k : Fin n, c k * a k = y * (u + v) - y * v := by rw [huv, mul_one, hsum_eq]
        _ = y * u := by ring
    rw [Subtype.coe_mk, Subtype.coe_mk, hdiff, pow_two]; exact Ideal.mul_mem_mul hy hu
  have hsub : (⟨∑ k : Fin n, c k * a k, hmem_sum⟩ : f j) =
      ∑ k : Fin n, c k • (⟨a k, mem_of_span_eq_prod ha hj k⟩ : f j) := by ext; simp [smul_eq_mul]
  rw [hcot_eq, hsub, map_sum]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  rw [map_smul, ← IsScalarTower.algebraMap_smul (A ⧸ f j) (c k)]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))

/-- **Comaximal product conormal restriction**: if `S : Finset (Ideal A)` is pairwise coprime and
`Ideal.span (Set.range a) = ∏ I ∈ S, I`, then `fun k ↦ J.toCotangent ⟨a k, ...⟩` spans
`J.Cotangent` over `A ⧸ J` for every `J ∈ S`. -/
theorem span_toCotangent_eq_top_of_span_eq_prod_coprime {n : ℕ} {S : Finset (Ideal A)}
    (hS : ∀ J₁ ∈ S, ∀ J₂ ∈ S, J₁ ≠ J₂ → IsCoprime J₁ J₂) {a : Fin n → A}
    (ha : Ideal.span (Set.range a) = ∏ I ∈ S, I) {J : Ideal A} (hJ : J ∈ S) :
    Submodule.span (A ⧸ J)
      (Set.range fun k ↦ J.toCotangent ⟨a k, mem_of_span_eq_prod_of_mem ha hJ k⟩) = ⊤ :=
  span_toCotangent_eq_top_of_span_eq_prod_coprime_family hS ha hJ

/-- Intersection form of comaximal conormal restriction (`span (range a) = ⨅ I ∈ S, I`). -/
theorem span_toCotangent_eq_top_of_span_eq_iInf_coprime {n : ℕ} {S : Finset (Ideal A)}
    (hS : ∀ J₁ ∈ S, ∀ J₂ ∈ S, J₁ ≠ J₂ → IsCoprime J₁ J₂) {a : Fin n → A}
    (ha : Ideal.span (Set.range a) = ⨅ I ∈ S, I) {J : Ideal A} (hJ : J ∈ S) :
    Submodule.span (A ⧸ J)
      (Set.range fun k ↦ J.toCotangent
        ⟨a k, (Ideal.mem_iInf.mp (ha ▸ Ideal.subset_span (Set.mem_range_self k)) J) |>
          Ideal.mem_iInf.mp <| hJ⟩) = ⊤ := by
  have hpair : (S : Set (Ideal A)).Pairwise IsCoprime := hS
  exact span_toCotangent_eq_top_of_span_eq_prod_coprime hS
    (ha.trans (Ideal.prod_eq_iInf_of_pairwise_isCoprime hpair).symm) hJ

/-- Singleton global-generator specialization: if `Ideal.span (Set.range a) = I`, then
`fun k ↦ I.toCotangent ⟨a k, ...⟩` spans `I.Cotangent` over `A ⧸ I`. -/
theorem span_toCotangent_eq_top_of_span_eq {n : ℕ} {I : Ideal A} {a : Fin n → A}
    (ha : Ideal.span (Set.range a) = I) :
    Submodule.span (A ⧸ I)
      (Set.range fun k ↦ I.toCotangent
        ⟨a k, ha ▸ Ideal.subset_span (Set.mem_range_self k)⟩) = ⊤ := by
  have ha' : Ideal.span (Set.range a) = ∏ J ∈ ({I} : Finset (Ideal A)), J := by simpa using ha
  exact span_toCotangent_eq_top_of_span_eq_prod_coprime
    (fun _ h₁ _ h₂ hne ↦ False.elim (hne ((Finset.mem_singleton.mp h₁).trans
      (Finset.mem_singleton.mp h₂).symm))) ha' (Finset.mem_singleton_self I)

/-- A conormal tuple `v : Fin n → I.Cotangent` is **globally liftable** if it lifts to a global
generating tuple `a : Fin n → A` of `I`. -/
def IsGloballyLiftableConormal {n : ℕ} (I : Ideal A) (v : Fin n → I.Cotangent) : Prop :=
  ∃ (a : Fin n → A) (ha : Ideal.span (Set.range a) = I),
    ∀ k : Fin n, I.toCotangent ⟨a k, ha ▸ Ideal.subset_span (Set.mem_range_self k)⟩ = v k

/-- Definitional equality for `PaperLib.RingTheory.IsGloballyLiftableConormal`. -/
theorem isGloballyLiftableConormal_def {n : ℕ} (I : Ideal A) (v : Fin n → I.Cotangent) :
    IsGloballyLiftableConormal I v = ∃ (a : Fin n → A) (ha : Ideal.span (Set.range a) = I),
      ∀ k : Fin n, I.toCotangent ⟨a k, ha ▸ Ideal.subset_span (Set.mem_range_self k)⟩ = v k := by
  rfl

/-- Characterization of `PaperLib.RingTheory.IsGloballyLiftableConormal` by global `n`-generator
tuples of `I`. -/
@[grind =] theorem isGloballyLiftableConormal_iff {n : ℕ} {I : Ideal A}
    {v : Fin n → I.Cotangent} :
    IsGloballyLiftableConormal I v ↔ ∃ (a : Fin n → A) (ha : Ideal.span (Set.range a) = I),
      ∀ k : Fin n, I.toCotangent ⟨a k, ha ▸ Ideal.subset_span (Set.mem_range_self k)⟩ = v k := by
  rfl

private lemma span_range_vecMul_le {n : ℕ} (a : Fin n → A) (M : Matrix (Fin n) (Fin n) A) :
    Ideal.span (Set.range (Matrix.vecMul a M)) ≤ Ideal.span (Set.range a) := by
  rw [Ideal.span_le]; rintro _ ⟨j, rfl⟩
  simp only [Matrix.vecMul, dotProduct, SetLike.mem_coe]
  exact Submodule.sum_mem _ fun i _ ↦
    Ideal.mul_mem_right (M i j) _ (Ideal.subset_span (Set.mem_range_self i))

private lemma span_range_vecMul_gl {n : ℕ} (a : Fin n → A) (G : GL (Fin n) A) :
    Ideal.span (Set.range (Matrix.vecMul a (G : Matrix (Fin n) (Fin n) A))) =
      Ideal.span (Set.range a) := by
  refine le_antisymm (span_range_vecMul_le a ↑G) ?_
  have hinv : Matrix.vecMul (Matrix.vecMul a (G : Matrix (Fin n) (Fin n) A))
      ((G⁻¹ : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) = a := by
    rw [Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one]
  simpa [hinv] using span_range_vecMul_le (Matrix.vecMul a (G : Matrix (Fin n) (Fin n) A))
    ((G⁻¹ : GL (Fin n) A) : Matrix (Fin n) (Fin n) A)

/-- **Unconditional elementary invariance of global liftability** over every commutative ring `A`
and every `n : ℕ`. -/
theorem ElementaryOrientationEquiv.isGloballyLiftableConormal_iff {n : ℕ} {I : Ideal A}
    {u v : Fin n → I.Cotangent} (h : ElementaryOrientationEquiv I u v) :
    IsGloballyLiftableConormal I u ↔ IsGloballyLiftableConormal I v := by
  have forward {x y : Fin n → I.Cotangent} (hxy : ElementaryOrientationEquiv I x y)
      (hx : IsGloballyLiftableConormal I x) : IsGloballyLiftableConormal I y := by
    obtain ⟨g, hg, rfl⟩ := hxy; obtain ⟨a, ha, hax⟩ := hx
    obtain ⟨G, _, hG⟩ := exists_mem_elementarySubgroup_map_eq
      (Ideal.Quotient.mk_surjective (I := I)) hg
    let b : Fin n → A := Matrix.vecMul a (G : Matrix (Fin n) (Fin n) A)
    have hb : Ideal.span (Set.range b) = I := (span_range_vecMul_gl a G).trans ha
    refine ⟨b, hb, fun j ↦ ?_⟩
    have hbj : (⟨b j, hb ▸ Ideal.subset_span (Set.mem_range_self j)⟩ : I) =
        ∑ i : Fin n, (G : Matrix (Fin n) (Fin n) A) i j •
          (⟨a i, ha ▸ Ideal.subset_span (Set.mem_range_self i)⟩ : I) := by
      ext; simp [b, Matrix.vecMul, dotProduct, mul_comm]
    have hmat := congrArg (fun M : GL (Fin n) (A ⧸ I) ↦ (M : Matrix (Fin n) (Fin n) (A ⧸ I))) hG
    have hentry : ∀ i : Fin n, Ideal.Quotient.mk I ((G : Matrix (Fin n) (Fin n) A) i j) =
        (g : Matrix (Fin n) (Fin n) (A ⧸ I)) i j := fun i ↦ by
      simpa [Matrix.GeneralLinearGroup.map] using congrFun (congrFun hmat i) j
    rw [hbj, map_sum, vecSMul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hax i, ← IsScalarTower.algebraMap_smul (A ⧸ I), Ideal.Quotient.algebraMap_eq,
      hentry i]
  exact ⟨forward h, forward h.symm⟩

/-- A local orientation `ω : LocalOrientation A n I` is **global** if its representatives lift to
global `n`-generator tuples of `I` in `A`. -/
def LocalOrientation.IsGlobal {n : ℕ} {I : Ideal A} (ω : LocalOrientation A n I) : Prop :=
  Quotient.liftOn ω (fun v ↦ IsGloballyLiftableConormal I v.1) fun _ _ h ↦
    propext h.isGloballyLiftableConormal_iff

/-- Global liftability of a quotient class `LocalOrientation.mk v hv` reduces to
`IsGloballyLiftableConormal I v`. -/
@[simp, grind =] theorem LocalOrientation.isGlobal_mk_iff {n : ℕ} {I : Ideal A}
    (v : Fin n → I.Cotangent) (hv : Submodule.span (A ⧸ I) (Set.range v) = ⊤) :
    (LocalOrientation.mk v hv).IsGlobal ↔ IsGloballyLiftableConormal I v := by rfl

/-- Local orientation of `I` induced by `a : Fin n → A` with `Ideal.span (Set.range a) = I`. -/
def LocalOrientation.ofGlobalGen {n : ℕ} {I : Ideal A} (a : Fin n → A)
    (ha : Ideal.span (Set.range a) = I) : LocalOrientation A n I :=
  LocalOrientation.mk (fun k ↦ I.toCotangent ⟨a k, ha ▸ Ideal.subset_span (Set.mem_range_self k)⟩)
    (span_toCotangent_eq_top_of_span_eq ha)

/-- Definitional equality for `PaperLib.RingTheory.LocalOrientation.ofGlobalGen`. -/
theorem LocalOrientation.ofGlobalGen_def {n : ℕ} {I : Ideal A} (a : Fin n → A)
    (ha : Ideal.span (Set.range a) = I) :
    LocalOrientation.ofGlobalGen a ha = LocalOrientation.mk
      (fun k ↦ I.toCotangent ⟨a k, ha ▸ Ideal.subset_span (Set.mem_range_self k)⟩)
      (span_toCotangent_eq_top_of_span_eq ha) := by rfl

/-- Every orientation constructed via `LocalOrientation.ofGlobalGen` is global. -/
theorem LocalOrientation.isGlobal_ofGlobalGen {n : ℕ} {I : Ideal A} (a : Fin n → A)
    (ha : Ideal.span (Set.range a) = I) : (LocalOrientation.ofGlobalGen a ha).IsGlobal := by
  rw [ofGlobalGen_def, isGlobal_mk_iff, isGloballyLiftableConormal_iff]; exact ⟨a, ha, fun _ ↦ rfl⟩

/-- `ω.IsGlobal` holds iff `ω = LocalOrientation.ofGlobalGen a ha` for some generators `a`. -/
theorem LocalOrientation.isGlobal_iff_exists_ofGlobalGen {n : ℕ} {I : Ideal A}
    {ω : LocalOrientation A n I} :
    ω.IsGlobal ↔ ∃ (a : Fin n → A) (ha : Ideal.span (Set.range a) = I),
      LocalOrientation.ofGlobalGen a ha = ω := by
  refine LocalOrientation.ind (fun v hv ↦ ?_) ω
  simp only [isGlobal_mk_iff, isGloballyLiftableConormal_iff, ofGlobalGen_def, mk_eq_mk_iff]
  exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, by rw [funext h]⟩,
    fun ⟨a, ha, h⟩ ↦ h.isGloballyLiftableConormal_iff.mp ⟨a, ha, fun _ ↦ rfl⟩⟩

/-- Special-linear local orientation of `I` induced by `a : Fin n → A` generating `I`. -/
def DasLocalOrientation.ofGlobalGen {n : ℕ} {I : Ideal A} (a : Fin n → A)
    (ha : Ideal.span (Set.range a) = I) : DasLocalOrientation A n I :=
  DasLocalOrientation.mk
    (fun k ↦ I.toCotangent ⟨a k, ha ▸ Ideal.subset_span (Set.mem_range_self k)⟩)
    (span_toCotangent_eq_top_of_span_eq ha)

/-- Definitional equality for `PaperLib.RingTheory.DasLocalOrientation.ofGlobalGen`. -/
theorem DasLocalOrientation.ofGlobalGen_def {n : ℕ} {I : Ideal A} (a : Fin n → A)
    (ha : Ideal.span (Set.range a) = I) :
    DasLocalOrientation.ofGlobalGen a ha = DasLocalOrientation.mk
      (fun k ↦ I.toCotangent ⟨a k, ha ▸ Ideal.subset_span (Set.mem_range_self k)⟩)
      (span_toCotangent_eq_top_of_span_eq ha) := by rfl

/-- Mapping `LocalOrientation.ofGlobalGen` via `toDas` yields `DasLocalOrientation.ofGlobalGen`. -/
@[simp, grind =] theorem LocalOrientation.toDas_ofGlobalGen {n : ℕ} {I : Ideal A} (a : Fin n → A)
    (ha : Ideal.span (Set.range a) = I) :
    (LocalOrientation.ofGlobalGen a ha).toDas = DasLocalOrientation.ofGlobalGen a ha := by rfl

/-- Restricted `LocalOrientation` on a factor `f j` (`j ∈ s`) of a coprime ideal product. -/
def LocalOrientation.ofCoprimeProd {ι : Type*} {n : ℕ} {s : Finset ι} {f : ι → Ideal A}
    (hs : ∀ i₁ ∈ s, ∀ i₂ ∈ s, i₁ ≠ i₂ → IsCoprime (f i₁) (f i₂)) {a : Fin n → A}
    (ha : Ideal.span (Set.range a) = ∏ i ∈ s, f i) {j : ι} (hj : j ∈ s) :
    LocalOrientation A n (f j) :=
  LocalOrientation.mk (fun k ↦ (f j).toCotangent ⟨a k, mem_of_span_eq_prod ha hj k⟩)
    (span_toCotangent_eq_top_of_span_eq_prod_coprime_family hs ha hj)

/-- Restricted `DasLocalOrientation` on a factor `f j` (`j ∈ s`) of a coprime ideal product. -/
def DasLocalOrientation.ofCoprimeProd {ι : Type*} {n : ℕ} {s : Finset ι} {f : ι → Ideal A}
    (hs : ∀ i₁ ∈ s, ∀ i₂ ∈ s, i₁ ≠ i₂ → IsCoprime (f i₁) (f i₂)) {a : Fin n → A}
    (ha : Ideal.span (Set.range a) = ∏ i ∈ s, f i) {j : ι} (hj : j ∈ s) :
    DasLocalOrientation A n (f j) :=
  DasLocalOrientation.mk (fun k ↦ (f j).toCotangent ⟨a k, mem_of_span_eq_prod ha hj k⟩)
    (span_toCotangent_eq_top_of_span_eq_prod_coprime_family hs ha hj)

/-- Mapping `LocalOrientation.ofCoprimeProd` via `toDas` yields
`DasLocalOrientation.ofCoprimeProd`. -/
@[simp, grind =] theorem LocalOrientation.toDas_ofCoprimeProd {ι : Type*} {n : ℕ} {s : Finset ι}
    {f : ι → Ideal A} (hs : ∀ i₁ ∈ s, ∀ i₂ ∈ s, i₁ ≠ i₂ → IsCoprime (f i₁) (f i₂)) {a : Fin n → A}
    (ha : Ideal.span (Set.range a) = ∏ i ∈ s, f i) {j : ι} (hj : j ∈ s) :
    (LocalOrientation.ofCoprimeProd hs ha hj).toDas =
      DasLocalOrientation.ofCoprimeProd hs ha hj := by rfl

/-- On a singleton coprime family, `LocalOrientation.ofCoprimeProd` equals `ofGlobalGen`. -/
@[simp, grind =] theorem LocalOrientation.ofCoprimeProd_singleton {ι : Type*} {n : ℕ}
    {f : ι → Ideal A} {i : ι}
    (hs : ∀ i₁ ∈ ({i} : Finset ι), ∀ i₂ ∈ ({i} : Finset ι), i₁ ≠ i₂ → IsCoprime (f i₁) (f i₂))
    {a : Fin n → A} (ha : Ideal.span (Set.range a) = ∏ x ∈ ({i} : Finset ι), f x) :
    LocalOrientation.ofCoprimeProd hs ha (Finset.mem_singleton_self i) =
      LocalOrientation.ofGlobalGen a (ha.trans (Finset.prod_singleton f i)) := by rfl

/-- On a singleton coprime family, `DasLocalOrientation.ofCoprimeProd` equals `ofGlobalGen`. -/
@[simp, grind =] theorem DasLocalOrientation.ofCoprimeProd_singleton {ι : Type*} {n : ℕ}
    {f : ι → Ideal A} {i : ι}
    (hs : ∀ i₁ ∈ ({i} : Finset ι), ∀ i₂ ∈ ({i} : Finset ι), i₁ ≠ i₂ → IsCoprime (f i₁) (f i₂))
    {a : Fin n → A} (ha : Ideal.span (Set.range a) = ∏ x ∈ ({i} : Finset ι), f x) :
    DasLocalOrientation.ofCoprimeProd hs ha (Finset.mem_singleton_self i) =
      DasLocalOrientation.ofGlobalGen a (ha.trans (Finset.prod_singleton f i)) := by rfl

end GlobalAndComaximal

/-! ## Admissible ideals and Bhatwadekar–Sridharan / Das Euler class groups -/

section EulerClassGroup
variable (A : Type u) [CommRing A]

/-- An ideal `I : Ideal A` is an **admissible Euler ideal** of height `n` if `I ≠ ⊤`,
`I.height = n`, `PrimeSpectrum (A ⧸ I)` is connected, and `LocalOrientation A n I` is nonempty. -/
def IsAdmissibleEulerIdeal (n : ℕ) (I : Ideal A) : Prop :=
  I ≠ ⊤ ∧ I.height = n ∧ ConnectedSpace (PrimeSpectrum (A ⧸ I)) ∧ Nonempty (LocalOrientation A n I)

/-- Definitional equality for `PaperLib.RingTheory.IsAdmissibleEulerIdeal`. -/
theorem isAdmissibleEulerIdeal_def (n : ℕ) (I : Ideal A) :
    IsAdmissibleEulerIdeal A n I = (I ≠ ⊤ ∧ I.height = n ∧
      ConnectedSpace (PrimeSpectrum (A ⧸ I)) ∧ Nonempty (LocalOrientation A n I)) := by rfl

variable {A}

/-- Equivalence characterization of `PaperLib.RingTheory.IsAdmissibleEulerIdeal`. -/
@[grind =] theorem isAdmissibleEulerIdeal_iff {n : ℕ} {I : Ideal A} :
    IsAdmissibleEulerIdeal A n I ↔ I ≠ ⊤ ∧ I.height = n ∧
      ConnectedSpace (PrimeSpectrum (A ⧸ I)) ∧ Nonempty (LocalOrientation A n I) := by rfl

/-- An admissible Euler ideal `I` is proper (`I ≠ ⊤`). -/
theorem IsAdmissibleEulerIdeal.ne_top {n : ℕ} {I : Ideal A}
    (h : IsAdmissibleEulerIdeal A n I) : I ≠ ⊤ := h.1

/-- An admissible Euler ideal `I` of height `n` satisfies `I.height = n`. -/
theorem IsAdmissibleEulerIdeal.height_eq {n : ℕ} {I : Ideal A}
    (h : IsAdmissibleEulerIdeal A n I) : I.height = n := h.2.1

/-- An admissible Euler ideal `I` has connected quotient spectrum `PrimeSpectrum (A ⧸ I)`. -/
theorem IsAdmissibleEulerIdeal.connectedSpace {n : ℕ} {I : Ideal A}
    (h : IsAdmissibleEulerIdeal A n I) : ConnectedSpace (PrimeSpectrum (A ⧸ I)) := h.2.2.1

/-- An admissible Euler ideal `I` of height `n` admits at least one local orientation. -/
theorem IsAdmissibleEulerIdeal.nonempty_localOrientation {n : ℕ} {I : Ideal A}
    (h : IsAdmissibleEulerIdeal A n I) : Nonempty (LocalOrientation A n I) := h.2.2.2

/-- Constructor for `PaperLib.RingTheory.IsAdmissibleEulerIdeal`. -/
theorem IsAdmissibleEulerIdeal.mk {n : ℕ} {I : Ideal A} (hne : I ≠ ⊤) (hht : I.height = n)
    (hconn : ConnectedSpace (PrimeSpectrum (A ⧸ I)))
    (hor : Nonempty (LocalOrientation A n I)) : IsAdmissibleEulerIdeal A n I :=
  ⟨hne, hht, hconn, hor⟩

/-- Every prime ideal `I` of height `n` with `Nonempty (LocalOrientation A n I)` is admissible. -/
theorem isAdmissibleEulerIdeal_of_isPrime {n : ℕ} {I : Ideal A} [I.IsPrime] (hht : I.height = n)
    (hor : Nonempty (LocalOrientation A n I)) : IsAdmissibleEulerIdeal A n I := by
  have : IsDomain (A ⧸ I) := (Ideal.Quotient.isDomain_iff_prime I).mpr inferInstance
  exact IsAdmissibleEulerIdeal.mk (Ideal.IsPrime.ne_top ‹_›) hht inferInstance hor

variable (A)

/-- Global-orientation relation subgroup generated by comaximal-product orientation sums. -/
def eulerGlobalSubgroup (n : ℕ) :
    AddSubgroup (FreeAbelianGroup
      (Σ I : {I : Ideal A // IsAdmissibleEulerIdeal A n I}, LocalOrientation A n I.1)) :=
  AddSubgroup.closure
    {z | ∃ (S : Finset {I : Ideal A // IsAdmissibleEulerIdeal A n I})
        (hS : ∀ J₁ ∈ S, ∀ J₂ ∈ S, J₁ ≠ J₂ → IsCoprime J₁.1 J₂.1) (a : Fin n → A)
        (ha : Ideal.span (Set.range a) = ∏ J ∈ S, J.1),
      ∑ J ∈ S.attach, FreeAbelianGroup.of ⟨J.1, LocalOrientation.ofCoprimeProd hS ha J.2⟩ = z}

/-- Definitional equality for `PaperLib.RingTheory.eulerGlobalSubgroup`. -/
theorem eulerGlobalSubgroup_def (n : ℕ) :
    eulerGlobalSubgroup A n = AddSubgroup.closure
      {z | ∃ (S : Finset {I : Ideal A // IsAdmissibleEulerIdeal A n I})
          (hS : ∀ J₁ ∈ S, ∀ J₂ ∈ S, J₁ ≠ J₂ → IsCoprime J₁.1 J₂.1) (a : Fin n → A)
          (ha : Ideal.span (Set.range a) = ∏ J ∈ S, J.1),
        ∑ J ∈ S.attach, FreeAbelianGroup.of ⟨J.1, LocalOrientation.ofCoprimeProd hS ha J.2⟩ = z} :=
  by rfl

/-- The **`n`-th Bhatwadekar–Sridharan Euler class group** `EulerClassGroup A n`. -/
def EulerClassGroup (n : ℕ) : Type u :=
  FreeAbelianGroup
      (Σ I : {I : Ideal A // IsAdmissibleEulerIdeal A n I}, LocalOrientation A n I.1) ⧸
    eulerGlobalSubgroup A n
deriving Inhabited, AddCommGroup

/-- Global-orientation relation subgroup for `DasLocalOrientation` on admissible ideals. -/
def dasEulerGlobalSubgroup (n : ℕ) :
    AddSubgroup (FreeAbelianGroup
      (Σ I : {I : Ideal A // IsAdmissibleEulerIdeal A n I}, DasLocalOrientation A n I.1)) :=
  AddSubgroup.closure
    {z | ∃ (S : Finset {I : Ideal A // IsAdmissibleEulerIdeal A n I})
        (hS : ∀ J₁ ∈ S, ∀ J₂ ∈ S, J₁ ≠ J₂ → IsCoprime J₁.1 J₂.1) (a : Fin n → A)
        (ha : Ideal.span (Set.range a) = ∏ J ∈ S, J.1),
      ∑ J ∈ S.attach, FreeAbelianGroup.of ⟨J.1, DasLocalOrientation.ofCoprimeProd hS ha J.2⟩ = z}

/-- Definitional equality for `PaperLib.RingTheory.dasEulerGlobalSubgroup`. -/
theorem dasEulerGlobalSubgroup_def (n : ℕ) :
    dasEulerGlobalSubgroup A n = AddSubgroup.closure
      {z | ∃ (S : Finset {I : Ideal A // IsAdmissibleEulerIdeal A n I})
          (hS : ∀ J₁ ∈ S, ∀ J₂ ∈ S, J₁ ≠ J₂ → IsCoprime J₁.1 J₂.1) (a : Fin n → A)
          (ha : Ideal.span (Set.range a) = ∏ J ∈ S, J.1),
        ∑ J ∈ S.attach,
          FreeAbelianGroup.of ⟨J.1, DasLocalOrientation.ofCoprimeProd hS ha J.2⟩ = z} := by rfl

/-- The **`n`-th special-linear (Das) Euler class group** `DasEulerClassGroup A n`. -/
def DasEulerClassGroup (n : ℕ) : Type u :=
  FreeAbelianGroup
      (Σ I : {I : Ideal A // IsAdmissibleEulerIdeal A n I}, DasLocalOrientation A n I.1) ⧸
    dasEulerGlobalSubgroup A n
deriving Inhabited, AddCommGroup

variable {A}

private def eulerMkHom (n : ℕ) :
    FreeAbelianGroup
      (Σ I : {I : Ideal A // IsAdmissibleEulerIdeal A n I}, LocalOrientation A n I.1) →+
        EulerClassGroup A n := QuotientAddGroup.mk' (eulerGlobalSubgroup A n)

private def dasEulerMkHom (n : ℕ) :
    FreeAbelianGroup
      (Σ I : {I : Ideal A // IsAdmissibleEulerIdeal A n I}, DasLocalOrientation A n I.1) →+
        DasEulerClassGroup A n := QuotientAddGroup.mk' (dasEulerGlobalSubgroup A n)

/-- Class `[I, ω]` in `PaperLib.RingTheory.EulerClassGroup A n` of an oriented admissible
ideal. -/
def EulerClassGroup.of {n : ℕ} (I : {I : Ideal A // IsAdmissibleEulerIdeal A n I})
    (ω : LocalOrientation A n I.1) : EulerClassGroup A n :=
  eulerMkHom n (FreeAbelianGroup.of ⟨I, ω⟩)

/-- Additive induction principle for `PaperLib.RingTheory.EulerClassGroup`. -/
@[elab_as_elim] theorem EulerClassGroup.induction_on {n : ℕ} {motive : EulerClassGroup A n → Prop}
    (x : EulerClassGroup A n) (zero : motive 0)
    (of : ∀ (I : {I : Ideal A // IsAdmissibleEulerIdeal A n I}) (ω : LocalOrientation A n I.1),
      motive (EulerClassGroup.of I ω))
    (neg : ∀ x, motive x → motive (-x)) (add : ∀ x y, motive x → motive y → motive (x + y)) :
    motive x := by
  obtain ⟨z, rfl⟩ : ∃ z, eulerMkHom n z = x := QuotientAddGroup.mk'_surjective _ x
  induction z using FreeAbelianGroup.induction_on with
  | zero => simpa only [map_zero] using zero
  | of p => exact of p.1 p.2
  | neg _ ih => rw [map_neg]; exact neg _ ih
  | add _ _ ih₁ ih₂ => rw [map_add]; exact add _ _ ih₁ ih₂

/-- Every comaximal-product global orientation cycle vanishes in
`PaperLib.RingTheory.EulerClassGroup A n`. -/
theorem EulerClassGroup.sum_ofCoprimeProd_eq_zero {n : ℕ}
    (S : Finset {I : Ideal A // IsAdmissibleEulerIdeal A n I})
    (hS : ∀ J₁ ∈ S, ∀ J₂ ∈ S, J₁ ≠ J₂ → IsCoprime J₁.1 J₂.1) (a : Fin n → A)
    (ha : Ideal.span (Set.range a) = ∏ J ∈ S, J.1) :
    ∑ J ∈ S.attach, EulerClassGroup.of J.1 (LocalOrientation.ofCoprimeProd hS ha J.2) = 0 := by
  change ∑ J ∈ S.attach,
      eulerMkHom n (FreeAbelianGroup.of ⟨J.1, LocalOrientation.ofCoprimeProd hS ha J.2⟩) = 0
  rw [← map_sum]
  exact (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure ⟨S, hS, a, ha, rfl⟩)

/-- Every singleton global orientation `[I, ω(a)]` vanishes in
`PaperLib.RingTheory.EulerClassGroup A n`. -/
@[simp, grind =] theorem EulerClassGroup.of_ofGlobalGen_eq_zero {n : ℕ}
    (I : {I : Ideal A // IsAdmissibleEulerIdeal A n I}) (a : Fin n → A)
    (ha : Ideal.span (Set.range a) = I.1) :
    EulerClassGroup.of I (LocalOrientation.ofGlobalGen a ha) = 0 := by
  have hS : ∀ J₁ ∈ ({I} : Finset _), ∀ J₂ ∈ ({I} : Finset _), J₁ ≠ J₂ → IsCoprime J₁.1 J₂.1 :=
    fun _ h₁ _ h₂ hne ↦ False.elim (hne ((Finset.mem_singleton.mp h₁).trans
      (Finset.mem_singleton.mp h₂).symm))
  have ha' : Ideal.span (Set.range a) = ∏ J ∈ ({I} : Finset _), J.1 := by simpa using ha
  have hatt : ({I} : Finset _).attach = {⟨I, Finset.mem_singleton_self I⟩} := by
    ext ⟨J, hJ⟩; simp [Finset.mem_singleton.mp hJ]
  have hsum := EulerClassGroup.sum_ofCoprimeProd_eq_zero ({I} : Finset _) hS a ha'
  rw [hatt, Finset.sum_singleton] at hsum; simpa using hsum

/-- If `ω : LocalOrientation A n I.1` is global, then `[I, ω] = 0` in `EulerClassGroup A n`. -/
theorem EulerClassGroup.of_eq_zero_of_isGlobal {n : ℕ}
    (I : {I : Ideal A // IsAdmissibleEulerIdeal A n I}) {ω : LocalOrientation A n I.1}
    (hω : ω.IsGlobal) : EulerClassGroup.of I ω = 0 := by
  obtain ⟨a, ha, rfl⟩ := LocalOrientation.isGlobal_iff_exists_ofGlobalGen.mp hω
  exact EulerClassGroup.of_ofGlobalGen_eq_zero I a ha

private lemma eulerGlobalSubgroup_le_ker {n : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (f : (I : {I : Ideal A // IsAdmissibleEulerIdeal A n I}) → LocalOrientation A n I.1 → Γ)
    (hf : ∀ (S : Finset {I : Ideal A // IsAdmissibleEulerIdeal A n I})
        (hS : ∀ J₁ ∈ S, ∀ J₂ ∈ S, J₁ ≠ J₂ → IsCoprime J₁.1 J₂.1) (a : Fin n → A)
        (ha : Ideal.span (Set.range a) = ∏ J ∈ S, J.1),
      ∑ J ∈ S.attach, f J.1 (LocalOrientation.ofCoprimeProd hS ha J.2) = 0) :
    eulerGlobalSubgroup A n ≤ (FreeAbelianGroup.lift fun p ↦ f p.1 p.2).ker := by
  rw [eulerGlobalSubgroup_def, AddSubgroup.closure_le]; rintro _ ⟨S, hS, a, ha, rfl⟩
  rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sum]; simp only [FreeAbelianGroup.lift_apply_of]
  exact hf S hS a ha

/-- Universal homomorphic lift from `PaperLib.RingTheory.EulerClassGroup A n` to any
`AddCommGroup Γ`. -/
def EulerClassGroup.lift {n : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (f : (I : {I : Ideal A // IsAdmissibleEulerIdeal A n I}) → LocalOrientation A n I.1 → Γ)
    (hf : ∀ (S : Finset {I : Ideal A // IsAdmissibleEulerIdeal A n I})
        (hS : ∀ J₁ ∈ S, ∀ J₂ ∈ S, J₁ ≠ J₂ → IsCoprime J₁.1 J₂.1) (a : Fin n → A)
        (ha : Ideal.span (Set.range a) = ∏ J ∈ S, J.1),
      ∑ J ∈ S.attach, f J.1 (LocalOrientation.ofCoprimeProd hS ha J.2) = 0) :
    EulerClassGroup A n →+ Γ :=
  QuotientAddGroup.lift (eulerGlobalSubgroup A n) (FreeAbelianGroup.lift fun p ↦ f p.1 p.2)
    (eulerGlobalSubgroup_le_ker f hf)

/-- Evaluation of `PaperLib.RingTheory.EulerClassGroup.lift` on a generator class `[I, ω]`. -/
@[simp, grind =] theorem EulerClassGroup.lift_of {n : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (f : (I : {I : Ideal A // IsAdmissibleEulerIdeal A n I}) → LocalOrientation A n I.1 → Γ)
    (hf : ∀ (S : Finset {I : Ideal A // IsAdmissibleEulerIdeal A n I})
        (hS : ∀ J₁ ∈ S, ∀ J₂ ∈ S, J₁ ≠ J₂ → IsCoprime J₁.1 J₂.1) (a : Fin n → A)
        (ha : Ideal.span (Set.range a) = ∏ J ∈ S, J.1),
      ∑ J ∈ S.attach, f J.1 (LocalOrientation.ofCoprimeProd hS ha J.2) = 0)
    (I : {I : Ideal A // IsAdmissibleEulerIdeal A n I}) (ω : LocalOrientation A n I.1) :
    EulerClassGroup.lift f hf (EulerClassGroup.of I ω) = f I ω := by
  exact (DFunLike.congr_fun
    (QuotientAddGroup.lift_comp_mk' (eulerGlobalSubgroup A n)
      (FreeAbelianGroup.lift fun p ↦ f p.1 p.2) (eulerGlobalSubgroup_le_ker f hf))
    (FreeAbelianGroup.of (⟨I, ω⟩ :
      Σ J : {J : Ideal A // IsAdmissibleEulerIdeal A n J}, LocalOrientation A n J.1))).trans
    (FreeAbelianGroup.lift_apply_of _ _)

/-- Homomorphisms out of `PaperLib.RingTheory.EulerClassGroup A n` are determined by
`EulerClassGroup.of`. -/
@[ext] theorem EulerClassGroup.hom_ext {n : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {ψ₁ ψ₂ : EulerClassGroup A n →+ Γ}
    (h : ∀ (I : {I : Ideal A // IsAdmissibleEulerIdeal A n I}) (ω : LocalOrientation A n I.1),
      ψ₁ (EulerClassGroup.of I ω) = ψ₂ (EulerClassGroup.of I ω)) : ψ₁ = ψ₂ := by
  ext x; refine EulerClassGroup.induction_on x (by simp) h (fun _ ih ↦ ?_) (fun _ _ ih₁ ih₂ ↦ ?_)
  · rw [map_neg, map_neg, ih]
  · rw [map_add, map_add, ih₁, ih₂]

/-- Class `[I, ω]_{SL}` in `PaperLib.RingTheory.DasEulerClassGroup A n` of an oriented admissible
ideal. -/
def DasEulerClassGroup.of {n : ℕ} (I : {I : Ideal A // IsAdmissibleEulerIdeal A n I})
    (ω : DasLocalOrientation A n I.1) : DasEulerClassGroup A n :=
  dasEulerMkHom n (FreeAbelianGroup.of ⟨I, ω⟩)

/-- Additive induction principle for `PaperLib.RingTheory.DasEulerClassGroup`. -/
@[elab_as_elim] theorem DasEulerClassGroup.induction_on {n : ℕ}
    {motive : DasEulerClassGroup A n → Prop} (x : DasEulerClassGroup A n) (zero : motive 0)
    (of : ∀ (I : {I : Ideal A // IsAdmissibleEulerIdeal A n I}) (ω : DasLocalOrientation A n I.1),
      motive (DasEulerClassGroup.of I ω))
    (neg : ∀ x, motive x → motive (-x)) (add : ∀ x y, motive x → motive y → motive (x + y)) :
    motive x := by
  obtain ⟨z, rfl⟩ : ∃ z, dasEulerMkHom n z = x := QuotientAddGroup.mk'_surjective _ x
  induction z using FreeAbelianGroup.induction_on with
  | zero => simpa only [map_zero] using zero
  | of p => exact of p.1 p.2
  | neg _ ih => rw [map_neg]; exact neg _ ih
  | add _ _ ih₁ ih₂ => rw [map_add]; exact add _ _ ih₁ ih₂

/-- Every comaximal-product global orientation cycle vanishes in
`PaperLib.RingTheory.DasEulerClassGroup A n`. -/
theorem DasEulerClassGroup.sum_ofCoprimeProd_eq_zero {n : ℕ}
    (S : Finset {I : Ideal A // IsAdmissibleEulerIdeal A n I})
    (hS : ∀ J₁ ∈ S, ∀ J₂ ∈ S, J₁ ≠ J₂ → IsCoprime J₁.1 J₂.1) (a : Fin n → A)
    (ha : Ideal.span (Set.range a) = ∏ J ∈ S, J.1) :
    ∑ J ∈ S.attach,
      DasEulerClassGroup.of J.1 (DasLocalOrientation.ofCoprimeProd hS ha J.2) = 0 := by
  change ∑ J ∈ S.attach,
      dasEulerMkHom n (FreeAbelianGroup.of ⟨J.1, DasLocalOrientation.ofCoprimeProd hS ha J.2⟩) = 0
  rw [← map_sum]
  exact (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure ⟨S, hS, a, ha, rfl⟩)

private lemma dasEulerGlobalSubgroup_le_ker {n : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (f : (I : {I : Ideal A // IsAdmissibleEulerIdeal A n I}) → DasLocalOrientation A n I.1 → Γ)
    (hf : ∀ (S : Finset {I : Ideal A // IsAdmissibleEulerIdeal A n I})
        (hS : ∀ J₁ ∈ S, ∀ J₂ ∈ S, J₁ ≠ J₂ → IsCoprime J₁.1 J₂.1) (a : Fin n → A)
        (ha : Ideal.span (Set.range a) = ∏ J ∈ S, J.1),
      ∑ J ∈ S.attach, f J.1 (DasLocalOrientation.ofCoprimeProd hS ha J.2) = 0) :
    dasEulerGlobalSubgroup A n ≤ (FreeAbelianGroup.lift fun p ↦ f p.1 p.2).ker := by
  rw [dasEulerGlobalSubgroup_def, AddSubgroup.closure_le]; rintro _ ⟨S, hS, a, ha, rfl⟩
  rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sum]; simp only [FreeAbelianGroup.lift_apply_of]
  exact hf S hS a ha

/-- Universal homomorphic lift from `PaperLib.RingTheory.DasEulerClassGroup A n` to any
`AddCommGroup Γ`. -/
def DasEulerClassGroup.lift {n : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (f : (I : {I : Ideal A // IsAdmissibleEulerIdeal A n I}) → DasLocalOrientation A n I.1 → Γ)
    (hf : ∀ (S : Finset {I : Ideal A // IsAdmissibleEulerIdeal A n I})
        (hS : ∀ J₁ ∈ S, ∀ J₂ ∈ S, J₁ ≠ J₂ → IsCoprime J₁.1 J₂.1) (a : Fin n → A)
        (ha : Ideal.span (Set.range a) = ∏ J ∈ S, J.1),
      ∑ J ∈ S.attach, f J.1 (DasLocalOrientation.ofCoprimeProd hS ha J.2) = 0) :
    DasEulerClassGroup A n →+ Γ :=
  QuotientAddGroup.lift (dasEulerGlobalSubgroup A n) (FreeAbelianGroup.lift fun p ↦ f p.1 p.2)
    (dasEulerGlobalSubgroup_le_ker f hf)

/-- Evaluation of `PaperLib.RingTheory.DasEulerClassGroup.lift` on a generator class `[I, ω]_{SL}`.
-/
@[simp, grind =] theorem DasEulerClassGroup.lift_of {n : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (f : (I : {I : Ideal A // IsAdmissibleEulerIdeal A n I}) → DasLocalOrientation A n I.1 → Γ)
    (hf : ∀ (S : Finset {I : Ideal A // IsAdmissibleEulerIdeal A n I})
        (hS : ∀ J₁ ∈ S, ∀ J₂ ∈ S, J₁ ≠ J₂ → IsCoprime J₁.1 J₂.1) (a : Fin n → A)
        (ha : Ideal.span (Set.range a) = ∏ J ∈ S, J.1),
      ∑ J ∈ S.attach, f J.1 (DasLocalOrientation.ofCoprimeProd hS ha J.2) = 0)
    (I : {I : Ideal A // IsAdmissibleEulerIdeal A n I}) (ω : DasLocalOrientation A n I.1) :
    DasEulerClassGroup.lift f hf (DasEulerClassGroup.of I ω) = f I ω := by
  exact (DFunLike.congr_fun
    (QuotientAddGroup.lift_comp_mk' (dasEulerGlobalSubgroup A n)
      (FreeAbelianGroup.lift fun p ↦ f p.1 p.2) (dasEulerGlobalSubgroup_le_ker f hf))
    (FreeAbelianGroup.of (⟨I, ω⟩ :
      Σ J : {J : Ideal A // IsAdmissibleEulerIdeal A n J}, DasLocalOrientation A n J.1))).trans
    (FreeAbelianGroup.lift_apply_of _ _)

/-- Homomorphisms out of `DasEulerClassGroup A n` are determined by `DasEulerClassGroup.of`. -/
@[ext] theorem DasEulerClassGroup.hom_ext {n : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {ψ₁ ψ₂ : DasEulerClassGroup A n →+ Γ}
    (h : ∀ (I : {I : Ideal A // IsAdmissibleEulerIdeal A n I}) (ω : DasLocalOrientation A n I.1),
      ψ₁ (DasEulerClassGroup.of I ω) = ψ₂ (DasEulerClassGroup.of I ω)) : ψ₁ = ψ₂ := by
  ext x; refine DasEulerClassGroup.induction_on x (by simp) h (fun _ ih ↦ ?_) (fun _ _ ih₁ ih₂ ↦ ?_)
  · rw [map_neg, map_neg, ih]
  · rw [map_add, map_add, ih₁, ih₂]

variable (A) in
/-- Canonical comparison homomorphism `EulerClassGroup A n →+ DasEulerClassGroup A n`. -/
def eulerToDasHom (n : ℕ) : EulerClassGroup A n →+ DasEulerClassGroup A n :=
  EulerClassGroup.lift (fun I ω ↦ DasEulerClassGroup.of I ω.toDas) fun S hS a ha ↦ by
    simpa only [LocalOrientation.toDas_ofCoprimeProd] using
      DasEulerClassGroup.sum_ofCoprimeProd_eq_zero S hS a ha

variable (A) in
/-- Definitional equality for `PaperLib.RingTheory.eulerToDasHom`. -/
theorem eulerToDasHom_def (n : ℕ) :
    eulerToDasHom A n =
      EulerClassGroup.lift (fun I ω ↦ DasEulerClassGroup.of I ω.toDas) fun S hS a ha ↦ by
        simpa only [LocalOrientation.toDas_ofCoprimeProd] using
          DasEulerClassGroup.sum_ofCoprimeProd_eq_zero S hS a ha := by rfl

/-- Evaluation of `PaperLib.RingTheory.eulerToDasHom` on a generator class `[I, ω]`. -/
@[simp, grind =] theorem eulerToDasHom_of {n : ℕ}
    (I : {I : Ideal A // IsAdmissibleEulerIdeal A n I}) (ω : LocalOrientation A n I.1) :
    eulerToDasHom A n (EulerClassGroup.of I ω) = DasEulerClassGroup.of I ω.toDas :=
  EulerClassGroup.lift_of _ _ I ω

/-- Every singleton global orientation vanishes in `PaperLib.RingTheory.DasEulerClassGroup A n`. -/
@[simp, grind =] theorem DasEulerClassGroup.of_ofGlobalGen_eq_zero {n : ℕ}
    (I : {I : Ideal A // IsAdmissibleEulerIdeal A n I}) (a : Fin n → A)
    (ha : Ideal.span (Set.range a) = I.1) :
    DasEulerClassGroup.of I (DasLocalOrientation.ofGlobalGen a ha) = 0 := by
  rw [← LocalOrientation.toDas_ofGlobalGen, ← eulerToDasHom_of,
    EulerClassGroup.of_ofGlobalGen_eq_zero, map_zero]

variable (A) in
/-- The comparison homomorphism `PaperLib.RingTheory.eulerToDasHom` is unconditionally
surjective. -/
theorem eulerToDasHom_surjective (n : ℕ) : Function.Surjective (eulerToDasHom A n) := by
  intro y
  refine DasEulerClassGroup.induction_on y ⟨0, map_zero _⟩ (fun I η ↦ ?_) (fun _ ⟨x, hx⟩ ↦ ?_)
    (fun _ _ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ↦ ?_)
  · obtain ⟨ω, rfl⟩ := LocalOrientation.toDas_surjective η
    exact ⟨EulerClassGroup.of I ω, eulerToDasHom_of I ω⟩
  · exact ⟨-x, by rw [map_neg, hx]⟩
  · exact ⟨x₁ + x₂, by rw [map_add, hx₁, hx₂]⟩

/-- Canonical additive isomorphism `EulerClassGroup A n ≃+ DasEulerClassGroup A n` whenever
`SL_n(A ⧸ I) ≤ E_n(A ⧸ I)` holds for every admissible height-`n` Euler ideal `I` of `A`. -/
noncomputable def eulerToDasAddEquiv {n : ℕ}
    (hSK1 : ∀ I : Ideal A, IsAdmissibleEulerIdeal A n I →
      ∀ s : Matrix.SpecialLinearGroup (Fin n) (A ⧸ I),
        Matrix.SpecialLinearGroup.toGL s ∈ elementarySubgroup (Fin n) (A ⧸ I)) :
    EulerClassGroup A n ≃+ DasEulerClassGroup A n := by
  let locEquiv : ∀ I : {I : Ideal A // IsAdmissibleEulerIdeal A n I},
      LocalOrientation A n I.1 ≃ DasLocalOrientation A n I.1 := fun I ↦
    Equiv.ofBijective LocalOrientation.toDas
      (LocalOrientation.toDas_bijective_of_specialLinear_le_elementary (hSK1 I.1 I.2))
  let invHom : DasEulerClassGroup A n →+ EulerClassGroup A n :=
    DasEulerClassGroup.lift (fun I η ↦ EulerClassGroup.of I ((locEquiv I).symm η))
      fun S hS a ha ↦ by
        have hkey : ∀ J : {x // x ∈ S},
            (locEquiv J.1).symm (DasLocalOrientation.ofCoprimeProd hS ha J.2) =
              LocalOrientation.ofCoprimeProd hS ha J.2 := fun J ↦
          (locEquiv J.1).symm_apply_eq.mpr (LocalOrientation.toDas_ofCoprimeProd hS ha J.2).symm
        simp_rw [hkey]; exact EulerClassGroup.sum_ofCoprimeProd_eq_zero S hS a ha
  refine AddEquiv.ofBijective (eulerToDasHom A n) ⟨?_, eulerToDasHom_surjective A n⟩
  have hleft : invHom.comp (eulerToDasHom A n) = AddMonoidHom.id _ := by
    ext I ω; change invHom (eulerToDasHom A n (EulerClassGroup.of I ω)) = EulerClassGroup.of I ω
    rw [eulerToDasHom_of, DasEulerClassGroup.lift_of]
    exact congrArg (EulerClassGroup.of I) ((locEquiv I).symm_apply_apply ω)
  exact Function.HasLeftInverse.injective
    ⟨invHom, fun x ↦ congrFun (congrArg DFunLike.coe hleft) x⟩

/-- Coercion of `PaperLib.RingTheory.eulerToDasAddEquiv` to `AddMonoidHom` equals
`eulerToDasHom`. -/
@[simp, grind =] theorem coe_eulerToDasAddEquiv {n : ℕ}
    (hSK1 : ∀ I : Ideal A, IsAdmissibleEulerIdeal A n I →
      ∀ s : Matrix.SpecialLinearGroup (Fin n) (A ⧸ I),
        Matrix.SpecialLinearGroup.toGL s ∈ elementarySubgroup (Fin n) (A ⧸ I)) :
    (eulerToDasAddEquiv hSK1 : EulerClassGroup A n →+ DasEulerClassGroup A n) =
      eulerToDasHom A n := by ext I ω; rfl

/-- Evaluation of `PaperLib.RingTheory.eulerToDasAddEquiv` agrees with `eulerToDasHom`. -/
@[simp, grind =] theorem eulerToDasAddEquiv_apply {n : ℕ}
    (hSK1 : ∀ I : Ideal A, IsAdmissibleEulerIdeal A n I →
      ∀ s : Matrix.SpecialLinearGroup (Fin n) (A ⧸ I),
        Matrix.SpecialLinearGroup.toGL s ∈ elementarySubgroup (Fin n) (A ⧸ I))
    (x : EulerClassGroup A n) : eulerToDasAddEquiv hSK1 x = eulerToDasHom A n x := by rfl

/-- The inverse of `PaperLib.RingTheory.eulerToDasAddEquiv` maps `[I, ω.toDas]_{SL}` back to
`[I, ω]`. -/
@[simp, grind =] theorem eulerToDasAddEquiv_symm_of_toDas {n : ℕ}
    (hSK1 : ∀ I : Ideal A, IsAdmissibleEulerIdeal A n I →
      ∀ s : Matrix.SpecialLinearGroup (Fin n) (A ⧸ I),
        Matrix.SpecialLinearGroup.toGL s ∈ elementarySubgroup (Fin n) (A ⧸ I))
    (I : {I : Ideal A // IsAdmissibleEulerIdeal A n I}) (ω : LocalOrientation A n I.1) :
    (eulerToDasAddEquiv hSK1).symm (DasEulerClassGroup.of I ω.toDas) = EulerClassGroup.of I ω :=
  (eulerToDasAddEquiv hSK1).injective (by simp)

variable (A) in
/-- Unconditional isomorphism `EulerClassGroup A 1 ≃+ DasEulerClassGroup A 1` at `n = 1`. -/
noncomputable def eulerToDasAddEquivFinOne : EulerClassGroup A 1 ≃+ DasEulerClassGroup A 1 :=
  eulerToDasAddEquiv fun _ _ ↦ toGL_mem_elementarySubgroup_fin_one

end EulerClassGroup

/-! ## Concrete `[Nontrivial]` and global/non-global witnesses over `ℤ` -/

section IntWitnesses

private lemma span_toCotangent_ten_span_five :
    Submodule.span (ℤ ⧸ Ideal.span {(5 : ℤ)})
      (Set.range fun _ : Fin 1 ↦
        (Ideal.span {(5 : ℤ)}).toCotangent
          ⟨10, Ideal.mem_span_singleton.mpr ⟨2, by norm_num⟩⟩) = ⊤ := by
  let I : Ideal ℤ := Ideal.span {(5 : ℤ)}
  have hfive_eq : Ideal.span (Set.range fun _ : Fin 1 ↦ (5 : ℤ)) = I := by simp [I]
  rw [eq_top_iff, ← span_toCotangent_eq_top_of_span_eq hfive_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩; dsimp only
  have hmem10 : (10 : ℤ) ∈ I := Ideal.mem_span_singleton.mpr ⟨2, by norm_num⟩
  have hmem30 : (30 : ℤ) ∈ I := Ideal.mem_span_singleton.mpr ⟨6, by norm_num⟩
  have h30_eq : I.toCotangent ⟨5, hfive_eq ▸ Ideal.subset_span (Set.mem_range_self i)⟩ =
      I.toCotangent ⟨30, hmem30⟩ := by
    rw [I.toCotangent_eq, pow_two]
    have h25 : (5 : ℤ) - 30 = (-5) * 5 := by norm_num
    rw [Subtype.coe_mk, Subtype.coe_mk, h25]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton.mpr ⟨-1, by norm_num⟩)
      (Ideal.mem_span_singleton_self 5)
  have hsmul : (⟨30, hmem30⟩ : I) = (3 : ℤ) • (⟨10, hmem10⟩ : I) := by ext; norm_num
  rw [SetLike.mem_coe, h30_eq, hsmul, map_smul, ← IsScalarTower.algebraMap_smul (ℤ ⧸ I) (3 : ℤ)]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)

/-- Canonical global local orientation `ω₁` (`5 + 25ℤ`) of `Ideal.span {5}` in `ℤ` (`n = 1`). -/
def intSpanFiveOrientationOne : LocalOrientation ℤ 1 (Ideal.span {(5 : ℤ)}) :=
  LocalOrientation.ofGlobalGen (fun _ : Fin 1 ↦ (5 : ℤ)) (by simp)

/-- Definitional equality for `PaperLib.RingTheory.intSpanFiveOrientationOne`. -/
theorem intSpanFiveOrientationOne_def :
    intSpanFiveOrientationOne =
      LocalOrientation.ofGlobalGen (fun _ : Fin 1 ↦ (5 : ℤ)) (by simp) := by rfl

/-- Second local orientation `ω₂` (`10 + 25ℤ`) of `Ideal.span {5}` in `ℤ` (`n = 1`). -/
def intSpanFiveOrientationTwo : LocalOrientation ℤ 1 (Ideal.span {(5 : ℤ)}) :=
  LocalOrientation.mk
    (fun _ : Fin 1 ↦
      (Ideal.span {(5 : ℤ)}).toCotangent ⟨10, Ideal.mem_span_singleton.mpr ⟨2, by norm_num⟩⟩)
    (by exact span_toCotangent_ten_span_five)

/-- Definitional equality for `PaperLib.RingTheory.intSpanFiveOrientationTwo`. -/
theorem intSpanFiveOrientationTwo_def :
    intSpanFiveOrientationTwo = LocalOrientation.mk
      (fun _ : Fin 1 ↦
        (Ideal.span {(5 : ℤ)}).toCotangent ⟨10, Ideal.mem_span_singleton.mpr ⟨2, by norm_num⟩⟩)
      (by exact span_toCotangent_ten_span_five) := by rfl

/-- In `LocalOrientation ℤ 1 (Ideal.span {5})`, `5 + 25ℤ` and `10 + 25ℤ` are distinct. -/
theorem intSpanFiveOrientationOne_ne_two :
    intSpanFiveOrientationOne ≠ intSpanFiveOrientationTwo := by
  intro h
  simp only [intSpanFiveOrientationOne_def, intSpanFiveOrientationTwo_def,
    LocalOrientation.ofGlobalGen_def, LocalOrientation.mk_eq_mk_iff,
    elementaryOrientationEquiv_fin_one_iff] at h
  have h0 := congrFun h 0
  rw [Ideal.toCotangent_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h0
  obtain ⟨k, hk⟩ := h0; have hk' : (-5 : ℤ) = 25 * k := by simpa using hk
  omega

/-- Concrete `[Nontrivial]` instance on `LocalOrientation ℤ 1 (Ideal.span {5})`. -/
instance instNontrivialLocalOrientationIntSpanFive :
    Nontrivial (LocalOrientation ℤ 1 (Ideal.span {(5 : ℤ)})) :=
  ⟨⟨intSpanFiveOrientationOne, intSpanFiveOrientationTwo, intSpanFiveOrientationOne_ne_two⟩⟩

/-- Concrete `[Nontrivial]` instance on `DasLocalOrientation ℤ 1 (Ideal.span {5})`. -/
instance instNontrivialDasLocalOrientationIntSpanFive :
    Nontrivial (DasLocalOrientation ℤ 1 (Ideal.span {(5 : ℤ)})) :=
  ⟨⟨intSpanFiveOrientationOne.toDas, intSpanFiveOrientationTwo.toDas, fun h ↦
    intSpanFiveOrientationOne_ne_two (LocalOrientation.toDas_bijective_fin_one.1 h)⟩⟩

/-- Positive witness: `intSpanFiveOrientationOne` lifts to the singleton generator `5`. -/
theorem isGlobal_intSpanFiveOrientationOne : intSpanFiveOrientationOne.IsGlobal :=
  LocalOrientation.isGlobal_ofGlobalGen _ _

/-- Negative witness: `intSpanFiveOrientationTwo` does not lift to any singleton generator of
`Ideal.span {5}` in `ℤ`. -/
theorem not_isGlobal_intSpanFiveOrientationTwo : ¬ intSpanFiveOrientationTwo.IsGlobal := by
  rw [intSpanFiveOrientationTwo_def, LocalOrientation.isGlobal_mk_iff,
    isGloballyLiftableConormal_iff]
  rintro ⟨a, ha, hcot⟩
  have hrange : Set.range a = {a 0} := by
    ext x; exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i; exact hi.symm, fun hx ↦ ⟨0, hx.symm⟩⟩
  rw [hrange] at ha
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (ha ▸ Ideal.mem_span_singleton_self (a 0))
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (ha.symm ▸ Ideal.mem_span_singleton_self (5 : ℤ))
  rw [hq, mul_assoc] at hr; have hqr : q * r = 1 := by omega
  have hcot0 := hcot 0
  rw [Ideal.toCotangent_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hcot0
  obtain ⟨m, hm⟩ := hcot0; have hm' : a 0 - 10 = 25 * m := by simpa using hm
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hqr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- Positive witness: `Ideal.span {5}` is an admissible height-`1` Euler ideal of `ℤ`. -/
theorem isAdmissibleEulerIdeal_int_span_five :
    IsAdmissibleEulerIdeal ℤ 1 (Ideal.span {(5 : ℤ)}) := by
  have hprime5 : Prime (5 : ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 5)
  have : (Ideal.span {(5 : ℤ)}).IsPrime := (Ideal.span_singleton_prime (by norm_num)).mpr hprime5
  have : (Ideal.span {(5 : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hprime5.irreducible
  exact isAdmissibleEulerIdeal_of_isPrime
    (IsPrincipalIdealRing.height_eq_one_of_isMaximal _ Int.not_isField) ⟨intSpanFiveOrientationOne⟩

/-- Negative witness: `⊥ : Ideal ℤ` has height `0 ≠ 1` and is not admissible at height `1`. -/
theorem not_isAdmissibleEulerIdeal_int_bot : ¬ IsAdmissibleEulerIdeal ℤ 1 (⊥ : Ideal ℤ) := by
  rw [isAdmissibleEulerIdeal_iff]; rintro ⟨-, hht, -⟩; simp at hht

end IntWitnesses

end PaperLib.RingTheory
