module

public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import PaperLib.AlgebraicGeometry.ModularCurve.RationalIsogeny.Explicit
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Basic

import Mathlib.Data.Nat.Squarefree
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.RingTheory.RootsOfUnity.Basic
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Separability
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.KernelWeilPairing
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Factorisation
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.InvariantDifferential
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Kernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Kernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Factorisation

/-!
# Endomorphism Degree Squares and Cyclic `N`-Isogeny Criteria

Structural theory of endomorphism degrees and cyclic `N`-isogenies over fields in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

## Main declarations

* `WeierstrassCurve.endomorphism_exists_intCast_eq_of_ringHom_real` and
  `WeierstrassCurve.endomorphism_exists_sq_degree_of_ringHom_real`.
* `WeierstrassCurve.IsCyclicOfDegree` (prime, squarefree, degree-`1` composition, dual,
  quadratic-twist, coprime composition, and `p ^ 2` / `p ^ 3` non-backtracking composition).
-/

public section

open Polynomial WeierstrassCurve
open scoped RatFunc

namespace WeierstrassCurve

/-- Two Weierstrass curves whose affine parts agree after a variable change are equal. -/
theorem variableChange_toAffine_eq {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve F}
    {C : VariableChange F} (h : C • W₁.toAffine = W₂.toAffine) : C • W₁ = W₂ := by
  ext
  · exact congrArg (fun V : WeierstrassCurve.Affine F ↦ V.a₁) h
  · exact congrArg (fun V : WeierstrassCurve.Affine F ↦ V.a₂) h
  · exact congrArg (fun V : WeierstrassCurve.Affine F ↦ V.a₃) h
  · exact congrArg (fun V : WeierstrassCurve.Affine F ↦ V.a₄) h
  · exact congrArg (fun V : WeierstrassCurve.Affine F ↦ V.a₆) h

open TauCeti TauCeti.Isogeny WeierstrassCurve.Affine

/-! ### Endomorphism degree square theorem over subfields of `ℝ` -/

section EndomorphismDegree

open TauCeti.Isogeny.Hom

private noncomputable def invariantDiffCoeff {F : Type*} [Field F]
    (W : WeierstrassCurve.Affine F) [W.IsElliptic] (g : Hom W W) : F :=
  (existsUnique_pullbackDifferential_invariantDifferential_eq_smul g).exists.choose

private lemma pullbackDifferential_eq_invariantDiffCoeff_smul {F : Type*} [Field F]
    (W : WeierstrassCurve.Affine F) [W.IsElliptic] (g : Hom W W) :
    g.pullbackDifferential (invariantDifferential W) =
      invariantDiffCoeff W g • invariantDifferential W :=
  (existsUnique_pullbackDifferential_invariantDifferential_eq_smul g).exists.choose_spec

private noncomputable def invariantDiffCoeffRingHom {F : Type*} [Field F]
    (W : WeierstrassCurve.Affine F) [W.IsElliptic] : Hom W W →+* F where
  toFun := invariantDiffCoeff W
  map_one' := smul_left_injective F (invariantDifferential_ne_zero W) <| by
    dsimp only; rw [← pullbackDifferential_eq_invariantDiffCoeff_smul W 1, one_def,
      Hom.pullbackDifferential_id, LinearMap.id_apply, one_smul]
  map_mul' g h := smul_left_injective F (invariantDifferential_ne_zero W) <| by
    dsimp only; rw [← pullbackDifferential_eq_invariantDiffCoeff_smul W (g * h), mul_def,
      Hom.pullbackDifferential_comp, LinearMap.comp_apply,
      pullbackDifferential_eq_invariantDiffCoeff_smul W g, LinearMap.map_smul,
      pullbackDifferential_eq_invariantDiffCoeff_smul W h, smul_smul, mul_comm]
  map_zero' := smul_left_injective F (invariantDifferential_ne_zero W) <| by
    dsimp only; rw [← pullbackDifferential_eq_invariantDiffCoeff_smul W 0,
      pullbackDifferential_zero, LinearMap.zero_apply, zero_smul]
  map_add' g h := smul_left_injective F (invariantDifferential_ne_zero W) <| by
    dsimp only; rw [← pullbackDifferential_eq_invariantDiffCoeff_smul W (g + h),
      pullbackDifferential_add_invariantDifferential,
      pullbackDifferential_eq_invariantDiffCoeff_smul W g,
      pullbackDifferential_eq_invariantDiffCoeff_smul W h, add_smul]

/-- Over any field `F` embedding into `ℝ`, every endomorphism of `W` is an integer multiple of
`1`. -/
theorem endomorphism_exists_intCast_eq_of_ringHom_real {F : Type*} [Field F] (ι : F →+* ℝ)
    (W : WeierstrassCurve.Affine F) [W.IsElliptic] (f : Hom W W) :
    ∃ k : ℤ, f = (k : Hom W W) := by
  let t : ℤ := QuadraticMap.polar (fun h : Hom W W ↦ (h.degree : ℤ)) f 1
  let x : Hom W W := 2 • f - t • 1
  have hsq : x * x = -((x.degree : ℤ) • 1) :=
    mul_self_eq_neg_degree_of_dual_eq_neg (dual_two_nsmul_sub_polar_smul_one f)
  let Φ : Hom W W →+* ℝ := ι.comp (invariantDiffCoeffRingHom W)
  have hΦ := congrArg Φ hsq
  have hzsmul : Φ ((x.degree : ℤ) • (1 : Hom W W)) = (x.degree : ℝ) := by
    have h1 : ((x.degree : ℤ) • (1 : Hom W W)) = ((x.degree : ℕ) : Hom W W) := by simp
    rw [h1, map_natCast]
  rw [map_mul, ← sq, RingHom.map_neg, hzsmul] at hΦ
  have hx0_le : (x.degree : ℝ) ≤ 0 := by linarith [sq_nonneg (Φ x)]
  have hxdeg : x.degree = 0 := Nat.cast_eq_zero.mp (le_antisymm hx0_le (Nat.cast_nonneg _))
  have hx0 : x = 0 := by
    by_contra hxne
    have hpos := degreeForm_posDef (W₁ := W) (W₂ := W) x hxne
    simp [degreeForm_apply, hxdeg] at hpos
  have h2f : (2 : ℤ) • f = Int.castRingHom (Hom W W) t := by
    have hsub : 2 • f - t • (1 : Hom W W) = 0 := hx0
    rw [sub_eq_zero, ← natCast_zsmul] at hsub; simpa [zsmul_eq_mul] using hsub
  obtain ⟨k, hk⟩ := mem_range_of_zsmul_mem_range (R := ℤ) (ι := Int.castRingHom (Hom W W))
    (fun _ _ h ↦ Int.cast_injective h) (N := 2) (by decide) ⟨t, h2f.symm⟩
  exact ⟨k, hk.symm⟩

/-- **Endomorphism degree square theorem:** over any field `F` embedding into `ℝ`, every
endomorphism of an elliptic curve has square degree `m ^ 2`. -/
theorem endomorphism_exists_sq_degree_of_ringHom_real {F : Type*} [Field F] (ι : F →+* ℝ)
    (W : WeierstrassCurve.Affine F) [W.IsElliptic] (f : Hom W W) :
    ∃ m : ℕ, f.degree = m ^ 2 := by
  obtain ⟨k, rfl⟩ := endomorphism_exists_intCast_eq_of_ringHom_real ι W f
  exact ⟨k.natAbs, by rw [← zsmul_one k, one_def, degree_zsmul, Hom.degree_id, mul_one]⟩

end EndomorphismDegree

/-! ### Cyclic `N`-isogenies over a field -/

section CyclicIsogeny

/-- An isogeny `φ : W₁ ⟶ W₂` over `K` is *cyclic of degree `N`* if `φ.degree = N` and its
geometric kernel over `AlgebraicClosure K` is cyclic. -/
def IsCyclicOfDegree {K : Type*} [Field K] {W₁ W₂ : WeierstrassCurve K}
    [W₁.IsElliptic] (φ : Isogeny W₁.toAffine W₂.toAffine) (N : ℕ) : Prop :=
  φ.degree = N ∧
    let _ := Classical.decEq (AlgebraicClosure K)
    IsAddCyclic (φ.map (algebraMap K (AlgebraicClosure K))).ker

/-- Characterization of `IsCyclicOfDegree` in terms of `φ.degree` and geometric kernel
cyclicity. -/
@[simp, grind =] theorem isCyclicOfDegree_iff {K : Type*} [Field K] {W₁ W₂ : WeierstrassCurve K}
    [W₁.IsElliptic] (φ : Isogeny W₁.toAffine W₂.toAffine) (N : ℕ) :
    IsCyclicOfDegree φ N ↔
      φ.degree = N ∧
        let _ := Classical.decEq (AlgebraicClosure K)
        IsAddCyclic (φ.map (algebraMap K (AlgebraicClosure K))).ker := Iff.rfl

/-- Extract `φ.degree = N` from `IsCyclicOfDegree φ N`. -/
theorem IsCyclicOfDegree.degree_eq {K : Type*} [Field K] {W₁ W₂ : WeierstrassCurve K}
    [W₁.IsElliptic] {φ : Isogeny W₁.toAffine W₂.toAffine} {N : ℕ}
    (h : IsCyclicOfDegree φ N) : φ.degree = N := h.1

/-- Extract cyclicity of the geometric kernel from `IsCyclicOfDegree φ N`. -/
theorem IsCyclicOfDegree.isAddCyclic_ker {K : Type*} [Field K] {W₁ W₂ : WeierstrassCurve K}
    [W₁.IsElliptic] {φ : Isogeny W₁.toAffine W₂.toAffine} {N : ℕ}
    (h : IsCyclicOfDegree φ N) :
    let _ := Classical.decEq (AlgebraicClosure K)
    IsAddCyclic (φ.map (algebraMap K (AlgebraicClosure K))).ker := h.2

private lemma isSeparable_of_prime_degree_ne_zero {K : Type*} [Field K]
    {W₁ W₂ : WeierstrassCurve K}
    (φ : Isogeny W₁.toAffine W₂.toAffine) {p : ℕ} (hp : p.Prime)
    (hdeg : φ.degree = p) (hpK : (p : K) ≠ 0) :
    Algebra.IsSeparable (φ.map (algebraMap K (AlgebraicClosure K))).fieldPullback.fieldRange
      (W₁.toAffine.map (algebraMap K (AlgebraicClosure K))).FunctionField := by
  rw [← inseparableDegree_eq_one_iff_isSeparable]
  have hmul : (φ.map (algebraMap K (AlgebraicClosure K))).separableDegree *
      (φ.map (algebraMap K (AlgebraicClosure K))).inseparableDegree = p := by
    rw [separableDegree_mul_inseparableDegree, Isogeny.degree_map, hdeg]
  rcases (Nat.dvd_prime hp).mp ⟨_, by rw [mul_comm, hmul]⟩ with h1 | hp'
  · exact h1
  · exfalso
    obtain ⟨q, hq_exp⟩ : ∃ q, ExpChar (AlgebraicClosure K) q :=
      ⟨_, ringExpChar.expChar (AlgebraicClosure K)⟩
    obtain ⟨r, χ, _, hχ⟩ := exists_isSeparable_comp_iterateRelativeFrobeniusIsogeny_eq
      q (φ.map (algebraMap K (AlgebraicClosure K)))
    have hpow := inseparableDegree_eq_pow_of_comp_iterateRelativeFrobeniusIsogeny_eq hχ
    rw [hp'] at hpow
    rcases hq_exp with _ | ⟨hq_prime, _⟩
    · rw [one_pow] at hpow; exact hp.ne_one hpow
    · have hr0 : r ≠ 0 := by rintro rfl; rw [pow_zero] at hpow; exact hp.ne_one hpow
      have hqeq : q = p :=
        (Nat.prime_dvd_prime_iff_eq hq_prime hp).mp (by rw [hpow]; exact dvd_pow_self _ hr0)
      apply hpK
      rw [← (algebraMap K (AlgebraicClosure K)).injective.eq_iff, map_natCast, map_zero, ← hqeq]
      exact CharP.cast_eq_zero (AlgebraicClosure K) q

/-- Any prime-degree isogeny over a field where `p ≠ 0` is cyclic of degree `p`. -/
theorem IsCyclicOfDegree.of_prime {K : Type*} [Field K] {W₁ W₂ : WeierstrassCurve K}
    [W₁.IsElliptic] [W₂.IsElliptic] (φ : Isogeny W₁.toAffine W₂.toAffine) {p : ℕ}
    (hp : p.Prime) (hdeg : φ.degree = p) (hpK : (p : K) ≠ 0) : IsCyclicOfDegree φ p := by
  let _ := Classical.decEq (AlgebraicClosure K)
  let _ := isSeparable_of_prime_degree_ne_zero φ hp hdeg hpK
  refine ⟨hdeg, ?_⟩
  have hcard : Nat.card (φ.map (algebraMap K (AlgebraicClosure K))).ker = p := by
    rw [card_ker_eq_degree, Isogeny.degree_map, hdeg]
  have : Fact p.Prime := ⟨hp⟩
  have : IsSimpleAddGroup (φ.map (algebraMap K (AlgebraicClosure K))).ker :=
    isSimpleAddGroup_of_prime_card hcard
  exact IsSimpleAddGroup.isAddCyclic

/-- Over a characteristic-zero field, every prime-degree isogeny is cyclic. -/
theorem IsCyclicOfDegree.of_prime_charZero {K : Type*} [Field K] [CharZero K]
    {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
    (φ : Isogeny W₁.toAffine W₂.toAffine) {p : ℕ} (hp : p.Prime) (hdeg : φ.degree = p) :
    IsCyclicOfDegree φ p := IsCyclicOfDegree.of_prime φ hp hdeg (Nat.cast_ne_zero.mpr hp.ne_zero)

private lemma isAddCyclic_of_squarefree_card {G : Type*} [AddCommGroup G] [Finite G]
    (hsq : Squarefree (Nat.card G)) : IsAddCyclic G := by
  rw [IsAddCyclic.iff_exponent_eq_card]
  refine Nat.dvd_antisymm AddGroup.exponent_dvd_nat_card ?_
  rw [← Nat.prod_primeFactors_of_squarefree hsq,
    ← AddGroup.primeFactors_exponent_eq_primeFactors_card]
  exact Nat.prod_primeFactors_dvd _

/-- Over a characteristic-zero field, any isogeny of squarefree degree `N` is cyclic of degree
`N`. -/
theorem IsCyclicOfDegree.of_squarefree {K : Type*} [Field K] [CharZero K]
    {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
    (φ : Isogeny W₁.toAffine W₂.toAffine) {N : ℕ} (hdeg : φ.degree = N)
    (hsq : Squarefree N) : IsCyclicOfDegree φ N := by
  let _ := Classical.decEq (AlgebraicClosure K)
  refine ⟨hdeg, isAddCyclic_of_squarefree_card ?_⟩
  rwa [card_ker_eq_degree, Isogeny.degree_map, hdeg]

/-- Kernel of `φ : W₁.toAffine → W₂.toAffine` read directly on `W₁.toAffine.Point`. -/
noncomputable def kerOn {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] (φ : Isogeny W₁.toAffine W₂.toAffine) :
    AddSubgroup W₁.toAffine.Point :=
  φ.ker.map (Point.equivBaseChangeSelf W₁.toAffine).symm.toAddMonoidHom

/-- Definitional unfolding of `kerOn`. -/
theorem kerOn_def {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] (φ : Isogeny W₁.toAffine W₂.toAffine) :
    kerOn φ = φ.ker.map (Point.equivBaseChangeSelf W₁.toAffine).symm.toAddMonoidHom := by
  unfold kerOn; rfl

/-- Membership in `kerOn φ` in terms of `Point.equivBaseChangeSelf`. -/
@[simp] theorem mem_kerOn_iff {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] (φ : Isogeny W₁.toAffine W₂.toAffine)
    (P : W₁.toAffine.Point) :
    P ∈ kerOn φ ↔ Point.equivBaseChangeSelf W₁.toAffine P ∈ φ.ker := by
  rw [kerOn_def, AddSubgroup.mem_map_equiv, AddEquiv.symm_symm]

/-- Cyclicity of `kerOn φ` is equivalent to cyclicity of `φ.ker`. -/
theorem kerOn_isAddCyclic_iff {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] (φ : Isogeny W₁.toAffine W₂.toAffine) :
    IsAddCyclic (kerOn φ) ↔ IsAddCyclic φ.ker :=
  ((φ.ker.equivMapOfInjective (Point.equivBaseChangeSelf W₁.toAffine).symm.toAddMonoidHom
    (Point.equivBaseChangeSelf W₁.toAffine).symm.injective).symm).isAddCyclic

/-- Cardinality of `kerOn φ` equals `Nat.card φ.ker`. -/
theorem card_kerOn {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] (φ : Isogeny W₁.toAffine W₂.toAffine) :
    Nat.card (kerOn φ) = Nat.card φ.ker :=
  Nat.card_congr ((φ.ker.equivMapOfInjective _
    (Point.equivBaseChangeSelf W₁.toAffine).symm.injective).symm).toEquiv

/-- Postcomposing with a degree-`1` isomorphism leaves `φ.ker` unchanged. -/
theorem ker_comp_of_degree_eq_one {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ W₃ : WeierstrassCurve.Affine F} [W₁.IsElliptic]
    (ψ : Isogeny W₂ W₃) (φ : Isogeny W₁ W₂) (hψ : ψ.degree = 1) :
    (ψ.comp φ).ker = φ.ker := by
  have hsurj : Function.Surjective ψ.fieldPullback := (degree_eq_one_iff ψ).mp hψ
  have hrng : (ψ.comp φ).fieldPullback.fieldRange = φ.fieldPullback.fieldRange := by
    ext z; simp only [AlgHom.mem_fieldRange, comp_fieldPullback, AlgHom.comp_apply]
    exact ⟨fun ⟨w, hw⟩ ↦ ⟨ψ.fieldPullback w, hw⟩,
      fun ⟨w, hw⟩ ↦ (hsurj w).elim fun u hu ↦ ⟨u, hu ▸ hw⟩⟩
  rw [ker_def, ker_def, hrng]

/-- Precomposing with `variableChangeIsogeny C` pulls `kerOn φ` back along
`pointAddEquivVariableChange C`. -/
theorem kerOn_comp_variableChangeIsogeny {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ W₃ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic]
    (φ : Isogeny W₂.toAffine W₃.toAffine) (C : VariableChange F) (hC : C • W₁ = W₂) :
    kerOn (φ.comp (variableChangeIsogeny C (congrArg WeierstrassCurve.toAffine hC))) =
      (kerOn φ).map (pointAddEquivVariableChange C hC).symm.toAddMonoidHom := by
  subst hC; let χ := variableChangeIsogeny C (rfl : C • W₁.toAffine = C • W₁.toAffine); ext P
  rw [kerOn, AddSubgroup.mem_map_equiv, AddEquiv.symm_symm,
    AddSubgroup.mem_map_equiv, kerOn, AddSubgroup.mem_map_equiv, AddEquiv.symm_symm]
  change (Point.equivBaseChangeSelf W₁.toAffine P) ∈ (φ.comp χ).ker ↔
    Point.equivBaseChangeSelf (C • W₁).toAffine ((pointAddEquivVariableChange C rfl) P) ∈ φ.ker
  have hsimp : (pointAddEquivVariableChange C (rfl : C • W₁ = C • W₁)) P =
      (Affine.Point.addEquivVariableChange W₁ C).symm P := by
    rw [pointAddEquivVariableChange_def, AddEquiv.trans_apply, pointAddEquivOfEq_rfl,
      AddEquiv.refl_apply]
  rw [hsimp, ker_def, ker_def, mem_translationFixingSubgroup_iff, mem_translationFixingSubgroup_iff]
  have htr := translation_comp_fieldPullback_variableChangeIsogeny (W₁ := W₁.toAffine) C
    (Point.equivBaseChangeSelf W₁.toAffine P)
  have hmatch : (W₁.pointEquivVariableChange F C).symm (Point.equivBaseChangeSelf W₁.toAffine P) =
      Point.equivBaseChangeSelf (C • W₁).toAffine
        ((Affine.Point.addEquivVariableChange W₁ C).symm P) := by
    rcases P with _ | ⟨x, y, h⟩
    · simp [← Affine.Point.zero_def]
    · simp [Point.equivBaseChangeSelf_some, VariableChange.baseChange]
  constructor
  · intro h z hz; obtain ⟨w, rfl⟩ := AlgHom.mem_fieldRange.mp hz
    have h1 := h (χ.fieldPullback (φ.fieldPullback w))
      (AlgHom.mem_fieldRange.mpr ⟨w, by simp [comp_fieldPullback, χ]⟩)
    have htr' := AlgHom.congr_fun htr (φ.fieldPullback w)
    simp only [AlgHom.comp_apply] at htr'
    change (W₁.toAffine.translation (Point.equivBaseChangeSelf W₁.toAffine P))
      ((variableChangeIsogeny C _).fieldPullback (φ.fieldPullback w)) = _ at htr'
    dsimp only [χ] at h1; rw [htr', hmatch] at h1; exact χ.fieldPullback.injective h1
  · intro h z hz; obtain ⟨w, rfl⟩ := AlgHom.mem_fieldRange.mp hz
    have htr' := AlgHom.congr_fun htr (φ.fieldPullback w)
    simp only [AlgHom.comp_apply] at htr'
    change (W₁.toAffine.translation (Point.equivBaseChangeSelf W₁.toAffine P))
      ((variableChangeIsogeny C _).fieldPullback (φ.fieldPullback w)) = _ at htr'
    rw [comp_fieldPullback, AlgHom.comp_apply]; dsimp only [χ]
    rw [htr', hmatch]
    exact congrArg χ.fieldPullback (h (φ.fieldPullback w) (AlgHom.mem_fieldRange.mpr ⟨w, rfl⟩))

/-- Postcomposing an isogeny by a degree-`1` isomorphism preserves `IsCyclicOfDegree`. -/
theorem IsCyclicOfDegree.comp_of_degree_eq_one {K : Type*} [Field K]
    {W₁ W₂ W₃ : WeierstrassCurve K} [W₁.IsElliptic]
    {φ : Isogeny W₁.toAffine W₂.toAffine} {ψ : Isogeny W₂.toAffine W₃.toAffine}
    (hψ : ψ.degree = 1) {N : ℕ} : IsCyclicOfDegree (ψ.comp φ) N ↔ IsCyclicOfDegree φ N := by
  let _ := Classical.decEq (AlgebraicClosure K)
  rw [isCyclicOfDegree_iff, isCyclicOfDegree_iff, Isogeny.degree_comp, hψ, one_mul]
  refine and_congr_right fun _ ↦ ?_; dsimp only; rw [Isogeny.comp_map,
    ker_comp_of_degree_eq_one _ _ (by rw [Isogeny.degree_map, hψ])]

/-- Precomposing an isogeny by a degree-`1` isomorphism preserves `IsCyclicOfDegree`. -/
theorem IsCyclicOfDegree.of_degree_eq_one_comp {K : Type*} [Field K]
    {W₀ W₁ W₂ : WeierstrassCurve K} [W₀.IsElliptic] [W₁.IsElliptic]
    {χ : Isogeny W₀.toAffine W₁.toAffine} {φ : Isogeny W₁.toAffine W₂.toAffine}
    (hχ : χ.degree = 1) {N : ℕ} : IsCyclicOfDegree (φ.comp χ) N ↔ IsCyclicOfDegree φ N := by
  let _ := Classical.decEq (AlgebraicClosure K)
  rw [isCyclicOfDegree_iff, isCyclicOfDegree_iff, Isogeny.degree_comp, hχ, mul_one]
  refine and_congr_right fun _ ↦ ?_; dsimp only; rw [Isogeny.comp_map]
  obtain ⟨C, hC, hCχ⟩ := exists_variableChangeIsogeny_eq_of_degree_eq_one
    (χ.map (algebraMap K (AlgebraicClosure K))) (by rw [Isogeny.degree_map, hχ])
  have hC' := variableChange_toAffine_eq hC; rw [← hCχ]
  have hker := kerOn_comp_variableChangeIsogeny (φ.map (algebraMap K (AlgebraicClosure K))) C hC'
  have heqv := ((kerOn (φ.map (algebraMap K (AlgebraicClosure K)))).equivMapOfInjective
    (pointAddEquivVariableChange C hC').symm.toAddMonoidHom
    (pointAddEquivVariableChange C hC').symm.injective)
  rw [← kerOn_isAddCyclic_iff, ← kerOn_isAddCyclic_iff, hker]
  exact (AddEquiv.isAddCyclic heqv).symm

private lemma pointMapHom_ker_equiv_ker {F : Type*} [Field F] [DecidableEq F] [IsSepClosed F]
    {W₁ W₂ : WeierstrassCurve.Affine F} [W₁.IsElliptic] [W₂.IsElliptic]
    (φ : Isogeny W₁ W₂) [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField] :
    Nonempty ((Hom.ofIsogeny φ).pointMapHom.ker ≃+ φ.ker) := by
  have heq : (Hom.ofIsogeny φ).pointMapHom.ker = φ.toPointHom.ker := by
    ext P; simp [Hom.pointMap_ofIsogeny_eq_toPointHom]
  rw [heq, ker_eq_map_ker_toPointHom]
  exact ⟨φ.toPointHom.ker.equivMapOfInjective _ (Point.equivBaseChangeSelf W₁).injective⟩

/-- Over a characteristic-zero field, the dual of a cyclic `N`-isogeny is cyclic of degree `N`. -/
theorem IsCyclicOfDegree.dual {K : Type*} [Field K] [CharZero K]
    {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
    {φ : Isogeny W₁.toAffine W₂.toAffine} {N : ℕ} (h : IsCyclicOfDegree φ N) :
    IsCyclicOfDegree φ.dual N := by
  let _ := Classical.decEq (AlgebraicClosure K)
  let φbar := φ.map (algebraMap K (AlgebraicClosure K))
  refine ⟨by rw [degree_dual, h.1], ?_⟩; dsimp only
  have hdual : φ.dual.map (algebraMap K (AlgebraicClosure K)) = φbar.dual :=
    dual_map φ (algebraMap K (AlgebraicClosure K))
  rw [hdual]
  obtain ⟨e₁⟩ := pointMapHom_ker_equiv_ker φbar
  obtain ⟨e₂⟩ := pointMapHom_ker_equiv_ker φbar.dual
  obtain ⟨g, hg⟩ := ((AddEquiv.isAddCyclic e₁).mpr h.2).exists_generator
  have hd : (φbar.degree : AlgebraicClosure K) ≠ 0 := Nat.cast_ne_zero.mpr φbar.degree_ne_zero
  let Ψ : (Hom.ofIsogeny φbar.dual).pointMapHom.ker →+
      Additive (rootsOfUnity φbar.degree (AlgebraicClosure K)) :=
    { toFun := fun Q ↦ φbar.kerWeilPairing hd g Q
      map_zero' := by simp
      map_add' := fun Q₁ Q₂ ↦ map_add _ Q₁ Q₂ }
  have hΨ_inj : Function.Injective Ψ := (injective_iff_map_eq_zero _).mpr fun Q hQ ↦
    φbar.kerWeilPairing_nondegenerate_right hd fun P ↦ by
      obtain ⟨m, rfl⟩ := hg P; rw [map_zsmul, AddMonoidHom.zsmul_apply]
      change m • Ψ Q = 0; rw [hQ, zsmul_zero]
  have hsub : IsAddCyclic Ψ.range := inferInstance
  let eΨ : (Hom.ofIsogeny φbar.dual).pointMapHom.ker ≃+ Ψ.range :=
    AddEquiv.ofBijective Ψ.rangeRestrict
      ⟨fun _ _ h ↦ hΨ_inj (congrArg Subtype.val h), Ψ.rangeRestrict_surjective⟩
  exact (AddEquiv.isAddCyclic e₂).mp ((AddEquiv.isAddCyclic eΨ).mpr hsub)

private lemma shortTwist_v_genericX {F : Type*} [Field F] (A B : F)
    {d : Fˣ} {s : (AlgebraicClosure F)ˣ}
    (hs2 : (s : AlgebraicClosure F) ^ 2 = algebraMap F (AlgebraicClosure F) (d : F))
    (h1 : shortTwistVariableChange s •
      ((shortCurve ((d : F) ^ 2 * A) ((d : F) ^ 3 * B)).toAffine.map
        (algebraMap F (AlgebraicClosure F))) =
      (shortCurve A B).toAffine.map (algebraMap F (AlgebraicClosure F))) :
    let v := variableChangeIsogeny (shortTwistVariableChange s) h1
    let ι := algebraMap F (AlgebraicClosure F)
    v.fieldPullback
        (FunctionField.map (shortCurve A B).toAffine ι (shortCurve A B).toAffine.genericX) =
      algebraMap (AlgebraicClosure F)
        ((shortCurve ((d : F) ^ 2 * A) ((d : F) ^ 3 * B)).toAffine.map ι).FunctionField
        (ι d)⁻¹ * ((shortCurve ((d : F) ^ 2 * A) ((d : F) ^ 3 * B)).toAffine.map ι).genericX := by
  intro v ι
  rw [FunctionField.map_genericX, genericX_def, fieldPullback_algebraMap,
    variableChangeIsogeny_pullback, variableChangePullback_apply, CoordinateRing.mk,
    AdjoinRoot.mk_C, CoordinateRing.variableChangeEquiv_symm_of_X]
  simp only [shortTwistVariableChange_u, shortTwistVariableChange_r, VariableChange.inv_def,
    zero_mul, neg_zero, Units.val_inv_eq_inv_val, inv_pow, map_mul, map_inv₀, map_zero,
    add_zero, genericX_def]
  rw [map_pow, ← IsScalarTower.algebraMap_apply, ← map_pow, inv_pow, hs2, map_inv₀]
  rfl

private lemma shortTwist_eval_comp {F : Type*} [Field F] {A B : F}
    (d : Fˣ) {s : (AlgebraicClosure F)ˣ}
    (hs2 : (s : AlgebraicClosure F) ^ 2 = algebraMap F (AlgebraicClosure F) (d : F))
    (h1 : shortTwistVariableChange s •
      ((shortCurve ((d : F) ^ 2 * A) ((d : F) ^ 3 * B)).toAffine.map
        (algebraMap F (AlgebraicClosure F))) =
      (shortCurve A B).toAffine.map (algebraMap F (AlgebraicClosure F))) (q : F[X]) :
    let ι := algebraMap F (AlgebraicClosure F)
    let W₁ := (shortCurve A B).toAffine
    let W₁t := (shortCurve ((d : F) ^ 2 * A) ((d : F) ^ 3 * B)).toAffine
    let v₁ := variableChangeIsogeny (shortTwistVariableChange s) h1
    FunctionField.map W₁t ι (aeval W₁t.genericX (q.comp (C ((d : F)⁻¹) * X))) =
      v₁.fieldPullback (FunctionField.map W₁ ι (aeval W₁.genericX q)) := by
  intro ι W₁ W₁t v₁
  rw [aeval_comp, aeval_mul, aeval_C, aeval_X, aeval_def, aeval_def, hom_eval₂]
  have hcomp_apply (z : W₁.FunctionField) :
      v₁.fieldPullback (FunctionField.map W₁ ι z) =
        (v₁.fieldPullback.toRingHom.comp (FunctionField.map W₁ ι)) z := rfl
  rw [hcomp_apply, hom_eval₂]
  have hf : (FunctionField.map W₁t ι).comp (algebraMap F W₁t.FunctionField) =
      (v₁.fieldPullback.toRingHom.comp (FunctionField.map W₁ ι)).comp
        (algebraMap F W₁.FunctionField) := by
    ext c; simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [FunctionField.map_algebraMap, FunctionField.map_algebraMap, AlgHom.commutes]
  have hx : FunctionField.map W₁t ι (algebraMap F W₁t.FunctionField (d : F)⁻¹ * W₁t.genericX) =
      v₁.fieldPullback (FunctionField.map W₁ ι W₁.genericX) := by
    rw [map_mul, FunctionField.map_algebraMap, FunctionField.map_genericX, map_inv₀]
    exact (shortTwist_v_genericX A B hs2 h1).symm
  rw [hf]; exact congrArg (eval₂ _ · q) hx

/-- Twisting a short-curve isogeny by `d : Fˣ` preserves `IsCyclicOfDegree`. -/
theorem isCyclicOfDegree_quadraticTwistShort {F : Type*} [Field F] {A B A' B' : F}
    (hE : (shortCurve A B).IsElliptic) (hE' : (shortCurve A' B').IsElliptic)
    (φ : Isogeny (shortCurve A B).toAffine (shortCurve A' B').toAffine) (d : Fˣ) {N : ℕ} :
    @IsCyclicOfDegree F _ _ _ (isElliptic_shortCurve_twist A B hE d)
      (quadraticTwistShort hE hE' φ d) N ↔ @IsCyclicOfDegree F _ _ _ hE φ N := by
  let _ := hE
  let _ := isElliptic_shortCurve_twist A B hE d
  let _ := Classical.decEq (AlgebraicClosure F)
  let ι := algebraMap F (AlgebraicClosure F)
  obtain ⟨s₀, hs₀⟩ := IsAlgClosed.isSquare (ι d)
  have hs0_ne : s₀ ≠ 0 := fun h0 ↦
    (map_ne_zero_iff ι ι.injective).mpr d.ne_zero (by rw [hs₀, h0, mul_zero])
  let s : (AlgebraicClosure F)ˣ := Units.mk0 s₀ hs0_ne
  have hs2 : (s : AlgebraicClosure F) ^ 2 = ι d := by rw [Units.val_mk0, sq, ← hs₀]
  have h1 := shortTwistVariableChange_smul A B hs2
  have h2 := shortTwistVariableChange_smul A' B' hs2
  let W₁ := (shortCurve A B).toAffine; let W₂ := (shortCurve A' B').toAffine
  let W₁t := (shortCurve ((d : F) ^ 2 * A) ((d : F) ^ 3 * B)).toAffine
  let W₂t := (shortCurve ((d : F) ^ 2 * A') ((d : F) ^ 3 * B')).toAffine
  have h1a : shortTwistVariableChange s • (W₁t.map ι) = W₁.map ι :=
    congrArg WeierstrassCurve.toAffine h1
  have h2a : shortTwistVariableChange s • (W₂t.map ι) = W₂.map ι :=
    congrArg WeierstrassCurve.toAffine h2
  let v₁ := variableChangeIsogeny (shortTwistVariableChange s) h1a
  let v₂ := variableChangeIsogeny (shortTwistVariableChange s) h2a
  have hsq : v₂.comp ((quadraticTwistShort hE hE' φ d).map ι) = (φ.map ι).comp v₁ := by
    apply Isogeny.ext; apply CoordinateRing.algHom_ext
    · have hX₂ := congrArg ((quadraticTwistShort hE hE' φ d).map ι).fieldPullback
        (shortTwist_v_genericX A' B' hs2 h2a)
      rw [comp_pullback, AlgHom.comp_apply, comp_pullback, AlgHom.comp_apply, map_pullback,
        CoordinatePullback.map_of_X, ← fieldPullback_algebraMap, ← AdjoinRoot.mk_C,
        ← CoordinateRing.mk, ← genericX_def, ← FunctionField.map_genericX W₂ ι,
        hX₂, map_mul, AlgHom.commutes, ← FunctionField.map_genericX W₂t ι,
        map_fieldPullback_map, genericX_def W₂t, fieldPullback_algebraMap, CoordinateRing.mk,
        AdjoinRoot.mk_C]
      dsimp only [W₁, W₂, W₁t, W₂t]
      rw [pullback_of_X_quadraticTwistShort, aeval_mul, aeval_C, map_div₀, map_mul,
        FunctionField.map_algebraMap, shortTwist_eval_comp d hs2 h1a,
        shortTwist_eval_comp d hs2 h1a]
      have hφX : φ.pullback (AdjoinRoot.of (shortCurve A' B').toAffine.polynomial X) =
          aeval (shortCurve A B).toAffine.genericX φ.xRatFunc.num /
            aeval (shortCurve A B).toAffine.genericX φ.xRatFunc.denom := by
        calc φ.pullback (AdjoinRoot.of (shortCurve A' B').toAffine.polynomial X)
            = φ.fieldPullback (shortCurve A' B').toAffine.genericX := by
              rw [genericX_def, fieldPullback_algebraMap, CoordinateRing.mk, AdjoinRoot.mk_C]
          _ = algebraMap (RatFunc F) (shortCurve A B).toAffine.FunctionField φ.xRatFunc :=
              (algebraMap_xRatFunc φ).symm
          _ = algebraMap (RatFunc F) (shortCurve A B).toAffine.FunctionField
                (algebraMap F[X] (RatFunc F) φ.xRatFunc.num /
                  algebraMap F[X] (RatFunc F) φ.xRatFunc.denom) :=
              congrArg _ (RatFunc.num_div_denom φ.xRatFunc).symm
          _ = aeval (shortCurve A B).toAffine.genericX φ.xRatFunc.num /
                aeval (shortCurve A B).toAffine.genericX φ.xRatFunc.denom := by
              rw [map_div₀, ← IsScalarTower.algebraMap_apply F[X] (RatFunc F),
                ← IsScalarTower.algebraMap_apply F[X] (RatFunc F),
                algebraMap_eq_aeval_genericX, algebraMap_eq_aeval_genericX]
      rw [hφX, map_div₀, map_div₀, ← mul_div_assoc, ← mul_assoc, ← map_mul,
        inv_mul_cancel₀ ((map_ne_zero_iff _ ι.injective).mpr d.ne_zero), map_one, one_mul]
    · have hY₂ : v₂.pullback (AdjoinRoot.root (W₂.map ι).polynomial) =
          algebraMap (AlgebraicClosure F) (W₂t.map ι).FunctionField
            ((s⁻¹ : (AlgebraicClosure F)ˣ) : AlgebraicClosure F) ^ 3 * (W₂t.map ι).genericY := by
        rw [variableChangeIsogeny_pullback, variableChangePullback_apply,
          CoordinateRing.variableChangeEquiv_symm_root]
        simp [shortTwistVariableChange_u, shortTwistVariableChange_r, shortTwistVariableChange_s,
          shortTwistVariableChange_t, VariableChange.inv_def,
          ← IsScalarTower.algebraMap_apply, genericY_def]
      have hY₁ : v₁.fieldPullback (FunctionField.map W₁ ι W₁.genericY) =
          algebraMap (AlgebraicClosure F) (W₁t.map ι).FunctionField
            ((s⁻¹ : (AlgebraicClosure F)ˣ) : AlgebraicClosure F) ^ 3 * (W₁t.map ι).genericY := by
        rw [FunctionField.map_genericY, genericY_def, fieldPullback_algebraMap,
          variableChangeIsogeny_pullback, variableChangePullback_apply, CoordinateRing.mk,
          AdjoinRoot.mk_X, CoordinateRing.variableChangeEquiv_symm_root]
        simp [shortTwistVariableChange_u, shortTwistVariableChange_r, shortTwistVariableChange_s,
          shortTwistVariableChange_t, VariableChange.inv_def,
          ← IsScalarTower.algebraMap_apply, genericY_def]
      rw [comp_pullback, AlgHom.comp_apply, comp_pullback, AlgHom.comp_apply, map_pullback,
        CoordinatePullback.map_root, hY₂, map_mul, map_pow, AlgHom.commutes,
        ← FunctionField.map_genericY W₂t ι, map_fieldPullback_map,
        genericY_def W₂t, fieldPullback_algebraMap, CoordinateRing.mk, AdjoinRoot.mk_X]
      dsimp only [W₂t]; rw [pullback_root_quadraticTwistShort]
      have hφY : φ.pullback (AdjoinRoot.root W₂.polynomial) =
          (aeval W₁.genericX (yRatFunc hE hE' φ).num /
            aeval W₁.genericX (yRatFunc hE hE' φ).denom) * W₁.genericY := by
        calc φ.pullback (AdjoinRoot.root W₂.polynomial)
            = φ.fieldPullback W₂.genericY := by
              rw [genericY_def, fieldPullback_algebraMap, CoordinateRing.mk, AdjoinRoot.mk_X]
          _ = algebraMap (RatFunc F) W₁.FunctionField (yRatFunc hE hE' φ) * W₁.genericY :=
              fieldPullback_genericY_eq_yRatFunc hE hE' φ
          _ = algebraMap (RatFunc F) W₁.FunctionField
                (algebraMap F[X] (RatFunc F) (yRatFunc hE hE' φ).num /
                  algebraMap F[X] (RatFunc F) (yRatFunc hE hE' φ).denom) * W₁.genericY :=
              congrArg (· * W₁.genericY)
                (congrArg _ (RatFunc.num_div_denom (yRatFunc hE hE' φ)).symm)
          _ = (aeval W₁.genericX (yRatFunc hE hE' φ).num /
                aeval W₁.genericX (yRatFunc hE hE' φ).denom) * W₁.genericY := by
              rw [map_div₀, ← IsScalarTower.algebraMap_apply F[X] (RatFunc F),
                ← IsScalarTower.algebraMap_apply F[X] (RatFunc F),
                algebraMap_eq_aeval_genericX, algebraMap_eq_aeval_genericX]
      rw [hφY, map_mul, map_div₀, map_mul, map_div₀, map_mul, map_div₀,
        shortTwist_eval_comp d hs2 h1a, shortTwist_eval_comp d hs2 h1a, hY₁,
        FunctionField.map_genericY]
      dsimp only [W₁, W₁t, v₁, ι]; ring
  rw [isCyclicOfDegree_iff, isCyclicOfDegree_iff, degree_quadraticTwistShort]
  refine and_congr_right fun _ ↦ ?_; dsimp only
  have hk1 : (v₂.comp ((quadraticTwistShort hE hE' φ d).map ι)).ker =
      ((quadraticTwistShort hE hE' φ d).map ι).ker :=
    ker_comp_of_degree_eq_one v₂ _ (degree_variableChangeIsogeny _ _)
  rw [← hk1, hsq]
  let φbar : Isogeny ((shortCurve A B).baseChange (AlgebraicClosure F)).toAffine
      ((shortCurve A' B').baseChange (AlgebraicClosure F)).toAffine := φ.map ι
  change IsAddCyclic
      (φbar.comp (variableChangeIsogeny (shortTwistVariableChange s)
        (congrArg WeierstrassCurve.toAffine h1))).ker ↔
    IsAddCyclic φbar.ker
  rw [← kerOn_isAddCyclic_iff, kerOn_comp_variableChangeIsogeny φbar _ h1]
  exact (AddEquiv.isAddCyclic
    ((kerOn φbar).equivMapOfInjective
      (pointAddEquivVariableChange (shortTwistVariableChange s) h1).symm.toAddMonoidHom
      (pointAddEquivVariableChange (shortTwistVariableChange s) h1).symm.injective)).symm.trans
    (kerOn_isAddCyclic_iff φbar)

/-- Over a characteristic-zero field, composing cyclic isogenies of coprime degrees produces a
cyclic isogeny of the product degree. -/
theorem IsCyclicOfDegree.comp_coprime {K : Type*} [Field K] [CharZero K]
    {W₀ W₁ W₂ : WeierstrassCurve K} [W₀.IsElliptic] [W₁.IsElliptic] [W₂.IsElliptic]
    {φ : Isogeny W₀.toAffine W₁.toAffine} {ψ : Isogeny W₁.toAffine W₂.toAffine}
    {M L : ℕ} (hφ : IsCyclicOfDegree φ M) (hψ : IsCyclicOfDegree ψ L) (hcop : M.Coprime L) :
    IsCyclicOfDegree (ψ.comp φ) (L * M) := by
  let _ := Classical.decEq (AlgebraicClosure K)
  let ι := algebraMap K (AlgebraicClosure K)
  let φbar := φ.map ι; let ψbar := ψ.map ι
  refine ⟨by rw [Isogeny.degree_comp, hφ.1, hψ.1], ?_⟩; dsimp only; rw [Isogeny.comp_map]
  obtain ⟨eφ⟩ := pointMapHom_ker_equiv_ker φbar; obtain ⟨eψ⟩ := pointMapHom_ker_equiv_ker ψbar
  obtain ⟨eψφ⟩ := pointMapHom_ker_equiv_ker (ψbar.comp φbar)
  have hcycφ : IsAddCyclic (Hom.ofIsogeny φbar).pointMapHom.ker :=
    (AddEquiv.isAddCyclic eφ).mpr hφ.2
  have hcycψ : IsAddCyclic (Hom.ofIsogeny ψbar).pointMapHom.ker :=
    (AddEquiv.isAddCyclic eψ).mpr hψ.2
  let f : (Hom.ofIsogeny (ψbar.comp φbar)).pointMapHom.ker →+
      (Hom.ofIsogeny ψbar).pointMapHom.ker :=
    { toFun := fun P ↦ ⟨(Hom.ofIsogeny φbar).pointMap P.1, by
        rw [Hom.mem_ker_pointMapHom_iff, ← Hom.comp_pointMap, Hom.ofIsogeny_comp_ofIsogeny]
        exact (Hom.mem_ker_pointMapHom_iff _ _).mp P.2⟩
      map_zero' := Subtype.ext (Hom.pointMap_zero _)
      map_add' := fun _ _ ↦ Subtype.ext (Hom.pointMap_add _ _ _) }
  let ek : f.ker ≃+ (Hom.ofIsogeny φbar).pointMapHom.ker :=
    { toFun := fun P ↦ ⟨P.1.1, by
        have hp : f P.1 = 0 := P.2
        exact (Hom.mem_ker_pointMapHom_iff _ _).mpr (congrArg Subtype.val hp)⟩
      invFun := fun P ↦ ⟨⟨P.1, by
        rw [Hom.mem_ker_pointMapHom_iff, ← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap,
          (Hom.mem_ker_pointMapHom_iff _ _).mp P.2, Hom.pointMap_zero]⟩,
        Subtype.ext ((Hom.mem_ker_pointMapHom_iff _ _).mp P.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have : IsAddCyclic f.ker := (AddEquiv.isAddCyclic ek).mpr hcycφ
  have hcard_ker : Nat.card f.ker = M := by
    rw [Nat.card_congr ek.toEquiv, Nat.card_congr eφ.toEquiv, card_ker_eq_degree,
      Isogeny.degree_map, hφ.1]
  have hdvd_rng : Nat.card f.range ∣ L := by
    have hr := AddSubgroup.card_addSubgroup_dvd_card f.range
    rwa [Nat.card_congr eψ.toEquiv, card_ker_eq_degree, Isogeny.degree_map, hψ.1] at hr
  exact (AddEquiv.isAddCyclic eψφ).mp (AddGroup.isAddCyclic_of_coprime_card_range_card_ker f
    (hcard_ker ▸ hcop.coprime_dvd_right hdvd_rng))

private lemma torsionBy_le_of_not_isAddCyclic_prime_pow {L : Type*} [Field L] [DecidableEq L]
    [IsSepClosed L] (W : WeierstrassCurve L) [W.IsElliptic] {p k : ℕ} (hp : p.Prime)
    (hpL : (p : L) ≠ 0) (H : AddSubgroup W.toAffine.Point) (hcard : Nat.card H = p ^ k)
    (hk : 1 ≤ k) (hnc : ¬ IsAddCyclic H) :
    AddSubgroup.torsionBy W.toAffine.Point (p : ℤ) ≤ H := by
  have : Finite H := Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero k hp.ne_zero)
  obtain ⟨ι, _, n, hn_gt, ⟨E⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' H
  have hne0 : ∀ i, NeZero (n i) := fun i ↦ ⟨by have := hn_gt i; omega⟩
  have hprod : ∏ i : ι, n i = p ^ k := by
    rw [← hcard, Nat.card_congr E.toEquiv, Nat.card_congr (DirectSum.addEquivProd _).toEquiv,
      Nat.card_pi]; simp only [Nat.card_zmod]
  have h2ι : 2 ≤ Fintype.card ι := by
    by_contra hlt; rcases (by omega : Fintype.card ι = 0 ∨ Fintype.card ι = 1) with h0 | h1
    · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
      rw [Finset.univ_eq_empty, Finset.prod_empty] at hprod
      exact absurd hprod.symm (Nat.ne_of_gt (one_lt_pow₀ hp.one_lt (by omega)))
    · obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp h1
      let _ : Unique ι := ⟨⟨i₀⟩, hi₀⟩
      have ei : H ≃+ ZMod (n default) := E.trans ((DirectSum.addEquivProd _).trans
        (AddEquiv.piUnique fun i ↦ ZMod (n i)))
      exact hnc ((AddEquiv.isAddCyclic ei).mpr inferInstance)
  let T_H := AddSubgroup.torsionBy H (p : ℤ)
  have hcard_T : Nat.card T_H = p ^ Fintype.card ι := by
    rw [Nat.card_congr
        (AddEquiv.torsionByCongr (E.trans (DirectSum.addEquivProd _)) (p : ℤ)).toEquiv,
      Nat.card_congr (TauCeti.AddSubgroup.torsionByPiEquiv (fun i ↦ ZMod (n i)) (p : ℤ)).toEquiv,
      Nat.card_pi]
    calc ∏ i : ι, Nat.card (AddSubgroup.torsionBy (ZMod (n i)) (p : ℤ))
        = ∏ _i : ι, p := Finset.prod_congr rfl fun i _ ↦ by
          obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow hp).mp
            (hprod ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
          have ha0 : a ≠ 0 := fun h0 ↦ by have := hn_gt i; rw [ha, h0, pow_zero] at this; omega
          have hker : AddSubgroup.torsionBy (ZMod (n i)) (p : ℤ) =
              (nsmulAddMonoidHom (α := ZMod (n i)) p).ker := by
            ext x; simp [Submodule.mem_torsionBy_iff]
          rw [hker, IsAddCyclic.card_nsmulAddMonoidHom_ker (ZMod (n i)) p, Nat.card_zmod]
          exact Nat.gcd_eq_right (ha ▸ dvd_pow_self p ha0)
      _ = p ^ Fintype.card ι := by simp
  let ιT : T_H →+ AddSubgroup.torsionBy W.toAffine.Point (p : ℤ) :=
    { toFun := fun y ↦ ⟨y.1.1, by
        have hy : (p : ℤ) • y.1 = 0 := (Submodule.mem_torsionBy_iff (p : ℤ) y.1).mp y.2
        exact (Submodule.mem_torsionBy_iff (p : ℤ) y.1.1).mpr (congrArg Subtype.val hy)⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hWcard : Nat.card (AddSubgroup.torsionBy W.toAffine.Point (p : ℤ)) = p ^ 2 := by
    convert W.natCard_torsionBy (n := (p : ℤ)) (by exact_mod_cast hpL); simp [Int.natAbs_natCast]
  have : Finite (AddSubgroup.torsionBy W.toAffine.Point (p : ℤ)) :=
    Nat.finite_of_card_ne_zero (hWcard ▸ pow_ne_zero 2 hp.ne_zero)
  have : Finite T_H := Nat.finite_of_card_ne_zero (hcard_T ▸ pow_ne_zero _ hp.ne_zero)
  have := Fintype.ofFinite (AddSubgroup.torsionBy W.toAffine.Point (p : ℤ))
  have := Fintype.ofFinite T_H
  have hle_card :
      Fintype.card (AddSubgroup.torsionBy W.toAffine.Point (p : ℤ)) ≤ Fintype.card T_H := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hWcard, hcard_T]
    exact Nat.pow_le_pow_right hp.pos h2ι
  have hinj : Function.Injective ιT := fun _ _ h ↦ Subtype.ext (Subtype.ext
    (congrArg (fun z : AddSubgroup.torsionBy W.toAffine.Point (p : ℤ) ↦ (z : W.toAffine.Point)) h))
  have hsurj : Function.Surjective ιT := ((Fintype.bijective_iff_injective_and_card ιT).mpr
    ⟨hinj, le_antisymm (Fintype.card_le_of_injective ιT hinj) hle_card⟩).2
  intro x hx; obtain ⟨⟨y, _⟩, hyx⟩ := hsurj ⟨x, hx⟩
  have hval : y.1 = x :=
    congrArg (fun z : AddSubgroup.torsionBy W.toAffine.Point (p : ℤ) ↦ (z : W.toAffine.Point)) hyx
  exact hval ▸ y.2

private lemma j_eq_of_ker_eq {K : Type*} [Field K] {W₁ W₂ W₃ : WeierstrassCurve K}
    [W₁.IsElliptic] [W₂.IsElliptic] [W₃.IsElliptic]
    (φ : Isogeny (W₁.baseChange (AlgebraicClosure K)).toAffine
      (W₂.baseChange (AlgebraicClosure K)).toAffine)
    (ψ : Isogeny (W₁.baseChange (AlgebraicClosure K)).toAffine
      (W₃.baseChange (AlgebraicClosure K)).toAffine)
    (hker : let _ := Classical.decEq (AlgebraicClosure K); φ.ker = ψ.ker)
    (hφ : let _ := Classical.decEq (AlgebraicClosure K); Nat.card φ.ker = φ.degree)
    (hψ : let _ := Classical.decEq (AlgebraicClosure K); Nat.card ψ.ker = ψ.degree) :
    W₂.j = W₃.j := by
  let _ := Classical.decEq (AlgebraicClosure K)
  obtain ⟨C, hC, -⟩ := (existsUnique_variableChangeIsogeny_comp_eq_of_ker_eq hφ hψ hker).exists
  have hC' := variableChange_toAffine_eq hC
  have hj : (W₂.baseChange (AlgebraicClosure K)).j = (W₃.baseChange (AlgebraicClosure K)).j := by
    rw [← WeierstrassCurve.variableChange_j (W₂.baseChange (AlgebraicClosure K)) C]; simp only [hC']
  change (W₂.map (algebraMap K (AlgebraicClosure K))).j =
    (W₃.map (algebraMap K (AlgebraicClosure K))).j at hj
  rw [WeierstrassCurve.map_j, WeierstrassCurve.map_j] at hj
  exact (algebraMap K (AlgebraicClosure K)).injective hj

private lemma addSubgroup_eq_of_le_of_card_eq {G : Type*} [AddGroup G] {H K : AddSubgroup G}
    [Finite K] (hle : H ≤ K) (hcard : Nat.card H = Nat.card K) : H = K := by
  have : Finite H := Nat.finite_of_card_ne_zero (hcard ▸ Nat.card_pos.ne')
  have := Fintype.ofFinite H; have := Fintype.ofFinite K
  have hsurj : Function.Surjective (AddSubgroup.inclusion hle) :=
    ((Fintype.bijective_iff_injective_and_card (AddSubgroup.inclusion hle)).mpr
      ⟨AddSubgroup.inclusion_injective hle,
        by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard]⟩).2
  ext x; refine ⟨fun hx ↦ hle hx, fun hx ↦ ?_⟩
  obtain ⟨y, hy⟩ := hsurj ⟨x, hx⟩
  have hval : (y : G) = x := congrArg (fun z : K ↦ (z : G)) hy
  exact hval ▸ y.2

/-- Over a characteristic-zero field, composing two `p`-isogenies `W₀ → W₁ → W₂` with
`W₀.j ≠ W₂.j` yields a cyclic `p ^ 2`-isogeny. -/
theorem IsCyclicOfDegree.comp_two_prime {K : Type*} [Field K] [CharZero K]
    {p : ℕ} (hp : p.Prime) {W₀ W₁ W₂ : WeierstrassCurve K}
    [W₀.IsElliptic] [W₂.IsElliptic]
    {φ₁ : Isogeny W₀.toAffine W₁.toAffine} {φ₂ : Isogeny W₁.toAffine W₂.toAffine}
    (h₁ : φ₁.degree = p) (h₂ : φ₂.degree = p) (hj : W₀.j ≠ W₂.j) :
    IsCyclicOfDegree (φ₂.comp φ₁) (p ^ 2) := by
  let _ := Classical.decEq (AlgebraicClosure K)
  let ι := algebraMap K (AlgebraicClosure K)
  refine ⟨by rw [Isogeny.degree_comp, h₂, h₁, sq], ?_⟩; dsimp only; rw [Isogeny.comp_map]
  by_contra hnc
  let ψ : Isogeny (W₀.baseChange (AlgebraicClosure K)).toAffine
      (W₂.baseChange (AlgebraicClosure K)).toAffine := (φ₂.map ι).comp (φ₁.map ι)
  have hdegψ : ψ.degree = p ^ 2 := by
    change ((φ₂.map ι).comp (φ₁.map ι)).degree = p ^ 2
    rw [Isogeny.degree_comp, Isogeny.degree_map, Isogeny.degree_map, h₂, h₁, sq]
  have hcardψ := card_ker_eq_degree (W₁ := (W₀.baseChange (AlgebraicClosure K)).toAffine)
    (W₂ := (W₂.baseChange (AlgebraicClosure K)).toAffine) ψ
  have hcard : Nat.card ψ.ker = p ^ 2 := hcardψ.trans hdegψ
  have hle := torsionBy_le_of_not_isAddCyclic_prime_pow
    ((W₀.baseChange (AlgebraicClosure K))⁄(AlgebraicClosure K)) hp
    (Nat.cast_ne_zero.mpr hp.ne_zero) ψ.ker hcard (by decide) hnc
  let mulP := mulByIntIsogenyOfNeZero (W₀.baseChange (AlgebraicClosure K)).toAffine
    (Int.natCast_ne_zero.mpr hp.ne_zero)
  have hcard_mulP := card_ker_eq_degree (W₁ := (W₀.baseChange (AlgebraicClosure K)).toAffine)
    (W₂ := (W₀.baseChange (AlgebraicClosure K)).toAffine) mulP
  have hcard_mul : Nat.card mulP.ker = p ^ 2 := by
    rw [hcard_mulP, degree_mulByIntIsogenyOfNeZero, Int.natAbs_natCast]
  have : Finite ψ.ker := Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero 2 hp.ne_zero)
  have hker_mul : mulP.ker =
      AddSubgroup.torsionBy
        (((W₀.baseChange (AlgebraicClosure K)).toAffine⁄(AlgebraicClosure K)).toAffine.Point)
        (p : ℤ) := by
    ext P
    exact (mem_ker_mulByIntIsogenyOfNeZero_iff _ _).trans (Submodule.mem_torsionBy_iff _ P).symm
  have hker_eq : mulP.ker = ψ.ker :=
    addSubgroup_eq_of_le_of_card_eq (hker_mul.symm ▸ hle) (hcard_mul.trans hcard.symm)
  exact hj (j_eq_of_ker_eq (W₁ := W₀) (W₂ := W₀) (W₃ := W₂) mulP ψ hker_eq hcard_mulP hcardψ)

/-- Over a characteristic-zero field, composing three `p`-isogenies `W₀ → W₁ → W₂ → W₃` with
`W₀.j ≠ W₂.j` and `W₁.j ≠ W₃.j` yields a cyclic `p ^ 3`-isogeny. -/
theorem IsCyclicOfDegree.comp_three_prime {K : Type*} [Field K] [CharZero K]
    {p : ℕ} (hp : p.Prime) {W₀ W₁ W₂ W₃ : WeierstrassCurve K}
    [W₀.IsElliptic] [W₁.IsElliptic] [W₂.IsElliptic] [W₃.IsElliptic]
    {φ₁ : Isogeny W₀.toAffine W₁.toAffine} {φ₂ : Isogeny W₁.toAffine W₂.toAffine}
    {φ₃ : Isogeny W₂.toAffine W₃.toAffine}
    (h₁ : φ₁.degree = p) (h₂ : φ₂.degree = p) (h₃ : φ₃.degree = p)
    (hj₀₂ : W₀.j ≠ W₂.j) (hj₁₃ : W₁.j ≠ W₃.j) :
    IsCyclicOfDegree (φ₃.comp (φ₂.comp φ₁)) (p ^ 3) := by
  let _ := Classical.decEq (AlgebraicClosure K)
  let ι := algebraMap K (AlgebraicClosure K)
  refine ⟨by rw [Isogeny.degree_comp, Isogeny.degree_comp, h₃, h₂, h₁]; ring, ?_⟩
  dsimp only; rw [Isogeny.comp_map, Isogeny.comp_map]; by_contra hnc
  let ψ₁ : Isogeny (W₀.baseChange (AlgebraicClosure K)).toAffine
      (W₁.baseChange (AlgebraicClosure K)).toAffine := φ₁.map ι
  let ψ₂ : Isogeny (W₁.baseChange (AlgebraicClosure K)).toAffine
      (W₂.baseChange (AlgebraicClosure K)).toAffine := φ₂.map ι
  let ψ₃ : Isogeny (W₂.baseChange (AlgebraicClosure K)).toAffine
      (W₃.baseChange (AlgebraicClosure K)).toAffine := φ₃.map ι
  let ψ := ψ₃.comp (ψ₂.comp ψ₁)
  have hdeg₁ : ψ₁.degree = p := (Isogeny.degree_map φ₁ ι).trans h₁
  have hdeg₂ : ψ₂.degree = p := (Isogeny.degree_map φ₂ ι).trans h₂
  have hdeg₃ : ψ₃.degree = p := (Isogeny.degree_map φ₃ ι).trans h₃
  have hcard : Nat.card ψ.ker = p ^ 3 := by
    rw [card_ker_eq_degree (W₁ := (W₀.baseChange (AlgebraicClosure K)).toAffine)
      (W₂ := (W₃.baseChange (AlgebraicClosure K)).toAffine) ψ,
      Isogeny.degree_comp, Isogeny.degree_comp, hdeg₃, hdeg₂, hdeg₁]; ring
  have hle := torsionBy_le_of_not_isAddCyclic_prime_pow
    ((W₀.baseChange (AlgebraicClosure K))⁄(AlgebraicClosure K)) hp
    (Nat.cast_ne_zero.mpr hp.ne_zero) ψ.ker hcard (by decide) hnc
  let mulP := mulByIntIsogenyOfNeZero (W₀.baseChange (AlgebraicClosure K)).toAffine
    (Int.natCast_ne_zero.mpr hp.ne_zero)
  have hcard_mulP := card_ker_eq_degree (W₁ := (W₀.baseChange (AlgebraicClosure K)).toAffine)
    (W₂ := (W₀.baseChange (AlgebraicClosure K)).toAffine) mulP
  have hker_mul : mulP.ker =
      AddSubgroup.torsionBy
        (((W₀.baseChange (AlgebraicClosure K)).toAffine⁄(AlgebraicClosure K)).toAffine.Point)
        (p : ℤ) := by
    ext P
    exact (mem_ker_mulByIntIsogenyOfNeZero_iff _ _).trans (Submodule.mem_torsionBy_iff _ P).symm
  obtain ⟨χ, hχ, -⟩ := (existsUnique_comp_eq_iff_ker_le hcard_mulP ψ).mpr (hker_mul.symm ▸ hle)
  have hmul_eq : mulP = ψ₁.dual.comp ψ₁ := by rw [dual_comp, mulByIntIsogeny_inj, hdeg₁]
  rw [hmul_eq, ← Isogeny.comp_assoc] at hχ
  have h23 : χ.comp ψ₁.dual = ψ₃.comp ψ₂ :=
    comp_right_injective ψ₁ (by simpa [Isogeny.comp_assoc] using hχ)
  have hle₁ : ψ₁.dual.ker ≤ (ψ₃.comp ψ₂).ker := h23 ▸ ker_le_ker_comp χ ψ₁.dual
  have hcyc23 : IsAddCyclic (ψ₃.comp ψ₂).ker := by
    have hc := (IsCyclicOfDegree.comp_two_prime hp h₂ h₃ hj₁₃).2
    dsimp only at hc; rw [Isogeny.comp_map] at hc; exact hc
  have hc1d := card_ker_eq_degree (W₁ := (W₁.baseChange (AlgebraicClosure K)).toAffine)
    (W₂ := (W₀.baseChange (AlgebraicClosure K)).toAffine) ψ₁.dual
  have hc2 := card_ker_eq_degree (W₁ := (W₁.baseChange (AlgebraicClosure K)).toAffine)
    (W₂ := (W₂.baseChange (AlgebraicClosure K)).toAffine) ψ₂
  have hcard1d : Nat.card ψ₁.dual.ker = p := by rw [hc1d, degree_dual, hdeg₁]
  have hcard2 : Nat.card ψ₂.ker = p := by rw [hc2, hdeg₂]
  have : IsAddCyclic (ψ₃.comp ψ₂).ker := hcyc23
  have : Finite ψ₁.dual.ker := Nat.finite_of_card_ne_zero (hcard1d ▸ hp.ne_zero)
  have : Finite ψ₂.ker := Nat.finite_of_card_ne_zero (hcard2 ▸ hp.ne_zero)
  have hker12 : ψ₁.dual.ker = ψ₂.ker := by
    let S₁ := ψ₁.dual.ker.addSubgroupOf (ψ₃.comp ψ₂).ker
    let S₂ := ψ₂.ker.addSubgroupOf (ψ₃.comp ψ₂).ker
    have hS : S₁ = S₂ := (IsAddCyclic.addSubgroup_eq_iff_card_eq).mpr (by
      rw [Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe hle₁).toEquiv,
        Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe (ker_le_ker_comp ψ₃ ψ₂)).toEquiv,
        hcard1d, hcard2])
    ext x
    exact ⟨fun hx ↦ by
        have hmem : (⟨x, hle₁ hx⟩ : (ψ₃.comp ψ₂).ker) ∈ S₁ := hx
        rw [hS] at hmem; exact hmem,
      fun hx ↦ by
        have hmem : (⟨x, ker_le_ker_comp ψ₃ ψ₂ hx⟩ : (ψ₃.comp ψ₂).ker) ∈ S₂ := hx
        rw [← hS] at hmem; exact hmem⟩
  exact hj₀₂ (j_eq_of_ker_eq (W₁ := W₁) (W₂ := W₀) (W₃ := W₂) ψ₁.dual ψ₂ hker12 hc1d hc2)

end CyclicIsogeny

end WeierstrassCurve
