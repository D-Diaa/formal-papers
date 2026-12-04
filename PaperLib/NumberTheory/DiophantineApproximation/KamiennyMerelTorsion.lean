module

public import PaperLib.AlgebraicGeometry.AbelianVariety.MazurTorsion
public import TauCeti.AlgebraicGeometry.EllipticCurve.CurveX3SubX
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.WorkedExamples.Curve37a1

import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure

/-!
# Uniform Elliptic Curve Torsion over Number Fields

This module formalizes uniform torsion exponents and strict torsion order bounds for families of
additive commutative groups and elliptic curves over number fields, proves (under standard Lean
axioms) structural equivalences, torsion cardinality bounds, base-case witnesses, and
hypothesis-sharpness counterexamples, and deduces the explicit degree-`1` uniform torsion exponent
`12!` over `ℚ` from Mazur's rational torsion theorem (`@[megatheorem_corollary]`).

## Main declarations

- **Under standard Lean axioms, family torsion API (`PaperLib.AddCommGroup`)**:
  `PaperLib.AddCommGroup.HasUniformTorsionExponent`,
  `PaperLib.AddCommGroup.hasUniformTorsionExponent_iff`,
  `PaperLib.AddCommGroup.HasUniformTorsionOrderLt`,
  `PaperLib.AddCommGroup.hasUniformTorsionOrderLt_iff`,
  `PaperLib.AddCommGroup.factorial_nsmul_eq_zero_of_addOrderOf_le`,
  `PaperLib.AddCommGroup.hasUniformTorsionOrderLt_of_exponent`,
  `PaperLib.AddCommGroup.hasUniformTorsionExponent_factorial_of_orderLt`,
  `PaperLib.AddCommGroup.exists_uniformTorsionExponent_iff_exists_orderLt`,
  `PaperLib.AddCommGroup.finTwoThreeFamily`,
  `PaperLib.AddCommGroup.hasUniformTorsionExponent_finTwoThreeFamily_six`,
  `PaperLib.AddCommGroup.exists_nontrivial_hasUniformTorsionExponent`,
  `PaperLib.AddCommGroup.exists_nontrivial_not_hasUniformTorsionExponent`,
  `PaperLib.AddCommGroup.exists_nontrivial_hasUniformTorsionOrderLt`,
  `PaperLib.AddCommGroup.exists_nontrivial_not_hasUniformTorsionOrderLt`.
- **Under standard Lean axioms, elliptic uniform torsion API & cardinality bound
  (`PaperLib.WeierstrassCurve`)**:
  `PaperLib.WeierstrassCurve.IsUniformEllipticTorsionExp`,
  `PaperLib.WeierstrassCurve.isUniformEllipticTorsionExp_def`,
  `PaperLib.WeierstrassCurve.isUniformEllipticTorsionExp_iff`,
  `PaperLib.WeierstrassCurve.IsUniformEllipticTorsionExp.mono`,
  `PaperLib.WeierstrassCurve.IsUniformEllipticTorsionExp.nsmul_eq_zero_univ`,
  `PaperLib.WeierstrassCurve.isUniformEllipticTorsionExp_iff_jacobian`,
  `PaperLib.WeierstrassCurve.exists_isUniformEllipticTorsionExp_iff_exact_degree`,
  `PaperLib.WeierstrassCurve.exists_isUniformEllipticTorsionExp_iff_exists_addOrderOf_lt`,
  `PaperLib.WeierstrassCurve.isUniformEllipticTorsionExp_one_of_forall_isMazurTorsionGroup`,
  `PaperLib.WeierstrassCurve.finite_and_natCard_torsion_le_sq_of_nsmul_eq_zero`.
- **Base-case (under standard Lean axioms) witnesses & hypothesis-sharpness counterexamples**:
  `PaperLib.WeierstrassCurve.isUniformEllipticTorsionExp_zero`,
  `PaperLib.WeierstrassCurve.two_nsmul_curveX3SubX_pointZero`,
  `PaperLib.WeierstrassCurve.isOfFinAddOrder_curveX3SubX_pointZero`,
  `PaperLib.WeierstrassCurve.addOrderOf_curveX3SubX_pointZero`,
  `PaperLib.WeierstrassCurve.five_nsmul_eq_zero_of_isOfFinAddOrder_curve11a3`,
  `PaperLib.WeierstrassCurve.not_isUniformEllipticTorsionExp_zero`,
  `PaperLib.WeierstrassCurve.not_isUniformEllipticTorsionExp_of_odd`,
  `PaperLib.WeierstrassCurve.not_isUniformEllipticTorsionExp_one_one`,
  `PaperLib.WeierstrassCurve.exists_torsion_nsmul_ne_zero_algebraicClosure`,
  `PaperLib.WeierstrassCurve.not_exists_uniformTorsionExponent_algebraicClosure`,
  `PaperLib.WeierstrassCurve.nsmul_curve37a1Point_ne_zero`,
  `PaperLib.WeierstrassCurve.not_exists_uniformExponent_without_isOfFinAddOrder`.
- **`@[megatheorem_corollary]` consequence (from Mazur's theorem)**:
  `PaperLib.WeierstrassCurve.isUniformEllipticTorsionExp_one_of_mazur`.
-/

public section

/-! ### Uniform Torsion Exponents and Strict Order Bounds (Standard Lean Axioms) -/

namespace PaperLib.AddCommGroup

section FamilyUniformTorsion

/-- A family of additive commutative groups `(G i)_{i : ι}` has *uniform torsion exponent*
`N ≥ 1` if `N • x = 0` for every `i : ι` and every finite-order element `x : G i`. -/
def HasUniformTorsionExponent {ι : Type*} (G : ι → Type*) [∀ i, AddCommGroup (G i)]
    (N : ℕ) : Prop :=
  1 ≤ N ∧ ∀ (i : ι) (x : G i), IsOfFinAddOrder x → N • x = 0

/-- Unfolding characterization of `HasUniformTorsionExponent`. -/
@[grind =]
theorem hasUniformTorsionExponent_iff {ι : Type*} (G : ι → Type*) [∀ i, AddCommGroup (G i)]
    (N : ℕ) :
    HasUniformTorsionExponent G N ↔
      1 ≤ N ∧ ∀ (i : ι) (x : G i), IsOfFinAddOrder x → N • x = 0 :=
  Iff.rfl

/-- A family of additive commutative groups `(G i)_{i : ι}` has *uniform strict torsion order
bound* `B` if every finite-order element `x : G i` has `addOrderOf x < B`. -/
def HasUniformTorsionOrderLt {ι : Type*} (G : ι → Type*) [∀ i, AddCommGroup (G i)]
    (B : ℕ) : Prop :=
  ∀ (i : ι) (x : G i), IsOfFinAddOrder x → addOrderOf x < B

/-- Unfolding characterization of `HasUniformTorsionOrderLt`. -/
@[grind =]
theorem hasUniformTorsionOrderLt_iff {ι : Type*} (G : ι → Type*) [∀ i, AddCommGroup (G i)]
    (B : ℕ) :
    HasUniformTorsionOrderLt G B ↔
      ∀ (i : ι) (x : G i), IsOfFinAddOrder x → addOrderOf x < B :=
  Iff.rfl

/-- If `x` has finite additive order at most `M`, then `M! • x = 0`. -/
theorem factorial_nsmul_eq_zero_of_addOrderOf_le {A : Type*} [AddCommGroup A] {x : A} {M : ℕ}
    (hfin : IsOfFinAddOrder x) (hle : addOrderOf x ≤ M) :
    M.factorial • x = 0 :=
  addOrderOf_dvd_iff_nsmul_eq_zero.mp (Nat.dvd_factorial hfin.addOrderOf_pos hle)

/-- A uniform torsion exponent `N` implies the uniform strict torsion order bound `N + 1`. -/
theorem hasUniformTorsionOrderLt_of_exponent {ι : Type*} {G : ι → Type*}
    [∀ i, AddCommGroup (G i)] {N : ℕ} (h : HasUniformTorsionExponent G N) :
    HasUniformTorsionOrderLt G (N + 1) := fun i x hx ↦
  Nat.lt_succ_of_le (addOrderOf_le_of_nsmul_eq_zero h.1 (h.2 i x hx))

/-- A uniform strict torsion order bound `B` implies the uniform torsion exponent `(B - 1)!`. -/
theorem hasUniformTorsionExponent_factorial_of_orderLt {ι : Type*} {G : ι → Type*}
    [∀ i, AddCommGroup (G i)] {B : ℕ} (h : HasUniformTorsionOrderLt G B) :
    HasUniformTorsionExponent G (B - 1).factorial :=
  ⟨Nat.factorial_pos (B - 1), fun i x hx ↦
    factorial_nsmul_eq_zero_of_addOrderOf_le hx (Nat.le_sub_one_of_lt (h i x hx))⟩

/-- A family of additive commutative groups admits a uniform torsion exponent if and only if it
admits a uniform strict torsion order bound. -/
theorem exists_uniformTorsionExponent_iff_exists_orderLt {ι : Type*} (G : ι → Type*)
    [∀ i, AddCommGroup (G i)] :
    (∃ N : ℕ, HasUniformTorsionExponent G N) ↔ (∃ B : ℕ, HasUniformTorsionOrderLt G B) :=
  ⟨fun ⟨N, hN⟩ ↦ ⟨N + 1, hasUniformTorsionOrderLt_of_exponent hN⟩,
    fun ⟨B, hB⟩ ↦
      ⟨(B - 1).factorial, hasUniformTorsionExponent_factorial_of_orderLt hB⟩⟩

/-- Two-fiber family of nontrivial cyclic groups indexed by `Fin 2`, sending `0 ↦ ZMod 2` and
`1 ↦ ZMod 3`. -/
abbrev finTwoThreeFamily (i : Fin 2) : Type :=
  ZMod (i.val + 2)

/-- Under standard Lean axioms, finite-family base case: `N = 6` is a uniform torsion exponent for
`finTwoThreeFamily`. -/
theorem hasUniformTorsionExponent_finTwoThreeFamily_six :
    HasUniformTorsionExponent finTwoThreeFamily 6 := by
  refine ⟨by omega, fun i x _ ↦ ?_⟩
  fin_cases i
  · change (6 : ℕ) • (x : ZMod 2) = 0
    rw [nsmul_eq_mul]
    exact mul_eq_zero_of_left (by decide) x
  · change (6 : ℕ) • (x : ZMod 3) = 0
    rw [nsmul_eq_mul]
    exact mul_eq_zero_of_left (by decide) x

/-- Positive `Nontrivial` witness for `HasUniformTorsionExponent` on `finTwoThreeFamily` with
exponent `6`. -/
theorem exists_nontrivial_hasUniformTorsionExponent :
    ∃ (ι : Type) (_ : Nontrivial ι) (G : ι → Type) (_ : ∀ i, AddCommGroup (G i))
      (_ : ∀ i, Nontrivial (G i)), HasUniformTorsionExponent G 6 :=
  ⟨Fin 2, inferInstance, finTwoThreeFamily, inferInstance,
    fun i ↦ @ZMod.nontrivial (i.val + 2) ⟨by omega⟩,
    hasUniformTorsionExponent_finTwoThreeFamily_six⟩

/-- Negative `Nontrivial` witness for `HasUniformTorsionExponent`: `N = 2` fails on
`1 ∈ ZMod 3`. -/
theorem exists_nontrivial_not_hasUniformTorsionExponent :
    ∃ (ι : Type) (_ : Nontrivial ι) (G : ι → Type) (_ : ∀ i, AddCommGroup (G i))
      (_ : ∀ i, Nontrivial (G i)), ¬ HasUniformTorsionExponent G 2 := by
  refine ⟨Fin 2, inferInstance, finTwoThreeFamily, inferInstance,
    fun i ↦ @ZMod.nontrivial (i.val + 2) ⟨by omega⟩, fun h ↦ ?_⟩
  have hfin : IsOfFinAddOrder (1 : finTwoThreeFamily 1) :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨3, by omega, by decide⟩
  have h0 : (2 : ℕ) • (1 : ZMod 3) = 0 := h.2 1 1 hfin
  exact absurd h0 (by decide)

/-- Positive `Nontrivial` witness for `HasUniformTorsionOrderLt`: every element of
`finTwoThreeFamily` has additive order strictly less than `4`. -/
theorem exists_nontrivial_hasUniformTorsionOrderLt :
    ∃ (ι : Type) (_ : Nontrivial ι) (G : ι → Type) (_ : ∀ i, AddCommGroup (G i))
      (_ : ∀ i, Nontrivial (G i)), HasUniformTorsionOrderLt G 4 := by
  refine ⟨Fin 2, inferInstance, finTwoThreeFamily, inferInstance,
    fun i ↦ @ZMod.nontrivial (i.val + 2) ⟨by omega⟩, fun i x _ ↦ ?_⟩
  fin_cases i
  · have h2 : (2 : ℕ) • (x : ZMod 2) = 0 := by
      rw [nsmul_eq_mul, CharP.cast_eq_zero (ZMod 2) 2, zero_mul]
    have hle : addOrderOf (x : ZMod 2) ≤ 2 := addOrderOf_le_of_nsmul_eq_zero (by omega) h2
    omega
  · have h3 : (3 : ℕ) • (x : ZMod 3) = 0 := by
      rw [nsmul_eq_mul, CharP.cast_eq_zero (ZMod 3) 3, zero_mul]
    have hle : addOrderOf (x : ZMod 3) ≤ 3 := addOrderOf_le_of_nsmul_eq_zero (by omega) h3
    omega

/-- Negative `Nontrivial` witness for `HasUniformTorsionOrderLt`: bound `B = 3` fails on
`1 ∈ ZMod 3`. -/
theorem exists_nontrivial_not_hasUniformTorsionOrderLt :
    ∃ (ι : Type) (_ : Nontrivial ι) (G : ι → Type) (_ : ∀ i, AddCommGroup (G i))
      (_ : ∀ i, Nontrivial (G i)), ¬ HasUniformTorsionOrderLt G 3 := by
  refine ⟨Fin 2, inferInstance, finTwoThreeFamily, inferInstance,
    fun i ↦ @ZMod.nontrivial (i.val + 2) ⟨by omega⟩, fun h ↦ ?_⟩
  have hfin : IsOfFinAddOrder (1 : finTwoThreeFamily 1) :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨3, by omega, by decide⟩
  have hlt : addOrderOf (1 : ZMod 3) < 3 := h 1 1 hfin
  have hpos : 0 < addOrderOf (1 : ZMod 3) := hfin.addOrderOf_pos
  have heq0 := addOrderOf_nsmul_eq_zero (1 : ZMod 3)
  interval_cases addOrderOf (1 : ZMod 3)
  · exact absurd heq0 (by decide)
  · exact absurd heq0 (by decide)

end FamilyUniformTorsion

end PaperLib.AddCommGroup

/-! ### Elliptic Curve Uniform Torsion Predicates, Equivalences, and Cardinality Bounds
(Standard Lean Axioms) -/

namespace PaperLib.WeierstrassCurve

section PureHelpers

private lemma isElliptic_map_ringHom {F L : Type*} [CommRing F] [CommRing L]
    {W : WeierstrassCurve F} [W.IsElliptic] (f : F →+* L) :
    (W.map f).IsElliptic := by
  have hW : W.IsElliptic := inferInstance
  rw [WeierstrassCurve.isElliptic_iff] at hW ⊢
  rw [W.map_Δ f]
  exact hW.map f

private def affinePointMapAlongHom {F L : Type*} [Field F] [DecidableEq F]
    [Field L] [DecidableEq L] (W : WeierstrassCurve F) (f : F →+* L) :
    W.toAffine.Point →+ (W.map f).toAffine.Point :=
  AddMonoidHom.mk' (WeierstrassCurve.Affine.Point.mapAlong f f.injective)
    (WeierstrassCurve.Affine.Point.mapAlong_add f f.injective)

private lemma affinePointMapAlongHom_injective {F L : Type*} [Field F] [DecidableEq F]
    [Field L] [DecidableEq L] (W : WeierstrassCurve F) (f : F →+* L) :
    Function.Injective (affinePointMapAlongHom W f) :=
  WeierstrassCurve.Affine.Point.mapAlong_injective f f.injective

end PureHelpers

section UniformEllipticTorsion

/-- `N` is a *uniform elliptic torsion exponent in degree at most `d`* if `1 ≤ N` and for every
number field `K` (`K : Type`) with `[K : ℚ] ≤ d`, every elliptic curve `E / K`, and every
finite-order affine point `P ∈ E(K)`, one has `N • P = 0`. -/
def IsUniformEllipticTorsionExp (d N : ℕ) : Prop :=
  1 ≤ N ∧
    ∀ (K : Type) [Field K] [DecidableEq K] [NumberField K],
      Module.finrank ℚ K ≤ d → ∀ (E : WeierstrassCurve K) [E.IsElliptic],
        ∀ P : E.toAffine.Point, IsOfFinAddOrder P → N • P = 0

/-- Unfolded equality for `IsUniformEllipticTorsionExp`. -/
theorem isUniformEllipticTorsionExp_def (d N : ℕ) :
    IsUniformEllipticTorsionExp d N =
      (1 ≤ N ∧
        ∀ (K : Type) [Field K] [DecidableEq K] [NumberField K],
          Module.finrank ℚ K ≤ d → ∀ (E : WeierstrassCurve K) [E.IsElliptic],
            ∀ P : E.toAffine.Point, IsOfFinAddOrder P → N • P = 0) := by
  rw [IsUniformEllipticTorsionExp]

/-- Unfolding characterization of `IsUniformEllipticTorsionExp`. -/
@[grind =]
theorem isUniformEllipticTorsionExp_iff (d N : ℕ) :
    IsUniformEllipticTorsionExp d N ↔
      1 ≤ N ∧
        ∀ (K : Type) [Field K] [DecidableEq K] [NumberField K],
          Module.finrank ℚ K ≤ d → ∀ (E : WeierstrassCurve K) [E.IsElliptic],
            ∀ P : E.toAffine.Point, IsOfFinAddOrder P → N • P = 0 :=
  Iff.rfl

/-- Monotonicity of `IsUniformEllipticTorsionExp` under decreasing the degree bound and replacing
the exponent by a positive multiple. -/
theorem IsUniformEllipticTorsionExp.mono {d₁ d₂ N₁ N₂ : ℕ}
    (hExp : IsUniformEllipticTorsionExp d₂ N₁) (hd : d₁ ≤ d₂) (hN₂ : 1 ≤ N₂)
    (hdvd : N₁ ∣ N₂) :
    IsUniformEllipticTorsionExp d₁ N₂ := by
  refine ⟨hN₂, fun K _ _ _ hfin E _ P hP ↦ ?_⟩
  rcases hdvd with ⟨m, rfl⟩
  rw [mul_nsmul, hExp.2 K (hfin.trans hd) E P hP, smul_zero]

/-- Universe-polymorphic transport of `IsUniformEllipticTorsionExp`: a uniform torsion exponent
over `Type`-valued number fields annihilates torsion points over number fields in any universe. -/
theorem IsUniformEllipticTorsionExp.nsmul_eq_zero_univ.{u} {d N : ℕ}
    (hExp : IsUniformEllipticTorsionExp d N)
    (K : Type u) [Field K] [DecidableEq K] [NumberField K]
    (hdK : Module.finrank ℚ K ≤ d) (E : WeierstrassCurve K) [E.IsElliptic]
    (P : E.toAffine.Point) (hP : IsOfFinAddOrder P) :
    N • P = 0 := by
  classical
  let σK : K →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let K₀ : Type := σK.fieldRange
  let eK : K ≃ₐ[ℚ] K₀ := AlgEquiv.ofInjectiveField σK
  let f : K →+* K₀ := eK.toRingEquiv.toRingHom
  have : FiniteDimensional ℚ K₀ := LinearEquiv.finiteDimensional eK.toLinearEquiv
  let : NumberField K₀ := {}
  have hdK₀ : Module.finrank ℚ K₀ ≤ d := by
    rwa [eK.toLinearEquiv.symm.finrank_eq]
  have : (E.map f).IsElliptic := isElliptic_map_ringHom f
  let φ := affinePointMapAlongHom E f
  have h0 : N • φ P = 0 := hExp.2 K₀ hdK₀ (E.map f) (φ P) (φ.isOfFinAddOrder hP)
  exact affinePointMapAlongHom_injective E f (by rw [map_nsmul, h0, map_zero])

/-- Equivalence between `IsUniformEllipticTorsionExp` on affine points `E.toAffine.Point` and on
Jacobian projective points `E.toJacobian.Point`. -/
theorem isUniformEllipticTorsionExp_iff_jacobian (d N : ℕ) :
    IsUniformEllipticTorsionExp d N ↔
      1 ≤ N ∧
        ∀ (K : Type) [Field K] [NumberField K],
          Module.finrank ℚ K ≤ d → ∀ (E : WeierstrassCurve K) [E.IsElliptic],
            ∀ P : E.toJacobian.Point, IsOfFinAddOrder P → N • P = 0 := by
  constructor
  · rintro ⟨hN, hAff⟩
    refine ⟨hN, fun K _ _ hdK E _ P hP ↦ ?_⟩
    classical
    let e := WeierstrassCurve.Jacobian.Point.toAffineAddEquiv E
    exact e.injective
      (by rw [map_nsmul, hAff K hdK E (e P) (e.toAddMonoidHom.isOfFinAddOrder hP), map_zero])
  · rintro ⟨hN, hJac⟩
    refine ⟨hN, fun K _ _ _ hdK E _ Q hQ ↦ ?_⟩
    let e := WeierstrassCurve.Jacobian.Point.toAffineAddEquiv E
    simpa [map_nsmul] using
      congrArg e (hJac K hdK E (e.symm Q) (e.symm.toAddMonoidHom.isOfFinAddOrder hQ))

/-- Equivalence between uniform elliptic torsion in bounded degree `[K : ℚ] ≤ d` and in exact
degree `[K : ℚ] = d`. -/
theorem exists_isUniformEllipticTorsionExp_iff_exact_degree :
    (∀ d : ℕ, 1 ≤ d → ∃ N : ℕ, IsUniformEllipticTorsionExp d N) ↔
      ∀ d : ℕ, 1 ≤ d → ∃ N : ℕ, 1 ≤ N ∧
        ∀ (K : Type) [Field K] [DecidableEq K] [NumberField K],
          Module.finrank ℚ K = d → ∀ (E : WeierstrassCurve K) [E.IsElliptic],
            ∀ P : E.toAffine.Point, IsOfFinAddOrder P → N • P = 0 := by
  constructor
  · intro hKM d hd
    obtain ⟨N, hN, hExp⟩ := hKM d hd
    exact ⟨N, hN, fun K _ _ _ hdeg E _ P hP ↦ hExp K hdeg.le E P hP⟩
  · intro hEq d hd
    classical
    let Nfn : ℕ → ℕ := fun k ↦ if hk : 1 ≤ k then (hEq k hk).choose else 1
    have hNfn_pos : ∀ k, 1 ≤ Nfn k := fun k ↦ by
      by_cases hk : 1 ≤ k
      · simp only [Nfn, hk, ↓reduceDIte]
        exact (hEq k hk).choose_spec.1
      · simp [Nfn, hk]
    refine ⟨∏ k ∈ Finset.Icc 1 d, Nfn k, Finset.one_le_prod fun k _ ↦ hNfn_pos k, ?_⟩
    intro K _ _ _ hdK E _ P hP
    have hk1 : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
    have hk_mem : Module.finrank ℚ K ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨hk1, hdK⟩
    have hann : Nfn (Module.finrank ℚ K) • P = 0 := by
      simp only [Nfn, hk1, ↓reduceDIte]
      exact (hEq (Module.finrank ℚ K) hk1).choose_spec.2 K rfl E P hP
    rcases Finset.dvd_prod_of_mem Nfn hk_mem with ⟨m, hm⟩
    rw [hm, mul_nsmul, hann, smul_zero]

/-- Equivalence between existence of a uniform elliptic torsion exponent at degree bound `d` and
existence of a uniform strict bound on `addOrderOf` at degree bound `d`. -/
theorem exists_isUniformEllipticTorsionExp_iff_exists_addOrderOf_lt (d : ℕ) :
    (∃ N : ℕ, IsUniformEllipticTorsionExp d N) ↔
      ∃ B : ℕ,
        ∀ (K : Type) [Field K] [DecidableEq K] [NumberField K],
          Module.finrank ℚ K ≤ d → ∀ (E : WeierstrassCurve K) [E.IsElliptic],
            ∀ P : E.toAffine.Point, IsOfFinAddOrder P → addOrderOf P < B := by
  constructor
  · rintro ⟨N, hN, hExp⟩
    exact ⟨N + 1, fun K _ _ _ hdK E _ P hP ↦
      Nat.lt_succ_of_le (addOrderOf_le_of_nsmul_eq_zero hN (hExp K hdK E P hP))⟩
  · rintro ⟨B, hB⟩
    exact ⟨(B - 1).factorial, Nat.factorial_pos (B - 1), fun K _ _ _ hdK E _ P hP ↦
      PaperLib.AddCommGroup.factorial_nsmul_eq_zero_of_addOrderOf_le hP
        (Nat.le_sub_one_of_lt (hB K hdK E P hP))⟩

/-- Under standard Lean axioms, degree-`1` implication: Mazur's rational torsion classification
over `ℚ` implies that `12!` is a uniform elliptic torsion exponent in degree at most `1`. -/
theorem isUniformEllipticTorsionExp_one_of_forall_isMazurTorsionGroup
    (hMazur : ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic],
      PaperLib.AlgebraicGeometry.AbelianVariety.IsMazurTorsionGroup
        (AddCommGroup.torsion W.toAffine.Point)) :
    IsUniformEllipticTorsionExp 1 (Nat.factorial 12) := by
  refine ⟨Nat.factorial_pos 12, fun K _ _ _ hdK E _ P hP ↦ ?_⟩
  have hfin1 : Module.finrank ℚ K = 1 := le_antisymm hdK Module.finrank_pos
  have hrng : LinearMap.range (Algebra.linearMap ℚ K) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      rw [LinearMap.finrank_range_of_inj (RingHom.injective (algebraMap ℚ K)),
        Module.finrank_self, hfin1])
  have hsurj : Function.Surjective (algebraMap ℚ K) :=
    fun y ↦ LinearMap.mem_range.mp (hrng.symm ▸ Submodule.mem_top)
  let eQK : ℚ ≃+* K := RingEquiv.ofBijective (algebraMap ℚ K) ⟨RingHom.injective _, hsurj⟩
  let f : K →+* ℚ := eQK.symm.toRingHom
  let E₀ : WeierstrassCurve ℚ := E.map f
  have : E₀.IsElliptic := isElliptic_map_ringHom f
  let φ := affinePointMapAlongHom E f
  have hφP : IsOfFinAddOrder (φ P) := φ.isOfFinAddOrder hP
  have hord_sub : addOrderOf (⟨φ P, hφP⟩ : AddCommGroup.torsion E₀.toAffine.Point) ≤ 12 :=
    (hMazur E₀).addOrderOf_le_twelve ⟨φ P, hφP⟩
  have hord : addOrderOf (φ P) ≤ 12 := by
    rwa [← AddSubgroup.addOrderOf_coe ⟨φ P, hφP⟩] at hord_sub
  have h0 : (Nat.factorial 12) • φ P = 0 :=
    PaperLib.AddCommGroup.factorial_nsmul_eq_zero_of_addOrderOf_le hφP hord
  exact affinePointMapAlongHom_injective E f (by rw [map_nsmul, h0, map_zero])

/-- Under standard Lean axioms, torsion cardinality bound from a torsion exponent: for any
elliptic curve `E` over a
field `K` of characteristic `0`, if every torsion point of `E(K)` is annihilated by `N ≥ 1`, then
`AddCommGroup.torsion E.toAffine.Point` is finite of cardinality at most `N ^ 2`. -/
theorem finite_and_natCard_torsion_le_sq_of_nsmul_eq_zero {K : Type*} [Field K] [DecidableEq K]
    [CharZero K] (E : WeierstrassCurve K) [E.IsElliptic] {N : ℕ} (hN : 1 ≤ N)
    (hExp : ∀ P : E.toAffine.Point, IsOfFinAddOrder P → N • P = 0) :
    Finite (AddCommGroup.torsion E.toAffine.Point) ∧
      Nat.card (AddCommGroup.torsion E.toAffine.Point) ≤ N ^ 2 := by
  classical
  let f : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K)
  let Ebar : WeierstrassCurve (AlgebraicClosure K) := E.map f
  have : Ebar.IsElliptic := isElliptic_map_ringHom f
  have : CharZero (AlgebraicClosure K) := charZero_of_injective_algebraMap f.injective
  have hNbar : ((N : ℕ) : AlgebraicClosure K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨e⟩ := Ebar.torsion_addEquiv_prod N hNbar
  let φ := affinePointMapAlongHom E f
  let g : AddCommGroup.torsion E.toAffine.Point → ZMod N × ZMod N := fun P ↦
    e ⟨φ P.1, by
      change (N : ℤ) • φ P.1 = 0
      rw [natCast_zsmul, ← map_nsmul, hExp P.1 P.2, map_zero]⟩
  have hg : Function.Injective g := fun P₁ P₂ h12 ↦ by
    have hsub :
        (⟨φ P₁.1, _⟩ : AddSubgroup.torsionBy Ebar.toAffine.Point (N : ℤ)) =
          ⟨φ P₂.1, _⟩ :=
      e.injective h12
    have hval : φ P₁.1 = φ P₂.1 := congrArg Subtype.val hsub
    exact Subtype.ext (affinePointMapAlongHom_injective E f hval)
  have : NeZero N := ⟨by omega⟩
  have hfin : Finite (AddCommGroup.torsion E.toAffine.Point) := Finite.of_injective g hg
  refine ⟨hfin, ?_⟩
  have hle : Nat.card (AddCommGroup.torsion E.toAffine.Point) ≤ Nat.card (ZMod N × ZMod N) :=
    Nat.card_le_card_of_injective g hg
  rw [Nat.card_prod, Nat.card_zmod, ← sq] at hle
  exact hle

end UniformEllipticTorsion

/-! ### Base-Case (under standard Lean axioms) Witnesses and Hypothesis-Sharpness Counterexamples -/

section BaseCasesAndSharpness

/-- Base case (under standard Lean axioms) (`d = 0`): `IsUniformEllipticTorsionExp 0 1` holds since
every number field
has degree at least `1`. -/
theorem isUniformEllipticTorsionExp_zero : IsUniformEllipticTorsionExp 0 1 := by
  refine ⟨le_rfl, fun K _ _ _ hdK _ _ _ _ ↦ ?_⟩
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  omega

/-- Base case (under standard Lean axioms): on `TauCeti.CurveX3SubX.curve K` (`y² = x³ - x`) away
from characteristic
`2`, the affine point `(0, 0)` is annihilated by `2`. -/
theorem two_nsmul_curveX3SubX_pointZero (K : Type*) [Field K] [DecidableEq K] [NeZero (2 : K)] :
    (2 : ℕ) • TauCeti.CurveX3SubX.pointZero K = 0 := by
  have hneg : -(TauCeti.CurveX3SubX.pointZero K) = TauCeti.CurveX3SubX.pointZero K :=
    (TauCeti.CurveX3SubX.neg_eq_self_iff (TauCeti.CurveX3SubX.pointZero K)).mpr
      (Or.inr (Or.inl rfl))
  rw [two_nsmul]
  nth_rw 1 [← hneg]
  exact neg_add_cancel _

/-- The affine point `(0, 0)` on `TauCeti.CurveX3SubX.curve K` has finite additive order away from
characteristic `2`. -/
theorem isOfFinAddOrder_curveX3SubX_pointZero (K : Type*) [Field K] [DecidableEq K]
    [NeZero (2 : K)] :
    IsOfFinAddOrder (TauCeti.CurveX3SubX.pointZero K) :=
  isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by omega, two_nsmul_curveX3SubX_pointZero K⟩

/-- Under standard Lean axioms, concrete elliptic curve witness: on `TauCeti.CurveX3SubX.curve K`
(`y² = x³ - x`)
away from characteristic `2`, the affine point `(0, 0)` has exact additive order `2`. -/
theorem addOrderOf_curveX3SubX_pointZero (K : Type*) [Field K] [DecidableEq K] [NeZero (2 : K)] :
    addOrderOf (TauCeti.CurveX3SubX.pointZero K) = 2 := by
  have hfin := isOfFinAddOrder_curveX3SubX_pointZero K
  have hpos : 0 < addOrderOf (TauCeti.CurveX3SubX.pointZero K) := hfin.addOrderOf_pos
  have hle : addOrderOf (TauCeti.CurveX3SubX.pointZero K) ≤ 2 :=
    addOrderOf_le_of_nsmul_eq_zero (by omega) (two_nsmul_curveX3SubX_pointZero K)
  have hne1 : addOrderOf (TauCeti.CurveX3SubX.pointZero K) ≠ 1 := by
    intro h1
    have h10 := addOrderOf_nsmul_eq_zero (TauCeti.CurveX3SubX.pointZero K)
    rw [h1, one_nsmul] at h10
    exact TauCeti.CurveX3SubX.pointZero_ne_zero h10
  omega

/-- Under standard Lean axioms, concrete rational elliptic curve witness: every rational torsion
point on `11a3`
(`y² + y = x³ - x²`) is annihilated by `5`. -/
theorem five_nsmul_eq_zero_of_isOfFinAddOrder_curve11a3
    (P : (TauCeti.WorkedExamples.curve11a3.baseChange ℚ).toAffine.Point)
    (hP : IsOfFinAddOrder P) :
    (5 : ℕ) • P = 0 := by
  let e := TauCeti.WorkedExamples.curve11a3TorsionAddEquiv
  have hsub : (5 : ℕ) • (⟨P, hP⟩ : AddCommGroup.torsion _) = 0 := by
    apply e.injective
    rw [map_nsmul, map_zero, nsmul_eq_mul, CharP.cast_eq_zero (ZMod 5) 5, zero_mul]
  exact congrArg Subtype.val hsub

/-- Zero is never a uniform elliptic torsion exponent. -/
@[simp]
theorem not_isUniformEllipticTorsionExp_zero (d : ℕ) : ¬ IsUniformEllipticTorsionExp d 0 :=
  fun ⟨h1, _⟩ ↦ by omega

/-- **Sharpness counterexample (parity obstruction, under standard Lean axioms):** no odd integer
`N` is a uniform
elliptic torsion exponent in degree at most `d ≥ 1`, witnessed by the `2`-torsion point `(0, 0)`
on `TauCeti.CurveX3SubX.curve ℚ`. -/
theorem not_isUniformEllipticTorsionExp_of_odd {d N : ℕ} (hd : 1 ≤ d) (hodd : Odd N) :
    ¬ IsUniformEllipticTorsionExp d N := by
  intro ⟨_, hExp⟩
  have hfinQ : Module.finrank ℚ ℚ ≤ d := by simpa [Module.finrank_self] using hd
  have hN0 : N • TauCeti.CurveX3SubX.pointZero ℚ = 0 :=
    hExp ℚ hfinQ (TauCeti.CurveX3SubX.curve ℚ) (TauCeti.CurveX3SubX.pointZero ℚ)
      (isOfFinAddOrder_curveX3SubX_pointZero ℚ)
  have hdvd : 2 ∣ N := by
    rw [← addOrderOf_curveX3SubX_pointZero ℚ]
    exact addOrderOf_dvd_of_nsmul_eq_zero hN0
  rcases hdvd with ⟨m, rfl⟩
  rcases hodd with ⟨k, hk⟩
  omega

/-- In particular, `N = 1` is not a uniform elliptic torsion exponent over `ℚ` (`d = 1`). -/
theorem not_isUniformEllipticTorsionExp_one_one : ¬ IsUniformEllipticTorsionExp 1 1 :=
  not_isUniformEllipticTorsionExp_of_odd le_rfl odd_one

/-- **Sharpness counterexample (dropping bounded degree, under standard Lean axioms):** over
`AlgebraicClosure ℚ`,
for every `N ≥ 1` the elliptic curve `TauCeti.CurveX3SubX.curve (AlgebraicClosure ℚ)` admits a
torsion point `P` with `N • P ≠ 0`. -/
theorem exists_torsion_nsmul_ne_zero_algebraicClosure [DecidableEq (AlgebraicClosure ℚ)]
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ P : (TauCeti.CurveX3SubX.curve (AlgebraicClosure ℚ)).toAffine.Point,
      IsOfFinAddOrder P ∧ N • P ≠ 0 := by
  have hd : ‹DecidableEq (AlgebraicClosure ℚ)› = Classical.decEq (AlgebraicClosure ℚ) :=
    Subsingleton.elim _ _
  cases hd
  classical
  have hM : ((N + 1 : ℕ) : AlgebraicClosure ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨e⟩ :=
    (TauCeti.CurveX3SubX.curve (AlgebraicClosure ℚ)).torsion_addEquiv_prod (N + 1) hM
  let p := e.symm (1, 0)
  refine ⟨p.1, isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨N + 1, by omega, ?_⟩, fun h0 ↦ ?_⟩
  · simpa only [AddSubgroup.coe_nsmul, ZeroMemClass.coe_zero] using
      congrArg Subtype.val (AddSubgroup.torsionBy.nsmul p)
  · have hp0 : N • p = 0 := Subtype.ext h0
    have he0 : e (N • p) = 0 := by rw [hp0, map_zero]
    rw [map_nsmul, AddEquiv.apply_symm_apply] at he0
    have hfst : ((N : ℕ) : ZMod (N + 1)) = 0 := by
      simpa only [Prod.smul_mk, nsmul_eq_mul, mul_one, Prod.fst_zero] using congrArg Prod.fst he0
    have hdvd : N + 1 ∣ N := (ZMod.natCast_eq_zero_iff N (N + 1)).mp hfst
    have hle : N + 1 ≤ N := Nat.le_of_dvd (by omega) hdvd
    omega

/-- **Sharpness counterexample (dropping bounded degree, under standard Lean axioms):** no
positive integer `N`
annihilates all torsion points of `TauCeti.CurveX3SubX.curve (AlgebraicClosure ℚ)`. -/
theorem not_exists_uniformTorsionExponent_algebraicClosure [DecidableEq (AlgebraicClosure ℚ)] :
    ¬ ∃ N : ℕ, 1 ≤ N ∧
      ∀ P : (TauCeti.CurveX3SubX.curve (AlgebraicClosure ℚ)).toAffine.Point,
        IsOfFinAddOrder P → N • P = 0 := by
  rintro ⟨N, hN, hExp⟩
  obtain ⟨P, hP, hNP⟩ := exists_torsion_nsmul_ne_zero_algebraicClosure hN
  exact hNP (hExp P hP)

/-- **Sharpness counterexample (dropping `IsOfFinAddOrder`, under standard Lean axioms):** on the
elliptic curve
`37a1` (`y² + y = x³ - x`) over `ℚ`, the rational point `(0, 0)` satisfies `N • P ≠ 0` for
every `N ≥ 1`. -/
theorem nsmul_curve37a1Point_ne_zero {N : ℕ} (hN : 1 ≤ N) :
    N • TauCeti.WorkedExamples.curve37a1Point ≠ 0 := fun h0 ↦
  TauCeti.WorkedExamples.not_isOfFinAddOrder_curve37a1Point
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨N, by omega, h0⟩)

/-- **Sharpness counterexample (dropping `IsOfFinAddOrder`, under standard Lean axioms):** no
positive integer `N`
annihilates all rational points of `37a1` over `ℚ`. -/
theorem not_exists_uniformExponent_without_isOfFinAddOrder :
    ¬ ∃ N : ℕ, 1 ≤ N ∧
      ∀ P : (TauCeti.WorkedExamples.curve37a1.baseChange ℚ).toAffine.Point, N • P = 0 := by
  rintro ⟨N, hN, hAll⟩
  exact nsmul_curve37a1Point_ne_zero hN (hAll TauCeti.WorkedExamples.curve37a1Point)

end BaseCasesAndSharpness

/-! ### Degree-`1` Uniform Torsion Exponent from Mazur's Theorem -/

section Consequences

/-- Degree-`1` explicit uniform elliptic torsion exponent `12!` deduced from Mazur's rational
torsion theorem (`PaperLib.AlgebraicGeometry.AbelianVariety.mazur_torsion`). -/
@[megatheorem_corollary]
theorem isUniformEllipticTorsionExp_one_of_mazur :
    IsUniformEllipticTorsionExp 1 (Nat.factorial 12) :=
  isUniformEllipticTorsionExp_one_of_forall_isMazurTorsionGroup
    (fun W _ ↦ PaperLib.AlgebraicGeometry.AbelianVariety.mazur_torsion W)

end Consequences

end PaperLib.WeierstrassCurve
