module

public import PaperLib.AlgebraicGeometry.ParahoricFlag.AlcoveFacet
public import PaperLib.AlgebraicGeometry.ParahoricFlag.BigCellChart
public import PaperLib.AlgebraicGeometry.ParahoricFlag.IwahoriParahoric
public import PaperLib.AlgebraicGeometry.ParahoricFlag.MoyPrasad
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.Subgroup
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.SimplyConnected
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.BaseChange.Basic
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Connected
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Smooth

import PaperLib.AlgebraicGeometry.ParahoricFlag.ParahoricModel
import Mathlib.Tactic.NormNum
import TauCeti.Algebra.AlgebraicGroup.Chevalley.RankOne
import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Scheme.ToralClosure.Points
import TauCeti.AlgebraicGeometry.AffineGroupScheme.BaseChange.Coordinate
import TauCeti.AlgebraicGeometry.AffineGroupScheme.Points
import TauCeti.GroupTheory.TitsSystem.Comap

/-!
# Bruhat–Tits Parahoric Group Schemes, Moy–Prasad Realization, and Big Cells

For a valid Dynkin type `t`, a Chevalley datum `D : t.ChevalleyDatum ht`, and a field `k`, this
module builds (under standard Lean axioms) Chevalley–Laurent infrastructure, proves the Bruhat–Tits
parahoric group
scheme and Moy–Prasad realization theorem (`bruhatTits_parahoricGroupScheme`), derives its standard
consequences (Moy–Prasad diagonal integrality, injective big-cell charts, nontrivial opposite
pro-unipotent subgroups, local product trivialization, extended Kottwitz relative-position
classification, smooth Iwahori specialization, and simply connected affine Tits systems), and
proves concrete base-case witnesses (`GL_m(k((t)))` and explicit rank-one `SL₂(k((t)))`) together
with facet-properness and diagonal-integrality sharpness counterexamples.

## Main declarations

* Under standard Lean axioms, setup: `chevalleyWeightEval`, `chevalleyRootEval`,
  `chevalleyAffineRootElem`,
  `chevalleyAffineRootElem_simpleIndex_two_mul_ne_one`, `powerSeriesToLaurentRingHom`,
  `powerSeriesConstRingHom`, `chevalleyCoordHopfAlg`, `chevalleyGroupSchemeAffine`,
  `chevalleyGroupSchemeOver`, `nonempty_chevalleyGroupSchemeBaseChange_iso`,
  `chevalleyGroupSchemeOverPointsMulEquiv`, `parahoricIntegralPointsHom`,
  `parahoricIntegralPointsHom_injective`.
* Main theorem: `bruhatTits_parahoricGroupScheme`.
* Corollaries: `parahoric_diag_mem_nonnegSubring`, `parahoric_bigCellChart_injective`,
  `parahoric_oppProUnip_nontrivial`, `parahoric_localProductTriv`,
  `parahoric_existsUnique_extendedRelativePosition`, `bruhatTits_iwahoriGroupScheme_exists`,
  `bruhatTits_simplyConnected_titsSystem_exists`.
* Concrete base cases & sharpness: `arcGL_le_moyPrasadAutSubgroup`,
  `iwahoriSubgroup_le_moyPrasadAutSubgroup`, `sl2Iwahori`, `sl2OppProUnip`,
  `sl2OppProUnip_inf_sl2Iwahori_eq_bot`, `bigCellChart_sl2Iwahori_injective`,
  `mem_sl2Iwahori_iff_toGL_mem_moyPrasadAutSubgroup`, `sl2Iwahori_le_moyPrasadAutSubgroup`,
  `not_nonempty_alcoveFacet_rankOneRat_univ`, `sl2DiagShift`,
  `exists_sl2_not_mem_sl2Iwahori_and_not_mem_moyPrasadAutSubgroup`.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti

namespace AlgebraicGeometry.Parahoric

universe u

/-! ### 1. standard Lean axioms Chevalley–Laurent Setup and Affine Base-Change Identification
-/

section StandardAxiomsSetup

variable {t : TauCeti.DynkinType} {ht : t.Valid}

/-- Rational weight profile `j ↦ ⟨D.weight j, x⟩` obtained by evaluating the weights of `D`
at a rational apartment point `x : Fin t.rank → ℚ`. -/
def chevalleyWeightEval (D : t.ChevalleyDatum ht) (x : Fin t.rank → ℚ) : Fin D.dim → ℚ :=
  fun j ↦ ∑ i, (D.weight j i : ℚ) * x i
/-- Unfolding formula for `chevalleyWeightEval`. -/
theorem chevalleyWeightEval_def (D : t.ChevalleyDatum ht) (x : Fin t.rank → ℚ) :
    chevalleyWeightEval D x = fun j ↦ ∑ i, (D.weight j i : ℚ) * x i := by rfl
/-- Entrywise evaluation of `chevalleyWeightEval D x` at a weight index `j`. -/
@[simp, grind =] theorem chevalleyWeightEval_apply (D : t.ChevalleyDatum ht)
    (x : Fin t.rank → ℚ) (j : Fin D.dim) :
    chevalleyWeightEval D x j = ∑ i, (D.weight j i : ℚ) * x i := by rfl
/-- Evaluating `chevalleyWeightEval D` at `0` yields the zero weight profile. -/
@[simp, grind =] theorem chevalleyWeightEval_zero (D : t.ChevalleyDatum ht) :
    chevalleyWeightEval D 0 = 0 := by ext j; simp [chevalleyWeightEval_apply]
/-- `chevalleyWeightEval D` is additive in the apartment point. -/
theorem chevalleyWeightEval_add (D : t.ChevalleyDatum ht) (x y : Fin t.rank → ℚ) :
    chevalleyWeightEval D (x + y) = chevalleyWeightEval D x + chevalleyWeightEval D y := by
  ext j; simp [chevalleyWeightEval_apply, mul_add, Finset.sum_add_distrib]
/-- `chevalleyWeightEval D` is `ℚ`-homogeneous in the apartment point. -/
theorem chevalleyWeightEval_smul (D : t.ChevalleyDatum ht) (q : ℚ) (x : Fin t.rank → ℚ) :
    chevalleyWeightEval D (q • x) = q • chevalleyWeightEval D x := by
  ext j
  simp only [chevalleyWeightEval_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Rational root evaluation `γ ↦ ⟨γ, x⟩` obtained by evaluating a root of the simply connected
root datum of `t` at a rational apartment point `x : Fin t.rank → ℚ`. -/
noncomputable def chevalleyRootEval (t : TauCeti.DynkinType) (ht : t.Valid) (γ : Fin t.numRoots)
    (x : Fin t.rank → ℚ) : ℚ :=
  ∑ i : Fin t.rank, ((t.simplyConnectedRootDatum ht).root γ i : ℚ) * x i
/-- Unfolding formula for `chevalleyRootEval`. -/
theorem chevalleyRootEval_def (t : TauCeti.DynkinType) (ht : t.Valid) (γ : Fin t.numRoots)
    (x : Fin t.rank → ℚ) :
    chevalleyRootEval t ht γ x =
      ∑ i : Fin t.rank, ((t.simplyConnectedRootDatum ht).root γ i : ℚ) * x i := by rfl
/-- Evaluating `chevalleyRootEval t ht γ` at `0` gives `0`. -/
@[simp, grind =] theorem chevalleyRootEval_zero (t : TauCeti.DynkinType) (ht : t.Valid)
    (γ : Fin t.numRoots) : chevalleyRootEval t ht γ 0 = 0 := by simp [chevalleyRootEval_def]
/-- `chevalleyRootEval t ht γ` is additive in the apartment point. -/
theorem chevalleyRootEval_add (t : TauCeti.DynkinType) (ht : t.Valid) (γ : Fin t.numRoots)
    (x y : Fin t.rank → ℚ) :
    chevalleyRootEval t ht γ (x + y) = chevalleyRootEval t ht γ x + chevalleyRootEval t ht γ y := by
  simp [chevalleyRootEval_def, mul_add, Finset.sum_add_distrib]
/-- `chevalleyRootEval t ht γ` is `ℚ`-homogeneous in the apartment point. -/
theorem chevalleyRootEval_smul (t : TauCeti.DynkinType) (ht : t.Valid) (γ : Fin t.numRoots)
    (q : ℚ) (x : Fin t.rank → ℚ) :
    chevalleyRootEval t ht γ (q • x) = q * chevalleyRootEval t ht γ x := by
  simp only [chevalleyRootEval_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Affine root element `u_{γ + m}(c) = x_γ(c t^m)` in `D.points (LaurentSeries k)`. -/
noncomputable def chevalleyAffineRootElem (D : t.ChevalleyDatum ht) (k : Type u) [CommRing k]
    (γ : Fin t.numRoots) (m : ℤ) (c : k) : D.points (LaurentSeries k) :=
  D.rootSubgroupPoints γ (LaurentSeries k) (Multiplicative.ofAdd (HahnSeries.single m c))
/-- Unfolding formula for `chevalleyAffineRootElem`. -/
theorem chevalleyAffineRootElem_def (D : t.ChevalleyDatum ht) (k : Type u) [CommRing k]
    (γ : Fin t.numRoots) (m : ℤ) (c : k) :
    chevalleyAffineRootElem D k γ m c =
      D.rootSubgroupPoints γ (LaurentSeries k)
        (Multiplicative.ofAdd (HahnSeries.single m c)) := by rfl
/-- The affine root element at scalar `0` is the identity `1`. -/
@[simp, grind =] theorem chevalleyAffineRootElem_zero (D : t.ChevalleyDatum ht) (k : Type u)
    [CommRing k] (γ : Fin t.numRoots) (m : ℤ) : chevalleyAffineRootElem D k γ m 0 = 1 := by
  simp [chevalleyAffineRootElem_def]
/-- Multiplication of affine root elements with the same root and degree adds scalars. -/
@[simp, grind =] theorem chevalleyAffineRootElem_mul (D : t.ChevalleyDatum ht) (k : Type u)
    [CommRing k] (γ : Fin t.numRoots) (m : ℤ) (c₁ c₂ : k) :
    chevalleyAffineRootElem D k γ m c₁ * chevalleyAffineRootElem D k γ m c₂ =
      chevalleyAffineRootElem D k γ m (c₁ + c₂) := by
  rw [chevalleyAffineRootElem_def, chevalleyAffineRootElem_def, chevalleyAffineRootElem_def,
    ← map_mul, ← ofAdd_add, ← HahnSeries.single_add]
/-- Inversion of an affine root element negates its scalar parameter. -/
@[simp, grind =] theorem chevalleyAffineRootElem_inv (D : t.ChevalleyDatum ht) (k : Type u)
    [CommRing k] (γ : Fin t.numRoots) (m : ℤ) (c : k) :
    (chevalleyAffineRootElem D k γ m c)⁻¹ = chevalleyAffineRootElem D k γ m (-c) :=
  inv_eq_of_mul_eq_one_right
    (by rw [chevalleyAffineRootElem_mul, add_neg_cancel, chevalleyAffineRootElem_zero])

private theorem single_one_zpow {k : Type u} [Field k] (n : ℤ) :
    (HahnSeries.single (1 : ℤ) (1 : k)) ^ n = HahnSeries.single n (1 : k) := by
  have hnat : ∀ m : ℕ, (HahnSeries.single (1 : ℤ) (1 : k)) ^ m =
      HahnSeries.single (m : ℤ) (1 : k) := fun m ↦ by
    induction m with
    | zero => simp [HahnSeries.single_zero_one]
    | succ m ih => rw [pow_succ, ih, HahnSeries.single_mul_single, one_mul, Nat.cast_succ]
  cases n with
  | ofNat m => simp [hnat m]
  | negSucc m =>
    rw [zpow_negSucc, hnat (m + 1)]
    exact inv_eq_of_mul_eq_one_right (by
      rw [HahnSeries.single_mul_single, one_mul,
        show ((m + 1 : ℕ) : ℤ) + Int.negSucc m = 0 by omega, HahnSeries.single_zero_one])

/-- Under standard Lean axioms, nontriviality of even-degree affine simple-root elements `u_{α_i +
2d}(1)` in
`D.points (LaurentSeries k)` over every field `k` (arbitrary characteristic) and every Chevalley
datum `D`. -/
theorem chevalleyAffineRootElem_simpleIndex_two_mul_ne_one (D : t.ChevalleyDatum ht)
    (k : Type u) [Field k] (i : Fin t.rank) (d : ℤ) :
    chevalleyAffineRootElem D k (t.simpleIndex ht i) (2 * d) 1 ≠ 1 := by
  intro h0
  let K := LaurentSeries k
  let s₀ : Kˣ := Units.mk0 (HahnSeries.single (-d) (1 : k)) (HahnSeries.single_ne_zero one_ne_zero)
  have hconj := D.simpleCorootPoints_conj_rootSubgroup i K s₀ (HahnSeries.single (2 * d) (1 : k))
  have hs₀ : (s₀ : K) ^ 2 * HahnSeries.single (2 * d) (1 : k) = 1 := by
    simp only [s₀, Units.val_mk0, sq]
    rw [HahnSeries.single_mul_single, HahnSeries.single_mul_single, one_mul, one_mul,
      show -d + -d + 2 * d = 0 by omega, HahnSeries.single_zero_one]
  rw [chevalleyAffineRootElem_def] at h0; rw [h0, mul_one, mul_inv_cancel, hs₀] at hconj
  have hx1 : D.rootSubgroupPoints (t.simpleIndex ht i) K (Multiplicative.ofAdd (1 : K)) = 1 :=
    hconj.symm
  have hxm1 : D.rootSubgroupPoints (t.simpleIndex ht i) K (Multiplicative.ofAdd (-1 : K)) = 1 := by
    rw [ofAdd_neg, map_inv, hx1, inv_one]
  have hex := D.weylElement_mul_rootSubgroup_mul_weylElement i K (1 : Kˣ)
  dsimp only at hex
  simp only [Units.val_one, inv_one, hx1, hxm1, mul_one, one_mul, D.weylElement_mul_self i K] at hex
  have hweyl : D.weylElement (t.simpleIndex ht i) K 1 = 1 :=
    (mul_left_cancel (show D.simpleCorootPoints i K (-1) * 1 =
      D.simpleCorootPoints i K (-1) * D.weylElement (t.simpleIndex ht i) K 1 by
        simpa [mul_one] using hex)).symm
  let s₁ : Kˣ := Units.mk0 (HahnSeries.single (1 : ℤ) (1 : k))
    (HahnSeries.single_ne_zero one_ne_zero)
  have hcor := D.weylElement_mul_simpleCorootPoints i K s₁
  rw [hweyl, one_mul, mul_one] at hcor
  have hsq : D.simpleCorootPoints i K (s₁ ^ 2) = 1 := by
    calc D.simpleCorootPoints i K (s₁ ^ 2)
        = D.simpleCorootPoints i K s₁ * D.simpleCorootPoints i K s₁ := by rw [sq, map_mul]
      _ = D.simpleCorootPoints i K s₁ * D.simpleCorootPoints i K s₁⁻¹ :=
          congrArg (D.simpleCorootPoints i K s₁ * ·) hcor
      _ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have hwt0 : ∀ j : Fin D.dim, D.weight j i = 0 := fun j ↦ by
    have hmat := congrArg
      (fun g : D.points K ↦
        ((g : Matrix.GeneralLinearGroup (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) j j) hsq
    change ((D.simpleCorootPoints i K (s₁ ^ 2) : Matrix.GeneralLinearGroup (Fin D.dim) K) :
        Matrix (Fin D.dim) (Fin D.dim) K) j j = (1 : Matrix (Fin D.dim) (Fin D.dim) K) j j at hmat
    rw [D.coe_simpleCorootPoints, TauCeti.diagGL_coe, Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
      Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val, Units.val_mk0, ← zpow_natCast,
      ← zpow_mul, Nat.cast_ofNat, single_one_zpow] at hmat
    have hc := congrArg (fun f : K ↦ f.coeff 0) hmat
    simp only [HahnSeries.coeff_one, ↓reduceIte] at hc
    by_contra hne
    rw [HahnSeries.coeff_single_of_ne (show (0 : ℤ) ≠ 2 * D.weight j i by omega)] at hc
    exact zero_ne_one hc
  have hle : D.weightLattice ≤ LinearMap.ker (LinearMap.proj (R := ℤ) (φ := fun _ ↦ ℤ) i) := by
    rw [D.weightLattice_def, Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact hwt0 j
  have hroot0 : ((t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i)) i = 0 :=
    hle (D.root_mem_weightLattice (t.simpleIndex ht i))
  rw [t.root_simpleIndex ht i] at hroot0; dsimp only at hroot0
  rw [t.cartanMatrix_apply_same i] at hroot0; exact absurd hroot0 (by norm_num)

/-- Canonical ring inclusion `PowerSeries k →+* LaurentSeries k`. -/
noncomputable def powerSeriesToLaurentRingHom (k : Type u) [CommRing k] :
    PowerSeries k →+* LaurentSeries k :=
  HahnSeries.ofPowerSeries ℤ k
/-- Unfolding formula for `powerSeriesToLaurentRingHom`. -/
theorem powerSeriesToLaurentRingHom_def (k : Type u) [CommRing k] :
    powerSeriesToLaurentRingHom k = HahnSeries.ofPowerSeries ℤ k := by rfl
/-- The canonical inclusion `PowerSeries k →+* LaurentSeries k` is injective. -/
theorem powerSeriesToLaurentRingHom_injective (k : Type u) [CommRing k] :
    Function.Injective (powerSeriesToLaurentRingHom k) := HahnSeries.ofPowerSeries_injective
/-- Every power series maps into `HahnSeries.nonnegSubring ℤ k`. -/
theorem powerSeriesToLaurentRingHom_mem_nonnegSubring (k : Type u) [CommRing k]
    (f : PowerSeries k) :
    powerSeriesToLaurentRingHom k f ∈ HahnSeries.nonnegSubring ℤ k := by
  rw [HahnSeries.mem_nonnegSubring_iff_coeff_eq_zero]; intro g hg
  rw [powerSeriesToLaurentRingHom_def, HahnSeries.ofPowerSeries_apply,
    HahnSeries.embDomain_of_notMem_range]
  rintro ⟨n, hn⟩; rw [Nat.castOrderEmbedding_apply] at hn; omega

/-- Constant-coefficient ring homomorphism `PowerSeries k →+* k` specializing `Spec k[[t]]` to its
closed point `Spec k`. -/
def powerSeriesConstRingHom (k : Type u) [CommRing k] : PowerSeries k →+* k :=
  PowerSeries.constantCoeff
/-- Unfolding formula for `powerSeriesConstRingHom`. -/
theorem powerSeriesConstRingHom_def (k : Type u) [CommRing k] :
    powerSeriesConstRingHom k = PowerSeries.constantCoeff (R := k) := by rfl
/-- `powerSeriesConstRingHom k` evaluates a constant power series `PowerSeries.C c` to `c`. -/
@[simp, grind =] theorem powerSeriesConstRingHom_C (k : Type u) [CommRing k] (c : k) :
    powerSeriesConstRingHom k (PowerSeries.C c) = c := by simp [powerSeriesConstRingHom_def]
/-- The constant-coefficient ring homomorphism `powerSeriesConstRingHom k` is surjective. -/
theorem powerSeriesConstRingHom_surjective (k : Type u) [CommRing k] :
    Function.Surjective (powerSeriesConstRingHom k) := fun c ↦
  ⟨PowerSeries.C c, powerSeriesConstRingHom_C k c⟩

/-- Integral coordinate Hopf algebra of the Chevalley group scheme `D.groupScheme` over `ℤ`. -/
noncomputable def chevalleyCoordHopfAlg (D : t.ChevalleyDatum ht) : _root_.CommHopfAlgCat.{0} ℤ :=
  _root_.CommHopfAlgCat.quotient (TauCeti.GeneralLinear.coordinateHopfAlgebra ℤ D.dim)
    (TauCeti.UniversalEnvelopingAlgebra.kostantToralDefiningIdeal (t.lieBasis ht).rootGenerator
      (t.lieBasis ht).h D.representation D.lattice D.representation_mem_lattice
      D.isNilpotent_representation_rootGenerator D.basis D.coordinateWeight)
/-- Unfolding formula for `chevalleyCoordHopfAlg`. -/
theorem chevalleyCoordHopfAlg_def (D : t.ChevalleyDatum ht) :
    chevalleyCoordHopfAlg D =
      _root_.CommHopfAlgCat.quotient (TauCeti.GeneralLinear.coordinateHopfAlgebra ℤ D.dim)
        (TauCeti.UniversalEnvelopingAlgebra.kostantToralDefiningIdeal (t.lieBasis ht).rootGenerator
          (t.lieBasis ht).h D.representation D.lattice D.representation_mem_lattice
          D.isNilpotent_representation_rootGenerator D.basis D.coordinateWeight) := by rfl

/-- The Chevalley group scheme `D.groupScheme` as an object of
`TauCeti.AffineGroupSchemeCat (CommRingCat.of ℤ)`. -/
noncomputable def chevalleyGroupSchemeAffine (D : t.ChevalleyDatum ht) :
    TauCeti.AffineGroupSchemeCat (CommRingCat.of ℤ) :=
  ⟨D.groupScheme, by
    rw [TauCeti.affineGroupSchemeProperty_iff,
      TauCeti.UniversalEnvelopingAlgebra.kostantToralGroupScheme_X_left]; infer_instance⟩
/-- Underlying group scheme object of `chevalleyGroupSchemeAffine D` is `D.groupScheme`. -/
@[simp] theorem chevalleyGroupSchemeAffine_obj (D : t.ChevalleyDatum ht) :
    (chevalleyGroupSchemeAffine D).obj = D.groupScheme := by rfl

/-- Universe-polymorphic base change of `D.groupScheme` to any commutative ring `A : Type u`, as
the Hopf spectrum of the scalar-extended coordinate Hopf algebra `A ⊗[ℤ] O(G_D)`. -/
noncomputable def chevalleyGroupSchemeOver (D : t.ChevalleyDatum ht) (A : Type u) [CommRing A] :
    TauCeti.AffineGroupSchemeCat (CommRingCat.of A) :=
  ⟨(AlgebraicGeometry.hopfSpec (CommRingCat.of A)).obj
      (op (TauCeti.CommHopfAlgCat.baseChange (K := A) (chevalleyCoordHopfAlg D))), by
    rw [TauCeti.affineGroupSchemeProperty_iff, TauCeti.hopfSpec_obj_X_left]; infer_instance⟩
/-- Underlying group scheme object of `chevalleyGroupSchemeOver D A`. -/
@[simp] theorem chevalleyGroupSchemeOver_obj (D : t.ChevalleyDatum ht) (A : Type u) [CommRing A] :
    (chevalleyGroupSchemeOver D A).obj =
      (AlgebraicGeometry.hopfSpec (CommRingCat.of A)).obj
        (op (TauCeti.CommHopfAlgCat.baseChange (K := A) (chevalleyCoordHopfAlg D))) := by rfl

/-- Over any `Type`-level commutative ring `A`, `chevalleyGroupSchemeOver D A` is canonically
isomorphic as an affine group scheme over `Spec A` to the pullback of
`chevalleyGroupSchemeAffine D` along `ℤ → A`. -/
theorem nonempty_chevalleyGroupSchemeBaseChange_iso (D : t.ChevalleyDatum ht)
    (A : Type) [CommRing A] :
    Nonempty (TauCeti.AffineGroupSchemeCat.baseChange
      (CommRingCat.ofHom (Int.castRingHom A)) (chevalleyGroupSchemeAffine D) ≅
        chevalleyGroupSchemeOver D A) :=
  ⟨(TauCeti.affineGroupSchemeProperty (CommRingCat.of A)).isoMk (by
    simpa [chevalleyGroupSchemeAffine, chevalleyGroupSchemeOver, chevalleyCoordHopfAlg,
      TauCeti.UniversalEnvelopingAlgebra.kostantToralGroupScheme_eq_hopfSpec] using
      TauCeti.AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (R := ℤ) (S := A)
        (chevalleyCoordHopfAlg D))⟩

/-- Canonical group isomorphism identifying `A`-valued scheme points of
`chevalleyGroupSchemeOver D A` with the Chevalley matrix point group `D.points A`. -/
noncomputable def chevalleyGroupSchemeOverPointsMulEquiv (D : t.ChevalleyDatum ht)
    (A : Type u) [CommRing A] :
    (TauCeti.GroupScheme.algebraPointsFunctor A (chevalleyGroupSchemeOver D A).obj).obj
        (CommAlgCat.of A A) ≃*
      D.points A :=
  let h1 := ((_root_.CommHopfAlgCat.pointsFunctorIsoAlgebraPointsFunctor
      (TauCeti.CommHopfAlgCat.baseChange (K := A) (chevalleyCoordHopfAlg D))).symm.app
      (CommAlgCat.of A A)).groupIsoToMulEquiv
  let h2 := TauCeti.CommHopfAlgCat.baseChangePointsMulEquiv (k := ℤ) (K := A)
      (CommAlgCat.of A A) (chevalleyCoordHopfAlg D)
  let h3 := (D.pointsPresentation
      (CommAlgCat.restrictScalarsObj (algebraMap ℤ A) (CommAlgCat.of A A))).mulEquiv
  (h1.trans h2).trans h3

private noncomputable def hopfPointsMapRingHom {R K : Type u} [CommRing R] [CommRing K]
    (φ : R →+* K) (H : _root_.CommHopfAlgCat.{u} R) :
    HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R) →*
      HopfAlgebra.points (R := R) (H := H) (CommAlgCat.restrictScalarsObj φ (CommAlgCat.of K K)) :=
  let : Algebra R K := φ.toAlgebra
  AlgHom.mapValue (Algebra.ofId R (CommAlgCat.restrictScalarsObj φ (CommAlgCat.of K K)))

private theorem hopfPointsMapRingHom_injective {R K : Type u} [CommRing R] [CommRing K]
    {φ : R →+* K} (h : Function.Injective φ) (H : _root_.CommHopfAlgCat.{u} R) :
    Function.Injective (hopfPointsMapRingHom φ H) := by
  let : Algebra R K := φ.toAlgebra
  intro p q hpq; apply WithConv.ofConv_injective; ext x
  have hx := congrArg (fun r ↦ r.ofConv x) hpq
  rw [hopfPointsMapRingHom, AlgHom.mapValue_apply, AlgHom.mapValue_apply,
    WithConv.ofConv_toConv, WithConv.ofConv_toConv, AlgHom.comp_apply, AlgHom.comp_apply] at hx
  exact h hx

private noncomputable def integralToGenericPointsEquivK {R K : Type u} [CommRing R] [CommRing K]
    (φ : R →+* K) {P : TauCeti.AffineGroupSchemeCat (CommRingCat.of R)}
    {G : TauCeti.AffineGroupSchemeCat (CommRingCat.of K)}
    (eK : TauCeti.AffineGroupSchemeCat.baseChange (CommRingCat.ofHom φ) P ≅ G) :
    let : Algebra R K := φ.toAlgebra
    let HP :=
      ((TauCeti.commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of R)).inverse.obj P).unop
    HopfAlgebra.points (R := R) (H := HP) (CommAlgCat.restrictScalarsObj φ (CommAlgCat.of K K)) ≃*
      (TauCeti.GroupScheme.algebraPointsFunctor K G.obj).obj (CommAlgCat.of K K) :=
  let : Algebra R K := φ.toAlgebra
  let HP :=
    ((TauCeti.commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of R)).inverse.obj P).unop
  let h3 := (TauCeti.CommHopfAlgCat.baseChangePointsMulEquiv (k := R) (K := K)
    (CommAlgCat.of K K) HP).symm
  let h4 := ((_root_.CommHopfAlgCat.pointsFunctorIsoAlgebraPointsFunctor
    (TauCeti.CommHopfAlgCat.baseChange (K := K) HP)).app (CommAlgCat.of K K)).groupIsoToMulEquiv
  let eGrp := (TauCeti.AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (R := R) (S := K) HP).symm ≪≫
    (Over.pullback (Spec.map (CommRingCat.ofHom φ))).mapGrp.mapIso
      (TauCeti.AffineGroupSchemeCat.hopfSpecCoordinateHopfAlgebraIso R P) ≪≫
    (TauCeti.affineGroupSchemeProperty (CommRingCat.of K)).ι.mapIso eK
  let h5 := ((yonedaGrp.mapIso eGrp).app
    (op ((Spec (CommRingCat.of K)).asOver (Spec (CommRingCat.of K))))).groupIsoToMulEquiv
  (h3.trans h4).trans h5

private noncomputable def integralToGenericPointsHomAux {R K : Type u} [CommRing R] [CommRing K]
    (φ : R →+* K) {P : TauCeti.AffineGroupSchemeCat (CommRingCat.of R)}
    {G : TauCeti.AffineGroupSchemeCat (CommRingCat.of K)}
    (eK : TauCeti.AffineGroupSchemeCat.baseChange (CommRingCat.ofHom φ) P ≅ G) :
    (TauCeti.GroupScheme.algebraPointsFunctor R P.obj).obj (CommAlgCat.of R R) →*
      (TauCeti.GroupScheme.algebraPointsFunctor K G.obj).obj (CommAlgCat.of K K) :=
  let HP :=
    ((TauCeti.commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of R)).inverse.obj P).unop
  let h1 := ((TauCeti.AffineGroupSchemeCat.algebraPointsFunctorIsoCoordinatePointsFunctor R P).app
    (CommAlgCat.of R R)).groupIsoToMulEquiv
  ((integralToGenericPointsEquivK φ eK).toMonoidHom.comp (hopfPointsMapRingHom φ HP)).comp
    h1.toMonoidHom

private theorem integralToGenericPointsHomAux_injective {R K : Type u} [CommRing R] [CommRing K]
    {φ : R →+* K} (h : Function.Injective φ)
    {P : TauCeti.AffineGroupSchemeCat (CommRingCat.of R)}
    {G : TauCeti.AffineGroupSchemeCat (CommRingCat.of K)}
    (eK : TauCeti.AffineGroupSchemeCat.baseChange (CommRingCat.ofHom φ) P ≅ G) :
    Function.Injective (integralToGenericPointsHomAux φ eK) :=
  ((integralToGenericPointsEquivK φ eK).injective.comp (hopfPointsMapRingHom_injective h _)).comp
    ((TauCeti.AffineGroupSchemeCat.algebraPointsFunctorIsoCoordinatePointsFunctor R P).app
      (CommAlgCat.of R R)).groupIsoToMulEquiv.injective

/-- Canonical group homomorphism `P(k[[t]]) →* D.points (LaurentSeries k)` associated to an affine
group scheme `P` over `k[[t]]` and an explicit generic-fiber isomorphism
`eK : baseChange (k[[t]] → k((t))) P ≅ chevalleyGroupSchemeOver D (LaurentSeries k)`. -/
noncomputable def parahoricIntegralPointsHom (D : t.ChevalleyDatum ht) (k : Type u) [CommRing k]
    {P : TauCeti.AffineGroupSchemeCat (CommRingCat.of (PowerSeries k))}
    (eK : TauCeti.AffineGroupSchemeCat.baseChange
      (CommRingCat.ofHom (powerSeriesToLaurentRingHom k)) P ≅
        chevalleyGroupSchemeOver D (LaurentSeries k)) :
    (TauCeti.GroupScheme.algebraPointsFunctor (PowerSeries k) P.obj).obj
        (CommAlgCat.of (PowerSeries k) (PowerSeries k)) →*
      D.points (LaurentSeries k) :=
  (chevalleyGroupSchemeOverPointsMulEquiv D (LaurentSeries k)).toMonoidHom.comp
    (integralToGenericPointsHomAux (powerSeriesToLaurentRingHom k) eK)

/-- The canonical integral-to-generic points homomorphism `parahoricIntegralPointsHom D k eK` is
injective because `powerSeriesToLaurentRingHom k` is injective. -/
theorem parahoricIntegralPointsHom_injective (D : t.ChevalleyDatum ht) (k : Type u) [CommRing k]
    {P : TauCeti.AffineGroupSchemeCat (CommRingCat.of (PowerSeries k))}
    (eK : TauCeti.AffineGroupSchemeCat.baseChange
      (CommRingCat.ofHom (powerSeriesToLaurentRingHom k)) P ≅
        chevalleyGroupSchemeOver D (LaurentSeries k)) :
    Function.Injective (parahoricIntegralPointsHom D k eK) :=
  (chevalleyGroupSchemeOverPointsMulEquiv D (LaurentSeries k)).injective.comp
    (integralToGenericPointsHomAux_injective (powerSeriesToLaurentRingHom_injective k) eK)

end StandardAxiomsSetup

/-! ### 2. Canonical Bruhat–Tits Parahoric Group Scheme Theorem -/

section Pillar

private noncomputable abbrev hopfSpecAffineGroupScheme {R : Type u} [CommRing R]
    (H : _root_.CommHopfAlgCat.{u} R) :
    TauCeti.AffineGroupSchemeCat (CommRingCat.of R) :=
  ⟨(AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj (op H), by
    rw [TauCeti.affineGroupSchemeProperty_iff, TauCeti.hopfSpec_obj_X_left]
    infer_instance⟩

private theorem spec_mapMulEquiv_mapDomain_hopfSpec {R : Type u} [CommRing R]
    {H K : _root_.CommHopfAlgCat.{u} R} (f : H ⟶ K) (A : CommAlgCat.{u} R)
    (p : WithConv (K →ₐ[R] A)) :
    AlgebraicGeometry.Spec.mapMulEquiv (BialgHom.mapDomain f.hom p) =
      AlgebraicGeometry.Spec.mapMulEquiv p ≫
        ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map f.op).hom.hom :=
  TauCeti.CommHopfAlgCat.mapMulEquiv_mapDomain A f.hom p

private theorem pointsFunctorIsoAlgebraPointsFunctor_groupIsoToMulEquiv {R : Type u} [CommRing R]
    (H : _root_.CommHopfAlgCat.{u} R) (A : CommAlgCat.{u} R)
    (p : WithConv (H →ₐ[R] A)) :
    ((_root_.CommHopfAlgCat.pointsFunctorIsoAlgebraPointsFunctor H).app A).groupIsoToMulEquiv p =
      AlgebraicGeometry.Spec.mapMulEquiv p :=
  _root_.CommHopfAlgCat.pointsFunctorIsoAlgebraPointsFunctor_hom_app_apply H A p

private theorem pointsFunctorIsoAlgebraPointsFunctor_symm_apply_apply {R : Type u} [CommRing R]
    (H : _root_.CommHopfAlgCat.{u} R) (A : CommAlgCat.{u} R)
    (p : WithConv (H →ₐ[R] A)) :
    ((_root_.CommHopfAlgCat.pointsFunctorIsoAlgebraPointsFunctor H).symm.app
      A).groupIsoToMulEquiv
      (((_root_.CommHopfAlgCat.pointsFunctorIsoAlgebraPointsFunctor H).app
        A).groupIsoToMulEquiv p) = p :=
  congrArg (fun f ↦ GrpCat.Hom.hom f p)
    ((_root_.CommHopfAlgCat.pointsFunctorIsoAlgebraPointsFunctor H).hom_inv_id_app A)

private theorem pointsFunctorIsoAlgebraPointsFunctor_apply_symm_apply {R : Type u} [CommRing R]
    (H : _root_.CommHopfAlgCat.{u} R) (A : CommAlgCat.{u} R)
    (p : (TauCeti.GroupScheme.algebraPointsFunctor R
      ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj (op H))).obj A) :
    ((_root_.CommHopfAlgCat.pointsFunctorIsoAlgebraPointsFunctor H).app A).groupIsoToMulEquiv
      (((_root_.CommHopfAlgCat.pointsFunctorIsoAlgebraPointsFunctor H).symm.app
        A).groupIsoToMulEquiv p) = p :=
  congrArg (fun f ↦ GrpCat.Hom.hom f p)
    ((_root_.CommHopfAlgCat.pointsFunctorIsoAlgebraPointsFunctor H).inv_hom_id_app A)

private theorem integralToGenericPointsHomAux_apply {R K : Type u} [CommRing R] [CommRing K]
    (φ : R →+* K) {P : TauCeti.AffineGroupSchemeCat (CommRingCat.of R)}
    {G : TauCeti.AffineGroupSchemeCat (CommRingCat.of K)}
    (eK : TauCeti.AffineGroupSchemeCat.baseChange (CommRingCat.ofHom φ) P ≅ G)
    (p : (TauCeti.GroupScheme.algebraPointsFunctor R P.obj).obj (CommAlgCat.of R R)) :
    let _ : Algebra R K := φ.toAlgebra
    let HP :=
      ((TauCeti.commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of R)).inverse.obj P).unop
    integralToGenericPointsHomAux φ eK p =
      AlgebraicGeometry.Spec.mapMulEquiv
        ((TauCeti.CommHopfAlgCat.baseChangePointsMulEquiv (k := R) (K := K)
          (CommAlgCat.of K K) HP).symm
          (hopfPointsMapRingHom φ HP
            (((TauCeti.AffineGroupSchemeCat.algebraPointsFunctorIsoCoordinatePointsFunctor R
              P).app (CommAlgCat.of R R)).groupIsoToMulEquiv p))) ≫
        ((TauCeti.AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (R := R) (S := K) HP).inv ≫
          (Over.pullback (Spec.map (CommRingCat.ofHom φ))).mapGrp.map
            (TauCeti.AffineGroupSchemeCat.hopfSpecCoordinateHopfAlgebraIso R P).hom ≫
          eK.hom.hom).hom.hom := by
  let _ : Algebra R K := φ.toAlgebra
  let HP :=
    ((TauCeti.commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of R)).inverse.obj P).unop
  let qK : WithConv ((TauCeti.CommHopfAlgCat.baseChange (K := K) HP : Type u) →ₐ[K] K) :=
    (TauCeti.CommHopfAlgCat.baseChangePointsMulEquiv (k := R) (K := K)
      (CommAlgCat.of K K) HP).symm
      (hopfPointsMapRingHom φ HP
        (((TauCeti.AffineGroupSchemeCat.algebraPointsFunctorIsoCoordinatePointsFunctor R
          P).app (CommAlgCat.of R R)).groupIsoToMulEquiv p))
  exact congrArg (· ≫
      ((TauCeti.AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (R := R) (S := K) HP).inv ≫
        (Over.pullback (Spec.map (CommRingCat.ofHom φ))).mapGrp.map
          (TauCeti.AffineGroupSchemeCat.hopfSpecCoordinateHopfAlgebraIso R P).hom ≫
        eK.hom.hom).hom.hom)
    (pointsFunctorIsoAlgebraPointsFunctor_groupIsoToMulEquiv
      (TauCeti.CommHopfAlgCat.baseChange (K := K) HP) (CommAlgCat.of K K) qK)

private theorem integralToGenericPointsHomAux_trans {R K : Type u} [CommRing R] [CommRing K]
    (φ : R →+* K) {P : TauCeti.AffineGroupSchemeCat (CommRingCat.of R)}
    {G₁ G₂ : TauCeti.AffineGroupSchemeCat (CommRingCat.of K)}
    (e₁ : TauCeti.AffineGroupSchemeCat.baseChange (CommRingCat.ofHom φ) P ≅ G₁)
    (e₂ : G₁ ≅ G₂)
    (p : (TauCeti.GroupScheme.algebraPointsFunctor R P.obj).obj (CommAlgCat.of R R)) :
    integralToGenericPointsHomAux φ (e₁ ≪≫ e₂) p =
      integralToGenericPointsHomAux φ e₁ p ≫ e₂.hom.hom.hom.hom := by
  rw [integralToGenericPointsHomAux_apply, integralToGenericPointsHomAux_apply]
  have hcomp : (e₁ ≪≫ e₂).hom.hom = e₁.hom.hom ≫ e₂.hom.hom := rfl
  rw [hcomp, ← Category.assoc, ← Category.assoc, Grp.comp_hom_hom]
  exact (Category.assoc _ _ _).symm

private theorem hopfSpec_counit_baseChange_comp {R K : Type u} [CommRing R] [CommRing K]
    [Algebra R K] (H : _root_.CommHopfAlgCat.{u} R) (G : _root_.CommHopfAlgCat.{u} K)
    (eH : TauCeti.CommHopfAlgCat.baseChange (K := K) H ≅ G) :
    let P := hopfSpecAffineGroupScheme H
    let HP :=
      ((TauCeti.commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of R)).inverse.obj P).unop
    let counit := TauCeti.AffineGroupSchemeCat.hopfSpecCoordinateHopfAlgebraIso R P
    let β : H ≅ HP :=
      ((AlgebraicGeometry.hopfSpec.fullyFaithful (R := CommRingCat.of R)).preimageIso counit).unop
    (AlgebraicGeometry.hopfSpec (CommRingCat.of K)).map
        (TauCeti.CommHopfAlgCat.baseChangeMap (K := K) β.inv).op ≫
      ((TauCeti.AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (R := R) (S := K) HP).inv ≫
        (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).mapGrp.map counit.hom ≫
        (TauCeti.AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (R := R) (S := K) H).hom ≫
        (AlgebraicGeometry.hopfSpec (CommRingCat.of K)).map eH.inv.op) =
      (AlgebraicGeometry.hopfSpec (CommRingCat.of K)).map eH.inv.op := by
  intro P HP counit β
  have hβ_hom : (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map β.hom.op = counit.hom :=
    (AlgebraicGeometry.hopfSpec.fullyFaithful (R := CommRingCat.of R)).map_preimage counit.hom
  have hnat :=
    TauCeti.AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso_hom_naturality (R := R) (S := K) β.hom
  have heGrp :
      (TauCeti.AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (R := R) (S := K) HP).inv ≫
        (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).mapGrp.map counit.hom ≫
        (TauCeti.AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (R := R) (S := K) H).hom ≫
        (AlgebraicGeometry.hopfSpec (CommRingCat.of K)).map eH.inv.op =
        (AlgebraicGeometry.hopfSpec (CommRingCat.of K)).map
          (TauCeti.CommHopfAlgCat.baseChangeMap (K := K) β.hom).op ≫
        (AlgebraicGeometry.hopfSpec (CommRingCat.of K)).map eH.inv.op := by
    rw [← hβ_hom, ← Category.assoc ((Over.pullback _).mapGrp.map _), hnat,
      ← Category.assoc, Iso.inv_hom_id_assoc]
  have hcancel :
      (AlgebraicGeometry.hopfSpec (CommRingCat.of K)).map
          (TauCeti.CommHopfAlgCat.baseChangeMap (K := K) β.inv).op ≫
        (AlgebraicGeometry.hopfSpec (CommRingCat.of K)).map
          (TauCeti.CommHopfAlgCat.baseChangeMap (K := K) β.hom).op = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, ← op_comp,
      ← (TauCeti.CommHopfAlgCat.baseChangeFunctor (k := R) (K := K)).map_comp,
      Iso.hom_inv_id, CategoryTheory.Functor.map_id, op_id, CategoryTheory.Functor.map_id]
  rw [heGrp, ← Category.assoc, hcancel, Category.id_comp]

private theorem exists_hopfSpec_genericFiber_iso_core
    {R K : Type u} [CommRing R] [CommRing K] (φ : R →+* K)
    (H : _root_.CommHopfAlgCat.{u} R) (G : _root_.CommHopfAlgCat.{u} K)
    (eH : @TauCeti.CommHopfAlgCat.baseChange R K _ _ φ.toAlgebra H ≅ G) :
    let _ : Algebra R K := φ.toAlgebra
    ∃ eK : TauCeti.AffineGroupSchemeCat.baseChange (CommRingCat.ofHom φ)
        (hopfSpecAffineGroupScheme H) ≅ hopfSpecAffineGroupScheme G,
      ∀ p : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R),
        ((_root_.CommHopfAlgCat.pointsFunctorIsoAlgebraPointsFunctor G).symm.app
            (CommAlgCat.of K K)).groupIsoToMulEquiv
          (integralToGenericPointsHomAux φ eK
            (((_root_.CommHopfAlgCat.pointsFunctorIsoAlgebraPointsFunctor H).app
              (CommAlgCat.of R R)).groupIsoToMulEquiv p)) =
        BialgHom.mapDomain eH.inv.hom
          (AlgHom.baseChangePointsMulEquiv (k := R) (K := K) (A := H) (R := K)
            (AlgHom.mapValue (Algebra.ofId R K) p)) := by
  let _ : Algebra R K := φ.toAlgebra
  let P := hopfSpecAffineGroupScheme H
  let Gsch := hopfSpecAffineGroupScheme G
  let eK : TauCeti.AffineGroupSchemeCat.baseChange (CommRingCat.ofHom φ) P ≅ Gsch :=
    (TauCeti.affineGroupSchemeProperty (CommRingCat.of K)).isoMk
      (TauCeti.AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (R := R) (S := K) H ≪≫
        (AlgebraicGeometry.hopfSpec (CommRingCat.of K)).mapIso eH.symm.op)
  refine ⟨eK, fun p ↦ ?_⟩
  let HP :=
    ((TauCeti.commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of R)).inverse.obj P).unop
  let counit := TauCeti.AffineGroupSchemeCat.hopfSpecCoordinateHopfAlgebraIso R P
  let β : H ≅ HP :=
    ((AlgebraicGeometry.hopfSpec.fullyFaithful (R := CommRingCat.of R)).preimageIso counit).unop
  have hβ_inv : (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map β.inv.op = counit.inv :=
    (AlgebraicGeometry.hopfSpec.fullyFaithful (R := CommRingCat.of R)).map_preimage counit.inv
  have hstep1 :
      ((TauCeti.AffineGroupSchemeCat.algebraPointsFunctorIsoCoordinatePointsFunctor R P).app
        (CommAlgCat.of R R)).groupIsoToMulEquiv
        (((_root_.CommHopfAlgCat.pointsFunctorIsoAlgebraPointsFunctor H).app
          (CommAlgCat.of R R)).groupIsoToMulEquiv p) =
        BialgHom.mapDomain β.inv.hom p := by
    apply ((TauCeti.AffineGroupSchemeCat.algebraPointsFunctorIsoCoordinatePointsFunctor R P).app
      (CommAlgCat.of R R)).groupIsoToMulEquiv.symm.injective
    have hinv :=
      TauCeti.AffineGroupSchemeCat.algebraPointsFunctorIsoCoordinatePointsFunctor_inv_app_apply
        R P (CommAlgCat.of R R) (BialgHom.mapDomain β.inv.hom p)
    have hcomp : ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map β.inv.op).hom.hom ≫
        counit.hom.hom.hom = 𝟙 _ := by
      have hc : (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map β.inv.op ≫ counit.hom =
          𝟙 _ := by rw [hβ_inv, Iso.inv_hom_id]
      rw [← Grp.comp_hom_hom]
      exact congrArg (fun f ↦ f.hom.hom) hc
    have hrhs : AlgebraicGeometry.Spec.mapMulEquiv (BialgHom.mapDomain β.inv.hom p) ≫
        counit.hom.hom.hom = AlgebraicGeometry.Spec.mapMulEquiv p :=
      (congrArg (· ≫ counit.hom.hom.hom)
        (spec_mapMulEquiv_mapDomain_hopfSpec β.inv (CommAlgCat.of R R) p)).trans
        ((Category.assoc _ _ _).trans ((congrArg (AlgebraicGeometry.Spec.mapMulEquiv p ≫ ·)
          hcomp).trans (Category.comp_id _)))
    exact (MulEquiv.symm_apply_apply _ _).trans
      ((pointsFunctorIsoAlgebraPointsFunctor_groupIsoToMulEquiv H (CommAlgCat.of R R) p).trans
        (hrhs.symm.trans hinv.symm))
  let q : WithConv ((TauCeti.CommHopfAlgCat.baseChange (K := K) H : Type u) →ₐ[K] K) :=
    AlgHom.baseChangePointsMulEquiv (k := R) (K := K) (A := H) (R := K)
      (AlgHom.mapValue (Algebra.ofId R K) p)
  have hstep23 :
      (TauCeti.CommHopfAlgCat.baseChangePointsMulEquiv (k := R) (K := K)
        (CommAlgCat.of K K) HP).symm
        (hopfPointsMapRingHom φ HP (BialgHom.mapDomain β.inv.hom p)) =
        BialgHom.mapDomain (TauCeti.CommHopfAlgCat.baseChangeMap (K := K) β.inv).hom q := by
    apply WithConv.ofConv_injective; apply Algebra.TensorProduct.ext'; intro s x
    rw [TauCeti.CommHopfAlgCat.baseChangePointsMulEquiv_symm_apply_tmul,
      BialgHom.mapDomain_apply_apply, TauCeti.CommHopfAlgCat.baseChangeMap_apply_tmul,
      AlgHom.baseChangePointsMulEquiv_apply_tmul, hopfPointsMapRingHom, AlgHom.mapValue_apply,
      AlgHom.mapValue_apply, WithConv.ofConv_toConv, WithConv.ofConv_toConv, AlgHom.comp_apply,
      AlgHom.comp_apply, BialgHom.mapDomain_apply_apply]
  have hcomp_grp := hopfSpec_counit_baseChange_comp H G eH
  have hstep45 :
      integralToGenericPointsHomAux φ eK
        (((_root_.CommHopfAlgCat.pointsFunctorIsoAlgebraPointsFunctor H).app
          (CommAlgCat.of R R)).groupIsoToMulEquiv p) =
        ((_root_.CommHopfAlgCat.pointsFunctorIsoAlgebraPointsFunctor G).app
          (CommAlgCat.of K K)).groupIsoToMulEquiv (BialgHom.mapDomain eH.inv.hom q) := by
    have harg := (congrArg (fun z ↦ (TauCeti.CommHopfAlgCat.baseChangePointsMulEquiv
        (k := R) (K := K) (CommAlgCat.of K K) HP).symm (hopfPointsMapRingHom φ HP z))
      hstep1).trans hstep23
    have hspec := (congrArg AlgebraicGeometry.Spec.mapMulEquiv harg).trans
      (spec_mapMulEquiv_mapDomain_hopfSpec
        (TauCeti.CommHopfAlgCat.baseChangeMap (K := K) β.inv) (CommAlgCat.of K K) q)
    have hm :
        ((AlgebraicGeometry.hopfSpec (CommRingCat.of K)).map
            (TauCeti.CommHopfAlgCat.baseChangeMap (K := K) β.inv).op).hom.hom ≫
          ((TauCeti.AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (R := R) (S := K) HP).inv ≫
            (Over.pullback (Spec.map (CommRingCat.ofHom φ))).mapGrp.map counit.hom ≫
            eK.hom.hom).hom.hom =
          ((AlgebraicGeometry.hopfSpec (CommRingCat.of K)).map eH.inv.op).hom.hom := by
      rw [← Grp.comp_hom_hom]
      exact congrArg (fun f ↦ f.hom.hom) hcomp_grp
    exact (integralToGenericPointsHomAux_apply φ eK _).trans
      ((congrArg (· ≫ _) hspec).trans ((Category.assoc _ _ _).trans
        ((congrArg (AlgebraicGeometry.Spec.mapMulEquiv q ≫ ·) hm).trans
          ((spec_mapMulEquiv_mapDomain_hopfSpec eH.inv (CommAlgCat.of K K) q).symm.trans
            (pointsFunctorIsoAlgebraPointsFunctor_groupIsoToMulEquiv G
              (CommAlgCat.of K K) _).symm))))
  exact (congrArg (((_root_.CommHopfAlgCat.pointsFunctorIsoAlgebraPointsFunctor G).symm.app
    (CommAlgCat.of K K)).groupIsoToMulEquiv) hstep45).trans
    (pointsFunctorIsoAlgebraPointsFunctor_symm_apply_apply G (CommAlgCat.of K K) _)

private theorem exists_hopfSpec_genericFiber_iso
    {R K : Type u} [CommRing R] [CommRing K] (φ : R →+* K)
    [inst : Algebra R K] (hinst : inst = φ.toAlgebra)
    (H : _root_.CommHopfAlgCat.{u} R) (G : _root_.CommHopfAlgCat.{u} K)
    (eH : TauCeti.CommHopfAlgCat.baseChange (K := K) H ≅ G) :
    ∃ eK : TauCeti.AffineGroupSchemeCat.baseChange (CommRingCat.ofHom φ)
        (hopfSpecAffineGroupScheme H) ≅ hopfSpecAffineGroupScheme G,
      ∀ p : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R),
        ((_root_.CommHopfAlgCat.pointsFunctorIsoAlgebraPointsFunctor G).symm.app
            (CommAlgCat.of K K)).groupIsoToMulEquiv
          (integralToGenericPointsHomAux φ eK
            (((_root_.CommHopfAlgCat.pointsFunctorIsoAlgebraPointsFunctor H).app
              (CommAlgCat.of R R)).groupIsoToMulEquiv p)) =
        BialgHom.mapDomain eH.inv.hom
          (AlgHom.baseChangePointsMulEquiv (k := R) (K := K) (A := H) (R := K)
            (AlgHom.mapValue (Algebra.ofId R K) p)) := by
  subst hinst
  exact exists_hopfSpec_genericFiber_iso_core φ H G eH

private theorem chevalleyGroupSchemeOver_hopfSpec_points
    {t : TauCeti.DynkinType} {ht : t.Valid} (D : t.ChevalleyDatum ht)
    (A : Type u) [CommRing A] :
    ∃ e : hopfSpecAffineGroupScheme (chevalleyHopfAlgOver D A) ≅
        chevalleyGroupSchemeOver D A,
      ∀ p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of A)) ⟶
          (hopfSpecAffineGroupScheme (chevalleyHopfAlgOver D A)).obj.X,
        chevalleyGroupSchemeOverPointsMulEquiv D A (p ≫ e.hom.hom.hom.hom) =
          chevalleyBaseChangePointsEquiv D A A
            (((_root_.CommHopfAlgCat.pointsFunctorIsoAlgebraPointsFunctor
              (chevalleyHopfAlgOver D A)).symm.app (CommAlgCat.of A A)).groupIsoToMulEquiv p) := by
  let G := chevalleyHopfAlgOver D A
  let G₀ := TauCeti.CommHopfAlgCat.baseChange (K := A) (chevalleyCoordHopfAlg D)
  let eqG : G = G₀ := chevalleyHopfAlgOver_def D A
  let e : hopfSpecAffineGroupScheme G ≅ chevalleyGroupSchemeOver D A :=
    (TauCeti.affineGroupSchemeProperty (CommRingCat.of A)).isoMk
      ((AlgebraicGeometry.hopfSpec (CommRingCat.of A)).mapIso (eqToIso eqG).symm.op)
  refine ⟨e, fun p ↦ ?_⟩
  let q : WithConv (G →ₐ[A] A) :=
    ((_root_.CommHopfAlgCat.pointsFunctorIsoAlgebraPointsFunctor G).symm.app
      (CommAlgCat.of A A)).groupIsoToMulEquiv p
  have hp : p = AlgebraicGeometry.Spec.mapMulEquiv q := by
    have h1 := pointsFunctorIsoAlgebraPointsFunctor_apply_symm_apply G (CommAlgCat.of A A) p
    have h2 := pointsFunctorIsoAlgebraPointsFunctor_groupIsoToMulEquiv G (CommAlgCat.of A A) q
    exact h1.symm.trans h2
  have hpe : p ≫ e.hom.hom.hom.hom =
      ((_root_.CommHopfAlgCat.pointsFunctorIsoAlgebraPointsFunctor G₀).app
        (CommAlgCat.of A A)).groupIsoToMulEquiv
        (BialgHom.mapDomain (eqToIso eqG).inv.hom q) := by
    have h1 : p ≫ e.hom.hom.hom.hom =
        AlgebraicGeometry.Spec.mapMulEquiv q ≫
          ((AlgebraicGeometry.hopfSpec (CommRingCat.of A)).map (eqToIso eqG).inv.op).hom.hom :=
      congrArg (· ≫ e.hom.hom.hom.hom) hp
    exact h1.trans ((spec_mapMulEquiv_mapDomain_hopfSpec (eqToIso eqG).inv
      (CommAlgCat.of A A) q).symm.trans
      (pointsFunctorIsoAlgebraPointsFunctor_groupIsoToMulEquiv G₀ (CommAlgCat.of A A) _).symm)
  have hpe' : ((_root_.CommHopfAlgCat.pointsFunctorIsoAlgebraPointsFunctor G₀).symm.app
      (CommAlgCat.of A A)).groupIsoToMulEquiv (p ≫ e.hom.hom.hom.hom) =
      BialgHom.mapDomain (eqToIso eqG).inv.hom q :=
    (congrArg (((_root_.CommHopfAlgCat.pointsFunctorIsoAlgebraPointsFunctor G₀).symm.app
      (CommAlgCat.of A A)).groupIsoToMulEquiv) hpe).trans
      (pointsFunctorIsoAlgebraPointsFunctor_symm_apply_apply G₀ (CommAlgCat.of A A) _)
  exact (congrArg
    ((TauCeti.CommHopfAlgCat.baseChangePointsMulEquiv (k := ℤ) (K := A)
        (CommAlgCat.of A A) (chevalleyCoordHopfAlg D)).trans
      (D.pointsPresentation
        (CommAlgCat.restrictScalarsObj (algebraMap ℤ A) (CommAlgCat.of A A))).mulEquiv)
    hpe').trans (chevalleyBaseChangePointsEquiv_eq_baseChange D A A q).symm

private theorem parahoric_scheme_model_exists (k : Type u) [Field k]
    {t : TauCeti.DynkinType} {ht : t.Valid} (D : t.ChevalleyDatum ht) (x : Fin t.rank → ℚ) :
    ∃ (P : TauCeti.AffineGroupSchemeCat (CommRingCat.of (PowerSeries k)))
      (eK : TauCeti.AffineGroupSchemeCat.baseChange
        (CommRingCat.ofHom (powerSeriesToLaurentRingHom k)) P ≅
          chevalleyGroupSchemeOver D (LaurentSeries k)),
      TauCeti.smoothAffineGroupSchemeProperty (CommRingCat.of (PowerSeries k)) P ∧
      TauCeti.geometricallyConnectedAffineGroupSchemeProperty (CommRingCat.of k)
        (TauCeti.AffineGroupSchemeCat.baseChange
          (CommRingCat.ofHom (powerSeriesConstRingHom k)) P) ∧
      (parahoricIntegralPointsHom D k eK).range = parahoricIntegralSubgroup k D x := by
  let H : _root_.CommHopfAlgCat.{u} (PowerSeries k) :=
    _root_.CommHopfAlgCat.of (PowerSeries k) (parahoricHopfAlg k D x)
  let G : _root_.CommHopfAlgCat.{u} (LaurentSeries k) :=
    chevalleyHopfAlgOver D (LaurentSeries k)
  let eH : TauCeti.CommHopfAlgCat.baseChange (K := LaurentSeries k) H ≅ G :=
    { hom := _root_.CommHopfAlgCat.ofHom (parahoricGenericFiberEquiv k D x).toBialgHom
      inv := _root_.CommHopfAlgCat.ofHom (parahoricGenericFiberEquiv k D x).symm.toBialgHom
      hom_inv_id := by
        apply _root_.CommHopfAlgCat.hom_ext
        apply _root_.BialgHom.ext; intro z
        exact (parahoricGenericFiberEquiv k D x).symm_apply_apply z
      inv_hom_id := by
        apply _root_.CommHopfAlgCat.hom_ext
        apply _root_.BialgHom.ext; intro z
        exact (parahoricGenericFiberEquiv k D x).apply_symm_apply z }
  have hinst : (HahnSeries.powerSeriesAlgebra (Γ := ℤ) (R := k)) =
      (powerSeriesToLaurentRingHom k).toAlgebra :=
    Algebra.algebra_ext _ _ (fun _ ↦ rfl)
  obtain ⟨eK₁, heK₁⟩ := exists_hopfSpec_genericFiber_iso (powerSeriesToLaurentRingHom k)
    (inst := HahnSeries.powerSeriesAlgebra (Γ := ℤ) (R := k)) hinst H G eH
  obtain ⟨eG, heG⟩ := chevalleyGroupSchemeOver_hopfSpec_points D (LaurentSeries k)
  let P := hopfSpecAffineGroupScheme H
  let eK : TauCeti.AffineGroupSchemeCat.baseChange
      (CommRingCat.ofHom (powerSeriesToLaurentRingHom k)) P ≅
        chevalleyGroupSchemeOver D (LaurentSeries k) :=
    eK₁ ≪≫ eG
  refine ⟨P, eK, ?_, ?_, ?_⟩
  · exact (TauCeti.algebraSmooth_iff_smooth_hopfSpec (PowerSeries k) H).mp
      ((TauCeti.smoothCommHopfAlgProperty_iff H).mpr inferInstance)
  · let _ : Algebra (PowerSeries k) k := (PowerSeries.constantCoeff (R := k)).toAlgebra
    let Pk := hopfSpecAffineGroupScheme (TauCeti.CommHopfAlgCat.baseChange (K := k) H)
    let ek : TauCeti.AffineGroupSchemeCat.baseChange
        (CommRingCat.ofHom (powerSeriesConstRingHom k)) P ≅ Pk :=
      (TauCeti.affineGroupSchemeProperty (CommRingCat.of k)).isoMk
        (TauCeti.AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (R := PowerSeries k) (S := k) H)
    have hPk : TauCeti.geometricallyConnectedAffineGroupSchemeProperty (CommRingCat.of k) Pk :=
      (TauCeti.geometricallyConnectedAffineGroupSchemeProperty_iff (CommRingCat.of k) Pk).mpr
        ((TauCeti.geometricallyConnectedCommHopfAlg_iff_geometricallyConnected_hopfSpec k _).mp
          (geometricallyConnected_dilatationSpecialFiber k (weilFixedAlg k D x)))
    exact (TauCeti.geometricallyConnectedAffineGroupSchemeProperty (CommRingCat.of k)).prop_of_iso
      ek.symm hPk
  · let hH := ((_root_.CommHopfAlgCat.pointsFunctorIsoAlgebraPointsFunctor H).app
        (CommAlgCat.of (PowerSeries k) (PowerSeries k))).groupIsoToMulEquiv
    have hpt : ∀ p : WithConv (parahoricHopfAlg k D x →ₐ[PowerSeries k] PowerSeries k),
        parahoricIntegralPointsHom D k eK (hH p) = parahoricPointsMap k D x p := fun p ↦
      (congrArg (chevalleyGroupSchemeOverPointsMulEquiv D (LaurentSeries k))
        (integralToGenericPointsHomAux_trans (powerSeriesToLaurentRingHom k) eK₁ eG (hH p))).trans
        ((heG (integralToGenericPointsHomAux (powerSeriesToLaurentRingHom k) eK₁ (hH p))).trans
          ((congrArg (chevalleyBaseChangePointsEquiv D (LaurentSeries k) (LaurentSeries k))
            (heK₁ p)).trans (parahoricPointsMap_apply k D x p).symm))
    rw [parahoricIntegralSubgroup_def]
    ext g
    simp only [MonoidHom.mem_range]
    constructor
    · rintro ⟨q, rfl⟩
      let p : WithConv (parahoricHopfAlg k D x →ₐ[PowerSeries k] PowerSeries k) := hH.symm q
      refine ⟨p, (hpt p).symm.trans ?_⟩
      exact congrArg (parahoricIntegralPointsHom D k eK) (hH.apply_symm_apply q)
    · rintro ⟨p, rfl⟩
      exact ⟨hH p, hpt p⟩

/-- **Bruhat–Tits Parahoric Group Scheme & Moy–Prasad Realization Theorem**
(Bruhat–Tits, *Groupes réductifs sur un corps local II*, Publ. Math. IHÉS **60** (1984),
§§4.6, 5.2.6; Haines–Rapoport 2008, Appendix; Landvogt 1996):
for any field `k`, valid Dynkin type `t`, and Chevalley datum `D : t.ChevalleyDatum ht`, the loop
group `G(k((t))) = D.points (LaurentSeries k)` admits:
1. a normal subgroup `G₀ ◁ G(k((t)))` carrying an affine Bruhat–Tits Tits system `T` with infinite
   Weyl group and simple reflections indexed by `Option (Fin t.rank)`, a Kottwitz complement `Ω`
   normalizing the standard Iwahori `T.ambientParabolic ∅` with `G₀ ⊔ Ω = ⊤`, and a Kottwitz
   component isomorphism `G(k((t))) ⧸ G₀ ≃* Multiplicative ((Fin t.rank → ℤ) ⧸ D.weightLattice)`;
2. for every proper affine Dynkin node subset `J ≠ Set.univ`, a smooth affine parahoric group
   scheme `P` over `k[[t]]` with geometrically connected special fiber over `k`, an explicit
   generic-fiber isomorphism `eK : baseChange (k[[t]] → k((t))) P ≅ chevalleyGroupSchemeOver D
   (LaurentSeries k)` identifying `P(k[[t]])` with `T.ambientParabolic (e ⁻¹' J)` via
   `parahoricIntegralPointsHom D k eK`, a rational apartment facet point `x : Fin t.rank → ℚ`
   realizing `T.ambientParabolic (e ⁻¹' J)` inside
   `moyPrasadAutSubgroup k (chevalleyWeightEval D x)` and containing all affine root elements
   `u_{γ+m}(c)` with `⟨γ, x⟩ + m ≥ 0`, and a transverse opposite pro-unipotent subgroup `Uopp`
   containing all `u_{γ+m}(c)` with `⟨γ, x⟩ + m < 0`. -/
theorem bruhatTits_parahoricGroupScheme (k : Type u) [Field k]
    {t : TauCeti.DynkinType} {ht : t.Valid} (D : t.ChevalleyDatum ht) :
    ∃ (G₀ : Subgroup (D.points (LaurentSeries k)))
      (hG₀ : G₀.Normal)
      (T : TauCeti.TitsSystem G₀)
      (e : T.simple ≃ Option (Fin t.rank))
      (Ω : Subgroup (D.points (LaurentSeries k))),
      let _ : G₀.Normal := hG₀
      Infinite T.WeylGroup ∧
      G₀ ⊔ Ω = ⊤ ∧
      Ω ≤ Subgroup.normalizer
        (T.ambientParabolic (∅ : Set T.simple) : Set (D.points (LaurentSeries k))) ∧
      Nonempty ((D.points (LaurentSeries k) ⧸ G₀) ≃*
        Multiplicative ((Fin t.rank → ℤ) ⧸ D.weightLattice)) ∧
      ∀ (J : Set (Option (Fin t.rank))), J ≠ Set.univ →
        ∃ (P : TauCeti.AffineGroupSchemeCat (CommRingCat.of (PowerSeries k)))
          (eK : TauCeti.AffineGroupSchemeCat.baseChange
            (CommRingCat.ofHom (powerSeriesToLaurentRingHom k)) P ≅
              chevalleyGroupSchemeOver D (LaurentSeries k))
          (x : Fin t.rank → ℚ)
          (Uopp : Subgroup (D.points (LaurentSeries k))),
          TauCeti.smoothAffineGroupSchemeProperty (CommRingCat.of (PowerSeries k)) P ∧
          TauCeti.geometricallyConnectedAffineGroupSchemeProperty (CommRingCat.of k)
            (TauCeti.AffineGroupSchemeCat.baseChange
              (CommRingCat.ofHom (powerSeriesConstRingHom k)) P) ∧
          (parahoricIntegralPointsHom D k eK).range = T.ambientParabolic (e ⁻¹' J) ∧
          (T.ambientParabolic (e ⁻¹' J)).map (D.points (LaurentSeries k)).subtype ≤
            moyPrasadAutSubgroup k (chevalleyWeightEval D x) ∧
          (∀ (γ : Fin t.numRoots) (m : ℤ) (c : k),
            0 ≤ chevalleyRootEval t ht γ x + m →
              chevalleyAffineRootElem D k γ m c ∈ T.ambientParabolic (e ⁻¹' J)) ∧
          (∀ (γ : Fin t.numRoots) (m : ℤ) (c : k),
            chevalleyRootEval t ht γ x + m < 0 →
              chevalleyAffineRootElem D k γ m c ∈ Uopp) ∧
          Uopp ⊓ T.ambientParabolic (e ⁻¹' J) = ⊥ := by
  refine ⟨chevalleyAffineConnected k D, chevalleyAffineConnected_normal k D,
    chevalleyAffineTitsSystem k D, chevalleyAffineTitsSimpleEquiv k D,
    chevalleyKottwitzComplement k D, ?_, ?_, ?_, ?_, ?_⟩
  · exact infinite_chevalleyAffineTitsWeylGroup k D
  · exact chevalleyAffineConnected_sup_kottwitzComplement k D
  · rw [chevalleyAffineTits_ambientParabolic_empty]
    exact chevalleyKottwitzComplement_le_normalizer_iwahori k D
  · exact kottwitzQuotientEquiv k D
  · intro J hJ
    let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
    obtain ⟨x, hx⟩ := exists_facetPoint_of_ne_univ (t := t) (ht := ht) J hJ
    obtain ⟨P, eK, hsm, hconn, hrng⟩ := parahoric_scheme_model_exists k D x
    have hPeq := parahoricIntegralSubgroup_eq_ambientParabolic k D hx
    refine ⟨P, eK, x, moyPrasadOppSubgroup k D x, hsm, hconn, hrng.trans hPeq, ?_, ?_, ?_, ?_⟩
    · rw [chevalleyWeightEval_def]
      exact ambientParabolic_le_moyPrasad_of_mem_alcoveFacet k D hx
    · intro γ m c hge
      rw [chevalleyRootEval_def, ← root'_rationalRootSystem_eq_sum] at hge
      rw [chevalleyAffineRootElem_def, ← hPeq]
      exact rootSubgroupPoints_single_mem_parahoricIntegralSubgroup k D x γ m c hge
    · intro γ m c hlt
      rw [chevalleyRootEval_def, ← root'_rationalRootSystem_eq_sum] at hlt
      rw [chevalleyAffineRootElem_def]
      exact rootSubgroupPoints_single_mem_moyPrasadOppSubgroup k D x γ m c hlt
    · exact moyPrasadOppSubgroup_inf_ambientParabolic_eq_bot k D hx

end Pillar

/-! ### 3. Standard Parahoric Consequences and Specializations -/

section Corollaries

/-- **Moy–Prasad diagonal integrality of parahoric subgroups**: for every proper facet
`J ≠ univ` and `g ∈ P_J`, all diagonal entries of `g` and `g⁻¹` lie in
`HahnSeries.nonnegSubring ℤ k`. -/
theorem parahoric_diag_mem_nonnegSubring (k : Type u) [Field k]
    {t : TauCeti.DynkinType} {ht : t.Valid} (D : t.ChevalleyDatum ht) :
    ∃ (G₀ : Subgroup (D.points (LaurentSeries k)))
      (T : TauCeti.TitsSystem G₀)
      (e : T.simple ≃ Option (Fin t.rank)),
      G₀.Normal ∧
      ∀ (J : Set (Option (Fin t.rank))), J ≠ Set.univ →
        ∀ g ∈ T.ambientParabolic (e ⁻¹' J), ∀ i : Fin D.dim,
          ((g : Matrix.GeneralLinearGroup (Fin D.dim) (LaurentSeries k)) :
              Matrix (Fin D.dim) (Fin D.dim) (LaurentSeries k)) i i ∈
            HahnSeries.nonnegSubring ℤ k ∧
          ((↑(g⁻¹ : D.points (LaurentSeries k)) :
              Matrix.GeneralLinearGroup (Fin D.dim) (LaurentSeries k)) :
              Matrix (Fin D.dim) (Fin D.dim) (LaurentSeries k)) i i ∈
            HahnSeries.nonnegSubring ℤ k := by
  obtain ⟨G₀, hG₀, T, e, _, _, _, _, _, hfac⟩ := bruhatTits_parahoricGroupScheme k D
  refine ⟨G₀, T, e, hG₀, fun J hJ g hg i ↦ ?_⟩
  obtain ⟨_, _, x, _, _, _, _, hMP, _, _, _⟩ := hfac J hJ
  have hgMP : (g : Matrix.GeneralLinearGroup (Fin D.dim) (LaurentSeries k)) ∈
      moyPrasadAutSubgroup k (chevalleyWeightEval D x) :=
    hMP (Subgroup.mem_map_of_mem (D.points (LaurentSeries k)).subtype hg)
  simpa using diag_mem_nonnegSubring_of_mem_moyPrasadAutSubgroup hgMP i

/-- **Injectivity of translated parahoric big-cell charts**: for every proper facet `J ≠ univ`,
there is an opposite pro-unipotent subgroup `Uopp` whose translated big-cell chart
`bigCellChart Uopp P_J g₀` is injective at every base point `g₀ ∈ G(k((t)))`. -/
theorem parahoric_bigCellChart_injective (k : Type u) [Field k]
    {t : TauCeti.DynkinType} {ht : t.Valid} (D : t.ChevalleyDatum ht) :
    ∃ (G₀ : Subgroup (D.points (LaurentSeries k)))
      (T : TauCeti.TitsSystem G₀)
      (e : T.simple ≃ Option (Fin t.rank)),
      G₀.Normal ∧
      ∀ (J : Set (Option (Fin t.rank))), J ≠ Set.univ →
        ∃ Uopp : Subgroup (D.points (LaurentSeries k)),
          ∀ g₀ : D.points (LaurentSeries k),
            Function.Injective (bigCellChart Uopp (T.ambientParabolic (e ⁻¹' J)) g₀) := by
  obtain ⟨G₀, hG₀, T, e, _, _, _, _, _, hfac⟩ := bruhatTits_parahoricGroupScheme k D
  refine ⟨G₀, T, e, hG₀, fun J hJ ↦ ?_⟩
  obtain ⟨_, _, _, Uopp, _, _, _, _, _, _, hUP⟩ := hfac J hJ
  exact ⟨Uopp, fun g₀ ↦ bigCellChart_injective hUP g₀⟩

private theorem oppProUnip_nontrivial_of_negRoot {k : Type u} [Field k]
    {t : TauCeti.DynkinType} {ht : t.Valid} {D : t.ChevalleyDatum ht}
    {x : Fin t.rank → ℚ} {Uopp : Subgroup (D.points (LaurentSeries k))}
    (hneg : ∀ (γ : Fin t.numRoots) (m : ℤ) (c : k),
      chevalleyRootEval t ht γ x + m < 0 → chevalleyAffineRootElem D k γ m c ∈ Uopp) :
    Nontrivial Uopp := by
  let i₀ : Fin t.rank := ⟨0, TauCeti.DynkinType.rank_pos ht⟩
  let γ : Fin t.numRoots := t.simpleIndex ht i₀
  let m₀ : ℤ := max (Int.ceil (chevalleyRootEval t ht γ x)) 0
  have hlt : chevalleyRootEval t ht γ x + ((2 * (-(m₀ + 1)) : ℤ) : ℚ) < 0 := by
    have h1 : chevalleyRootEval t ht γ x ≤ (m₀ : ℚ) :=
      (Int.le_ceil _).trans (by exact_mod_cast le_max_left _ 0)
    have h2 : (0 : ℚ) ≤ (m₀ : ℚ) := by exact_mod_cast le_max_right _ 0
    push_cast; linarith
  exact ⟨⟨⟨_, hneg γ (2 * (-(m₀ + 1))) 1 hlt⟩, 1, fun h ↦
    chevalleyAffineRootElem_simpleIndex_two_mul_ne_one D k i₀ (-(m₀ + 1))
      (congrArg Subtype.val h)⟩⟩

/-- **Nontriviality of opposite pro-unipotent subgroups**: for every proper facet `J ≠ univ`, the
transverse opposite pro-unipotent subgroup `Uopp` contains nontrivial negative affine simple-root
elements and hence is `Nontrivial` while intersecting `P_J` trivially. -/
theorem parahoric_oppProUnip_nontrivial (k : Type u) [Field k]
    {t : TauCeti.DynkinType} {ht : t.Valid} (D : t.ChevalleyDatum ht) :
    ∃ (G₀ : Subgroup (D.points (LaurentSeries k)))
      (T : TauCeti.TitsSystem G₀)
      (e : T.simple ≃ Option (Fin t.rank)),
      G₀.Normal ∧
      ∀ (J : Set (Option (Fin t.rank))), J ≠ Set.univ →
        ∃ Uopp : Subgroup (D.points (LaurentSeries k)),
          Nontrivial Uopp ∧ Uopp ⊓ T.ambientParabolic (e ⁻¹' J) = ⊥ := by
  obtain ⟨G₀, hG₀, T, e, _, _, _, _, _, hfac⟩ := bruhatTits_parahoricGroupScheme k D
  refine ⟨G₀, T, e, hG₀, fun J hJ ↦ ?_⟩
  obtain ⟨_, _, _, Uopp, _, _, _, _, _, hneg, hUP⟩ := hfac J hJ
  exact ⟨Uopp, oppProUnip_nontrivial_of_negRoot hneg, hUP⟩

private theorem localProductTriv_of_titsSystem {G : Type u} [Group G] {ι : Type*}
    {α : Type*} {γ : α → Type*} {β : Type*}
    {Q₁ Q₂ Q₃ Q₄ : ∀ (G₀ : Subgroup G) (_ : G₀.Normal) (T : TauCeti.TitsSystem G₀),
      (T.simple ≃ ι) → Subgroup G → Prop}
    {R₁ R₂ R₃ R₄ R₅ R₆ : ∀ (G₀ : Subgroup G) (T : TauCeti.TitsSystem G₀),
      (T.simple ≃ ι) → Set ι → (p : α) → γ p → β → Subgroup G → Prop}
    (h : ∃ (G₀ : Subgroup G) (hG₀ : G₀.Normal) (T : TauCeti.TitsSystem G₀) (e : T.simple ≃ ι)
      (Ω : Subgroup G),
      Q₁ G₀ hG₀ T e Ω ∧ Q₂ G₀ hG₀ T e Ω ∧ Q₃ G₀ hG₀ T e Ω ∧ Q₄ G₀ hG₀ T e Ω ∧
      ∀ (J : Set ι), J ≠ Set.univ →
        ∃ (p : α) (eK : γ p) (x : β) (Uopp : Subgroup G),
          R₁ G₀ T e J p eK x Uopp ∧ R₂ G₀ T e J p eK x Uopp ∧ R₃ G₀ T e J p eK x Uopp ∧
          R₄ G₀ T e J p eK x Uopp ∧ R₅ G₀ T e J p eK x Uopp ∧ R₆ G₀ T e J p eK x Uopp ∧
          Uopp ⊓ T.ambientParabolic (e ⁻¹' J) = ⊥) :
    ∃ (G₀ : Subgroup G) (T : TauCeti.TitsSystem G₀) (e : T.simple ≃ ι),
      G₀.Normal ∧ ∀ (J : Set ι), J ≠ Set.univ →
        ∃ Uopp : Subgroup G, ∀ g₀ : G, Nonempty
          (Uopp × (T.ambientParabolic (e ⁻¹' J) ⧸
            (T.ambientParabolic ∅).subgroupOf (T.ambientParabolic (e ⁻¹' J))) ≃
          {x : G ⧸ T.ambientParabolic ∅ //
            flagFiberProj (T.ambientParabolic_monotone (Set.empty_subset (e ⁻¹' J))) x ∈
              bigCellChartRange Uopp (T.ambientParabolic (e ⁻¹' J)) g₀}) := by
  obtain ⟨G₀, hG₀, T, e, _, _, _, _, _, hfac⟩ := h
  refine ⟨G₀, T, e, hG₀, fun J hJ ↦ ?_⟩
  obtain ⟨_, _, _, Uopp, _, _, _, _, _, _, hUP⟩ := hfac J hJ
  exact ⟨Uopp, fun g₀ ↦
    ⟨localProductTriv (T.ambientParabolic_monotone (Set.empty_subset (e ⁻¹' J))) hUP g₀⟩⟩

/-- **Local product trivialization of the Iwahori-to-parahoric flag fibration**: for every proper
facet `J ≠ univ` and `g₀ ∈ G(k((t)))`, the fiber over `bigCellChartRange Uopp P_J g₀` under
`G(k((t))) / I → G(k((t))) / P_J` trivializes canonically as `Uopp × (P_J / (I ∩ P_J))`. -/
theorem parahoric_localProductTriv (k : Type u) [Field k]
    {t : TauCeti.DynkinType} {ht : t.Valid} (D : t.ChevalleyDatum ht) :
    ∃ (G₀ : Subgroup (D.points (LaurentSeries k)))
      (T : TauCeti.TitsSystem G₀)
      (e : T.simple ≃ Option (Fin t.rank)),
      G₀.Normal ∧
      ∀ (J : Set (Option (Fin t.rank))), J ≠ Set.univ →
        ∃ Uopp : Subgroup (D.points (LaurentSeries k)),
          ∀ g₀ : D.points (LaurentSeries k),
            Nonempty
              (Uopp ×
                (T.ambientParabolic (e ⁻¹' J) ⧸
                  (T.ambientParabolic ∅).subgroupOf (T.ambientParabolic (e ⁻¹' J))) ≃
                {x : D.points (LaurentSeries k) ⧸ T.ambientParabolic ∅ //
                  flagFiberProj (T.ambientParabolic_monotone (Set.empty_subset (e ⁻¹' J))) x ∈
                    bigCellChartRange Uopp (T.ambientParabolic (e ⁻¹' J)) g₀}) :=
  localProductTriv_of_titsSystem (bruhatTits_parahoricGroupScheme k D)

private theorem extendedRelativePosition_of_titsSystem {G : Type u} [Group G] {ι : Type*}
    {Q₁ Q₂ : ∀ (G₀ : Subgroup G) (_ : G₀.Normal) (T : TauCeti.TitsSystem G₀),
      (T.simple ≃ ι) → Subgroup G → Prop}
    (h : ∃ (G₀ : Subgroup G) (hG₀ : G₀.Normal) (T : TauCeti.TitsSystem G₀) (e : T.simple ≃ ι)
      (Ω : Subgroup G), Q₁ G₀ hG₀ T e Ω ∧ G₀ ⊔ Ω = ⊤ ∧ Q₂ G₀ hG₀ T e Ω) :
    ∃ (G₀ : Subgroup G) (hG₀ : G₀.Normal) (T : TauCeti.TitsSystem G₀)
      (e : T.simple ≃ ι) (Ω : Subgroup G),
      let _ : G₀.Normal := hG₀
      Nonempty (Ω ⧸ G₀.subgroupOf Ω ≃* G ⧸ G₀) ∧
      ∀ (I J : Set ι) (ω : G), ω ∈ Ω →
        ω ∈ Subgroup.normalizer (T.ambientParabolic (e ⁻¹' J) : Set G) →
        ∀ (x₁ : G ⧸ T.ambientParabolic (e ⁻¹' I)) (x₂ : G ⧸ T.ambientParabolic (e ⁻¹' J)),
          (T.kottwitzProj (e ⁻¹' I) x₁)⁻¹ * T.kottwitzProj (e ⁻¹' J) x₂ = (ω : G ⧸ G₀) →
          ∃! c : DoubleCoset.Quotient
              (Subgroup.closure (Subtype.val '' (e ⁻¹' I)) : Set T.WeylGroup)
              (Subgroup.closure (Subtype.val '' (e ⁻¹' J))),
            ∀ (w : T.WeylGroup) (g₀ : G₀), g₀ ∈ T.bruhatCell w →
              DoubleCoset.mk (Subgroup.closure (Subtype.val '' (e ⁻¹' I)))
                (Subgroup.closure (Subtype.val '' (e ⁻¹' J))) w = c →
              InRelativePosition (T.ambientParabolic (e ⁻¹' I)) (T.ambientParabolic (e ⁻¹' J))
                ((g₀ : G) * ω) x₁ x₂ := by
  obtain ⟨G₀, hG₀, T, e, Ω, _, hG₀Ω, _⟩ := h
  let _ : G₀.Normal := hG₀
  exact ⟨G₀, hG₀, T, e, Ω, ⟨TauCeti.TitsSystem.kottwitzComponentMulEquiv hG₀Ω⟩, fun I J _ _ hω _ _ ↦
    existsUnique_extendedWeylDoubleCoset_inRelativePosition T (e ⁻¹' I) (e ⁻¹' J) hω⟩

/-- **Extended Kottwitz relative-position classification on parahoric flag cosets**: for facets
`I, J` and `ω ∈ Ω` normalizing `P_J`, pairs `(x₁, x₂)` in the `ω`-Kottwitz component are
classified by a unique double coset in `W_I \ W_0 / W_J`, and `Ω / (Ω ∩ G₀) ≃* G / G₀`. -/
theorem parahoric_existsUnique_extendedRelativePosition (k : Type u) [Field k]
    {t : TauCeti.DynkinType} {ht : t.Valid} (D : t.ChevalleyDatum ht) :
    ∃ (G₀ : Subgroup (D.points (LaurentSeries k)))
      (hG₀ : G₀.Normal)
      (T : TauCeti.TitsSystem G₀)
      (e : T.simple ≃ Option (Fin t.rank))
      (Ω : Subgroup (D.points (LaurentSeries k))),
      let _ : G₀.Normal := hG₀
      Nonempty (Ω ⧸ G₀.subgroupOf Ω ≃* D.points (LaurentSeries k) ⧸ G₀) ∧
      ∀ (I J : Set (Option (Fin t.rank))) (ω : D.points (LaurentSeries k)),
        ω ∈ Ω →
        ω ∈ Subgroup.normalizer
          (T.ambientParabolic (e ⁻¹' J) : Set (D.points (LaurentSeries k))) →
        ∀ (x₁ : D.points (LaurentSeries k) ⧸ T.ambientParabolic (e ⁻¹' I))
          (x₂ : D.points (LaurentSeries k) ⧸ T.ambientParabolic (e ⁻¹' J)),
          (T.kottwitzProj (e ⁻¹' I) x₁)⁻¹ * T.kottwitzProj (e ⁻¹' J) x₂ =
            (ω : D.points (LaurentSeries k) ⧸ G₀) →
          ∃! c : DoubleCoset.Quotient
              (Subgroup.closure (Subtype.val '' (e ⁻¹' I)) : Set T.WeylGroup)
              (Subgroup.closure (Subtype.val '' (e ⁻¹' J))),
            ∀ (w : T.WeylGroup) (g₀ : G₀), g₀ ∈ T.bruhatCell w →
              DoubleCoset.mk (Subgroup.closure (Subtype.val '' (e ⁻¹' I)))
                (Subgroup.closure (Subtype.val '' (e ⁻¹' J))) w = c →
              InRelativePosition (T.ambientParabolic (e ⁻¹' I)) (T.ambientParabolic (e ⁻¹' J))
                ((g₀ : D.points (LaurentSeries k)) * ω) x₁ x₂ :=
  extendedRelativePosition_of_titsSystem (bruhatTits_parahoricGroupScheme k D)

/-- **Existence of the smooth Iwahori group scheme** (`J = ∅` specialization): over `k[[t]]`,
there exists a smooth affine Iwahori group scheme `Isch` with geometrically connected special fiber
over `k`, explicit generic-fiber isomorphism `eK` identifying `Isch(k[[t]])` with
`T.ambientParabolic ∅`, Moy–Prasad diagonal integrality on `T.ambientParabolic ∅`, and a
nontrivial opposite pro-unipotent `Uopp` with injective translated big-cell charts. -/
theorem bruhatTits_iwahoriGroupScheme_exists (k : Type u) [Field k]
    {t : TauCeti.DynkinType} {ht : t.Valid} (D : t.ChevalleyDatum ht) :
    ∃ (G₀ : Subgroup (D.points (LaurentSeries k)))
      (T : TauCeti.TitsSystem G₀)
      (Isch : TauCeti.AffineGroupSchemeCat (CommRingCat.of (PowerSeries k)))
      (eK : TauCeti.AffineGroupSchemeCat.baseChange
        (CommRingCat.ofHom (powerSeriesToLaurentRingHom k)) Isch ≅
          chevalleyGroupSchemeOver D (LaurentSeries k))
      (Uopp : Subgroup (D.points (LaurentSeries k))),
      G₀.Normal ∧
      TauCeti.smoothAffineGroupSchemeProperty (CommRingCat.of (PowerSeries k)) Isch ∧
      TauCeti.geometricallyConnectedAffineGroupSchemeProperty (CommRingCat.of k)
        (TauCeti.AffineGroupSchemeCat.baseChange
          (CommRingCat.ofHom (powerSeriesConstRingHom k)) Isch) ∧
      (parahoricIntegralPointsHom D k eK).range = T.ambientParabolic ∅ ∧
      (∀ g ∈ T.ambientParabolic ∅, ∀ i : Fin D.dim,
        ((g : Matrix.GeneralLinearGroup (Fin D.dim) (LaurentSeries k)) :
            Matrix (Fin D.dim) (Fin D.dim) (LaurentSeries k)) i i ∈
          HahnSeries.nonnegSubring ℤ k ∧
        ((↑(g⁻¹ : D.points (LaurentSeries k)) :
            Matrix.GeneralLinearGroup (Fin D.dim) (LaurentSeries k)) :
            Matrix (Fin D.dim) (Fin D.dim) (LaurentSeries k)) i i ∈
          HahnSeries.nonnegSubring ℤ k) ∧
      Nontrivial Uopp ∧
      ∀ g₀ : D.points (LaurentSeries k),
        Function.Injective (bigCellChart Uopp (T.ambientParabolic ∅) g₀) := by
  obtain ⟨G₀, hG₀, T, e, _, _, _, _, _, hfac⟩ := bruhatTits_parahoricGroupScheme k D
  have hempty : (∅ : Set (Option (Fin t.rank))) ≠ Set.univ := fun h ↦ by
    have : (none : Option (Fin t.rank)) ∈ (∅ : Set _) := h ▸ Set.mem_univ none
    exact this
  obtain ⟨Isch, eK, x, Uopp, hsm, hconn, hrng, hMP, _, hneg, hUP⟩ := hfac ∅ hempty
  rw [Set.preimage_empty] at hrng hMP hUP
  refine ⟨G₀, T, Isch, eK, Uopp, hG₀, hsm, hconn, hrng, fun g hg i ↦ ?_,
    oppProUnip_nontrivial_of_negRoot hneg, fun g₀ ↦ bigCellChart_injective hUP g₀⟩
  have hgMP : (g : Matrix.GeneralLinearGroup (Fin D.dim) (LaurentSeries k)) ∈
      moyPrasadAutSubgroup k (chevalleyWeightEval D x) :=
    hMP (Subgroup.mem_map_of_mem (D.points (LaurentSeries k)).subtype hg)
  simpa using diag_mem_nonnegSubring_of_mem_moyPrasadAutSubgroup hgMP i

/-- **Simply connected affine Bruhat–Tits Tits system**: for `t.scChevalleyDatum ht`, the Kottwitz
component isomorphism forces `G₀ = ⊤`, yielding a full affine Tits system on
`t.chevalleyGroup ht (LaurentSeries k)` with simple reflections indexed by `Option (Fin t.rank)`
and unique Weyl double-coset relative position. -/
theorem bruhatTits_simplyConnected_titsSystem_exists (k : Type u) [Field k]
    (t : TauCeti.DynkinType) (ht : t.Valid) :
    ∃ (T : TauCeti.TitsSystem (t.chevalleyGroup ht (LaurentSeries k))),
      Nonempty (T.simple ≃ Option (Fin t.rank)) ∧
      ∀ (I J : Set T.simple)
        (x₁ : t.chevalleyGroup ht (LaurentSeries k) ⧸ T.standardParabolic I)
        (x₂ : t.chevalleyGroup ht (LaurentSeries k) ⧸ T.standardParabolic J),
        ∃! c : DoubleCoset.Quotient
            (Subgroup.closure (Subtype.val '' I) : Set T.WeylGroup)
            (Subgroup.closure (Subtype.val '' J)),
          ∀ (w : T.WeylGroup) (g : t.chevalleyGroup ht (LaurentSeries k)),
            g ∈ T.bruhatCell w →
            DoubleCoset.mk (Subgroup.closure (Subtype.val '' I))
              (Subgroup.closure (Subtype.val '' J)) w = c →
            InRelativePosition (T.standardParabolic I) (T.standardParabolic J) g x₁ x₂ := by
  obtain ⟨G₀, hG₀, T₀, e₀, _, _, _, _, ⟨eKot⟩, _⟩ :=
    bruhatTits_parahoricGroupScheme k (t.scChevalleyDatum ht)
  let _ : G₀.Normal := hG₀
  have hG₀top : G₀ = ⊤ := by
    rw [eq_top_iff]
    intro g _
    have hsub : Subsingleton ((Fin t.rank → ℤ) ⧸ (t.scChevalleyDatum ht).weightLattice) := by
      rw [t.scChevalleyDatum_weightLattice ht]
      infer_instance
    have hq : (g : (t.scChevalleyDatum ht).points (LaurentSeries k) ⧸ G₀) = 1 :=
      eKot.injective (Subsingleton.elim _ _)
    exact (QuotientGroup.eq_one_iff g).mp hq
  let eG : t.chevalleyGroup ht (LaurentSeries k) ≃* G₀ :=
    Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr hG₀top.symm)
  have hf : ∀ g : G₀, ∃ x : t.chevalleyGroup ht (LaurentSeries k),
      ∃ u ∈ T₀.subgroupB ⊓ T₀.subgroupN, eG.toMonoidHom x * u = g := fun g ↦
    ⟨eG.symm g, 1, ⟨one_mem _, one_mem _⟩, by simp⟩
  let T : TauCeti.TitsSystem (t.chevalleyGroup ht (LaurentSeries k)) :=
    T₀.comap eG.toMonoidHom hf
  let eW : T.WeylGroup ≃* T₀.WeylGroup := T₀.comapWeylGroupMulEquiv eG.toMonoidHom hf
  have hsimple : T.simple = eW ⁻¹' T₀.simple := T₀.comap_simple eG.toMonoidHom hf
  let eSimple : T.simple ≃ T₀.simple :=
    { toFun := fun s ↦ ⟨eW s.1, Set.mem_preimage.mp (hsimple ▸ s.2)⟩
      invFun := fun s ↦ ⟨eW.symm s.1, by rw [hsimple]; simp [s.2]⟩
      left_inv := fun s ↦ Subtype.ext (eW.symm_apply_apply s.1)
      right_inv := fun s ↦ Subtype.ext (eW.apply_symm_apply s.1) }
  exact ⟨T, ⟨eSimple.trans e₀⟩,
    fun I J x₁ x₂ ↦ existsUnique_weylDoubleCoset_inRelativePosition T I J x₁ x₂⟩

end Corollaries

/-! ### 4. Base-Case (under standard Lean axioms) Witnesses and Sharpness Counterexamples -/

section GLBaseCase

open PaperLib.AlgebraicGeometry.Shtuka

private theorem entry_mem_nonnegSubring_of_mem_arcGL {m : Type*} [DecidableEq m] [Fintype m]
    {k : Type u} [CommRing k] {g : LoopGL m k} (hg : g ∈ arcGL m k) (i j : m) :
    (g : Matrix m m (LaurentSeries k)) i j ∈ HahnSeries.nonnegSubring ℤ k := by
  obtain ⟨g₀, rfl⟩ := mem_arcGL_iff.mp hg
  simpa [Matrix.GeneralLinearGroup.map_apply, powerSeriesToLaurentRingHom_def] using
    powerSeriesToLaurentRingHom_mem_nonnegSubring k (g₀ i j)

private theorem mulVec_mem_moyPrasadLattice_zero_of_mem_arcGL {m : Type*} [DecidableEq m]
    [Fintype m] {k : Type u} [CommRing k] {g : LoopGL m k} (hg : g ∈ arcGL m k)
    (r : ℚ) {v : m → LaurentSeries k} (hv : v ∈ moyPrasadLattice k (0 : m → ℚ) r) :
    (g : Matrix m m (LaurentSeries k)).mulVec v ∈ moyPrasadLattice k (0 : m → ℚ) r := by
  intro i; rw [Matrix.mulVec, dotProduct, Finset.mul_sum]; refine sum_mem fun j _ ↦ ?_
  have h := mul_mem (entry_mem_nonnegSubring_of_mem_arcGL hg i j) (hv j)
  rwa [show (g : Matrix m m (LaurentSeries k)) i j *
      (HahnSeries.single (-moyPrasadExp (0 : m → ℚ) r j) (1 : k) * v j) =
      HahnSeries.single (-moyPrasadExp (0 : m → ℚ) r i) (1 : k) *
      ((g : Matrix m m (LaurentSeries k)) i j * v j) by
        simp only [moyPrasadExp_zero_wt]; ring] at h

/-- **Base case 1 (Hyperspecial `GL_m(k[[t]])`, under standard Lean axioms)**: the arc subgroup
`arcGL m k` lies
inside `moyPrasadAutSubgroup k 0` at the origin weight profile `0 : m → ℚ`. -/
theorem arcGL_le_moyPrasadAutSubgroup (m : Type*) [DecidableEq m] [Fintype m]
    (k : Type u) [CommRing k] :
    arcGL m k ≤ moyPrasadAutSubgroup k (0 : m → ℚ) := fun _ hg ↦
  ⟨fun r _ hv ↦ mulVec_mem_moyPrasadLattice_zero_of_mem_arcGL hg r hv,
    fun r _ hv ↦ mulVec_mem_moyPrasadLattice_zero_of_mem_arcGL ((arcGL m k).inv_mem hg) r hv⟩

/-- **Base case 1 (Standard Iwahori in `GL_m(k((t)))`, under standard Lean axioms)**:
`iwahoriSubgroup m k` lies
inside `moyPrasadAutSubgroup k 0`. -/
theorem iwahoriSubgroup_le_moyPrasadAutSubgroup (m : Type*) [Fintype m] [LinearOrder m]
    (k : Type u) [CommRing k] :
    iwahoriSubgroup m k ≤ moyPrasadAutSubgroup k (0 : m → ℚ) :=
  (iwahoriSubgroup_le_arcGL m k).trans (arcGL_le_moyPrasadAutSubgroup m k)

/-- Diagonal entries of `g ∈ arcGL m k` and `g⁻¹` lie in `HahnSeries.nonnegSubring ℤ k`. -/
theorem diag_mem_nonnegSubring_of_mem_arcGL {m : Type*} [DecidableEq m] [Fintype m]
    {k : Type u} [CommRing k] {g : LoopGL m k} (hg : g ∈ arcGL m k) (i : m) :
    (g : Matrix m m (LaurentSeries k)) i i ∈ HahnSeries.nonnegSubring ℤ k ∧
      (↑g⁻¹ : Matrix m m (LaurentSeries k)) i i ∈ HahnSeries.nonnegSubring ℤ k :=
  diag_mem_nonnegSubring_of_mem_moyPrasadAutSubgroup (arcGL_le_moyPrasadAutSubgroup m k hg) i
/-- Diagonal entries of `g ∈ iwahoriSubgroup m k` and `g⁻¹` are nonnegative Laurent series. -/
theorem diag_mem_nonnegSubring_of_mem_iwahoriSubgroup {m : Type*} [Fintype m] [LinearOrder m]
    {k : Type u} [CommRing k] {g : LoopGL m k} (hg : g ∈ iwahoriSubgroup m k) (i : m) :
    (g : Matrix m m (LaurentSeries k)) i i ∈ HahnSeries.nonnegSubring ℤ k ∧
      (↑g⁻¹ : Matrix m m (LaurentSeries k)) i i ∈ HahnSeries.nonnegSubring ℤ k :=
  diag_mem_nonnegSubring_of_mem_moyPrasadAutSubgroup
    (iwahoriSubgroup_le_moyPrasadAutSubgroup m k hg) i

end GLBaseCase

section SL2BaseCase

open Matrix (GeneralLinearGroup SpecialLinearGroup)

/-- The explicit rank-one **standard Iwahori subgroup** of `SL₂(k((t)))`: matrices with entries in
`HahnSeries.nonnegSubring ℤ k` whose `(1, 0)`-entry has vanishing constant coefficient. -/
noncomputable def sl2Iwahori (k : Type u) [CommRing k] :
    Subgroup (SpecialLinearGroup (Fin 2) (LaurentSeries k)) where
  carrier := {g | (∀ i j : Fin 2, (g : Matrix (Fin 2) (Fin 2) (LaurentSeries k)) i j ∈
      HahnSeries.nonnegSubring ℤ k) ∧
    ((g : Matrix (Fin 2) (Fin 2) (LaurentSeries k)) 1 0).coeff 0 = 0}
  one_mem' := ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [one_mem, zero_mem], by simp⟩
  mul_mem' {g h} hg hh := ⟨fun i j ↦ by
      simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      exact add_mem (mul_mem (hg.1 i 0) (hh.1 0 j)) (mul_mem (hg.1 i 1) (hh.1 1 j)),
    by simp [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        HahnSeries.coeff_zero_mul_of_nonneg (hg.1 1 0) (hh.1 0 0),
        HahnSeries.coeff_zero_mul_of_nonneg (hg.1 1 1) (hh.1 1 0), hg.2, hh.2]⟩
  inv_mem' {g} hg := ⟨fun i j ↦ by
      rw [SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
      fin_cases i <;> fin_cases j <;> simp [hg.1],
    by rw [SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]; simp [hg.2]⟩
/-- Carrier formula for `sl2Iwahori k`. -/
theorem sl2Iwahori_def (k : Type u) [CommRing k] :
    (sl2Iwahori k : Set (SpecialLinearGroup (Fin 2) (LaurentSeries k))) =
      {g : SpecialLinearGroup (Fin 2) (LaurentSeries k) |
        (∀ i j : Fin 2, (g : Matrix (Fin 2) (Fin 2) (LaurentSeries k)) i j ∈
            HahnSeries.nonnegSubring ℤ k) ∧
          ((g : Matrix (Fin 2) (Fin 2) (LaurentSeries k)) 1 0).coeff 0 = 0} := by rfl
/-- Membership criterion for the rank-one standard Iwahori subgroup `sl2Iwahori k`. -/
@[grind =] theorem mem_sl2Iwahori_iff {k : Type u} [CommRing k]
    {g : SpecialLinearGroup (Fin 2) (LaurentSeries k)} :
    g ∈ sl2Iwahori k ↔
      (∀ i j : Fin 2, (g : Matrix (Fin 2) (Fin 2) (LaurentSeries k)) i j ∈
          HahnSeries.nonnegSubring ℤ k) ∧
        ((g : Matrix (Fin 2) (Fin 2) (LaurentSeries k)) 1 0).coeff 0 = 0 := by rfl
/-- For `g ∈ sl2Iwahori k`, the lower-left entry lies in `HahnSeries.posOrderIdeal ℤ k`. -/
theorem mem_posOrderIdeal_of_mem_sl2Iwahori {k : Type u} [CommRing k]
    {g : SpecialLinearGroup (Fin 2) (LaurentSeries k)} (hg : g ∈ sl2Iwahori k) :
    (⟨(g : Matrix (Fin 2) (Fin 2) (LaurentSeries k)) 1 0, (mem_sl2Iwahori_iff.mp hg).1 1 0⟩ :
        HahnSeries.nonnegSubring ℤ k) ∈ HahnSeries.posOrderIdeal ℤ k := (mem_sl2Iwahori_iff.mp hg).2
/-- Positive affine root elements `sl2AffineRootPos m c` with `0 ≤ m` lie in `sl2Iwahori k`. -/
theorem sl2AffineRootPos_mem_sl2Iwahori {k : Type u} [CommRing k] {m : ℤ} (hm : 0 ≤ m) (c : k) :
    sl2AffineRootPos m c ∈ sl2Iwahori k :=
  ⟨fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [sl2AffineRootPos_def, one_mem, zero_mem,
      HahnSeries.single_mem_nonnegSubring hm], by simp [sl2AffineRootPos_def]⟩
/-- Negative affine root elements `sl2AffineRootNeg m c` with `0 < m` lie in `sl2Iwahori k`. -/
theorem sl2AffineRootNeg_mem_sl2Iwahori {k : Type u} [CommRing k] {m : ℤ} (hm : 0 < m) (c : k) :
    sl2AffineRootNeg m c ∈ sl2Iwahori k :=
  ⟨fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [sl2AffineRootNeg_def, one_mem, zero_mem,
      HahnSeries.single_mem_nonnegSubring hm.le],
    by simp [sl2AffineRootNeg_def, HahnSeries.coeff_single_of_ne hm.ne]⟩

/-- Explicit rank-one **opposite pro-unipotent subgroup** of `SL₂(k((t)))`: lower-unitriangular
matrices `sl2RootNeg x` with strictly negative support (`∀ n ≥ 0, x.coeff n = 0`). -/
noncomputable def sl2OppProUnip (k : Type u) [CommRing k] :
    Subgroup (SpecialLinearGroup (Fin 2) (LaurentSeries k)) where
  carrier :=
    {g : SpecialLinearGroup (Fin 2) (LaurentSeries k) |
      ∃ x : LaurentSeries k, (∀ n : ℤ, 0 ≤ n → x.coeff n = 0) ∧ g = sl2RootNeg x}
  one_mem' := ⟨0, fun _ _ ↦ by simp, (sl2RootNeg_zero).symm⟩
  mul_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, fun n hn ↦ by simp [hx n hn, hy n hn], sl2RootNeg_mul x y⟩
  inv_mem' := by
    rintro _ ⟨x, hx, rfl⟩; exact ⟨-x, fun n hn ↦ by simp [hx n hn], sl2RootNeg_inv x⟩
/-- Carrier formula for `sl2OppProUnip k`. -/
theorem sl2OppProUnip_def (k : Type u) [CommRing k] :
    (sl2OppProUnip k : Set (SpecialLinearGroup (Fin 2) (LaurentSeries k))) =
      {g : SpecialLinearGroup (Fin 2) (LaurentSeries k) |
        ∃ x : LaurentSeries k,
          (∀ n : ℤ, 0 ≤ n → x.coeff n = 0) ∧ g = sl2RootNeg x} := by rfl
/-- Membership criterion for the rank-one opposite pro-unipotent subgroup `sl2OppProUnip k`. -/
@[grind =] theorem mem_sl2OppProUnip_iff {k : Type u} [CommRing k]
    {g : SpecialLinearGroup (Fin 2) (LaurentSeries k)} :
    g ∈ sl2OppProUnip k ↔
      ∃ x : LaurentSeries k,
        (∀ n : ℤ, 0 ≤ n → x.coeff n = 0) ∧ g = sl2RootNeg x := by rfl
/-- Negative affine root elements `sl2AffineRootNeg m c` with `m < 0` lie in `sl2OppProUnip k`. -/
theorem sl2AffineRootNeg_mem_sl2OppProUnip {k : Type u} [CommRing k] {m : ℤ}
    (hm : m < 0) (c : k) :
    sl2AffineRootNeg m c ∈ sl2OppProUnip k :=
  ⟨HahnSeries.single m c, fun n hn ↦ HahnSeries.coeff_single_of_ne (by omega), rfl⟩

/-- **Base case 2 (Opposite pro-unipotent transversality in `SL₂(k((t)))`, in Lean with standard
axioms)**:
`sl2OppProUnip k ⊓ sl2Iwahori k = ⊥` over any commutative ring `k`. -/
theorem sl2OppProUnip_inf_sl2Iwahori_eq_bot (k : Type u) [CommRing k] :
    sl2OppProUnip k ⊓ sl2Iwahori k = ⊥ := by
  rw [eq_bot_iff]; rintro g ⟨hU, hIw⟩
  obtain ⟨x, hxneg, rfl⟩ := mem_sl2OppProUnip_iff.mp hU; rw [Subgroup.mem_bot]
  have hxpos : ∀ n : ℤ, n < 0 → x.coeff n = 0 :=
    HahnSeries.mem_nonnegSubring_iff_coeff_eq_zero.mp
      (by simpa using (mem_sl2Iwahori_iff.mp hIw).1 1 0)
  have hx0 : x = 0 := by ext n; by_cases hn : 0 ≤ n; exacts [hxneg n hn, hxpos n (lt_of_not_ge hn)]
  rw [hx0, sl2RootNeg_zero]

/-- **Base case 2 (Injective rank-one affine big-cell chart, under standard Lean axioms)**:
`bigCellChart (sl2OppProUnip k) (sl2Iwahori k) g₀` is injective for every `g₀`. -/
theorem bigCellChart_sl2Iwahori_injective (k : Type u) [CommRing k]
    (g₀ : SpecialLinearGroup (Fin 2) (LaurentSeries k)) :
    Function.Injective (bigCellChart (sl2OppProUnip k) (sl2Iwahori k) g₀) :=
  bigCellChart_injective (sl2OppProUnip_inf_sl2Iwahori_eq_bot k) g₀

private theorem single_neg_one_mul_mem_nonnegSubring {k : Type u} [CommRing k]
    {x : LaurentSeries k} (hx : x ∈ HahnSeries.nonnegSubring ℤ k) (hx0 : x.coeff 0 = 0) :
    HahnSeries.single (-1 : ℤ) (1 : k) * x ∈ HahnSeries.nonnegSubring ℤ k := by
  rw [HahnSeries.mem_nonnegSubring_iff_coeff_eq_zero] at hx ⊢; intro n hn
  rw [HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add]
  rcases lt_or_eq_of_le (show n + 1 ≤ 0 by omega) with hlt | heq
  · exact hx (n + 1) hlt
  · rw [heq]; exact hx0

private theorem single_shift_mul_mem {k : Type u} [CommRing k] {a b d : ℤ} {x v : LaurentSeries k}
    (hd : 0 ≤ b - a - d) (hx : HahnSeries.single d (1 : k) * x ∈ HahnSeries.nonnegSubring ℤ k)
    (hv : HahnSeries.single (-b) (1 : k) * v ∈ HahnSeries.nonnegSubring ℤ k) :
    HahnSeries.single (-a) (1 : k) * (x * v) ∈ HahnSeries.nonnegSubring ℤ k := by
  rw [show HahnSeries.single (-a) (1 : k) * (x * v) =
      (HahnSeries.single (b - a - d) (1 : k) * (HahnSeries.single d (1 : k) * x)) *
      (HahnSeries.single (-b) (1 : k) * v) by
    calc HahnSeries.single (-a) (1 : k) * (x * v)
        = (HahnSeries.single (b - a - d) (1 : k) * HahnSeries.single d (1 : k) *
            HahnSeries.single (-b) (1 : k)) * (x * v) := by
          rw [HahnSeries.single_mul_single, HahnSeries.single_mul_single, one_mul, one_mul,
            show b - a - d + d + -b = -a by omega]
      _ = _ := by ring]
  exact mul_mem (mul_mem (HahnSeries.single_mem_nonnegSubring hd 1) hx) hv

private theorem mulVec_mem_moyPrasadLattice_half_of_mem_sl2Iwahori {k : Type u} [CommRing k]
    {g : SpecialLinearGroup (Fin 2) (LaurentSeries k)} (hg : g ∈ sl2Iwahori k) (r : ℚ)
    {v : Fin 2 → LaurentSeries k} (hv : v ∈ moyPrasadLattice k ![(1 : ℚ) / 2, 0] r) :
    ((SpecialLinearGroup.toGL g : Matrix (Fin 2) (Fin 2) (LaurentSeries k)).mulVec v) ∈
      moyPrasadLattice k ![(1 : ℚ) / 2, 0] r := by
  obtain ⟨hg_int, hg10⟩ := mem_sl2Iwahori_iff.mp hg
  have ha_le : moyPrasadExp ![(1 : ℚ) / 2, 0] r 0 ≤ moyPrasadExp ![(1 : ℚ) / 2, 0] r 1 :=
    Int.ceil_mono (by change r - (1 : ℚ) / 2 ≤ r - 0; linarith)
  have ha_succ :
      moyPrasadExp ![(1 : ℚ) / 2, 0] r 1 ≤ moyPrasadExp ![(1 : ℚ) / 2, 0] r 0 + 1 := by
    rw [show moyPrasadExp ![(1 : ℚ) / 2, 0] r 0 + 1 =
        Int.ceil ((r - (1 : ℚ) / 2) + (1 : ℤ)) from (Int.ceil_add_intCast _ 1).symm]
    exact Int.ceil_mono (by change r - 0 ≤ (r - (1 : ℚ) / 2) + (1 : ℤ); push_cast; linarith)
  intro i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_add]; fin_cases i
  · dsimp only [Fin.zero_eta, Fin.isValue]
    exact add_mem (by rw [mul_left_comm]; exact mul_mem (hg_int 0 0) (hv 0))
      (single_shift_mul_mem (d := 0) (by omega)
        (by simpa [HahnSeries.single_zero_one] using hg_int 0 1) (hv 1))
  · dsimp only [Fin.mk_one, Fin.isValue]
    exact add_mem (single_shift_mul_mem (d := -1) (by omega)
        (single_neg_one_mul_mem_nonnegSubring (hg_int 1 0) hg10) (hv 0))
      (by rw [mul_left_comm]; exact mul_mem (hg_int 1 1) (hv 1))

/-- **Base case 2 (Exact Moy–Prasad characterization of `sl2Iwahori k`, in Lean with standard
axioms)**:
`g ∈ sl2Iwahori k` iff `g.toGL` preserves the Moy–Prasad lattice chain at the `A₁` alcove
barycenter weight profile `![1/2, 0]`. -/
theorem mem_sl2Iwahori_iff_toGL_mem_moyPrasadAutSubgroup {k : Type u} [CommRing k]
    {g : SpecialLinearGroup (Fin 2) (LaurentSeries k)} :
    g ∈ sl2Iwahori k ↔
      SpecialLinearGroup.toGL g ∈ moyPrasadAutSubgroup k ![(1 : ℚ) / 2, 0] := by
  refine ⟨fun hg ↦ ⟨fun r _ hv ↦ mulVec_mem_moyPrasadLattice_half_of_mem_sl2Iwahori hg r hv,
    fun r _ hv ↦ by
      rw [← map_inv]
      exact mulVec_mem_moyPrasadLattice_half_of_mem_sl2Iwahori ((sl2Iwahori k).inv_mem hg) r hv⟩,
    fun hMP ↦ ?_⟩
  have h0 : ∀ a : Fin 2, moyPrasadExp ![(1 : ℚ) / 2, 0] 0 a = 0 := fun a ↦ by
    fin_cases a <;> (change Int.ceil _ = 0; norm_num)
  have hh0 : moyPrasadExp ![(1 : ℚ) / 2, 0] ((1 : ℚ) / 2) 0 = 0 := by
    change Int.ceil _ = 0; norm_num
  have hh1 : moyPrasadExp ![(1 : ℚ) / 2, 0] ((1 : ℚ) / 2) 1 = 1 := by
    change Int.ceil _ = 1; norm_num
  refine mem_sl2Iwahori_iff.mpr ⟨fun i j ↦ ?_, ?_⟩
  · have h := entry_order_ge_of_mem_moyPrasadAutSubgroup hMP 0 i j
    rwa [h0 i, h0 j, sub_self, HahnSeries.single_zero_one, one_mul] at h
  · have h10 := entry_order_ge_of_mem_moyPrasadAutSubgroup hMP ((1 : ℚ) / 2) 1 0
    rw [hh0, hh1, zero_sub] at h10
    simpa [HahnSeries.coeff_single_mul] using
      HahnSeries.mem_nonnegSubring_iff_coeff_eq_zero.mp h10 (-1) (by omega)

/-- **Base case 2 (Moy–Prasad embedding of `sl2Iwahori k`, under standard Lean axioms)**:
`sl2Iwahori k` embeds into
`moyPrasadAutSubgroup k ![1/2, 0]` under `SL₂(k((t))) → GL₂(k((t)))`. -/
theorem sl2Iwahori_le_moyPrasadAutSubgroup (k : Type u) [CommRing k] :
    (sl2Iwahori k).map SpecialLinearGroup.toGL ≤ moyPrasadAutSubgroup k ![(1 : ℚ) / 2, 0] :=
  fun _ ⟨_, hg, hx⟩ ↦ hx ▸ mem_sl2Iwahori_iff_toGL_mem_moyPrasadAutSubgroup.mp hg

/-- Under standard Lean axioms, diagonal integrality for every element of `sl2Iwahori k` via its
Moy–Prasad
realization at the `A₁` alcove barycenter `![1/2, 0]`. -/
theorem diag_mem_nonnegSubring_of_mem_sl2Iwahori {k : Type u} [CommRing k]
    {g : SpecialLinearGroup (Fin 2) (LaurentSeries k)} (hg : g ∈ sl2Iwahori k) (i : Fin 2) :
    (g : Matrix (Fin 2) (Fin 2) (LaurentSeries k)) i i ∈ HahnSeries.nonnegSubring ℤ k ∧
      (↑g⁻¹ : Matrix (Fin 2) (Fin 2) (LaurentSeries k)) i i ∈ HahnSeries.nonnegSubring ℤ k := by
  simpa [← map_inv] using diag_mem_nonnegSubring_of_mem_moyPrasadAutSubgroup
    (mem_sl2Iwahori_iff_toGL_mem_moyPrasadAutSubgroup.mp hg) i

end SL2BaseCase

section SharpnessCounterexamples

open Matrix (GeneralLinearGroup SpecialLinearGroup)

/-- **Facet-properness sharpness (under standard Lean axioms)**: at the improper wall set `J =
Set.univ`, the
rank-one rational alcove facet is empty (`¬ (alcoveFacet ... Set.univ).Nonempty`), showing that
the properness hypothesis `J ≠ Set.univ` in `bruhatTits_parahoricGroupScheme` is sharp. -/
theorem not_nonempty_alcoveFacet_rankOneRat_univ :
    ¬ (RootPairing.alcoveFacet RootPairing.rankOneRatRootPairing
        RootPairing.rankOneRatBase Set.univ).Nonempty := by
  rw [RootPairing.alcoveFacet_rankOneRat_univ]; exact Set.not_nonempty_empty

/-- The diagonal cocharacter shift matrix `diag(t⁻¹, t) ∈ SL₂(k((t)))`. -/
noncomputable def sl2DiagShift (k : Type u) [CommRing k] :
    SpecialLinearGroup (Fin 2) (LaurentSeries k) :=
  ⟨Matrix.diagonal ![HahnSeries.single (-1 : ℤ) (1 : k), HahnSeries.single (1 : ℤ) (1 : k)],
    by simp [Matrix.det_diagonal, Fin.prod_univ_two, HahnSeries.single_mul_single]⟩
/-- Underlying matrix of `sl2DiagShift k` is `diag(t⁻¹, t)`. -/
theorem sl2DiagShift_def (k : Type u) [CommRing k] :
    (sl2DiagShift k : Matrix (Fin 2) (Fin 2) (LaurentSeries k)) =
      Matrix.diagonal
        ![HahnSeries.single (-1 : ℤ) (1 : k), HahnSeries.single (1 : ℤ) (1 : k)] := by rfl
/-- Entrywise matrix formula for `sl2DiagShift k`. -/
@[simp, grind =] theorem coe_sl2DiagShift_apply (k : Type u) [CommRing k] (i j : Fin 2) :
    (sl2DiagShift k : Matrix (Fin 2) (Fin 2) (LaurentSeries k)) i j =
      Matrix.diagonal
        ![HahnSeries.single (-1 : ℤ) (1 : k), HahnSeries.single (1 : ℤ) (1 : k)] i j := by rfl
/-- The `(0, 0)`-entry `t⁻¹` of `sl2DiagShift k` does not lie in `HahnSeries.nonnegSubring ℤ k`. -/
theorem sl2DiagShift_zero_zero_not_mem_nonnegSubring (k : Type u) [CommRing k] [Nontrivial k] :
    (sl2DiagShift k : Matrix (Fin 2) (Fin 2) (LaurentSeries k)) 0 0 ∉
      HahnSeries.nonnegSubring ℤ k := by
  simp [coe_sl2DiagShift_apply, HahnSeries.single_mem_nonnegSubring_iff (one_ne_zero (α := k))]
/-- Over a nontrivial ring `k`, `sl2DiagShift k` does not belong to `sl2Iwahori k`. -/
theorem sl2DiagShift_not_mem_sl2Iwahori (k : Type u) [CommRing k] [Nontrivial k] :
    sl2DiagShift k ∉ sl2Iwahori k := fun hmem ↦
  sl2DiagShift_zero_zero_not_mem_nonnegSubring k ((mem_sl2Iwahori_iff.mp hmem).1 0 0)
/-- Over a nontrivial ring `k`, `sl2DiagShift k` lies outside every `moyPrasadAutSubgroup k wt`. -/
theorem sl2DiagShift_toGL_not_mem_moyPrasadAutSubgroup (k : Type u) [CommRing k] [Nontrivial k]
    (wt : Fin 2 → ℚ) :
    SpecialLinearGroup.toGL (sl2DiagShift k) ∉ moyPrasadAutSubgroup k wt := fun hmem ↦
  sl2DiagShift_zero_zero_not_mem_nonnegSubring k
    (diag_mem_nonnegSubring_of_mem_moyPrasadAutSubgroup hmem 0).1

/-- **Diagonal-integrality sharpness (under standard Lean axioms)**: over any nontrivial
commutative ring `k`,
`diag(t⁻¹, t) ∈ SL₂(k((t)))` lies outside `sl2Iwahori k` and every Moy–Prasad automorphism
subgroup `moyPrasadAutSubgroup k wt`, with non-integral `(0, 0)`-entry `t⁻¹ ∉ k[[t]]`. -/
theorem exists_sl2_not_mem_sl2Iwahori_and_not_mem_moyPrasadAutSubgroup
    (k : Type u) [CommRing k] [Nontrivial k] :
    ∃ g : SpecialLinearGroup (Fin 2) (LaurentSeries k),
      g ∉ sl2Iwahori k ∧
      (∀ wt : Fin 2 → ℚ, SpecialLinearGroup.toGL g ∉ moyPrasadAutSubgroup k wt) ∧
      (g : Matrix (Fin 2) (Fin 2) (LaurentSeries k)) 0 0 ∉ HahnSeries.nonnegSubring ℤ k :=
  ⟨sl2DiagShift k, sl2DiagShift_not_mem_sl2Iwahori k,
    sl2DiagShift_toGL_not_mem_moyPrasadAutSubgroup k,
    sl2DiagShift_zero_zero_not_mem_nonnegSubring k⟩

end SharpnessCounterexamples
end AlgebraicGeometry.Parahoric
