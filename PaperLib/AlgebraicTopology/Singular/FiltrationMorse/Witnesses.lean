module

public import PaperLib.AlgebraicTopology.Singular.FiltrationMorse.Filtration
public import TauCeti.AlgebraicTopology.Singular.DiskSphere

/-!
# Concrete Witnesses for Strong Morse Inequalities and Lacunary Equality

Building on `PaperLib.AlgebraicTopology.Singular.FiltrationMorse.Filtration` and
`TauCeti.AlgebraicTopology.Singular.DiskSphere`, this module provides two geometric witnesses over
`ℚ` separating strict Morse dominance from lacunary Morse equality:

1. **Strict Morse dominance (`Q = 1 ≠ 0`) on `(∅ ⊆ ∂D^1 ⊆ D^1)`**:
   `P_1(∂D^1, ∅; ℚ) = 2`, `P_1(D^1, ∂D^1; ℚ) = X`, `P_1(D^1, ∅; ℚ) = 1`, and
   `Q_{T, 1} = 1 ≠ 0`.
2. **Lacunary Morse equality (`Q = 0`) on `(∅ ⊆ {x₀} ⊆ S^2)`**:
   `P_2({x₀}, ∅; ℚ) = 1`, `P_2(S^2, {x₀}; ℚ) = X ^ 2`, `P_2(S^2, ∅; ℚ) = 1 + X ^ 2`, and
   `Q_{T, 2} = 0`.

## Main declarations

* `Singular.Witnesses.diskOneBoundarySet`, `Singular.Witnesses.diskOneBoundaryTriple`,
  `Singular.Witnesses.truncatedPoincarePoly_innerPair_diskOneBoundaryTriple`,
  `Singular.Witnesses.truncatedPoincarePoly_outerPair_diskOneBoundaryTriple`,
  `Singular.Witnesses.truncatedPoincarePoly_totalPair_diskOneBoundaryTriple`,
  `Singular.Witnesses.connectingRankPoly_diskOneBoundaryTriple_one`,
  `Singular.Witnesses.strict_morseLe_diskOneBoundaryTriple`.
* `Singular.Witnesses.sphereTwoSingletonTriple`,
  `Singular.Witnesses.truncatedPoincarePoly_innerPair_sphereTwoSingletonTriple`,
  `Singular.Witnesses.truncatedPoincarePoly_outerPair_sphereTwoSingletonTriple`,
  `Singular.Witnesses.truncatedPoincarePoly_totalPair_sphereTwoSingletonTriple`,
  `Singular.Witnesses.lacunary_eq_sphereTwoSingletonTriple`.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicTopology Module Polynomial TauCeti

namespace Singular.Witnesses

/-! ### Concrete Witnesses: Strict Remainder on `D^1` vs. Lacunary Equality on `S^2` -/

section Witnesses

private lemma truncatedPoincarePoly_of_contractibleSpace (X : TopCat.{0}) [ContractibleSpace X]
    (m : ℕ) : X.truncatedPoincarePoly (ModuleCat.of ℚ ℚ) m = 1 := by
  ext i; rw [TopCat.coeff_truncatedPoincarePoly, coeff_one]
  split_ifs with him hi0
  · subst hi0; rw [ModuleCat.finrank_singularHomology_of_contractibleSpace]; simp
  · rw [ModuleCat.finrank_singularHomology_of_contractibleSpace, ite_eq_right hi0, Nat.cast_zero]
  · omega
  · rfl

/-- The boundary two-point sphere `∂D^1 = S^0` viewed as a subset of `TopCat.disk 1`. -/
def diskOneBoundarySet : Set (TopCat.disk.{0} 1) := Set.range (TopCat.diskBoundaryInclusion.{0} 1)

/-- Membership characterization of `Singular.Witnesses.diskOneBoundarySet`. -/
@[simp, grind =]
theorem mem_diskOneBoundarySet {x : TopCat.disk.{0} 1} :
    x ∈ diskOneBoundarySet ↔ x ∈ Set.range (TopCat.diskBoundaryInclusion.{0} 1) := Iff.rfl

/-- The canonical topological triple `(∅ ⊆ ∂D^1 ⊆ D^1)` inside `TopCat.disk 1`. -/
def diskOneBoundaryTriple : TopTriple.{0} :=
  TopTriple.ofSubset (Set.empty_subset diskOneBoundarySet)

/-- Inner pair of `Singular.Witnesses.diskOneBoundaryTriple`. -/
@[simp]
theorem innerPair_diskOneBoundaryTriple :
    TopTriple.innerPair.obj diskOneBoundaryTriple =
      TopPair.ofInclusion (Set.empty_subset diskOneBoundarySet) := rfl

/-- Outer pair of `Singular.Witnesses.diskOneBoundaryTriple`. -/
@[simp]
theorem outerPair_diskOneBoundaryTriple :
    TopTriple.outerPair.obj diskOneBoundaryTriple = TopPair.ofSubset diskOneBoundarySet := rfl

/-- Total pair of `Singular.Witnesses.diskOneBoundaryTriple`. -/
@[simp]
theorem totalPair_diskOneBoundaryTriple :
    TopTriple.totalPair.obj diskOneBoundaryTriple =
      TopPair.ofSubset (∅ : Set (TopCat.disk.{0} 1)) := rfl

private def diskOneBoundarySetIsoSphereZero : TopCat.of diskOneBoundarySet ≅ TopCat.sphere.{0} 0 :=
  (TopCat.isoOfHomeo
    (TauCeti.TopCat.isClosedEmbedding_diskBoundaryInclusion 1).isEmbedding.toHomeomorph).symm

/-- Over `ℚ`, `P_m(∂D^1, ∅; ℚ) = 2` for every truncation degree `m`. -/
theorem truncatedPoincarePoly_innerPair_diskOneBoundaryTriple (m : ℕ) :
    (TopTriple.innerPair.obj diskOneBoundaryTriple).truncatedPoincarePoly
      (ModuleCat.of ℚ ℚ) m = 2 := by
  change (TopPair.ofInclusion (Set.empty_subset diskOneBoundarySet)).truncatedPoincarePoly
    (ModuleCat.of ℚ ℚ) m = 2
  rw [TopCat.truncatedPoincarePoly_ofInclusion_empty, show (2 : ℤ[X]) = Polynomial.C 2 from rfl]
  ext i; rw [TopCat.coeff_truncatedPoincarePoly, coeff_C]
  by_cases him : i ≤ m
  · rw [ite_eq_left him, (((singularHomologyFunctor (ModuleCat.{0} ℚ) i).obj
        (ModuleCat.of ℚ ℚ)).mapIso diskOneBoundarySetIsoSphereZero).toLinearEquiv.finrank_eq,
      ModuleCat.finrank_singularHomology_sphere]
    by_cases hi0 : i = 0 <;> simp [hi0]
  · rw [ite_eq_right him, ite_eq_right (by omega)]

private def diskBoundaryPairOneIsoOuter :
    diskBoundaryPair.{0} 1 ≅ TopTriple.outerPair.obj diskOneBoundaryTriple := by
  let f : diskBoundaryPair.{0} 1 ⟶ TopPair.ofSubset diskOneBoundarySet :=
    TopPair.ofHom (𝟙 _) (TopCat.ofHom ⟨Set.rangeFactorization (TopCat.diskBoundaryInclusion.{0} 1),
      (TopCat.diskBoundaryInclusion.{0} 1).hom.continuous.subtype_mk _⟩) rfl
  have : IsIso (TopPair.Hom.fst f) := inferInstanceAs (IsIso (𝟙 _))
  exact @asIso _ _ _ _ f (TopPair.isIso_of_isIso_fst_of_surjective_snd f
    Set.rangeFactorization_surjective)

private def outerDiskOneHomologyIso (n : ℕ) :
    ((diskBoundaryPair.{0} 1).singularHomology (ModuleCat.of ℚ ℚ) n : ModuleCat.{0} ℚ) ≅
      ((TopTriple.outerPair.obj diskOneBoundaryTriple).singularHomology (ModuleCat.of ℚ ℚ) n :
        ModuleCat.{0} ℚ) :=
  eqToIso (TopPair.singularHomologyFunctor_obj _ _ n).symm ≪≫
    (TopPair.singularHomologyFunctor (ModuleCat.of ℚ ℚ) n).mapIso diskBoundaryPairOneIsoOuter ≪≫
    eqToIso (TopPair.singularHomologyFunctor_obj _ _ n)

/-- Over `ℚ`, `P_1(D^1, ∂D^1; ℚ) = X`. -/
theorem truncatedPoincarePoly_outerPair_diskOneBoundaryTriple :
    (TopTriple.outerPair.obj diskOneBoundaryTriple).truncatedPoincarePoly
      (ModuleCat.of ℚ ℚ) 1 = Polynomial.X := by
  rw [← TopPair.truncatedPoincarePoly_congr_of_iso diskBoundaryPairOneIsoOuter]
  ext i; rw [TopPair.coeff_truncatedPoincarePoly, coeff_X]
  split_ifs with him hi1
  · subst hi1
    rw [(singularHomologyDiskBoundaryPairIso (ModuleCat.of ℚ ℚ) 1).toLinearEquiv.finrank_eq]; simp
  · have : Subsingleton ((diskBoundaryPair.{0} 1).singularHomology (ModuleCat.of ℚ ℚ) i :
        ModuleCat.{0} ℚ) := ModuleCat.isZero_iff_subsingleton.mp
      (isZero_singularHomology_diskBoundaryPair_of_ne (ModuleCat.of ℚ ℚ) (Ne.symm hi1))
    exact Nat.cast_eq_zero.mpr Module.finrank_zero_of_subsingleton
  · omega
  · rfl

/-- Over `ℚ`, `P_m(D^1, ∅; ℚ) = 1` for every truncation degree `m`. -/
theorem truncatedPoincarePoly_totalPair_diskOneBoundaryTriple (m : ℕ) :
    (TopTriple.totalPair.obj diskOneBoundaryTriple).truncatedPoincarePoly
      (ModuleCat.of ℚ ℚ) m = 1 := by
  change (TopPair.ofSubset (∅ : Set (TopCat.disk.{0} 1))).truncatedPoincarePoly
    (ModuleCat.of ℚ ℚ) m = 1
  rw [TopCat.truncatedPoincarePoly_ofSubset_empty]
  exact truncatedPoincarePoly_of_contractibleSpace (TopCat.disk.{0} 1) m

private instance instFiniteInnerDiskOneBoundaryTriple (n : ℕ) :
    Module.Finite ℚ
      ((TopTriple.innerPair.obj diskOneBoundaryTriple).singularHomology (ModuleCat.of ℚ ℚ) n :
        ModuleCat.{0} ℚ) := by
  have : IsEmpty (TopPair.ofInclusion (Set.empty_subset diskOneBoundarySet)).snd :=
    inferInstanceAs (IsEmpty (∅ : Set (TopCat.disk.{0} 1)))
  let e1 := asIso ((TopPair.ofInclusion (Set.empty_subset diskOneBoundarySet)).singularHomologyπ
    (ModuleCat.of ℚ ℚ) n)
  let e2 := ((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)).mapIso
    diskOneBoundarySetIsoSphereZero
  exact Module.Finite.equiv (e1.symm ≪≫ e2).symm.toLinearEquiv

private instance instFiniteOuterDiskOneBoundaryTriple (n : ℕ) :
    Module.Finite ℚ
      ((TopTriple.outerPair.obj diskOneBoundaryTriple).singularHomology (ModuleCat.of ℚ ℚ) n :
        ModuleCat.{0} ℚ) := by
  by_cases hn : n = 1
  · subst hn
    exact Module.Finite.equiv ((singularHomologyDiskBoundaryPairIso (ModuleCat.of ℚ ℚ) 1).symm ≪≫
      outerDiskOneHomologyIso 1).toLinearEquiv
  · have : Subsingleton ((diskBoundaryPair.{0} 1).singularHomology (ModuleCat.of ℚ ℚ) n :
        ModuleCat.{0} ℚ) := ModuleCat.isZero_iff_subsingleton.mp
      (isZero_singularHomology_diskBoundaryPair_of_ne (ModuleCat.of ℚ ℚ) (n := 1) hn)
    exact Module.Finite.equiv (outerDiskOneHomologyIso n).toLinearEquiv

/-- On `(∅ ⊆ ∂D^1 ⊆ D^1)` over `ℚ`, `connectingRankPoly` at `m = 1` equals `1 ≠ 0`. -/
theorem connectingRankPoly_diskOneBoundaryTriple_one :
    diskOneBoundaryTriple.connectingRankPoly (ModuleCat.of ℚ ℚ) 1 = 1 := by
  have hz2 : IsZero
      ((TopTriple.outerPair.obj diskOneBoundaryTriple).singularHomology (ModuleCat.of ℚ ℚ) 2) :=
    (isZero_singularHomology_diskBoundaryPair_of_ne (ModuleCat.of ℚ ℚ)
      (by decide : (2 : ℕ) ≠ 1)).of_iso (outerDiskOneHomologyIso 2).symm
  have hzero : diskOneBoundaryTriple.singularHomologyδ (ModuleCat.of ℚ ℚ) 2 1 rfl = 0 :=
    hz2.eq_of_src _ 0
  have hid := diskOneBoundaryTriple.truncatedPoincarePoly_innerPair_add_outerPair_sub_totalPair
    (ModuleCat.of ℚ ℚ) 1
  rw [hzero, ModuleCat.hom_zero, LinearMap.range_zero, finrank_bot, Nat.cast_zero, map_zero,
    zero_mul, add_zero, truncatedPoincarePoly_innerPair_diskOneBoundaryTriple,
    truncatedPoincarePoly_outerPair_diskOneBoundaryTriple,
    truncatedPoincarePoly_totalPair_diskOneBoundaryTriple] at hid
  exact sub_eq_zero.mp
    ((Polynomial.eq_zero_iff_eq_of_sub_eq_one_add_X_mul (G := (0 : ℤ[X])) (F := (0 : ℤ[X]))
      (by linear_combination hid)).mpr rfl)

/-- Strict Morse dominance witness on `(∅ ⊆ ∂D^1 ⊆ D^1)` over `ℚ` with remainder `Q = 1 ≠ 0`. -/
theorem strict_morseLe_diskOneBoundaryTriple :
    let V := ModuleCat.of ℚ ℚ
    let T := diskOneBoundaryTriple
    (TopTriple.innerPair.obj T).truncatedPoincarePoly V 1 = 2 ∧
      (TopTriple.outerPair.obj T).truncatedPoincarePoly V 1 = Polynomial.X ∧
      (TopTriple.totalPair.obj T).truncatedPoincarePoly V 1 = 1 ∧
      T.connectingRankPoly V 1 = 1 ∧ T.connectingRankPoly V 1 ≠ 0 ∧
      Polynomial.MorseLe ((TopTriple.totalPair.obj T).truncatedPoincarePoly V 1)
        ((TopTriple.innerPair.obj T).truncatedPoincarePoly V 1 +
          (TopTriple.outerPair.obj T).truncatedPoincarePoly V 1) ∧
      (TopTriple.totalPair.obj T).truncatedPoincarePoly V 1 ≠
        (TopTriple.innerPair.obj T).truncatedPoincarePoly V 1 +
          (TopTriple.outerPair.obj T).truncatedPoincarePoly V 1 := by
  dsimp only
  rw [truncatedPoincarePoly_innerPair_diskOneBoundaryTriple,
    truncatedPoincarePoly_outerPair_diskOneBoundaryTriple,
    truncatedPoincarePoly_totalPair_diskOneBoundaryTriple,
    connectingRankPoly_diskOneBoundaryTriple_one]
  refine ⟨rfl, rfl, rfl, rfl, one_ne_zero, ⟨1, Polynomial.hasNonnegCoeffs_one, by ring⟩, ?_⟩
  intro heq; have h1 := congrArg (Polynomial.eval 1) heq; norm_num at h1

/-- The canonical topological triple `(∅ ⊆ {x₀} ⊆ S^2)` on `TopCat.sphere 2`. -/
def sphereTwoSingletonTriple (x₀ : TopCat.sphere.{0} 2) : TopTriple.{0} :=
  TopTriple.ofSubset (Set.empty_subset ({x₀} : Set (TopCat.sphere.{0} 2)))

/-- Inner pair of `Singular.Witnesses.sphereTwoSingletonTriple`. -/
@[simp]
theorem innerPair_sphereTwoSingletonTriple (x₀ : TopCat.sphere.{0} 2) :
    TopTriple.innerPair.obj (sphereTwoSingletonTriple x₀) =
      TopPair.ofInclusion (Set.empty_subset ({x₀} : Set (TopCat.sphere.{0} 2))) := rfl

/-- Outer pair of `Singular.Witnesses.sphereTwoSingletonTriple`. -/
@[simp]
theorem outerPair_sphereTwoSingletonTriple (x₀ : TopCat.sphere.{0} 2) :
    TopTriple.outerPair.obj (sphereTwoSingletonTriple x₀) =
      TopPair.ofSubset ({x₀} : Set (TopCat.sphere.{0} 2)) := rfl

/-- Total pair of `Singular.Witnesses.sphereTwoSingletonTriple`. -/
@[simp]
theorem totalPair_sphereTwoSingletonTriple (x₀ : TopCat.sphere.{0} 2) :
    TopTriple.totalPair.obj (sphereTwoSingletonTriple x₀) =
      TopPair.ofSubset (∅ : Set (TopCat.sphere.{0} 2)) := rfl

/-- Over `ℚ`, `P_m({x₀}, ∅; ℚ) = 1` for every truncation degree `m`. -/
theorem truncatedPoincarePoly_innerPair_sphereTwoSingletonTriple (x₀ : TopCat.sphere.{0} 2)
    (m : ℕ) :
    (TopTriple.innerPair.obj (sphereTwoSingletonTriple x₀)).truncatedPoincarePoly
      (ModuleCat.of ℚ ℚ) m = 1 := by
  change (TopPair.ofInclusion
    (Set.empty_subset ({x₀} : Set (TopCat.sphere.{0} 2)))).truncatedPoincarePoly
    (ModuleCat.of ℚ ℚ) m = 1
  rw [TopCat.truncatedPoincarePoly_ofInclusion_empty]
  have : ContractibleSpace (TopCat.of ({x₀} : Set (TopCat.sphere.{0} 2))) :=
    inferInstanceAs (ContractibleSpace ({x₀} : Set (TopCat.sphere.{0} 2)))
  exact truncatedPoincarePoly_of_contractibleSpace
    (TopCat.of ({x₀} : Set (TopCat.sphere.{0} 2))) m

/-- Over `ℚ`, `P_2(S^2, {x₀}; ℚ) = X ^ 2`. -/
theorem truncatedPoincarePoly_outerPair_sphereTwoSingletonTriple (x₀ : TopCat.sphere.{0} 2) :
    (TopTriple.outerPair.obj (sphereTwoSingletonTriple x₀)).truncatedPoincarePoly
      (ModuleCat.of ℚ ℚ) 2 = Polynomial.X ^ 2 := by
  change (TopPair.ofSubset ({x₀} : Set (TopCat.sphere.{0} 2))).truncatedPoincarePoly
    (ModuleCat.of ℚ ℚ) 2 = Polynomial.X ^ 2
  ext i; rw [TopPair.coeff_truncatedPoincarePoly, coeff_X_pow]
  split_ifs with him hi2
  · subst hi2
    rw [(singularHomologyIsoOfSubsetSingleton (ModuleCat.of ℚ ℚ) 1
        x₀).symm.toLinearEquiv.finrank_eq, ModuleCat.finrank_singularHomology_sphere]; simp
  · cases i with
    | zero =>
      have : PathConnectedSpace (TopPair.ofSubset ({x₀} : Set (TopCat.sphere.{0} 2))).fst :=
        TauCeti.TopCat.pathConnectedSpace_sphere 1
      have : Nonempty (TopPair.ofSubset ({x₀} : Set (TopCat.sphere.{0} 2))).snd := ⟨⟨x₀, rfl⟩⟩
      have : Subsingleton (((TopPair.ofSubset ({x₀} : Set (TopCat.sphere.{0} 2))).singularHomology
          (ModuleCat.of ℚ ℚ) 0 : ModuleCat.{0} ℚ)) :=
        ModuleCat.isZero_iff_subsingleton.mp
          (TopPair.isZero_singularHomology_zero _ (ModuleCat.of ℚ ℚ))
      exact Nat.cast_eq_zero.mpr Module.finrank_zero_of_subsingleton
    | succ k =>
      rw [(singularHomologyIsoOfSubsetSingleton (ModuleCat.of ℚ ℚ) k
          x₀).symm.toLinearEquiv.finrank_eq, ModuleCat.finrank_singularHomology_sphere]
      simp [hi2]
  · omega
  · rfl

/-- Over `ℚ`, `P_2(S^2, ∅; ℚ) = 1 + X ^ 2`. -/
theorem truncatedPoincarePoly_totalPair_sphereTwoSingletonTriple (x₀ : TopCat.sphere.{0} 2) :
    (TopTriple.totalPair.obj (sphereTwoSingletonTriple x₀)).truncatedPoincarePoly
      (ModuleCat.of ℚ ℚ) 2 = 1 + Polynomial.X ^ 2 := by
  change (TopPair.ofSubset (∅ : Set (TopCat.sphere.{0} 2))).truncatedPoincarePoly
    (ModuleCat.of ℚ ℚ) 2 = 1 + Polynomial.X ^ 2
  rw [TopCat.truncatedPoincarePoly_ofSubset_empty]
  ext i; rw [TopCat.coeff_truncatedPoincarePoly, coeff_add, coeff_one, coeff_X_pow]
  by_cases him : i ≤ 2
  · rw [ite_eq_left him, ModuleCat.finrank_singularHomology_sphere]
    rcases i with _ | _ | _ | i <;> simp at him ⊢
  · rw [ite_eq_right him]; simp [show i ≠ 0 by omega, show i ≠ 2 by omega]

/-- Complete lacunary Morse equality witness on `(∅ ⊆ {x₀} ⊆ S^2)` over `ℚ` with `Q = 0`. -/
theorem lacunary_eq_sphereTwoSingletonTriple :
    ∃ x₀ : TopCat.sphere.{0} 2,
      let V := ModuleCat.of ℚ ℚ
      let T := sphereTwoSingletonTriple x₀
      (TopTriple.innerPair.obj T).truncatedPoincarePoly V 2 = 1 ∧
        (TopTriple.outerPair.obj T).truncatedPoincarePoly V 2 = Polynomial.X ^ 2 ∧
        (TopTriple.totalPair.obj T).truncatedPoincarePoly V 2 = 1 + Polynomial.X ^ 2 ∧
        T.connectingRankPoly V 2 = 0 ∧
        (TopTriple.totalPair.obj T).truncatedPoincarePoly V 2 =
          (TopTriple.innerPair.obj T).truncatedPoincarePoly V 2 +
            (TopTriple.outerPair.obj T).truncatedPoincarePoly V 2 := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (TopCat.sphere.{0} 2))
  refine ⟨x₀, truncatedPoincarePoly_innerPair_sphereTwoSingletonTriple x₀ 2,
    truncatedPoincarePoly_outerPair_sphereTwoSingletonTriple x₀,
    truncatedPoincarePoly_totalPair_sphereTwoSingletonTriple x₀, ?_, ?_⟩
  · ext n; rw [TopTriple.coeff_connectingRankPoly, coeff_zero]
    split_ifs with hn
    · rcases n with _ | _ | n
      · have hz_out : IsZero
            ((TopTriple.outerPair.obj (sphereTwoSingletonTriple x₀)).singularHomology
              (ModuleCat.of ℚ ℚ) 1) :=
          (isZero_singularHomologyFunctor_topCatSphere_of_ne (ModuleCat.of ℚ ℚ)
            (by decide : 0 + 1 ≠ 2)).of_iso
            (singularHomologyIsoOfSubsetSingleton (ModuleCat.of ℚ ℚ) 0 x₀).symm
        have hzero : (sphereTwoSingletonTriple x₀).singularHomologyδ
            (ModuleCat.of ℚ ℚ) 1 0 rfl = 0 := hz_out.eq_of_src _ 0
        rw [hzero, ModuleCat.hom_zero, LinearMap.range_zero, finrank_bot, Nat.cast_zero]
      · have : IsEmpty (TopPair.ofInclusion
            (Set.empty_subset ({x₀} : Set (TopCat.sphere.{0} 2)))).snd :=
          inferInstanceAs (IsEmpty (∅ : Set (TopCat.sphere.{0} 2)))
        have : ContractibleSpace (TopCat.of ({x₀} : Set (TopCat.sphere.{0} 2))) :=
          inferInstanceAs (ContractibleSpace ({x₀} : Set (TopCat.sphere.{0} 2)))
        let e := asIso ((TopPair.ofInclusion
          (Set.empty_subset ({x₀} : Set (TopCat.sphere.{0} 2)))).singularHomologyπ
          (ModuleCat.of ℚ ℚ) 1)
        have hz_in : IsZero
            ((TopTriple.innerPair.obj (sphereTwoSingletonTriple x₀)).singularHomology
              (ModuleCat.of ℚ ℚ) 1) :=
          (isZero_singularHomologyFunctor_of_contractibleSpace (ModuleCat.of ℚ ℚ)
            (TopCat.of ({x₀} : Set (TopCat.sphere.{0} 2))) one_ne_zero).of_iso e.symm
        have hzero : (sphereTwoSingletonTriple x₀).singularHomologyδ
            (ModuleCat.of ℚ ℚ) 2 1 rfl = 0 := hz_in.eq_of_tgt _ 0
        rw [hzero, ModuleCat.hom_zero, LinearMap.range_zero, finrank_bot, Nat.cast_zero]
      · omega
    · rfl
  · dsimp only
    rw [truncatedPoincarePoly_innerPair_sphereTwoSingletonTriple,
      truncatedPoincarePoly_outerPair_sphereTwoSingletonTriple,
      truncatedPoincarePoly_totalPair_sphereTwoSingletonTriple]

end Witnesses

end Singular.Witnesses

end
