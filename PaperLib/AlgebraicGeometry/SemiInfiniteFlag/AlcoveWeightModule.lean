module

public import PaperLib.AlgebraicGeometry.SemiInfiniteFlag.BraidInvariance
public import PaperLib.AlgebraicGeometry.SemiInfiniteFlag.DeletionInvariance
public import PaperLib.AlgebraicGeometry.SemiInfiniteFlag.MinusculeComparison
public import PaperLib.AlgebraicGeometry.SemiInfiniteFlag.WalkConcat
public import PaperLib.LinearAlgebra.RootSystem.MinusculeStem

/-!
# Alcove-Path Weight-Module Construction for Semi-Infinite Flag $K$-Theory

Constructs unconditionally (under standard Lean axioms) the `WeightGroupAlgebra P`-module
structure on `SemiInfKGroup P` satisfying `IsScalarTower`, `twistShift`-equivariance, the full
alcove-path inverse $K$-Chevalley formula, and the Kouno–Naito–Orr–Sagaki minuscule formula on
every finite irreducible reduced crystallographic simply-laced root system `(P, b)` over an
Archimedean linearly ordered field `R`:

1. **Global alcove-path independence**: combining `DeletionInvariance`, `BraidInvariance`, and
   `AlcovePath.reflTransGen_ybdMove_isAlcovePath_of_isReducedAlcovePath` yields
   `walkSum_eq_of_isAlcovePath`, showing `walkSum P b λ hλ Γ w` is independent of `Γ ∈ AP(λ)`.
2. **Ordered-field alcove weight module**: the `twistShift`-equivariant operators `walkActionOp`
   defined via `walkSum` assemble into `orderedSimplyLacedWeightModule` satisfying
   `IsScalarTower`, `twistShift`-equivariance, the full alcove-path formula (including on type
   `E₈`), and the KNOS minuscule formula.
3. **Uniqueness off `E₈`**: `existsUnique_weightModule_of_isSimplyLaced` proves that when
   `classifiedDynkinType b ≠ .E8`, this module is uniquely determined by scalar compatibility,
   `twistShift`-equivariance, and the KNOS minuscule formula.

## Main declarations

* `RootPairing.SemiInfiniteFlag.walkSum_eq_of_isAlcovePath`
* `RootPairing.SemiInfiniteFlag.orderedSimplyLacedWeightModule`,
  `orderedSimplyLacedWeightModule_isScalarTower`,
  `orderedSimplyLacedWeightModule_twistShift`,
  `orderedSimplyLacedWeightModule_walkSum`,
  `orderedSimplyLacedWeightModule_knos`,
  `orderedSimplyLacedWeightModule_nontrivial_of_ne_zero`
* `RootPairing.SemiInfiniteFlag.existsUnique_weightModule_of_isSimplyLaced`
-/

public section

namespace RootPairing.SemiInfiniteFlag

section OrderedModule

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) (b : P.Base) [Finite ι] [Nonempty ι]
  [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]

private lemma walkSum_eq_of_reflTransGen_ybdMove
    (hsl : (TauCeti.classifiedDynkinType b).IsSimplyLaced)
    {lam : M} (hlam : lam ∈ P.weightLattice) {Γ Ξ : List ι}
    (h : Relation.ReflTransGen
      (fun Γ₁ Γ₂ ↦ AlcovePath.IsAlcovePath P b lam Γ₁ ∧
        AlcovePath.IsAlcovePath P b lam Γ₂ ∧ AlcovePath.YBDMove P Γ₁ Γ₂) Γ Ξ)
    (w : P.weylGroup) :
    walkSum P b lam hlam Γ w = walkSum P b lam hlam Ξ w := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    rcases hstep with ⟨hp₁, _, hmove⟩
    rcases (AlcovePath.ybdMove_iff P).mp hmove with hdel | hyb
    · exact ih.trans (walkSum_eq_of_deletionStep P b hlam hdel hp₁ w)
    · exact ih.trans (walkSum_eq_of_yangBaxterStep P b hsl hlam hyb hp₁ w)

/-- **Global alcove-path independence of `walkSum`**: on any simply-laced irreducible root system
over an Archimedean linearly ordered field, `walkSum P b λ hλ Γ w` is independent of the choice of
alcove path `Γ ∈ AP(λ)`. -/
theorem walkSum_eq_of_isAlcovePath
    (hsl : (TauCeti.classifiedDynkinType b).IsSimplyLaced)
    {lam : M} (hlam : lam ∈ P.weightLattice) {Γ Ξ : List ι}
    (hΓ : AlcovePath.IsAlcovePath P b lam Γ) (hΞ : AlcovePath.IsAlcovePath P b lam Ξ)
    (w : P.weylGroup) :
    walkSum P b lam hlam Γ w = walkSum P b lam hlam Ξ w := by
  obtain ⟨Ω, hΩ⟩ := exists_isReducedAlcovePath P b hlam
  have h1 := AlcovePath.reflTransGen_ybdMove_isAlcovePath_of_isReducedAlcovePath P b hlam hΓ hΩ
  have h2 := AlcovePath.reflTransGen_ybdMove_isAlcovePath_of_isReducedAlcovePath P b hlam hΞ hΩ
  exact (walkSum_eq_of_reflTransGen_ybdMove P b hsl hlam h1 w).trans
    (walkSum_eq_of_reflTransGen_ybdMove P b hsl hlam h2 w).symm

private noncomputable def walkActionOp (lam : P.weightLattice) :
    SemiInfKGroup P →ₗ[LaurentPolynomial ℤ] SemiInfKGroup P :=
  Finsupp.lsum (LaurentPolynomial ℤ)
    fun p : P.weylGroup × P.corootSpan ℤ × P.weightLattice ↦
      LinearMap.toSpanSingleton (LaurentPolynomial ℤ) (SemiInfKGroup P)
        (twistShift P b p.2.1 p.2.2
          (walkSum P b lam.1 lam.2 (exists_isReducedAlcovePath P b lam.2).choose p.1))

private lemma walkActionOp_schubertLineBundle (lam : P.weightLattice)
    (u : P.weylGroup) (ξ : P.corootSpan ℤ) (ν : P.weightLattice) :
    walkActionOp P b lam (schubertLineBundle P u ξ ν) =
      twistShift P b ξ ν
        (walkSum P b lam.1 lam.2 (exists_isReducedAlcovePath P b lam.2).choose u) := by
  rw [walkActionOp, schubertLineBundle_def, Finsupp.lsum_single,
    LinearMap.toSpanSingleton_apply, one_smul]

private lemma walkActionOp_twistShift (lam : P.weightLattice) (ξ : P.corootSpan ℤ)
    (ν : P.weightLattice) (x : SemiInfKGroup P) :
    walkActionOp P b lam (twistShift P b ξ ν x) = twistShift P b ξ ν (walkActionOp P b lam x) := by
  have hlm : (walkActionOp P b lam).comp (twistShift P b ξ ν) =
      (twistShift P b ξ ν).comp (walkActionOp P b lam) := by
    refine Finsupp.lhom_ext fun p c ↦ ?_
    have hsingle : Finsupp.single p c = c • schubertLineBundle P p.1 p.2.1 p.2.2 := by
      rw [schubertLineBundle_def, Finsupp.smul_single, smul_eq_mul, mul_one]
    simp only [LinearMap.comp_apply, hsingle, map_smul, twistShift_schubertLineBundle,
      walkActionOp_schubertLineBundle]
    have hcomp := LinearMap.congr_fun (twistShift_comp P b ξ p.2.1 ν p.2.2)
      (walkSum P b lam.1 lam.2 (exists_isReducedAlcovePath P b lam.2).choose p.1)
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hcomp
    rw [← hcomp]
  exact LinearMap.congr_fun hlm x

private lemma walkActionOp_zero (hsl : (TauCeti.classifiedDynkinType b).IsSimplyLaced) :
    walkActionOp P b 0 = LinearMap.id := by
  refine Finsupp.lhom_ext fun p c ↦ ?_
  have hsingle : Finsupp.single p c = c • schubertLineBundle P p.1 p.2.1 p.2.2 := by
    rw [schubertLineBundle_def, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hsingle, map_smul, walkActionOp_schubertLineBundle, LinearMap.id_apply]
  change c • twistShift P b p.2.1 p.2.2
      (walkSum P b 0 (zero_mem P.weightLattice)
        (exists_isReducedAlcovePath P b (zero_mem P.weightLattice)).choose p.1) =
    c • schubertLineBundle P p.1 p.2.1 p.2.2
  rw [walkSum_eq_of_isAlcovePath P b hsl (zero_mem P.weightLattice)
      ((AlcovePath.isReducedAlcovePath_iff P b).mp
        (exists_isReducedAlcovePath P b (zero_mem P.weightLattice)).choose_spec).1
      (AlcovePath.isAlcovePath_zero_nil P b) p.1,
    walkSum_nil, twistShift_schubertClass]

private lemma walkActionOp_add (hsl : (TauCeti.classifiedDynkinType b).IsSimplyLaced)
    (lam mu : P.weightLattice) :
    walkActionOp P b (lam + mu) = (walkActionOp P b lam).comp (walkActionOp P b mu) := by
  have hcomm := TauCeti.pairingIn_comm_of_isSimplyLaced P b hsl
  refine Finsupp.lhom_ext fun p c ↦ ?_
  have hsingle : Finsupp.single p c = c • schubertLineBundle P p.1 p.2.1 p.2.2 := by
    rw [schubertLineBundle_def, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hsingle, map_smul, LinearMap.comp_apply, map_smul, map_smul,
    walkActionOp_schubertLineBundle, walkActionOp_schubertLineBundle,
    walkActionOp_twistShift]
  congr 2
  set Γ := (exists_isReducedAlcovePath P b mu.2).choose
  set Ξ := (exists_isReducedAlcovePath P b lam.2).choose
  have hΓ : AlcovePath.IsAlcovePath P b mu.1 Γ :=
    ((AlcovePath.isReducedAlcovePath_iff P b).mp
      (exists_isReducedAlcovePath P b mu.2).choose_spec).1
  have hΞ : AlcovePath.IsAlcovePath P b lam.1 Ξ :=
    ((AlcovePath.isReducedAlcovePath_iff P b).mp
      (exists_isReducedAlcovePath P b lam.2).choose_spec).1
  have hΓΞ : AlcovePath.IsAlcovePath P b (mu.1 + lam.1) (Γ ++ Ξ) := hΓ.append P b mu.2 hΞ
  have heq_sum : (lam + mu : P.weightLattice).1 = mu.1 + lam.1 := add_comm lam.1 mu.1
  have hΓΞ' : AlcovePath.IsAlcovePath P b (lam + mu).1 (Γ ++ Ξ) := heq_sum.symm ▸ hΓΞ
  rw [walkSum_eq_of_isAlcovePath P b hsl (lam + mu).2
    ((AlcovePath.isReducedAlcovePath_iff P b).mp
      (exists_isReducedAlcovePath P b (lam + mu).2).choose_spec).1 hΓΞ' p.1]
  have hws : walkSum P b (lam + mu).1 (lam + mu).2 (Γ ++ Ξ) p.1 =
      walkSum P b (mu.1 + lam.1) (add_mem mu.2 lam.2) (Γ ++ Ξ) p.1 := by
    congr 1
  rw [hws, walkSum_append P b hcomm mu.2 lam.2 hΓ hΞ p.1, walkSum_def, map_sum]
  refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
  rw [walkTerm_def, map_smul, walkActionOp_schubertLineBundle]

private noncomputable def walkActionAlg (hsl : (TauCeti.classifiedDynkinType b).IsSimplyLaced) :
    WeightGroupAlgebra P →ₐ[LaurentPolynomial ℤ]
      Module.End (LaurentPolynomial ℤ) (SemiInfKGroup P) :=
  AddMonoidAlgebra.lift (LaurentPolynomial ℤ)
    (Module.End (LaurentPolynomial ℤ) (SemiInfKGroup P)) P.weightLattice
    { toFun := fun g ↦ walkActionOp P b (Multiplicative.toAdd g)
      map_one' := walkActionOp_zero P b hsl
      map_mul' := fun g₁ g₂ ↦ walkActionOp_add P b hsl
        (Multiplicative.toAdd g₁) (Multiplicative.toAdd g₂) }

/-- Explicit alcove-path `WeightGroupAlgebra P`-module structure on `SemiInfKGroup P` for any
simply-laced irreducible root system over an Archimedean linearly ordered field. -/
@[instance_reducible]
noncomputable def orderedSimplyLacedWeightModule
    (hsl : (TauCeti.classifiedDynkinType b).IsSimplyLaced) :
    Module (WeightGroupAlgebra P) (SemiInfKGroup P) :=
  Module.compHom (SemiInfKGroup P) (walkActionAlg P b hsl).toRingHom

private lemma orderedSimplyLacedWeightModule_weightChar_smul
    (hsl : (TauCeti.classifiedDynkinType b).IsSimplyLaced)
    (lam : P.weightLattice) (x : SemiInfKGroup P) :
    let _ := orderedSimplyLacedWeightModule P b hsl
    weightChar P lam • x = walkActionOp P b lam x := by
  dsimp only
  rw [weightChar_def]
  change (walkActionAlg P b hsl (AddMonoidAlgebra.single lam (1 : LaurentPolynomial ℤ))) x = _
  rw [walkActionAlg, AddMonoidAlgebra.lift_single, one_smul]
  rfl

/-- `LaurentPolynomial ℤ`-scalar compatibility of `orderedSimplyLacedWeightModule`. -/
theorem orderedSimplyLacedWeightModule_isScalarTower
    (hsl : (TauCeti.classifiedDynkinType b).IsSimplyLaced) :
    let _ := orderedSimplyLacedWeightModule P b hsl
    IsScalarTower (LaurentPolynomial ℤ) (WeightGroupAlgebra P) (SemiInfKGroup P) := by
  let _ := orderedSimplyLacedWeightModule P b hsl
  exact ⟨fun c r x ↦ by
    change (walkActionAlg P b hsl (c • r)) x = c • (walkActionAlg P b hsl r) x
    rw [map_smul]; rfl⟩

/-- `twistShift`-equivariance of `orderedSimplyLacedWeightModule`. -/
theorem orderedSimplyLacedWeightModule_twistShift
    (hsl : (TauCeti.classifiedDynkinType b).IsSimplyLaced)
    (lam ν : P.weightLattice) (ξ : P.corootSpan ℤ) (x : SemiInfKGroup P) :
    let _ := orderedSimplyLacedWeightModule P b hsl
    weightChar P lam • twistShift P b ξ ν x = twistShift P b ξ ν (weightChar P lam • x) := by
  dsimp only
  rw [orderedSimplyLacedWeightModule_weightChar_smul,
    orderedSimplyLacedWeightModule_weightChar_smul]
  exact walkActionOp_twistShift P b lam ξ ν x

/-- General alcove-path formula for `orderedSimplyLacedWeightModule` (holds in all simply-laced
types, including `E₈`). -/
theorem orderedSimplyLacedWeightModule_walkSum
    (hsl : (TauCeti.classifiedDynkinType b).IsSimplyLaced)
    {lam : M} (hlam : lam ∈ P.weightLattice) {Γ : List ι}
    (hΓ : AlcovePath.IsAlcovePath P b lam Γ) (w : P.weylGroup) :
    let _ := orderedSimplyLacedWeightModule P b hsl
    weightChar P ⟨lam, hlam⟩ • schubertClass P w = walkSum P b lam hlam Γ w := by
  dsimp only
  rw [orderedSimplyLacedWeightModule_weightChar_smul, schubertClass_def,
    walkActionOp_schubertLineBundle, twistShift_zero, LinearMap.id_apply]
  exact walkSum_eq_of_isAlcovePath P b hsl hlam
    ((AlcovePath.isReducedAlcovePath_iff P b).mp
      (exists_isReducedAlcovePath P b hlam).choose_spec).1 hΓ w

/-- The KNOS minuscule inverse $K$-Chevalley formula holds for `orderedSimplyLacedWeightModule`. -/
theorem orderedSimplyLacedWeightModule_knos
    (hsl : (TauCeti.classifiedDynkinType b).IsSimplyLaced)
    {lam : M} (hmin : P.IsMinusculeWeight lam) {k : b.support} {x y : P.weylGroup}
    (hx_smul : x • b.fundamentalWeightBasis k = lam)
    (hx_min : b.IsMinimalRightCosetRep {i : b.support | i ≠ k} x⁻¹)
    (hyx : y * x = b.intertwiningWeyl {i : b.support | i ≠ k})
    {ωx ωy : List b.support}
    (hωx_red : (TauCeti.weylCoxeterSystem P b).IsReduced ωx)
    (hωx_prod : (TauCeti.weylCoxeterSystem P b).wordProd ωx = x)
    (hωy_red : (TauCeti.weylCoxeterSystem P b).IsReduced ωy)
    (hωy_prod : (TauCeti.weylCoxeterSystem P b).wordProd ωy = y)
    (w : P.weylGroup) :
    let _ := orderedSimplyLacedWeightModule P b hsl
    weightChar P ⟨lam, hmin.mem_weightLattice⟩ • schubertClass P w =
      knosWalkSum P b lam hmin.mem_weightLattice ωx ωy w := by
  dsimp only
  have hcomm := TauCeti.pairingIn_comm_of_isSimplyLaced P b hsl
  rw [knosWalkSum_eq_walkSum P b hcomm hmin hx_smul hx_min hyx hωx_red hωx_prod hωy_red hωy_prod w]
  exact orderedSimplyLacedWeightModule_walkSum P b hsl hmin.mem_weightLattice
    ((AlcovePath.isReducedAlcovePath_iff P b).mp
      (minusculeAlcovePath_isReduced P b hmin hx_smul hx_min hyx hωx_red hωx_prod
        hωy_red hωy_prod)).1 w

/-- **Non-triviality of `orderedSimplyLacedWeightModule` on every simply-laced type (including
`E₈`)**: every nonzero weight `lam ∈ P.weightLattice` acts nontrivially on `schubertClass P 1`. -/
theorem orderedSimplyLacedWeightModule_nontrivial_of_ne_zero
    (hsl : (TauCeti.classifiedDynkinType b).IsSimplyLaced)
    (lam : P.weightLattice) (hlam : lam ≠ 0) :
    let _ := orderedSimplyLacedWeightModule P b hsl
    weightChar P lam • schubertClass P 1 ≠ schubertClass P 1 := by
  classical
  dsimp only
  intro heq
  have hlam_ne : lam.1 ≠ 0 := fun h0 ↦ hlam (Subtype.ext h0)
  obtain ⟨Γ, hΓ⟩ := exists_isReducedAlcovePath P b lam.2
  have hΓ_ap : AlcovePath.IsAlcovePath P b lam.1 Γ :=
    ((AlcovePath.isReducedAlcovePath_iff P b).mp hΓ).1
  rw [orderedSimplyLacedWeightModule_walkSum P b hsl lam.2 hΓ_ap 1] at heq
  have hterm_zero : ∀ d : DecoratedWalk P b Γ 1,
      (walkTerm P b lam.1 lam.2 Γ 1 d) (1, 0, 0) = 0 := by
    intro d
    rw [walkTerm_def, schubertLineBundle_def, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_apply]
    refine ite_eq_right fun hp ↦ ?_
    have hend : walkEnd P d.1.1 = 1 := congrArg Prod.fst hp
    have hqC : qwtCoroot P b Γ d.1.1 d.1.2 = 0 :=
      congrArg (fun p : _ × P.corootSpan ℤ × _ ↦ p.2.1.1) hp
    have hwt : -(TauCeti.longestElement P b • walkWt P b lam.1 Γ d.1.1) -
        TauCeti.longestElement P b • qwt P b Γ d.1.1 d.1.2 = 0 :=
      congrArg (fun p : _ × _ × P.weightLattice ↦ p.2.2.1) hp
    have hpair_pos : ∀ j : ι, b.IsPos j →
        P.toLinearMap (∑ k : b.support, b.fundamentalWeightBasis k) (P.coroot j) =
          (b.flip.height j : R) := by
      intro j _
      obtain ⟨f, -, -, hf⟩ := b.flip.exists_root_eq_sum_int j
      rw [b.flip.height_eq_sum hf]
      change P.toLinearMap (∑ k : b.support, b.fundamentalWeightBasis k) (P.flip.root j) = _
      rw [hf, map_sum, Int.cast_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i ∈ b.support := by simpa [RootPairing.Base.flip_support] using hi
      rw [map_zsmul, map_sum, LinearMap.sum_apply, Finset.sum_eq_single (⟨i, hi'⟩ : b.support)]
      · rw [zsmul_eq_mul]
        change (f i : R) * P.toLinearMap (b.fundamentalWeightBasis ⟨i, hi'⟩)
          (P.coroot (⟨i, hi'⟩ : b.support)) = _
        rw [b.toLinearMap_fundamentalWeightBasis_coroot, ite_eq_left rfl, mul_one]
      · intro k _ hki
        change P.toLinearMap (b.fundamentalWeightBasis k) (P.coroot (⟨i, hi'⟩ : b.support)) = 0
        rw [b.toLinearMap_fundamentalWeightBasis_coroot, ite_eq_right hki]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    have hht_sum : ∑ u : Fin Γ.length,
        ((b.flip.height (TauCeti.posRootAbs P b
            (P.weylGroupToPerm (d.1.1 u.succ)⁻¹ Γ[u])) : ℤ) *
          (if u ∈ downStepSet P b Γ d.1.1 then 1 else 0) +
        (if u ∈ staySimpleSet P b Γ d.1.1 ∧ d.1.2 u = true then (1 : ℤ) else 0)) = 0 := by
      have hρ : P.toLinearMap (∑ k : b.support, b.fundamentalWeightBasis k)
          (qwtCoroot P b Γ d.1.1 d.1.2) = 0 := by rw [hqC, map_zero]
      rw [qwtCoroot_eq_sum, map_sum] at hρ
      apply Int.cast_injective (α := R)
      rw [Int.cast_zero, Int.cast_sum, ← hρ]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [qwtCorootStep_def]
      by_cases hd : u ∈ downStepSet P b Γ d.1.1
      · have hnot_stay : ¬ (u ∈ staySimpleSet P b Γ d.1.1 ∧ d.1.2 u = true) := fun hs ↦ by
          have hst := ((mem_staySimpleSet P b).mp hs.1).1
          have hlt := (mem_downStepSet P b).mp hd
          rw [hst] at hlt; exact lt_irrefl _ hlt
        rw [ite_eq_left hd, ite_eq_left hd, ite_eq_right hnot_stay,
          hpair_pos _ (TauCeti.isPos_posRootAbs P b _)]
        simp
      · rw [ite_eq_right hd, ite_eq_right hd]
        by_cases hs : u ∈ staySimpleSet P b Γ d.1.1 ∧ d.1.2 u = true
        · rw [ite_eq_left hs, ite_eq_left hs]
          have hsupp_u : negRoot P (P.weylGroupToPerm (d.1.1 u.succ)⁻¹ Γ[u]) ∈ b.support :=
            ((mem_staySimpleSet P b).mp hs.1).2
          rw [hpair_pos _ (b.isPos_of_mem_support hsupp_u),
            b.flip.height_one_of_mem_support hsupp_u]
          simp
        · rw [ite_eq_right hs, ite_eq_right hs, map_zero]; simp
    have hzero_u : ∀ u : Fin Γ.length,
        (b.flip.height (TauCeti.posRootAbs P b
            (P.weylGroupToPerm (d.1.1 u.succ)⁻¹ Γ[u])) : ℤ) *
          (if u ∈ downStepSet P b Γ d.1.1 then 1 else 0) +
        (if u ∈ staySimpleSet P b Γ d.1.1 ∧ d.1.2 u = true then (1 : ℤ) else 0) = 0 := by
      intro u
      refine (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ ?_).mp hht_sum u (Finset.mem_univ u)
      have h1 := TauCeti.one_le_height_flip_posRootAbs P b
        (P.weylGroupToPerm (d.1.1 i.succ)⁻¹ Γ[i])
      split_ifs <;> omega
    have hno_down : ∀ u : Fin Γ.length, u ∉ downStepSet P b Γ d.1.1 := fun u hu ↦ by
      have hz := hzero_u u
      have h1 := TauCeti.one_le_height_flip_posRootAbs P b
        (P.weylGroupToPerm (d.1.1 u.succ)⁻¹ Γ[u])
      rw [ite_eq_left hu] at hz
      split_ifs at hz <;> omega
    have hno_stay : ∀ u : Fin Γ.length, ¬ (u ∈ staySimpleSet P b Γ d.1.1 ∧ d.1.2 u = true) :=
      fun u hu ↦ by
        have hz := hzero_u u
        have h1 := TauCeti.one_le_height_flip_posRootAbs P b
          (P.weylGroupToPerm (d.1.1 u.succ)⁻¹ Γ[u])
        rw [ite_eq_left hu] at hz
        split_ifs at hz <;> omega
    have hlen_mono : ∀ k : ℕ, (hk : k ≤ Γ.length) →
        (TauCeti.weylCoxeterSystem P b).length (d.1.1 ⟨k, Nat.lt_succ_of_le hk⟩) ≤
          (TauCeti.weylCoxeterSystem P b).length (d.1.1 (Fin.last Γ.length)) := by
      intro k hk
      suffices ∀ m : ℕ, (hm : k + m ≤ Γ.length) →
          (TauCeti.weylCoxeterSystem P b).length (d.1.1 ⟨k, Nat.lt_succ_of_le (by omega)⟩) ≤
            (TauCeti.weylCoxeterSystem P b).length (d.1.1 ⟨k + m, Nat.lt_succ_of_le hm⟩) by
        have h := this (Γ.length - k) (by omega)
        have hfin : (⟨k + (Γ.length - k), Nat.lt_succ_of_le (by omega)⟩ : Fin (Γ.length + 1)) =
            Fin.last Γ.length := Fin.ext (by dsimp only [Fin.val_last]; omega)
        rwa [hfin] at h
      intro m
      induction m with
      | zero => intro _; exact le_rfl
      | succ m ih =>
        intro hm
        have hnd := hno_down ⟨k + m, by omega⟩
        rw [mem_downStepSet, not_lt] at hnd
        exact (ih (by omega)).trans hnd
    have hstat : ∀ u : Fin Γ.length, d.1.1 u.succ = d.1.1 u.castSucc := by
      intro u
      have hle1 := hlen_mono (u.1 + 1) (Nat.succ_le_of_lt u.2)
      have hle0 := hlen_mono u.1 (le_of_lt u.2)
      rw [← walkEnd_def P d.1.1, hend, CoxeterSystem.length_one] at hle1 hle0
      have h1 : d.1.1 u.succ = 1 :=
        (TauCeti.weylCoxeterSystem P b).length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hle1)
      have h0 : d.1.1 u.castSucc = 1 :=
        (TauCeti.weylCoxeterSystem P b).length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hle0)
      exact h1.trans h0.symm
    have hqwt0 : qwt P b Γ d.1.1 d.1.2 = 0 := by
      rw [qwt_eq_sum]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      rw [qwtStep_def, ite_eq_right (hno_down u), ite_eq_right (hno_stay u)]
    have hstep_empty : stepSet P Γ d.1.1 = ∅ := by
      ext u; simp [mem_stepSet, hstat u]
    have hwalkWt : walkWt P b lam.1 Γ d.1.1 = lam.1 := by
      have hqw : IsQuantumWalk P b Γ 1 d.1.1 := ((isDecoratedWalk_iff P b Γ 1 d.1.1 d.1.2).mp d.2).1
      rw [walkWt_def, rHat_apply_eq P b hqw le_rfl lam.1, hstep_empty]
      have hlast : d.1.1 ⟨Γ.length, Nat.lt_succ_self _⟩ = 1 := hend
      rw [hlast, inv_one, one_smul, Finset.filter_empty, Finset.sum_empty, add_zero]
    rw [hqwt0, hwalkWt, smul_zero, sub_zero, neg_eq_zero] at hwt
    have hlam0 : lam.1 = 0 := by
      have h := congrArg (fun v ↦ TauCeti.longestElement P b • v) hwt
      rw [TauCeti.smul_smul_longestElement, smul_zero] at h
      exact h
    exact hlam_ne hlam0
  have hcoeff := congrArg (Finsupp.applyAddHom (1, 0, 0)) heq
  rw [walkSum_def, map_sum] at hcoeff
  have hzero : ∑ d : DecoratedWalk P b Γ 1,
      Finsupp.applyAddHom (1, 0, 0) (walkTerm P b lam.1 lam.2 Γ 1 d) = 0 :=
    Finset.sum_eq_zero fun d _ ↦ hterm_zero d
  rw [hzero, Finsupp.applyAddHom_apply, schubertClass_def, schubertLineBundle_def,
    Finsupp.single_eq_same] at hcoeff
  exact zero_ne_one hcoeff

private lemma weightChar_smul_schubertClass_eq_walkSum_of_knos
    [Module (WeightGroupAlgebra P) (SemiInfKGroup P)]
    [IsScalarTower (LaurentPolynomial ℤ) (WeightGroupAlgebra P) (SemiInfKGroup P)]
    (htw' : ∀ (lam ν : P.weightLattice) (ξ : P.corootSpan ℤ) (x : SemiInfKGroup P),
      weightChar P lam • twistShift P b ξ ν x = twistShift P b ξ ν (weightChar P lam • x))
    (hknos' : ∀ {lam : M} (hmin : P.IsMinusculeWeight lam) {k : b.support} {x y : P.weylGroup},
      x • b.fundamentalWeightBasis k = lam →
      b.IsMinimalRightCosetRep {i : b.support | i ≠ k} x⁻¹ →
      y * x = b.intertwiningWeyl {i : b.support | i ≠ k} →
      ∀ {ωx ωy : List b.support},
        (TauCeti.weylCoxeterSystem P b).IsReduced ωx →
        (TauCeti.weylCoxeterSystem P b).wordProd ωx = x →
        (TauCeti.weylCoxeterSystem P b).IsReduced ωy →
        (TauCeti.weylCoxeterSystem P b).wordProd ωy = y →
        ∀ w : P.weylGroup,
          weightChar P ⟨lam, hmin.mem_weightLattice⟩ • schubertClass P w =
            knosWalkSum P b lam hmin.mem_weightLattice ωx ωy w)
    (hsl : (TauCeti.classifiedDynkinType b).IsSimplyLaced)
    (hne : TauCeti.classifiedDynkinType b ≠ .E8)
    {lam : M} (hlam : lam ∈ P.weightLattice) {Γ : List ι}
    (hΓ : AlcovePath.IsAlcovePath P b lam Γ) (w : P.weylGroup) :
    weightChar P ⟨lam, hlam⟩ • schubertClass P w = walkSum P b lam hlam Γ w := by
  have hcomm := TauCeti.pairingIn_comm_of_isSimplyLaced P b hsl
  have hsmul_c : ∀ (c : LaurentPolynomial ℤ) (μ : P.weightLattice) (x : SemiInfKGroup P),
      weightChar P μ • (c • x) = c • (weightChar P μ • x) := fun c μ x ↦ by
    rw [← algebraMap_smul (WeightGroupAlgebra P) c x, ← mul_smul, ← Algebra.commutes, mul_smul,
      algebraMap_smul]
  have hminu : ∀ (ν : M) (hν : P.IsMinusculeWeight ν),
      ∃ Ξ : List ι, AlcovePath.IsAlcovePath P b ν Ξ ∧
        ∀ v : P.weylGroup, weightChar P ⟨ν, hν.mem_weightLattice⟩ • schubertClass P v =
          walkSum P b ν hν.mem_weightLattice Ξ v := by
    intro ν hν
    by_cases h0 : ν = 0
    · subst h0
      refine ⟨[], AlcovePath.isAlcovePath_zero_nil P b, fun v ↦ ?_⟩
      rw [walkSum_nil, show (⟨0, hν.mem_weightLattice⟩ : P.weightLattice) = 0 from rfl,
        weightChar_zero, one_smul]
    · obtain ⟨k, horb, -⟩ := existsUnique_fundamentalWeightBasis_of_isMinusculeWeight P b hν h0
      obtain ⟨x, ⟨hx_smul, hx_min⟩, -⟩ := existsUnique_minimal_weyl_of_isMinusculeWeight P b horb
      set y := b.intertwiningWeyl {i : b.support | i ≠ k} * x⁻¹
      have hyx : y * x = b.intertwiningWeyl {i : b.support | i ≠ k} := by simp [y, mul_assoc]
      obtain ⟨ωx, hωx_red, hωx_prod⟩ := (TauCeti.weylCoxeterSystem P b).exists_isReduced x
      obtain ⟨ωy, hωy_red, hωy_prod⟩ := (TauCeti.weylCoxeterSystem P b).exists_isReduced y
      refine ⟨minusculeAlcovePath P b ωx ωy,
        ((AlcovePath.isReducedAlcovePath_iff P b).mp
          (minusculeAlcovePath_isReduced P b hν hx_smul hx_min hyx hωx_red hωx_prod.symm
            hωy_red hωy_prod.symm)).1, fun v ↦ ?_⟩
      rw [hknos' hν hx_smul hx_min hyx hωx_red hωx_prod.symm hωy_red hωy_prod.symm v,
        knosWalkSum_eq_walkSum P b hcomm hν hx_smul hx_min hyx hωx_red hωx_prod.symm
          hωy_red hωy_prod.symm v]
  obtain ⟨L, hL, rfl⟩ := b.exists_list_isMinusculeWeight_sum_eq hsl hne hlam
  have hex : ∀ (L : List M), (∀ ν ∈ L, ν ∈ P.weightLattice ∧ P.IsMinusculeWeight ν) →
      (hL_sum : L.sum ∈ P.weightLattice) →
      ∃ Ξ : List ι, AlcovePath.IsAlcovePath P b L.sum Ξ ∧
        ∀ v : P.weylGroup, weightChar P ⟨L.sum, hL_sum⟩ • schubertClass P v =
          walkSum P b L.sum hL_sum Ξ v := by
    intro L; induction L with
    | nil =>
      intro _ h0
      refine ⟨[], AlcovePath.isAlcovePath_zero_nil P b, fun v ↦ ?_⟩
      simp only [List.sum_nil]
      rw [show (⟨0, h0⟩ : P.weightLattice) = 0 from rfl, weightChar_zero, one_smul, walkSum_nil]
    | cons ν L ih =>
      intro hL hsum
      obtain ⟨hν_mem, hν_min⟩ := hL ν (List.mem_cons_self ..)
      have hL' : ∀ μ ∈ L, μ ∈ P.weightLattice ∧ P.IsMinusculeWeight μ :=
        fun μ hμ ↦ hL μ (List.mem_cons_of_mem ν hμ)
      have hL_sum : L.sum ∈ P.weightLattice := by
        clear hsum ih hL; induction L with
        | nil => exact zero_mem _
        | cons a l ihl =>
          exact add_mem (hL' a (List.mem_cons_self ..)).1
            (ihl fun b hb ↦ hL' b (List.mem_cons_of_mem a hb))
      obtain ⟨Ξ₁, hΞ₁_ap, hΞ₁_eq⟩ := hminu ν hν_min
      obtain ⟨Ξ₂, hΞ₂_ap, hΞ₂_eq⟩ := ih hL' hL_sum
      refine ⟨Ξ₁ ++ Ξ₂, hΞ₁_ap.append P b hν_mem hΞ₂_ap, fun v ↦ ?_⟩
      simp only [List.sum_cons]
      have hadd : (⟨ν + L.sum, hsum⟩ : P.weightLattice) = ⟨L.sum, hL_sum⟩ + ⟨ν, hν_mem⟩ :=
        Subtype.ext (add_comm ν L.sum)
      rw [hadd, weightChar_add, mul_smul, hΞ₁_eq v, walkSum_def, Finset.smul_sum,
        walkSum_append P b hcomm hν_mem hL_sum hΞ₁_ap hΞ₂_ap v]
      refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
      rw [walkTerm_def, ← twistShift_schubertClass P b _ _ (walkEnd P d₁.1.1),
        hsmul_c, htw', hΞ₂_eq (walkEnd P d₁.1.1)]
  obtain ⟨Ξ, hΞ_ap, hΞ_eq⟩ := hex L hL hlam
  rw [hΞ_eq w, walkSum_eq_of_isAlcovePath P b hsl hlam hΞ_ap hΓ w]

/-- **Existence and uniqueness of the inverse-$K$-Chevalley module structure**: on every
simply-laced irreducible root system not of type `E₈` over an Archimedean linearly ordered field,
there exists a **unique** `WeightGroupAlgebra P`-module structure on `SemiInfKGroup P` satisfying
`IsScalarTower`, `twistShift`-equivariance, and the KNOS minuscule inverse $K$-Chevalley formula. -/
theorem existsUnique_weightModule_of_isSimplyLaced
    (hsl : (TauCeti.classifiedDynkinType b).IsSimplyLaced)
    (hne : TauCeti.classifiedDynkinType b ≠ .E8) :
    ∃! (m : Module (WeightGroupAlgebra P) (SemiInfKGroup P)),
      let _ : Module (WeightGroupAlgebra P) (SemiInfKGroup P) := m
      IsScalarTower (LaurentPolynomial ℤ) (WeightGroupAlgebra P) (SemiInfKGroup P) ∧
      (∀ (lam ν : P.weightLattice) (ξ : P.corootSpan ℤ) (x : SemiInfKGroup P),
        weightChar P lam • twistShift P b ξ ν x =
          twistShift P b ξ ν (weightChar P lam • x)) ∧
      (∀ {lam : M} (hmin : P.IsMinusculeWeight lam) {k : b.support} {x y : P.weylGroup},
        x • b.fundamentalWeightBasis k = lam →
        b.IsMinimalRightCosetRep {i : b.support | i ≠ k} x⁻¹ →
        y * x = b.intertwiningWeyl {i : b.support | i ≠ k} →
        ∀ {ωx ωy : List b.support},
          (TauCeti.weylCoxeterSystem P b).IsReduced ωx →
          (TauCeti.weylCoxeterSystem P b).wordProd ωx = x →
          (TauCeti.weylCoxeterSystem P b).IsReduced ωy →
          (TauCeti.weylCoxeterSystem P b).wordProd ωy = y →
          ∀ w : P.weylGroup,
            weightChar P ⟨lam, hmin.mem_weightLattice⟩ • schubertClass P w =
              knosWalkSum P b lam hmin.mem_weightLattice ωx ωy w) := by
  let m := orderedSimplyLacedWeightModule P b hsl
  have hst := orderedSimplyLacedWeightModule_isScalarTower P b hsl
  have htw := orderedSimplyLacedWeightModule_twistShift P b hsl
  have hknos : let _ := m
      ∀ {lam : M} (hmin : P.IsMinusculeWeight lam) {k : b.support} {x y : P.weylGroup},
        x • b.fundamentalWeightBasis k = lam →
        b.IsMinimalRightCosetRep {i : b.support | i ≠ k} x⁻¹ →
        y * x = b.intertwiningWeyl {i : b.support | i ≠ k} →
        ∀ {ωx ωy : List b.support},
          (TauCeti.weylCoxeterSystem P b).IsReduced ωx →
          (TauCeti.weylCoxeterSystem P b).wordProd ωx = x →
          (TauCeti.weylCoxeterSystem P b).IsReduced ωy →
          (TauCeti.weylCoxeterSystem P b).wordProd ωy = y →
          ∀ w : P.weylGroup,
            weightChar P ⟨lam, hmin.mem_weightLattice⟩ • schubertClass P w =
              knosWalkSum P b lam hmin.mem_weightLattice ωx ωy w :=
    fun {_} hmin {_ _ _} hx_smul hx_min hyx {_ _} hωx_red hωx_prod hωy_red hωy_prod w ↦
      orderedSimplyLacedWeightModule_knos P b hsl hmin hx_smul hx_min hyx hωx_red hωx_prod
        hωy_red hωy_prod w
  refine ⟨m, ⟨hst, htw, hknos⟩, fun m' ⟨hst', htw', hknos'⟩ ↦ ?_⟩
  refine Module.ext (funext fun r ↦ funext fun x ↦ ?_)
  have hsmul_lin : ∀ (n : Module (WeightGroupAlgebra P) (SemiInfKGroup P)),
      (@IsScalarTower (LaurentPolynomial ℤ) (WeightGroupAlgebra P) (SemiInfKGroup P) _ n.toSMul _) →
      ∀ (lam : P.weightLattice) (c : LaurentPolynomial ℤ) (z : SemiInfKGroup P),
        @HSMul.hSMul _ _ _ (@instHSMul _ _ n.toSMul) (weightChar P lam) (c • z) =
          c • @HSMul.hSMul _ _ _ (@instHSMul _ _ n.toSMul) (weightChar P lam) z := by
    intro n hst_n lam c z
    let _ : Module (WeightGroupAlgebra P) (SemiInfKGroup P) := n
    have _ : IsScalarTower (LaurentPolynomial ℤ) (WeightGroupAlgebra P) (SemiInfKGroup P) := hst_n
    rw [← algebraMap_smul (WeightGroupAlgebra P) c z, ← mul_smul, ← Algebra.commutes, mul_smul,
      algebraMap_smul]
  have hsingle : ∀ (lam : P.weightLattice) (y : SemiInfKGroup P),
      @HSMul.hSMul _ _ _ (@instHSMul _ _ m'.toSMul)
        (AddMonoidAlgebra.single lam (1 : LaurentPolynomial ℤ)) y =
      @HSMul.hSMul _ _ _ (@instHSMul _ _ m.toSMul)
        (AddMonoidAlgebra.single lam (1 : LaurentPolynomial ℤ)) y := by
    intro lam y
    rw [← weightChar_def]
    let f1 : SemiInfKGroup P →ₗ[LaurentPolynomial ℤ] SemiInfKGroup P :=
      { toFun := fun z ↦ @HSMul.hSMul _ _ _ (@instHSMul _ _ m'.toSMul) (weightChar P lam) z
        map_add' := fun z₁ z₂ ↦ m'.smul_add (weightChar P lam) z₁ z₂
        map_smul' := fun c z ↦ hsmul_lin m' hst' lam c z }
    let f2 : SemiInfKGroup P →ₗ[LaurentPolynomial ℤ] SemiInfKGroup P :=
      { toFun := fun z ↦ @HSMul.hSMul _ _ _ (@instHSMul _ _ m.toSMul) (weightChar P lam) z
        map_add' := fun z₁ z₂ ↦ m.smul_add (weightChar P lam) z₁ z₂
        map_smul' := fun c z ↦ hsmul_lin m hst lam c z }
    change f1 y = f2 y
    refine LinearMap.congr_fun (Finsupp.lhom_ext fun p c ↦ ?_) y
    have hs : Finsupp.single p c = c • schubertLineBundle P p.1 p.2.1 p.2.2 := by
      rw [schubertLineBundle_def, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hs, map_smul, map_smul]
    congr 1
    change @HSMul.hSMul _ _ _ (@instHSMul _ _ m'.toSMul) (weightChar P lam)
        (schubertLineBundle P p.1 p.2.1 p.2.2) =
      @HSMul.hSMul _ _ _ (@instHSMul _ _ m.toSMul) (weightChar P lam)
        (schubertLineBundle P p.1 p.2.1 p.2.2)
    rw [← twistShift_schubertClass P b p.2.1 p.2.2 p.1, htw' lam p.2.2 p.2.1 _,
      htw lam p.2.2 p.2.1 _]
    congr 1
    have h1 := @weightChar_smul_schubertClass_eq_walkSum_of_knos _ _ _ _ _ _ _ _ _ _ _ _ P b
      _ _ _ _ _ _ m' hst' htw' hknos' hsl hne lam.1 lam.2
      (exists_isReducedAlcovePath P b lam.2).choose
      ((AlcovePath.isReducedAlcovePath_iff P b).mp
        (exists_isReducedAlcovePath P b lam.2).choose_spec).1 p.1
    have h2 := @weightChar_smul_schubertClass_eq_walkSum_of_knos _ _ _ _ _ _ _ _ _ _ _ _ P b
      _ _ _ _ _ _ m hst htw hknos hsl hne lam.1 lam.2
      (exists_isReducedAlcovePath P b lam.2).choose
      ((AlcovePath.isReducedAlcovePath_iff P b).mp
        (exists_isReducedAlcovePath P b lam.2).choose_spec).1 p.1
    exact h1.trans h2.symm
  induction r using AddMonoidAlgebra.induction_on with
  | of lam =>
    rw [AddMonoidAlgebra.of_apply]
    exact hsingle lam x
  | add r₁ r₂ ih₁ ih₂ =>
    change @HSMul.hSMul _ _ _ (@instHSMul _ _ m'.toSMul) (r₁ + r₂) x =
      @HSMul.hSMul _ _ _ (@instHSMul _ _ m.toSMul) (r₁ + r₂) x
    rw [m'.add_smul r₁ r₂ x, m.add_smul r₁ r₂ x]
    exact congrArg₂ (· + ·) ih₁ ih₂
  | smul c r ih =>
    have h1 : @SMul.smul _ _ m'.toSMul (c • r) x = c • @SMul.smul _ _ m'.toSMul r x :=
      @smul_assoc _ _ _ _ m'.toSMul _ hst' c r x
    have h2 : @SMul.smul _ _ m.toSMul (c • r) x = c • @SMul.smul _ _ m.toSMul r x :=
      @smul_assoc _ _ _ _ m.toSMul _ hst c r x
    rw [h1, h2, ih]

end OrderedModule

end RootPairing.SemiInfiniteFlag
