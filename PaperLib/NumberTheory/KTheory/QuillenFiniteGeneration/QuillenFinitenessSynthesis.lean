module

public import PaperLib.NumberTheory.KTheory.QuillenFiniteGeneration.ArithmeticGroupHomology
public import PaperLib.NumberTheory.KTheory.QuillenFiniteGeneration.HermitianReduction
public import PaperLib.NumberTheory.KTheory.QuillenFiniteGeneration.SpectralFiniteness
public import PaperLib.NumberTheory.KTheory.QuillenFiniteGeneration.SteinitzProjectiveClass
public import PaperLib.NumberTheory.KTheory.QuillenFiniteGeneration.SteinitzSummandOrbits
public import PaperLib.NumberTheory.KTheory.QuillenFiniteGeneration.SummandFiltration
public import PaperLib.NumberTheory.KTheory.SolomonTitsBuilding.OppositeBruhat
public import Mathlib.Algebra.DirectSum.Module

/-!
# Quillen's Finite-Generation Architecture for Algebraic `K`-Theory of Number Rings

Developed under standard Lean axioms following D. Quillen (1973, §3–5), A. Borel and J.-P. Serre
(1973, §9–11), and C. A. Weibel (*The K-Book*, Ch. IV.9 & V.8), this headline synthesis module
unites all six `QuillenFiniteGeneration.*` submodules with `SolomonTitsBuilding.OppositeBruhat`:

1. **Unitriangular Bruhat Direct-Summand Chains (`§1`)**:
   * `unitriangularSummandChain`, `finFunSummandOrderIsoPoset_unitriangularSummandChain`,
     `strictMono_unitriangularSummandChain`, `summandRank_unitriangularSummandChain`, and
     `unitriangularSummandChain_injective`: injective pullback of opposite Bruhat chambers in
     `T_n(F)` to strictly increasing chains of proper `R`-module direct summands of `Fin n → R`.

2. **Number-Field `GL_n(𝓞 F)` Summand-Orbit Finiteness & Transitivity Criterion (`§2`)**:
   * `finite_fixedRankSummand_orbit_ringOfIntegers`,
     `natCard_fixedRankSummand_orbit_ringOfIntegers`,
     `finite_properDirectSummand_orbit_ringOfIntegers`,
     `natCard_properDirectSummand_orbit_ringOfIntegers`,
     `finite_rankBoundedSummand_orbit_ringOfIntegers`,
     `natCard_rankBoundedSummand_orbit_ringOfIntegers`,
     `isPretransitive_gl_ringOfIntegers_fixedRankSummand_iff`, and
     `quillen_steinitz_summand_orbit_finiteness`: finiteness, exact `NumberField.classNumber F`
     formulas, and the exact criterion `classNumber F = 1` for transitivity (`1 ≤ k < n`).

3. **Hermitian Cell Stabilizer Homology, Virtual Torsion-Freeness, & Spectral Synthesis (`§3`)**:
   * `finite_groupHomology_hermitianStabilizer_of_finite`,
     `finite_groupHomology_hermitianStabilizerSubgroup`,
     `addGroupFG_groupHomology_hermitianStabilizerSubgroup`,
     `finite_groupHomology_and_card_dvd_of_finite_subgroup`, and
     `exists_finiteIndex_normal_torsionFree_gl_ringOfIntegers`.
   * `finite_directSum_groupHomology_of_finiteGroup`,
     `finite_homology_of_stabilizer_indexed_bounded_filtration`,
     `addGroupFG_homology_of_stabilizer_indexed_bounded_filtration`,
     `addGroupFG_homology_of_hermitianStabilizer_spectralPageOne`, and
     `addGroupFG_homology_of_stabilizer_indexed_firstQuadrant`.

4. **Master Quillen Finite-Generation Synthesis & Sharpness Suite (`§4–§5`)**:
   * `quillen_k0_finite_generation`, `quillen_low_rank_gl_homology_finite_generation`, and
     `quillen_euclidean_k1_finite_generation`.
   * `intCoordBruhatSummandChain`, `intSubdiagBruhatSummandChain`,
     `isPretransitive_gl2_int_fixedRankOne`, `orbit_dichotomy_gl2_sqrtNegFive_fixedRankOne`,
     `hermitianStabilizer_spectral_zeroDiff_fg`, and `quillen_sharpness_suite`.
-/

@[expose] public section

namespace NumberTheory.KTheory.QuillenFiniteGeneration

open CategoryTheory
open scoped DirectSum NumberField

universe u v w

/-! ### 1. Unitriangular Bruhat Direct-Summand Chains -/

/-- Chain of proper direct summands of `Fin n → R` pulled back from the opposite Bruhat chamber
`strictlyLowerToOppositeChamber L` along `(finFunSummandOrderIsoPoset R F n).symm`
(`\label{def:qfg-bruhat-summand-chain}`). -/
noncomputable def unitriangularSummandChain
    (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F] {n : ℕ}
    (L : SolomonTitsBuilding.StrictlyLowerTriangularMatrix F n) (j : Fin (n - 1)) :
    ProperDirectSummand R (Fin n → R) :=
  (finFunSummandOrderIsoPoset R F n).symm
    ((SolomonTitsBuilding.strictlyLowerToOppositeChamber L).1.flag j)

@[simp]
theorem finFunSummandOrderIsoPoset_unitriangularSummandChain
    (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F] {n : ℕ}
    (L : SolomonTitsBuilding.StrictlyLowerTriangularMatrix F n) (j : Fin (n - 1)) :
    finFunSummandOrderIsoPoset R F n (unitriangularSummandChain R F L j) =
      (SolomonTitsBuilding.strictlyLowerToOppositeChamber L).1.flag j :=
  (finFunSummandOrderIsoPoset R F n).apply_symm_apply _

/-- Every unitriangular Bruhat summand chain `unitriangularSummandChain R F L` is strictly
increasing in `ProperDirectSummand R (Fin n → R)` (`\label{def:qfg-bruhat-summand-chain}`). -/
theorem strictMono_unitriangularSummandChain
    (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F] {n : ℕ}
    (L : SolomonTitsBuilding.StrictlyLowerTriangularMatrix F n) :
    StrictMono (unitriangularSummandChain R F L) :=
  fun _ _ hij ↦ (finFunSummandOrderIsoPoset R F n).symm.strictMono
    ((SolomonTitsBuilding.strictlyLowerToOppositeChamber L).1.strictMono_flag hij)

/-- Exact rank `summandRank = j + 1` along `unitriangularSummandChain R F L`
(`\label{def:qfg-bruhat-summand-chain}`). -/
@[simp]
theorem summandRank_unitriangularSummandChain
    (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F] {n : ℕ}
    (L : SolomonTitsBuilding.StrictlyLowerTriangularMatrix F n) (j : Fin (n - 1)) :
    summandRank R F (Fin n → R) (unitriangularSummandChain R F L j) = j.val + 1 := by
  rw [← subspaceRank_finFunSummandOrderIsoPoset (R := R) (F := F),
    finFunSummandOrderIsoPoset_unitriangularSummandChain,
    SolomonTitsBuilding.ProperSubspace.subspaceRank_def,
    ← SolomonTitsBuilding.ProperSubspace.toSubmodule_eq]
  exact (SolomonTitsBuilding.strictlyLowerToOppositeChamber L).1.finrank_flag j

/-- The Bruhat pullback `L ↦ unitriangularSummandChain R F L` is injective
(`\label{def:qfg-bruhat-summand-chain}`). -/
theorem unitriangularSummandChain_injective
    (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F] {n : ℕ} :
    Function.Injective (unitriangularSummandChain R F (n := n)) := by
  intro L₁ L₂ h
  have hflag :
      (SolomonTitsBuilding.strictlyLowerToOppositeChamber L₁).1 =
        (SolomonTitsBuilding.strictlyLowerToOppositeChamber L₂).1 :=
    SolomonTitsBuilding.CompleteFlag.ext
      (funext fun j ↦ (finFunSummandOrderIsoPoset R F n).symm.injective (congrFun h j))
  have hopp :
      SolomonTitsBuilding.strictlyLowerToOppositeChamber L₁ =
        SolomonTitsBuilding.strictlyLowerToOppositeChamber L₂ :=
    Subtype.ext hflag
  have hm := congrArg SolomonTitsBuilding.oppositeChamberToStrictlyLower hopp
  rwa [SolomonTitsBuilding.oppositeChamberToStrictlyLower_strictlyLowerToOppositeChamber,
    SolomonTitsBuilding.oppositeChamberToStrictlyLower_strictlyLowerToOppositeChamber] at hm

/-! ### 2. Quillen's Summand-Orbit Finiteness and Transitivity Criterion over Number Rings -/

/-- **Finiteness of `GL_n(𝓞 F)`-Orbits on Fixed-Rank Direct Summands**
(`\label{thm:qfg-quillen-orbit-finiteness-numberfield}`). -/
theorem finite_fixedRankSummand_orbit_ringOfIntegers
    (F : Type u) [Field F] [NumberField F] (n k : ℕ) :
    Finite
      (MulAction.orbitRel.Quotient (Matrix.GeneralLinearGroup (Fin n) (𝓞 F))
        (FixedRankSummand (𝓞 F) F (Fin n → 𝓞 F) k)) := by
  by_cases hk : 1 ≤ k ∧ k < n
  · exact Finite.of_equiv (ClassGroup (𝓞 F))
      (fixedRankOrbitEquivClassGroup (𝓞 F) F hk.1 hk.2).symm
  · have hout : k = 0 ∨ n ≤ k := by omega
    have _ : IsEmpty (FixedRankSummand (𝓞 F) F (Fin n → 𝓞 F) k) :=
      isEmpty_fixedRankSummand_of_out_of_bounds hout
    infer_instance

/-- **Exact `GL_n(𝓞 F)`-Orbit Count on Fixed-Rank Direct Summands**: `= NumberField.classNumber F`
(`\label{thm:qfg-quillen-orbit-finiteness-numberfield}`). -/
theorem natCard_fixedRankSummand_orbit_ringOfIntegers
    (F : Type u) [Field F] [NumberField F] {n k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k < n) :
    Nat.card
      (MulAction.orbitRel.Quotient (Matrix.GeneralLinearGroup (Fin n) (𝓞 F))
        (FixedRankSummand (𝓞 F) F (Fin n → 𝓞 F) k)) =
      NumberField.classNumber F := by
  rw [Nat.card_congr (fixedRankOrbitEquivClassGroup (𝓞 F) F hk₁ hk₂), Nat.card_eq_fintype_card]
  rfl

/-- **Finiteness of `GL_n(𝓞 F)`-Orbits on All Proper Direct Summands**
(`\label{thm:qfg-quillen-orbit-finiteness-numberfield}`). -/
theorem finite_properDirectSummand_orbit_ringOfIntegers
    (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    Finite
      (MulAction.orbitRel.Quotient (Matrix.GeneralLinearGroup (Fin n) (𝓞 F))
        (ProperDirectSummand (𝓞 F) (Fin n → 𝓞 F))) :=
  Finite.of_equiv (Fin (n - 1) × ClassGroup (𝓞 F))
    (properDirectSummandOrbitEquiv (𝓞 F) F n).symm

/-- **Exact `GL_n(𝓞 F)`-Orbit Count on All Proper Direct Summands**: `(n - 1) * classNumber F`
(`\label{thm:qfg-quillen-orbit-finiteness-numberfield}`). -/
theorem natCard_properDirectSummand_orbit_ringOfIntegers
    (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    Nat.card
      (MulAction.orbitRel.Quotient (Matrix.GeneralLinearGroup (Fin n) (𝓞 F))
        (ProperDirectSummand (𝓞 F) (Fin n → 𝓞 F))) =
      (n - 1) * NumberField.classNumber F := by
  rw [Nat.card_congr (properDirectSummandOrbitEquiv (𝓞 F) F n), Nat.card_prod,
    Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card]
  rfl

/-- **Finiteness of `GL_n(𝓞 F)`-Orbits on Rank-Bounded Direct Summands**
(`\label{thm:qfg-quillen-orbit-finiteness-numberfield}`). -/
theorem finite_rankBoundedSummand_orbit_ringOfIntegers
    (F : Type u) [Field F] [NumberField F] (n k : ℕ) :
    Finite
      (MulAction.orbitRel.Quotient (Matrix.GeneralLinearGroup (Fin n) (𝓞 F))
        (RankBoundedSummand (𝓞 F) F (Fin n → 𝓞 F) k)) :=
  Finite.of_equiv (Fin (min k (n - 1)) × ClassGroup (𝓞 F))
    (rankBoundedSummandOrbitEquiv (𝓞 F) F n k).symm

/-- **Exact `GL_n(𝓞 F)`-Orbit Count on Rank-Bounded Direct Summands**:
`min k (n - 1) * classNumber F` (`\label{thm:qfg-quillen-orbit-finiteness-numberfield}`). -/
theorem natCard_rankBoundedSummand_orbit_ringOfIntegers
    (F : Type u) [Field F] [NumberField F] (n k : ℕ) :
    Nat.card
      (MulAction.orbitRel.Quotient (Matrix.GeneralLinearGroup (Fin n) (𝓞 F))
        (RankBoundedSummand (𝓞 F) F (Fin n → 𝓞 F) k)) =
      min k (n - 1) * NumberField.classNumber F := by
  rw [Nat.card_congr (rankBoundedSummandOrbitEquiv (𝓞 F) F n k), Nat.card_prod,
    Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card]
  rfl

/-- **Exact Transitivity Criterion (`1 ≤ k < n`)**: `GL_n(𝓞 F)` acts transitively on rank-`k`
direct summands of `(𝓞 F)^n` if and only if `NumberField.classNumber F = 1`
(`\label{thm:qfg-quillen-orbit-finiteness-numberfield}`). -/
theorem isPretransitive_gl_ringOfIntegers_fixedRankSummand_iff
    (F : Type u) [Field F] [NumberField F] {n k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k < n) :
    MulAction.IsPretransitive (Matrix.GeneralLinearGroup (Fin n) (𝓞 F))
        (FixedRankSummand (𝓞 F) F (Fin n → 𝓞 F) k) ↔
      NumberField.classNumber F = 1 := by
  let Q := MulAction.orbitRel.Quotient (Matrix.GeneralLinearGroup (Fin n) (𝓞 F))
    (FixedRankSummand (𝓞 F) F (Fin n → 𝓞 F) k)
  constructor
  · intro _
    have hsubQ : Subsingleton Q := by
      refine ⟨fun q₁ q₂ ↦ ?_⟩
      induction q₁ using Quotient.inductionOn with
      | h M₁ =>
        induction q₂ using Quotient.inductionOn with
        | h M₂ =>
          exact Quotient.sound (MulAction.exists_smul_eq _ M₂ M₁)
    let q₀ : Q := (fixedRankOrbitEquivClassGroup (𝓞 F) F hk₁ hk₂).symm 1
    exact (natCard_fixedRankSummand_orbit_ringOfIntegers F hk₁ hk₂).symm.trans
      (@Nat.card_unique Q ⟨q₀⟩ hsubQ)
  · intro hcl
    have hcard : Fintype.card (ClassGroup (𝓞 F)) = 1 := by
      rw [← Nat.card_eq_fintype_card,
        ← Nat.card_congr (fixedRankOrbitEquivClassGroup (𝓞 F) F hk₁ hk₂),
        natCard_fixedRankSummand_orbit_ringOfIntegers F hk₁ hk₂, hcl]
    have _ : Subsingleton (ClassGroup (𝓞 F)) :=
      Fintype.card_le_one_iff_subsingleton.mp hcard.le
    exact ⟨fun M₁ M₂ ↦
      (orbitRel_fixedRankSummand_iff_steinitzClass M₂ M₁).mpr (Subsingleton.elim _ _)⟩

/-- **Steinitz–Quillen Summand-Orbit Finiteness Synthesis** for every number field `F` and
`1 ≤ k < n` (`\label{thm:qfg-quillen-orbit-finiteness-numberfield}`). -/
theorem quillen_steinitz_summand_orbit_finiteness
    (F : Type u) [Field F] [NumberField F] {n k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k < n) :
    Finite
      (MulAction.orbitRel.Quotient (Matrix.GeneralLinearGroup (Fin n) (𝓞 F))
        (FixedRankSummand (𝓞 F) F (Fin n → 𝓞 F) k)) ∧
    Nat.card
      (MulAction.orbitRel.Quotient (Matrix.GeneralLinearGroup (Fin n) (𝓞 F))
        (FixedRankSummand (𝓞 F) F (Fin n → 𝓞 F) k)) =
      NumberField.classNumber F ∧
    Finite
      (MulAction.orbitRel.Quotient (Matrix.GeneralLinearGroup (Fin n) (𝓞 F))
        (ProperDirectSummand (𝓞 F) (Fin n → 𝓞 F))) ∧
    Nat.card
      (MulAction.orbitRel.Quotient (Matrix.GeneralLinearGroup (Fin n) (𝓞 F))
        (ProperDirectSummand (𝓞 F) (Fin n → 𝓞 F))) =
      (n - 1) * NumberField.classNumber F ∧
    Finite
      (MulAction.orbitRel.Quotient (Matrix.GeneralLinearGroup (Fin n) (𝓞 F))
        (RankBoundedSummand (𝓞 F) F (Fin n → 𝓞 F) k)) ∧
    Nat.card
      (MulAction.orbitRel.Quotient (Matrix.GeneralLinearGroup (Fin n) (𝓞 F))
        (RankBoundedSummand (𝓞 F) F (Fin n → 𝓞 F) k)) =
      k * NumberField.classNumber F := by
  refine ⟨finite_fixedRankSummand_orbit_ringOfIntegers F n k,
    natCard_fixedRankSummand_orbit_ringOfIntegers F hk₁ hk₂,
    finite_properDirectSummand_orbit_ringOfIntegers F n,
    natCard_properDirectSummand_orbit_ringOfIntegers F n,
    finite_rankBoundedSummand_orbit_ringOfIntegers F n k, ?_⟩
  rw [natCard_rankBoundedSummand_orbit_ringOfIntegers, Nat.min_eq_left (by omega)]

/-! ### 3. Hermitian Cell Stabilizer Homology, Virtual Torsion-Freeness, and Spectral Synthesis -/

/-- All-degree group homology finiteness for `hermitianStabilizerSubgroup F n ≤ GL_n(𝓞 F)` over any
Noetherian commutative ring `R` (`\label{thm:qfg-hermitian-stabilizer-homology-torsionfree}`). -/
theorem finite_groupHomology_hermitianStabilizer_of_finite
    {R F : Type u} [CommRing R] [IsNoetherianRing R] [Field F] [NumberField F] {n : ℕ}
    (A : Rep.{u} R (hermitianStabilizerSubgroup F n)) [Module.Finite R A.V] (q : ℕ) :
    Module.Finite R (groupHomology A q) :=
  finite_groupHomology_of_finiteGroup A q

/-- Integral homology `H_q(hermitianStabilizerSubgroup F n, ℤ)` is finitely generated over `ℤ`
(`\label{thm:qfg-hermitian-stabilizer-homology-torsionfree}`). -/
theorem finite_groupHomology_hermitianStabilizerSubgroup
    (F : Type) [Field F] [NumberField F] (n q : ℕ) :
    Module.Finite ℤ (groupHomology (Rep.trivial ℤ (hermitianStabilizerSubgroup F n) ℤ) q) :=
  finite_groupHomology_of_finiteGroup (Rep.trivial ℤ (hermitianStabilizerSubgroup F n) ℤ) q

/-- Additive-group finiteness `AddGroup.FG` for `H_q(hermitianStabilizerSubgroup F n, ℤ)`
(`\label{thm:qfg-hermitian-stabilizer-homology-torsionfree}`). -/
theorem addGroupFG_groupHomology_hermitianStabilizerSubgroup
    (F : Type) [Field F] [NumberField F] (n q : ℕ) :
    AddGroup.FG (groupHomology (Rep.trivial ℤ (hermitianStabilizerSubgroup F n) ℤ) q) :=
  addGroupFG_groupHomology_of_finiteGroup (Rep.trivial ℤ (hermitianStabilizerSubgroup F n) ℤ) q

/-- Every finite subgroup `H ≤ GL_n(𝓞 F)` has finitely generated integral homology in every degree
`q : ℕ` and order dividing `|GL_n(𝓞 F ⧸ (3))|`
(`\label{thm:qfg-hermitian-stabilizer-homology-torsionfree}`). -/
theorem finite_groupHomology_and_card_dvd_of_finite_subgroup
    (F : Type) [Field F] [NumberField F] {n : ℕ}
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) (𝓞 F))) [Finite H] (q : ℕ) :
    Module.Finite ℤ (groupHomology (Rep.trivial ℤ H ℤ) q) ∧
      AddGroup.FG (groupHomology (Rep.trivial ℤ H ℤ) q) ∧
      Nat.card H ∣
        Nat.card (Matrix.GeneralLinearGroup (Fin n) (𝓞 F ⧸ Ideal.span {(3 : 𝓞 F)})) :=
  ⟨finite_groupHomology_of_finiteGroup (Rep.trivial ℤ H ℤ) q,
    addGroupFG_groupHomology_of_finiteGroup (Rep.trivial ℤ H ℤ) q,
    natCard_dvd_natCard_mod_three_of_finite F H⟩

/-- **Virtual Torsion-Freeness and Minkowski Reduction of `GL_n(𝓞 F)`**
(`\label{thm:qfg-hermitian-stabilizer-homology-torsionfree}`). -/
theorem exists_finiteIndex_normal_torsionFree_gl_ringOfIntegers
    (F : Type u) [Field F] [NumberField F] (n : ℕ) :
    (∃ Γ : Subgroup (Matrix.GeneralLinearGroup (Fin n) (𝓞 F)),
      Γ.Normal ∧ Γ.FiniteIndex ∧ IsMulTorsionFree ↥Γ) ∧
    (∃ b : Module.Basis (Fin (n * Module.finrank ℚ F)) ℤ (integralHermitianLattice F n),
      ZLattice.IsMinkowskiBasis b) :=
  ⟨⟨ringOfIntegersCongruenceSubgroup F n 3,
      inferInstance,
      finiteIndex_ringOfIntegersCongruenceSubgroup F n (by decide),
      isMulTorsionFree_ringOfIntegersCongruenceSubgroup F n (by decide)⟩,
    exists_isMinkowskiBasis_integralHermitianLattice F n⟩

/-- Finite direct sums of group homology modules of finite groups over a Noetherian commutative
ring `R` are finitely generated (`\label{thm:qfg-stabilizer-spectral-abutment}`). -/
theorem finite_directSum_groupHomology_of_finiteGroup
    {R : Type u} [CommRing R] [IsNoetherianRing R] {ι : Type w} [Finite ι]
    (G : ι → Type u) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (A : ∀ i, Rep.{u} R (G i)) [∀ i, Module.Finite R (A i).V] (deg : ι → ℕ) :
    Module.Finite R (⨁ i : ι, groupHomology (A i) (deg i)) := by
  classical
  cases nonempty_fintype ι
  let M : ι → Type u := fun i ↦ groupHomology (A i) (deg i)
  have hfg_i : ∀ i : ι, (⊤ : Submodule R (M i)).FG := fun i ↦
    @Module.Finite.fg_top R (M i) _ _ _ (finite_groupHomology_of_finiteGroup (A i) (deg i))
  have hpi_fg : (Submodule.pi Set.univ fun i : ι ↦ (⊤ : Submodule R (M i))).FG :=
    Submodule.fg_pi hfg_i
  have htop : (Submodule.pi Set.univ fun i : ι ↦ (⊤ : Submodule R (M i))) = ⊤ := by
    ext x
    simp
  rw [htop] at hpi_fg
  have _ : Module.Finite R (⊤ : Submodule R (∀ i : ι, M i)) := Module.Finite.iff_fg.mpr hpi_fg
  have _ : Module.Finite R (∀ i : ι, M i) := Module.Finite.equiv Submodule.topEquiv
  exact Module.Finite.equiv (DirectSum.linearEquivFunOnFintype R ι M).symm

/-- **Stabilizer-Indexed Bounded Spectral-Sequence Finiteness Theorem (Noetherian Form)**
(`\label{thm:qfg-stabilizer-spectral-abutment}`). -/
theorem finite_homology_of_stabilizer_indexed_bounded_filtration
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    (C : ChainComplex (ModuleCat.{u} R) ℤ)
    (fil : ℤ → ∀ n : ℤ, Submodule R (C.X n)) [ChainComplex.IsChainFiltration C fil]
    {a b : ℤ} (hab : a ≤ b)
    (hbot : ∀ n : ℤ, fil a n = ⊥) (htop : ∀ n : ℤ, fil b n = ⊤)
    (ι : ℤ → ℤ → Type w) [∀ p q, Finite (ι p q)]
    (G : ∀ p q, ι p q → Type u) [∀ p q i, Group (G p q i)] [∀ p q i, Finite (G p q i)]
    (A : ∀ p q (i : ι p q), Rep.{u} R (G p q i)) [∀ p q i, Module.Finite R (A p q i).V]
    (deg : ∀ p q, ι p q → ℕ) (m : ℤ)
    (hequiv : ∀ p : ℤ, a < p → p ≤ b →
      Nonempty
        (ChainComplex.spectralPage C fil 1 p (m - p) ≃ₗ[R]
          ⨁ i : ι p (m - p), groupHomology (A p (m - p) i) (deg p (m - p) i))) :
    Module.Finite R (C.homology m) := by
  refine finite_homology_of_bounded_filtration C fil hab hbot htop m fun p hap hpb ↦ ?_
  obtain ⟨e⟩ := hequiv p hap hpb
  have _ : Module.Finite R
      (⨁ i : ι p (m - p), groupHomology (A p (m - p) i) (deg p (m - p) i)) :=
    finite_directSum_groupHomology_of_finiteGroup
      (G p (m - p)) (A p (m - p)) (deg p (m - p))
  exact Module.Finite.equiv e.symm

/-- **Stabilizer-Indexed Bounded Spectral-Sequence Finiteness Theorem (`ℤ`-Chain Complexes)**: if a
bounded filtered `ℤ`-chain complex `(C, fil)` has each `E^1_{p, q}` (`a < p ≤ b`) additively
isomorphic to `⨁_{i : ι p q} groupHomology (A p q i) (deg p q i)` for finite groups `G p q i` and
finitely generated `ℤ`-modules `A p q i`, then `AddGroup.FG (C.homology m)` holds in every degree
`m : ℤ` (`\label{thm:qfg-stabilizer-spectral-abutment}`). -/
theorem addGroupFG_homology_of_stabilizer_indexed_bounded_filtration
    (C : ChainComplex (ModuleCat.{0} ℤ) ℤ)
    (fil : ℤ → ∀ n : ℤ, Submodule ℤ (C.X n)) [ChainComplex.IsChainFiltration C fil]
    {a b : ℤ} (hab : a ≤ b)
    (hbot : ∀ n : ℤ, fil a n = ⊥) (htop : ∀ n : ℤ, fil b n = ⊤)
    (ι : ℤ → ℤ → Type w) [∀ p q, Finite (ι p q)]
    (G : ∀ p q, ι p q → Type) [∀ p q i, Group (G p q i)] [∀ p q i, Finite (G p q i)]
    (A : ∀ p q (i : ι p q), Rep.{0} ℤ (G p q i)) [∀ p q i, Module.Finite ℤ (A p q i).V]
    (deg : ∀ p q, ι p q → ℕ)
    (hequiv : ∀ p q : ℤ, a < p → p ≤ b →
      Nonempty
        (ChainComplex.spectralPage C fil 1 p q ≃+
          ⨁ i : ι p q, groupHomology (A p q i) (deg p q i)))
    (m : ℤ) :
    AddGroup.FG (C.homology m) := by
  refine addGroupFG_homology_of_bounded_filtration C fil hab hbot htop m fun p hap hpb ↦ ?_
  obtain ⟨e⟩ := hequiv p (m - p) hap hpb
  have hDS : AddGroup.FG
      (⨁ i : ι p (m - p), groupHomology (A p (m - p) i) (deg p (m - p) i)) :=
    finite_int_iff_addGroupFG.mp
      (finite_directSum_groupHomology_of_finiteGroup
        (G p (m - p)) (A p (m - p)) (deg p (m - p)))
  exact (isAddFG_congr e).mpr hDS

/-- Specialization of `addGroupFG_homology_of_stabilizer_indexed_bounded_filtration` to Hermitian
cell stabilizers `hermitianStabilizerSubgroup F (dim p q i)` over a number field `F`
(`\label{thm:qfg-stabilizer-spectral-abutment}`). -/
theorem addGroupFG_homology_of_hermitianStabilizer_spectralPageOne
    (F : Type) [Field F] [NumberField F]
    (C : ChainComplex (ModuleCat.{0} ℤ) ℤ)
    (fil : ℤ → ∀ n : ℤ, Submodule ℤ (C.X n)) [ChainComplex.IsChainFiltration C fil]
    {a b : ℤ} (hab : a ≤ b)
    (hbot : ∀ n : ℤ, fil a n = ⊥) (htop : ∀ n : ℤ, fil b n = ⊤)
    (ι : ℤ → ℤ → Type w) [∀ p q, Finite (ι p q)]
    (dim : ∀ p q, ι p q → ℕ)
    (A : ∀ p q (i : ι p q), Rep.{0} ℤ (hermitianStabilizerSubgroup F (dim p q i)))
    [∀ p q i, Module.Finite ℤ (A p q i).V]
    (deg : ∀ p q, ι p q → ℕ)
    (hequiv : ∀ p q : ℤ, a < p → p ≤ b →
      Nonempty
        (ChainComplex.spectralPage C fil 1 p q ≃+
          ⨁ i : ι p q, groupHomology (A p q i) (deg p q i)))
    (m : ℤ) :
    AddGroup.FG (C.homology m) :=
  addGroupFG_homology_of_stabilizer_indexed_bounded_filtration C fil hab hbot htop ι
    (fun p q i ↦ hermitianStabilizerSubgroup F (dim p q i)) A deg hequiv m

/-- **Exhaustive First-Quadrant Stabilizer-Indexed Spectral-Sequence Finiteness (`ℤ`-Complexes)**
(`\label{thm:qfg-stabilizer-spectral-abutment}`). -/
theorem addGroupFG_homology_of_stabilizer_indexed_firstQuadrant
    (C : ChainComplex (ModuleCat.{0} ℤ) ℤ)
    (fil : ℤ → ∀ n : ℤ, Submodule ℤ (C.X n)) [ChainComplex.IsChainFiltration C fil]
    (hbot : ∀ n : ℤ, fil (-1) n = ⊥)
    (hexh : ∀ (n : ℤ) (x : C.X n), ∃ p : ℕ, x ∈ fil p n)
    (hq : ∀ p q : ℤ, q < 0 → Subsingleton (ChainComplex.spectralPage C fil 1 p q))
    (ι : ℤ → ℤ → Type w) [∀ p q, Finite (ι p q)]
    (G : ∀ p q, ι p q → Type) [∀ p q i, Group (G p q i)] [∀ p q i, Finite (G p q i)]
    (A : ∀ p q (i : ι p q), Rep.{0} ℤ (G p q i)) [∀ p q i, Module.Finite ℤ (A p q i).V]
    (deg : ∀ p q, ι p q → ℕ)
    (hequiv : ∀ p q : ℤ, 0 ≤ p →
      Nonempty
        (ChainComplex.spectralPage C fil 1 p q ≃+
          ⨁ i : ι p q, groupHomology (A p q i) (deg p q i)))
    (m : ℤ) :
    AddGroup.FG (C.homology m) := by
  refine addGroupFG_homology_of_finite_spectralPageOne C fil hbot hexh hq m fun p hp0 _ ↦ ?_
  obtain ⟨e⟩ := hequiv p (m - p) hp0
  have hDS : AddGroup.FG
      (⨁ i : ι p (m - p), groupHomology (A p (m - p) i) (deg p (m - p) i)) :=
    finite_int_iff_addGroupFG.mp
      (finite_directSum_groupHomology_of_finiteGroup
        (G p (m - p)) (A p (m - p)) (deg p (m - p)))
  exact (isAddFG_congr e).mpr hDS

/-! ### 4. Master Quillen Finite-Generation Synthesis Theorems -/

/-- **Master Quillen `K_0` Finite-Generation Synthesis (`i = 0`)**: for every number field `F`,
`K_0(𝓞 F)` is finitely generated, `ReducedProjectiveK0 (𝓞 F)` is finite of cardinality
`NumberField.classNumber F`, `0 → ℤ → K_0(𝓞 F) → Cl(𝓞 F) → 0` is exact, and `K_0(𝓞 F) ≃+ ℤ ×
Additive (ClassGroup (𝓞 F))` (`\label{thm:qfg-master-quillen-synthesis}`). -/
theorem quillen_k0_finite_generation (F : Type u) [Field F] [NumberField F] :
    AddGroup.FG (TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure (𝓞 F))) ∧
    Finite (TauCeti.ReducedProjectiveK0 (𝓞 F)) ∧
    Nat.card (TauCeti.ReducedProjectiveK0 (𝓞 F)) = NumberField.classNumber F ∧
    Function.Exact (TauCeti.freeClassHom (𝓞 F)) (steinitzK0Hom (𝓞 F)) ∧
    Nonempty
      (TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure (𝓞 F)) ≃+
        ℤ × Additive (ClassGroup (𝓞 F))) :=
  ⟨fg_exactK0_ringOfIntegers F,
    finite_reducedProjectiveK0_ringOfIntegers F,
    natCard_reducedProjectiveK0_ringOfIntegers F,
    exact_freeClassHom_steinitzK0Hom (𝓞 F),
    ⟨exactK0DedekindEquiv (𝓞 F)⟩⟩

/-- **Master Low-Rank `GL_n(𝓞 F)` and Stabilizer Homology Finite-Generation Synthesis**
(`\label{thm:qfg-master-quillen-synthesis}`). -/
theorem quillen_low_rank_gl_homology_finite_generation (F : Type) [Field F] [NumberField F] :
    Group.FG (𝓞 F)ˣ ∧
    Group.FG (Matrix.GeneralLinearGroup (Fin 1) (𝓞 F)) ∧
    (∀ q : ℕ,
      Module.Finite ℤ
        (groupHomology (Rep.trivial ℤ (Matrix.GeneralLinearGroup (Fin 0) (𝓞 F)) ℤ) q)) ∧
    (∀ q : ℕ,
      Module.Finite ℤ
        (groupHomology (Rep.trivial ℤ (Matrix.GeneralLinearGroup (Fin 1) (𝓞 F)) ℤ) q)) ∧
    (∀ q : ℕ, Module.Finite ℤ (groupHomology (Rep.trivial ℤ (𝓞 F)ˣ ℤ) q)) ∧
    (∀ n q : ℕ,
      Module.Finite ℤ
        (groupHomology (Rep.trivial ℤ (hermitianStabilizerSubgroup F n) ℤ) q)) :=
  ⟨fg_units_ringOfIntegers F,
    fg_gl_fin_one_ringOfIntegers F,
    finite_groupHomology_gl_zero_ringOfIntegers F,
    finite_groupHomology_gl_one_ringOfIntegers F,
    finite_groupHomology_units_ringOfIntegers F,
    finite_groupHomology_hermitianStabilizerSubgroup F⟩

/-- **Master Norm-Euclidean `K_1(𝓞 F)` Finite-Generation Synthesis (`i = 1`)**
(`\label{thm:qfg-master-quillen-synthesis}`). -/
theorem quillen_euclidean_k1_finite_generation
    (F : Type u) [Field F] [NumberField F] (hE : IsEuclideanCommRing (𝓞 F)) :
    Group.FG (TauCeti.AlgebraicK1 (𝓞 F)) ∧
    AddGroup.FG (Additive (TauCeti.AlgebraicK1 (𝓞 F))) ∧
    Subsingleton (PaperLib.Algebra.KTheory.SpecialK1 (𝓞 F)) ∧
    Group.FG (TauCeti.AlgebraicK1 ℤ) ∧
    Nat.card (TauCeti.AlgebraicK1 ℤ) = 2 :=
  ⟨fg_algebraicK1_ringOfIntegers_of_isEuclideanCommRing F hE,
    addGroupFG_additive_algebraicK1_ringOfIntegers_of_isEuclideanCommRing F hE,
    subsingleton_specialK1_of_isEuclideanCommRing hE,
    fg_algebraicK1_int,
    natCard_algebraicK1_int⟩

/-! ### 5. Concrete Bruhat Chains, `ℚ` vs `ℚ(√-5)` Orbit Dichotomy, and Sharpness Suite -/

/-- First concrete Bruhat summand chain in `ℤ^3` pulled back from `0 ∈ u_3^-(ℚ)`
(`\label{prop:qfg-capstone-witnesses-sharpness}`). -/
noncomputable def intCoordBruhatSummandChain :
    Fin (3 - 1) → ProperDirectSummand ℤ (Fin 3 → ℤ) :=
  unitriangularSummandChain ℤ ℚ (SolomonTitsBuilding.StrictlyLowerTriangularMatrix.zero ℚ 3)

/-- Second concrete Bruhat summand chain in `ℤ^3` pulled back from the all-ones subdiagonal matrix
in `u_3^-(ℚ)` (`\label{prop:qfg-capstone-witnesses-sharpness}`). -/
noncomputable def intSubdiagBruhatSummandChain :
    Fin (3 - 1) → ProperDirectSummand ℤ (Fin 3 → ℤ) :=
  unitriangularSummandChain ℤ ℚ (n := 3)
    ⟨fun i j : Fin 3 ↦ if j < i then (1 : ℚ) else 0, fun _ _ hij ↦ by simp [not_lt_of_ge hij]⟩

/-- `intSubdiagBruhatSummandChain` and `intCoordBruhatSummandChain` are distinct chains of proper
direct summands of `ℤ^3` (`\label{prop:qfg-capstone-witnesses-sharpness}`). -/
theorem intSubdiagBruhatSummandChain_ne_coord :
    intSubdiagBruhatSummandChain ≠ intCoordBruhatSummandChain := by
  intro h
  rw [intSubdiagBruhatSummandChain, intCoordBruhatSummandChain] at h
  have hL := unitriangularSummandChain_injective ℤ ℚ h
  have h10 :
      (if (0 : Fin 3) < 1 then (1 : ℚ) else 0) =
        (SolomonTitsBuilding.StrictlyLowerTriangularMatrix.zero ℚ 3).1 1 0 :=
    congrFun (congrFun (congrArg Subtype.val hL) 1) 0
  rw [SolomonTitsBuilding.StrictlyLowerTriangularMatrix.zero_apply] at h10
  norm_num at h10

/-- Strict monotonicity and exact ranks `1, 2` of `intSubdiagBruhatSummandChain` in `ℤ^3`
(`\label{prop:qfg-capstone-witnesses-sharpness}`). -/
theorem strictMono_and_ranks_intSubdiagBruhatSummandChain :
    StrictMono intSubdiagBruhatSummandChain ∧
    summandRank ℤ ℚ (Fin 3 → ℤ) (intSubdiagBruhatSummandChain ⟨0, by decide⟩) = 1 ∧
    summandRank ℤ ℚ (Fin 3 → ℤ) (intSubdiagBruhatSummandChain ⟨1, by decide⟩) = 2 :=
  ⟨strictMono_unitriangularSummandChain ℤ ℚ _,
    summandRank_unitriangularSummandChain ℤ ℚ _ ⟨0, by decide⟩,
    summandRank_unitriangularSummandChain ℤ ℚ _ ⟨1, by decide⟩⟩

/-- Over `ℤ` and `𝓞 ℚ` (`h_ℚ = 1`), `GL_2` acts transitively on rank-`1` summands with exact orbit
count `1` (`\label{prop:qfg-capstone-witnesses-sharpness}`). -/
theorem isPretransitive_gl2_int_fixedRankOne :
    MulAction.IsPretransitive (Matrix.GeneralLinearGroup (Fin 2) ℤ)
      (FixedRankSummand ℤ ℚ (Fin 2 → ℤ) 1) ∧
    MulAction.IsPretransitive (Matrix.GeneralLinearGroup (Fin 2) (𝓞 ℚ))
      (FixedRankSummand (𝓞 ℚ) ℚ (Fin 2 → 𝓞 ℚ) 1) ∧
    Nat.card
      (MulAction.orbitRel.Quotient (Matrix.GeneralLinearGroup (Fin 2) (𝓞 ℚ))
        (FixedRankSummand (𝓞 ℚ) ℚ (Fin 2 → 𝓞 ℚ) 1)) = 1 :=
  ⟨isPretransitive_gl_fixedRankSummand_of_pid ℤ ℚ 2 1,
    (isPretransitive_gl_ringOfIntegers_fixedRankSummand_iff ℚ (by decide) (by decide)).mpr
      Rat.classNumber_eq,
    (natCard_fixedRankSummand_orbit_ringOfIntegers ℚ (by decide) (by decide)).trans
      Rat.classNumber_eq⟩

/-- **Complete `2`-Orbit Dichotomy over `ℤ[√-5]`**: every rank-`1` direct summand of `(𝓞(ℚ(√-5)))^2`
lies in the `GL_2(𝓞(ℚ(√-5)))`-orbit of either `sqrtNegFiveStdFixedSummand` or
`sqrtNegFiveRamifiedFixedSummand` (`\label{prop:qfg-capstone-witnesses-sharpness}`). -/
theorem orbit_dichotomy_gl2_sqrtNegFive_fixedRankOne
    (M : FixedRankSummand (𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0))
      (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0)
      (Fin 2 → 𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0)) 1) :
    MulAction.orbitRel
        (Matrix.GeneralLinearGroup (Fin 2) (𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0)))
        _ M sqrtNegFiveStdFixedSummand ∨
      MulAction.orbitRel
        (Matrix.GeneralLinearGroup (Fin 2) (𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0)))
        _ M sqrtNegFiveRamifiedFixedSummand := by
  classical
  let K := QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0
  let Q := MulAction.orbitRel.Quotient
    (Matrix.GeneralLinearGroup (Fin 2) (𝓞 K))
    (FixedRankSummand (𝓞 K) K (Fin 2 → 𝓞 K) 1)
  have hfin : Finite Q := finite_fixedRankSummand_orbit_ringOfIntegers K 2 1
  let _ : Fintype Q := Fintype.ofFinite Q
  have hcard : Fintype.card Q = 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact (natCard_fixedRankSummand_orbit_ringOfIntegers K (by decide) (by decide)).trans
      TauCeti.NumberField.SqrtNegFive.classNumber_eq_two
  let qStd : Q := Quotient.mk _ sqrtNegFiveStdFixedSummand
  let qRam : Q := Quotient.mk _ sqrtNegFiveRamifiedFixedSummand
  have hne : qStd ≠ qRam := fun h ↦
    not_orbitRel_sqrtNegFive_std_ramified ((MulAction.orbitRel _ _).symm (Quotient.exact h))
  have hpair_card : ({qStd, qRam} : Finset Q).card = Fintype.card Q := by
    rw [Finset.card_pair hne, hcard]
  have huniv : ({qStd, qRam} : Finset Q) = Finset.univ :=
    Finset.eq_univ_of_card _ hpair_card
  have hmem : (Quotient.mk _ M : Q) ∈ ({qStd, qRam} : Finset Q) := by
    rw [huniv]
    exact Finset.mem_univ _
  rcases Finset.mem_insert.mp hmem with hstd | hram
  · exact Or.inl (Quotient.exact hstd)
  · exact Or.inr (Quotient.exact (Finset.mem_singleton.mp hram))

private def quotEqBotAddEquiv {M : Type*} [AddCommGroup M] [Module ℤ M]
    (p : Submodule ℤ M) (hp : p = ⊥) : (M ⧸ p) ≃+ M where
  toFun := p.liftQ LinearMap.id (by
    rw [hp]
    exact le_rfl)
  invFun := p.mkQ
  left_inv q := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective p q
    rfl
  right_inv _ := rfl
  map_add' := map_add _

private noncomputable def trivialGroupH0IntAddEquiv (G : Type) [Group G] :
    groupHomology (Rep.trivial ℤ G ℤ) 0 ≃+ ℤ := by
  have hbot : Representation.Coinvariants.ker (Representation.trivial ℤ G ℤ) = ⊥ := by
    rw [eq_bot_iff]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨g, x, rfl⟩
    simp
  exact (groupHomology.H0Iso (Rep.trivial ℤ G ℤ)).toLinearEquiv.toAddEquiv.trans
    (quotEqBotAddEquiv _ hbot)

private noncomputable def zeroDiffSpectralPageOneAddEquivInt (q : ℤ) :
    ChainComplex.spectralPage zeroDiffIntComplex zeroDiffIntFiltration 1 0 q ≃+ ℤ := by
  have hZ : ChainComplex.approxCycle zeroDiffIntComplex zeroDiffIntFiltration 1 0 q = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [ChainComplex.mem_approxCycle_iff, zeroDiffIntFiltration_zero]
    exact ⟨Submodule.mem_top, Submodule.zero_mem _⟩
  have hB : ChainComplex.approxDenom zeroDiffIntComplex zeroDiffIntFiltration 1 0 q = ⊥ := by
    rw [ChainComplex.approxDenom_def, eq_bot_iff]
    refine sup_le ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      rw [show (1 : ℤ) - 1 = 0 by lia, ChainComplex.approxCycle_zero,
        show (0 : ℤ) - 1 = -1 by lia, zeroDiffIntFiltration_neg_one,
        SetLike.mem_coe, Submodule.mem_bot] at hy
      rw [hy, map_zero]
      exact Submodule.zero_mem ⊥
    · rintro _ ⟨_, _, rfl⟩
      exact Submodule.zero_mem ⊥
  let eTop : ChainComplex.approxCycle zeroDiffIntComplex zeroDiffIntFiltration 1 0 q ≃+ ℤ :=
    ((LinearEquiv.ofEq _ ⊤ hZ).trans Submodule.topEquiv).toAddEquiv
  have hker :
      (ChainComplex.approxDenom zeroDiffIntComplex zeroDiffIntFiltration 1 0 q).comap
        (ChainComplex.approxCycle zeroDiffIntComplex zeroDiffIntFiltration 1 0 q).subtype = ⊥ := by
    rw [hB]
    ext ⟨x, _⟩
    simp
  exact (quotEqBotAddEquiv _ hker).trans eTop

/-- Concrete non-vacuity realization of `addGroupFG_homology_of_hermitianStabilizer_spectralPageOne`
on `(zeroDiffIntComplex, zeroDiffIntFiltration)` indexed by `hermitianStabilizerSubgroup ℚ 2`
(`\label{prop:qfg-capstone-witnesses-sharpness}`). -/
theorem hermitianStabilizer_spectral_zeroDiff_fg :
    Nontrivial (hermitianStabilizerSubgroup ℚ 2) ∧
    (∀ m : ℤ, AddGroup.FG (zeroDiffIntComplex.homology m)) := by
  refine ⟨⟨1, ⟨ratSwapGL2, ratSwapGL2_mem_hermitianStabilizerSubgroup⟩,
      fun h ↦ ratSwapGL2_ne_one (congrArg Subtype.val h.symm)⟩,
    fun m ↦ addGroupFG_homology_of_hermitianStabilizer_spectralPageOne
      ℚ zeroDiffIntComplex zeroDiffIntFiltration
      (a := -1) (b := 0) (by lia)
      zeroDiffIntFiltration_neg_one zeroDiffIntFiltration_zero
      (fun _ _ ↦ Unit) (fun _ _ _ ↦ 2)
      (fun _ _ _ ↦ Rep.trivial ℤ (hermitianStabilizerSubgroup ℚ 2) ℤ)
      (fun _ _ _ ↦ 0)
      (fun p q hap hpb ↦ ?_) m⟩
  have hp0 : p = 0 := by lia
  subst hp0
  let M := groupHomology (Rep.trivial ℤ (hermitianStabilizerSubgroup ℚ 2) ℤ) 0
  let eUnit : (⨁ (_ : Unit), M) ≃+ M :=
    { toFun := DirectSum.toAddMonoid fun _ ↦ AddMonoidHom.id M
      invFun := DirectSum.of (fun _ : Unit ↦ M) ()
      left_inv := fun z ↦ by
        induction z using DirectSum.induction_on with
        | zero => simp
        | of u m =>
          cases u
          simp
        | add a b ha hb => simp [ha, hb]
      right_inv := fun _ ↦ by simp
      map_add' := map_add _ }
  exact ⟨(zeroDiffSpectralPageOneAddEquivInt q).trans
    ((trivialGroupH0IntAddEquiv (hermitianStabilizerSubgroup ℚ 2)).symm.trans eUnit.symm)⟩

/-- **Combined Arithmetic Sharpness Suite**: contrasts `1` transitive `GL_2(𝓞 ℚ)`-orbit against `2`
distinct `GL_2(𝓞(ℚ(√-5)))`-orbits, refutes finite generation of `K_1(ℚ)` and `H_1(GL_1(ℚ), ℤ)`,
and records `2`-torsion in `Γ_1(𝓞 ℚ, 2)` (`\label{prop:qfg-capstone-witnesses-sharpness}`). -/
theorem quillen_sharpness_suite :
    Nat.card
      (MulAction.orbitRel.Quotient (Matrix.GeneralLinearGroup (Fin 2) (𝓞 ℚ))
        (FixedRankSummand (𝓞 ℚ) ℚ (Fin 2 → 𝓞 ℚ) 1)) = 1 ∧
    Nat.card
      (MulAction.orbitRel.Quotient
        (Matrix.GeneralLinearGroup (Fin 2) (𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0)))
        (FixedRankSummand (𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0))
          (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0)
          (Fin 2 → 𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0)) 1)) = 2 ∧
    ¬ MulAction.IsPretransitive
        (Matrix.GeneralLinearGroup (Fin 2) (𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0)))
        (FixedRankSummand (𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0))
          (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0)
          (Fin 2 → 𝓞 (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0)) 1) ∧
    ¬ Group.FG (TauCeti.AlgebraicK1 ℚ) ∧
    ¬ Module.Finite ℤ
        (groupHomology (Rep.trivial ℤ (Matrix.GeneralLinearGroup (Fin 1) ℚ) ℤ) 1) ∧
    ¬ IsMulTorsionFree ↥(ringOfIntegersCongruenceSubgroup ℚ 1 2) :=
  ⟨isPretransitive_gl2_int_fixedRankOne.2.2,
    (natCard_fixedRankSummand_orbit_ringOfIntegers
      (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0) (by decide) (by decide)).trans
      TauCeti.NumberField.SqrtNegFive.classNumber_eq_two,
    not_isPretransitive_gl2_sqrtNegFive_fixedRankOne,
    not_groupFG_algebraicK1_rat,
    not_finite_groupHomology_gl_fin_one_rat,
    not_isMulTorsionFree_ringOfIntegersCongruenceSubgroup_rat_one_two⟩

end NumberTheory.KTheory.QuillenFiniteGeneration
