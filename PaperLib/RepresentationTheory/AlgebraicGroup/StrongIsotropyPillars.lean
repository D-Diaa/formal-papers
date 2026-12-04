module

public import PaperLib.AlgebraicGeometry.Scheme.ReductiveGroupTorsor.ParabolicTorsor
public import PaperLib.Meta.Megatheorem

import Mathlib.Tactic.Push
import PaperLib.FieldTheory.QuadraticForm.AlbertPfister
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Corestrict
import TauCeti.Algebra.BrauerGroup.Real
import TauCeti.Algebra.Coalgebra.Comodule.RestrictScalars

/-!
# Canonical Pillars for Strongly Isotropic Semisimple Algebraic Groups

Establishes the external structure pillars for strongly isotropic reductive and semisimple
algebraic groups (Tits 1990 / Steinberg 2016; Borel–Tits 1965; Knus–Merkurjev–Rost–Tignol 1998;
Merkurjev–Panin–Wadsworth 1996/1998; Cernele–Reichstein 2015) over the canonical carriers
`TauCeti.SemisimpleCommHopfAlgCat`, `HopfGaloisTorsor`, `TauCeti.BrauerGroup`, and
`TauCeti.RegularFormClass`, together with Type-$A$ arithmetic infrastructure, base cases,
sharpness counterexamples, base-change invariance of strong isotropy under standard Lean axioms,
and `@[megatheorem_corollary]` interfaces.

## Main definitions

All public declarations live in namespace
`PaperLib.RepresentationTheory.AlgebraicGroup.StrongIsotropyPillars`:

- `semisimpleFinProd`: finite direct product in `SemisimpleCommHopfAlgCat k`.
- `IsAdmissibleTypeATuple`, `IsTypeATupleAnisotropic`: Type-$A$ Brauer-class tuple predicates.
- `starUnitarySubgroup`: star-unitary unit subgroup `{ u : Aˣ | star (u : A) * (u : A) = 1 }`.
- `IsSUModMuDGroup`, `IsSymplecticGroupOf`, `IsSpinInvolutionGroupOf`, `IsCliffordDataOf`:
  functor-of-points and Clifford-algebra realization predicates linking almost-simple groups of
  outer Type `A_l`, Type `B_2`/`C_m`, and Type `D_5` to their KMRT algebras with involution and
  Clifford data.
- `HasQuadraticCliffordCenter`, `ObstructsSpinTenStrongIsotropy`,
  `HasNonSplitCliffordObstruction`, `HasSplittingFieldAdjointObstruction`: Clifford-center and
  $10$-dimensional quadratic-form obstruction predicates for Type-$D_5$ spin groups.

## Main results

- **Base cases, sharpness counterexamples, and base-change invariance (standard Lean axioms)**:
  `semisimpleFinProd_zero`, `not_example_two_four_hasSimpleQuotient`,
  `not_isSO10StronglyIsotropic_real`, `not_isSpAStronglyIsotropic_real_quaternion`,
  `not_isGLnDModMuDStronglyIsotropic_two_two_real`,
  `not_isOuterTypeAStronglyIsotropic_complex_real`,
  `not_isOuterTypeAStronglyIsotropic_matrix_three_complex_real`,
  `mem_starUnitarySubgroup_iff`, `mul_star_self_eq_one_of_mem_starUnitarySubgroup`,
  `hasQuadraticCliffordCenter_one_self`, `obstructsSpinTenStrongIsotropy_trivial`,
  `not_isSUModMuDGroup_matrix_two_complex_real`, `not_isSymplecticGroupOf_trivial_real_quaternion`,
  `not_isSpinInvolutionGroupOf_real_quaternion`, `not_isCliffordDataOf_real_matrix_ten_complex`,
  `isStronglyIsotropicGroup_baseChange`.
- **External `megatheorem` pillars**:
  - `chevalley_semisimple_and_tits_strongIsotropy`: Chevalley semisimplicity, simple
    connectivity, almost-simplicity, Dynkin type, and Tits's theorem for `G_sc(t)_k`.
  - `borelTits_strongIsotropy_pullback_and_covering`: quotient/central-isogeny pullback of strong
    isotropy, universal covers of almost-simple groups, and Dynkin-type preservation/uniqueness.
  - `kmrt_almostSimple_typeA_structure`: KMRT classification and strong-isotropy bridge for
    almost-simple groups of Type `A_l`.
  - `kmrt_almostSimple_typeBC_structure`: KMRT classification and symplectic strong-isotropy
    bridge for almost-simple groups of Types `B_2` and `C_m`.
  - `kmrt_almostSimple_typeDOdd_structure`: KMRT `SO_{2(2m+1)}` / `Spin(A, σ)` Clifford-center,
    quadratic-form realization, and `Spin(q)` Galois-cohomology strong-isotropy bridge for all
    odd-rank Type `D_{2m+1}` (`2 ≤ m`) almost-simple groups.
  - `cerneleReichstein_typeA_torsor_isotropy_iff`: Cernele–Reichstein torsor classification
    and isotropy equivalence for `IsSLProdQuotientGroup`.
- **`@[megatheorem_corollary]` interfaces**:
  `chevalley_simplyConnected_stronglyIsotropic_iff`, `hasDynkinType_of_isAlmostSimpleGroup`,
  `hasDynkinType_unique_of_isAlmostSimpleGroup`, `borelTits_almostSimple_typeA_structure`,
  `isStronglyIsotropicGroup_iff_isGLnDModMuDStronglyIsotropic`,
  `borelTits_almostSimple_typeB2_structure`, `borelTits_almostSimple_typeC_structure`,
  `isStronglyIsotropicGroup_of_isSplitSymplecticGroup`, `kmrt_almostSimple_typeD5_structure`,
  `kmrt_spin_ten_stronglyIsotropic`, `borelTits_almostSimple_typeD5_structure`,
  `isStronglyIsotropicGroup_of_isSpinGroupOf`,
  `isTitsStronglyIsotropicValidType_of_isAlmostSimple_of_isStronglyIsotropic`,
  `isStronglyIsotropicGroup_of_hasQuotientMorphism`,
  `isStronglyIsotropicGroup_of_isCentralIsogeny`,
  `not_isStronglyIsotropicGroup_of_hasDynkinType_not_valid`.

## References

- J. Tits, *Strongly inner anisotropic forms of simple algebraic groups*, J. Algebra 131 (1990),
  no. 2, 648–677, DOI `10.1016/0021-8693(90)90201-X`.
- R. Steinberg, *Lectures on Chevalley Groups*, University Lecture Series 66, AMS (2016; orig.
  1968), DOI `10.1090/ulect/066`.
- A. Borel & J. Tits, *Groupes réductifs*, Publ. Math. IHÉS 27 (1965), 55–151,
  DOI `10.1007/BF02684375`.
- A. Borel, *Linear Algebraic Groups*, 2nd ed., Graduate Texts in Mathematics 126, Springer
  (1991), DOI `10.1007/978-1-4612-0941-6`.
- J. S. Milne, *Algebraic Groups*, Cambridge Studies in Advanced Mathematics 170, Cambridge
  University Press (2017), DOI `10.1017/9781316711736`.
- M.-A. Knus, A. Merkurjev, M. Rost & J.-P. Tignol, *The Book of Involutions*, AMS Colloq. Publ.
  44 (1998), DOI `10.1090/coll/044`.
- A. S. Merkurjev, I. A. Panin & A. R. Wadsworth, *Index reduction formulas for twisted flag
  varieties, I*, K-Theory 10 (1996), no. 6, 517–596, DOI `10.1007/BF00537543`.
- A. S. Merkurjev, I. A. Panin & A. R. Wadsworth, *Index Reduction Formulas for Twisted Flag
  Varieties, II*, K-Theory 14 (1998), no. 2, 101–196, DOI `10.1023/A:1007793218556`.
- A. Pfister, *Quadratische Formen in beliebigen Körpern*, Invent. Math. 1 (1966), 116–132,
  DOI `10.1007/BF01389724`.
- J.-P. Serre, *Galois Cohomology*, Springer (1997), DOI `10.1007/978-3-642-59141-9`.
- T. Y. Lam, *Introduction to Quadratic Forms over Fields*, Graduate Studies in Mathematics 67,
  AMS (2004), DOI `10.1090/gsm/067`.
- P. Gille & T. Szamuely, *Central Simple Algebras and Galois Cohomology*, Cambridge University
  Press (2006), DOI `10.1017/CBO9780511607219`.
- S. Cernele & Z. Reichstein, *Essential dimension and error-correcting codes*, Pacific J. Math.
  279 (2015), no. 1–2, 155–179, DOI `10.2140/pjm.2015.279.155`.
- Z. Reichstein, *On the notion of essential dimension for algebraic groups*, Transform. Groups 5
  (2000), 265–304, DOI `10.1007/BF01679716`.
- S. A. Amitsur, *Generic Splitting Fields of Central Simple Algebras*, Ann. of Math. (2) 62
  (1955), 8–43, DOI `10.2307/2007098`.
- P. Roquette, *On the Galois cohomology of the projective linear group and its applications to
  the construction of generic splitting fields of algebras*, Math. Ann. 150 (1963), 411–439,
  DOI `10.1007/BF01357435`.
-/

public section

open CategoryTheory TauCeti TauCeti.Algebra PaperLib.Algebra
open PaperLib.AlgebraicGeometry PaperLib.HopfAlgebra
open scoped TensorProduct _root_.Quaternion

universe u

namespace PaperLib.RepresentationTheory.AlgebraicGroup.StrongIsotropyPillars

/-! ### 1. Semisimple Products, Type-$A$ Predicates, Base Cases & Sharpness Witnesses -/

section StandardAxioms

/-- Finite direct product `∏ i : Fin r, G i` in `SemisimpleCommHopfAlgCat k`, built recursively
from `trivialSemisimpleCommHopfAlg k` and `FiniteTypeCommHopfAlgCat.tensorProduct`. -/
@[expose] noncomputable def semisimpleFinProd (k : Type u) [Field k] :
    {r : ℕ} → (Fin r → SemisimpleCommHopfAlgCat.{u} k) → SemisimpleCommHopfAlgCat.{u} k
  | 0, _ => trivialSemisimpleCommHopfAlg k
  | _ + 1, G =>
      let head := G 0
      let tail := semisimpleFinProd k (Fin.tail G)
      ⟨FiniteTypeCommHopfAlgCat.tensorProduct head.obj tail.obj,
        TauCeti.semisimpleCommHopfAlgProperty.tensorProduct head.obj tail.obj
          head.property tail.property⟩

/-- Base case (`r = 0`): the empty product of semisimple groups is `trivialSemisimpleCommHopfAlg k`.
-/
@[simp]
theorem semisimpleFinProd_zero (k : Type u) [Field k]
    (G : Fin 0 → SemisimpleCommHopfAlgCat.{u} k) :
    semisimpleFinProd k G = trivialSemisimpleCommHopfAlg k := rfl

/-- A tuple of Brauer classes `x : Fin r → BrauerGroup K` is **admissible** for degrees
`n : Fin r → ℕ` and character relation submodule `M : Submodule ℤ (Fin r → ℤ)` (modeling
`H¹(K, G_C)` via Cernele–Reichstein–Vistoli) if `index (x j) ∣ n j` for every `j` and
`∏ j, x j ^ (k j) = 1` for every `k ∈ M`. -/
def IsAdmissibleTypeATuple (K : Type u) [Field K] {r : ℕ} (n : Fin r → ℕ)
    (M : Submodule ℤ (Fin r → ℤ)) (x : Fin r → BrauerGroup.{u, u} K) : Prop :=
  (∀ j : Fin r, PaperLib.BrauerGroup.index (x j) ∣ n j) ∧
    ∀ k ∈ M, ∏ j : Fin r, x j ^ (k j) = 1

/-- Characterization of `IsAdmissibleTypeATuple`. -/
theorem isAdmissibleTypeATuple_iff (K : Type u) [Field K] {r : ℕ} (n : Fin r → ℕ)
    (M : Submodule ℤ (Fin r → ℤ)) (x : Fin r → BrauerGroup.{u, u} K) :
    IsAdmissibleTypeATuple K n M x ↔
      (∀ j : Fin r, PaperLib.BrauerGroup.index (x j) ∣ n j) ∧
        ∀ k ∈ M, ∏ j : Fin r, x j ^ (k j) = 1 := Iff.rfl

/-- An admissible Type-$A$ tuple `x : Fin r → BrauerGroup K` is **anisotropic** if every factor
attains full Schur index `index (x j) = n j` (i.e. every `A_j` is a division algebra). -/
def IsTypeATupleAnisotropic {K : Type u} [Field K] {r : ℕ} (n : Fin r → ℕ)
    (x : Fin r → BrauerGroup.{u, u} K) : Prop :=
  ∀ j : Fin r, PaperLib.BrauerGroup.index (x j) = n j

/-- Characterization of `IsTypeATupleAnisotropic`. -/
theorem isTypeATupleAnisotropic_iff {K : Type u} [Field K] {r : ℕ} (n : Fin r → ℕ)
    (x : Fin r → BrauerGroup.{u, u} K) :
    IsTypeATupleAnisotropic n x ↔ ∀ j : Fin r, PaperLib.BrauerGroup.index (x j) = n j := Iff.rfl

/-- Arithmetic isotropy witness condition for split Type-$A$ central quotients: there exist
`j : Fin r` and `k ∈ M` such that
`n j ∤ (n j / gcd |1 + k j| (n j)) * ∏_{s ≠ j} (n s / gcd |k s| (n s))`. -/
private def HasTypeAIsotropyWitness {r : ℕ} (n : Fin r → ℕ) (M : Submodule ℤ (Fin r → ℤ)) :
    Prop :=
  ∃ j : Fin r, ∃ k ∈ M,
    ¬ (n j ∣ (n j / Nat.gcd (1 + k j).natAbs (n j)) *
        ∏ s ∈ Finset.univ.erase j, n s / Nat.gcd (k s).natAbs (n s))

/-- Characterization of `HasTypeAIsotropyWitness`. -/
private theorem hasTypeAIsotropyWitness_iff {r : ℕ} (n : Fin r → ℕ)
    (M : Submodule ℤ (Fin r → ℤ)) :
    HasTypeAIsotropyWitness n M ↔
      ∃ j : Fin r, ∃ k ∈ M,
        ¬ (n j ∣ (n j / Nat.gcd (1 + k j).natAbs (n j)) *
            ∏ s ∈ Finset.univ.erase j, n s / Nat.gcd (k s).natAbs (n s)) := Iff.rfl

/-- Arithmetic negation of `HasTypeAIsotropyWitness`. -/
private theorem not_hasTypeAIsotropyWitness_iff {r : ℕ} (n : Fin r → ℕ)
    (M : Submodule ℤ (Fin r → ℤ)) :
    ¬ HasTypeAIsotropyWitness n M ↔
      ∀ j : Fin r, ∀ k ∈ M,
        n j ∣ (n j / Nat.gcd (1 + k j).natAbs (n j)) *
          ∏ s ∈ Finset.univ.erase j, n s / Nat.gcd (k s).natAbs (n s) := by
  rw [hasTypeAIsotropyWitness_iff]; push Not; rfl

/-- Base case (`M = ⊥`): the product `∏ PGL_{n j}` (`∀ j, 0 < n j`) never satisfies
`HasTypeAIsotropyWitness`. -/
private theorem not_hasTypeAIsotropyWitness_bot {r : ℕ} (n : Fin r → ℕ) (hn : ∀ j, 0 < n j) :
    ¬ HasTypeAIsotropyWitness n (⊥ : Submodule ℤ (Fin r → ℤ)) := by
  rw [not_hasTypeAIsotropyWitness_iff]
  intro j k hk
  rw [Submodule.mem_bot] at hk
  subst hk
  have htail : (∏ s ∈ Finset.univ.erase j, n s / Nat.gcd (0 : ℤ).natAbs (n s)) = 1 :=
    Finset.prod_eq_one fun s _ ↦ by simp [Nat.div_self (hn s)]
  simp only [Pi.zero_apply, add_zero, Int.natAbs_one, Nat.gcd_one_left, Nat.div_one, htail,
    mul_one, dvd_refl]

/-- Nontrivial base case (`(p, p^2)` with `M = span_ℤ {![1, -1]}`): `HasTypeAIsotropyWitness`
holds for every prime `p`. -/
private theorem exists_typeAIsotropyWitness_two_four {p : ℕ} (hp : p.Prime) :
    HasTypeAIsotropyWitness ![p, p ^ 2]
      (Submodule.span ℤ ({(![(1 : ℤ), -1] : Fin 2 → ℤ)} : Set (Fin 2 → ℤ))) := by
  refine ⟨1, ![(1 : ℤ), -1], Submodule.subset_span (Set.mem_singleton _), ?_⟩
  have herase : (Finset.univ.erase (1 : Fin 2)) = ({0} : Finset (Fin 2)) := by decide
  rw [herase, Finset.prod_singleton]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_neg_cancel, Int.natAbs_zero,
    Nat.gcd_zero_left, Nat.div_self (pow_pos hp.pos 2), Int.natAbs_one, Nat.gcd_one_left,
    Nat.div_one, one_mul]
  intro hdvd
  have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hdvd
  have hgt : p < p ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_right hp.pos hp.one_lt
  omega

/-- Under standard Lean axioms, witness over `ℝ` for `IsAdmissibleTypeATuple` and
`IsTypeATupleAnisotropic`:
for `n = ![2, 4]`, `M = span {![1, -1]}`, `([ℍ[ℝ]], [ℍ[ℝ]])` is admissible and non-anisotropic,
whereas `![[ℍ[ℝ]]]` is admissible and anisotropic for `![2]`, `⊥`. -/
private theorem witness_typeA_admissible_two_four :
    let M : Submodule ℤ (Fin 2 → ℤ) :=
      Submodule.span ℤ ({(![(1 : ℤ), -1] : Fin 2 → ℤ)} : Set (Fin 2 → ℤ))
    let q : BrauerGroup.{0, 0} ℝ := TauCeti.BrauerGroup.mk (CSA.of ℝ ℍ[ℝ])
    IsAdmissibleTypeATuple ℝ ![2, 4] M (fun _ ↦ q) ∧
      ¬ IsTypeATupleAnisotropic ![2, 4] (fun _ ↦ q) ∧
      IsAdmissibleTypeATuple ℝ ![2] (⊥ : Submodule ℤ (Fin 1 → ℤ)) ![q] ∧
      IsTypeATupleAnisotropic ![2] ![q] := by
  intro M q
  have hidx_q : PaperLib.BrauerGroup.index q = 2 := PaperLib.BrauerGroup.index_mk_real_quaternion
  refine ⟨⟨fun j ↦ by fin_cases j <;> simp [hidx_q], fun k hk ↦ ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hk
    rw [Fin.prod_univ_two]
    simp [zpow_neg]
  · intro hani; have h2 := hani 1; simp [hidx_q] at h2
  · exact ⟨fun j ↦ by fin_cases j; simp [hidx_q],
      fun k hk ↦ by rw [Submodule.mem_bot] at hk; subst hk; simp⟩
  · intro j; fin_cases j; exact hidx_q

/-- Hypothesis-sharpness counterexample (non-squarefree Type-$A$ failure of simple quotient
descent): for `n = ![2, 4]`, neither simple quotient `SL_2 / μ_2` nor `SL_4 / μ_2` admits a prime
`q ∣ n_i` with `¬ q ∣ 2`. -/
theorem not_example_two_four_hasSimpleQuotient :
    (¬ ∃ q : ℕ, q.Prime ∧ q ∣ 2 ∧ ¬ q ∣ 2) ∧
      (¬ ∃ q : ℕ, q.Prime ∧ q ∣ 4 ∧ ¬ q ∣ 2) := by
  refine ⟨fun ⟨_, _, hq2, hnq⟩ ↦ hnq hq2, fun ⟨q, hq, hq4, hnq⟩ ↦ ?_⟩
  exact hnq (hq.dvd_of_dvd_pow (show q ∣ 2 ^ 2 from hq4))

/-- Hypothesis-sharpness counterexample over `ℝ` (under standard Lean axioms): `SO₁₀` is not
strongly isotropic because `ℍ[ℝ]` has nontrivial Brauer class
`quaternionClass (-1) (-1) ≠ 1`. -/
theorem not_isSO10StronglyIsotropic_real : ¬ IsSO10StronglyIsotropic ℝ := by
  refine not_isSO10StronglyIsotropic_of_quaternionClass_ne_one (k := ℝ) (a := -1) (b := -1) ?_
  rw [TauCeti.BrauerGroup.quaternionClass_def]
  exact TauCeti.Quaternion.mk_ne_one

/-- Hypothesis-sharpness counterexample over `ℝ` (under standard Lean axioms): `Sp(ℍ[ℝ], σ)` is
not strongly isotropic because `involutionIndex ℝ ℍ[ℝ] = {0}`. -/
theorem not_isSpAStronglyIsotropic_real_quaternion : ¬ IsSpAStronglyIsotropic ℝ ℍ[ℝ] := by
  intro hsp
  let e : (ℝ ⊗[ℝ] ℍ[ℝ]) ≃⋆ₐ[ℝ] ℍ[ℝ] :=
    StarAlgEquiv.ofAlgEquiv (_root_.Algebra.TensorProduct.lid ℝ ℍ[ℝ]) fun x ↦ by
      induction x using TensorProduct.inductionOn with
      | tmul c q =>
        change star c • star q = star (c • q)
        simp [star_smul, star_trivial]
      | add u v hu hv => rw [map_add, star_add, star_add, map_add, hu, hv]
  have h1 : IsSymplecticInvolution ℝ (ℝ ⊗[ℝ] ℍ[ℝ]) :=
    (isSymplecticInvolution_congr e).mpr isSymplecticInvolution_real_quaternion
  obtain ⟨r, hr, hr_pos⟩ := hsp.2 ℝ h1
  have hinv : involutionIndex ℝ (ℝ ⊗[ℝ] ℍ[ℝ]) = {0} := by
    rw [involutionIndex_congr e, involutionIndex_eq_singleton_zero_of_noZeroDivisors]
  rw [hinv, Set.mem_singleton_iff] at hr
  omega

section StarHelpers
attribute [local instance] starRingOfComm
local instance instTrivialStar {R : Type*} [CommSemiring R] : TrivialStar R := ⟨fun _ ↦ rfl⟩

/-- Hypothesis-sharpness counterexample over `ℝ` (under standard Lean axioms):
`GL_2 / μ_2 = PGL_2` is not strongly isotropic (`not_isGLnDModMuDStronglyIsotropic`), witnessed
by `A = ℍ[ℝ]`. -/
theorem not_isGLnDModMuDStronglyIsotropic_two_two_real :
    ¬ IsGLnDModMuDStronglyIsotropic ℝ ℝ 2 2 := by
  intro hgl
  have hidxQ : TauCeti.Algebra.index ℝ ℍ[ℝ] = 2 := by
    rw [TauCeti.Algebra.index_eq_deg_of_divisionRing]
    exact TauCeti.Algebra.deg_eq_of_finrank_eq_sq
      (by rw [_root_.Quaternion.finrank_eq_four]; norm_num)
  have hdeg : deg ℝ ℍ[ℝ] = 2 * deg ℝ ℝ := by
    rw [← index_eq_deg_of_divisionRing ℍ[ℝ], hidxQ, deg_self, mul_one]
  have hbase : brauerClass ℝ ℝ = 1 := TauCeti.BrauerGroup.mk_base
  have hpow : (brauerClass ℝ ℍ[ℝ] *
      (TauCeti.BrauerGroup.baseChange ℝ ℝ (brauerClass ℝ ℝ))⁻¹) ^ 2 = 1 := by
    rw [hbase, map_one, inv_one, mul_one]
    change (TauCeti.BrauerGroup.mk (CSA.of ℝ ℍ[ℝ])) ^ 2 = 1
    exact TauCeti.Quaternion.orderOf_mk_eq_two ▸ pow_orderOf_eq_one _
  have hne := hgl ℝ ℍ[ℝ] hdeg hpow
  have hidxR :
      PaperLib.BrauerGroup.index (TauCeti.BrauerGroup.baseChange ℝ ℝ (brauerClass ℝ ℝ)) = 1 := by
    rw [hbase, map_one, PaperLib.BrauerGroup.index_one]
  apply hne
  rw [hidxQ, hidxR, Nat.gcd_one_right, one_mul]

/-- Hypothesis-sharpness counterexample over `ℝ` (under standard Lean axioms): the outer unitary
algebra `ℂ / ℝ` (`B = ℂ`) is not strongly isotropic (`involutionIndex ℂ ℂ = {0}`). -/
theorem not_isOuterTypeAStronglyIsotropic_complex_real :
    ¬ IsOuterTypeAStronglyIsotropic ℝ ℂ ℂ Complex.conjAe 1 := by
  intro houter
  let K := AlgebraicClosure ℝ
  let φ : ℂ →ₐ[ℝ] K := IsAlgClosed.lift
  have hdeg : deg K K = deg ℂ ℂ := by simp [deg_self]
  have hpow :
      (let _ : Algebra ℂ K := φ.toRingHom.toAlgebra
      (brauerClass K K * (TauCeti.BrauerGroup.baseChange ℂ K (brauerClass ℂ ℂ))⁻¹) ^ 1 = 1) := by
    have _ : Subsingleton (BrauerGroup.{0, 0} K) :=
      TauCeti.subsingleton_brauerGroup_of_isAlgClosed K
    exact Subsingleton.elim _ _
  have hlt := houter.2.2 K φ K hdeg hpow
  rw [TauCeti.Algebra.index_eq_one_of_isAlgClosed, deg_self] at hlt
  omega

/-- Non-degenerate hypothesis-sharpness counterexample over `ℝ` in the `2 ≤ l` (`deg = 3`) regime
(under standard Lean axioms): `(M₃(ℂ), (·)ᴴ)` over `ℂ / ℝ` fails `IsOuterTypeAStronglyIsotropic`
for every `d : ℕ` because its conjugate-transpose involution is positive-definite. -/
theorem not_isOuterTypeAStronglyIsotropic_matrix_three_complex_real (d : ℕ) :
    ¬ IsOuterTypeAStronglyIsotropic ℝ ℂ (Matrix (Fin 3) (Fin 3) ℂ) Complex.conjAe d := by
  intro houter
  let e : (ℝ ⊗[ℝ] ℂ) ≃ₐ[ℝ] ℂ := _root_.Algebra.TensorProduct.lid ℝ ℂ
  have hι :
      e.symm.trans ((AlgEquiv.ofRingEquiv
        (f := (_root_.Algebra.TensorProduct.congr (AlgEquiv.refl : ℝ ≃ₐ[ℝ] ℝ)
          Complex.conjAe).toRingEquiv)
        (fun c ↦ by simp)).trans e) = Complex.conjAe := by
    ext z
    change e (1 ⊗ₜ[ℝ] Complex.conjAe z) = Complex.conjAe z
    simp [e]
  have hunit : IsUnitaryInvolution ℝ ℂ
      (e.symm.trans ((AlgEquiv.ofRingEquiv
        (f := (_root_.Algebra.TensorProduct.congr (AlgEquiv.refl : ℝ ≃ₐ[ℝ] ℝ)
          Complex.conjAe).toRingEquiv)
        (fun c ↦ by simp)).trans e))
      (Matrix (Fin 3) (Fin 3) ℂ) := by
    rw [hι]; exact PaperLib.Algebra.instIsUnitaryInvolutionComplexMatrix 3
  have hbr : brauerClass ℂ (Matrix (Fin 3) (Fin 3) ℂ) = 1 := by
    change TauCeti.BrauerGroup.mk (CSA.matrix (CSA.of ℂ ℂ) 3) = 1
    rw [TauCeti.BrauerGroup.mk_matrix, TauCeti.BrauerGroup.mk_base]
  obtain ⟨r, hr, hr_pos⟩ := houter.2.1 ℝ ℂ e (Matrix (Fin 3) (Fin 3) ℂ) hunit rfl (by
    dsimp only
    rw [hbr, map_one, inv_one, mul_one, one_pow])
  let h1 : Fin 3 → ℂˣ := fun _ ↦ 1
  have hh1 : ∀ i : Fin 3, star (h1 i : ℂ) = (h1 i : ℂ) := fun _ ↦ by simp [h1]
  have haniso : ∀ v : Fin 3 → ℂ, (∑ i, star (v i) * (h1 i : ℂ) * v i = 0) → v = 0 := by
    intro v hv
    have hre : ∑ i : Fin 3, Complex.normSq (v i) = 0 := by
      have h0 := congrArg Complex.re hv
      rw [Complex.re_sum] at h0
      simp only [h1, Units.val_one, mul_one, Complex.zero_re] at h0
      refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) h0
      change Complex.normSq (v i) = ((starRingEnd ℂ) (v i) * v i).re
      rw [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    ext i
    exact Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ Complex.normSq_nonneg (v j)).mp hre i
        (Finset.mem_univ i))
  have hinv_diag :
      (let _ := PaperLib.Matrix.hermitianDiagStarRing h1 hh1;
        involutionIndex ℂ (Matrix (Fin 3) (Fin 3) ℂ)) = {0} :=
    involutionIndex_matrix_hermitianDiag_eq_zero_of_anisotropic ℂ h1 hh1 haniso
  have hinv_eq : involutionIndex ℂ (Matrix (Fin 3) (Fin 3) ℂ) = {0} := by
    let instDiag : StarRing (Matrix (Fin 3) (Fin 3) ℂ) :=
      PaperLib.Matrix.hermitianDiagStarRing h1 hh1
    have hcongr := @involutionIndex_congr ℂ (Matrix (Fin 3) (Fin 3) ℂ) (Matrix (Fin 3) (Fin 3) ℂ)
      _ _ _ Matrix.instStarRing _ _ instDiag
      (@StarAlgEquiv.ofAlgEquiv ℂ (Matrix (Fin 3) (Fin 3) ℂ) (Matrix (Fin 3) (Fin 3) ℂ)
        _ _ _ _ _ Matrix.instStarRing.toStar instDiag.toStar (AlgEquiv.refl) fun X ↦ by
          dsimp only [AlgEquiv.coe_refl, id_eq]
          rw [show @Star.star _ instDiag.toStar X = PaperLib.Matrix.hermitianDiagStar h1 X from
            PaperLib.Matrix.hermitianDiagStarRing_star h1 hh1 X]
          ext i j
          simp [PaperLib.Matrix.hermitianDiagStar_apply, h1])
    exact hcongr.trans hinv_diag
  rw [hinv_eq, Set.mem_singleton_iff] at hr
  omega

end StarHelpers

section BaseChangeStrongIsotropy

@[instance_reducible]
private noncomputable def restrictComoduleAlgebra {k L H T : Type u} [Field k] [Field L]
    [Algebra k L] [CommRing H] [HopfAlgebra k H] [CommRing T] [Algebra L T] [Algebra k T]
    [IsScalarTower k L T] [TauCeti.ComoduleAlgebra L (L ⊗[k] H) T] :
    TauCeti.ComoduleAlgebra k H T :=
  let instCom : TauCeti.Comodule k H T :=
    TauCeti.Comodule.restrictScalars (R := k) (A := L) (C := H)
  let eT : T ⊗[L] (L ⊗[k] H) ≃ₐ[T] T ⊗[k] H := Algebra.TensorProduct.cancelBaseChange k L T T H
  let coactFun : T →ₐ[k] T ⊗[k] H :=
    (eT.toAlgHom.restrictScalars k).comp
      ((TauCeti.ComoduleAlgebra.coactAlgHom L (L ⊗[k] H) T).restrictScalars k)
  have hco : ∀ a : T, instCom.coact a = coactFun a := fun a ↦ by
    dsimp only [instCom, coactFun, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      AlgHom.coe_ofClass]
    rw [TauCeti.Comodule.restrictScalars_coact, TauCeti.Comodule.restrictScalarsCoact_apply,
      TauCeti.ComoduleAlgebra.coactAlgHom_apply]
    generalize TauCeti.Comodule.coact (R := L) (C := L ⊗[k] H) a = u
    induction u using TensorProduct.inductionOn with
    | tmul c x =>
      induction x using TensorProduct.inductionOn with
      | tmul l h =>
        dsimp only [eT]; rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul]
        change (l • c) ⊗ₜ[k] h = eT (c ⊗ₜ[L] (l ⊗ₜ[k] h))
        rw [Algebra.TensorProduct.cancelBaseChange_tmul]
      | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]
    | add u v hu hv => simp only [map_add, hu, hv]
  { toComodule := instCom
    coact_one := by change instCom.coact 1 = 1; rw [hco]; exact map_one coactFun
    coact_mul := fun x y ↦ by
      change instCom.coact (x * y) = instCom.coact x * instCom.coact y
      rw [hco, hco, hco]; exact map_mul coactFun x y }

/-! ### Base-change invariance of strong isotropy -/

private lemma algebra_eq_of_isScalarTower {K T : Type u} [Field K] [CommRing T]
    (instBase instAlg : Algebra K T)
    (htow : @IsScalarTower K K T _ instAlg.toSMul instBase.toSMul) : instAlg = instBase := by
  refine Algebra.algebra_ext instAlg instBase fun c ↦ ?_
  have h1 := htow.smul_assoc c (1 : K) (1 : T)
  rw [show c • (1 : K) = c from mul_one c, @Algebra.smul_def K T _ _ instAlg c 1,
    @Algebra.smul_def K T _ _ instAlg 1 1, map_one, one_mul, mul_one,
    @Algebra.smul_def K T _ _ instBase c 1, mul_one] at h1
  exact h1

private lemma isHopfGaloisOver_of_algebra_eq {K Q₁ T : Type u} [Field K]
    [CommRing Q₁] [HopfAlgebra K Q₁] [CommRing T]
    (instBase instAlg : Algebra K T)
    (htow : @IsScalarTower K K T _ instAlg.toSMul instBase.toSMul)
    (instCom : @TauCeti.ComoduleAlgebra K Q₁ T _ _ _ _ instBase)
    (hgal : @PaperLib.ComoduleAlgebra.IsHopfGaloisOver K Q₁ K T _ _ _ _ _ _
      instBase instAlg htow instCom) :
    let _ := instBase; let _ := instCom; PaperLib.ComoduleAlgebra.IsHopfGaloisOver K Q₁ K T := by
  have halg : instAlg = instBase := algebra_eq_of_isScalarTower instBase instAlg htow
  subst halg; exact hgal

private noncomputable def corestrictTorsorCarrier {K Q₁ Q₂ : Type u} [Field K]
    [CommRing Q₁] [HopfAlgebra K Q₁] [CommRing Q₂] [HopfAlgebra K Q₂]
    (T₀ : HopfGaloisTorsor K Q₁ K) (f : Q₁ →ₐc[K] Q₂) (g : Q₂ →ₐc[K] Q₁)
    (hfg : ∀ q, f (g q) = q) (hgf : ∀ q, g (f q) = q) : HopfGaloisTorsor K Q₂ K :=
  let _ := T₀.commRing; let _ := T₀.algebraBase
  have hgal0 : (let _ := T₀.comoduleAlgebra
      PaperLib.ComoduleAlgebra.IsHopfGaloisOver K Q₁ K T₀.carrier) :=
    isHopfGaloisOver_of_algebra_eq T₀.algebraBase T₀.algebra T₀.isScalarTower
      T₀.comoduleAlgebra T₀.isHopfGaloisOver
  let g0 : T₀.carrier ⊗[K] T₀.carrier →ₐ[T₀.carrier] T₀.carrier ⊗[K] Q₁ :=
    let _ := T₀.comoduleAlgebra
    TauCeti.ComoduleAlgebra.galoisMap K hgal0.algebraMap_mem_coinvariants
  let instCore : TauCeti.ComoduleAlgebra K Q₂ T₀.carrier :=
    let _ := T₀.comoduleAlgebra; TauCeti.ComoduleAlgebra.Corestrict f
  let mapQ : T₀.carrier ⊗[K] Q₁ →ₐ[K] T₀.carrier ⊗[K] Q₂ :=
    Algebra.TensorProduct.map (AlgHom.id K T₀.carrier) f.toAlgHom
  let mapQ_inv : T₀.carrier ⊗[K] Q₂ →ₐ[K] T₀.carrier ⊗[K] Q₁ :=
    Algebra.TensorProduct.map (AlgHom.id K T₀.carrier) g.toAlgHom
  have hbij : Function.Bijective mapQ := by
    refine Function.bijective_iff_has_inverse.mpr ⟨mapQ_inv, fun z ↦ ?_, fun z ↦ ?_⟩
    · induction z using TensorProduct.inductionOn with
      | tmul c q => simp [mapQ, mapQ_inv, hgf]
      | add u v hu hv => simp only [map_add, hu, hv]
    · induction z using TensorProduct.inductionOn with
      | tmul c q => simp [mapQ, mapQ_inv, hfg]
      | add u v hu hv => simp only [map_add, hu, hv]
  have hmem : ∀ c : K, algebraMap K T₀.carrier c ∈
      (let _ := instCore; TauCeti.ComoduleAlgebra.coinvariants K Q₂ T₀.carrier) := fun c ↦ by
    let _ := instCore
    rw [TauCeti.ComoduleAlgebra.mem_coinvariants, TauCeti.ComoduleAlgebra.corestrict_coact_apply,
      TauCeti.ComoduleAlgebra.mem_coinvariants.mp (hgal0.algebraMap_mem_coinvariants c)]
    simp
  have hgalBij : Function.Bijective
      (let _ := instCore; TauCeti.ComoduleAlgebra.galoisMap K hmem) := by
    let _ := instCore
    have hfac : ∀ z : T₀.carrier ⊗[K] T₀.carrier,
        TauCeti.ComoduleAlgebra.galoisMap K hmem z = mapQ (g0 z) := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul x y =>
        rw [TauCeti.ComoduleAlgebra.galoisMap_tmul,
          let _ := T₀.comoduleAlgebra; TauCeti.ComoduleAlgebra.galoisMap_tmul]
        change (x ⊗ₜ[K] 1) * instCore.toComodule.coact y =
          mapQ ((x ⊗ₜ[K] 1) * T₀.comoduleAlgebra.toComodule.coact y)
        rw [TauCeti.ComoduleAlgebra.corestrict_coact_apply, map_mul]; congr 1; simp [mapQ]
      | add u v hu hv => simp only [map_add, hu, hv]
    rw [show ⇑(TauCeti.ComoduleAlgebra.galoisMap K hmem) = fun z ↦ mapQ (g0 z) from funext hfac]
    exact hbij.comp hgal0.bijective_galoisMap
  { carrier := T₀.carrier, commRing := T₀.commRing, algebraBase := T₀.algebraBase
    algebra := T₀.algebraBase, isScalarTower := inferInstance, comoduleAlgebra := instCore
    isHopfGaloisOver :=
      { faithfullyFlat := hgal0.faithfullyFlat, algebraMap_mem_coinvariants := hmem
        bijective_galoisMap := hgalBij } }

private theorem corestrictTorsorCarrier_coact {K Q₁ Q₂ : Type u} [Field K]
    [CommRing Q₁] [HopfAlgebra K Q₁] [CommRing Q₂] [HopfAlgebra K Q₂]
    (T₀ : HopfGaloisTorsor K Q₁ K)
    (f : Q₁ →ₐc[K] Q₂) (g : Q₂ →ₐc[K] Q₁)
    (hfg : ∀ q, f (g q) = q) (hgf : ∀ q, g (f q) = q) (y : T₀.carrier) :
    (let _ := T₀.commRing; let _ := T₀.algebraBase
      (corestrictTorsorCarrier T₀ f g hfg hgf).comoduleAlgebra.toComodule.coact y) =
      (let _ := T₀.commRing; let _ := T₀.algebraBase
        Algebra.TensorProduct.map (AlgHom.id K T₀.carrier) f.toAlgHom
          (T₀.comoduleAlgebra.toComodule.coact y)) := by
  let _ := T₀.commRing; let _ := T₀.algebraBase; let _ := T₀.comoduleAlgebra
  exact TauCeti.ComoduleAlgebra.corestrict_coact_apply f y

private lemma baseChange_coactReduction_eq {k L K H T_carrier T₀_carrier : Type u}
    [Field k] [Field L] [Algebra k L] [Field K] [Algebra L K]
    (instAlgkK : Algebra k K) (instTowKLK : @IsScalarTower k L K _ _ instAlgkK.toSMul)
    [CommRing H] [HopfAlgebra k H]
    [CommRing T_carrier] (instAlgLT : Algebra L T_carrier) (instAlgKT : Algebra K T_carrier)
    (instTowLKT : @IsScalarTower L K T_carrier _ instAlgKT.toSMul instAlgLT.toSMul)
    (instAlgkT : Algebra k T_carrier)
    (instTowkKT : @IsScalarTower k K T_carrier instAlgkK.toSMul instAlgKT.toSMul instAlgkT.toSMul)
    (instTowkLT : @IsScalarTower k L T_carrier _ instAlgLT.toSMul instAlgkT.toSMul)
    [CommRing T₀_carrier] [Algebra K T₀_carrier]
    (π : let _ := instAlgKT; T_carrier →ₐ[K] T₀_carrier)
    (J : HopfIdeal K
      (@TauCeti.CommHopfAlgCat.baseChange k K _ _ instAlgkK (_root_.CommHopfAlgCat.of k H)))
    (I : HopfIdeal K
      (TauCeti.CommHopfAlgCat.baseChange (K := K) (_root_.CommHopfAlgCat.of L (L ⊗[k] H))))
    (qinv : _root_.CommHopfAlgCat.quotient
        (@TauCeti.CommHopfAlgCat.baseChange k K _ _ instAlgkK
          (_root_.CommHopfAlgCat.of k H)) J →ₐc[K]
      _root_.CommHopfAlgCat.quotient
        (TauCeti.CommHopfAlgCat.baseChange (K := K) (_root_.CommHopfAlgCat.of L (L ⊗[k] H))) I)
    (hqinv : ∀ h : H,
      qinv ((_root_.CommHopfAlgCat.mkQuotient
          (@TauCeti.CommHopfAlgCat.baseChange k K _ _ instAlgkK (_root_.CommHopfAlgCat.of k H))
          J).hom ((1 : K) ⊗ₜ[k] h)) =
        (_root_.CommHopfAlgCat.mkQuotient
          (TauCeti.CommHopfAlgCat.baseChange (K := K) (_root_.CommHopfAlgCat.of L (L ⊗[k] H)))
          I).hom ((1 : K) ⊗ₜ[L] ((1 : L) ⊗ₜ[k] h)))
    (u : let _ := instAlgLT; T_carrier ⊗[L] (L ⊗[k] H)) :
    let _ := instAlgkK; let _ := instTowKLK; let _ := instAlgLT; let _ := instAlgKT
    let _ := instTowLKT; let _ := instAlgkT; let _ := instTowkKT; let _ := instTowkLT
    let eT : T_carrier ⊗[L] (L ⊗[k] H) ≃ₐ[T_carrier] T_carrier ⊗[k] H :=
      Algebra.TensorProduct.cancelBaseChange k L T_carrier T_carrier H
    Algebra.TensorProduct.map (AlgHom.id K T₀_carrier) qinv.toAlgHom
        (coactReductionTargetMap π J (eT u)) =
      coactReductionTargetMap π I u := by
  let _ := instAlgkK; let _ := instTowKLK; let _ := instAlgLT; let _ := instAlgKT
  let _ := instTowLKT; let _ := instAlgkT; let _ := instTowkKT; let _ := instTowkLT
  let HK_k := TauCeti.CommHopfAlgCat.baseChange (K := K) (_root_.CommHopfAlgCat.of k H)
  let HK_L := TauCeti.CommHopfAlgCat.baseChange (K := K) (_root_.CommHopfAlgCat.of L (L ⊗[k] H))
  let eT : T_carrier ⊗[L] (L ⊗[k] H) ≃ₐ[T_carrier] T_carrier ⊗[k] H :=
    Algebra.TensorProduct.cancelBaseChange k L T_carrier T_carrier H
  let fL : T_carrier ⊗[L] (L ⊗[k] H) →+* T₀_carrier ⊗[K] (_root_.CommHopfAlgCat.quotient HK_L I) :=
    (Algebra.TensorProduct.map (AlgHom.id K T₀_carrier) qinv.toAlgHom).toRingHom.comp
      ((coactReductionTargetMap π J).comp eT.toAlgHom.toRingHom)
  let fR : T_carrier ⊗[L] (L ⊗[k] H) →+* T₀_carrier ⊗[K] (_root_.CommHopfAlgCat.quotient HK_L I) :=
    coactReductionTargetMap π I
  change fL u = fR u
  induction u using TensorProduct.inductionOn with
  | tmul b x =>
    induction x using TensorProduct.inductionOn with
    | tmul l h =>
      have hfL : fL (b ⊗ₜ[L] (l ⊗ₜ[k] h)) =
          (π (l • b)) ⊗ₜ[K]
            qinv ((_root_.CommHopfAlgCat.mkQuotient HK_k J).hom ((1 : K) ⊗ₜ[k] h)) := by
        change Algebra.TensorProduct.map (AlgHom.id K T₀_carrier) qinv.toAlgHom
            (coactReductionTargetMap π J (eT (b ⊗ₜ[L] (l ⊗ₜ[k] h)))) = _
        have heT : eT (b ⊗ₜ[L] (l ⊗ₜ[k] h)) = (l • b) ⊗ₜ[k] h :=
          Algebra.TensorProduct.cancelBaseChange_tmul k L T_carrier T_carrier H b l h
        rw [heT, coactReductionTargetMap_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
        rfl
      have hfR : fR (b ⊗ₜ[L] (l ⊗ₜ[k] h)) =
          (π b) ⊗ₜ[K] (_root_.CommHopfAlgCat.mkQuotient HK_L I).hom
            ((1 : K) ⊗ₜ[L] (l ⊗ₜ[k] h)) :=
        coactReductionTargetMap_tmul π I b (l ⊗ₜ[k] h)
      rw [hfL, hfR, hqinv h]
      have htmulL : ((1 : K) ⊗ₜ[L] (l ⊗ₜ[k] h) : HK_L) =
          algebraMap L K l • ((1 : K) ⊗ₜ[L] ((1 : L) ⊗ₜ[k] h)) := by
        rw [show (l ⊗ₜ[k] h : L ⊗[k] H) = l • ((1 : L) ⊗ₜ[k] h) from by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
          TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul K l]
      have hπ_smul : π (l • b) = algebraMap L K l • π b := by
        rw [← IsScalarTower.algebraMap_smul K l b, map_smul]
      rw [hπ_smul, htmulL, map_smul, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
    | add v w hv hw => rw [TensorProduct.tmul_add, map_add, map_add, hv, hw]
  | add v w hv hw => rw [map_add, map_add, hv, hw]

/-- Under standard Lean axioms, scalar-extension preservation of strong isotropy: if
`H : SemisimpleCommHopfAlgCat k` is strongly isotropic over `k` and `L / k` is a field extension
for which `L ⊗[k] H` is semisimple, then `L ⊗[k] H` is strongly isotropic over `L`. -/
theorem isStronglyIsotropicGroup_baseChange (k L : Type u) [Field k] [Field L] [Algebra k L]
    (H : SemisimpleCommHopfAlgCat.{u} k)
    (hssL : TauCeti.semisimpleCommHopfAlgProperty L
      (FiniteTypeCommHopfAlgCat.baseChange (K := L) H.obj)) :
    IsStronglyIsotropicGroup k H →
      IsStronglyIsotropicGroup L ⟨FiniteTypeCommHopfAlgCat.baseChange (K := L) H.obj, hssL⟩ := by
  intro hStrong
  rw [isStronglyIsotropicGroup_iff] at hStrong ⊢
  intro K _ _ α
  obtain ⟨T, rfl⟩ := HopfTorsorClass.exists_rep α
  let HL := FiniteTypeCommHopfAlgCat.baseChange (K := L) H.obj
  let instAlgK : Algebra k K := ((algebraMap L K).comp (algebraMap k L)).toAlgebra
  have instTowKLK : @IsScalarTower k L K _ _ instAlgK.toSMul :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let instAlgKT : Algebra K T.carrier := T.algebra
  let instAlgLT : Algebra L T.carrier := T.algebraBase
  have instTowLKT : @IsScalarTower L K T.carrier _ _ _ := T.isScalarTower
  let instAlgkT : Algebra k T.carrier :=
    ((algebraMap K T.carrier).comp (@algebraMap k K _ _ instAlgK)).toAlgebra
  have instTowkKT :
      @IsScalarTower k K T.carrier instAlgK.toSMul instAlgKT.toSMul instAlgkT.toSMul :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have instTowkLT : @IsScalarTower k L T.carrier _ _ instAlgkT.toSMul := by
    let _ := instAlgKT; let _ := instAlgLT; let _ := instTowLKT
    exact IsScalarTower.of_algebraMap_eq fun r ↦ by
      change algebraMap K T.carrier (algebraMap L K (algebraMap k L r)) =
        algebraMap L T.carrier (algebraMap k L r)
      rw [← IsScalarTower.algebraMap_apply L K T.carrier]
  let eT : T.carrier ⊗[L] HL.obj ≃ₐ[T.carrier] T.carrier ⊗[k] H.obj.obj :=
    let _ := instAlgLT; let _ := instAlgkT; let _ := instTowkLT
    Algebra.TensorProduct.cancelBaseChange k L T.carrier T.carrier H.obj.obj
  let instComodk : TauCeti.ComoduleAlgebra k H.obj.obj T.carrier :=
    @restrictComoduleAlgebra k L H.obj.obj T.carrier _ _ _ _ _ _ instAlgLT instAlgkT instTowkLT
      T.comoduleAlgebra
  have hcoact_eq : ∀ y : T.carrier,
      (let _ := instAlgkT; let _ := instComodk
      TauCeti.Comodule.coact (R := k) (C := H.obj.obj) y) =
        eT (TauCeti.Comodule.coact (R := L) (C := HL.obj) y) := by
    intro y
    dsimp only [instComodk, restrictComoduleAlgebra]
    rw [TauCeti.Comodule.restrictScalars_coact, TauCeti.Comodule.restrictScalarsCoact_apply]
    generalize TauCeti.Comodule.coact (R := L) (C := HL.obj) y = u
    induction u using TensorProduct.inductionOn with
    | tmul c x =>
      induction x using TensorProduct.inductionOn with
      | tmul l h =>
        dsimp only [eT]
        rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
          Algebra.TensorProduct.cancelBaseChange_tmul]
      | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]
    | add u v hu hv => simp only [map_add, hu, hv]
  have hmem : ∀ c : K, algebraMap K T.carrier c ∈
      (let _ := instAlgkT; let _ := instComodk
      TauCeti.ComoduleAlgebra.coinvariants k H.obj.obj T.carrier) := fun c ↦ by
    let _ := instAlgkT; let _ := instComodk
    rw [TauCeti.ComoduleAlgebra.mem_coinvariants, hcoact_eq,
      TauCeti.ComoduleAlgebra.mem_coinvariants.mp
        (T.isHopfGaloisOver.algebraMap_mem_coinvariants c)]
    change eT (algebraMap T.carrier (T.carrier ⊗[L] HL.obj) (algebraMap K T.carrier c)) = _
    rw [eT.commutes]; rfl
  have hbij : Function.Bijective
      (let _ := instAlgkT; let _ := instComodk; TauCeti.ComoduleAlgebra.galoisMap K hmem) := by
    have hfac : ∀ z : T.carrier ⊗[K] T.carrier,
        (let _ := instAlgkT; let _ := instComodk
        TauCeti.ComoduleAlgebra.galoisMap K hmem z) =
        eT (TauCeti.ComoduleAlgebra.galoisMap K
          T.isHopfGaloisOver.algebraMap_mem_coinvariants z) := by
      let _ := instAlgkT; let _ := instComodk
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul x y =>
        rw [TauCeti.ComoduleAlgebra.galoisMap_tmul, TauCeti.ComoduleAlgebra.galoisMap_tmul,
          hcoact_eq y, map_mul]
        congr 1
        change algebraMap T.carrier (T.carrier ⊗[k] H.obj.obj) x =
          eT (algebraMap T.carrier (T.carrier ⊗[L] HL.obj) x)
        exact (eT.commutes x).symm
      | add u v hu hv => simp only [map_add, hu, hv]
    rw [show (⇑(let _ := instAlgkT; let _ := instComodk
        TauCeti.ComoduleAlgebra.galoisMap K hmem)) =
        fun z ↦ eT (TauCeti.ComoduleAlgebra.galoisMap K
          T.isHopfGaloisOver.algebraMap_mem_coinvariants z) from funext hfac]
    exact eT.bijective.comp T.isHopfGaloisOver.bijective_galoisMap
  let T' : @HopfGaloisTorsor k H.obj.obj K _ _ _ _ instAlgK :=
    { carrier := T.carrier, commRing := T.commRing, algebraBase := instAlgkT, algebra := instAlgKT
      isScalarTower := instTowkKT, comoduleAlgebra := instComodk
      isHopfGaloisOver :=
        { faithfullyFlat := T.isHopfGaloisOver.faithfullyFlat
          algebraMap_mem_coinvariants := hmem, bijective_galoisMap := hbij } }
  obtain ⟨J, hJ_par, hJ_ne, hJ_red⟩ := @hStrong K _ instAlgK (HopfTorsorClass.mk T')
  rw [@HopfTorsorClass.admitsReductionTo_mk k H.obj.obj K _ _ _ _ instAlgK T' J] at hJ_red
  let eB : (FiniteTypeCommHopfAlgCat.baseChange (K := K) HL).obj ≃ₐc[K]
      (@FiniteTypeCommHopfAlgCat.baseChange k K _ _ instAlgK H.obj).obj :=
    @TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k L H.obj.obj K _ _ _ _
      instAlgK _ instTowKLK _ _
  let isoB : FiniteTypeCommHopfAlgCat.baseChange (K := K) HL ≅
      @FiniteTypeCommHopfAlgCat.baseChange k K _ _ instAlgK H.obj :=
    { hom := FiniteTypeCommHopfAlgCat.ofHom eB.toBialgHom
      inv := FiniteTypeCommHopfAlgCat.ofHom eB.symm.toBialgHom
      hom_inv_id := FiniteTypeCommHopfAlgCat.hom_ext (BialgHom.ext fun x ↦ eB.symm_apply_apply x)
      inv_hom_id := FiniteTypeCommHopfAlgCat.hom_ext (BialgHom.ext fun x ↦ eB.apply_symm_apply x) }
  let I : HopfIdeal K (FiniteTypeCommHopfAlgCat.baseChange (K := K) HL).obj :=
    J.comapOfSurjective eB.toBialgHom eB.surjective
  have hI_par : HopfIdeal.IsParabolic K (FiniteTypeCommHopfAlgCat.baseChange (K := K) HL).obj I :=
    (TauCeti.HopfIdeal.IsParabolic.comapOfIso_iff isoB J).mpr hJ_par
  have hI_ne : I ≠ ⊥ := fun hbot ↦ hJ_ne <| by
    ext y; constructor
    · intro hy
      obtain ⟨x, rfl⟩ := eB.surjective y
      have hxI : x ∈ I.toIdeal := TauCeti.HopfIdeal.mem_comapOfSurjective.mpr hy
      rw [hbot] at hxI
      have hx0 : x = 0 := Ideal.mem_bot.mp (TauCeti.HopfIdeal.mem_toIdeal.mp hxI)
      rw [hx0, map_zero]; exact (⊥ : HopfIdeal K _).toIdeal.zero_mem
    · intro hy
      rw [Ideal.mem_bot.mp (TauCeti.HopfIdeal.mem_toIdeal.mp hy)]; exact J.toIdeal.zero_mem
  obtain ⟨T₀, π, hπ⟩ := hJ_red
  let HK_L := TauCeti.CommHopfAlgCat.baseChange (K := K) (_root_.CommHopfAlgCat.of L HL.obj)
  let HK_k :=
    @TauCeti.CommHopfAlgCat.baseChange k K _ _ instAlgK (_root_.CommHopfAlgCat.of k H.obj.obj)
  let isoK : HK_L ≅ HK_k :=
    { hom := _root_.CommHopfAlgCat.ofHom eB.toBialgHom
      inv := _root_.CommHopfAlgCat.ofHom eB.symm.toBialgHom
      hom_inv_id := _root_.CommHopfAlgCat.hom_ext (BialgHom.ext fun x ↦ eB.symm_apply_apply x)
      inv_hom_id := _root_.CommHopfAlgCat.hom_ext (BialgHom.ext fun x ↦ eB.apply_symm_apply x) }
  let Q_I := _root_.CommHopfAlgCat.quotient HK_L I
  let Q_J := _root_.CommHopfAlgCat.quotient HK_k J
  let qIso : Q_I ≅ Q_J := TauCeti.CommHopfAlgCat.quotientIsoOfIso isoK J
  have hfg : ∀ q : Q_I, qIso.inv.hom (qIso.hom.hom q) = q := fun q ↦ by
    change (qIso.hom ≫ qIso.inv).hom q = q; rw [qIso.hom_inv_id]; rfl
  have hgf : ∀ q : Q_J, qIso.hom.hom (qIso.inv.hom q) = q := fun q ↦ by
    change (qIso.inv ≫ qIso.hom).hom q = q; rw [qIso.inv_hom_id]; rfl
  let T₀_I : HopfGaloisTorsor K Q_I K :=
    corestrictTorsorCarrier T₀ qIso.inv.hom qIso.hom.hom hfg hgf
  have hI_red : T.AdmitsReductionTo I := by
    let _ := T₀.algebraBase
    refine ⟨T₀_I, π, fun a ↦ ?_⟩
    have hcoactQ := corestrictTorsorCarrier_coact T₀ qIso.inv.hom qIso.hom.hom hfg hgf (π a)
    change T₀_I.comoduleAlgebra.toComodule.coact (π a) =
      coactReductionTargetMap π I (TauCeti.Comodule.coact (R := L) (C := HL.obj) a)
    rw [hcoactQ, hπ a, hcoact_eq a]
    refine baseChange_coactReduction_eq instAlgK instTowKLK instAlgLT instAlgKT instTowLKT
      instAlgkT instTowkKT instTowkLT π J I qIso.inv.hom (fun h ↦ ?_)
      (TauCeti.Comodule.coact (R := L) (C := HL.obj) a)
    have hcomp := congrArg (fun f : HK_k ⟶ Q_I ↦ f.hom ((1 : K) ⊗ₜ[k] h))
      (TauCeti.CommHopfAlgCat.mkQuotient_comp_quotientIsoOfIso_inv isoK J)
    have heB : eB.symm ((1 : K) ⊗ₜ[k] h) = (1 : K) ⊗ₜ[L] ((1 : L) ⊗ₜ[k] h) :=
      eB.symm_apply_eq.mpr (by
        change (1 : K) ⊗ₜ[k] h = eB ((1 : K) ⊗ₜ[L] ((1 : L) ⊗ₜ[k] h))
        rw [TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv_tmul, one_smul])
    change qIso.inv.hom ((_root_.CommHopfAlgCat.mkQuotient HK_k J).hom ((1 : K) ⊗ₜ[k] h)) =
      (_root_.CommHopfAlgCat.mkQuotient HK_L I).hom ((1 : K) ⊗ₜ[L] ((1 : L) ⊗ₜ[k] h))
    rw [← heB]; exact hcomp
  refine ⟨I, hI_par, hI_ne, ?_⟩
  rw [HopfTorsorClass.admitsReductionTo_mk]; exact hI_red

end BaseChangeStrongIsotropy

/-- Quadratic Clifford center of signed discriminant `δ : kˣ` (`IsQuadraticCliffordCenter`). -/
@[expose] def HasQuadraticCliffordCenter (k : Type u) [Field k] (δ : kˣ)
    (Z₁ : Type u) [Field Z₁] [Algebra k Z₁] : Prop :=
  IsQuadraticCliffordCenter k δ Z₁

/-- Rank-`10` quadratic-form obstruction to strong isotropy of `H` (`n = 5`). -/
@[expose] def ObstructsSpinTenStrongIsotropy {k K : Type u} [Field k] [Field K]
    [Invertible (2 : K)] (H : SemisimpleCommHopfAlgCat.{u} k)
    {V : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) : Prop :=
  ObstructsSpinEvenStrongIsotropy 5 H Q hQ

/-- Non-split even Clifford obstruction in rank `10` (`n = 5`). -/
@[expose] def HasNonSplitCliffordObstruction (k : Type u) [Field k]
    (H : SemisimpleCommHopfAlgCat.{u} k) : Prop :=
  HasNonSplitEvenCliffordObstruction k 5 H

/-- Splitting-field adjoint obstruction in rank `10` (`n = 5`). -/
@[expose] def HasSplittingFieldAdjointObstruction (k : Type u) [Field k]
    (H : SemisimpleCommHopfAlgCat.{u} k) (A : Type u) [Ring A] [Algebra k A] (δ : kˣ)
    (Z₁ : Type u) [Field Z₁] (C₁ : Type u) [Ring C₁] [Algebra Z₁ C₁] [Algebra.IsCentral Z₁ C₁]
    [IsSimpleRing C₁] [FiniteDimensional Z₁ C₁] : Prop :=
  HasSplittingFieldEvenAdjointObstruction k 5 H A δ Z₁ C₁

/-- The subgroup `{ u : Aˣ | star (u : A) * (u : A) = 1 }` of star-unitary units of a `StarRing`.
-/
def starUnitarySubgroup (A : Type*) [Ring A] [StarRing A] : Subgroup Aˣ where
  carrier := { u : Aˣ | star (u : A) * (u : A) = 1 }
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change star ((a : A) * (b : A)) * ((a : A) * (b : A)) = 1
    rw [star_mul, mul_assoc, ← mul_assoc (star (a : A)), ha, one_mul, hb]
  inv_mem' {a} ha := by
    change star ((a⁻¹ : Aˣ) : A) * ((a⁻¹ : Aˣ) : A) = 1
    have hstar : star (a : A) = ((a⁻¹ : Aˣ) : A) := by
      rw [← one_mul ((a⁻¹ : Aˣ) : A), ← ha, mul_assoc, Units.mul_inv, mul_one]
    rw [← hstar, star_star, hstar, Units.mul_inv]

/-- Membership characterization for `starUnitarySubgroup A`. -/
@[simp]
theorem mem_starUnitarySubgroup_iff {A : Type*} [Ring A] [StarRing A] {u : Aˣ} :
    u ∈ starUnitarySubgroup A ↔ star (u : A) * (u : A) = 1 :=
  Iff.rfl

/-- Any element `u ∈ starUnitarySubgroup A` satisfies the two-sided unitarity identity
`(u : A) * star (u : A) = 1`. -/
theorem mul_star_self_eq_one_of_mem_starUnitarySubgroup {A : Type*} [Ring A] [StarRing A]
    {u : Aˣ} (hu : u ∈ starUnitarySubgroup A) :
    (u : A) * star (u : A) = 1 := by
  have hstar : star (u : A) = ((u⁻¹ : Aˣ) : A) := by
    rw [← one_mul ((u⁻¹ : Aˣ) : A), ← mem_starUnitarySubgroup_iff.mp hu,
      mul_assoc, Units.mul_inv, mul_one]
  rw [hstar, Units.mul_inv]

/-- Non-degenerate witness over `ℍ[ℝ]`: `-1 ≠ 1` lies in `starUnitarySubgroup ℍ[ℝ]` while `2` does
not, showing `starUnitarySubgroup` is nontrivial and proper. -/
private theorem witness_starUnitarySubgroup_real_quaternion :
    ((-1 : ℍ[ℝ]ˣ) ≠ 1) ∧ (-1 : ℍ[ℝ]ˣ) ∈ starUnitarySubgroup ℍ[ℝ] ∧
      Units.mk0 (2 : ℍ[ℝ]) (by
        intro h; have hre := congrArg QuaternionAlgebra.re h
        simp only [QuaternionAlgebra.re_ofNat, QuaternionAlgebra.re_zero] at hre
        norm_num at hre) ∉ starUnitarySubgroup ℍ[ℝ] := by
  refine ⟨fun h ↦ by
    have hre := congrArg (fun u : ℍ[ℝ]ˣ ↦ (u : ℍ[ℝ]).re) h; norm_num at hre,
    by rw [mem_starUnitarySubgroup_iff]; simp, ?_⟩
  intro h2
  rw [mem_starUnitarySubgroup_iff] at h2; simp only [Units.val_mk0] at h2
  have hre := congrArg QuaternionAlgebra.re h2
  simp only [star_ofNat, QuaternionAlgebra.re_mul, QuaternionAlgebra.re_ofNat,
    QuaternionAlgebra.imI_ofNat, QuaternionAlgebra.imJ_ofNat, QuaternionAlgebra.imK_ofNat,
    QuaternionAlgebra.re_one] at hre
  norm_num at hre

section ClassicalGroupRealizations

attribute [local instance] starRingOfComm
local instance instTrivialStarClassical {R : Type*} [CommSemiring R] : TrivialStar R :=
  ⟨fun _ ↦ rfl⟩

/-- `H` is the outer Type-$A$ quotient `SU(B, τ) / μ_d` (`3 ≤ deg E B`, `1 ≤ d ∣ deg E B`): `H` is
centrally isogenous under a simply connected cover `H_sc` of type `A_{deg E B - 1}` with kernel
rank `d`, functor of `E`-extension points naturally isomorphic to `SL₁(K ⊗_E B)`, and `ι`-action
on `H_sc(E)` intertwined with `b ↦ (star b)⁻¹`. -/
@[expose] def IsSUModMuDGroup (k E B : Type u) [Field k] [Field E] [Algebra k E]
    (ι : E ≃ₐ[k] E) [Ring B] [Algebra k B] [Algebra E B]
    [Algebra.IsCentral E B] [IsSimpleRing B] [FiniteDimensional E B] [StarRing B]
    (H : SemisimpleCommHopfAlgCat.{u} k) (d : ℕ) : Prop :=
  IsUnitaryInvolution k E ι B ∧ IsScalarTower k E B ∧ Module.finrank k E = 2 ∧
    ι ≠ AlgEquiv.refl ∧ 3 ≤ deg E B ∧ 1 ≤ d ∧ d ∣ deg E B ∧
    ∃ (H_sc : SemisimpleCommHopfAlgCat.{u} k) (φ : H.obj.obj ⟶ H_sc.obj.obj),
      simplyConnectedSemisimpleCommHopfAlgProperty k H_sc ∧
      HasDynkinType k H_sc (.A (deg E B - 1)) ∧
      TauCeti.CommHopfAlgCat.IsCentralIsogeny φ ∧
      Module.finrank k
        (H_sc.obj.obj ⧸ (TauCeti.CommHopfAlgCat.kernelHopfIdeal φ).toIdeal) = d ∧
      ∃ pt : ∀ (K : Type u) [Field K] [Algebra k K] [Algebra E K] [IsScalarTower k E K],
          WithConv (H_sc.obj.obj →ₐ[k] K) ≃* reducedNormOneSubgroup K (K ⊗[E] B),
        (∀ {K L : Type u} [Field K] [Algebra k K] [Algebra E K] [IsScalarTower k E K]
            [Field L] [Algebra k L] [Algebra E L] [IsScalarTower k E L]
            (σ : K →ₐ[E] L) (g : WithConv (H_sc.obj.obj →ₐ[k] K)),
            let _ : Algebra K L := σ.toRingHom.toAlgebra
            let _ : IsScalarTower E K L := .of_algebraMap_eq fun r ↦ (σ.commutes r).symm
            pt L (HopfAlgebra.mapPoint (σ.restrictScalars k) g) =
              reducedNormOneSubgroupCongr
                (TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv E K B L)
                (reducedNormOneSubgroupBaseChange K (K ⊗[E] B) L (pt K g))) ∧
        (∀ g : WithConv (H_sc.obj.obj →ₐ[k] E),
          let eE : WithConv (H_sc.obj.obj →ₐ[k] E) ≃* reducedNormOneSubgroup E B :=
            (pt E).trans (reducedNormOneSubgroupCongr (_root_.Algebra.TensorProduct.lid E B))
          star ((eE g : Bˣ) : B) * ((eE (HopfAlgebra.mapPoint ι.toAlgHom g) : Bˣ) : B) = 1)

/-- `H` is the simply connected symplectic group `Sp(A, σ)` when `H` is simply connected, `A` is
a central simple `k`-algebra of degree `≥ 2` with symplectic involution `σ`, and
`H(K) ≃* starUnitarySubgroup (K ⊗[k] A)` naturally in `K / k`. -/
@[expose] def IsSymplecticGroupOf (k A : Type u) [Field k] [Ring A] [Algebra k A]
    [StarRing A] [StarModule k A] (H : SemisimpleCommHopfAlgCat.{u} k) : Prop :=
  simplyConnectedSemisimpleCommHopfAlgProperty k H ∧
    Algebra.IsCentral k A ∧ IsSimpleRing A ∧ FiniteDimensional k A ∧
    IsSymplecticInvolution k A ∧ 2 ≤ deg k A ∧
    ∃ pt : ∀ (K : Type u) [Field K] [Algebra k K],
        WithConv (H.obj.obj →ₐ[k] K) ≃*
          @starUnitarySubgroup (K ⊗[k] A) _ (baseChangeStarRing k K A),
      ∀ {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L]
        (σ : K →ₐ[k] L) (g : WithConv (H.obj.obj →ₐ[k] K)),
        (((pt L (HopfAlgebra.mapPoint σ g) :
            @starUnitarySubgroup (L ⊗[k] A) _ (baseChangeStarRing k L A)) : (L ⊗[k] A)ˣ) :
          L ⊗[k] A) =
          _root_.Algebra.TensorProduct.map σ (AlgHom.id k A)
            (((pt K g :
                @starUnitarySubgroup (K ⊗[k] A) _ (baseChangeStarRing k K A)) : (K ⊗[k] A)ˣ) :
              K ⊗[k] A)

/-- `H` is `Spin(A, σ)` when `H` is simply connected, `A` has degree `≥ 3` and orthogonal
involution `σ`, and `H` admits a degree-`2` central isogeny onto a semisimple `k`-group `H_SO`
whose `K`-points are naturally isomorphic to `SL₁(K ⊗_k A) ∩ starUnitarySubgroup (K ⊗[k] A)`. -/
@[expose] def IsSpinInvolutionGroupOf (k A : Type u) [Field k] [Ring A] [Algebra k A]
    [Algebra.IsCentral k A] [IsSimpleRing A] [FiniteDimensional k A]
    [StarRing A] [StarModule k A] (H : SemisimpleCommHopfAlgCat.{u} k) : Prop :=
  simplyConnectedSemisimpleCommHopfAlgProperty k H ∧
    IsOrthogonalInvolution k A ∧ 3 ≤ deg k A ∧
    ∃ (H_SO : SemisimpleCommHopfAlgCat.{u} k) (φ : H_SO.obj.obj ⟶ H.obj.obj),
      TauCeti.CommHopfAlgCat.IsCentralIsogeny φ ∧
      Module.finrank k
        (H.obj.obj ⧸ (TauCeti.CommHopfAlgCat.kernelHopfIdeal φ).toIdeal) = 2 ∧
      ∃ pt : ∀ (K : Type u) [Field K] [Algebra k K],
          WithConv (H_SO.obj.obj →ₐ[k] K) ≃*
            ↥(reducedNormOneSubgroup K (K ⊗[k] A) ⊓
              @starUnitarySubgroup (K ⊗[k] A) _ (baseChangeStarRing k K A)),
        ∀ {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L]
          (σ : K →ₐ[k] L) (g : WithConv (H_SO.obj.obj →ₐ[k] K)),
          (((pt L (HopfAlgebra.mapPoint σ g) : (L ⊗[k] A)ˣ) : L ⊗[k] A)) =
            _root_.Algebra.TensorProduct.map σ (AlgHom.id k A)
              (((pt K g : (K ⊗[k] A)ˣ) : K ⊗[k] A))

/-- `(δ, Z₁, C₁)` is the KMRT signed-discriminant and Clifford-algebra datum of a degree-`10`
central simple `k`-algebra `A` with orthogonal involution `σ`: `Z₁` is the quadratic Clifford
center of `δ`, `deg Z₁ C₁ = 16`, `[C₁] ^ 2 = [A_{Z₁}]`, and every splitting
`(K ⊗[k] A, σ_K) ≃⋆ₐ[K] (M₁₀(K), ad_h)` (`char K ≠ 2`) matches signed discriminant `δ_K` and even
Clifford algebra `(K ⊗[k] C₁) × (K ⊗[k] C₁)ᵐᵒᵖ` (if `IsSquare δ`) or `K ⊗[k] C₁` (otherwise). -/
@[expose] def IsCliffordDataOf (k A : Type u) [Field k] [Ring A] [Algebra k A]
    [Algebra.IsCentral k A] [IsSimpleRing A] [FiniteDimensional k A]
    [StarRing A] [StarModule k A] (δ : kˣ) (Z₁ : Type u) [Field Z₁] [Algebra k Z₁]
    (C₁ : Type u) [Ring C₁] [Algebra k C₁] [Algebra Z₁ C₁]
    [Algebra.IsCentral Z₁ C₁] [IsSimpleRing C₁] [FiniteDimensional Z₁ C₁] : Prop :=
  IsOddSpinCliffordDataOf k A 5 δ Z₁ C₁

/-- Base case: `k` realizes the quadratic Clifford center for `δ = 1`. -/
theorem hasQuadraticCliffordCenter_one_self (k : Type u) [Field k] :
    HasQuadraticCliffordCenter k 1 k :=
  Or.inl ⟨IsSquare.one, ⟨AlgEquiv.refl⟩⟩

/-- Any nondegenerate quadratic form obstructs strong isotropy of `trivialSemisimpleCommHopfAlg k`.
-/
theorem obstructsSpinTenStrongIsotropy_trivial (k K : Type u) [Field k] [Field K]
    [Invertible (2 : K)] {V : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) :
    ObstructsSpinTenStrongIsotropy (trivialSemisimpleCommHopfAlg k) Q hQ :=
  fun _ _ _ _ _ _ _ _ _ hstr ↦ not_isStronglyIsotropicGroup_trivial k hstr

/-- Sharpness check: `M₂(ℂ)` over `ℂ / ℝ` fails `IsSUModMuDGroup` since `deg ℂ M₂(ℂ) = 2 < 3`. -/
theorem not_isSUModMuDGroup_matrix_two_complex_real
    (H : SemisimpleCommHopfAlgCat.{0} ℝ) (d : ℕ) :
    ¬ IsSUModMuDGroup ℝ ℂ (Matrix (Fin 2) (Fin 2) ℂ) Complex.conjAe H d := by
  rintro ⟨_, _, _, _, hdeg, -⟩; rw [deg_matrix, deg_self] at hdeg; omega

/-- Sharpness check: `trivialSemisimpleCommHopfAlg ℝ` does not realize `Sp(ℍ[ℝ], σ)` since
`starUnitarySubgroup (ℝ ⊗[ℝ] ℍ[ℝ])` is nontrivial (`1 ⊗ₜ -1 ≠ 1`). -/
theorem not_isSymplecticGroupOf_trivial_real_quaternion :
    ¬ IsSymplecticGroupOf ℝ ℍ[ℝ] (trivialSemisimpleCommHopfAlg ℝ) := by
  rintro ⟨_, _, _, _, _, _, pt, -⟩
  let u : @starUnitarySubgroup (ℝ ⊗[ℝ] ℍ[ℝ]) _ (baseChangeStarRing ℝ ℝ ℍ[ℝ]) :=
    ⟨Units.map (_root_.Algebra.TensorProduct.includeRight (R := ℝ) (A := ℝ) (B := ℍ[ℝ])).toMonoidHom
      (-1 : ℍ[ℝ]ˣ),
      (@mem_starUnitarySubgroup_iff (ℝ ⊗[ℝ] ℍ[ℝ]) _ (baseChangeStarRing ℝ ℝ ℍ[ℝ]) _).mpr <| by
        change @Star.star (ℝ ⊗[ℝ] ℍ[ℝ]) (baseChangeStarRing ℝ ℝ ℍ[ℝ]).toStar
            (1 ⊗ₜ[ℝ] (-1 : ℍ[ℝ])) * (1 ⊗ₜ[ℝ] (-1 : ℍ[ℝ])) = 1
        rw [baseChangeStarRing_tmul, _root_.Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          star_neg, star_one, neg_mul_neg, one_mul]; rfl⟩
  have : Subsingleton (WithConv ((trivialSemisimpleCommHopfAlg ℝ).obj.obj →ₐ[ℝ] ℝ)) :=
    (slProdPointsMulEquiv ℝ ℝ Fin.elim0).toEquiv.subsingleton
  have hu1 : u = 1 := by simpa using congrArg (pt ℝ) (Subsingleton.elim ((pt ℝ).symm u) 1)
  have hre := congrArg (fun x : @starUnitarySubgroup (ℝ ⊗[ℝ] ℍ[ℝ]) _
      (baseChangeStarRing ℝ ℝ ℍ[ℝ]) ↦
    (((_root_.Algebra.TensorProduct.lid ℝ ℍ[ℝ]) ((x : (ℝ ⊗[ℝ] ℍ[ℝ])ˣ) : ℝ ⊗[ℝ] ℍ[ℝ]))).re) hu1
  norm_num [u] at hre

/-- Sharpness check: `ℍ[ℝ]` (`deg = 2`) fails `IsSpinInvolutionGroupOf`. -/
theorem not_isSpinInvolutionGroupOf_real_quaternion (H : SemisimpleCommHopfAlgCat.{0} ℝ) :
    ¬ IsSpinInvolutionGroupOf ℝ ℍ[ℝ] H := by
  rintro ⟨_, _, hdeg, -⟩
  have h2 : deg ℝ ℍ[ℝ] = 2 :=
    deg_eq_of_finrank_eq_sq (by rw [_root_.Quaternion.finrank_eq_four]; norm_num)
  omega

/-- Sharpness check: `(1, ℂ, M₁₆(ℂ))` is not a Clifford datum for `M₁₀(ℝ)` since `ℂ ≄ₐ[ℝ] ℝ`. -/
theorem not_isCliffordDataOf_real_matrix_ten_complex :
    ¬ IsCliffordDataOf ℝ (Matrix (Fin 10) (Fin 10) ℝ) 1 ℂ (Matrix (Fin 16) (Fin 16) ℂ) := by
  rintro ⟨_, _, _, (⟨_, ⟨e⟩⟩ | ⟨hns, -⟩), -⟩
  · have hfin := e.toLinearEquiv.finrank_eq
    rw [Complex.finrank_real_complex, Module.finrank_self] at hfin; omega
  · exact hns IsSquare.one

private theorem isSpinQStronglyIsotropic_of_rank_ten_of_signedDiscr_zero_of_cliffordInvariant_one
    {k : Type u} [Field k] [Invertible (2 : k)] (q : RegularFormClass k)
    (hrk : q.rank = 10) (hsd : q.signedDiscr = 0) (hcl : q.cliffordInvariant = 1) :
    IsSpinQStronglyIsotropic k q := fun K _ _ _ q' hr' hsd' hcl' ↦
  PaperLib.RegularFormClass.not_anisotropic_of_rank_ten_signedDiscr_zero_cliffordInvariant_one q'
    (hr'.trans hrk) (hsd'.trans (by rw [RegularFormClass.signedDiscr_baseChange, hsd, map_zero]))
    (hcl'.trans (by rw [RegularFormClass.cliffordInvariant_baseChange, hcl, map_one]))

/-- Base case & sharpness for `kmrt_almostSimple_typeDOdd_structure` (standard Lean axioms). -/
private theorem typeDOdd_valid_and_spinQ_sharpness_real :
    (∀ m : ℕ, (DynkinType.D (2 * m + 1)).Valid ↔ 2 ≤ m) ∧
    (∃ q : RegularFormClass ℝ, q.rank = 2 * (2 * 2 + 1) ∧ IsSpinQStronglyIsotropic ℝ q) ∧
    (∃ q : RegularFormClass ℝ,
      q.rank = 2 * (2 * 2 + 1) ∧ ¬ IsSpinQStronglyIsotropic ℝ q) := by
  open RegularFormClass PaperLib.RegularFormClass in
  refine ⟨fun m ↦ by rw [DynkinType.valid_D]; omega,
    ⟨5 • hyperbolicClass ℝ, by rw [rank_nsmul, rank_hyperbolicClass],
      isSpinQStronglyIsotropic_of_rank_ten_of_signedDiscr_zero_of_cliffordInvariant_one _
        (by rw [rank_nsmul, rank_hyperbolicClass])
        (by simpa using signedDiscr_nsmul_hyperbolicClass_add (K := ℝ) 5 0)
        (by simpa using cliffordInvariant_nsmul_hyperbolicClass_add (K := ℝ) 5 0)⟩,
    ⟨10 • (1 : RegularFormClass ℝ), rank_ten_one_real,
      fun h ↦ h ℝ _ rfl (by simp) (by simp) (anisotropic_nsmul_one_real 10)⟩⟩

end ClassicalGroupRealizations

end StandardAxioms

/-! ### 2. Canonical External Pillars (`megatheorem`) -/

section Megatheorems

attribute [local instance] starRingOfComm
local instance instTrivialStarMegatheorems {R : Type*} [CommSemiring R] : TrivialStar R :=
  ⟨fun _ ↦ rfl⟩

/-- **Chevalley–Steinberg Structure & Tits's Theorem for Simply Connected Split Groups**
(J. Tits, *Strongly inner anisotropic forms of simple algebraic groups*, J. Algebra 131 (1990),
no. 2, 648–677, DOI `10.1016/0021-8693(90)90201-X`, §4.4.1 Thm. 2; R. Steinberg, *Lectures on
Chevalley Groups*, University Lecture Series 66, AMS (2016; orig. 1968), DOI `10.1090/ulect/066`,
Ch. 2–3):
for any valid Dynkin type `t : DynkinType` (`t.Valid`) and any field `k` with `char k ≠ 2`
(`Invertible (2 : k)`):
1. `chevalleyFiniteTypeHopfAlg t ht k` is semisimple (`semisimpleCommHopfAlgProperty k`), simply
   connected (`simplyConnectedSemisimpleCommHopfAlgProperty k`), almost simple
   (`IsAlmostSimpleGroup k`), and of Dynkin type `t` (`HasDynkinType k ... t`);
2. the split simply connected Chevalley group `G_sc(t)_k` is strongly isotropic over `k` if and
   only if `t` is of type `A_l` (`1 ≤ l`), `B_2` (`≅ C_2`), `C_l` (`3 ≤ l`), or `D_5`
   (`IsTitsStronglyIsotropicValidType t`).
Justification: Constructing Chevalley group schemes, Bruhat/Steinberg presentations, and Tits's
classification of strongly isotropic split types requires > 5,000 LOC of absent infrastructure. -/
megatheorem chevalley_semisimple_and_tits_strongIsotropy
    (k : Type u) [Field k] [Invertible (2 : k)] (t : TauCeti.DynkinType) (ht : t.Valid) :
    ∃ hss : TauCeti.semisimpleCommHopfAlgProperty k (chevalleyFiniteTypeHopfAlg t ht k),
      let H_sc : SemisimpleCommHopfAlgCat.{u} k := ⟨chevalleyFiniteTypeHopfAlg t ht k, hss⟩
      simplyConnectedSemisimpleCommHopfAlgProperty k H_sc ∧
      IsAlmostSimpleGroup k H_sc ∧
      HasDynkinType k H_sc t ∧
      (IsStronglyIsotropicGroup k H_sc ↔ IsTitsStronglyIsotropicValidType t)

/-- **Borel–Tits Strong Isotropy Pullback, Universal Covers, and Dynkin-Type Uniqueness**
(A. Borel & J. Tits, *Groupes réductifs*, Publ. Math. IHÉS 27 (1965), 55–151,
DOI `10.1007/BF02684375`, Cor. 4.17; A. Borel, *Linear Algebraic Groups*, 2nd ed., GTM 126,
Springer (1991), DOI `10.1007/978-1-4612-0941-6`, Ch. V §22; R. Steinberg, *Lectures on Chevalley
Groups*, University Lecture Series 66, AMS (2016; orig. 1968), DOI `10.1090/ulect/066`):
over any field `k` with `char k ≠ 2` (`Invertible (2 : k)`):
1. every quotient morphism `HasQuotientMorphism k H Q` pulls back strong isotropy from `Q` to `H`;
2. every central isogeny `φ : H.obj.obj ⟶ H'.obj.obj` pulls back strong isotropy from `H` to `H'`;
3. every almost-simple group `H` admits a simply connected almost-simple universal cover
   `φ : H.obj.obj ⟶ H_sc.obj.obj` sharing a valid Dynkin type `t` with `H`, central isogenies
   preserve Dynkin type, and the valid Dynkin type of `H` is unique.
Justification: Proving Borel–Tits parabolic reduction pullback and existence/uniqueness of simply
connected universal covers requires > 5,000 LOC of absent algebraic-group descent machinery. -/
megatheorem borelTits_strongIsotropy_pullback_and_covering
    (k : Type u) [Field k] [Invertible (2 : k)] :
    (∀ (H Q : SemisimpleCommHopfAlgCat.{u} k),
      HasQuotientMorphism k H Q → IsStronglyIsotropicGroup k Q → IsStronglyIsotropicGroup k H) ∧
    (∀ (H H' : SemisimpleCommHopfAlgCat.{u} k) (φ : H.obj.obj ⟶ H'.obj.obj),
      TauCeti.CommHopfAlgCat.IsCentralIsogeny φ →
      IsStronglyIsotropicGroup k H → IsStronglyIsotropicGroup k H') ∧
    ∀ (H : SemisimpleCommHopfAlgCat.{u} k), IsAlmostSimpleGroup k H →
      (∃ (H_sc : SemisimpleCommHopfAlgCat.{u} k) (φ : H.obj.obj ⟶ H_sc.obj.obj),
        simplyConnectedSemisimpleCommHopfAlgProperty k H_sc ∧
        IsAlmostSimpleGroup k H_sc ∧
        TauCeti.CommHopfAlgCat.IsCentralIsogeny φ ∧
        ∃ t : TauCeti.DynkinType, HasDynkinType k H t ∧ HasDynkinType k H_sc t) ∧
      (∀ (H' : SemisimpleCommHopfAlgCat.{u} k) (φ : H.obj.obj ⟶ H'.obj.obj),
        TauCeti.CommHopfAlgCat.IsCentralIsogeny φ →
        ∀ t : TauCeti.DynkinType, HasDynkinType k H' t → HasDynkinType k H t) ∧
      (∀ t₁ t₂ : TauCeti.DynkinType, HasDynkinType k H t₁ → HasDynkinType k H t₂ → t₁ = t₂)

/-- **KMRT Classification and Strong-Isotropy Bridge for Type-$A_l$ Almost-Simple Groups**
(M.-A. Knus, A. Merkurjev, M. Rost & J.-P. Tignol, *The Book of Involutions*, AMS Colloq. Publ.
44 (1998), DOI `10.1090/coll/044`, Thm. 26.9 & §§29.10–29.19; A. S. Merkurjev, I. A. Panin &
A. R. Wadsworth, *Index reduction formulas for twisted flag varieties, I*, K-Theory 10 (1996),
no. 6, 517–596, DOI `10.1007/BF00537543`):
for any almost-simple group `H` over `k` (`Invertible (2 : k)`):
1. if `HasDynkinType k H (.A l)`, then `H` is either of inner type `SL_n(D) / μ_d`
   (`IsSLnDModMuDGroup k D H n d`) with `n * deg k D = l + 1`, `1 ≤ d`, `d ∣ l + 1`, and
   `IsStronglyIsotropicGroup k H ↔ IsGLnDModMuDStronglyIsotropic k D n d`, or of outer type
   `SU(B, τ) / μ_d` (`2 ≤ l`, `IsSUModMuDGroup k E B ι H d`) with a quadratic center `E / k`,
   unitary involution `(B, τ)` of degree `l + 1`, and
   `IsStronglyIsotropicGroup k H → IsOuterTypeAStronglyIsotropic k E B ι d`;
2. for any `(D, n, d)` witnessing `IsSLnDModMuDGroup k D H n d`,
   `IsStronglyIsotropicGroup k H ↔ IsGLnDModMuDStronglyIsotropic k D n d`.
Justification: Establishing KMRT Type-`A_l` classification and MPW index-reduction equivalence
requires > 5,000 LOC of absent twisted-flag-variety, Tits-algebra, and Galois descent theory. -/
megatheorem kmrt_almostSimple_typeA_structure
    (k : Type u) [Field k] [Invertible (2 : k)]
    (H : SemisimpleCommHopfAlgCat.{u} k) (hSimp : IsAlmostSimpleGroup k H) :
    (∀ l : ℕ, HasDynkinType k H (.A l) →
      (∃ (D : Type u) (_ : DivisionRing D) (_ : Algebra k D) (_ : Algebra.IsCentral k D)
        (_ : FiniteDimensional k D) (n d : ℕ) (_ : NeZero n),
        n * deg k D = l + 1 ∧ 1 ≤ d ∧ d ∣ l + 1 ∧
        IsSLnDModMuDGroup k D H n d ∧
        (IsStronglyIsotropicGroup k H ↔ IsGLnDModMuDStronglyIsotropic k D n d)) ∨
      (2 ≤ l ∧
        ∃ (E : Type u) (_ : Field E) (_ : Algebra k E) (_ : Module.finrank k E = 2)
          (ι : E ≃ₐ[k] E) (_ : ι ≠ AlgEquiv.refl)
          (B : Type u) (_ : Ring B) (_ : Algebra k B) (_ : Algebra E B)
          (_ : IsScalarTower k E B) (_ : Algebra.IsCentral E B) (_ : IsSimpleRing B)
          (_ : FiniteDimensional E B) (_ : StarRing B) (_ : IsUnitaryInvolution k E ι B)
          (d : ℕ),
          deg E B = l + 1 ∧ 1 ≤ d ∧ d ∣ l + 1 ∧
          IsSUModMuDGroup k E B ι H d ∧
          (IsStronglyIsotropicGroup k H → IsOuterTypeAStronglyIsotropic k E B ι d))) ∧
    (∀ (D : Type u) (_ : DivisionRing D) (_ : Algebra k D) (_ : Algebra.IsCentral k D)
      (_ : FiniteDimensional k D) (n d : ℕ) (_ : NeZero n),
      IsSLnDModMuDGroup k D H n d →
      (IsStronglyIsotropicGroup k H ↔ IsGLnDModMuDStronglyIsotropic k D n d))

/-- **KMRT Classification and Symplectic Strong-Isotropy Bridge for Types $B_2$ and $C_m$**
(M.-A. Knus, A. Merkurjev, M. Rost & J.-P. Tignol, *The Book of Involutions*, AMS Colloq. Publ.
44 (1998), DOI `10.1090/coll/044`, Thm. 26.14 & §29.22; A. S. Merkurjev, I. A. Panin &
A. R. Wadsworth, *Index Reduction Formulas for Twisted Flag Varieties, II*, K-Theory 14 (1998),
no. 2, 101–196, DOI `10.1023/A:1007793218556`; J. Tits, *Strongly inner anisotropic forms of
simple algebraic groups*, J. Algebra 131 (1990), no. 2, 648–677,
DOI `10.1016/0021-8693(90)90201-X`):
for any almost-simple group `H` over `k` (`Invertible (2 : k)`):
1. if `H` has Dynkin type `.B 2` or `.C m`, setting `n = 2` (for `.B 2`) or `n = m` (for `.C m`),
   then `0 < n` and either `H` is not simply connected (`→ IsPGSpStronglyIsotropic k n`) or `H`
   is simply connected `Sp(A, σ)` (`IsSymplecticGroupOf k A H`) with `deg k A = 2 * n`,
   `IsSymplecticInvolution k A`, `IsStronglyIsotropicGroup k H ↔ IsSpAStronglyIsotropic k A`, and
   split `A` implying `IsSplitSymplecticGroup k H n`;
2. every split symplectic group `Sp_{2n}` (`1 ≤ n`) is strongly isotropic over `k`.
Justification: Establishing the KMRT Type-`B_2`/`C_m` classification (`PGSp_{2n}` vs `Sp(A, σ)`),
MPW symplectic index reduction, and split-`Sp_{2n}` strong isotropy requires > 5,000 LOC. -/
megatheorem kmrt_almostSimple_typeBC_structure
    (k : Type u) [Field k] [Invertible (2 : k)]
    (H : SemisimpleCommHopfAlgCat.{u} k) (hSimp : IsAlmostSimpleGroup k H) :
    (∀ n : ℕ, ((n = 2 ∧ HasDynkinType k H (.B 2)) ∨ HasDynkinType k H (.C n)) →
      0 < n ∧
        ((¬ simplyConnectedSemisimpleCommHopfAlgProperty k H ∧
            (IsStronglyIsotropicGroup k H → IsPGSpStronglyIsotropic k n)) ∨
          (simplyConnectedSemisimpleCommHopfAlgProperty k H ∧
            ∃ (A : Type u) (_ : Ring A) (_ : Algebra k A) (_ : Algebra.IsCentral k A)
              (_ : IsSimpleRing A) (_ : FiniteDimensional k A) (_ : StarRing A)
              (_ : StarModule k A),
              deg k A = 2 * n ∧ IsSymplecticInvolution k A ∧
              IsSymplecticGroupOf k A H ∧
              (IsStronglyIsotropicGroup k H ↔ IsSpAStronglyIsotropic k A) ∧
              (IsSplittingField k A k → IsSplitSymplecticGroup k H n)))) ∧
    (∀ n : ℕ, 1 ≤ n → IsSplitSymplecticGroup k H n → IsStronglyIsotropicGroup k H)

/-- **KMRT Classification, Clifford-Algebra Realization, and Spin Galois-Cohomology Bridge for
Odd-Rank Type-$D_{2m+1}$ Almost-Simple Groups** (M.-A. Knus, A. Merkurjev, M. Rost & J.-P. Tignol,
*The Book of Involutions*, AMS Colloq. Publ. 44, AMS, Providence, RI (1998), pp. xxii+593,
ISBN `0-8218-0904-0`, DOI `10.1090/coll/044`, Ch. II §8.B Thm. 8.10, Thm. 9.12, Ch. VI Thm. 26.15,
Ch. VII §§29.27–29.29; J.-P. Serre, *Galois Cohomology*, Springer Monographs in Mathematics,
Springer-Verlag, Berlin (1997), pp. x+210, ISBN `3-540-61990-9`, DOI `10.1007/978-3-642-59141-9`,
Ch. III §3.2; P. Gille & T. Szamuely, *Central Simple Algebras and Galois Cohomology*, Cambridge
Studies in Advanced Mathematics 101, CUP (2006), pp. xii+343, ISBN `978-0-521-86103-8`,
DOI `10.1017/CBO9780511607219`, Thm. 5.4.1; S. A. Amitsur, *Generic Splitting Fields of Central
Simple Algebras*, Ann. of Math. (2) 62 (1955), no. 1, 8–43, DOI `10.2307/2007098`):
for any almost-simple group `H` over `k` (`Invertible (2 : k)`) and `m ≥ 2` (`n = 2m + 1 ≥ 5`):
1. if `HasDynkinType k H (.D (2 * m + 1))`, then either `H` is not simply connected
   (`IsStronglyIsotropicGroup k H → IsSOEvenStronglyIsotropic k (2 * m + 1)`), or `H` is simply
   connected `Spin(A, σ)` for a degree-`2 * (2 * m + 1)` CSA with orthogonal involution and odd
   KMRT Clifford datum `(δ, Z₁, C₁)` (`[C₁]^2 = [A_{Z₁}]`), together with Amitsur/KMRT quadratic
   splitting obstructions and `Spin(q)` realization when `δ` is a square and `A`, `C₁` are split;
2. whenever `H` realizes `Spin(q)` for a regular form `q` of rank `2 * (2 * m + 1)`, strong
   isotropy of `H` over `k` is equivalent to `IsSpinQStronglyIsotropic k q`.
Justification: Establishing odd-rank Type-`D_{2m+1}` KMRT classification, Clifford-algebra
realization, and Serre/Amitsur Galois-cohomology spin bridges requires > 5,000 LOC. -/
megatheorem kmrt_almostSimple_typeDOdd_structure
    (k : Type u) [Field k] [Invertible (2 : k)]
    (H : SemisimpleCommHopfAlgCat.{u} k) (hSimp : IsAlmostSimpleGroup k H)
    (m : ℕ) (hm : 2 ≤ m) :
    (HasDynkinType k H (.D (2 * m + 1)) →
      (¬ simplyConnectedSemisimpleCommHopfAlgProperty k H ∧
          (IsStronglyIsotropicGroup k H → IsSOEvenStronglyIsotropic k (2 * m + 1))) ∨
        (simplyConnectedSemisimpleCommHopfAlgProperty k H ∧
          ∃ (A : Type u) (_ : Ring A) (_ : Algebra k A) (_ : Algebra.IsCentral k A)
            (_ : IsSimpleRing A) (_ : FiniteDimensional k A) (_ : StarRing A)
            (_ : StarModule k A) (δ : kˣ)
            (Z₁ : Type u) (_ : Field Z₁) (_ : Algebra k Z₁)
            (C₁ : Type u) (_ : Ring C₁) (_ : Algebra k C₁) (_ : Algebra Z₁ C₁)
            (_ : IsScalarTower k Z₁ C₁) (_ : Algebra.IsCentral Z₁ C₁)
            (_ : IsSimpleRing C₁) (_ : FiniteDimensional Z₁ C₁),
            IsOrthogonalInvolution k A ∧ deg k A = 2 * (2 * m + 1) ∧
            IsSpinInvolutionGroupOf k A H ∧
            IsOddSpinCliffordDataOf k A (2 * m + 1) δ Z₁ C₁ ∧
            (brauerClass Z₁ C₁ ∉
                Subgroup.zpowers (TauCeti.BrauerGroup.baseChange k Z₁ (brauerClass k A)) →
              HasNonSplitEvenCliffordObstruction k (2 * m + 1) H) ∧
            HasSplittingFieldEvenAdjointObstruction k (2 * m + 1) H A δ Z₁ C₁ ∧
            (IsSquare (δ : k) → brauerClass k A = 1 → brauerClass Z₁ C₁ = 1 →
              ∃ q : RegularFormClass k, q.rank = 2 * (2 * m + 1) ∧ q.signedDiscr = 0 ∧
                q.cliffordInvariant = 1 ∧ IsSpinGroupOf k H q))) ∧
    (∀ q : RegularFormClass k, q.rank = 2 * (2 * m + 1) → IsSpinGroupOf k H q →
      (IsStronglyIsotropicGroup k H ↔ IsSpinQStronglyIsotropic k q))

/-- **Cernele–Reichstein Type-$A$ Torsor Classification & Isotropy Bridge**
(S. Cernele & Z. Reichstein, *Essential dimension and error-correcting codes*, Pacific J. Math.
279 (2015), no. 1–2, 155–179, DOI `10.2140/pjm.2015.279.155`, Thm. A.1; A. S. Merkurjev,
I. A. Panin & A. R. Wadsworth, *Index reduction formulas for twisted flag varieties, I*, K-Theory
10 (1996), no. 6, 517–596, DOI `10.1007/BF00537543`):
for any field `k`, positive integers `n : Fin r → ℕ` (`∀ j, 0 < n j`), character relation
submodule `M : Submodule ℤ (Fin r → ℤ)`, and central quotient `H : SemisimpleCommHopfAlgCat k`
satisfying `IsSLProdQuotientGroup k H n M`, strong isotropy of `H` over `k` is equivalent to
non-existence of anisotropic admissible Type-$A$ Brauer-class tuples `(x : Fin r → BrauerGroup K)`
over field extensions `K / k`.
Justification: Proving the Cernele–Reichstein `H¹(K, G)` torsor classification and MPW
index-reduction equivalence for Type-`A` quotients requires > 5,000 LOC of absent machinery. -/
megatheorem cerneleReichstein_typeA_torsor_isotropy_iff
    (k : Type u) [Field k] {r : ℕ} (n : Fin r → ℕ) (M : Submodule ℤ (Fin r → ℤ))
    (H : SemisimpleCommHopfAlgCat.{u} k) (hH : IsSLProdQuotientGroup k H n M) :
    IsStronglyIsotropicGroup k H ↔
      ∀ (K : Type u) [Field K] [Algebra k K] (x : Fin r → BrauerGroup.{u, u} K),
        IsAdmissibleTypeATuple K n M x → ¬ IsTypeATupleAnisotropic n x

end Megatheorems

/-! ### 3. Ergonomic `@[megatheorem_corollary]` Interfaces -/

section Corollaries

attribute [local instance] starRingOfComm
local instance instTrivialStarCorollaries {R : Type*} [CommSemiring R] : TrivialStar R :=
  ⟨fun _ ↦ rfl⟩

/-- Chevalley–Tits equivalence on `chevalleyFiniteTypeHopfAlg t ht k`: `G_sc(t)_k` is semisimple,
simply connected, almost simple, of Dynkin type `t`, and strongly isotropic over `k` iff
`IsTitsStronglyIsotropicValidType t`. -/
@[megatheorem_corollary]
theorem chevalley_simplyConnected_stronglyIsotropic_iff
    (k : Type u) [Field k] [Invertible (2 : k)] (t : TauCeti.DynkinType) (ht : t.Valid) :
    ∃ H_sc : SemisimpleCommHopfAlgCat.{u} k,
      H_sc.obj = chevalleyFiniteTypeHopfAlg t ht k ∧
      simplyConnectedSemisimpleCommHopfAlgProperty k H_sc ∧
      IsAlmostSimpleGroup k H_sc ∧
      HasDynkinType k H_sc t ∧
      (IsStronglyIsotropicGroup k H_sc ↔ IsTitsStronglyIsotropicValidType t) := by
  obtain ⟨hss, hsc, hsimp, hty, hiff⟩ :=
    chevalley_semisimple_and_tits_strongIsotropy k t ht
  exact ⟨⟨chevalleyFiniteTypeHopfAlg t ht k, hss⟩, rfl, hsc, hsimp, hty, hiff⟩

/-- **Quotient pullback of strong isotropy**: if `Q` is a quotient group of a semisimple
group `H` (`HasQuotientMorphism k H Q`) and `Q` is strongly isotropic over `k`, then `H` is strongly
isotropic over `k`. -/
@[megatheorem_corollary]
theorem isStronglyIsotropicGroup_of_hasQuotientMorphism
    (k : Type u) [Field k] [Invertible (2 : k)]
    {H Q : SemisimpleCommHopfAlgCat.{u} k} (hq : HasQuotientMorphism k H Q)
    (hStrong : IsStronglyIsotropicGroup k Q) :
    IsStronglyIsotropicGroup k H :=
  (borelTits_strongIsotropy_pullback_and_covering k).1 H Q hq hStrong

/-- **Central isogeny pullback of strong isotropy**: if `φ : H.obj.obj ⟶ H'.obj.obj` is a
central isogeny between semisimple `k`-groups and `H` is strongly isotropic (`Spec H' → Spec H`),
then `H'` is strongly isotropic over `k`. -/
@[megatheorem_corollary]
theorem isStronglyIsotropicGroup_of_isCentralIsogeny
    (k : Type u) [Field k] [Invertible (2 : k)]
    {H H' : SemisimpleCommHopfAlgCat.{u} k} (φ : H.obj.obj ⟶ H'.obj.obj)
    (hφ : TauCeti.CommHopfAlgCat.IsCentralIsogeny φ)
    (hStrong : IsStronglyIsotropicGroup k H) :
    IsStronglyIsotropicGroup k H' :=
  (borelTits_strongIsotropy_pullback_and_covering k).2.1 H H' φ hφ hStrong

/-- Every almost-simple group `H` over `k` (`Invertible (2 : k)`) has a valid Dynkin type `t`. -/
@[megatheorem_corollary]
theorem hasDynkinType_of_isAlmostSimpleGroup
    (k : Type u) [Field k] [Invertible (2 : k)] (H : SemisimpleCommHopfAlgCat.{u} k)
    (hSimp : IsAlmostSimpleGroup k H) :
    ∃ t : TauCeti.DynkinType, HasDynkinType k H t := by
  obtain ⟨⟨_, _, _, _, _, t, ht, _⟩, _⟩ :=
    (borelTits_strongIsotropy_pullback_and_covering k).2.2 H hSimp
  exact ⟨t, ht⟩

/-- If a semisimple group `H` over `k` (`Invertible (2 : k)`) of Dynkin type `t` is strongly
isotropic, then `t` satisfies `IsTitsStronglyIsotropicValidType t` (`A_l`, `B_2`, `C_l`, or `D_5`).
-/
@[megatheorem_corollary]
theorem isTitsStronglyIsotropicValidType_of_isAlmostSimple_of_isStronglyIsotropic
    (k : Type u) [Field k] [Invertible (2 : k)] (H : SemisimpleCommHopfAlgCat.{u} k)
    {t : TauCeti.DynkinType} (ht : HasDynkinType k H t)
    (hStrong : IsStronglyIsotropicGroup k H) :
    IsTitsStronglyIsotropicValidType t := by
  obtain ⟨ht_val, φ, hφ⟩ := ht
  let kbar := AlgebraicClosure k
  have _ : Invertible (2 : kbar) := invertibleOfNonzero (by
    simpa [← map_ofNat (algebraMap k kbar) 2] using
      (map_ne_zero (algebraMap k kbar)).mpr (Invertible.ne_zero (2 : k)))
  let Hbar : SemisimpleCommHopfAlgCat.{u} kbar :=
    ⟨FiniteTypeCommHopfAlgCat.baseChange (K := kbar) H.obj, baseChangeAlgClosureSemisimple H⟩
  have hStrong_bar : IsStronglyIsotropicGroup kbar Hbar :=
    isStronglyIsotropicGroup_baseChange k kbar H (baseChangeAlgClosureSemisimple H) hStrong
  obtain ⟨hss, _, _, _, hTits⟩ :=
    chevalley_semisimple_and_tits_strongIsotropy kbar t ht_val
  let H_sc : SemisimpleCommHopfAlgCat.{u} kbar := ⟨chevalleyFiniteTypeHopfAlg t ht_val kbar, hss⟩
  have hStrong_sc : IsStronglyIsotropicGroup kbar H_sc :=
    isStronglyIsotropicGroup_of_isCentralIsogeny kbar φ hφ hStrong_bar
  exact hTits.mp hStrong_sc

/-- Contrapositive: a group whose Dynkin type fails `IsTitsStronglyIsotropicValidType` is not
strongly isotropic. -/
@[megatheorem_corollary]
theorem not_isStronglyIsotropicGroup_of_hasDynkinType_not_valid
    (k : Type u) [Field k] [Invertible (2 : k)] (H : SemisimpleCommHopfAlgCat.{u} k)
    {t : TauCeti.DynkinType} (ht : HasDynkinType k H t)
    (hnot : ¬ IsTitsStronglyIsotropicValidType t) :
    ¬ IsStronglyIsotropicGroup k H := fun hStrong ↦
  hnot (isTitsStronglyIsotropicValidType_of_isAlmostSimple_of_isStronglyIsotropic
    k H ht hStrong)

/-- Uniqueness of the valid Dynkin type of an almost-simple group `H`. -/
@[megatheorem_corollary]
theorem hasDynkinType_unique_of_isAlmostSimpleGroup
    (k : Type u) [Field k] [Invertible (2 : k)] (H : SemisimpleCommHopfAlgCat.{u} k)
    (hSimp : IsAlmostSimpleGroup k H) {t₁ t₂ : TauCeti.DynkinType}
    (ht₁ : HasDynkinType k H t₁) (ht₂ : HasDynkinType k H t₂) : t₁ = t₂ :=
  ((borelTits_strongIsotropy_pullback_and_covering k).2.2 H hSimp).2.2 t₁ t₂ ht₁ ht₂

/-- Borel–Tits / KMRT Type-$A_l$ realization and strong-isotropy bridge for an almost-simple
group `H` of Dynkin type `.A l`. -/
@[megatheorem_corollary]
theorem borelTits_almostSimple_typeA_structure
    (k : Type u) [Field k] [Invertible (2 : k)] (H : SemisimpleCommHopfAlgCat.{u} k)
    (hSimp : IsAlmostSimpleGroup k H) (l : ℕ) (ht : HasDynkinType k H (.A l)) :
    (∃ (D : Type u) (_ : DivisionRing D) (_ : Algebra k D) (_ : Algebra.IsCentral k D)
      (_ : FiniteDimensional k D) (n d : ℕ) (_ : NeZero n),
      n * deg k D = l + 1 ∧ 1 ≤ d ∧ d ∣ l + 1 ∧
      IsSLnDModMuDGroup k D H n d ∧
      (IsStronglyIsotropicGroup k H ↔ IsGLnDModMuDStronglyIsotropic k D n d)) ∨
    (2 ≤ l ∧
      ∃ (E : Type u) (_ : Field E) (_ : Algebra k E) (_ : Module.finrank k E = 2)
        (ι : E ≃ₐ[k] E) (_ : ι ≠ AlgEquiv.refl)
        (B : Type u) (_ : Ring B) (_ : Algebra k B) (_ : Algebra E B)
        (_ : IsScalarTower k E B) (_ : Algebra.IsCentral E B) (_ : IsSimpleRing B)
        (_ : FiniteDimensional E B) (_ : StarRing B) (_ : IsUnitaryInvolution k E ι B)
        (d : ℕ),
        deg E B = l + 1 ∧ 1 ≤ d ∧ d ∣ l + 1 ∧
        (IsStronglyIsotropicGroup k H → IsOuterTypeAStronglyIsotropic k E B ι d)) := by
  rcases (kmrt_almostSimple_typeA_structure k H hSimp).1 l ht with hInner |
    ⟨hl, E, _, _, hE2, ι, hι, B, _, _, _, _, _, _, _, _, _, d, hdeg, hd1, hddvd, _, hImp⟩
  · exact Or.inl hInner
  · exact Or.inr ⟨hl, E, ‹_›, ‹_›, hE2, ι, hι, B, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›,
      d, hdeg, hd1, hddvd, hImp⟩

/-- Borel–Tits / KMRT strong-isotropy equivalence for an almost-simple group `H` realizing
`IsSLnDModMuDGroup k D H n d`. -/
@[megatheorem_corollary]
theorem isStronglyIsotropicGroup_iff_isGLnDModMuDStronglyIsotropic
    (k D : Type u) [Field k] [Invertible (2 : k)] [DivisionRing D] [Algebra k D]
    [Algebra.IsCentral k D] [FiniteDimensional k D]
    (H : SemisimpleCommHopfAlgCat.{u} k) (hSimp : IsAlmostSimpleGroup k H)
    (n d : ℕ) [NeZero n] (hSL : IsSLnDModMuDGroup k D H n d) :
    IsStronglyIsotropicGroup k H ↔ IsGLnDModMuDStronglyIsotropic k D n d :=
  (kmrt_almostSimple_typeA_structure k H hSimp).2 D ‹_› ‹_› ‹_› ‹_› n d ‹_› hSL

/-- Borel–Tits / KMRT Type-$B_2$ realization and strong-isotropy bridge for an almost-simple
group `H` of Dynkin type `.B 2`. -/
@[megatheorem_corollary]
theorem borelTits_almostSimple_typeB2_structure
    (k : Type u) [Field k] [Invertible (2 : k)] (H : SemisimpleCommHopfAlgCat.{u} k)
    (hSimp : IsAlmostSimpleGroup k H) (ht : HasDynkinType k H (.B 2)) :
    (¬ simplyConnectedSemisimpleCommHopfAlgProperty k H ∧
        (IsStronglyIsotropicGroup k H → IsPGSpStronglyIsotropic k 2)) ∨
      (simplyConnectedSemisimpleCommHopfAlgProperty k H ∧
        ∃ (A : Type u) (_ : Ring A) (_ : Algebra k A) (_ : Algebra.IsCentral k A)
          (_ : IsSimpleRing A) (_ : FiniteDimensional k A) (_ : StarRing A)
          (_ : StarModule k A),
          deg k A = 2 * 2 ∧ IsSymplecticInvolution k A ∧
          (IsStronglyIsotropicGroup k H ↔ IsSpAStronglyIsotropic k A) ∧
          (IsSplittingField k A k → IsSplitSymplecticGroup k H 2)) := by
  rcases ((kmrt_almostSimple_typeBC_structure k H hSimp).1 2 (Or.inl ⟨rfl, ht⟩)).2 with
    hNotSC | ⟨hSC, A, _, _, _, _, _, _, _, hdeg, hSymp, _, hIff, hSplit⟩
  · exact Or.inl hNotSC
  · exact Or.inr ⟨hSC, A, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, hdeg, hSymp, hIff, hSplit⟩

/-- Borel–Tits / KMRT Type-$C_m$ realization and strong-isotropy bridge for an almost-simple
group `H` of Dynkin type `.C m`. -/
@[megatheorem_corollary]
theorem borelTits_almostSimple_typeC_structure
    (k : Type u) [Field k] [Invertible (2 : k)] (H : SemisimpleCommHopfAlgCat.{u} k)
    (hSimp : IsAlmostSimpleGroup k H) (m : ℕ) (ht : HasDynkinType k H (.C m)) :
    0 < m ∧
      ((¬ simplyConnectedSemisimpleCommHopfAlgProperty k H ∧
          (IsStronglyIsotropicGroup k H → IsPGSpStronglyIsotropic k m)) ∨
        (simplyConnectedSemisimpleCommHopfAlgProperty k H ∧
          ∃ (A : Type u) (_ : Ring A) (_ : Algebra k A) (_ : Algebra.IsCentral k A)
            (_ : IsSimpleRing A) (_ : FiniteDimensional k A) (_ : StarRing A)
            (_ : StarModule k A),
            deg k A = 2 * m ∧ IsSymplecticInvolution k A ∧
            (IsStronglyIsotropicGroup k H ↔ IsSpAStronglyIsotropic k A) ∧
            (IsSplittingField k A k → IsSplitSymplecticGroup k H m))) := by
  obtain ⟨hm, hCases⟩ :=
    (kmrt_almostSimple_typeBC_structure k H hSimp).1 m (Or.inr ht)
  refine ⟨hm, ?_⟩
  rcases hCases with hNotSC | ⟨hSC, A, _, _, _, _, _, _, _, hdeg, hSymp, _, hIff, hSplit⟩
  · exact Or.inl hNotSC
  · exact Or.inr ⟨hSC, A, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, hdeg, hSymp, hIff, hSplit⟩

/-- Every split symplectic group `Sp_{2n}` (`1 ≤ n`) is strongly isotropic. -/
@[megatheorem_corollary]
theorem isStronglyIsotropicGroup_of_isSplitSymplecticGroup
    (k : Type u) [Field k] [Invertible (2 : k)] (H : SemisimpleCommHopfAlgCat.{u} k)
    (hSimp : IsAlmostSimpleGroup k H) (n : ℕ) (hn : 1 ≤ n)
    (hSplit : IsSplitSymplecticGroup k H n) : IsStronglyIsotropicGroup k H :=
  (kmrt_almostSimple_typeBC_structure k H hSimp).2 n hn hSplit

/-- **KMRT Classification and Clifford-Algebra Realization for Type-$D_5$ Almost-Simple Groups**
(specialization of `kmrt_almostSimple_typeDOdd_structure` at `m = 2`). -/
@[megatheorem_corollary]
theorem kmrt_almostSimple_typeD5_structure
    (k : Type u) [Field k] [Invertible (2 : k)]
    (H : SemisimpleCommHopfAlgCat.{u} k) (hSimp : IsAlmostSimpleGroup k H)
    (ht : HasDynkinType k H (.D 5)) :
    (¬ simplyConnectedSemisimpleCommHopfAlgProperty k H ∧
        (IsStronglyIsotropicGroup k H → IsSO10StronglyIsotropic k)) ∨
      (simplyConnectedSemisimpleCommHopfAlgProperty k H ∧
        ∃ (A : Type u) (_ : Ring A) (_ : Algebra k A) (_ : Algebra.IsCentral k A)
          (_ : IsSimpleRing A) (_ : FiniteDimensional k A) (_ : StarRing A)
          (_ : StarModule k A) (δ : kˣ)
          (Z₁ : Type u) (_ : Field Z₁) (_ : Algebra k Z₁)
          (C₁ : Type u) (_ : Ring C₁) (_ : Algebra k C₁) (_ : Algebra Z₁ C₁)
          (_ : IsScalarTower k Z₁ C₁) (_ : Algebra.IsCentral Z₁ C₁)
          (_ : IsSimpleRing C₁) (_ : FiniteDimensional Z₁ C₁),
          IsOrthogonalInvolution k A ∧ deg k A = 10 ∧
          IsSpinInvolutionGroupOf k A H ∧
          IsCliffordDataOf k A δ Z₁ C₁ ∧
          (brauerClass Z₁ C₁ ∉
              Subgroup.zpowers (TauCeti.BrauerGroup.baseChange k Z₁ (brauerClass k A)) →
            HasNonSplitCliffordObstruction k H) ∧
          HasSplittingFieldAdjointObstruction k H A δ Z₁ C₁ ∧
          (IsSquare (δ : k) → brauerClass k A = 1 → brauerClass Z₁ C₁ = 1 →
            ∃ q : RegularFormClass k, q.rank = 10 ∧ q.signedDiscr = 0 ∧
              q.cliffordInvariant = 1 ∧ IsSpinGroupOf k H q)) :=
  (kmrt_almostSimple_typeDOdd_structure k H hSimp 2 (by decide)).1 ht

/-- **Strong Isotropy of $\mathrm{Spin}(q)$ for $10$-Dimensional Pfister-Type Forms**: proved from
`kmrt_almostSimple_typeDOdd_structure` at `m = 2` together with Pfister's Satz 14
(`AlbertPfister`, proved under standard Lean axioms). -/
@[megatheorem_corollary]
theorem kmrt_spin_ten_stronglyIsotropic
    (k : Type u) [Field k] [Invertible (2 : k)]
    (H : SemisimpleCommHopfAlgCat.{u} k) (hSimp : IsAlmostSimpleGroup k H)
    (q : RegularFormClass k) (hrk : q.rank = 10) (hsd : q.signedDiscr = 0)
    (hcl : q.cliffordInvariant = 1) (hSpin : IsSpinGroupOf k H q) :
    IsStronglyIsotropicGroup k H :=
  ((kmrt_almostSimple_typeDOdd_structure k H hSimp 2 (by decide)).2 q hrk hSpin).mpr
    (isSpinQStronglyIsotropic_of_rank_ten_of_signedDiscr_zero_of_cliffordInvariant_one
      q hrk hsd hcl)

/-- Borel–Tits / KMRT Type-$D_5$ realization and strong-isotropy bridge for an almost-simple
group `H` of Dynkin type `.D 5`. -/
@[megatheorem_corollary]
theorem borelTits_almostSimple_typeD5_structure
    (k : Type u) [Field k] [Invertible (2 : k)] (H : SemisimpleCommHopfAlgCat.{u} k)
    (hSimp : IsAlmostSimpleGroup k H) (ht : HasDynkinType k H (.D 5)) :
    (¬ simplyConnectedSemisimpleCommHopfAlgProperty k H ∧
        (IsStronglyIsotropicGroup k H → IsSO10StronglyIsotropic k)) ∨
      (simplyConnectedSemisimpleCommHopfAlgProperty k H ∧
        ∃ (A : Type u) (_ : Ring A) (_ : Algebra k A) (_ : Algebra.IsCentral k A)
          (_ : IsSimpleRing A) (_ : FiniteDimensional k A) (_ : StarRing A)
          (_ : StarModule k A) (δ : kˣ)
          (Z₁ : Type u) (_ : Field Z₁) (_ : Algebra k Z₁)
          (C₁ : Type u) (_ : Ring C₁) (_ : Algebra Z₁ C₁) (_ : Algebra.IsCentral Z₁ C₁)
          (_ : IsSimpleRing C₁) (_ : FiniteDimensional Z₁ C₁),
          IsOrthogonalInvolution k A ∧ deg k A = 10 ∧
          (IsSquare (δ : k) → Nonempty (Z₁ ≃ₐ[k] k)) ∧
          (∀ hδ : ¬ IsSquare (δ : k),
            let _ : Fact (∀ r : k, r ^ 2 ≠ (δ : k) + 0 * r) :=
              ⟨fun r hr ↦ hδ ⟨r, by simpa [_root_.sq] using hr.symm⟩⟩
            Nonempty (Z₁ ≃ₐ[k] QuadraticAlgebra k (δ : k) 0)) ∧
          brauerClass Z₁ C₁ ^ 2 = TauCeti.BrauerGroup.baseChange k Z₁ (brauerClass k A) ∧
          (brauerClass Z₁ C₁ ∉
              Subgroup.zpowers (TauCeti.BrauerGroup.baseChange k Z₁ (brauerClass k A)) →
            HasNonSplitCliffordObstruction k H) ∧
          HasSplittingFieldAdjointObstruction k H A δ Z₁ C₁ ∧
          (IsSquare (δ : k) → brauerClass k A = 1 → brauerClass Z₁ C₁ = 1 →
            ∃ q : RegularFormClass k, q.rank = 10 ∧ q.signedDiscr = 0 ∧
              q.cliffordInvariant = 1 ∧ IsSpinGroupOf k H q)) := by
  rcases kmrt_almostSimple_typeD5_structure k H hSimp ht with hNotSC |
    ⟨hSC, A, _, _, _, _, _, _, _, δ, Z₁, _, _, C₁, _, _, _, _, _, _, _,
      hOrth, hDeg, _, ⟨_, _, _, hZ, _, hSq, _⟩, hStep1, hSplit, hSpinOf⟩
  · exact Or.inl hNotSC
  · exact Or.inr ⟨hSC, A, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, δ, Z₁, ‹_›, ‹_›, C₁, ‹_›, ‹_›, ‹_›,
      ‹_›, ‹_›, hOrth, hDeg, fun hδ ↦ hZ.elim And.right (fun ⟨hnd, _⟩ ↦ absurd hδ hnd),
      fun hδ ↦ hZ.elim (fun ⟨hs, _⟩ ↦ absurd hs hδ) (fun ⟨_, h⟩ ↦ h), hSq, hStep1, hSplit, hSpinOf⟩

/-- Every spin group `Spin(q)` of a `10`-dimensional regular form `q` with trivial signed
discriminant and trivial Clifford invariant is strongly isotropic. -/
@[megatheorem_corollary]
theorem isStronglyIsotropicGroup_of_isSpinGroupOf
    (k : Type u) [Field k] [Invertible (2 : k)] (H : SemisimpleCommHopfAlgCat.{u} k)
    (hSimp : IsAlmostSimpleGroup k H) (q : RegularFormClass k) (hrk : q.rank = 10)
    (hsd : q.signedDiscr = 0) (hcl : q.cliffordInvariant = 1) (hSpin : IsSpinGroupOf k H q) :
    IsStronglyIsotropicGroup k H :=
  kmrt_spin_ten_stronglyIsotropic k H hSimp q hrk hsd hcl hSpin

end Corollaries

end PaperLib.RepresentationTheory.AlgebraicGroup.StrongIsotropyPillars
