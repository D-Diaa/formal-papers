module

public import PaperLib.NumberTheory.Automorphic.WaldspurgerToric.ArchimedeanQuatSym
public import PaperLib.NumberTheory.Automorphic.WaldspurgerToric.ArchimedeanWeightDichotomy
public import PaperLib.NumberTheory.Automorphic.WaldspurgerToric.BorelTorusCoset
public import PaperLib.NumberTheory.Automorphic.WaldspurgerToric.LocalRootNumbers
public import PaperLib.NumberTheory.Automorphic.WaldspurgerToric.OptimalTorusEmbedding
public import PaperLib.NumberTheory.Automorphic.WaldspurgerToric.PrincipalSeriesModel

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Gross-Prasad Optimal Torus Embeddings and Saito-Tunnell Local Dichotomy Criterion

Unified local synthesis of Gross-Prasad optimal quadratic torus embeddings and the Saito-Tunnell
multiplicity-one and epsilon-factor dichotomy (Waldspurger 1985 *Compos. Math.* 54; Tunnell 1983
*Amer. J. Math.* 105; Saito 1993 *Compos. Math.* 85; Yuan-Zhang-Zhang 2013 *Ann. of Math. Studies*
184, Section 1.2.1) across optimal quaternion embeddings, principal series, non-archimedean
Steinberg vs division-quaternion representations, archimedean discrete series, concrete arithmetic
witnesses, and hypothesis-sharpness counterexamples.
-/

@[expose] public noncomputable section

open Complex BigOperators ValuativeRel
open scoped QuadraticAlgebra Quaternion TensorProduct Matrix

namespace Automorphic

/-! ### 1. Gross-Prasad Optimal Torus Embeddings, Conjugacy, and Base-Change Splitting -/

section OptimalTorusSynthesis

/-- Canonical Gross-Prasad bijection between `{u ∈ ℍ[F,a,b] | u.re = 0 ∧ u² = d}` and `F`-algebra
embeddings `QuadraticAlgebra F d 0 →ₐ[F] ℍ[F,a,b]` when `2` is invertible and `¬ IsSquare d`. -/
def optimalTorusEmbedEquiv {F : Type*} [Field F] [Invertible (2 : F)] (a b : F) {d : F}
    (hd : ¬ IsSquare d) :
    OptimalTorus.pureQuatSquareSet F a b d ≃ (QuadraticAlgebra F d 0 →ₐ[F] ℍ[F,a,b]) :=
  OptimalTorus.pureTorusEmbedEquiv a b hd

/-- Forward action of `optimalTorusEmbedEquiv` on a pure quaternion square root `u`. -/
@[simp] theorem optimalTorusEmbedEquiv_apply {F : Type*} [Field F] [Invertible (2 : F)] (a b : F)
    {d : F} (hd : ¬ IsSquare d) (u : OptimalTorus.pureQuatSquareSet F a b d) :
    optimalTorusEmbedEquiv a b hd u = OptimalTorus.pureTorusEmbed u.1 u.2.1 u.2.2 := rfl

/-- Inverse evaluation of `optimalTorusEmbedEquiv` at `QuadraticAlgebra.omega`. -/
theorem optimalTorus_coe_embedEquiv_symm {F : Type*} [Field F] [Invertible (2 : F)] (a b : F)
    {d : F} (hd : ¬ IsSquare d) (ι : QuadraticAlgebra F d 0 →ₐ[F] ℍ[F,a,b]) :
    ((optimalTorusEmbedEquiv a b hd).symm ι : ℍ[F,a,b]) = ι QuadraticAlgebra.omega := rfl

/-- Norm, trace, and involution compatibility for torus embeddings via `optimalTorusEmbedEquiv`. -/
theorem optimalTorus_norm_trace_star {F : Type*} [Field F] [Invertible (2 : F)] (a b : F) {d : F}
    (hd : ¬ IsSquare d) (u : OptimalTorus.pureQuatSquareSet F a b d) (z : QuadraticAlgebra F d 0) :
    star u.1 = -u.1 ∧ QuaternionAlgebra.normForm a 0 b u.1 = -d ∧
      optimalTorusEmbedEquiv a b hd u (star z) = star (optimalTorusEmbedEquiv a b hd u z) ∧
      QuaternionAlgebra.normForm a 0 b (optimalTorusEmbedEquiv a b hd u z) = z.norm ∧
      optimalTorusEmbedEquiv a b hd u z + star (optimalTorusEmbedEquiv a b hd u z) =
        algebraMap F ℍ[F,a,b] (QuadraticAlgebra.trace z) :=
  ⟨OptimalTorus.star_eq_neg_of_mem_pureQuatSquareSet u.2,
    OptimalTorus.normForm_eq_neg_of_mem_pureQuatSquareSet u.2,
    OptimalTorus.pureTorusEmbed_star u.1 u.2.1 u.2.2 z,
    OptimalTorus.normForm_pureTorusEmbed u.1 u.2.1 u.2.2 z,
    OptimalTorus.add_star_pureTorusEmbed u.1 u.2.1 u.2.2 z⟩

/-- Base-change Hasse invariant `inv(ℍ[F,a,b] ⊗_F E) ∈ ℤˣ` over `E = QuadraticAlgebra F d 0`. -/
def optimalTorusBaseChangeSign {F : Type*} [Field F] (a b : Fˣ) (d : F) [Fact (¬ IsSquare d)] :
    ℤˣ :=
  OptimalTorus.hasseSign (Units.map (algebraMap F (QuadraticAlgebra F d 0)).toMonoidHom a)
    (Units.map (algebraMap F (QuadraticAlgebra F d 0)).toMonoidHom b)

/-- Definitional expansion of `optimalTorusBaseChangeSign`. -/
theorem optimalTorusBaseChangeSign_def {F : Type*} [Field F] (a b : Fˣ) (d : F)
    [Fact (¬ IsSquare d)] :
    optimalTorusBaseChangeSign a b d = OptimalTorus.hasseSign
      (Units.map (algebraMap F (QuadraticAlgebra F d 0)).toMonoidHom a)
      (Units.map (algebraMap F (QuadraticAlgebra F d 0)).toMonoidHom b) := rfl

/-- Triviality of `optimalTorusBaseChangeSign` at `b = 1`. -/
@[simp] theorem optimalTorusBaseChangeSign_one_right {F : Type*} [Field F] (a : Fˣ) (d : F)
    [Fact (¬ IsSquare d)] : optimalTorusBaseChangeSign a 1 d = 1 := by
  rw [optimalTorusBaseChangeSign_def, map_one, OptimalTorus.hasseSign_one_right]

/-- `optimalTorusBaseChangeSign a (-a) d = 1` over every field `F` and nonsquare `d`. -/
@[simp] theorem optimalTorusBaseChangeSign_neg_self {F : Type*} [Field F] (a : Fˣ) (d : F)
    [Fact (¬ IsSquare d)] : optimalTorusBaseChangeSign a (-a) d = 1 := by
  have hneg : Units.map (algebraMap F (QuadraticAlgebra F d 0)).toMonoidHom (-a) =
      -Units.map (algebraMap F (QuadraticAlgebra F d 0)).toMonoidHom a := Units.ext (by simp)
  rw [optimalTorusBaseChangeSign_def, hneg, OptimalTorus.hasseSign_neg_self]

/-- Symmetry of `optimalTorusBaseChangeSign` when `2` is invertible in `F`. -/
theorem optimalTorusBaseChangeSign_comm {F : Type*} [Field F] [Invertible (2 : F)]
    (a b : Fˣ) (d : F) [Fact (¬ IsSquare d)] :
    optimalTorusBaseChangeSign a b d = optimalTorusBaseChangeSign b a d := by
  have h2 : (2 : QuadraticAlgebra F d 0) = algebraMap F (QuadraticAlgebra F d 0) 2 :=
    (map_ofNat (algebraMap F (QuadraticAlgebra F d 0)) 2).symm
  let : Invertible (2 : QuadraticAlgebra F d 0) :=
    ⟨algebraMap F (QuadraticAlgebra F d 0) (⅟(2 : F)),
      by rw [h2, ← map_mul, invOf_mul_self, map_one],
      by rw [h2, ← map_mul, mul_invOf_self, map_one]⟩
  rw [optimalTorusBaseChangeSign_def, optimalTorusBaseChangeSign_def, OptimalTorus.hasseSign_comm]

/-- **Gross-Prasad Local Torus Embedding & Base-Change Splitting Criterion**: existence of an
`F`-algebra embedding `E →ₐ[F] ℍ[F,a,b]`, nonemptiness of `pureQuatSquareSet`, and
`optimalTorusBaseChangeSign a b d = 1` are mutually equivalent and split `E ⊗[F] ℍ[F,a,b]`. -/
theorem optimalTorus_exists_embed_iff_hasseSign {F : Type*} [Field F] [Invertible (2 : F)]
    (a b d : Fˣ) [hd : Fact (¬ IsSquare (d : F))] :
    (Nonempty (QuadraticAlgebra F (d : F) 0 →ₐ[F] ℍ[F,(a : F),(b : F)]) ↔
        optimalTorusBaseChangeSign a b (d : F) = 1) ∧
      ((OptimalTorus.pureQuatSquareSet F (a : F) (b : F) (d : F)).Nonempty ↔
        optimalTorusBaseChangeSign a b (d : F) = 1) ∧
      (optimalTorusBaseChangeSign a b (d : F) = 1 →
        Nonempty (QuadraticAlgebra F (d : F) 0 ⊗[F] ℍ[F,(a : F),(b : F)]
          ≃ₐ[QuadraticAlgebra F (d : F) 0]
          Matrix (Fin 2) (Fin 2) (QuadraticAlgebra F (d : F) 0))) ∧
      (∀ ι : QuadraticAlgebra F (d : F) 0 →ₐ[F] ℍ[F,(a : F),(b : F)], Function.Injective ι) := by
  have hemb : Nonempty (QuadraticAlgebra F (d : F) 0 →ₐ[F] ℍ[F,(a : F),(b : F)]) ↔
      optimalTorusBaseChangeSign a b (d : F) = 1 := by
    rw [optimalTorusBaseChangeSign_def]
    exact OptimalTorus.nonempty_algHom_iff_hasseSign_baseChange_eq_one a b d
  have hpure : (OptimalTorus.pureQuatSquareSet F (a : F) (b : F) (d : F)).Nonempty ↔
      optimalTorusBaseChangeSign a b (d : F) = 1 := by
    rw [← Set.nonempty_coe_sort,
      Equiv.nonempty_congr (optimalTorusEmbedEquiv (a : F) (b : F) hd.out)]
    exact hemb
  refine ⟨hemb, hpure, fun hsign => ?_,
    fun ι => OptimalTorus.algHom_injective_of_not_isSquare hd.out ι⟩
  obtain ⟨u, hu⟩ := hpure.mpr hsign
  exact OptimalTorus.nonempty_algEquiv_matrix_baseChange_of_pureQuatSquare a b d hu
    ⟨QuadraticAlgebra.omega, by
      simpa using (QuadraticAlgebra.omega_mul_omega_eq_algebraMap (R := F) (a := (d : F))
        (b := 0)).symm⟩

/-- Every split quaternion algebra (`hasseSign a b = 1`) hosts an injective `F`-algebra embedding
of `QuadraticAlgebra F (d : F) 0` for *every* `d : Fˣ`, giving `optimalTorusBaseChangeSign = 1`. -/
theorem optimalTorus_split_matrix_always_embeds {F : Type*} [Field F] [Invertible (2 : F)]
    {a b : Fˣ} (hsplit : OptimalTorus.hasseSign a b = 1) (d : Fˣ) :
    (∃ ι : QuadraticAlgebra F (d : F) 0 →ₐ[F] ℍ[F,(a : F),(b : F)], Function.Injective ι) ∧
      (∀ [Fact (¬ IsSquare (d : F))], optimalTorusBaseChangeSign a b (d : F) = 1) := by
  obtain ⟨e⟩ := (OptimalTorus.hasseSign_eq_one_iff_splits a b).mp hsplit
  let ι : QuadraticAlgebra F (d : F) 0 →ₐ[F] ℍ[F,(a : F),(b : F)] :=
    e.symm.toAlgHom.comp (OptimalTorus.companionTorusHom (d : F))
  refine ⟨⟨ι, e.symm.injective.comp (OptimalTorus.companionTorusHom_injective (d : F))⟩,
    fun [Fact (¬ IsSquare (d : F))] => (optimalTorus_exists_embed_iff_hasseSign a b d).1.mp ⟨ι⟩⟩

/-- On a division quaternion algebra (`hasseSign a b = -1`), nonzero elements are invertible,
`ℍ[F,a,b]` does not split over `F`, and `E` embeds iff `optimalTorusBaseChangeSign = 1`. -/
theorem optimalTorus_division_embed_dichotomy {F : Type*} [Field F] [Invertible (2 : F)]
    {a b : Fˣ} (hdiv : OptimalTorus.hasseSign a b = -1) (d : Fˣ) [Fact (¬ IsSquare (d : F))] :
    (∀ x : ℍ[F,(a : F),(b : F)], x ≠ 0 → IsUnit x) ∧
      IsEmpty (ℍ[F,(a : F),(b : F)] ≃ₐ[F] Matrix (Fin 2) (Fin 2) F) ∧
      (Nonempty (QuadraticAlgebra F (d : F) 0 →ₐ[F] ℍ[F,(a : F),(b : F)]) ↔
        optimalTorusBaseChangeSign a b (d : F) = 1) := by
  have hempty : IsEmpty (ℍ[F,(a : F),(b : F)] ≃ₐ[F] Matrix (Fin 2) (Fin 2) F) :=
    ⟨fun e => absurd (hdiv.symm.trans ((OptimalTorus.hasseSign_eq_one_iff_splits a b).mpr ⟨e⟩))
      (by decide)⟩
  exact ⟨(OptimalTorus.hasseSign_eq_neg_one_iff_division a b).mp hdiv, hempty,
    (optimalTorus_exists_embed_iff_hasseSign a b d).1⟩

/-- **Noncentral Skolem-Noether Conjugacy, Order Optimality Invariance, and Pinor Galois
Normalizer**: embeddings of `E` into `B = ℍ[F,a,b]` are `Bˣ`-conjugate, `R_Bˣ`-conjugation
preserves `IsOptimalEmbedding`, and every `ι` admits a Galois normalizer `j_E ∈ Bˣ`. -/
theorem optimalTorus_conjugacy_and_galoisNormalizer {F : Type*} [Field F] [Invertible (2 : F)]
    (a b d : Fˣ) (hd : ¬ IsSquare (d : F)) :
    (∀ ι₁ ι₂ : QuadraticAlgebra F (d : F) 0 →ₐ[F] ℍ[F,(a : F),(b : F)],
        ∃ w : ℍ[F,(a : F),(b : F)]ˣ, ∀ z : QuadraticAlgebra F (d : F) 0,
          (w : ℍ[F,(a : F),(b : F)]) * ι₁ z * ((w⁻¹ : _) : _) = ι₂ z) ∧
      (∀ (O_E : Subring (QuadraticAlgebra F (d : F) 0)) (R_B : Subring ℍ[F,(a : F),(b : F)])
          (ι : QuadraticAlgebra F (d : F) 0 →ₐ[F] ℍ[F,(a : F),(b : F)]) (u : R_Bˣ),
        OptimalTorus.IsOptimalEmbedding O_E R_B
          (OptimalTorus.unitConjRingHom (Units.map R_B.subtype.toMonoidHom u) ι.toRingHom) ↔
          OptimalTorus.IsOptimalEmbedding O_E R_B ι.toRingHom) ∧
      (∀ ι : QuadraticAlgebra F (d : F) 0 →ₐ[F] ℍ[F,(a : F),(b : F)],
        ∃ j_E : ℍ[F,(a : F),(b : F)]ˣ,
          (∀ z : QuadraticAlgebra F (d : F) 0,
            (j_E : ℍ[F,(a : F),(b : F)]) * ι z * ((j_E⁻¹ : _) : _) = ι (star z)) ∧
          (j_E : ℍ[F,(a : F),(b : F)]) * ι QuadraticAlgebra.omega ≠
            ι QuadraticAlgebra.omega * (j_E : ℍ[F,(a : F),(b : F)]) ∧
          (∀ z : QuadraticAlgebra F (d : F) 0,
            ((j_E ^ 2 : ℍ[F,(a : F),(b : F)]ˣ) : ℍ[F,(a : F),(b : F)]) * ι z =
              ι z * ((j_E ^ 2 : ℍ[F,(a : F),(b : F)]ˣ) : ℍ[F,(a : F),(b : F)]))) := by
  refine ⟨OptimalTorus.exists_unit_conj_algHom a b d hd,
    fun O_E R_B ι u => OptimalTorus.isOptimalEmbedding_conj_subringUnit_iff O_E R_B ι.toRingHom u,
    fun ι => ?_⟩
  obtain ⟨j_E, hconj, hnc⟩ := OptimalTorus.exists_galoisNormalizer a b d hd ι
  refine ⟨j_E, hconj, hnc, fun z => ?_⟩
  let u2 : ℍ[F,(a : F),(b : F)]ˣ := j_E ^ 2
  have hsq : (u2 : ℍ[F,(a : F),(b : F)]) * ι z * ((u2⁻¹ : _) : _) = ι z := by
    calc (u2 : ℍ[F,(a : F),(b : F)]) * ι z * ((u2⁻¹ : _) : _)
      _ = (j_E : _) * ((j_E : _) * ι z * ((j_E⁻¹ : _) : _)) * ((j_E⁻¹ : _) : _) := by
          simp [u2, sq, mul_inv_rev, mul_assoc]
      _ = (j_E : _) * ι (star z) * ((j_E⁻¹ : _) : _) := by rw [hconj z]
      _ = ι (star (star z)) := hconj (star z)
      _ = ι z := by rw [star_star]
  calc (u2 : ℍ[F,(a : F),(b : F)]) * ι z
    _ = ((u2 : ℍ[F,(a : F),(b : F)]) * ι z * ((u2⁻¹ : _) : _)) * (u2 : _) := by simp [mul_assoc]
    _ = ι z * (u2 : ℍ[F,(a : F),(b : F)]) := by rw [hsq]

/-- Agreement between `companionTorusHom` and `toricAlgHom` and their unit-group maps. -/
theorem optimalTorus_companion_eq_toricAlgHom {F : Type*} [Field F] (d : F) :
    OptimalTorus.companionTorusHom d = PrincipalToric.toricAlgHom d ∧
      Units.map (OptimalTorus.companionTorusHom d).toMonoidHom = PrincipalToric.toricUnitHom d := by
  have halg : OptimalTorus.companionTorusHom d = PrincipalToric.toricAlgHom d := by
    apply QuadraticAlgebra.algHom_ext
    rw [OptimalTorus.companionTorusHom_omega]
    ext i j
    fin_cases i
    · fin_cases j
      · rfl
      · exact (mul_one d).symm
    · fin_cases j
      · rfl
      · rfl
  refine ⟨halg, ?_⟩
  ext z i j
  exact congrFun₂ (congrArg (fun φ : QuadraticAlgebra F d 0 →ₐ[F] Matrix (Fin 2) (Fin 2) F =>
    φ (z : QuadraticAlgebra F d 0)) halg) i j

/-- Torus-action equivariance of `toricCosetEquiv` between `Eˣ / Fˣ` and `B(F) \ GL₂(F)`. -/
theorem optimalTorus_cosetEquiv_equivariant {F : Type*} [Field F] {d : F} (hd : ¬ IsSquare d)
    (z₀ : (QuadraticAlgebra F d 0)ˣ) (q : PrincipalToric.ToricQuotient F d) :
    PrincipalToric.toricCosetEquiv hd (PrincipalToric.toricQuotMulRight z₀ q) =
      PrincipalToric.borelCosetEquiv (PrincipalToric.toricUnitHom d z₀)
        (PrincipalToric.toricCosetEquiv hd q) :=
  Quotient.inductionOn q fun z => by
    change PrincipalToric.toricCosetEquiv hd
        (PrincipalToric.toricQuotMulRight z₀ (PrincipalToric.toricQuotMk z)) =
      PrincipalToric.borelCosetEquiv (PrincipalToric.toricUnitHom d z₀)
        (PrincipalToric.toricCosetEquiv hd (PrincipalToric.toricQuotMk z))
    rw [PrincipalToric.toricQuotMulRight_mk, PrincipalToric.toricCosetEquiv_mk,
      PrincipalToric.toricCosetEquiv_mk, PrincipalToric.borelCosetEquiv_mk, map_mul]

/-- **Heegner Eichler Optimality & Nonsplit Toric Flag Orbit Synthesis**: unites `ℤ[√d] ↪ R₀(N)`
optimality (`t² - d = N m`, `N ≠ 0`) with `GL₂(ℚ) = B(ℚ) · T_d(ℚ)` and `B(ℚ) ∩ T_d(ℚ) = Z(ℚ)`. -/
theorem optimalTorus_heegner_eichler {d t N m : ℤ} (ht : t ^ 2 - d = N * m) (hN : N ≠ 0) :
    OptimalTorus.IsOptimalEmbedding (OptimalTorus.quadOrderSubring ℤ ℚ d)
        (OptimalTorus.eichlerOrderSubring ℤ ℚ N)
        (OptimalTorus.heegnerOptimalEmbed
          (OptimalTorus.algebraMap_heegner_rel (K := ℚ) ht)).toRingHom ∧
      (∀ z : QuadraticAlgebra ℚ (algebraMap ℤ ℚ d) 0,
        Matrix.det (OptimalTorus.heegnerOptimalEmbed
            (OptimalTorus.algebraMap_heegner_rel (K := ℚ) ht) z) = z.norm ∧
          Matrix.trace (OptimalTorus.heegnerOptimalEmbed
            (OptimalTorus.algebraMap_heegner_rel (K := ℚ) ht) z) = 2 * z.re) ∧
      PrincipalToric.upperBorelSubgroup ℚ ⊓
          (PrincipalToric.toricUnitHom (algebraMap ℤ ℚ d)).range =
        PrincipalToric.scalarCenterSubgroup ℚ ∧
      (¬ IsSquare (algebraMap ℤ ℚ d) →
        (∀ g : GL (Fin 2) ℚ, ∃ b ∈ PrincipalToric.upperBorelSubgroup ℚ,
          ∃ z : (QuadraticAlgebra ℚ (algebraMap ℤ ℚ d) 0)ˣ,
            g = b * PrincipalToric.toricUnitHom (algebraMap ℤ ℚ d) z) ∧
        Nonempty (PrincipalToric.ToricQuotient ℚ (algebraMap ℤ ℚ d) ≃
          PrincipalToric.BorelCoset ℚ)) :=
  ⟨OptimalTorus.isOptimalEmbedding_heegnerOptimalEmbed_int ht hN,
    fun z => ⟨OptimalTorus.det_heegnerOptimalEmbed _ z, OptimalTorus.trace_heegnerOptimalEmbed _ z⟩,
    PrincipalToric.upperBorelSubgroup_inf_toricUnitHom_range _,
    fun hd => ⟨PrincipalToric.exists_borel_mul_toricUnitHom hd,
      ⟨PrincipalToric.toricCosetEquiv hd⟩⟩⟩
end OptimalTorusSynthesis

/-! ### 2. Principal Series Saito-Tunnell Multiplicity-One & Root-Number Equivalence -/

section PrincipalSeriesSaitoTunnell

private lemma one_ne_neg_one_complexUnits : (1 : ℂˣ) ≠ (-1 : ℂˣ) := fun h => by
  have hv := congrArg (fun u : ℂˣ => (u : ℂ)) h
  norm_num at hv

/-- Canonical embedding of a Hasse or parity sign `s ∈ ℤˣ = {+1, -1}` into `ℂˣ`. -/
def localHasseSignUnit (s : ℤˣ) : ℂˣ := Units.map (Int.castRingHom ℂ).toMonoidHom s

/-- `localHasseSignUnit` maps `1 : ℤˣ` to `1 : ℂˣ`. -/
@[simp] theorem localHasseSignUnit_one : localHasseSignUnit 1 = 1 :=
  map_one (Units.map (Int.castRingHom ℂ).toMonoidHom)

/-- `localHasseSignUnit` maps `-1 : ℤˣ` to `-1 : ℂˣ`. -/
@[simp] theorem localHasseSignUnit_neg_one : localHasseSignUnit (-1) = -1 :=
  Units.ext (by simp [localHasseSignUnit])

/-- Multiplicativity of `localHasseSignUnit` on `ℤˣ`. -/
theorem localHasseSignUnit_mul (s₁ s₂ : ℤˣ) :
    localHasseSignUnit (s₁ * s₂) = localHasseSignUnit s₁ * localHasseSignUnit s₂ :=
  map_mul (Units.map (Int.castRingHom ℂ).toMonoidHom) s₁ s₂

/-- Underlying complex value of `localHasseSignUnit s`. -/
theorem localHasse_coe_signUnit (s : ℤˣ) : ((localHasseSignUnit s : ℂˣ) : ℂ) = ((s : ℤ) : ℂ) := rfl

/-- Injectivity of `localHasseSignUnit : ℤˣ → ℂˣ`. -/
theorem localHasseSignUnit_injective : Function.Injective localHasseSignUnit :=
  fun _ _ h => Units.ext (Int.cast_injective (congrArg (fun u : ℂˣ => (u : ℂ)) h))

/-- `localHasseSignUnit` bridges `LocalHasse.charSign χ : ℤˣ` to `χ (-1) : ℂˣ`. -/
theorem localHasseSignUnit_charSign {E : Type*} [CommRing E] (χ : Eˣ →* ℂˣ) :
    localHasseSignUnit (LocalHasse.charSign χ) = χ (-1) := Units.ext (LocalHasse.coe_charSign_eq χ)

/-- Central base-change root number `ε(1/2, π(μ₁, μ₂)_E ⊗ χ) = ε(ξ₁) · ε(ξ₂) ∈ ℂˣ`. -/
def principalToricBaseChangeEps {F : Type*} [CommRing F] {d : F}
    (T : LocalHasse.TateRootFactor F d) (μ₁ μ₂ : Fˣ →* ℂˣ)
    (χ : (QuadraticAlgebra F d 0)ˣ →* ℂˣ) : ℂˣ :=
  T.eps (LocalHasse.principalBaseChangeChar μ₁ χ) * T.eps (LocalHasse.principalBaseChangeChar μ₂ χ)

/-- Definitional expansion of `principalToricBaseChangeEps`. -/
theorem principalToricBaseChangeEps_def {F : Type*} [CommRing F] {d : F}
    (T : LocalHasse.TateRootFactor F d) (μ₁ μ₂ : Fˣ →* ℂˣ)
    (χ : (QuadraticAlgebra F d 0)ˣ →* ℂˣ) :
    principalToricBaseChangeEps T μ₁ μ₂ χ =
      T.eps (LocalHasse.principalBaseChangeChar μ₁ χ) *
        T.eps (LocalHasse.principalBaseChangeChar μ₂ χ) := rfl

/-- Symmetry of `principalToricBaseChangeEps` under swapping `(μ₁, μ₂)`. -/
theorem principalToricBaseChangeEps_comm {F : Type*} [CommRing F] {d : F}
    (T : LocalHasse.TateRootFactor F d) (μ₁ μ₂ : Fˣ →* ℂˣ)
    (χ : (QuadraticAlgebra F d 0)ˣ →* ℂˣ) :
    principalToricBaseChangeEps T μ₂ μ₁ χ = principalToricBaseChangeEps T μ₁ μ₂ χ := mul_comm _ _

/-- At `(μ₁, μ₂, χ) = (1, 1, 1)`, `principalToricBaseChangeEps` evaluates unconditionally to `1`. -/
@[simp] theorem principalToricBaseChangeEps_one_one_one {F : Type*} [CommRing F] {d : F}
    (T : LocalHasse.TateRootFactor F d) : principalToricBaseChangeEps T 1 1 1 = 1 := by
  have hcent : ∀ c : Fˣ, (1 : Fˣ →* ℂˣ) c * (1 : Fˣ →* ℂˣ) c *
      (1 : (QuadraticAlgebra F d 0)ˣ →* ℂˣ)
        (Units.map (algebraMap F (QuadraticAlgebra F d 0) : F →* QuadraticAlgebra F d 0) c) = 1 :=
    fun _ => by simp
  rw [principalToricBaseChangeEps_def, LocalHasse.principalBaseChangeEps_eq_charAtNegOne T hcent,
    MonoidHom.one_apply]

/-- Conjugate-duality, inversion invariance, and sign property of `principalToricBaseChangeEps`. -/
theorem principalToric_rootNumber_weil_duality {F : Type*} [CommRing F] {d : F}
    (T : LocalHasse.TateRootFactor F d) {μ₁ μ₂ : Fˣ →* ℂˣ} {χ : (QuadraticAlgebra F d 0)ˣ →* ℂˣ}
    (hcent : ∀ c : Fˣ, μ₁ c * μ₂ c *
      χ (Units.map (algebraMap F (QuadraticAlgebra F d 0) : F →* QuadraticAlgebra F d 0) c) = 1) :
    (LocalHasse.principalBaseChangeChar μ₂ χ).comp LocalHasse.starUnitsMulEquiv.toMonoidHom =
        (LocalHasse.principalBaseChangeChar μ₁ χ)⁻¹ ∧
      principalToricBaseChangeEps T μ₁⁻¹ μ₂⁻¹ χ⁻¹ = principalToricBaseChangeEps T μ₁ μ₂ χ ∧
      (principalToricBaseChangeEps T μ₁ μ₂ χ) ^ 2 = 1 := by
  have hcent_inv : ∀ c : Fˣ, μ₁⁻¹ c * μ₂⁻¹ c *
      χ⁻¹ (Units.map (algebraMap F (QuadraticAlgebra F d 0) : F →* QuadraticAlgebra F d 0) c) = 1 :=
    fun c => by
      simp only [MonoidHom.inv_apply]
      rw [← mul_inv, ← mul_inv, hcent c, inv_one]
  have heps : principalToricBaseChangeEps T μ₁ μ₂ χ = χ (-1) :=
    LocalHasse.principalBaseChangeEps_eq_charAtNegOne T hcent
  have heps_inv : principalToricBaseChangeEps T μ₁⁻¹ μ₂⁻¹ χ⁻¹ = χ (-1) := by
    rw [principalToricBaseChangeEps_def,
      LocalHasse.principalBaseChangeEps_eq_charAtNegOne T hcent_inv, LocalHasse.inv_apply_neg_one]
  refine ⟨LocalHasse.principalBaseChangeChar_comp_star_eq_inv hcent, heps_inv.trans heps.symm, ?_⟩
  rw [heps]
  exact LocalHasse.char_neg_one_sq χ

/-- `+1` is the unique sign `inv_B ∈ ℤˣ` solving the principal-series Saito-Tunnell equation. -/
theorem saitoTunnell_principalSeries_selector_unique {F : Type*} [CommRing F] {d : F}
    (T : LocalHasse.TateRootFactor F d) {μ₁ μ₂ : Fˣ →* ℂˣ} {χ : (QuadraticAlgebra F d 0)ˣ →* ℂˣ}
    (hcent : ∀ c : Fˣ, μ₁ c * μ₂ c *
      χ (Units.map (algebraMap F (QuadraticAlgebra F d 0) : F →* QuadraticAlgebra F d 0) c) = 1) :
    (∃! inv_B : ℤˣ, principalToricBaseChangeEps T μ₁ μ₂ χ = χ (-1) * localHasseSignUnit inv_B) ∧
      principalToricBaseChangeEps T μ₁ μ₂ χ ≠ χ (-1) * localHasseSignUnit (-1) := by
  have heps : principalToricBaseChangeEps T μ₁ μ₂ χ = χ (-1) :=
    LocalHasse.principalBaseChangeEps_eq_charAtNegOne T hcent
  refine ⟨⟨1, ?_, fun s hs => ?_⟩, ?_⟩
  · dsimp only
    rw [heps, localHasseSignUnit_one, mul_one]
  · dsimp only at hs
    rw [heps] at hs
    have h1 : localHasseSignUnit 1 = localHasseSignUnit s := by
      rw [localHasseSignUnit_one]
      exact mul_left_cancel (a := χ (-1)) ((mul_one (χ (-1))).trans hs)
    exact (localHasseSignUnit_injective h1).symm
  · rw [heps, localHasseSignUnit_neg_one]
    exact fun hbad => one_ne_neg_one_complexUnits
      (mul_left_cancel (a := χ (-1)) ((mul_one (χ (-1))).trans hbad))

/-- Explicit `ℂ`-linear isomorphism `Hom_{Eˣ}(π(μ₁, μ₂), χ⁻¹) ≃ₗ[ℂ] ℂ` when `¬ IsSquare d`. -/
def principalToricCovariantEquivField {F : Type*} [Field F] {d : F} (hd : ¬ IsSquare d)
    {μ₁ μ₂ : Fˣ →* ℂˣ} {χ : (QuadraticAlgebra F d 0)ˣ →* ℂˣ}
    (hcent : ∀ c : Fˣ, μ₁ c * μ₂ c * χ (PrincipalToric.baseFieldUnitHom d c) = 1) :
    PrincipalToric.ToricCovariantHomSpace F ℂ d μ₁ μ₂ χ⁻¹ ≃ₗ[ℂ] ℂ :=
  (PrincipalToric.toricHomInvEquiv d μ₁ μ₂ χ).symm.trans
    (PrincipalToric.toricHomEquivField hd hcent)

/-- Normalization of `principalToricCovariantEquivField` on `toricPeriodFunctional`. -/
theorem principalToricCovariantEquivField_period {F : Type*} [Field F] {d : F} (hd : ¬ IsSquare d)
    {μ₁ μ₂ : Fˣ →* ℂˣ} {χ : (QuadraticAlgebra F d 0)ˣ →* ℂˣ}
    (hcent : ∀ c : Fˣ, μ₁ c * μ₂ c * χ (PrincipalToric.baseFieldUnitHom d c) = 1) :
    principalToricCovariantEquivField hd hcent
        (PrincipalToric.toricHomInvEquiv d μ₁ μ₂ χ
          (PrincipalToric.toricPeriodFunctional hd hcent)) = 1 := by
  change PrincipalToric.toricHomEquivField hd hcent
    ((PrincipalToric.toricHomInvEquiv d μ₁ μ₂ χ).symm
      (PrincipalToric.toricHomInvEquiv d μ₁ μ₂ χ
        (PrincipalToric.toricPeriodFunctional hd hcent))) = 1
  rw [LinearEquiv.symm_apply_apply]
  exact PrincipalToric.toricPeriodFunctional_unitBorelSection hd hcent

/-- **Headline Principal-Series Saito-Tunnell Equivalence & Quaternion Selection Theorem**:
under `μ₁ μ₂ · (χ|_{Fˣ}) = 1` over `F` (`Invertible 2`) and nonsplit `E = F[√d]`, the root-number
sign equation holds for `ℍ[F, a, b]` iff `ℍ[F, a, b] ≃ₐ[F] M₂(F)`, where `finrank = 1`. -/
theorem saitoTunnell_principalSeries_quaternion_selection {F : Type*} [Field F] [Invertible (2 : F)]
    {d : F} (hd : ¬ IsSquare d) (T : LocalHasse.TateRootFactor F d)
    {μ₁ μ₂ : Fˣ →* ℂˣ} {χ : (QuadraticAlgebra F d 0)ˣ →* ℂˣ}
    (hcent : ∀ c : Fˣ, μ₁ c * μ₂ c * χ (PrincipalToric.baseFieldUnitHom d c) = 1) (a b : Fˣ) :
    principalToricBaseChangeEps T μ₁ μ₂ χ = χ (-1) ∧
      LocalHasse.saitoTunnellTargetInv (LocalHasse.charSign χ) (LocalHasse.charSign χ) = 1 ∧
      (((principalToricBaseChangeEps T μ₁ μ₂ χ : ℂˣ) : ℂ) =
          LocalHasse.charAtNegOne χ * (((OptimalTorus.hasseSign a b : ℤˣ) : ℤ) : ℂ) ↔
        Nonempty (ℍ[F, (a : F), (b : F)] ≃ₐ[F] Matrix (Fin 2) (Fin 2) F)) ∧
      ((principalToricBaseChangeEps T μ₁ μ₂ χ =
          χ (-1) * localHasseSignUnit (OptimalTorus.hasseSign a b)) ↔
        Nonempty (ℍ[F, (a : F), (b : F)] ≃ₐ[F] Matrix (Fin 2) (Fin 2) F)) ∧
      Module.finrank ℂ (PrincipalToric.ToricHomSpace F ℂ d μ₁ μ₂ χ) = 1 ∧
      Module.finrank ℂ (PrincipalToric.ToricCovariantHomSpace F ℂ d μ₁ μ₂ χ⁻¹) = 1 := by
  have heps : principalToricBaseChangeEps T μ₁ μ₂ χ = χ (-1) := by
    rw [principalToricBaseChangeEps_def]
    exact LocalHasse.principalBaseChangeEps_eq_charAtNegOne T hcent
  have hunit_iff : (principalToricBaseChangeEps T μ₁ μ₂ χ =
        χ (-1) * localHasseSignUnit (OptimalTorus.hasseSign a b)) ↔
      Nonempty (ℍ[F, (a : F), (b : F)] ≃ₐ[F] Matrix (Fin 2) (Fin 2) F) := by
    rw [heps, ← OptimalTorus.hasseSign_eq_one_iff_splits]
    refine ⟨fun h => ?_, fun h => by rw [h, localHasseSignUnit_one, mul_one]⟩
    have h1 : localHasseSignUnit 1 = localHasseSignUnit (OptimalTorus.hasseSign a b) := by
      rw [localHasseSignUnit_one]
      exact mul_left_cancel (a := χ (-1)) ((mul_one (χ (-1))).trans h)
    exact (localHasseSignUnit_injective h1).symm
  have hcoe_iff : (((principalToricBaseChangeEps T μ₁ μ₂ χ : ℂˣ) : ℂ) =
        LocalHasse.charAtNegOne χ * (((OptimalTorus.hasseSign a b : ℤˣ) : ℤ) : ℂ)) ↔
      Nonempty (ℍ[F, (a : F), (b : F)] ≃ₐ[F] Matrix (Fin 2) (Fin 2) F) := by
    rw [← hunit_iff]
    refine ⟨fun hc => Units.ext ?_, fun hu => ?_⟩
    · simpa [LocalHasse.charAtNegOne_def, localHasse_coe_signUnit] using hc
    · simpa [LocalHasse.charAtNegOne_def, localHasse_coe_signUnit] using
        congrArg (fun u : ℂˣ => (u : ℂ)) hu
  have hcov : Module.finrank ℂ (PrincipalToric.ToricCovariantHomSpace F ℂ d μ₁ μ₂ χ⁻¹) = 1 := by
    rw [LinearEquiv.finrank_eq (principalToricCovariantEquivField hd hcent), Module.finrank_self]
  exact ⟨heps, LocalHasse.saitoTunnellTargetInv_self (LocalHasse.charSign χ),
    hcoe_iff, hunit_iff, PrincipalToric.finrank_toricHomSpace_eq_one hd hcent, hcov⟩

/-- **Complete Principal-Series Multiplicity & Root-Number Dichotomy**: `finrank ∈ {0, 1}`, equals
`1` iff central compatibility holds, and then `principalToricBaseChangeEps = χ(-1) · inv(M₂(F))`. -/
theorem saitoTunnell_principalSeries_dichotomy {F : Type*} [Field F] [Invertible (2 : F)]
    {d : F} (hd : ¬ IsSquare d) (T : LocalHasse.TateRootFactor F d)
    (μ₁ μ₂ : Fˣ →* ℂˣ) (χ : (QuadraticAlgebra F d 0)ˣ →* ℂˣ) (b : Fˣ) :
    (Module.finrank ℂ (PrincipalToric.ToricHomSpace F ℂ d μ₁ μ₂ χ) = 0 ∨
        Module.finrank ℂ (PrincipalToric.ToricHomSpace F ℂ d μ₁ μ₂ χ) = 1) ∧
      (Module.finrank ℂ (PrincipalToric.ToricHomSpace F ℂ d μ₁ μ₂ χ) = 1 ↔
        ∀ c : Fˣ, μ₁ c * μ₂ c * χ (PrincipalToric.baseFieldUnitHom d c) = 1) ∧
      (Module.finrank ℂ (PrincipalToric.ToricHomSpace F ℂ d μ₁ μ₂ χ) = 1 →
        ((principalToricBaseChangeEps T μ₁ μ₂ χ : ℂˣ) : ℂ) =
          LocalHasse.charAtNegOne χ * (((OptimalTorus.hasseSign 1 b : ℤˣ) : ℤ) : ℂ)) ∧
      Nonempty (PrincipalToric.ToricHomSpace F ℂ d μ₁ μ₂ χ ≃ₗ[ℂ]
        PrincipalToric.ToricCovariantHomSpace F ℂ d μ₁ μ₂ χ⁻¹) := by
  obtain ⟨hor, hiff⟩ := PrincipalToric.finrank_toricHomSpace_dichotomy (C := ℂ) hd μ₁ μ₂ χ
  refine ⟨hor, hiff, fun h1 => ?_, ⟨PrincipalToric.toricHomInvEquiv d μ₁ μ₂ χ⟩⟩
  rw [principalToricBaseChangeEps_def, OptimalTorus.hasseSign_def]
  exact LocalHasse.principalBaseChangeEps_eq_charAtNegOne_mul_hilbertSymbol T (hiff.mp h1) b

end PrincipalSeriesSaitoTunnell

/-! ### 3. Non-Archimedean Steinberg vs Division-Quaternion Saito-Tunnell Dichotomy -/

section SteinbergSaitoTunnell

/-- Pullback of `χ_E : Eˣ →* ℂˣ` along `e : QuadraticAlgebra F d 0 ≃ₐ[F] E`. -/
def steinbergToricPullbackChar {F E : Type*} [CommRing F] [CommRing E] [Algebra F E] {d : F}
    (e : QuadraticAlgebra F d 0 ≃ₐ[F] E) (χ_E : Eˣ →* ℂˣ) : (QuadraticAlgebra F d 0)ˣ →* ℂˣ :=
  χ_E.comp (Units.map e.toAlgHom.toMonoidHom)

/-- Pulling back the trivial character along `e` yields `1`. -/
@[simp] theorem steinbergToricPullbackChar_one {F E : Type*} [CommRing F] [CommRing E]
    [Algebra F E] {d : F} (e : QuadraticAlgebra F d 0 ≃ₐ[F] E) :
    steinbergToricPullbackChar e 1 = 1 := MonoidHom.ext fun _ => rfl

/-- Pointwise evaluation of `steinbergToricPullbackChar`. -/
theorem steinbergToricPullbackChar_apply {F E : Type*} [CommRing F] [CommRing E] [Algebra F E]
    {d : F} (e : QuadraticAlgebra F d 0 ≃ₐ[F] E) (χ_E : Eˣ →* ℂˣ)
    (z : (QuadraticAlgebra F d 0)ˣ) :
    steinbergToricPullbackChar e χ_E z = χ_E (Units.map e.toAlgHom.toMonoidHom z) := rfl

/-- `steinbergToricPullbackChar e χ_E = 1` if and only if `χ_E = 1`. -/
theorem steinbergToricPullbackChar_eq_one_iff {F E : Type*} [CommRing F] [CommRing E]
    [Algebra F E] {d : F} (e : QuadraticAlgebra F d 0 ≃ₐ[F] E) (χ_E : Eˣ →* ℂˣ) :
    steinbergToricPullbackChar e χ_E = 1 ↔ χ_E = 1 := by
  refine ⟨fun h => MonoidHom.ext fun u => ?_, fun h => by rw [h, steinbergToricPullbackChar_one]⟩
  let z : (QuadraticAlgebra F d 0)ˣ := Units.map e.symm.toAlgHom.toMonoidHom u
  have hez : Units.map e.toAlgHom.toMonoidHom z = u := Units.ext (e.apply_symm_apply (u : E))
  have hz1 : steinbergToricPullbackChar e χ_E z = 1 := by rw [h, MonoidHom.one_apply]
  rwa [steinbergToricPullbackChar_apply, hez] at hz1

/-- Compatibility of `steinbergToricPullbackChar` with restriction to `Fˣ`. -/
theorem steinbergToricPullbackChar_baseField {F E : Type*} [Field F] [CommRing E] [Algebra F E]
    {d : F} (e : QuadraticAlgebra F d 0 ≃ₐ[F] E) (χ_E : Eˣ →* ℂˣ) (c : Fˣ) :
    steinbergToricPullbackChar e χ_E (PrincipalToric.baseFieldUnitHom d c) =
      χ_E (Units.map (algebraMap F E : F →* E) c) :=
  congrArg χ_E (Units.ext (e.commutes (c : F)))

private lemma steinbergDiff_baseField_zero {F C : Type*} [Field F] [Field C] (d : F) (c : Fˣ) :
    (PrincipalToric.steinbergDiff d (PrincipalToric.baseFieldUnitHom d c) :
      PrincipalToric.SteinbergSpace F C) = 0 := by
  apply Subtype.ext
  change (PrincipalToric.toricUnitHom d (PrincipalToric.baseFieldUnitHom d c))⁻¹ •
      PrincipalToric.unitBorelSection (F := F) (C := C) 1 1 -
    PrincipalToric.unitBorelSection 1 1 = 0
  rw [← map_inv, ← map_inv, PrincipalToric.toricUnitHom_baseFieldUnitHom,
    PrincipalToric.scalar_smul_principalSeries]
  simp

private lemma steinbergAct_diff_eq {F C : Type*} [Field F] [Field C] (d : F)
    (z₁ z₂ : (QuadraticAlgebra F d 0)ˣ) :
    PrincipalToric.steinbergAct (PrincipalToric.toricUnitHom d z₁⁻¹)
        (PrincipalToric.steinbergDiff d z₂ : PrincipalToric.SteinbergSpace F C) =
      PrincipalToric.steinbergDiff d (z₁ * z₂) - PrincipalToric.steinbergDiff d z₁ := by
  apply Subtype.ext
  let f₀ := PrincipalToric.unitBorelSection (F := F) (C := C) 1 1
  change PrincipalToric.toricUnitHom d z₁⁻¹ • ((PrincipalToric.toricUnitHom d z₂)⁻¹ • f₀ - f₀) =
    ((PrincipalToric.toricUnitHom d (z₁ * z₂))⁻¹ • f₀ - f₀) -
      ((PrincipalToric.toricUnitHom d z₁)⁻¹ • f₀ - f₀)
  have hgrp : PrincipalToric.toricUnitHom d z₁⁻¹ * (PrincipalToric.toricUnitHom d z₂)⁻¹ =
      (PrincipalToric.toricUnitHom d (z₁ * z₂))⁻¹ := by
    rw [mul_comm z₁ z₂, map_mul, map_inv]
    group
  rw [smul_sub, smul_smul, hgrp, map_inv]
  abel

private lemma steinberg_eq_sum_diff_aux {F C : Type*} [Field F] [Field C] {d : F}
    (hd : ¬ IsSquare d) (v : PrincipalToric.SteinbergSpace F C) :
    v = ∑ q ∈ (PrincipalToric.finite_toricSupport hd v.1).toFinset,
      v.1.toFun (PrincipalToric.toricUnitHom d (Quotient.out q)) •
        PrincipalToric.steinbergDiff d (Quotient.out q) := by
  classical
  apply Subtype.ext
  rw [Submodule.coe_sum]
  have hexp := PrincipalToric.principalSeries_eq_sum_toric_translates hd v.1
  let S := (PrincipalToric.finite_toricSupport hd v.1).toFinset
  have haug : (∑ q ∈ S, v.1.toFun (PrincipalToric.toricUnitHom d (Quotient.out q))) = 0 := by
    have hv0 : PrincipalToric.borelAugmentation F C v.1 = 0 := v.2
    conv_lhs at hv0 => rw [hexp]
    rw [map_sum] at hv0
    simpa [S, PrincipalToric.borelAugmentation_smul,
      PrincipalToric.borelAugmentation_unitBorelSection] using hv0
  let f₀ := PrincipalToric.unitBorelSection (F := F) (C := C) 1 1
  have hcongr : (∑ q ∈ S, ((v.1.toFun (PrincipalToric.toricUnitHom d (Quotient.out q)) •
      PrincipalToric.steinbergDiff d (Quotient.out q) : PrincipalToric.SteinbergSpace F C) :
        PrincipalToric.PrincipalSeriesSpace F C 1 1)) =
      ∑ q ∈ S, v.1.toFun (PrincipalToric.toricUnitHom d (Quotient.out q)) •
        ((PrincipalToric.toricUnitHom d (Quotient.out q))⁻¹ • f₀ - f₀) := rfl
  rw [hcongr]
  simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, haug, zero_smul, sub_zero]
  exact hexp

private lemma steinberg_trivial_cocycle {F C : Type*} [Field F] [Field C] {d : F}
    {ℓ : PrincipalToric.SteinbergSpace F C →ₗ[C] C}
    (hcov : ∀ (z : (QuadraticAlgebra F d 0)ˣ) (v : PrincipalToric.SteinbergSpace F C),
      ℓ (PrincipalToric.steinbergAct (PrincipalToric.toricUnitHom d z) v) = ℓ v)
    (z₁ z₂ : (QuadraticAlgebra F d 0)ˣ) :
    ℓ (PrincipalToric.steinbergDiff d (z₁ * z₂)) =
      ℓ (PrincipalToric.steinbergDiff d z₁) + ℓ (PrincipalToric.steinbergDiff d z₂) := by
  have h := hcov z₁⁻¹ (PrincipalToric.steinbergDiff d z₂)
  rw [steinbergAct_diff_eq, map_sub] at h
  linear_combination h

private lemma steinberg_trivial_pow {F C : Type*} [Field F] [Field C] {d : F}
    {ℓ : PrincipalToric.SteinbergSpace F C →ₗ[C] C}
    (hcov : ∀ (z : (QuadraticAlgebra F d 0)ˣ) (v : PrincipalToric.SteinbergSpace F C),
      ℓ (PrincipalToric.steinbergAct (PrincipalToric.toricUnitHom d z) v) = ℓ v)
    (z : (QuadraticAlgebra F d 0)ˣ) (n : ℕ) :
    ℓ (PrincipalToric.steinbergDiff d (z ^ n)) =
      (n : C) * ℓ (PrincipalToric.steinbergDiff d z) := by
  induction n with
  | zero =>
      rw [pow_zero, Nat.cast_zero, zero_mul, ← map_one (PrincipalToric.baseFieldUnitHom d),
        steinbergDiff_baseField_zero, map_zero]
  | succ k ih =>
      rw [pow_succ, steinberg_trivial_cocycle hcov (z ^ k) z, ih, Nat.cast_add, Nat.cast_one]
      ring

private lemma exists_pow_mem_unitFiltration_of_zero {E : Type*} [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] (N : ℕ) {u : Eˣ}
    (hu : u ∈ TauCeti.unitFiltration E 0) :
    ∃ m : ℕ, 1 ≤ m ∧ u ^ m ∈ TauCeti.unitFiltration E N := by
  classical
  let V : Eˣ → Set Eˣ := fun x => (fun y : Eˣ => x⁻¹ * y) ⁻¹' (TauCeti.unitFiltration E N : Set Eˣ)
  have hopen : ∀ x : Eˣ, IsOpen (V x) := fun x =>
    (TauCeti.isOpen_unitFiltration (K := E) N).preimage (continuous_const.mul continuous_id)
  have hcov : (TauCeti.unitFiltration E 0 : Set Eˣ) ⊆ ⋃ x : Eˣ, V x := fun y _ =>
    Set.mem_iUnion.mpr ⟨y, by
      change y⁻¹ * y ∈ TauCeti.unitFiltration E N
      rw [inv_mul_cancel]
      exact (TauCeti.unitFiltration E N).one_mem⟩
  obtain ⟨S, hS⟩ :=
    (TauCeti.isCompact_unitFiltration (K := E) 0).elim_finite_subcover V hopen hcov
  have hpow_in : ∀ k : Fin (S.card + 1), ∃ x ∈ S, u ^ (k : ℕ) ∈ V x := fun k => by
    simpa [Set.mem_iUnion] using hS ((TauCeti.unitFiltration E 0).pow_mem hu (k : ℕ))
  let pick : Fin (S.card + 1) → S := fun k =>
    ⟨Classical.choose (hpow_in k), (Classical.choose_spec (hpow_in k)).1⟩
  obtain ⟨i, j, hij, hpick⟩ := Fintype.exists_ne_map_eq_of_card_lt pick (by simp)
  have hdiff : ∀ a b : Fin (S.card + 1), (a : ℕ) < (b : ℕ) → pick a = pick b →
      ∃ m : ℕ, 1 ≤ m ∧ u ^ m ∈ TauCeti.unitFiltration E N := by
    intro a b hab heq
    let x : Eˣ := (pick a : Eˣ)
    have ha : x⁻¹ * u ^ (a : ℕ) ∈ TauCeti.unitFiltration E N :=
      (Classical.choose_spec (hpow_in a)).2
    have hb : x⁻¹ * u ^ (b : ℕ) ∈ TauCeti.unitFiltration E N := by
      have hb' : (pick b : Eˣ)⁻¹ * u ^ (b : ℕ) ∈ TauCeti.unitFiltration E N :=
        (Classical.choose_spec (hpow_in b)).2
      rwa [← congrArg Subtype.val heq] at hb'
    refine ⟨(b : ℕ) - (a : ℕ), by omega, ?_⟩
    have hmul : (x⁻¹ * u ^ (a : ℕ))⁻¹ * (x⁻¹ * u ^ (b : ℕ)) = u ^ ((b : ℕ) - (a : ℕ)) := by
      have hsplit : u ^ (b : ℕ) = u ^ (a : ℕ) * u ^ ((b : ℕ) - (a : ℕ)) := by
        rw [← pow_add, Nat.add_sub_of_le hab.le]
      rw [hsplit]
      group
    rw [← hmul]
    exact (TauCeti.unitFiltration E N).mul_mem ((TauCeti.unitFiltration E N).inv_mem ha) hb
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · exact hdiff i j hlt hpick
  · exact hdiff j i hgt hpick.symm

private lemma exists_pow_eq_base_mul_unitFiltration (F E : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]
    (N : ℕ) (z : Eˣ) :
    ∃ M : ℕ, 1 ≤ M ∧ ∃ c : Fˣ, ∃ u ∈ TauCeti.unitFiltration E N,
      z ^ M = Units.map (algebraMap F E : F →* E) c * u := by
  obtain ⟨ϖF, hϖF⟩ := TauCeti.exists_isUniformizer F
  let e_ram : ℕ := TauCeti.ramificationIndex F E
  have he_pos : 0 < e_ram := TauCeti.ramificationIndex_pos (K := F) (L := E)
  let πF : Eˣ := Units.map (algebraMap F E : F →* E) ϖF
  let n : ℤ := (TauCeti.normalizedValuation E z).toAdd
  let u₀ : Eˣ := z ^ e_ram * πF ^ (-n)
  have hu₀ : u₀ ∈ TauCeti.unitFiltration E 0 := by
    rw [← TauCeti.ker_normalizedValuation, MonoidHom.mem_ker]
    have hvπ : TauCeti.normalizedValuation E πF = Multiplicative.ofAdd (e_ram : ℤ) := by
      have hv := TauCeti.normalizedValuation_algebraMap (K := F) (L := E) ϖF
      rw [(TauCeti.isUniformizer_def ϖF).mp hϖF, ← ofAdd_nsmul, nsmul_one] at hv
      exact hv
    have hvz : TauCeti.normalizedValuation E (z ^ e_ram) =
        Multiplicative.ofAdd ((e_ram : ℤ) * n) := by
      rw [map_pow, ← ofAdd_toAdd (TauCeti.normalizedValuation E z), ← ofAdd_nsmul, nsmul_eq_mul]
    have hvp : TauCeti.normalizedValuation E (πF ^ (-n)) =
        Multiplicative.ofAdd (-((e_ram : ℤ) * n)) := by
      rw [map_zpow, hvπ, ← ofAdd_zsmul, zsmul_eq_mul]
      exact congrArg Multiplicative.ofAdd (by simp [mul_comm])
    change TauCeti.normalizedValuation E (z ^ e_ram * πF ^ (-n)) = 1
    rw [map_mul, hvz, hvp, ← ofAdd_add, add_neg_cancel, ofAdd_zero]
  obtain ⟨m, hm, hum⟩ := exists_pow_mem_unitFiltration_of_zero N hu₀
  refine ⟨e_ram * m, Nat.mul_pos he_pos hm, ϖF ^ (n * (m : ℤ)), u₀ ^ m, hum, ?_⟩
  have hze : z ^ e_ram = πF ^ n * u₀ := by
    dsimp only [u₀]
    rw [mul_comm (z ^ e_ram) (πF ^ (-n)), ← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero,
      one_mul]
  calc z ^ (e_ram * m)
    _ = (z ^ e_ram) ^ m := pow_mul z e_ram m
    _ = (πF ^ n * u₀) ^ m := by rw [hze]
    _ = (πF ^ n) ^ m * u₀ ^ m := mul_pow (πF ^ n) u₀ m
    _ = πF ^ (n * (m : ℤ)) * u₀ ^ m := by rw [← zpow_natCast (πF ^ n) m, ← zpow_mul]
    _ = Units.map (algebraMap F E : F →* E) (ϖF ^ (n * (m : ℤ))) * u₀ ^ m := by rw [map_zpow]

/-- Space of smooth `Eˣ`-equivariant linear forms on `SteinbergSpace F ℂ` over a non-archimedean
local field `E` identified with `QuadraticAlgebra F d 0`, cut out by `U(E, N)`-local constancy. -/
def steinbergToricSmoothHomSpace (F E : Type*) [Field F] [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra F E] {d : F}
    (e : QuadraticAlgebra F d 0 ≃ₐ[F] E) (χ_E : Eˣ →* ℂˣ) :
    Submodule ℂ (PrincipalToric.SteinbergSpace F ℂ →ₗ[ℂ] ℂ) where
  carrier := {ℓ |
    (∀ (z : (QuadraticAlgebra F d 0)ˣ) (v : PrincipalToric.SteinbergSpace F ℂ),
      ℓ (PrincipalToric.steinbergAct (PrincipalToric.toricUnitHom d z) v) =
        (steinbergToricPullbackChar e χ_E z⁻¹ : ℂ) * ℓ v) ∧
    ∃ N : ℕ, ∀ u ∈ TauCeti.unitFiltration E N,
      ℓ (PrincipalToric.steinbergDiff d (Units.map e.symm.toAlgHom.toMonoidHom u)) = 0}
  add_mem' := by
    rintro ℓ₁ ℓ₂ ⟨hcov₁, N₁, hN₁⟩ ⟨hcov₂, N₂, hN₂⟩
    refine ⟨fun z v => by simp only [LinearMap.add_apply, hcov₁ z v, hcov₂ z v, mul_add],
      max N₁ N₂, fun u hu => ?_⟩
    have hu₁ := TauCeti.unitFiltration_antitone (K := E) (le_max_left N₁ N₂) hu
    have hu₂ := TauCeti.unitFiltration_antitone (K := E) (le_max_right N₁ N₂) hu
    simp only [LinearMap.add_apply, hN₁ u hu₁, hN₂ u hu₂, add_zero]
  zero_mem' := ⟨fun _ _ => by simp, 0, fun _ _ => rfl⟩
  smul_mem' := by
    rintro c ℓ ⟨hcov, N, hN⟩
    refine ⟨fun z v => ?_, N, fun u hu => by simp only [LinearMap.smul_apply, hN u hu, smul_zero]⟩
    simp only [LinearMap.smul_apply, smul_eq_mul, hcov z v]
    ring

/-- **Smooth Steinberg Trivial-Character Vanishing over Non-Archimedean Local Fields**: for *every*
quadratic extension `E / F` of non-archimedean local fields, `finrank Hom^{sm}(St, ℂ) = 0`. -/
theorem steinbergToric_finrank_smoothHomSpace_one_eq_zero (F E : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]
    {d : F} (hd : ¬ IsSquare d) (e : QuadraticAlgebra F d 0 ≃ₐ[F] E) :
    Module.finrank ℂ (steinbergToricSmoothHomSpace F E e 1) = 0 := by
  have hsub : Subsingleton (steinbergToricSmoothHomSpace F E e 1) := by
    refine Subsingleton.intro fun ℓ₁ ℓ₂ => ?_
    have hall : ∀ ℓ : steinbergToricSmoothHomSpace F E e 1,
        ∀ v : PrincipalToric.SteinbergSpace F ℂ, ℓ.1 v = 0 := by
      intro ℓ v
      obtain ⟨hcov_raw, N, hN⟩ := ℓ.2
      have hcov : ∀ (z : (QuadraticAlgebra F d 0)ˣ) (w : PrincipalToric.SteinbergSpace F ℂ),
          ℓ.1 (PrincipalToric.steinbergAct (PrincipalToric.toricUnitHom d z) w) = ℓ.1 w :=
        fun z w => by simpa [steinbergToricPullbackChar_one] using hcov_raw z w
      have hdiff_zero : ∀ z : (QuadraticAlgebra F d 0)ˣ,
          ℓ.1 (PrincipalToric.steinbergDiff d z) = 0 := fun z => by
        obtain ⟨M, hM, c, u, hu, hfac⟩ :=
          exists_pow_eq_base_mul_unitFiltration F E N (Units.map e.toAlgHom.toMonoidHom z)
        have hzM : z ^ M = PrincipalToric.baseFieldUnitHom d c *
            Units.map e.symm.toAlgHom.toMonoidHom u := by
          have hpull := congrArg (Units.map e.symm.toAlgHom.toMonoidHom) hfac
          have hlhs : Units.map e.symm.toAlgHom.toMonoidHom
              (Units.map e.toAlgHom.toMonoidHom z ^ M) = z ^ M := by
            rw [map_pow]
            exact congrArg (· ^ M) (Units.ext (e.symm_apply_apply (z : QuadraticAlgebra F d 0)))
          have hrhs : Units.map e.symm.toAlgHom.toMonoidHom
              (Units.map (algebraMap F E : F →* E) c * u) =
              PrincipalToric.baseFieldUnitHom d c * Units.map e.symm.toAlgHom.toMonoidHom u := by
            rw [map_mul]
            exact congrArg (· * Units.map e.symm.toAlgHom.toMonoidHom u)
              (Units.ext (e.symm.commutes (c : F)))
          exact hlhs.symm.trans (hpull.trans hrhs)
        have hM_val : (M : ℂ) * ℓ.1 (PrincipalToric.steinbergDiff d z) = 0 := by
          rw [← steinberg_trivial_pow hcov z M, hzM, steinberg_trivial_cocycle hcov,
            steinbergDiff_baseField_zero, map_zero, zero_add, hN u hu]
        exact (mul_eq_zero.mp hM_val).resolve_left (Nat.cast_ne_zero.mpr (by omega))
      rw [steinberg_eq_sum_diff_aux hd v, map_sum]
      exact Finset.sum_eq_zero fun q _ => by rw [map_smul, hdiff_zero, smul_zero]
    exact Subtype.ext (LinearMap.ext fun v => (hall ℓ₁ v).trans (hall ℓ₂ v).symm)
  exact Module.finrank_zero_of_subsingleton

/-- For smooth `χ_E ≠ 1` trivial on `Fˣ`, `steinbergToricSmoothHomSpace` equals
`SteinbergToricHomSpace` and has dimension `1`. -/
theorem steinbergToricSmoothHomSpace_eq_of_ne_one (F E : Type*) [Field F] [Field E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra F E] {d : F}
    (hd : ¬ IsSquare d) (e : QuadraticAlgebra F d 0 ≃ₐ[F] E) {χ_E : Eˣ →* ℂˣ}
    (htriv : ∀ c : Fˣ, χ_E (Units.map (algebraMap F E : F →* E) c) = 1)
    (hsmooth : ∃ N₀ : ℕ, ∀ u ∈ TauCeti.unitFiltration E N₀, χ_E u = 1) (hne : χ_E ≠ 1) :
    steinbergToricSmoothHomSpace F E e χ_E =
        PrincipalToric.SteinbergToricHomSpace F ℂ d (steinbergToricPullbackChar e χ_E) ∧
      Module.finrank ℂ (steinbergToricSmoothHomSpace F E e χ_E) = 1 := by
  let χ := steinbergToricPullbackChar e χ_E
  have hcent : ∀ c : Fˣ, χ (PrincipalToric.baseFieldUnitHom d c) = 1 := fun c =>
    (steinbergToricPullbackChar_baseField e χ_E c).trans (htriv c)
  have hχ_ne : χ ≠ 1 := fun h1 => hne ((steinbergToricPullbackChar_eq_one_iff e χ_E).mp h1)
  have hcent1 : ∀ c : Fˣ,
      (1 : Fˣ →* ℂˣ) c * (1 : Fˣ →* ℂˣ) c * χ (PrincipalToric.baseFieldUnitHom d c) = 1 :=
    fun c => by simp [hcent c]
  obtain ⟨N₀, hN₀⟩ := hsmooth
  let eqv := PrincipalToric.steinbergToricHomEquivOfNeOne (C := ℂ) hd hcent hχ_ne
  let ℓ₀ : PrincipalToric.SteinbergToricHomSpace F ℂ d χ :=
    ⟨(PrincipalToric.toricPeriodFunctional hd hcent1).1.comp
        (PrincipalToric.SteinbergSpace F ℂ).subtype,
      fun z v => (PrincipalToric.toricPeriodFunctional hd hcent1).2 z v.1⟩
  have hℓ₀_diff : ∀ u : Eˣ,
      ℓ₀.1 (PrincipalToric.steinbergDiff d (Units.map e.symm.toAlgHom.toMonoidHom u)) =
        (χ_E u : ℂ) - 1 := fun u => by
    let zu : (QuadraticAlgebra F d 0)ˣ := Units.map e.symm.toAlgHom.toMonoidHom u
    change (PrincipalToric.toricPeriodFunctional hd hcent1).1
      ((PrincipalToric.toricUnitHom d zu)⁻¹ • PrincipalToric.unitBorelSection 1 1 -
        PrincipalToric.unitBorelSection 1 1) = (χ_E u : ℂ) - 1
    rw [map_sub, ← map_inv (PrincipalToric.toricUnitHom d) zu,
      (PrincipalToric.toricPeriodFunctional hd hcent1).2 zu⁻¹
        (PrincipalToric.unitBorelSection 1 1),
      inv_inv, PrincipalToric.toricPeriodFunctional_unitBorelSection hd hcent1, mul_one]
    have hχzu : χ zu = χ_E u := congrArg χ_E (Units.ext (e.apply_symm_apply (u : E)))
    rw [hχzu]
  have hℓ₀_smooth : ∀ u ∈ TauCeti.unitFiltration E N₀,
      ℓ₀.1 (PrincipalToric.steinbergDiff d (Units.map e.symm.toAlgHom.toMonoidHom u)) = 0 :=
    fun u hu => by rw [hℓ₀_diff u, hN₀ u hu, Units.val_one, sub_self]
  have heq : steinbergToricSmoothHomSpace F E e χ_E =
      PrincipalToric.SteinbergToricHomSpace F ℂ d χ := by
    ext ℓ
    refine ⟨fun h => h.1, fun h => ⟨h, N₀, fun u hu => ?_⟩⟩
    let ℓ_sub : PrincipalToric.SteinbergToricHomSpace F ℂ d χ := ⟨ℓ, h⟩
    have h1_ne : eqv ℓ₀ ≠ 0 := fun h0 => by
      have hℓ₀_zero : ℓ₀ = 0 := eqv.injective (h0.trans (map_zero eqv).symm)
      obtain ⟨u₁, hu₁⟩ : ∃ u₁ : Eˣ, χ_E u₁ ≠ 1 := by
        by_contra hall
        exact hne (MonoidHom.ext fun w => by_contra fun hw => hall ⟨w, hw⟩)
      have hz0 : ℓ₀.1 (PrincipalToric.steinbergDiff d
          (Units.map e.symm.toAlgHom.toMonoidHom u₁)) = 0 :=
        congrArg (fun L : PrincipalToric.SteinbergToricHomSpace F ℂ d χ =>
          L.1 (PrincipalToric.steinbergDiff d _)) hℓ₀_zero
      exact hu₁ (Units.ext (sub_eq_zero.mp ((hℓ₀_diff u₁).symm.trans hz0)))
    have hprop : ℓ_sub = (eqv ℓ_sub / eqv ℓ₀) • ℓ₀ :=
      eqv.injective (by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h1_ne])
    have hlin : ℓ = (eqv ℓ_sub / eqv ℓ₀) • ℓ₀.1 := congrArg Subtype.val hprop
    rw [hlin, LinearMap.smul_apply, hℓ₀_smooth u hu, smul_zero]
  exact ⟨heq,
    heq.symm ▸ PrincipalToric.finrank_steinbergToricHomSpace_eq_one_of_ne_one hd hcent hχ_ne⟩

/-- **Headline Non-Archimedean Steinberg vs Division-Quaternion Saito-Tunnell Theorem**:
over any quadratic extension `E / F` of non-archimedean local fields (`Invertible (2 : F)`) and
smooth `χ_E` trivial on `Fˣ` with division `D = ℍ[F, d, b]`, `finrank Hom^{sm}(St) +
finrank Hom(1_{Dˣ}) = 1` and each equals `1` iff `steinbergBaseChangeEps = χ_E(-1) * inv(B)`. -/
theorem saitoTunnell_steinberg_localField_dichotomy (F E : Type*) [Field F] [Invertible (2 : F)]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]
    [Algebra.IsQuadraticExtension F E] {d b : Fˣ} (hd : ¬ IsSquare (d : F))
    (hdiv : OptimalTorus.hasseSign d b = -1) (e : QuadraticAlgebra F (d : F) 0 ≃ₐ[F] E)
    {χ_E : Eˣ →* ℂˣ} (htriv : ∀ c : Fˣ, χ_E (Units.map (algebraMap F E : F →* E) c) = 1)
    (hsmooth : ∃ N₀ : ℕ, ∀ u ∈ TauCeti.unitFiltration E N₀, χ_E u = 1) :
    let χ := steinbergToricPullbackChar e χ_E
    Module.finrank ℂ (steinbergToricSmoothHomSpace F E e χ_E) +
        Module.finrank ℂ (PrincipalToric.QuatToricHomSpace F ℂ (d : F) (b : F) χ) = 1 ∧
      (Module.finrank ℂ (steinbergToricSmoothHomSpace F E e χ_E) = 1 ↔
        LocalHasse.steinbergBaseChangeEps E χ_E =
          χ_E (-1) * localHasseSignUnit (OptimalTorus.hasseSign 1 b)) ∧
      (Module.finrank ℂ (PrincipalToric.QuatToricHomSpace F ℂ (d : F) (b : F) χ) = 1 ↔
        LocalHasse.steinbergBaseChangeEps E χ_E =
          χ_E (-1) * localHasseSignUnit (OptimalTorus.hasseSign d b)) := by
  intro χ
  have hneg1 : χ_E (-1) = 1 := LocalHasse.char_neg_one_eq_one_of_trivial_on_base htriv
  obtain ⟨heps_one, heps_ne⟩ := LocalHasse.steinbergBaseChangeEps_dichotomy F E htriv
  obtain ⟨hq_one, hq_ne⟩ :=
    PrincipalToric.finrank_quatToricHomSpace_dichotomy (C := ℂ) (d : F) (b : F) χ
  rw [OptimalTorus.hasseSign_one_left, hdiv, localHasseSignUnit_one, localHasseSignUnit_neg_one,
    hneg1, one_mul, one_mul]
  by_cases hχE : χ_E = 1
  · have hχ : χ = 1 := (steinbergToricPullbackChar_eq_one_iff e χ_E).mpr hχE
    have hst0 : Module.finrank ℂ (steinbergToricSmoothHomSpace F E e χ_E) = 0 := by
      rw [hχE]
      exact steinbergToric_finrank_smoothHomSpace_one_eq_zero F E hd e
    rw [hst0, hq_one hχ, heps_one hχE, zero_add]
    exact ⟨rfl, ⟨fun h => absurd h zero_ne_one, fun h => absurd h.symm one_ne_neg_one_complexUnits⟩,
      ⟨fun _ => rfl, fun _ => rfl⟩⟩
  · have hχ : χ ≠ 1 := fun h1 => hχE ((steinbergToricPullbackChar_eq_one_iff e χ_E).mp h1)
    have hst1 : Module.finrank ℂ (steinbergToricSmoothHomSpace F E e χ_E) = 1 :=
      (steinbergToricSmoothHomSpace_eq_of_ne_one F E hd e htriv hsmooth hχE).2
    rw [hst1, hq_ne hχ, heps_ne hχE, add_zero]
    exact ⟨rfl, ⟨fun _ => rfl, fun _ => rfl⟩,
      ⟨fun h => absurd h zero_ne_one, fun h => absurd h one_ne_neg_one_complexUnits⟩⟩

/-- Combined algebraic Steinberg-plus-quaternion toric Hom-space dimension sum over `F` and `C`. -/
def steinbergToricTotalRank (F C : Type*) [Field F] [Field C] (d b : F)
    (χ : (QuadraticAlgebra F d 0)ˣ →* Cˣ) : ℕ :=
  Module.finrank C (PrincipalToric.SteinbergToricHomSpace F C d χ) +
    Module.finrank C (PrincipalToric.QuatToricHomSpace F C d b χ)

/-- Definitional expansion of `steinbergToricTotalRank`. -/
theorem steinbergToricTotalRank_def (F C : Type*) [Field F] [Field C] (d b : F)
    (χ : (QuadraticAlgebra F d 0)ˣ →* Cˣ) :
    steinbergToricTotalRank F C d b χ =
      Module.finrank C (PrincipalToric.SteinbergToricHomSpace F C d χ) +
        Module.finrank C (PrincipalToric.QuatToricHomSpace F C d b χ) := rfl

/-- For nonsquare `d` and `χ ≠ 1` trivial on `Fˣ`, `steinbergToricTotalRank F C d b χ = 1`. -/
theorem steinbergToricTotalRank_eq_one_of_ne_one {F C : Type*} [Field F] [Field C] {d : F}
    (hd : ¬ IsSquare d) (b : F) {χ : (QuadraticAlgebra F d 0)ˣ →* Cˣ}
    (hcent : ∀ c : Fˣ, χ (PrincipalToric.baseFieldUnitHom d c) = 1) (hχ : χ ≠ 1) :
    steinbergToricTotalRank F C d b χ = 1 :=
  PrincipalToric.saito_tunnell_sum_of_ne_one hd b hcent hχ

/-- **Discrete / Finite-Field Steinberg vs Quaternion Saito-Tunnell Dichotomy**: over finite `F`
and `CharZero C`, `steinbergToricTotalRank F C d b χ = 1` across both `χ = 1` and `χ ≠ 1`. -/
theorem saitoTunnell_steinberg_finiteField_dichotomy {F C : Type*} [Field F] [Finite F]
    [Field C] [CharZero C] {d : F} (hd : ¬ IsSquare d) (b : F)
    {χ : (QuadraticAlgebra F d 0)ˣ →* Cˣ}
    (hcent : ∀ c : Fˣ, χ (PrincipalToric.baseFieldUnitHom d c) = 1) :
    steinbergToricTotalRank F C d b χ = 1 ∧
      (Module.finrank C (PrincipalToric.SteinbergToricHomSpace F C d χ) = 1 ↔ χ ≠ 1) ∧
      (Module.finrank C (PrincipalToric.QuatToricHomSpace F C d b χ) = 1 ↔ χ = 1) := by
  have hsum : steinbergToricTotalRank F C d b χ = 1 :=
    PrincipalToric.saito_tunnell_steinberg_quat_sum hd b hcent
  obtain ⟨hq1, hq0⟩ := PrincipalToric.finrank_quatToricHomSpace_dichotomy (C := C) d b χ
  by_cases hχ : χ = 1
  · subst hχ
    have hst0 := PrincipalToric.finrank_steinbergToricHomSpace_one_eq_zero (C := C) hd
    exact ⟨hsum, ⟨fun h1 => absurd (hst0.symm.trans h1) zero_ne_one, fun hne => absurd rfl hne⟩,
      ⟨fun _ => rfl, hq1⟩⟩
  · have hst1 := PrincipalToric.finrank_steinbergToricHomSpace_eq_one_of_ne_one hd hcent hχ
    exact ⟨hsum, ⟨fun _ => hχ, fun _ => hst1⟩,
      ⟨fun h1 => absurd ((hq0 hχ).symm.trans h1) zero_ne_one, fun h1 => absurd h1 hχ⟩⟩

/-- **Split Quadratic Steinberg Root-Number Complement**: on `E = F × F`, every `χ` trivial on
diagonal `Fˣ` satisfies `splitSteinbergBaseChangeEps F χ = +1 = inv(M₂(F))`. -/
theorem saitoTunnell_splitSteinberg_rootNumber (F : Type*) [Field F] [Invertible (2 : F)]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {χ : (F × F)ˣ →* ℂˣ}
    (htriv : ∀ c : Fˣ,
      χ (Units.map (RingHom.prod (RingHom.id F) (RingHom.id F) : F →* F × F) c) = 1)
    (b : Fˣ) :
    LocalHasse.splitSteinbergBaseChangeEps F χ =
      localHasseSignUnit (OptimalTorus.hasseSign 1 b) := by
  rw [LocalHasse.splitSteinbergBaseChangeEps_eq_one F htriv, OptimalTorus.hasseSign_one_left,
    localHasseSignUnit_one]

/-- **Inert vs Totally Ramified Mechanism and Weil-Deligne Factorization of Steinberg Root
Numbers**: ramification dichotomy and factorization via `principalToricBaseChangeEps`. -/
theorem steinbergToric_inert_vs_ramified_mechanism (F E : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]
    [Algebra.IsQuadraticExtension F E] {d : F} (T : LocalHasse.TateRootFactor F d)
    (e : QuadraticAlgebra F d 0 ≃ₐ[F] E) (μ₀ : Fˣ →* ℂˣ) {χ_E : Eˣ →* ℂˣ}
    (htriv : ∀ c : Fˣ, χ_E (Units.map (algebraMap F E : F →* E) c) = 1) :
    (TauCeti.IsUnramified F E ∨ TauCeti.IsTotallyRamified F E) ∧
      (TauCeti.IsUnramified F E → χ_E ≠ 1 → ¬ LocalHasse.IsUnramifiedLocalChar E χ_E) ∧
      (TauCeti.IsTotallyRamified F E → χ_E ≠ 1 → LocalHasse.IsUnramifiedLocalChar E χ_E →
        ∀ ϖE : Eˣ, TauCeti.IsUniformizer E ϖE → χ_E ϖE = -1) ∧
      LocalHasse.steinbergBaseChangeEps E χ_E =
        principalToricBaseChangeEps T μ₀ μ₀⁻¹ (steinbergToricPullbackChar e χ_E) *
          LocalHasse.steinbergMonodromyFactor E χ_E := by
  have htriv_e : ∀ c : Fˣ, χ_E (Units.map (e.toRingEquiv.toMonoidHom.comp
      (algebraMap F (QuadraticAlgebra F d 0) : F →* QuadraticAlgebra F d 0)) c) = 1 := fun c => by
    have heq : Units.map (e.toRingEquiv.toMonoidHom.comp
        (algebraMap F (QuadraticAlgebra F d 0) : F →* QuadraticAlgebra F d 0)) c =
        Units.map (algebraMap F E : F →* E) c := Units.ext (e.commutes (c : F))
    rw [heq]
    exact htriv c
  refine ⟨LocalHasse.quadraticExtension_unramified_or_totallyRamified F E,
    fun hin hne => LocalHasse.not_isUnramifiedLocalChar_of_inert_ne_one F E hin htriv hne,
    fun hram hne hunr ϖE hϖE =>
      LocalHasse.apply_uniformizer_eq_neg_one_of_ramified_unramifiedChar F E hram htriv hne hunr
        hϖE, ?_⟩
  rw [principalToricBaseChangeEps_def]
  exact LocalHasse.steinbergBaseChangeEps_eq_weil_mul_monodromy E T e.toRingEquiv μ₀ htriv_e

end SteinbergSaitoTunnell

/-! ### 4. Archimedean Discrete Series `(𝒟_{2k}, Sym^{2k-2}(ℍ))` Saito-Tunnell Dichotomy -/

section ArchimedeanSaitoTunnell

/-- Canonical `ℤˣ`-valued root-number sign `ε_∞(k, m)` (`-1` if `|m| < k`, `+1` if `k ≤ |m|`). -/
def archimedeanDichotomyRootSign (k : ℕ) (m : ℤ) : ℤˣ := if m.natAbs < k then -1 else 1

/-- Definitional expansion of `archimedeanDichotomyRootSign`. -/
theorem archimedeanDichotomyRootSign_def (k : ℕ) (m : ℤ) :
    archimedeanDichotomyRootSign k m = if m.natAbs < k then -1 else 1 := rfl

/-- Parity symmetry `archimedeanDichotomyRootSign k (-m) = archimedeanDichotomyRootSign k m`. -/
@[simp] theorem archimedeanDichotomyRootSign_neg (k : ℕ) (m : ℤ) :
    archimedeanDichotomyRootSign k (-m) = archimedeanDichotomyRootSign k m := by
  simp [archimedeanDichotomyRootSign, Int.natAbs_neg]

/-- At `k = 0`, `archimedeanDichotomyRootSign 0 m = 1` for every `m : ℤ`. -/
@[simp] theorem archimedeanDichotomyRootSign_zero_left (m : ℤ) :
    archimedeanDichotomyRootSign 0 m = 1 := by simp [archimedeanDichotomyRootSign]

/-- Casting `archimedeanDichotomyRootSign k m` to `ℂ` recovers `discreteSeriesRootNumber k m`. -/
theorem archimedeanDichotomy_coe_rootSign {k : ℕ} (hk : 1 ≤ k) (m : ℤ) :
    (((archimedeanDichotomyRootSign k m : ℤˣ) : ℤ) : ℂ) =
      LocalHasse.discreteSeriesRootNumber k m := by
  rw [archimedeanDichotomyRootSign_def, LocalHasse.archimedeanDiscreteRootNumber hk m]
  split_ifs
  · norm_num
  · norm_num

/-- Total toric multiplicity sum across `ℍ[ℝ]ˣ` (`Sym^{2k-2}`) and `PGL₂(ℝ)` (`𝒟_{2k}`). -/
def archimedeanDichotomyTotalRank (k : ℕ) (m : ℤ) : ℕ :=
  Module.finrank ℂ (ArchimedeanToric.QuatToricHom k m) +
    Module.finrank ℂ (ArchimedeanToric.SplitDiscreteToricHom k m)

/-- Definitional expansion of `archimedeanDichotomyTotalRank`. -/
theorem archimedeanDichotomyTotalRank_def (k : ℕ) (m : ℤ) :
    archimedeanDichotomyTotalRank k m =
      Module.finrank ℂ (ArchimedeanToric.QuatToricHom k m) +
        Module.finrank ℂ (ArchimedeanToric.SplitDiscreteToricHom k m) := rfl

/-- Unconditional multiplicity-one sum `archimedeanDichotomyTotalRank k m = 1` for `k ≥ 1`. -/
@[simp] theorem archimedeanDichotomyTotalRank_of_pos {k : ℕ} (hk : 1 ≤ k) (m : ℤ) :
    archimedeanDichotomyTotalRank k m = 1 :=
  ArchimedeanToric.finrank_quatToricHom_add_splitDiscreteToricHom hk m

/-- Bridge between `LocalHasse.archimedeanChar (2 * m)` and `ArchimedeanToric.torusPhase z m`. -/
theorem archimedeanDichotomy_char_eq_torusPhase (z : ℂˣ) (m : ℤ) :
    ((LocalHasse.archimedeanChar (2 * m) (LocalHasse.complexQuadUnitsEquiv.symm z) : ℂˣ) : ℂ) =
        ArchimedeanToric.torusPhase z m ∧
      LocalHasse.archimedeanChar (2 * m) (-1) = 1 := by
  refine ⟨?_, ?_⟩
  · have hval : ((LocalHasse.archimedeanChar (2 * m)
        (LocalHasse.complexQuadUnitsEquiv.symm z) : ℂˣ) : ℂ) =
        ArchimedeanToric.unitPhase z ^ (2 * m) := by
      change (((LocalHasse.unitCirclePhaseHom
        (LocalHasse.complexQuadUnitsEquiv (LocalHasse.complexQuadUnitsEquiv.symm z))) ^
          (2 * m) : ℂˣ) : ℂ) = ((z : ℂ) / ((‖(z : ℂ)‖ : ℝ) : ℂ)) ^ (2 * m)
      rw [MulEquiv.apply_symm_apply, Units.val_zpow_eq_zpow_val]
      rfl
    rw [hval, ArchimedeanToric.unitPhase_zpow_two_mul]
  · rw [LocalHasse.archimedeanChar_neg_one, zpow_mul]
    exact Units.ext (by norm_num [zpow_two])

/-- **Definite Quaternionic Archimedean Saito-Tunnell Equivalence**: for `k ≥ 1` and `m : ℤ`,
`finrank QuatToricHom k m = 1` iff `|m| < k`, iff `discreteSeriesRootNumber = (-1, -1)_ℝ = -1`. -/
theorem archimedeanDichotomy_quat_iff_hasseSign {k : ℕ} (hk : 1 ≤ k) (m : ℤ) :
    (Module.finrank ℂ (ArchimedeanToric.QuatToricHom k m) = 1 ↔
        LocalHasse.discreteSeriesRootNumber k m =
          (((OptimalTorus.hasseSign (-1 : ℝˣ) (-1 : ℝˣ) : ℤˣ) : ℤ) : ℂ)) ∧
      (Module.finrank ℂ (ArchimedeanToric.QuatToricHom k m) = 1 ↔
        archimedeanDichotomyRootSign k m = OptimalTorus.hasseSign (-1 : ℝˣ) (-1 : ℝˣ)) ∧
      (Module.finrank ℂ (ArchimedeanToric.QuatToricHom k m) = 1 ↔ m.natAbs < k) := by
  have hham : OptimalTorus.hasseSign (-1 : ℝˣ) (-1 : ℝˣ) = -1 :=
    OptimalTorus.hasseSign_real_hamilton
  have hlt_iff : Module.finrank ℂ (ArchimedeanToric.QuatToricHom k m) = 1 ↔ m.natAbs < k := by
    by_cases hm : m.natAbs < k
    · exact ⟨fun _ => hm, fun _ => ArchimedeanToric.finrank_quatToricHom_of_lt hk hm⟩
    · have h0 := ArchimedeanToric.finrank_quatToricHom_of_le hk (not_lt.mp hm)
      exact ⟨fun h1 => absurd (h0.symm.trans h1) zero_ne_one, fun hlt => absurd hlt hm⟩
  have hsign_iff : archimedeanDichotomyRootSign k m = OptimalTorus.hasseSign (-1 : ℝˣ) (-1 : ℝˣ) ↔
      m.natAbs < k := by
    rw [archimedeanDichotomyRootSign_def, hham]
    split_ifs with hm
    · exact ⟨fun _ => hm, fun _ => rfl⟩
    · exact ⟨fun h => absurd h (by decide), fun hlt => absurd hlt hm⟩
  have hcoe_iff : LocalHasse.discreteSeriesRootNumber k m =
        (((OptimalTorus.hasseSign (-1 : ℝˣ) (-1 : ℝˣ) : ℤˣ) : ℤ) : ℂ) ↔
      archimedeanDichotomyRootSign k m = OptimalTorus.hasseSign (-1 : ℝˣ) (-1 : ℝˣ) := by
    rw [← archimedeanDichotomy_coe_rootSign hk m]
    exact ⟨fun hc => Units.ext (Int.cast_injective hc),
      fun hu => congrArg (fun u : ℤˣ => ((u : ℤ) : ℂ)) hu⟩
  exact ⟨hlt_iff.trans (hsign_iff.symm.trans hcoe_iff.symm), hlt_iff.trans hsign_iff.symm, hlt_iff⟩

/-- **Split Indefinite Archimedean Saito-Tunnell Equivalence**: for `k ≥ 1` and `m : ℤ`,
`finrank SplitDiscreteToricHom k m = 1` iff `k ≤ |m|`, iff `discreteSeriesRootNumber = +1`. -/
theorem archimedeanDichotomy_split_iff_hasseSign {k : ℕ} (hk : 1 ≤ k) (m : ℤ) :
    (Module.finrank ℂ (ArchimedeanToric.SplitDiscreteToricHom k m) = 1 ↔
        LocalHasse.discreteSeriesRootNumber k m =
          (((OptimalTorus.hasseSign (1 : ℝˣ) (-1 : ℝˣ) : ℤˣ) : ℤ) : ℂ)) ∧
      (Module.finrank ℂ (ArchimedeanToric.SplitDiscreteToricHom k m) = 1 ↔
        archimedeanDichotomyRootSign k m = OptimalTorus.hasseSign (1 : ℝˣ) (-1 : ℝˣ)) ∧
      (Module.finrank ℂ (ArchimedeanToric.SplitDiscreteToricHom k m) = 1 ↔ k ≤ m.natAbs) := by
  have hsp : OptimalTorus.hasseSign (1 : ℝˣ) (-1 : ℝˣ) = 1 :=
    OptimalTorus.hasseSign_one_left (-1 : ℝˣ)
  have hle_iff : Module.finrank ℂ (ArchimedeanToric.SplitDiscreteToricHom k m) = 1 ↔
      k ≤ m.natAbs := by
    by_cases hm : m.natAbs < k
    · have h0 := ArchimedeanToric.finrank_splitDiscreteToricHom_of_lt hm
      exact ⟨fun h1 => absurd (h0.symm.trans h1) zero_ne_one, fun hle => absurd hm (not_lt.mpr hle)⟩
    · exact ⟨fun _ => not_lt.mp hm,
        fun _ => ArchimedeanToric.finrank_splitDiscreteToricHom_of_le (not_lt.mp hm)⟩
  have hsign_iff : archimedeanDichotomyRootSign k m = OptimalTorus.hasseSign (1 : ℝˣ) (-1 : ℝˣ) ↔
      k ≤ m.natAbs := by
    rw [archimedeanDichotomyRootSign_def, hsp]
    split_ifs with hm
    · exact ⟨fun h => absurd h (by decide), fun hle => absurd hm (not_lt.mpr hle)⟩
    · exact ⟨fun _ => not_lt.mp hm, fun _ => rfl⟩
  have hcoe_iff : LocalHasse.discreteSeriesRootNumber k m =
        (((OptimalTorus.hasseSign (1 : ℝˣ) (-1 : ℝˣ) : ℤˣ) : ℤ) : ℂ) ↔
      archimedeanDichotomyRootSign k m = OptimalTorus.hasseSign (1 : ℝˣ) (-1 : ℝˣ) := by
    rw [← archimedeanDichotomy_coe_rootSign hk m]
    exact ⟨fun hc => Units.ext (Int.cast_injective hc),
      fun hu => congrArg (fun u : ℤˣ => ((u : ℤ) : ℂ)) hu⟩
  exact ⟨hle_iff.trans (hsign_iff.symm.trans hcoe_iff.symm), hle_iff.trans hsign_iff.symm, hle_iff⟩

/-- **Headline Archimedean Discrete-Series Saito-Tunnell Theorem**: unites `dim Sym^{2k-2}(ℍ) =
2k - 1`, Casimir eigenvalue `4k(k - 1)`, root-number equivalences, and `finrank` sum `1`. -/
theorem saitoTunnell_archimedean_discreteSeries {k : ℕ} (hk : 1 ≤ k) (m : ℤ) :
    Module.finrank ℂ (ArchimedeanToric.HomogPoly2 (2 * k - 2)) = 2 * k - 1 ∧
      (∀ v : ArchimedeanToric.DiscreteSeriesHC k,
        ArchimedeanToric.sl2Casimir k v = (4 * (k : ℂ) * ((k : ℂ) - 1)) • v) ∧
      (Module.finrank ℂ (ArchimedeanToric.QuatToricHom k m) = 1 ↔
        LocalHasse.discreteSeriesRootNumber k m =
          (((OptimalTorus.hasseSign (-1 : ℝˣ) (-1 : ℝˣ) : ℤˣ) : ℤ) : ℂ)) ∧
      (Module.finrank ℂ (ArchimedeanToric.SplitDiscreteToricHom k m) = 1 ↔
        LocalHasse.discreteSeriesRootNumber k m =
          (((OptimalTorus.hasseSign (1 : ℝˣ) (-1 : ℝˣ) : ℤˣ) : ℤ) : ℂ)) ∧
      archimedeanDichotomyTotalRank k m = 1 ∧
      Xor (Nontrivial (ArchimedeanToric.QuatToricHom k m))
        (Nontrivial (ArchimedeanToric.SplitDiscreteToricHom k m)) :=
  ⟨ArchimedeanToric.finrank_homogPoly2_even hk, ArchimedeanToric.sl2Casimir_apply hk,
    (archimedeanDichotomy_quat_iff_hasseSign hk m).1,
    (archimedeanDichotomy_split_iff_hasseSign hk m).1,
    archimedeanDichotomyTotalRank_of_pos hk m, ArchimedeanToric.archimedean_toric_xor hk m⟩

/-- Unique Archimedean Hasse-sign selector: `archimedeanDichotomyRootSign k m` is the unique sign
`inv_B ∈ ℤˣ` solving `discreteSeriesRootNumber k m = localHasseSignUnit inv_B`. -/
theorem saitoTunnell_archimedean_selector_unique {k : ℕ} (hk : 1 ≤ k) (m : ℤ) :
    ∃! inv_B : ℤˣ,
      LocalHasse.discreteSeriesRootNumber k m = ((localHasseSignUnit inv_B : ℂˣ) : ℂ) :=
  ⟨archimedeanDichotomyRootSign k m, by
    dsimp only
    rw [localHasse_coe_signUnit, archimedeanDichotomy_coe_rootSign hk m], fun inv_B h => by
    dsimp only at h
    rw [← archimedeanDichotomy_coe_rootSign hk m, localHasse_coe_signUnit] at h
    exact Units.ext (Int.cast_injective h).symm⟩

/-- **Archimedean Unitary Binomial Norm, Operator-Norm Bound, and Harish-Chandra `(𝔤𝔩₂, SO(2))`
Structure**: `SU(2)`-invariance of `binomNormSq`, central norm ratio, and `𝔰𝔩₂` Lie relations. -/
theorem archimedeanDichotomy_unitary_norm_and_sl2 {k : ℕ} (hk : 1 ≤ k) (z : ℂˣ)
    (P : ArchimedeanToric.HomogPoly2 (2 * k - 2)) :
    (ArchimedeanToric.binomNormSq (ArchimedeanToric.complexQuatUnit z • P) =
        ArchimedeanToric.binomNormSq P ∧
      ArchimedeanToric.binomNormSq (TauCeti.Quaternion.jUnit • P) =
        ArchimedeanToric.binomNormSq P) ∧
      Complex.normSq ((ArchimedeanToric.quatToricFunctional k 0 hk hk).1 P) ≤
        ArchimedeanToric.toricNormRatio k * ArchimedeanToric.binomNormSq P ∧
      ¬ FiniteDimensional ℂ (ArchimedeanToric.DiscreteSeriesHC k) ∧
      (ArchimedeanToric.sl2Raise k).comp (ArchimedeanToric.sl2Lower k) -
          (ArchimedeanToric.sl2Lower k).comp (ArchimedeanToric.sl2Raise k) =
        ArchimedeanToric.sl2H k ∧
      (ArchimedeanToric.weylReflect k).comp (ArchimedeanToric.sl2Raise k) =
        (ArchimedeanToric.sl2Lower k).comp (ArchimedeanToric.weylReflect k) := by
  obtain ⟨hz, _, hj⟩ := ArchimedeanToric.binomNormSq_unitary_invariance hk z P
  exact ⟨⟨hz, hj⟩, (ArchimedeanToric.normSq_quatToricFunctional_zero k hk).2 P,
    ArchimedeanToric.not_finiteDimensional_discreteSeriesHC k,
    ArchimedeanToric.commutator_sl2Raise_sl2Lower hk,
    (ArchimedeanToric.weylReflect_intertwines_sl2 k).2⟩

end ArchimedeanSaitoTunnell

/-! ### 5. Concrete Arithmetic Witnesses & Hypothesis-Sharpness Theorems -/

section WitnessesAndSharpness

local instance instFactNotIsSquareNegOneRat : Fact (¬ IsSquare (-1 : ℚ)) :=
  ⟨PrincipalToric.not_isSquare_neg_one_rat⟩
local instance instFactNotIsSquareNegOneZMod3 : Fact (¬ IsSquare (-1 : ZMod 3)) :=
  ⟨PrincipalToric.not_isSquare_neg_one_zmod3⟩

/-- **Unified Weight-2 Central Heegner Witness (`k = 1, m = 0`)**: `discreteSeriesRootNumber 1 0 =
-1 = hasseSign (-1, -1)_ℝ`, `ℍ[ℝ]ˣ` carries the unique `1`-dimensional toric period, and `ω ↦ i`. -/
theorem saitoTunnell_heegner_weight_two :
    Module.finrank ℂ (ArchimedeanToric.QuatToricHom 1 0) = 1 ∧
      Module.finrank ℂ (ArchimedeanToric.SplitDiscreteToricHom 1 0) = 0 ∧
      archimedeanDichotomyRootSign 1 0 = -1 ∧ archimedeanDichotomyTotalRank 1 0 = 1 ∧
      LocalHasse.discreteSeriesRootNumber 1 0 =
        ((localHasseSignUnit (OptimalTorus.hasseSign (-1 : ℝˣ) (-1 : ℝˣ)) : ℂˣ) : ℂ) ∧
      ArchimedeanToric.toricNormRatio 1 = 1 ∧
      (∃ (hns : ¬ IsSquare (-1 : ℝ)) (uI : OptimalTorus.pureQuatSquareSet ℝ (-1) (-1) (-1)),
        optimalTorusEmbedEquiv (-1 : ℝ) (-1 : ℝ) hns uI QuadraticAlgebra.omega =
          (⟨0, 1, 0, 0⟩ : ℍ[ℝ,-1,-1])) := by
  obtain ⟨_, hq1, hs0, hratio⟩ := ArchimedeanToric.heegner_weight_two_witness
  have hroot : LocalHasse.discreteSeriesRootNumber 1 0 =
      ((localHasseSignUnit (OptimalTorus.hasseSign (-1 : ℝˣ) (-1 : ℝˣ)) : ℂˣ) : ℂ) := by
    rw [LocalHasse.discreteSeriesRootNumber_one_zero, OptimalTorus.hasseSign_real_hamilton,
      localHasseSignUnit_neg_one]
    norm_num
  have hns : ¬ IsSquare (-1 : ℝ) := fun ⟨x, hx⟩ => by nlinarith [sq_nonneg x]
  let uI : OptimalTorus.pureQuatSquareSet ℝ (-1) (-1) (-1) :=
    ⟨⟨0, 1, 0, 0⟩, rfl, QuaternionAlgebra.ext (by simp) (by simp) (by simp) (by simp)⟩
  exact ⟨hq1, hs0, by decide, archimedeanDichotomyTotalRank_of_pos (by decide) 0, hroot, hratio,
    ⟨hns, uI, by rw [optimalTorusEmbedEquiv_apply, OptimalTorus.pureTorusEmbed_omega]⟩⟩

/-- **Unified Split Weight-2 Maass-Shift Witness (`k = 1, m = 1`)**: `discreteSeriesRootNumber 1 1 =
+1 = hasseSign (1, -1)_ℝ`, selecting `𝒟₂` while `QuatToricHom 1 1` vanishes. -/
theorem saitoTunnell_split_weight_two :
    Module.finrank ℂ (ArchimedeanToric.QuatToricHom 1 1) = 0 ∧
      Module.finrank ℂ (ArchimedeanToric.SplitDiscreteToricHom 1 1) = 1 ∧
      archimedeanDichotomyRootSign 1 1 = 1 ∧ archimedeanDichotomyTotalRank 1 1 = 1 ∧
      LocalHasse.discreteSeriesRootNumber 1 1 =
        ((localHasseSignUnit (OptimalTorus.hasseSign (1 : ℝˣ) (-1 : ℝˣ)) : ℂˣ) : ℂ) ∧
      steinbergToricPullbackChar LocalHasse.complexQuadAlgEquiv 1 = 1 ∧
      principalToricBaseChangeEps LocalHasse.archimedeanTateRootFactor 1 1
        (LocalHasse.archimedeanChar 2) = 1 := by
  obtain ⟨hq0, hs1⟩ := ArchimedeanToric.split_weight_two_witness
  have hroot : LocalHasse.discreteSeriesRootNumber 1 1 =
      ((localHasseSignUnit (OptimalTorus.hasseSign (1 : ℝˣ) (-1 : ℝˣ)) : ℂˣ) : ℂ) := by
    rw [LocalHasse.discreteSeriesRootNumber_one_one, OptimalTorus.hasseSign_one_left,
      localHasseSignUnit_one]
    norm_num
  have hcent : ∀ c : ℝˣ, (1 : ℝˣ →* ℂˣ) c * (1 : ℝˣ →* ℂˣ) c *
      LocalHasse.archimedeanChar 2 (Units.map (algebraMap ℝ (QuadraticAlgebra ℝ (-1) 0) :
        ℝ →* QuadraticAlgebra ℝ (-1) 0) c) = 1 :=
    fun c => by simpa using LocalHasse.archimedeanChar_even_trivial_on_real 1 c
  have heps : principalToricBaseChangeEps LocalHasse.archimedeanTateRootFactor 1 1
      (LocalHasse.archimedeanChar 2) = 1 := by
    rw [principalToricBaseChangeEps_def,
      LocalHasse.principalBaseChangeEps_eq_charAtNegOne LocalHasse.archimedeanTateRootFactor hcent,
      LocalHasse.archimedeanChar_neg_one]
    exact Units.ext (by norm_num [zpow_two])
  exact ⟨hq0, hs1, by decide, archimedeanDichotomyTotalRank_of_pos (by decide) 1,
    hroot, steinbergToricPullbackChar_one LocalHasse.complexQuadAlgEquiv, heps⟩

/-- **Weight-4 Interior vs Boundary Transition Witness (`k = 2, m ∈ {1, 2}`)**: verifies `Sym²(ℍ)`
dimension `3`, norm ratio `2`, Casimir eigenvalue `8`, and transition at `m = 1` vs `m = 2`. -/
theorem saitoTunnell_quaternionic_weight_four :
    Module.finrank ℂ (ArchimedeanToric.HomogPoly2 (2 * 2 - 2)) = 3 ∧
      Module.finrank ℂ (ArchimedeanToric.QuatToricHom 2 1) = 1 ∧
      Module.finrank ℂ (ArchimedeanToric.SplitDiscreteToricHom 2 1) = 0 ∧
      ArchimedeanToric.toricNormRatio 2 = 2 ∧
      archimedeanDichotomyRootSign 2 1 = -1 ∧
      archimedeanDichotomyRootSign 2 2 = 1 ∧
      ArchimedeanToric.sl2Casimir 2 (ArchimedeanToric.lowestHolomorphicVec 2) =
        (8 : ℂ) • ArchimedeanToric.lowestHolomorphicVec 2 := by
  obtain ⟨hd3, hq1, hs0, hr2⟩ := ArchimedeanToric.quaternionic_weight_four_witness
  have hcas := ArchimedeanToric.sl2Casimir_lowestHolomorphicVec (k := 2) (by decide)
  have h8 : (4 * ((2 : ℕ) : ℂ) * (((2 : ℕ) : ℂ) - 1)) = (8 : ℂ) := by norm_num
  rw [h8] at hcas
  exact ⟨hd3, hq1, hs0, hr2, by decide, by decide, hcas⟩

/-- **Gaussian Rational `ℚ(i)`, Lipschitz Quaternion Order, and Level-5 Eichler Witness**:
optimal embeddings into `ℤ[i,j,k]` and `R₀(5)`, base-change sign `+1`, and covariant periods. -/
theorem saitoTunnell_gaussian_lipschitz_eichler :
    OptimalTorus.IsOptimalEmbedding (OptimalTorus.quadOrderSubring ℤ ℚ (-1))
        OptimalTorus.lipschitzSubring OptimalTorus.gaussLipschitzEmbed.toRingHom ∧
      OptimalTorus.IsOptimalEmbedding (OptimalTorus.quadOrderSubring ℤ ℚ (-1))
        (OptimalTorus.eichlerOrderSubring ℤ ℚ 5) OptimalTorus.gaussHeegnerFiveEmbed.toRingHom ∧
      optimalTorusBaseChangeSign (-1 : ℚˣ) (-1 : ℚˣ) (-1 : ℚ) = 1 ∧
      (∃ uQ : OptimalTorus.pureQuatSquareSet ℚ (-1) (-1) (-1),
        optimalTorusEmbedEquiv (-1 : ℚ) (-1 : ℚ) PrincipalToric.not_isSquare_neg_one_rat uQ
          QuadraticAlgebra.omega = (⟨0, 1, 0, 0⟩ : ℍ[ℚ,-1,-1])) ∧
      (∃ hcent : ∀ c : ℚˣ, (1 : ℚˣ →* ℂˣ) c * (1 : ℚˣ →* ℂˣ) c *
          (1 : (QuadraticAlgebra ℚ (-1) 0)ˣ →* ℂˣ) (PrincipalToric.baseFieldUnitHom (-1) c) = 1,
        (principalToricCovariantEquivField PrincipalToric.not_isSquare_neg_one_rat hcent).symm 1
          ≠ 0) ∧
      principalToricBaseChangeEps (LocalHasse.unramifiedTateRootFactor ℚ (-1)) 1 1 1 = 1 ∧
      principalToricBaseChangeEps
        (LocalHasse.ramifiedQuadraticTateRootFactor ℚ (-1)) 1 1 1 = 1 := by
  let : Fact (¬ IsSquare ((-1 : ℚˣ) : ℚ)) := ⟨by simp⟩
  have hbc : optimalTorusBaseChangeSign (-1 : ℚˣ) (-1 : ℚˣ) (-1 : ℚ) = 1 := by
    simpa only [Units.val_neg, Units.val_one] using
      (optimalTorus_exists_embed_iff_hasseSign (-1 : ℚˣ) (-1 : ℚˣ) (-1 : ℚˣ)).1.mp
        ⟨OptimalTorus.gaussLipschitzEmbed⟩
  let uQ : OptimalTorus.pureQuatSquareSet ℚ (-1) (-1) (-1) :=
    ⟨⟨0, 1, 0, 0⟩, rfl, QuaternionAlgebra.ext (by simp) (by simp) (by simp) (by simp)⟩
  have homega : optimalTorusEmbedEquiv (-1 : ℚ) (-1 : ℚ) PrincipalToric.not_isSquare_neg_one_rat
      uQ QuadraticAlgebra.omega = (⟨0, 1, 0, 0⟩ : ℍ[ℚ,-1,-1]) := by
    rw [optimalTorusEmbedEquiv_apply, OptimalTorus.pureTorusEmbed_omega]
  have hcent : ∀ c : ℚˣ, (1 : ℚˣ →* ℂˣ) c * (1 : ℚˣ →* ℂˣ) c *
      (1 : (QuadraticAlgebra ℚ (-1) 0)ˣ →* ℂˣ) (PrincipalToric.baseFieldUnitHom (-1) c) = 1 :=
    fun _ => by simp
  let eqv := principalToricCovariantEquivField PrincipalToric.not_isSquare_neg_one_rat hcent
  have hne0 : eqv.symm 1 ≠ 0 :=
    fun h0 => one_ne_zero (eqv.symm.injective (h0.trans (map_zero eqv.symm).symm))
  exact ⟨OptimalTorus.isOptimalEmbedding_gaussLipschitzEmbed,
    OptimalTorus.isOptimalEmbedding_gaussHeegnerFiveEmbed, hbc, ⟨uQ, homega⟩, ⟨hcent, hne0⟩,
    principalToricBaseChangeEps_one_one_one _, principalToricBaseChangeEps_one_one_one _⟩

/-- **Concrete `𝔽_9 / 𝔽_3` Saito-Tunnell Witness**: verifies base-change splitting, covariant
period nonvanishing, and both branches `steinbergToricTotalRank = 1` at `χ = f9NormSignChar, 1`. -/
theorem saitoTunnell_f9_dichotomy :
    let χC : (QuadraticAlgebra (ZMod 3) (-1) 0)ˣ →* ℂˣ :=
      (Units.map (Rat.castHom ℂ).toMonoidHom).comp PrincipalToric.f9NormSignChar
    optimalTorusBaseChangeSign (-1 : (ZMod 3)ˣ) (-1 : (ZMod 3)ˣ) (-1 : ZMod 3) = 1 ∧
      steinbergToricTotalRank (ZMod 3) ℚ (-1) (-1) PrincipalToric.f9NormSignChar = 1 ∧
      steinbergToricTotalRank (ZMod 3) ℚ (-1) (-1) 1 = 1 ∧
      (∃ hcent : ∀ c : (ZMod 3)ˣ, (1 : (ZMod 3)ˣ →* ℂˣ) c * (1 : (ZMod 3)ˣ →* ℂˣ) c *
          χC (PrincipalToric.baseFieldUnitHom (-1) c) = 1,
        (principalToricCovariantEquivField PrincipalToric.not_isSquare_neg_one_zmod3 hcent).symm 1
          ≠ 0) ∧
      steinbergToricPullbackChar (AlgEquiv.refl : QuadraticAlgebra (ZMod 3) (-1) 0 ≃ₐ[ZMod 3] _)
          χC PrincipalToric.f9GenUnit = -1 ∧
      principalToricBaseChangeEps (LocalHasse.unramifiedTateRootFactor (ZMod 3) (-1)) 1 1 χC =
        localHasseSignUnit 1 := by
  intro χC
  obtain ⟨hcentQ, hgenQ, _, hst_ne, hq_ne, hst_1, hq_1⟩ := PrincipalToric.f9_saito_tunnell_witness
  let : Invertible (2 : ZMod 3) := ⟨2, by decide, by decide⟩
  let : Fact (¬ IsSquare ((-1 : (ZMod 3)ˣ) : ZMod 3)) :=
    ⟨by simpa using PrincipalToric.not_isSquare_neg_one_zmod3⟩
  have hbc : optimalTorusBaseChangeSign (-1 : (ZMod 3)ˣ) (-1 : (ZMod 3)ˣ) (-1 : ZMod 3) = 1 := by
    simpa only [Units.val_neg, Units.val_one] using
      (optimalTorus_exists_embed_iff_hasseSign (-1 : (ZMod 3)ˣ) (-1 : (ZMod 3)ˣ)
        (-1 : (ZMod 3)ˣ)).1.mp ⟨PrincipalToric.quatToricAlgHom (-1) (-1)⟩
  have hsum1 : steinbergToricTotalRank (ZMod 3) ℚ (-1) (-1) PrincipalToric.f9NormSignChar = 1 := by
    rw [steinbergToricTotalRank_def, hst_ne, hq_ne]
  have hsum2 : steinbergToricTotalRank (ZMod 3) ℚ (-1) (-1) 1 = 1 := by
    rw [steinbergToricTotalRank_def, hst_1, hq_1]
  have htrivC : ∀ c : (ZMod 3)ˣ, χC (Units.map
      (algebraMap (ZMod 3) (QuadraticAlgebra (ZMod 3) (-1) 0) : ZMod 3 →* _) c) = 1 := fun c => by
    change Units.map (Rat.castHom ℂ).toMonoidHom
      (PrincipalToric.f9NormSignChar (PrincipalToric.baseFieldUnitHom (-1) c)) = 1
    rw [hcentQ c, map_one]
  have hcent_alg : ∀ c : (ZMod 3)ˣ, (1 : (ZMod 3)ˣ →* ℂˣ) c * (1 : (ZMod 3)ˣ →* ℂˣ) c *
      χC (Units.map (algebraMap (ZMod 3) (QuadraticAlgebra (ZMod 3) (-1) 0) : ZMod 3 →* _) c) = 1 :=
    fun c => by simp [htrivC c]
  let eqv := principalToricCovariantEquivField PrincipalToric.not_isSquare_neg_one_zmod3 hcent_alg
  have hcov0 : eqv.symm 1 ≠ 0 :=
    fun h0 => one_ne_zero (eqv.symm.injective (h0.trans (map_zero eqv.symm).symm))
  have hpull_gen : steinbergToricPullbackChar
      (AlgEquiv.refl : QuadraticAlgebra (ZMod 3) (-1) 0 ≃ₐ[ZMod 3] _) χC
        PrincipalToric.f9GenUnit = -1 := by
    change Units.map (Rat.castHom ℂ).toMonoidHom
      (PrincipalToric.f9NormSignChar PrincipalToric.f9GenUnit) = -1
    rw [hgenQ]
    exact Units.ext (by simp)
  have hepsC : principalToricBaseChangeEps
      (LocalHasse.unramifiedTateRootFactor (ZMod 3) (-1)) 1 1 χC = localHasseSignUnit 1 := by
    rw [principalToricBaseChangeEps_def,
      LocalHasse.principalBaseChangeEps_eq_charAtNegOne _ hcent_alg,
      LocalHasse.char_neg_one_eq_one_of_trivial_on_base htrivC, localHasseSignUnit_one]
  exact ⟨hbc, hsum1, hsum2, ⟨hcent_alg, hcov0⟩, hpull_gen, hepsC⟩

/-- **Sharpness 1 — Central-Character Mismatch Vanishing Across Both Quaternion Algebras**:
when `ω_π · (χ|_{Fˣ}) ≠ 1`, unique-host selection fails on `(ℚ, ℚ(i))` and `(ℝ, ℂ)`. -/
theorem not_saitoTunnell_central_mismatch {k : ℕ} (hk : 1 ≤ k) (m : ℤ) :
    (Module.finrank (QuadraticAlgebra ℚ (-1) 0)
        (PrincipalToric.ToricHomSpace ℚ (QuadraticAlgebra ℚ (-1) 0) (-1) 1 1
          (MonoidHom.id (QuadraticAlgebra ℚ (-1) 0)ˣ)) +
      Module.finrank (QuadraticAlgebra ℚ (-1) 0)
        (PrincipalToric.QuatToricHomSpace ℚ (QuadraticAlgebra ℚ (-1) 0) (-1) (-1)
          (MonoidHom.id (QuadraticAlgebra ℚ (-1) 0)ˣ)) ≠ 1) ∧
      (Module.finrank ℂ (ArchimedeanToric.QuatGenToricHom k (2 * m + 1)) +
        Module.finrank ℂ (ArchimedeanToric.SplitDiscreteGenToricHom k (2 * m + 1)) ≠ 1) ∧
      principalToricBaseChangeEps (LocalHasse.ramifiedQuadraticTateRootFactor ℝ 1)
          LocalHasse.signRealChar 1 1 ≠ (1 : (QuadraticAlgebra ℝ 1 0)ˣ →* ℂˣ) (-1) ∧
      principalToricBaseChangeEps (LocalHasse.ramifiedQuadraticTateRootFactor ℝ 1)
          LocalHasse.signRealChar 1 1 ≠
        principalToricBaseChangeEps (LocalHasse.ramifiedQuadraticTateRootFactor ℝ 1) 1 1 1 := by
  obtain ⟨_, hps0, hq0⟩ := PrincipalToric.central_mismatch_counterexample
  obtain ⟨_, _, haq0, has0⟩ := ArchimedeanToric.odd_character_obstruction_both_vanish hk m
  obtain ⟨_, _, _, hne_neg1, hne_chars⟩ :=
    LocalHasse.noncompatible_principalBaseChangeEps_depends_on_chars
  exact ⟨by omega, by omega,
    by simpa [principalToricBaseChangeEps_def] using hne_neg1,
    by simpa [principalToricBaseChangeEps_def] using hne_chars⟩

/-- **Sharpness 2 — Split Quadratic Torus `d = 1` Multiplicity-One Failure**: when `d = 1` is a
square (`char(F) ≠ 2`), Bruhat-Iwasawa single-orbit factorization fails and `finrank = 3 ≠ 1`. -/
theorem not_saitoTunnell_split_torus_multiplicity_one {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    IsSquare (1 : F) ∧
      (¬ ∃ b ∈ PrincipalToric.upperBorelSubgroup F, ∃ z : (QuadraticAlgebra F 1 0)ˣ,
        (PrincipalToric.splitPlusGL2 : GL (Fin 2) F) = b * PrincipalToric.toricUnitHom 1 z) ∧
      Module.finrank ℂ (PrincipalToric.ToricHomSpace F ℂ 1 1 1 1) = 3 ∧
      Module.finrank ℂ (PrincipalToric.ToricHomSpace F ℂ 1 1 1 1) ≠ 1 := by
  obtain ⟨hsq, hnofac⟩ := PrincipalToric.not_exists_borel_mul_split_torus (F := F)
  obtain ⟨h3, _, hne1⟩ := PrincipalToric.finrank_split_toricHomSpace_eq_three (C := ℂ) h2
  exact ⟨hsq, hnofac, h3, hne1⟩

/-- **Sharpness 3 — Non-Trace Additive Character Root-Number Negation**: `nonTraceTateEps` on
`ℂ = ℝ[√(-1)]` satisfies Tate duality globally yet breaks Galois invariance at `χ = φ₂`. -/
theorem not_saitoTunnell_nonTrace_additive_char :
    let χ := LocalHasse.archimedeanChar 2
    let ξ := LocalHasse.principalBaseChangeChar (1 : ℝˣ →* ℂˣ) χ
    (∀ η : (QuadraticAlgebra ℝ (-1) 0)ˣ →* ℂˣ,
        LocalHasse.nonTraceTateEps η * LocalHasse.nonTraceTateEps η⁻¹ = η (-1)) ∧
      LocalHasse.nonTraceTateEps (ξ.comp LocalHasse.starUnitsMulEquiv.toMonoidHom) =
        -LocalHasse.nonTraceTateEps ξ ∧
      LocalHasse.nonTraceTateEps ξ * LocalHasse.nonTraceTateEps ξ = -χ (-1) ∧
      LocalHasse.nonTraceTateEps ξ * LocalHasse.nonTraceTateEps ξ ≠
        χ (-1) * localHasseSignUnit (OptimalTorus.hasseSign (1 : ℝˣ) (-1 : ℝˣ)) := by
  intro χ ξ
  obtain ⟨_, hanti, hprod, hne⟩ := LocalHasse.nonTraceTateEps_principal_ne_charAtNegOne
  exact ⟨LocalHasse.nonTraceTateEps_mul_inv, hanti, hprod, by
    rwa [OptimalTorus.hasseSign_one_left, localHasseSignUnit_one, mul_one]⟩

/-- **Sharpness 4 — Non-Maximal Conductor-2 Order Optimality Failure & Real/Rational Hasse
Obstruction**: `companionTorusHom (-1)` fails `IsOptimalEmbedding` on `ℤ[2i]`, while
`QuadraticAlgebra ℝ 2 0` has no injective `ℝ`-algebra homomorphism into `ℍ[ℝ,-1,-1]`. -/
theorem not_saitoTunnell_nonoptimal_conductor_two_and_real_hamilton :
    (∀ z ∈ OptimalTorus.conductorTwoGaussSubring,
        OptimalTorus.companionTorusHom (algebraMap ℤ ℚ (-1 : ℤ)) z ∈
          OptimalTorus.eichlerOrderSubring ℤ ℚ 1) ∧
      ¬ OptimalTorus.IsOptimalEmbedding OptimalTorus.conductorTwoGaussSubring
          (OptimalTorus.eichlerOrderSubring ℤ ℚ 1)
          (OptimalTorus.companionTorusHom (algebraMap ℤ ℚ (-1 : ℤ))).toRingHom ∧
      (¬ ∃ ι : QuadraticAlgebra ℝ 2 0 →ₐ[ℝ] ℍ[ℝ,-1,-1], Function.Injective ι) ∧
      (∃ ι : QuadraticAlgebra ℝ 2 0 →ₐ[ℝ] ℍ[ℝ,-1,-1], ¬ Function.Injective ι) ∧
      IsEmpty (QuadraticAlgebra ℚ 2 0 →ₐ[ℚ] ℍ[ℚ,-1,-1]) := by
  obtain ⟨hmaps, hnopt⟩ := OptimalTorus.not_isOptimalEmbedding_conductorTwoGaussSubring
  obtain ⟨ι, _, hninj⟩ := OptimalTorus.exists_noninjective_algHom_real_two_hamilton
  exact ⟨hmaps, hnopt, OptimalTorus.not_exists_injective_algHom_real_two_hamilton,
    ⟨ι, hninj⟩, OptimalTorus.isEmpty_algHom_rat_two_hamilton⟩
end WitnessesAndSharpness
end Automorphic
