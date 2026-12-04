/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.QuillenFiniteField.BrauerNilpotentMonomial
public import PaperLib.Algebra.KTheory.QuillenFiniteField.StableBlockHomology
public import PaperLib.RepresentationTheory.BrauerBlock.BrauerCharacter
public import PaperLib.RepresentationTheory.RepresentationRing.LambdaRing
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.BlockSucc
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.LeftMulMatrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable

import Mathlib.Algebra.CharP.Frobenius
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RepresentationTheory.RepresentationRing.Injective

/-!
# Quillen–Brauer Virtual Complex Character Lift for `GL_N(𝔽_q)`

Using the multiplicative lifting embedding and nilpotent monomial Brauer character theory from
`BrauerCharFoundation` and `BrauerNilpotentMonomial` together with Brauer's characterization of
characters (`TauCeti.mem_range_repRingCharacter_iff_forall_isElementary`), this module constructs
the canonical Quillen–Brauer virtual complex character lift `β_N ∈ R_ℂ(GL_N(𝔽_q))` and establishes
its core identities from Quillen (1972, *Annals of Math.* 96, §2):

1. **Unconditional Construction & Uniqueness**: `quillenBrauerLift` (`β_N`) with exact character
   `definingBrauerChar`, virtual rank `N`, membership in the Brauer elementary-induction ideal,
   and exact agreement with the `p`-free part (`pFreePart`) and on every `p`-regular element.
2. **Torus & Eigenvalue Compatibility**: exact decomposition on the diagonal torus
   `TauCeti.diagGL` / `TauCeti.diagonalTorus`, exact Frobenius-orbit decomposition along
   `weilRestrictGL` (and compatibility with `StableBlockHomology.restrictScalarsGL` on base-field
   matrices) and every Frobenius-invariant maximal torus `T_{q^r} ≅ Eˣ ↪ GL_r(𝔽_q)`
   (`TauCeti.unitsLeftMulMatrix`).
3. **Adams–Frobenius Invariance**: `ψ^q(β_N) = β_N` (and `ψ^{q^k}(β_N) = β_N`) in
   `TauCeti.repRing ℂ (GL (Fin N) F)`.
4. **Rank Stabilization**: `Res_{GL_N}^{GL_{N+1}}(β_{N+1}) = β_N + 1` along `TauCeti.glBlockSucc`,
   and `Res(β_M) = β_N + (M - N)` along `TauCeti.stabilizeGL`.

## Main definitions

* `PaperLib.Algebra.KTheory.QuillenFiniteField.brauerLiftRepRing`: canonical virtual lift in
  `TauCeti.repRing ℂ G` of any matrix representation `ρ : G →* GL (Fin N) F`.
* `PaperLib.Algebra.KTheory.QuillenFiniteField.quillenBrauerLift`: the Quillen–Brauer virtual
  complex character lift `β_N ∈ TauCeti.repRing ℂ (GL (Fin N) F)`.
* `PaperLib.Algebra.KTheory.QuillenFiniteField.frobeniusAlgHom`: the `j`-th `q`-power Frobenius
  `F`-algebra embedding `E →ₐ[F] K` given by `x ↦ (algebraMap E K x) ^ (Fintype.card F ^ j)`.
* `PaperLib.Algebra.KTheory.QuillenFiniteField.weilRestrictGL`: Weil restriction of scalars
  `GL (Fin m) E →* GL (Fin (r * m)) F` with respect to an `F`-basis `b : Module.Basis (Fin r) F E`.

## Main results

* `PaperLib.Algebra.KTheory.QuillenFiniteField.brauerLiftChar_mem_range_repRingCharacter`:
  Brauer characterization realizability for matrix representations over finite fields.
* `PaperLib.Algebra.KTheory.QuillenFiniteField.repRingRes_diagGL_quillenBrauerLift` and
  `repRingRes_diagonalTorus_quillenBrauerLift`: diagonal torus compatibility.
* `PaperLib.Algebra.KTheory.QuillenFiniteField.adamsOp_card_quillenBrauerLift` and
  `adamsOp_card_pow_quillenBrauerLift`: Adams–Frobenius invariance `ψ^{q^k}(β_N) = β_N`.
* `PaperLib.Algebra.KTheory.QuillenFiniteField.repRingRes_glBlockSucc_quillenBrauerLift` and
  `repRingRes_stabilizeGL_quillenBrauerLift`: rank stabilization.
* `PaperLib.Algebra.KTheory.QuillenFiniteField.repRingRes_weilRestrictGL_quillenBrauerLift`,
  `repRingRes_restrictScalarsGL_comp_map_quillenBrauerLift`, and
  `repRingRes_unitsLeftMulMatrix_quillenBrauerLift`: restriction-of-scalars and
  Frobenius-invariant maximal torus `T_{q^r}` eigenvalue compatibility.

## References

* D. Quillen, *On the cohomology and K-theory of the general linear groups over a finite field*,
  Annals of Mathematics 96 (1972), no. 3, 552–586, §2.
* R. Brauer, *On Artin's L-series with general group characters*, Annals of Mathematics 48 (1947),
  no. 2, 502–514.
* J.-P. Serre, *Linear Representations of Finite Groups*, Springer GTM 42 (1977), §§10–11, 18.
-/

public section

open CategoryTheory Polynomial
open scoped BigOperators

universe u v

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

/-! ### Quillen–Brauer Virtual Complex Character Lift in `R_ℂ(G)` and `R_ℂ(GL_N(𝔽_q))` -/

section QuillenBrauerLift

/-- **Brauer Realizability of Lifted Modular Characters**: for every finite group `G`,
algebraically closed field `K` of prime characteristic `p`, injective `σ : Kˣ →* ℂˣ`, and
`V : FDRep K G`, the Brauer lifted class function `fdRepBrauerChar σ V` lies in the range of
`TauCeti.repRingCharacter ℂ G`. -/
theorem fdRepBrauerChar_mem_range_repRingCharacter {K : Type u} {G : Type v} [Field K]
    [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p] {σ : Kˣ →* ℂˣ} (hσ : Function.Injective σ)
    [Group G] [Finite G] (V : FDRep K G) :
    fdRepBrauerChar σ V ∈
      (TauCeti.repRingCharacter ℂ G : TauCeti.repRing ℂ G →+ (G → ℂ)).range := by
  rw [TauCeti.mem_range_repRingCharacter_iff,
    TauCeti.mem_virtualCharacters_iff_forall_comp_subtype_isElementary
      (fdRepBrauerChar_mem_classFunction σ V)]
  intro E hE
  have : Group.IsNilpotent E := hE.isNilpotent
  have hres : (fun e : E ↦ fdRepBrauerChar σ V e) = fdRepBrauerChar σ (Subgroup.resFDRep E V) := by
    funext e
    rw [fdRepBrauerChar_def, fdRepBrauerChar_def]
    rfl
  rw [hres]
  exact fdRepBrauerChar_mem_virtualCharacters_of_isNilpotent hσ (Subgroup.resFDRep E V)

/-- Brauer realizability specialized to matrix representations `ρ : G →* GL (Fin N) F`. -/
theorem brauerLiftChar_mem_range_repRingCharacter {F : Type*} [Field F] [Finite F]
    (K : Type u) [Field K] [Algebra F K] [IsAlgClosed K] {σ : Kˣ →* ℂˣ}
    (hσ : Function.Injective σ) {G : Type v} [Group G] [Finite G] {N : ℕ}
    (ρ : G →* GL (Fin N) F) :
    matrixBrauerChar K σ ρ ∈
      (TauCeti.repRingCharacter ℂ G : TauCeti.repRing ℂ G →+ (G → ℂ)).range := by
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  have : Fact (ringChar F).Prime := ⟨hp⟩
  have : CharP K (ringChar F) := charP_of_injective_algebraMap (algebraMap F K).injective _
  rw [matrixBrauerChar_eq_fdRepBrauerChar K σ ρ]
  exact fdRepBrauerChar_mem_range_repRingCharacter hσ (matrixToFDRep K ρ)

/-- The canonical virtual complex representation lift in `TauCeti.repRing ℂ G` of a matrix
representation `ρ : G →* GL (Fin N) F`. -/
noncomputable def brauerLiftRepRing {F : Type*} [Field F] [Finite F]
    (K : Type u) [Field K] [Algebra F K] [IsAlgClosed K] {σ : Kˣ →* ℂˣ}
    (hσ : Function.Injective σ) {G : Type v} [Group G] [Finite G] {N : ℕ}
    (ρ : G →* GL (Fin N) F) : TauCeti.repRing ℂ G :=
  (brauerLiftChar_mem_range_repRingCharacter K hσ ρ).choose

@[simp]
theorem repRingCharacter_brauerLiftRepRing {F : Type*} [Field F] [Finite F]
    (K : Type u) [Field K] [Algebra F K] [IsAlgClosed K] {σ : Kˣ →* ℂˣ}
    (hσ : Function.Injective σ) {G : Type v} [Group G] [Finite G] {N : ℕ}
    (ρ : G →* GL (Fin N) F) :
    TauCeti.repRingCharacter ℂ G (brauerLiftRepRing K hσ ρ) = matrixBrauerChar K σ ρ :=
  (brauerLiftChar_mem_range_repRingCharacter K hσ ρ).choose_spec

/-- **Quillen–Brauer Virtual Complex Character Lift** `β_N ∈ R_ℂ(GL_N(𝔽_q))` of the defining
representation of `GL (Fin N) F`. -/
noncomputable def quillenBrauerLift (F : Type*) [Field F] [Finite F]
    (K : Type u) [Field K] [Algebra F K] [IsAlgClosed K] {σ : Kˣ →* ℂˣ}
    (hσ : Function.Injective σ) (N : ℕ) : TauCeti.repRing ℂ (GL (Fin N) F) :=
  brauerLiftRepRing K hσ (MonoidHom.id (GL (Fin N) F))

@[simp]
theorem repRingCharacter_quillenBrauerLift (F : Type*) [Field F] [Finite F]
    (K : Type u) [Field K] [Algebra F K] [IsAlgClosed K] {σ : Kˣ →* ℂˣ}
    (hσ : Function.Injective σ) (N : ℕ) :
    TauCeti.repRingCharacter ℂ (GL (Fin N) F) (quillenBrauerLift F K hσ N) =
      definingBrauerChar F K σ N := by
  funext g
  rw [quillenBrauerLift, congrFun (repRingCharacter_brauerLiftRepRing K hσ
    (MonoidHom.id (GL (Fin N) F))) g, matrixBrauerChar_def, definingBrauerChar_def]
  rfl

/-- Uniqueness of the Quillen–Brauer lift in `TauCeti.repRing ℂ (GL (Fin N) F)`. -/
theorem quillenBrauerLift_unique {F : Type*} [Field F] [Finite F]
    (K : Type u) [Field K] [Algebra F K] [IsAlgClosed K] {σ : Kˣ →* ℂˣ}
    (hσ : Function.Injective σ) {N : ℕ} {x : TauCeti.repRing ℂ (GL (Fin N) F)}
    (hx : TauCeti.repRingCharacter ℂ (GL (Fin N) F) x = definingBrauerChar F K σ N) :
    x = quillenBrauerLift F K hσ N :=
  TauCeti.repRingCharacter_injective
    (hx.trans (repRingCharacter_quillenBrauerLift F K hσ N).symm)

/-- Functorial compatibility: restricting `quillenBrauerLift` along any matrix representation
`ρ : G →* GL (Fin N) F` yields `brauerLiftRepRing K hσ ρ`. -/
theorem repRingRes_quillenBrauerLift {F : Type*} [Field F] [Finite F]
    (K : Type u) [Field K] [Algebra F K] [IsAlgClosed K] {σ : Kˣ →* ℂˣ}
    (hσ : Function.Injective σ) {G : Type v} [Group G] [Finite G] {N : ℕ}
    (ρ : G →* GL (Fin N) F) :
    TauCeti.repRingRes ℂ ρ (quillenBrauerLift F K hσ N) = brauerLiftRepRing K hσ ρ := by
  apply TauCeti.repRingCharacter_injective
  funext g
  rw [TauCeti.repRingCharacter_repRingRes_apply, repRingCharacter_quillenBrauerLift,
    repRingCharacter_brauerLiftRepRing, definingBrauerChar_def, matrixBrauerChar_def]

/-- The virtual rank of `quillenBrauerLift F K hσ N` is `N`. -/
@[simp]
theorem repRingRank_quillenBrauerLift (F : Type*) [Field F] [Finite F]
    (K : Type u) [Field K] [Algebra F K] [IsAlgClosed K] {σ : Kˣ →* ℂˣ}
    (hσ : Function.Injective σ) (N : ℕ) :
    TauCeti.repRingRank ℂ (GL (Fin N) F) (quillenBrauerLift F K hσ N) = N := by
  have h1 : (TauCeti.repRingRank ℂ (GL (Fin N) F) (quillenBrauerLift F K hσ N) : ℂ) = (N : ℂ) := by
    rw [← TauCeti.repRingCharacter_apply_one, repRingCharacter_quillenBrauerLift,
      definingBrauerChar_def]
    have hm1 : ((1 : GL (Fin N) F) : Matrix (Fin N) (Fin N) F).map (algebraMap F K) = 1 := by
      simp
    rw [hm1, Matrix.charpoly_one, Fintype.card_fin, polyBrauerSum_pow,
      show (X - (1 : Polynomial K)) = X - C 1 by simp, polyBrauerSum_X_sub_C, liftUnitZero_one,
      mul_one]
  exact_mod_cast h1

/-- `quillenBrauerLift` lies in the Brauer elementary-induction ideal of `R_ℂ(GL_N(𝔽_q))`. -/
theorem quillenBrauerLift_mem_repRingFamilyIndIdeal_isElementary (F : Type) [Field F] [Finite F]
    (K : Type u) [Field K] [Algebra F K] [IsAlgClosed K] {σ : Kˣ →* ℂˣ}
    (hσ : Function.Injective σ) (N : ℕ) :
    quillenBrauerLift F K hσ N ∈
      TauCeti.repRingFamilyIndIdeal ℂ (GL (Fin N) F) (fun E ↦ TauCeti.IsElementary E) := by
  rw [TauCeti.repRingFamilyIndIdeal_isElementary_eq_top]
  trivial

/-- Exact invariance of `definingBrauerChar` under passing to the `p`-free part. -/
theorem definingBrauerChar_eq_pFreePart (F : Type*) [Field F] [Finite F]
    (K : Type u) [Field K] [Algebra F K] (σ : Kˣ →* ℂˣ) (N : ℕ)
    (g : GL (Fin N) F) :
    definingBrauerChar F K σ N g =
      definingBrauerChar F K σ N (TauCeti.pFreePart (ringChar F) g) := by
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  have : Fact (ringChar F).Prime := ⟨hp⟩
  have : CharP K (ringChar F) := charP_of_injective_algebraMap (algebraMap F K).injective _
  have heq : definingBrauerChar F K σ N =
      fdRepBrauerChar σ (matrixToFDRep K (MonoidHom.id (GL (Fin N) F))) := by
    rw [← matrixBrauerChar_eq_fdRepBrauerChar]
    funext x
    rw [definingBrauerChar_def, matrixBrauerChar_def]
    rfl
  rw [heq]
  exact fdRepBrauerChar_eq_pFreePart σ (matrixToFDRep K (MonoidHom.id (GL (Fin N) F))) g

/-- Exact character evaluation on `p`-free parts. -/
theorem repRingCharacter_quillenBrauerLift_pFreePart (F : Type*) [Field F] [Finite F]
    (K : Type u) [Field K] [Algebra F K] [IsAlgClosed K] {σ : Kˣ →* ℂˣ}
    (hσ : Function.Injective σ) (N : ℕ) (g : GL (Fin N) F) :
    TauCeti.repRingCharacter ℂ (GL (Fin N) F) (quillenBrauerLift F K hσ N) g =
      TauCeti.repRingCharacter ℂ (GL (Fin N) F) (quillenBrauerLift F K hσ N)
        (TauCeti.pFreePart (ringChar F) g) := by
  rw [repRingCharacter_quillenBrauerLift]
  exact definingBrauerChar_eq_pFreePart F K σ N g

/-- On every `p`-regular element `g ∈ MonoidAlgebra.pRegularSet (ringChar F) (GL (Fin N) F)`,
`g` equals its own `p`-free part and `quillenBrauerLift` evaluates to the exact Brauer sum of
the roots of `charpoly (g_K)`. -/
theorem repRingCharacter_quillenBrauerLift_of_isPRegular (F : Type*) [Field F] [Finite F]
    (K : Type u) [Field K] [Algebra F K] [IsAlgClosed K] {σ : Kˣ →* ℂˣ}
    (hσ : Function.Injective σ) (N : ℕ) {g : GL (Fin N) F}
    (hg : g ∈ MonoidAlgebra.pRegularSet (ringChar F) (GL (Fin N) F)) :
    TauCeti.pFreePart (ringChar F) g = g ∧
      TauCeti.repRingCharacter ℂ (GL (Fin N) F) (quillenBrauerLift F K hσ N) g =
        polyBrauerSum σ (((g : Matrix (Fin N) (Fin N) F).map (algebraMap F K)).charpoly) := by
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  have hndvd : ¬ ringChar F ∣ orderOf g :=
    ((MonoidAlgebra.isPRegularElem_of_prime_iff hp g).mp (MonoidAlgebra.mem_pRegularSet.mp hg)).2
  have hpp1 : TauCeti.pPart (ringChar F) g = 1 :=
    (TauCeti.pPart_eq_one_iff (ringChar F) g).mpr (Or.inr (Or.inl hndvd))
  have hpfree : TauCeti.pFreePart (ringChar F) g = g := by
    have hmul := TauCeti.pFreePart_mul_pPart (ringChar F) g
    rwa [hpp1, mul_one] at hmul
  exact ⟨hpfree, by rw [repRingCharacter_quillenBrauerLift, definingBrauerChar_def]⟩

end QuillenBrauerLift

/-! ### Diagonal Torus Compatibility and Semisimple Eigenvalue Evaluation -/

section DiagonalTorus

/-- Exact character evaluation of `definingBrauerChar` on diagonal matrices `TauCeti.diagGL t`. -/
@[simp]
theorem definingBrauerChar_diagGL (F K : Type*) [Field F] [Field K] [Algebra F K]
    (σ : Kˣ →* ℂˣ) (N : ℕ) (t : Fin N → Fˣ) :
    definingBrauerChar F K σ N (TauCeti.diagGL t) =
      ∑ i : Fin N, (σ (Units.map (algebraMap F K : F →* K) (t i)) : ℂ) := by
  rw [definingBrauerChar_def]
  have hmap : ((TauCeti.diagGL t : Matrix (Fin N) (Fin N) F).map (algebraMap F K)) =
      Matrix.diagonal (fun i : Fin N ↦ (algebraMap F K) (t i : F)) := by
    ext i j
    simp only [Matrix.map_apply, TauCeti.diagGL_coe, Matrix.diagonal_apply]
    split_ifs <;> simp
  rw [hmap, Matrix.charpoly_diagonal, polyBrauerSum_prod_X_sub_C]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hu : (algebraMap F K) (t i : F) = ((Units.map (algebraMap F K : F →* K) (t i) : Kˣ) : K) :=
    rfl
  rw [hu, liftUnitZero_units]

/-- **Diagonal Torus Compatibility**: restricting `quillenBrauerLift` along
`TauCeti.diagGL : (Fin N → Fˣ) →* GL (Fin N) F` yields the sum of the `N` lifted coordinate
characters. -/
theorem repRingRes_diagGL_quillenBrauerLift (F : Type*) [Field F] [Finite F]
    (K : Type u) [Field K] [Algebra F K] [IsAlgClosed K] {σ : Kˣ →* ℂˣ}
    (hσ : Function.Injective σ) (N : ℕ) :
    TauCeti.repRingRes ℂ (TauCeti.diagGL (k := F) (ι := Fin N)) (quillenBrauerLift F K hσ N) =
      ∑ i : Fin N, TauCeti.SplitK0.of (FDRep.ofLinearCharacter
        (σ.comp ((Units.map (algebraMap F K : F →* K)).comp
          (Pi.evalMonoidHom (fun _ : Fin N ↦ Fˣ) i)))) := by
  apply TauCeti.repRingCharacter_injective
  funext t
  rw [TauCeti.repRingCharacter_repRingRes_apply, repRingCharacter_quillenBrauerLift,
    definingBrauerChar_diagGL, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TauCeti.repRingCharacter_of, FDRep.char_ofLinearCharacter]
  rfl

/-- **Diagonal Torus Subgroup Compatibility**: restricting `quillenBrauerLift` to the subgroup
`TauCeti.diagonalTorus F N` yields the sum of the `N` lifted diagonal-entry characters. -/
theorem repRingRes_diagonalTorus_quillenBrauerLift (F : Type*) [Field F] [Finite F]
    (K : Type u) [Field K] [Algebra F K] [IsAlgClosed K] {σ : Kˣ →* ℂˣ}
    (hσ : Function.Injective σ) (N : ℕ) :
    TauCeti.repRingRes ℂ (TauCeti.diagonalTorus F N).subtype (quillenBrauerLift F K hσ N) =
      ∑ i : Fin N, TauCeti.SplitK0.of (FDRep.ofLinearCharacter
        ((σ.comp ((Units.map (algebraMap F K : F →* K)).comp
          (Pi.evalMonoidHom (fun _ : Fin N ↦ Fˣ) i))).comp
            (TauCeti.diagonalTorusEquiv F N).symm.toMonoidHom)) := by
  apply TauCeti.repRingCharacter_injective
  funext d
  rw [TauCeti.repRingCharacter_repRingRes_apply, map_sum, Finset.sum_apply]
  have hd : (d : GL (Fin N) F) = TauCeti.diagGL ((TauCeti.diagonalTorusEquiv F N).symm d) := by
    rw [← TauCeti.coe_diagonalTorusEquiv_apply, (TauCeti.diagonalTorusEquiv F N).apply_symm_apply]
  rw [Subgroup.coe_subtype, hd, repRingCharacter_quillenBrauerLift, definingBrauerChar_diagGL]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TauCeti.repRingCharacter_of, FDRep.char_ofLinearCharacter]
  rfl

/-- Exact eigenvalue evaluation on any matrix conjugate over `K` to a diagonal matrix `diagGL t`. -/
theorem repRingCharacter_quillenBrauerLift_of_isConj_diagGL (F : Type*) [Field F] [Finite F]
    (K : Type u) [Field K] [Algebra F K] [IsAlgClosed K] {σ : Kˣ →* ℂˣ}
    (hσ : Function.Injective σ) (N : ℕ) {g : GL (Fin N) F} {t : Fin N → Kˣ}
    (hconj : IsConj (Matrix.GeneralLinearGroup.map (algebraMap F K) g) (TauCeti.diagGL t)) :
    TauCeti.repRingCharacter ℂ (GL (Fin N) F) (quillenBrauerLift F K hσ N) g =
      ∑ i : Fin N, (σ (t i) : ℂ) := by
  rw [repRingCharacter_quillenBrauerLift, definingBrauerChar_def]
  rcases isConj_iff.mp hconj with ⟨c, hc⟩
  have hmat : ((g : Matrix (Fin N) (Fin N) F).map (algebraMap F K)) =
      ((c⁻¹ : GL (Fin N) K) : Matrix (Fin N) (Fin N) K) *
        (TauCeti.diagGL t : Matrix (Fin N) (Fin N) K) *
        (c : Matrix (Fin N) (Fin N) K) := by
    have h1 : Matrix.GeneralLinearGroup.map (algebraMap F K) g = c⁻¹ * TauCeti.diagGL t * c := by
      rw [← hc]; group
    have h2 := congrArg Units.val h1
    rw [Units.val_mul, Units.val_mul] at h2
    exact h2
  have hcc : (c : Matrix (Fin N) (Fin N) K) *
      ((c⁻¹ : GL (Fin N) K) : Matrix (Fin N) (Fin N) K) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hcp : ((g : Matrix (Fin N) (Fin N) F).map (algebraMap F K)).charpoly =
      (TauCeti.diagGL t : Matrix (Fin N) (Fin N) K).charpoly := by
    rw [hmat, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hcc, Matrix.one_mul]
  rw [hcp, TauCeti.diagGL_coe, Matrix.charpoly_diagonal, polyBrauerSum_prod_X_sub_C]
  refine Finset.sum_congr rfl fun i _ ↦ liftUnitZero_units σ (t i)

end DiagonalTorus

/-! ### Adams–Frobenius Invariance `ψ^q(β_N) = β_N` -/

section AdamsFrobenius

/-- Raising a matrix over a finite field `F` to the `|F|`-th power preserves `definingBrauerChar`.
-/
theorem definingBrauerChar_pow_card (F : Type*) [Field F] [Fintype F]
    (K : Type u) [Field K] [Algebra F K] (σ : Kˣ →* ℂˣ) (N : ℕ) (g : GL (Fin N) F) :
    definingBrauerChar F K σ N (g ^ Fintype.card F) = definingBrauerChar F K σ N g := by
  rw [definingBrauerChar_def, definingBrauerChar_def]
  have hpow : ((g ^ Fintype.card F : GL (Fin N) F) : Matrix (Fin N) (Fin N) F) =
      (g : Matrix (Fin N) (Fin N) F) ^ Fintype.card F := Units.val_pow_eq_pow_val g _
  rw [hpow, Matrix.charpoly_map, Matrix.charpoly_map, FiniteField.Matrix.charpoly_pow_card]

/-- **Adams–Frobenius Invariance** (Quillen 1972, §2): in `R_ℂ(GL_N(𝔽_q))`, the `q`-th Adams
operation fixes the Quillen–Brauer virtual character lift: `ψ^q(β_N) = β_N`. -/
theorem adamsOp_card_quillenBrauerLift (F : Type*) [Field F] [Fintype F]
    (K : Type u) [Field K] [Algebra F K] [IsAlgClosed K] {σ : Kˣ →* ℂˣ}
    (hσ : Function.Injective σ) (N : ℕ) :
    PreLambdaRing.adamsOp (Fintype.card F) (quillenBrauerLift F K hσ N) =
      quillenBrauerLift F K hσ N := by
  apply TauCeti.repRingCharacter_injective
  funext g
  have h1 : 1 ≤ Fintype.card F := Fintype.card_pos
  rw [TauCeti.repRingCharacter_adamsOp_apply h1, repRingCharacter_quillenBrauerLift]
  exact definingBrauerChar_pow_card F K σ N g

/-- Iterated Adams–Frobenius invariance: `ψ^{q^k}(β_N) = β_N` for every `k : ℕ`. -/
theorem adamsOp_card_pow_quillenBrauerLift (F : Type*) [Field F] [Fintype F]
    (K : Type u) [Field K] [Algebra F K] [IsAlgClosed K] {σ : Kˣ →* ℂˣ}
    (hσ : Function.Injective σ) (N k : ℕ) :
    PreLambdaRing.adamsOp (Fintype.card F ^ k) (quillenBrauerLift F K hσ N) =
      quillenBrauerLift F K hσ N := by
  induction k with
  | zero =>
    rw [pow_zero]
    apply TauCeti.repRingCharacter_injective
    funext g
    rw [TauCeti.repRingCharacter_adamsOp_apply le_rfl, pow_one]
  | succ k ih =>
    apply TauCeti.repRingCharacter_injective
    funext g
    have hpos : 1 ≤ Fintype.card F ^ (k + 1) := Nat.one_le_pow _ _ Fintype.card_pos
    have hposk : 1 ≤ Fintype.card F ^ k := Nat.one_le_pow _ _ Fintype.card_pos
    rw [TauCeti.repRingCharacter_adamsOp_apply hpos, pow_succ, pow_mul,
      repRingCharacter_quillenBrauerLift, definingBrauerChar_pow_card,
      ← repRingCharacter_quillenBrauerLift, ← TauCeti.repRingCharacter_adamsOp_apply hposk, ih]

end AdamsFrobenius

/-! ### Rank Stabilization `Res(β_{N+1}) = β_N + 1` -/

section RankStabilization

/-- `definingBrauerChar` adds `1` under the block stabilization `TauCeti.glBlockSucc F N`. -/
theorem definingBrauerChar_glBlockSucc (F K : Type*) [Field F] [Field K] [Algebra F K]
    (σ : Kˣ →* ℂˣ) (N : ℕ) (g : GL (Fin N) F) :
    definingBrauerChar F K σ (N + 1) (TauCeti.glBlockSucc F N g) =
      definingBrauerChar F K σ N g + 1 := by
  rw [definingBrauerChar_def, definingBrauerChar_def]
  let e : Fin N ⊕ Fin 1 ≃ Fin (N + 1) := finSumFinEquiv
  have hmat : ((TauCeti.glBlockSucc F N g : Matrix (Fin (N + 1)) (Fin (N + 1)) F).map
      (algebraMap F K)) =
      Matrix.reindex e e (Matrix.fromBlocks
        ((g : Matrix (Fin N) (Fin N) F).map (algebraMap F K)) 0 0 1) := by
    ext i j
    obtain ⟨a, rfl⟩ := e.surjective i
    obtain ⟨b, rfl⟩ := e.surjective j
    simp only [Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, TauCeti.coe_glBlockSucc]
    have hcast : ∀ a : Fin N, Fin.castAdd 1 a = a.castSucc := fun _ ↦ rfl
    have hnat : Fin.natAdd N (0 : Fin 1) = Fin.last N := Fin.ext (by simp)
    rcases a with a | a <;> rcases b with b | b
    · simp [e, Matrix.fromBlocks_apply₁₁, hcast]
    · fin_cases b
      simp [e, Matrix.fromBlocks_apply₁₂, hcast, hnat]
    · fin_cases a
      simp [e, Matrix.fromBlocks_apply₂₁, hcast, hnat]
    · fin_cases a; fin_cases b
      simp [e, Matrix.fromBlocks_apply₂₂, hnat]
  have hX1 : (X - (1 : Polynomial K)) = X - C 1 := by simp
  rw [hmat, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly_one,
    Fintype.card_fin, pow_one, hX1, polyBrauerSum_mul σ
      (mul_ne_zero (Matrix.charpoly_monic _).ne_zero (monic_X_sub_C (1 : K)).ne_zero),
    polyBrauerSum_X_sub_C, liftUnitZero_one]

/-- **Rank Stabilization** (Quillen 1972, §2): restricting `β_{N+1}` along
`TauCeti.glBlockSucc F N : GL_N(𝔽_q) →* GL_{N+1}(𝔽_q)` equals `β_N + 1` in `R_ℂ(GL_N(𝔽_q))`. -/
theorem repRingRes_glBlockSucc_quillenBrauerLift (F : Type*) [Field F] [Finite F]
    (K : Type u) [Field K] [Algebra F K] [IsAlgClosed K] {σ : Kˣ →* ℂˣ}
    (hσ : Function.Injective σ) (N : ℕ) :
    TauCeti.repRingRes ℂ (TauCeti.glBlockSucc F N) (quillenBrauerLift F K hσ (N + 1)) =
      quillenBrauerLift F K hσ N + 1 := by
  apply TauCeti.repRingCharacter_injective
  funext g
  rw [TauCeti.repRingCharacter_repRingRes_apply, repRingCharacter_quillenBrauerLift,
    definingBrauerChar_glBlockSucc, map_add, map_one, Pi.add_apply, Pi.one_apply,
    repRingCharacter_quillenBrauerLift]

/-- `definingBrauerChar` adds `M - N` under `TauCeti.stabilizeGL F h` for `N ≤ M`. -/
theorem definingBrauerChar_stabilizeGL (F K : Type*) [Field F] [Field K] [Algebra F K]
    (σ : Kˣ →* ℂˣ) {N M : ℕ} (h : N ≤ M) (g : GL (Fin N) F) :
    definingBrauerChar F K σ M (TauCeti.stabilizeGL F h g) =
      definingBrauerChar F K σ N g + ((M - N : ℕ) : ℂ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, definingBrauerChar_def, definingBrauerChar_def,
    TauCeti.stabilizeGL_eq_reindexGL_fromBlocksGL]
  have hmap : ((finSumFinEquiv.reindexGL F (TauCeti.fromBlocksGL (g, (1 : GL (Fin k) F))) :
      Matrix (Fin (N + k)) (Fin (N + k)) F).map (algebraMap F K)) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks ((g : Matrix (Fin N) (Fin N) F).map (algebraMap F K)) 0 0
          (1 : Matrix (Fin k) (Fin k) K)) := by
    ext i j
    obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective j
    rcases a with a | a <;> rcases b with b | b <;>
      simp [Matrix.fromBlocks, Matrix.one_apply]
  have hX1 : (X - (1 : Polynomial K)) = X - C 1 := by simp
  rw [hmap, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly_one,
    Fintype.card_fin, hX1, polyBrauerSum_mul σ
      (mul_ne_zero (Matrix.charpoly_monic _).ne_zero
        ((monic_X_sub_C (1 : K)).pow k).ne_zero),
    polyBrauerSum_pow, polyBrauerSum_X_sub_C, liftUnitZero_one, mul_one]

/-- Iterated rank stabilization along `TauCeti.stabilizeGL F h : GL_N(𝔽_q) →* GL_M(𝔽_q)`. -/
theorem repRingRes_stabilizeGL_quillenBrauerLift (F : Type*) [Field F] [Finite F]
    (K : Type u) [Field K] [Algebra F K] [IsAlgClosed K] {σ : Kˣ →* ℂˣ}
    (hσ : Function.Injective σ) {N M : ℕ} (h : N ≤ M) :
    TauCeti.repRingRes ℂ (TauCeti.stabilizeGL F h) (quillenBrauerLift F K hσ M) =
      quillenBrauerLift F K hσ N + ((M - N : ℕ) : TauCeti.repRing ℂ (GL (Fin N) F)) := by
  apply TauCeti.repRingCharacter_injective
  funext g
  rw [TauCeti.repRingCharacter_repRingRes_apply, repRingCharacter_quillenBrauerLift,
    definingBrauerChar_stabilizeGL, map_add, map_natCast, Pi.add_apply, Pi.natCast_apply,
    repRingCharacter_quillenBrauerLift]

end RankStabilization

/-! ### Restriction of Scalars and Frobenius-Invariant Maximal Torus `T_{q^r}` -/

section FrobeniusTorus

/-- The `j`-th `q`-power Frobenius `F`-algebra homomorphism `E →ₐ[F] K`, given by
`x ↦ (algebraMap E K x) ^ (Fintype.card F ^ j)`. -/
noncomputable def frobeniusAlgHom (F E K : Type*) [Field F] [Fintype F] [Field E] [Algebra F E]
    [Field K] [Algebra F K] [Algebra E K] [IsScalarTower F E K] (j : ℕ) : E →ₐ[F] K where
  toFun x := (algebraMap E K x) ^ (Fintype.card F ^ j)
  map_one' := by rw [map_one, one_pow]
  map_mul' x y := by rw [map_mul, mul_pow]
  map_zero' := by
    rw [map_zero, zero_pow (pow_ne_zero j Fintype.card_ne_zero)]
  map_add' x y := by
    have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
    have : Fact (ringChar F).Prime := ⟨hp⟩
    have : CharP K (ringChar F) := charP_of_injective_algebraMap (algebraMap F K).injective _
    rcases FiniteField.card F (ringChar F) with ⟨n, _, hq⟩
    rw [map_add, hq, ← pow_mul, add_pow_char_pow]
  commutes' r := by
    rw [← IsScalarTower.algebraMap_apply F E K r, ← map_pow]
    have hr : r ^ (Fintype.card F ^ j) = r := by
      induction j with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ, pow_mul, ihm, FiniteField.pow_card]
    rw [hr]

@[simp]
theorem frobeniusAlgHom_apply (F E K : Type*) [Field F] [Fintype F] [Field E] [Algebra F E]
    [Field K] [Algebra F K] [Algebra E K] [IsScalarTower F E K] (j : ℕ) (x : E) :
    frobeniusAlgHom F E K j x = (algebraMap E K x) ^ (Fintype.card F ^ j) := by
  rw [frobeniusAlgHom]
  rfl

/-- The first `r = [E : F]` Frobenius `F`-algebra embeddings `E →ₐ[F] K` are pairwise distinct. -/
theorem frobeniusAlgHom_injective_fin (F E K : Type*) [Field F] [Fintype F] [Field E] [Finite E]
    [Algebra F E] [Field K] [Algebra F K] [Algebra E K] [IsScalarTower F E K]
    {r : ℕ} (hr : Module.finrank F E = r) :
    Function.Injective (fun j : Fin r ↦ frobeniusAlgHom F E K j.1) := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  have hstep : ∀ j₁ j₂ : Fin r, j₁.1 < j₂.1 →
      frobeniusAlgHom F E K j₁.1 ≠ frobeniusAlgHom F E K j₂.1 := by
    intro j₁ j₂ hlt hj
    let q := Fintype.card F
    let d := j₂.1 - j₁.1
    have hd_pos : 0 < d := by omega
    have hd_lt : d < r := by omega
    have hhp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
    have : Fact (ringChar F).Prime := ⟨hhp⟩
    have : CharP K (ringChar F) := charP_of_injective_algebraMap (algebraMap F K).injective _
    have hqpow_inj : Function.Injective (fun y : K ↦ y ^ (q ^ j₁.1)) := by
      rcases FiniteField.card F (ringChar F) with ⟨n, _, hq⟩
      have hfun : (fun y : K ↦ y ^ (q ^ j₁.1)) =
          iterateFrobenius K (ringChar F) ((n : ℕ) * j₁.1) := by
        funext y
        change y ^ (Fintype.card F ^ j₁.1) = y ^ ((ringChar F) ^ ((n : ℕ) * j₁.1))
        rw [hq, pow_mul]
      rw [hfun]
      exact (iterateFrobenius K (ringChar F) ((n : ℕ) * j₁.1)).injective
    have hfix : ∀ x : E, (algebraMap E K x) ^ (q ^ d) = algebraMap E K x := by
      intro x
      have hx := congrArg (fun f : E →ₐ[F] K ↦ f x) hj
      simp only [frobeniusAlgHom_apply] at hx
      have hpow : q ^ j₂.1 = q ^ d * q ^ j₁.1 := by
        rw [← pow_add]
        congr 1
        omega
      rw [show Fintype.card F = q from rfl, hpow, pow_mul] at hx
      exact (hqpow_inj hx).symm
    let P : Polynomial K := X ^ (q ^ d) - X
    have hPne : P ≠ 0 := by
      have hgt : 1 < q ^ d := Nat.one_lt_pow hd_pos.ne' Fintype.one_lt_card
      intro h0
      have hc : P.coeff (q ^ d) = 0 := by rw [h0, coeff_zero]
      simp only [P, coeff_sub, coeff_X_pow, ite_true, coeff_X] at hc
      rw [ite_eq_right (by omega : 1 ≠ q ^ d), sub_zero] at hc
      exact one_ne_zero hc
    have hcard_le : Fintype.card E ≤ q ^ d := by
      let img : Finset K := Finset.univ.image (algebraMap E K)
      have himg_card : img.card = Fintype.card E := by
        rw [Finset.card_image_of_injective _ (algebraMap E K).injective, Finset.card_univ]
      have himg_sub : img ⊆ P.roots.toFinset := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
        rw [Multiset.mem_toFinset, mem_roots hPne, IsRoot.def, eval_sub, eval_pow, eval_X, hfix x,
          sub_self]
      calc Fintype.card E = img.card := himg_card.symm
        _ ≤ P.roots.toFinset.card := Finset.card_le_card himg_sub
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := card_roots' P
        _ ≤ q ^ d := by
          calc (X ^ (q ^ d) - (X : Polynomial K)).natDegree
              ≤ max (X ^ (q ^ d) : Polynomial K).natDegree (X : Polynomial K).natDegree :=
                natDegree_sub_le _ _
            _ ≤ q ^ d := by
              simp only [natDegree_X_pow, natDegree_X, max_le_iff, le_refl, true_and]
              exact Nat.one_le_pow _ _ Fintype.card_pos
    have hcardE : Fintype.card E = q ^ r := by
      have h1 := Module.card_eq_pow_finrank (K := F) (V := E)
      rw [hr] at h1
      exact h1
    have hlt_pow : q ^ d < q ^ r := Nat.pow_lt_pow_right Fintype.one_lt_card hd_lt
    omega
  intro j₁ j₂ hj
  rcases lt_trichotomy j₁.1 j₂.1 with hlt | heq | hlt
  · exact (hstep j₁ j₂ hlt hj).elim
  · exact Fin.ext heq
  · exact (hstep j₂ j₁ hlt hj.symm).elim

/-- For any finite abelian group `A` and `V : FDRep K A` over an algebraically closed field `K`,
the root multiset of `charpoly (V.ρ (c ^ k))` is obtained by raising every root of
`charpoly (V.ρ c)` to the `k`-th power. -/
private theorem charpoly_roots_pow_of_commGroup {K : Type u} {A : Type v} [Field K] [IsAlgClosed K]
    [Group A] (hcommA : ∀ g h : A, g * h = h * g) (V : FDRep K A) (c : A) (k : ℕ) :
    (LinearMap.charpoly (V.ρ (c ^ k))).roots = (LinearMap.charpoly (V.ρ c)).roots.map (· ^ k) := by
  classical
  obtain ⟨d, hd⟩ : ∃ d, Module.finrank K V = d := ⟨_, rfl⟩
  induction d using Nat.strong_induction_on generalizing V with
  | _ d ih =>
    by_cases h0 : d = 0
    · subst h0
      have hsub : Subsingleton V := Module.finrank_zero_iff.mp hd
      have h1 : V.ρ (c ^ k) = 1 := by ext v; exact Subsingleton.elim _ _
      have h2 : V.ρ c = 1 := by ext v; exact Subsingleton.elim _ _
      rw [h1, h2]
      let b := Module.finBasis K V
      have hcp1 : (1 : Module.End K V).charpoly = 1 := by
        rw [← LinearMap.charpoly_toMatrix (1 : Module.End K V) b, LinearMap.toMatrix_one,
          Matrix.charpoly_one, Fintype.card_fin, hd, pow_zero]
      simp [hcp1]
    · by_cases hSimple : Simple V
      · have hW := FDRep.isIrreducible_of_simple V
        have : Nontrivial V := hW.nontrivial
        have hcomm : ∀ g h : A, Commute (V.ρ g) (V.ρ h) := fun g h ↦ by
          change V.ρ g * V.ρ h = V.ρ h * V.ρ g
          rw [← map_mul, ← map_mul, hcommA g h]
        choose lam hlam using fun g : A ↦
          hW.exists_forall_apply_eq_smul (V.ρ g) fun h w ↦
            congrArg (fun f : Module.End K V ↦ f w) (hcomm g h).eq
        obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
        have hdim1 : Module.finrank K V = 1 := by
          let spanRep : Subrepresentation V.ρ :=
            { toSubmodule := Submodule.span K {v₀}
              apply_mem_toSubmodule := fun g {v} hv ↦ by
                rcases Submodule.mem_span_singleton.mp hv with ⟨a, rfl⟩
                rw [map_smul, hlam g v₀, smul_comm]
                exact Submodule.smul_mem _ _
                  (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v₀))) }
          have htop : spanRep = ⊤ :=
            (hW.eq_bot_or_eq_top spanRep).resolve_left fun hbot ↦ by
              have : v₀ ∈ spanRep.toSubmodule := Submodule.subset_span (Set.mem_singleton v₀)
              rw [hbot] at this
              exact hv₀ this
          have hsp : Submodule.span K ({v₀} : Set V) = ⊤ :=
            congrArg Subrepresentation.toSubmodule htop
          have := finrank_span_singleton (K := K) hv₀
          rw [hsp, finrank_top] at this
          exact this
        have hcp_smul : ∀ g : A, LinearMap.charpoly (V.ρ g) = X - C (lam g) := by
          intro g
          let b := Module.finBasisOfFinrankEq K V hdim1
          rw [← LinearMap.charpoly_toMatrix (V.ρ g) b]
          have hmat : LinearMap.toMatrix b b (V.ρ g) = Matrix.diagonal (fun _ : Fin 1 ↦ lam g) := by
            ext i j
            fin_cases i; fin_cases j
            rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply_eq, hlam g (b _), map_smul,
              b.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
          rw [hmat, Matrix.charpoly_diagonal, Fin.prod_univ_one]
        have hlam_pow : lam (c ^ k) = lam c ^ k := by
          have hiter : ∀ m : ℕ, (V.ρ c)^[m] v₀ = (lam c ^ m) • v₀ := fun m ↦ by
            induction m with
            | zero => simp
            | succ m ihm =>
              rw [Function.iterate_succ_apply', ihm, map_smul, hlam c v₀, smul_smul, pow_succ']
              ring_nf
          have h1 : V.ρ (c ^ k) v₀ = (lam c ^ k) • v₀ := by
            rw [map_pow, pow_apply_eq_iterate]
            exact hiter k
          rw [hlam (c ^ k) v₀] at h1
          exact smul_left_injective K hv₀ h1
        rw [hcp_smul (c ^ k), hcp_smul c, hlam_pow, Polynomial.roots_X_sub_C,
          Polynomial.roots_X_sub_C]
        simp
      · have hnotIrr : ¬ Representation.IsIrreducible V.ρ := fun h ↦
          hSimple (FDRep.simple_of_isIrreducible V)
        have hntV : Nontrivial V :=
          Module.nontrivial_of_finrank_pos (hd.symm ▸ Nat.pos_of_ne_zero h0)
        have hne_bot_top : (⊥ : Subrepresentation V.ρ) ≠ ⊤ := fun h ↦ by
          obtain ⟨v, hv⟩ := exists_ne (0 : V)
          have hvmem : v ∈ (⊥ : Subrepresentation V.ρ).toSubmodule := by rw [h]; trivial
          exact hv hvmem
        have hex : ∃ U : Subrepresentation V.ρ, U ≠ ⊥ ∧ U ≠ ⊤ := by
          by_contra hall
          push Not at hall
          have : Nontrivial (Subrepresentation V.ρ) := ⟨⟨⊥, ⊤, hne_bot_top⟩⟩
          exact hnotIrr ⟨fun U ↦ by
            by_cases hU : U = ⊥
            · exact Or.inl hU
            · exact Or.inr (hall U hU)⟩
        rcases hex with ⟨U, hUbot, hUtop⟩
        have hUpos : 0 < Module.finrank K U.toSubmodule := by
          have : Nontrivial U.toSubmodule :=
            Submodule.nontrivial_iff_ne_bot.mpr fun h ↦
              hUbot (Subrepresentation.toSubmodule_injective h)
          exact Module.finrank_pos
        have hQpos : 0 < Module.finrank K (V ⧸ U.toSubmodule) := by
          have hne_top : U.toSubmodule ≠ ⊤ := fun h ↦
            hUtop (Subrepresentation.toSubmodule_injective h)
          obtain ⟨v, hv⟩ : ∃ v : V, v ∉ U.toSubmodule := by
            by_contra hall
            push Not at hall
            exact hne_top (eq_top_iff.mpr fun v _ ↦ hall v)
          have : Nontrivial (V ⧸ U.toSubmodule) :=
            ⟨⟨Submodule.Quotient.mk v, 0, fun h ↦
              hv ((Submodule.Quotient.mk_eq_zero U.toSubmodule).mp h)⟩⟩
          exact Module.finrank_pos
        have hsum : Module.finrank K (V ⧸ U.toSubmodule) + Module.finrank K U.toSubmodule = d :=
          (Submodule.finrank_quotient_add_finrank U.toSubmodule).trans hd
        have hUlt : Module.finrank K U.toSubmodule < d := by omega
        have hQlt : Module.finrank K (V ⧸ U.toSubmodule) < d := by omega
        have hcp_mul : ∀ g : A, LinearMap.charpoly (V.ρ g) =
            LinearMap.charpoly (U.toRepresentation g) * LinearMap.charpoly (U.quotient g) := by
          intro g
          obtain ⟨W, hUW⟩ := Submodule.exists_isCompl U.toSubmodule
          let eUW := Submodule.prodEquivOfIsCompl U.toSubmodule W hUW
          let eQ := (Submodule.quotientEquivOfIsCompl U.toSubmodule W hUW).symm
          let bU := Module.finBasis K U.toSubmodule
          let bW := Module.finBasis K W
          let bV := (bU.prod bW).map eUW
          let bQ := bW.map eQ
          let M := LinearMap.toMatrix bV bV (V.ρ g)
          let M₁₁ := LinearMap.toMatrix bU bU (U.toRepresentation g)
          let M₂₂ := LinearMap.toMatrix bQ bQ (U.quotient g)
          have hM : M = Matrix.fromBlocks M₁₁ M.toBlocks₁₂ 0 M₂₂ := by
            ext i j
            rcases i with i | i <;> rcases j with j | j
            · have hmem : V.ρ g (bU j : V) ∈ U.toSubmodule := U.apply_mem_toSubmodule g (bU j).2
              have hsymm : eUW.symm (V.ρ g (bU j : V)) = (⟨V.ρ g (bU j : V), hmem⟩, 0) := by
                apply eUW.injective
                rw [eUW.apply_symm_apply]
                change V.ρ g (bU j : V) = V.ρ g (bU j : V) + 0
                rw [add_zero]
              simp only [M, M₁₁, Matrix.fromBlocks_apply₁₁, LinearMap.toMatrix_apply, bV,
                Module.Basis.map_apply, Module.Basis.prod_apply, Module.Basis.map_repr]
              change bU.repr (eUW.symm (V.ρ g (eUW (bU j, 0)))).1 i =
                bU.repr (U.toRepresentation g (bU j)) i
              have h0' : eUW (bU j, 0) = (bU j : V) := by
                change (bU j : V) + 0 = (bU j : V); rw [add_zero]
              rw [h0', hsymm]; rfl
            · simp [Matrix.fromBlocks_apply₁₂, Matrix.toBlocks₁₂]
            · have hmem : V.ρ g (bU j : V) ∈ U.toSubmodule := U.apply_mem_toSubmodule g (bU j).2
              have hsymm : eUW.symm (V.ρ g (bU j : V)) = (⟨V.ρ g (bU j : V), hmem⟩, 0) := by
                apply eUW.injective
                rw [eUW.apply_symm_apply]
                change V.ρ g (bU j : V) = V.ρ g (bU j : V) + 0
                rw [add_zero]
              simp only [M, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, LinearMap.toMatrix_apply,
                bV, Module.Basis.map_apply, Module.Basis.prod_apply, Module.Basis.map_repr]
              change bW.repr (eUW.symm (V.ρ g (eUW (bU j, 0)))).2 i = 0
              have h0' : eUW (bU j, 0) = (bU j : V) := by
                change (bU j : V) + 0 = (bU j : V); rw [add_zero]
              rw [h0', hsymm, map_zero]; rfl
            · have hproj : eQ (eUW.symm (V.ρ g (bW j : V))).2 =
                  Submodule.Quotient.mk (V.ρ g (bW j : V)) := by
                have hdecomp : ((eUW.symm (V.ρ g (bW j : V))).1 : V) +
                    ((eUW.symm (V.ρ g (bW j : V))).2 : V) = V.ρ g (bW j : V) :=
                  eUW.apply_symm_apply (V.ρ g (bW j : V))
                have hmk : Submodule.Quotient.mk (p := U.toSubmodule) (V.ρ g (bW j : V)) =
                    Submodule.Quotient.mk (p := U.toSubmodule)
                      ((eUW.symm (V.ρ g (bW j : V))).2 : V) := by
                  conv_lhs => rw [← hdecomp]
                  rw [Submodule.Quotient.mk_add,
                    (Submodule.Quotient.mk_eq_zero U.toSubmodule).mpr
                      (eUW.symm (V.ρ g (bW j : V))).1.2, zero_add]
                rw [hmk]; rfl
              simp only [M, M₂₂, Matrix.fromBlocks_apply₂₂, LinearMap.toMatrix_apply, bV, bQ,
                Module.Basis.map_apply, Module.Basis.prod_apply, Module.Basis.map_repr]
              change bW.repr (eUW.symm (V.ρ g (eUW (0, bW j)))).2 i =
                bW.repr (eQ.symm (U.quotient g (eQ (bW j)))) i
              have h0' : eUW (0, bW j) = (bW j : V) := by
                change (0 : V) + (bW j : V) = (bW j : V); rw [zero_add]
              have hquot : U.quotient g (eQ (bW j)) = Submodule.Quotient.mk (V.ρ g (bW j : V)) :=
                rfl
              rw [h0', hquot, ← hproj, eQ.symm_apply_apply]
          rw [← LinearMap.charpoly_toMatrix (V.ρ g) bV,
            ← LinearMap.charpoly_toMatrix (U.toRepresentation g) bU,
            ← LinearMap.charpoly_toMatrix (U.quotient g) bQ]
          change M.charpoly = M₁₁.charpoly * M₂₂.charpoly
          rw [hM, Matrix.charpoly_fromBlocks_zero₂₁]
        rw [hcp_mul (c ^ k), hcp_mul c,
          Polynomial.roots_mul (mul_ne_zero (LinearMap.charpoly_monic _).ne_zero
            (LinearMap.charpoly_monic _).ne_zero),
          Polynomial.roots_mul (mul_ne_zero (LinearMap.charpoly_monic _).ne_zero
            (LinearMap.charpoly_monic _).ne_zero),
          Multiset.map_add]
        have ihU := ih (Module.finrank K U.toSubmodule) hUlt (FDRep.of U.toRepresentation) rfl
        have ihQ := ih (Module.finrank K (V ⧸ U.toSubmodule)) hQlt (FDRep.of U.quotient) rfl
        exact congrArg₂ (· + ·) ihU ihQ

/-- Characteristic polynomial of a block-diagonal matrix indexed by `Fin r`. -/
private theorem charpoly_blockDiagonal_fin {K : Type*} [Field K] {r m : ℕ}
    (B : Fin r → Matrix (Fin m) (Fin m) K) :
    (Matrix.blockDiagonal B).charpoly = ∏ j : Fin r, (B j).charpoly := by
  induction r with
  | zero =>
    simp [Matrix.charpoly, Matrix.det_isEmpty]
  | succ r ih =>
    let e : (Fin m × Fin r) ⊕ Fin m ≃ Fin m × Fin (r + 1) :=
      { toFun := fun x ↦ match x with
          | Sum.inl p => (p.1, p.2.castSucc)
          | Sum.inr i => (i, Fin.last r)
        invFun := fun p ↦ if h : p.2.val < r then Sum.inl (p.1, ⟨p.2.val, h⟩) else Sum.inr p.1
        left_inv := fun x ↦ by
          rcases x with ⟨i, j⟩ | i
          · simp [j.isLt]
          · simp
        right_inv := fun ⟨i, j⟩ ↦ by
          by_cases h : j.val < r
          · simp [h]
          · have hj : j = Fin.last r := Fin.ext (by have := j.isLt; rw [Fin.val_last]; omega)
            simp [hj] }
    have hreidx : Matrix.reindex e.symm e.symm (Matrix.blockDiagonal B) =
        Matrix.fromBlocks (Matrix.blockDiagonal (fun j : Fin r ↦ B j.castSucc)) 0 0
          (B (Fin.last r)) := by
      ext a b
      rcases a with ⟨i₁, j₁⟩ | i₁ <;> rcases b with ⟨i₂, j₂⟩ | i₂
      · simp [Matrix.reindex_apply, Matrix.submatrix_apply, e, Matrix.blockDiagonal_apply,
          Matrix.fromBlocks_apply₁₁]
      · simp [Matrix.reindex_apply, Matrix.submatrix_apply, e, Matrix.blockDiagonal_apply,
          Matrix.fromBlocks_apply₁₂, Fin.castSucc_ne_last]
      · simp [Matrix.reindex_apply, Matrix.submatrix_apply, e, Matrix.blockDiagonal_apply,
          Matrix.fromBlocks_apply₂₁, (Fin.castSucc_ne_last _).symm]
      · simp [Matrix.reindex_apply, Matrix.submatrix_apply, e, Matrix.blockDiagonal_apply,
          Matrix.fromBlocks_apply₂₂]
    rw [← Matrix.charpoly_reindex e.symm (Matrix.blockDiagonal B), hreidx,
      Matrix.charpoly_fromBlocks_zero₂₁, ih (fun j : Fin r ↦ B j.castSucc), Fin.prod_univ_castSucc]

/-- Ring homomorphism `Matrix (Fin m) (Fin m) E →+* Matrix (Fin (r * m)) (Fin (r * m)) F`
realizing Weil restriction of scalars with respect to an `F`-basis `b : Module.Basis (Fin r) F E`
by replacing each `(i, k)` entry `a : E` with its `r × r` left-multiplication matrix
`Algebra.leftMulMatrix b a`. -/
noncomputable def weilRestrictMatrixRingHom {F E : Type*} [Field F] [Field E] [Algebra F E]
    {r : ℕ} (b : Module.Basis (Fin r) F E) (m : ℕ) :
    Matrix (Fin m) (Fin m) E →+* Matrix (Fin (r * m)) (Fin (r * m)) F where
  toFun A p q :=
    Algebra.leftMulMatrix b (A (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2)
      (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1
  map_one' := by
    ext p q
    obtain ⟨⟨c₁, i⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨⟨c₂, j⟩, rfl⟩ := finProdFinEquiv.surjective q
    simp only [Equiv.symm_apply_apply, Matrix.one_apply, finProdFinEquiv.injective.eq_iff,
      Prod.mk.injEq]
    by_cases hij : i = j
    · subst hij
      simp [Matrix.one_apply]
    · simp [hij]
  map_mul' A B := by
    ext p q
    obtain ⟨⟨c₁, i⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨⟨c₂, j⟩, rfl⟩ := finProdFinEquiv.surjective q
    change Algebra.leftMulMatrix b ((A * B)
        (finProdFinEquiv.symm (finProdFinEquiv (c₁, i))).2
        (finProdFinEquiv.symm (finProdFinEquiv (c₂, j))).2)
        (finProdFinEquiv.symm (finProdFinEquiv (c₁, i))).1
        (finProdFinEquiv.symm (finProdFinEquiv (c₂, j))).1 =
      ∑ idx : Fin (r * m),
        Algebra.leftMulMatrix b (A (finProdFinEquiv.symm (finProdFinEquiv (c₁, i))).2
          (finProdFinEquiv.symm idx).2) (finProdFinEquiv.symm (finProdFinEquiv (c₁, i))).1
          (finProdFinEquiv.symm idx).1 *
        Algebra.leftMulMatrix b (B (finProdFinEquiv.symm idx).2
          (finProdFinEquiv.symm (finProdFinEquiv (c₂, j))).2) (finProdFinEquiv.symm idx).1
          (finProdFinEquiv.symm (finProdFinEquiv (c₂, j))).1
    simp only [Equiv.symm_apply_apply]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type_right]
    simp only [Equiv.symm_apply_apply, Matrix.mul_apply, map_sum, map_mul, Matrix.sum_apply]
  map_zero' := by
    ext p q
    simp
  map_add' A B := by
    ext p q
    change Algebra.leftMulMatrix b ((A + B) _ _) _ _ =
      Algebra.leftMulMatrix b (A _ _) _ _ + Algebra.leftMulMatrix b (B _ _) _ _
    rw [Matrix.add_apply, map_add, Matrix.add_apply]

/-- Weil restriction of scalars homomorphism `GL (Fin m) E →* GL (Fin (r * m)) F` with respect to
an `F`-basis `b : Module.Basis (Fin r) F E`. -/
noncomputable def weilRestrictGL {F E : Type*} [Field F] [Field E] [Algebra F E]
    {r : ℕ} (b : Module.Basis (Fin r) F E) (m : ℕ) :
    GL (Fin m) E →* GL (Fin (r * m)) F :=
  Units.map (weilRestrictMatrixRingHom b m).toMonoidHom

/-- Exact entry formula for `weilRestrictGL b m A`. -/
theorem weilRestrictGL_apply {F E : Type*} [Field F] [Field E] [Algebra F E]
    {r : ℕ} (b : Module.Basis (Fin r) F E) (m : ℕ) (A : GL (Fin m) E)
    (c' c₀ : Fin r) (i k₀ : Fin m) :
    (weilRestrictGL b m A : Matrix (Fin (r * m)) (Fin (r * m)) F)
        (finProdFinEquiv (c', i)) (finProdFinEquiv (c₀, k₀)) =
      b.repr ((A : Matrix (Fin m) (Fin m) E) i k₀ * b c₀) c' := by
  change Algebra.leftMulMatrix b ((A : Matrix (Fin m) (Fin m) E)
      (finProdFinEquiv.symm (finProdFinEquiv (c', i))).2
      (finProdFinEquiv.symm (finProdFinEquiv (c₀, k₀))).2)
      (finProdFinEquiv.symm (finProdFinEquiv (c', i))).1
      (finProdFinEquiv.symm (finProdFinEquiv (c₀, k₀))).1 = _
  simp only [Equiv.symm_apply_apply]
  exact Algebra.leftMulMatrix_eq_repr_mul b _ c' c₀

/-- `weilRestrictGL` agrees with `StableBlockHomology.restrictScalarsGL` on all matrices with
entries in the base field `F`. -/
theorem restrictScalarsGL_map_eq_weilRestrictGL {F E : Type} [Field F] [Field E] [Algebra F E]
    {r : ℕ} (b : Module.Basis (Fin r) F E) (m : ℕ) (u : GL (Fin m) F) :
    StableBlockHomology.restrictScalarsGL b m (Matrix.GeneralLinearGroup.map (algebraMap F E) u) =
      weilRestrictGL b m (Matrix.GeneralLinearGroup.map (algebraMap F E) u) := by
  apply Units.ext
  ext p q
  rw [StableBlockHomology.restrictScalarsGL_map_apply]
  obtain ⟨⟨c₁, i⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨c₂, j⟩, rfl⟩ := finProdFinEquiv.surjective q
  rw [weilRestrictGL_apply]
  simp only [Equiv.symm_apply_apply]
  change (if c₁ = c₂ then (u : Matrix (Fin m) (Fin m) F) i j else 0) =
    b.repr (algebraMap F E ((u : Matrix (Fin m) (Fin m) F) i j) * b c₂) c₁
  rw [← Algebra.smul_def, map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
    Finsupp.single_apply, smul_eq_mul]
  by_cases hc : c₁ = c₂
  · subst hc; simp
  · simp [hc, Ne.symm hc]

/-- Characteristic polynomial factorization of `weilRestrictGL b m A` over a field `K` containing
`E / F`: it splits into the product of the `r` Frobenius-conjugate characteristic polynomials. -/
theorem charpoly_weilRestrictGL (F E K : Type*) [Field F] [Fintype F] [Field E] [Finite E]
    [Algebra F E] [Field K] [Algebra F K] [Algebra E K] [IsScalarTower F E K]
    {r : ℕ} (b : Module.Basis (Fin r) F E) (m : ℕ) (A : GL (Fin m) E) :
    ((weilRestrictGL b m A :
        Matrix (Fin (r * m)) (Fin (r * m)) F).map (algebraMap F K)).charpoly =
      ∏ j : Fin r, ((A : Matrix (Fin m) (Fin m) E).map (frobeniusAlgHom F E K j.1)).charpoly := by
  classical
  have hr : Module.finrank F E = r := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  let φ : Fin r → E →ₐ[F] K := fun j ↦ frobeniusAlgHom F E K j.1
  have hφ_inj : Function.Injective φ := frobeniusAlgHom_injective_fin F E K hr
  let ΦLin : (Fin (r * m) → K) →ₗ[K] (Fin m × Fin r → K) :=
    { toFun := fun v p ↦ ∑ c : Fin r, v (finProdFinEquiv (c, p.1)) * φ p.2 (b c)
      map_add' := fun v₁ v₂ ↦ by
        funext p
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a v ↦ by
        funext p
        simp [mul_assoc, Finset.mul_sum] }
  let V : Matrix (Fin r) (Fin r) K := fun j c ↦ φ j (b c)
  have hV_rows : LinearIndependent K (fun j : Fin r ↦ fun c : Fin r ↦ V j c) := by
    have hli := (linearIndependent_algHom_toLinearMap F E K).comp φ hφ_inj
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro g hg
    apply hli g
    apply b.ext
    intro c
    have hgc := congrFun hg c
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, V] at hgc
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
    exact hgc
  have hV_inj : Function.Injective (Matrix.toLin' V) := by
    have hVT_inj : Function.Injective (Matrix.toLin' V.transpose) := by
      rw [injective_iff_map_eq_zero]
      intro g hg
      rw [Fintype.linearIndependent_iff] at hV_rows
      funext j
      refine hV_rows g ?_ j
      funext c
      have hgc := congrFun hg c
      simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        mul_comm] using hgc
    have hVT_bij : Function.Bijective (Matrix.toLin' V.transpose) :=
      ⟨hVT_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hVT_inj⟩
    let eVT := LinearEquiv.ofBijective (Matrix.toLin' V.transpose) hVT_bij
    let B : Matrix (Fin r) (Fin r) K := LinearMap.toMatrix' eVT.symm.toLinearMap
    have hVTB : V.transpose * B = 1 := by
      rw [← LinearMap.toMatrix'_toLin' V.transpose, ← LinearMap.toMatrix'_comp]
      have hcomp : (Matrix.toLin' V.transpose).comp eVT.symm.toLinearMap = LinearMap.id := by
        apply LinearMap.ext
        intro v
        exact eVT.apply_symm_apply v
      rw [hcomp, LinearMap.toMatrix'_id]
    have hBV : B.transpose * V = 1 := by
      have h := congrArg Matrix.transpose hVTB
      simpa [Matrix.transpose_mul] using h
    intro x y hxy
    have h1 : Matrix.mulVec (B.transpose * V) x = Matrix.mulVec (B.transpose * V) y := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      exact congrArg (Matrix.mulVec B.transpose) hxy
    simpa [hBV] using h1
  have hΦ_inj : Function.Injective ΦLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    funext idx
    obtain ⟨⟨c, i⟩, rfl⟩ := finProdFinEquiv.surjective idx
    have hmul : Matrix.toLin' V (fun c' : Fin r ↦ v (finProdFinEquiv (c', i))) =
        Matrix.toLin' V 0 := by
      rw [map_zero]
      funext j
      have hji := congrFun hv (i, j)
      simp only [ΦLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hji
      change ∑ c' : Fin r, φ j (b c') * v (finProdFinEquiv (c', i)) = 0
      simpa [mul_comm] using hji
    exact congrFun (hV_inj hmul) c
  let Φ : (Fin (r * m) → K) ≃ₗ[K] (Fin m × Fin r → K) :=
    LinearEquiv.ofBijective ΦLin ⟨hΦ_inj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
        simp [mul_comm])).mp hΦ_inj⟩
  let M_res : Matrix (Fin (r * m)) (Fin (r * m)) K :=
    (weilRestrictGL b m A : Matrix (Fin (r * m)) (Fin (r * m)) F).map (algebraMap F K)
  let M_blk : Matrix (Fin m × Fin r) (Fin m × Fin r) K :=
    Matrix.blockDiagonal (fun j : Fin r ↦ (A : Matrix (Fin m) (Fin m) E).map (φ j))
  have hΦ_comm : ∀ v : Fin (r * m) → K,
      Φ (Matrix.toLin' M_res v) = Matrix.toLin' M_blk (Φ v) := by
    intro v
    have hlin : (Φ.toLinearMap.comp (Matrix.toLin' M_res)) v =
        ((Matrix.toLin' M_blk).comp Φ.toLinearMap) v := by
      refine LinearMap.congr_fun ((Pi.basisFun K (Fin (r * m))).ext fun idx ↦ ?_) v
      obtain ⟨⟨c₀, k₀⟩, rfl⟩ := finProdFinEquiv.surjective idx
      funext ⟨i, j⟩
      have hbasis : Pi.basisFun K (Fin (r * m)) (finProdFinEquiv (c₀, k₀)) =
          Pi.single (finProdFinEquiv (c₀, k₀)) (1 : K) := by
        ext x; simp [Pi.basisFun_apply]
      simp only [LinearMap.comp_apply, hbasis]
      have hLHS : Φ.toLinearMap (Matrix.toLin' M_res
          (Pi.single (finProdFinEquiv (c₀, k₀)) (1 : K))) (i, j) =
          φ j ((A : Matrix (Fin m) (Fin m) E) i k₀ * b c₀) := by
        change ∑ c' : Fin r, (Matrix.mulVec M_res
            (Pi.single (finProdFinEquiv (c₀, k₀)) (1 : K)))
            (finProdFinEquiv (c', i)) * φ j (b c') = _
        have hcol : ∀ c' : Fin r, (Matrix.mulVec M_res
            (Pi.single (finProdFinEquiv (c₀, k₀)) (1 : K)))
            (finProdFinEquiv (c', i)) =
            algebraMap F K (b.repr ((A : Matrix (Fin m) (Fin m) E) i k₀ * b c₀) c') := by
          intro c'
          rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (finProdFinEquiv (c₀, k₀))]
          · simp [M_res, weilRestrictGL_apply]
          · intro x _ hx
            simp [Pi.single_eq_of_ne hx]
          · intro h; exact (h (Finset.mem_univ _)).elim
        simp_rw [hcol]
        have hsum : ∑ c' : Fin r,
            algebraMap F K (b.repr ((A : Matrix (Fin m) (Fin m) E) i k₀ * b c₀) c') *
              φ j (b c') =
            φ j (∑ c' : Fin r,
              b.repr ((A : Matrix (Fin m) (Fin m) E) i k₀ * b c₀) c' • b c') := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun c' _ ↦ ?_
          rw [map_smul, Algebra.smul_def]
        rw [hsum, b.sum_repr]
      have hRHS : Matrix.toLin' M_blk
          (Φ.toLinearMap (Pi.single (finProdFinEquiv (c₀, k₀)) (1 : K))) (i, j) =
          φ j ((A : Matrix (Fin m) (Fin m) E) i k₀ * b c₀) := by
        change ∑ p : Fin m × Fin r, M_blk (i, j) p *
            (∑ c : Fin r, (Pi.single (M := fun _ ↦ K) (finProdFinEquiv (c₀, k₀)) (1 : K))
              (finProdFinEquiv (c, p.1)) * φ p.2 (b c)) = _
        have hinner : ∀ p : Fin m × Fin r,
            (∑ c : Fin r, (Pi.single (M := fun _ ↦ K) (finProdFinEquiv (c₀, k₀)) (1 : K))
              (finProdFinEquiv (c, p.1)) * φ p.2 (b c)) =
            if p.1 = k₀ then φ p.2 (b c₀) else 0 := by
          intro ⟨k, j'⟩
          by_cases hk : k = k₀
          · subst hk
            rw [ite_eq_left rfl, Finset.sum_eq_single c₀]
            · simp
            · intro c _ hc
              have hne : finProdFinEquiv (c, k) ≠ finProdFinEquiv (c₀, k) :=
                fun h ↦ hc (congrArg Prod.fst (finProdFinEquiv.injective h))
              simp [Pi.single_eq_of_ne hne]
            · intro h; exact (h (Finset.mem_univ c₀)).elim
          · rw [ite_eq_right hk]
            refine Finset.sum_eq_zero fun c _ ↦ ?_
            have hne : finProdFinEquiv (c, k) ≠ finProdFinEquiv (c₀, k₀) :=
              fun h ↦ hk (congrArg Prod.snd (finProdFinEquiv.injective h))
            simp [Pi.single_eq_of_ne hne]
        simp_rw [hinner]
        rw [Finset.sum_eq_single (k₀, j)]
        · simp [M_blk, Matrix.blockDiagonal_apply, map_mul]
        · intro ⟨k, j'⟩ _ hpne
          by_cases hj' : j' = j
          · subst hj'
            have hk : k ≠ k₀ := fun h ↦ hpne (Prod.ext h rfl)
            simp [hk]
          · simp [M_blk, Matrix.blockDiagonal_apply, Ne.symm hj']
        · intro h; exact (h (Finset.mem_univ (k₀, j))).elim
      rw [hLHS, hRHS]
    exact hlin
  have hconj : Φ.conj (Matrix.toLin' M_res) = Matrix.toLin' M_blk := by
    apply LinearMap.ext
    intro w
    have h := hΦ_comm (Φ.symm w)
    simpa [LinearEquiv.conj_apply] using h
  have hcp : M_res.charpoly = M_blk.charpoly := by
    rw [← Matrix.charpoly_toLin' M_res, ← Matrix.charpoly_toLin' M_blk, ← Φ.charpoly_conj, hconj]
  rw [show ((weilRestrictGL b m A :
      Matrix (Fin (r * m)) (Fin (r * m)) F).map (algebraMap F K)).charpoly = M_res.charpoly
      from rfl, hcp]
  exact charpoly_blockDiagonal_fin (fun j : Fin r ↦ (A : Matrix (Fin m) (Fin m) E).map (φ j))

/-- For a monic polynomial `P : K[X]` over an algebraically closed field `K` and a ring
automorphism `e : K ≃+* K`, the root multiset of `P.map e.toRingHom` is `P.roots.map e`. -/
private theorem roots_map_ringEquiv_of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K]
    (e : K ≃+* K) {P : Polynomial K} (hP : P.Monic) :
    (P.map e.toRingHom).roots = P.roots.map e := by
  have hsplit : P = (P.roots.map fun r ↦ X - C r).prod :=
    (IsAlgClosed.splits P).eq_prod_roots_of_monic hP
  have hmap : P.map e.toRingHom = ((P.roots.map e).map fun r ↦ X - C r).prod := by
    conv_lhs => rw [hsplit]
    rw [Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun r _ ↦ ?_
    simp
  rw [hmap, Polynomial.roots_multiset_prod_X_sub_C]

/-- **Restriction-of-Scalars Compatibility**: for a degree-`r` finite field extension `E / F` with
basis `b : Module.Basis (Fin r) F E`, restricting `β_{r*m, F}` along
`weilRestrictGL b m : GL_m(E) →* GL_{r*m}(F)` equals the Frobenius orbit sum
`∑ j : Fin r, ψ^{q^j}(β_{m, E})` in `R_ℂ(GL_m(E))`. -/
theorem repRingRes_weilRestrictGL_quillenBrauerLift (F E K : Type*) [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] [Field K] [Algebra F K] [Algebra E K]
    [IsScalarTower F E K] [IsAlgClosed K] {σ : Kˣ →* ℂˣ} (hσ : Function.Injective σ)
    {r : ℕ} (b : Module.Basis (Fin r) F E) (m : ℕ) :
    TauCeti.repRingRes ℂ (weilRestrictGL b m) (quillenBrauerLift F K hσ (r * m)) =
      ∑ j : Fin r, PreLambdaRing.adamsOp (Fintype.card F ^ (j : ℕ))
        (quillenBrauerLift E K hσ m) := by
  apply TauCeti.repRingCharacter_injective
  funext A
  rw [TauCeti.repRingCharacter_repRingRes_apply, repRingCharacter_quillenBrauerLift,
    definingBrauerChar_def, charpoly_weilRestrictGL F E K b m A,
    polyBrauerSum_prod σ Finset.univ _ (fun j _ ↦ (Matrix.charpoly_monic _).ne_zero),
    map_sum, Finset.sum_apply]
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  have : Fact (ringChar F).Prime := ⟨hp⟩
  have : CharP K (ringChar F) := charP_of_injective_algebraMap (algebraMap F K).injective _
  rcases FiniteField.card F (ringChar F) with ⟨n, _, hq⟩
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpos : 1 ≤ Fintype.card F ^ (j : ℕ) := Nat.one_le_pow _ _ Fintype.card_pos
  rw [TauCeti.repRingCharacter_adamsOp_apply hpos, repRingCharacter_quillenBrauerLift,
    definingBrauerChar_def]
  let frob : K →+* K := iterateFrobenius K (ringChar F) ((n : ℕ) * j.1)
  have hfrob_surj : Function.Surjective frob := by
    intro y
    have hpow_pos : 0 < (ringChar F) ^ ((n : ℕ) * j.1) := pow_pos hp.pos _
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq y hpow_pos
    exact ⟨x, hx⟩
  let frobEquiv : K ≃+* K := RingEquiv.ofBijective frob ⟨frob.injective, hfrob_surj⟩
  have hfrob_apply : ∀ x : K, frobEquiv x = x ^ (Fintype.card F ^ (j : ℕ)) := fun x ↦ by
    change x ^ ((ringChar F) ^ ((n : ℕ) * j.1)) = _
    rw [pow_mul, ← hq]
  have hmap_mat : (A : Matrix (Fin m) (Fin m) E).map (frobeniusAlgHom F E K j.1) =
      ((A : Matrix (Fin m) (Fin m) E).map (algebraMap E K)).map frobEquiv.toRingHom := by
    ext i k
    simp [Matrix.map_apply, frobeniusAlgHom_apply, hfrob_apply]
  have hrootsL : ((A : Matrix (Fin m) (Fin m) E).map (frobeniusAlgHom F E K j.1)).charpoly.roots =
      ((A : Matrix (Fin m) (Fin m) E).map (algebraMap E K)).charpoly.roots.map
        (· ^ (Fintype.card F ^ (j : ℕ))) := by
    rw [hmap_mat, Matrix.charpoly_map,
      roots_map_ringEquiv_of_isAlgClosed frobEquiv (Matrix.charpoly_monic _)]
    exact Multiset.map_congr rfl fun x _ ↦ hfrob_apply x
  have hrootsR : (((A ^ (Fintype.card F ^ (j : ℕ)) : GL (Fin m) E) :
      Matrix (Fin m) (Fin m) E).map (algebraMap E K)).charpoly.roots =
      ((A : Matrix (Fin m) (Fin m) E).map (algebraMap E K)).charpoly.roots.map
        (· ^ (Fintype.card F ^ (j : ℕ))) := by
    let C : Subgroup (GL (Fin m) E) := Subgroup.zpowers A
    have hCcomm : ∀ x y : C, x * y = y * x := fun x y ↦ by
      rcases x with ⟨_, k₁, rfl⟩
      rcases y with ⟨_, k₂, rfl⟩
      apply Subtype.ext
      change A ^ k₁ * A ^ k₂ = A ^ k₂ * A ^ k₁
      rw [← zpow_add, ← zpow_add, add_comm]
    let ρC : Representation K C (Fin m → K) :=
      { toFun := fun c ↦ Matrix.toLin' ((c.1 : Matrix (Fin m) (Fin m) E).map (algebraMap E K))
        map_one' := by simp; rfl
        map_mul' := fun x y ↦ by
          change Matrix.toLin' (((x.1 : Matrix (Fin m) (Fin m) E) *
            (y.1 : Matrix (Fin m) (Fin m) E)).map (algebraMap E K)) = _
          rw [Matrix.map_mul, Matrix.toLin'_mul]
          rfl }
    let VC : FDRep K C := FDRep.of ρC
    have h := charpoly_roots_pow_of_commGroup hCcomm VC ⟨A, Subgroup.mem_zpowers A⟩
      (Fintype.card F ^ j.1)
    have hL' : LinearMap.charpoly (VC.ρ (⟨A, Subgroup.mem_zpowers A⟩ ^ Fintype.card F ^ j.1)) =
        (((A ^ (Fintype.card F ^ (j : ℕ)) : GL (Fin m) E) :
          Matrix (Fin m) (Fin m) E).map (algebraMap E K)).charpoly := by
      change (Matrix.toLin' (((A ^ (Fintype.card F ^ (j : ℕ)) : GL (Fin m) E) :
        Matrix (Fin m) (Fin m) E).map (algebraMap E K))).charpoly = _
      exact Matrix.charpoly_toLin' _
    have hR' : LinearMap.charpoly (VC.ρ ⟨A, Subgroup.mem_zpowers A⟩) =
        ((A : Matrix (Fin m) (Fin m) E).map (algebraMap E K)).charpoly := by
      change (Matrix.toLin' ((A : Matrix (Fin m) (Fin m) E).map (algebraMap E K))).charpoly = _
      exact Matrix.charpoly_toLin' _
    rw [← hL', ← hR']
    exact h
  rw [polyBrauerSum_def, polyBrauerSum_def, hrootsL, hrootsR]

/-- Compatibility with `StableBlockHomology.restrictScalarsGL`: on the base-field image
`GL_m(F) ↪ GL_m(E) ↪ GL_{r*m}(F)`, the Quillen–Brauer lift restricts to `r • β_{m, F}`. -/
theorem repRingRes_restrictScalarsGL_comp_map_quillenBrauerLift (F E K : Type) [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] [Field K] [Algebra F K] [Algebra E K]
    [IsScalarTower F E K] [IsAlgClosed K] {σ : Kˣ →* ℂˣ} (hσ : Function.Injective σ)
    {r : ℕ} (b : Module.Basis (Fin r) F E) (m : ℕ) :
    TauCeti.repRingRes ℂ
        ((StableBlockHomology.restrictScalarsGL b m).comp
          (Matrix.GeneralLinearGroup.map (algebraMap F E)))
        (quillenBrauerLift F K hσ (r * m)) =
      r • quillenBrauerLift F K hσ m := by
  let _ : Fintype F := Fintype.ofFinite F
  apply TauCeti.repRingCharacter_injective
  funext u
  rw [TauCeti.repRingCharacter_repRingRes_apply, MonoidHom.comp_apply,
    restrictScalarsGL_map_eq_weilRestrictGL b m u,
    ← TauCeti.repRingCharacter_repRingRes_apply (φ := weilRestrictGL b m),
    repRingRes_weilRestrictGL_quillenBrauerLift F E K hσ b m, map_sum, Finset.sum_apply, map_nsmul,
    Pi.smul_apply, repRingCharacter_quillenBrauerLift]
  have hterm : ∀ j : Fin r,
      TauCeti.repRingCharacter ℂ (GL (Fin m) E)
        (PreLambdaRing.adamsOp (Fintype.card F ^ (j : ℕ)) (quillenBrauerLift E K hσ m))
        (Matrix.GeneralLinearGroup.map (algebraMap F E) u) =
      definingBrauerChar F K σ m u := by
    intro j
    have hpos : 1 ≤ Fintype.card F ^ (j : ℕ) := Nat.one_le_pow _ _ Fintype.card_pos
    rw [TauCeti.repRingCharacter_adamsOp_apply hpos, repRingCharacter_quillenBrauerLift,
      definingBrauerChar_def, ← map_pow]
    have hmat : ((Matrix.GeneralLinearGroup.map (algebraMap F E) (u ^ Fintype.card F ^ (j : ℕ)) :
        Matrix (Fin m) (Fin m) E).map (algebraMap E K)) =
        ((u ^ Fintype.card F ^ (j : ℕ) : GL (Fin m) F) :
          Matrix (Fin m) (Fin m) F).map (algebraMap F K) := by
      ext i k
      change algebraMap E K (algebraMap F E
          (((u ^ Fintype.card F ^ (j : ℕ) : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) i k)) =
        algebraMap F K
          (((u ^ Fintype.card F ^ (j : ℕ) : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) i k)
      rw [← IsScalarTower.algebraMap_apply F E K]
    rw [hmat, ← definingBrauerChar_def, ← repRingCharacter_quillenBrauerLift F K hσ m,
      ← TauCeti.repRingCharacter_adamsOp_apply hpos, adamsOp_card_pow_quillenBrauerLift,
      repRingCharacter_quillenBrauerLift]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin]

/-- **Frobenius-Invariant Maximal Torus Eigenvalue Formula**: on the Singer-cycle / Weil-restriction
maximal torus `T_{q^r} ≅ Eˣ ↪ GL_r(𝔽_q)` embedded via `TauCeti.unitsLeftMulMatrix b`, the
Quillen–Brauer character evaluates to the sum of the `r` lifted Frobenius-conjugate eigenvalues. -/
theorem definingBrauerChar_unitsLeftMulMatrix (F E K : Type*) [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] [Field K] [Algebra F K] [Algebra E K]
    [IsScalarTower F E K] (σ : Kˣ →* ℂˣ) {r : ℕ} (b : Module.Basis (Fin r) F E) (x : Eˣ) :
    definingBrauerChar F K σ r (TauCeti.unitsLeftMulMatrix b x) =
      ∑ j : Fin r, (σ (Units.map (frobeniusAlgHom F E K j.1 : E →* K) x) : ℂ) := by
  rw [definingBrauerChar_def]
  let e1 : Fin r ≃ Fin (r * 1) :=
    { toFun := fun c ↦ finProdFinEquiv (c, (0 : Fin 1))
      invFun := fun idx ↦ (finProdFinEquiv.symm idx).1
      left_inv := fun c ↦ by simp
      right_inv := fun idx ↦ by
        obtain ⟨⟨c, k⟩, rfl⟩ := finProdFinEquiv.surjective idx
        fin_cases k
        simp }
  let A : GL (Fin 1) E := TauCeti.diagGL (fun _ : Fin 1 ↦ x)
  have hreidx : Matrix.reindex e1 e1 ((TauCeti.unitsLeftMulMatrix b x :
      Matrix (Fin r) (Fin r) F).map (algebraMap F K)) =
      (weilRestrictGL b 1 A :
        Matrix (Fin (r * 1)) (Fin (r * 1)) F).map (algebraMap F K) := by
    ext p q
    obtain ⟨c', rfl⟩ := e1.surjective p
    obtain ⟨c₀, rfl⟩ := e1.surjective q
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.map_apply]
    congr 1
    rw [TauCeti.unitsLeftMulMatrix_apply]
    change b.repr ((x : E) * b c₀) c' =
      (weilRestrictGL b 1 A : Matrix (Fin (r * 1)) (Fin (r * 1)) F)
        (finProdFinEquiv (c', (0 : Fin 1))) (finProdFinEquiv (c₀, (0 : Fin 1)))
    rw [weilRestrictGL_apply]
    simp [A]
  have hcp : ((TauCeti.unitsLeftMulMatrix b x : Matrix (Fin r) (Fin r) F).map
      (algebraMap F K)).charpoly =
      ∏ j : Fin r, (X - C (frobeniusAlgHom F E K j.1 (x : E))) := by
    rw [← Matrix.charpoly_reindex e1, hreidx, charpoly_weilRestrictGL F E K b 1 A]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have h1 : (A : Matrix (Fin 1) (Fin 1) E).map (frobeniusAlgHom F E K j.1) =
        Matrix.diagonal (fun _ : Fin 1 ↦ frobeniusAlgHom F E K j.1 (x : E)) := by
      ext i k
      fin_cases i; fin_cases k
      simp [A]
    rw [h1, Matrix.charpoly_diagonal, Fin.prod_univ_one]
  rw [hcp, polyBrauerSum_prod_X_sub_C]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hu : frobeniusAlgHom F E K j.1 (x : E) =
      ((Units.map (frobeniusAlgHom F E K j.1 : E →* K) x : Kˣ) : K) := rfl
  rw [hu, liftUnitZero_units]

/-- **Frobenius-Invariant Maximal Torus Compatibility** (Quillen 1972, §2): restricting `β_r` to
the maximal torus `T_{q^r} ≅ Eˣ ↪ GL_r(𝔽_q)` (`TauCeti.unitsLeftMulMatrix b`) equals the sum of
the `r` lifted Frobenius-conjugate linear characters in `R_ℂ(Eˣ)`. -/
theorem repRingRes_unitsLeftMulMatrix_quillenBrauerLift (F E K : Type*) [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] [Field K] [Algebra F K] [Algebra E K]
    [IsScalarTower F E K] [IsAlgClosed K] {σ : Kˣ →* ℂˣ} (hσ : Function.Injective σ)
    {r : ℕ} (b : Module.Basis (Fin r) F E) :
    TauCeti.repRingRes ℂ (TauCeti.unitsLeftMulMatrix b) (quillenBrauerLift F K hσ r) =
      ∑ j : Fin r, TauCeti.SplitK0.of (FDRep.ofLinearCharacter
        (σ.comp (Units.map (frobeniusAlgHom F E K j.1 : E →* K)))) := by
  apply TauCeti.repRingCharacter_injective
  funext x
  rw [TauCeti.repRingCharacter_repRingRes_apply, repRingCharacter_quillenBrauerLift,
    definingBrauerChar_unitsLeftMulMatrix, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [TauCeti.repRingCharacter_of, FDRep.char_ofLinearCharacter]
  rfl

end FrobeniusTorus

end PaperLib.Algebra.KTheory.QuillenFiniteField

