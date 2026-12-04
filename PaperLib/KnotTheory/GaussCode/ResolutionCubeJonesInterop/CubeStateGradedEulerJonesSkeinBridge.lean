module

public import TauCeti.KnotTheory.BraidWord.PDCode
public import TauCeti.KnotTheory.Khovanov.EulerCharacteristic
public import TauCeti.KnotTheory.Khovanov.Resolution.Skein

import PaperLib.KnotTheory.FloerHomology.TrefoilKhovanov
import PaperLib.KnotTheory.Khovanov.Skein
import PaperLib.KnotTheory.PDCode.Adequate
import PaperLib.KnotTheory.PDCode.Alternating
import TauCeti.Algebra.Homology.EulerCharacteristic.Basic
import TauCeti.Algebra.Homology.EulerCharacteristic.Shift
import TauCeti.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.Algebra.Ring.NegOnePow
import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate
import TauCeti.KnotTheory.Khovanov.EnhancedState
import TauCeti.KnotTheory.Khovanov.Merge
import TauCeti.KnotTheory.Khovanov.Rank
import TauCeti.KnotTheory.Khovanov.Resolution.Cube
import TauCeti.KnotTheory.Khovanov.Resolution.EulerCharacteristic
import TauCeti.KnotTheory.Khovanov.Resolution.ResolveCrossing
import TauCeti.KnotTheory.Khovanov.Resolution.Support
import TauCeti.KnotTheory.Khovanov.Unlink
import TauCeti.KnotTheory.PDCode.Jones.Basic
import TauCeti.KnotTheory.PDCode.Kauffman
import TauCeti.KnotTheory.PDCode.Planar
import TauCeti.KnotTheory.PDCode.Reidemeister.Circle
import TauCeti.KnotTheory.PDCode.ResolvedCircle.Basic
import TauCeti.KnotTheory.PDCode.ResolvedCircle.Saddle
import TauCeti.KnotTheory.PDCode.VertexResolution
import TauCeti.KnotTheory.TemperleyLieb

/-!
# Cube-State Hamming Weight, Graded Bracket Euler Characteristic, and Jones–Skein Bridge

This module develops the decategorification bridge between the Khovanov cube of resolutions on
planar PD-codes, the unnormalized graded Euler characteristic in `ℤ[T;T⁻¹]`, the Kauffman bracket
skein relation, mirror `q ↔ q⁻¹` inversion for the Jones polynomial, and explicit low-crossing
computations on the one-crossing unknot (`PDCode.kink` / `OrientedPDCode.positiveKink`) and the
two-crossing Hopf link (`BraidWord.closure (n := 2) [(0, 1), (0, 1)]`), all proved under standard
Lean axioms.

## Main definitions

* `KnotTheory.KhovanovSkeinMirrorInterop.cubeHammingWeight`: Hamming weight `#{i | s i = false}` of
  a Kauffman smoothing state `s : Fin n → Bool`.
* `KnotTheory.KhovanovSkeinMirrorInterop.khovanovBracketEulerChar`: unnormalized graded Euler
  characteristic `⟨D⟩_q ∈ ℤ[T;T⁻¹]` of the Khovanov bracket complex `D.khovanovBracket hD R`.

## Main results

* `KnotTheory.KhovanovSkeinMirrorInterop.cubeState_hammingWeight_cohomDeg`: identifies the Hamming
  weight, cohomological degree, and quantum shift of every cube vertex `PDCode.cubeState S`,
  paired with mirror degree reversal (`stateCochainDegree_mirror_cubeState`,
  `stateQuantumShift_mirror_cubeState`).
* `KnotTheory.KhovanovSkeinMirrorInterop.gradedEulerChar_kauffmanBracket_skein`: decategorifies
  the mapping-cone skein isomorphism `PDCode.khovanovBracketMappingConeIso` into the Laurent
  polynomial skein identity `⟨D⟩_q = ⟨D₀⟩_q - q ⟨D₁⟩_q`, alongside the state-sum expansion,
  ring independence, oriented normalization shift, and Kauffman bracket specialization
  (`eval₂_khovanovBracketEulerChar_eq_kauffmanBracket`).
* `KnotTheory.KhovanovSkeinMirrorInterop.mirrorLink_jonesPoly_qInversion`: unifies `q ↔ q⁻¹`
  mirror inversion across the unnormalized bracket Euler characteristic, the normalized graded
  Khovanov Euler characteristic, and the Jones polynomial.
* `KnotTheory.KhovanovSkeinMirrorInterop.unknotCrossing_resolutionCone_compute`: complete
  resolution-cone computation on the one-crossing positive kink (both smoothings, skein bracket,
  normalized Euler characteristic, and rational cohomology ranks), followed by explicit skein and
  chirality computations on the Hopf link.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Finset HomologicalComplex LaurentPolynomial
open TauCeti

namespace KnotTheory.KhovanovSkeinMirrorInterop

universe u v

/-! ### Section 1: Cube-State Hamming Weight and Mirror Degree Reversal -/

section HammingWeight

/-- The Hamming weight of a Kauffman smoothing state `s : Fin n → Bool`, counting the number of
crossings assigned the `1`-smoothing (`false`). -/
def cubeHammingWeight {n : ℕ} (s : Fin n → Bool) : ℕ :=
  #{i : Fin n | s i = false}

/-- Defining formula for `cubeHammingWeight`. -/
theorem cubeHammingWeight_def {n : ℕ} (s : Fin n → Bool) :
    cubeHammingWeight s = #{i : Fin n | s i = false} := by
  rfl

/-- The Hamming weight of the cube vertex state `PDCode.cubeState S` is the cardinality `#S`. -/
@[simp, grind =]
theorem cubeHammingWeight_cubeState {n : ℕ} (S : Finset (Fin n)) :
    cubeHammingWeight (PDCode.cubeState S) = #S := by
  rw [cubeHammingWeight_def, PDCode.filter_cubeState_eq_false]

/-- The Hamming weight of any smoothing state on `n` crossings is at most `n`. -/
theorem cubeHammingWeight_le {n : ℕ} (s : Fin n → Bool) :
    cubeHammingWeight s ≤ n := by
  rw [cubeHammingWeight_def]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- The all-`0` smoothing (`fun _ ↦ true`) has Hamming weight `0`. -/
@[simp, grind =]
theorem cubeHammingWeight_const_true (n : ℕ) :
    cubeHammingWeight (fun _ : Fin n ↦ true) = 0 := by
  simp [cubeHammingWeight_def]

/-- The all-`1` smoothing (`fun _ ↦ false`) has Hamming weight `n`. -/
@[simp, grind =]
theorem cubeHammingWeight_const_false (n : ℕ) :
    cubeHammingWeight (fun _ : Fin n ↦ false) = n := by
  simp [cubeHammingWeight_def]

/-- Complementing every smoothing choice replaces Hamming weight `w` by `n - w`. -/
@[simp]
theorem cubeHammingWeight_not {n : ℕ} (s : Fin n → Bool) :
    cubeHammingWeight (fun i ↦ !(s i)) = n - cubeHammingWeight s := by
  let A : Finset (Fin n) := {i : Fin n | s i = false}
  let B : Finset (Fin n) := {i : Fin n | !(s i) = false}
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    simp [hi₁] at hi₂
  have hunion : A ∪ B = Finset.univ := by
    ext i
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases s i <;> simp
  have hcard : #A + #B = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hA : cubeHammingWeight s = #A := cubeHammingWeight_def s
  have hB : cubeHammingWeight (fun i ↦ !(s i)) = #B := cubeHammingWeight_def (fun i ↦ !(s i))
  omega

/-- Inserting smoothing `t` at crossing `c` increases Hamming weight by `0` if `t = true` and by
`1` if `t = false`. -/
@[simp, grind =]
theorem cubeHammingWeight_insertNth {n : ℕ} (c : Fin (n + 1)) (t : Bool) (s : Fin n → Bool) :
    cubeHammingWeight (c.insertNth t s) = cubeHammingWeight s + bif t then 0 else 1 := by
  let S : Finset (Fin n) := {i : Fin n | s i = false}
  have hs : PDCode.cubeState S = s := by
    funext i
    rw [PDCode.cubeState_apply]
    cases hsi : s i <;> simp [S, hsi]
  rw [← hs, ← PDCode.cubeState_resolveCrossingVertex, cubeHammingWeight_cubeState,
    cubeHammingWeight_cubeState, PDCode.card_resolveCrossingVertex]

/-- The Hamming weight of the resolved-crossing cube vertex `resolveCrossingVertex c t S` is
`#S + (bif t then 0 else 1)`. -/
theorem cubeHammingWeight_resolveCrossingVertex {n : ℕ} (c : Fin (n + 1)) (t : Bool)
    (S : Finset (Fin n)) :
    cubeHammingWeight (PDCode.cubeState (PDCode.resolveCrossingVertex c t S)) =
      #S + bif t then 0 else 1 := by
  rw [cubeHammingWeight_cubeState, PDCode.card_resolveCrossingVertex]

/-- Cohomological degree of a state expressed via `cubeHammingWeight`. -/
theorem stateCochainDegree_eq_cubeHammingWeight_sub {n : ℕ} (D : OrientedPDCode n)
    (s : Fin n → Bool) :
    D.stateCochainDegree s = (cubeHammingWeight s : ℤ) - D.negativeCrossingCount := by
  rw [OrientedPDCode.stateCochainDegree_def, cubeHammingWeight_def]

/-- Quantum shift of a state expressed via `cubeHammingWeight`. -/
theorem stateQuantumShift_eq_cubeHammingWeight_add {n : ℕ} (D : OrientedPDCode n)
    (s : Fin n → Bool) :
    D.stateQuantumShift s =
      (cubeHammingWeight s : ℤ) + D.positiveCrossingCount - 2 * D.negativeCrossingCount := by
  rw [OrientedPDCode.stateQuantumShift_def, cubeHammingWeight_def]

/-- Unifying identity for cube vertex states `PDCode.cubeState S`: Hamming weight equals `#S`,
normalized cohomological degree equals `#S - n₋`, and normalized quantum shift equals
`#S + n₊ - 2 n₋`. -/
theorem cubeState_hammingWeight_cohomDeg {n : ℕ} (D : OrientedPDCode n) (S : Finset (Fin n)) :
    cubeHammingWeight (PDCode.cubeState S) = #S ∧
      D.stateCochainDegree (PDCode.cubeState S) = (#S : ℤ) - D.negativeCrossingCount ∧
      D.stateQuantumShift (PDCode.cubeState S) =
        (#S : ℤ) + D.positiveCrossingCount - 2 * D.negativeCrossingCount :=
  ⟨cubeHammingWeight_cubeState S, D.stateCochainDegree_cubeState S,
    D.stateQuantumShift_cubeState S⟩

/-- Mirroring an oriented PD-code negates the cohomological degree of the complementary cube
vertex `Sᶜ`. -/
theorem stateCochainDegree_mirror_cubeState {n : ℕ} (D : OrientedPDCode n) (S : Finset (Fin n)) :
    D.mirror.stateCochainDegree (PDCode.cubeState Sᶜ) =
      -D.stateCochainDegree (PDCode.cubeState S) := by
  rw [OrientedPDCode.stateCochainDegree_cubeState, OrientedPDCode.stateCochainDegree_cubeState,
    OrientedPDCode.negativeCrossingCount_mirror, Finset.card_compl, Fintype.card_fin]
  have hle : #S ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ S
  have hsum := D.positiveCrossingCount_add_negativeCrossingCount
  omega

/-- Mirroring an oriented PD-code negates the quantum shift of the complementary cube vertex
`Sᶜ`. -/
theorem stateQuantumShift_mirror_cubeState {n : ℕ} (D : OrientedPDCode n) (S : Finset (Fin n)) :
    D.mirror.stateQuantumShift (PDCode.cubeState Sᶜ) =
      -D.stateQuantumShift (PDCode.cubeState S) := by
  rw [OrientedPDCode.stateQuantumShift_cubeState, OrientedPDCode.stateQuantumShift_cubeState,
    OrientedPDCode.positiveCrossingCount_mirror, OrientedPDCode.negativeCrossingCount_mirror,
    Finset.card_compl, Fintype.card_fin]
  have hle : #S ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ S
  have hsum := D.positiveCrossingCount_add_negativeCrossingCount
  omega

end HammingWeight

/-! ### Section 2: Unnormalized Bracket Euler Characteristic and Skein Decategorification -/

section BracketEulerChar

/-- Only finitely many quantum components of the unnormalized Khovanov bracket complex have nonzero
homology Euler characteristic. -/
theorem finite_support_homologyEulerChar_khovanovBracket {n : ℕ} (D : PDCode n)
    (hD : D.IsPlanar) (R : Type u) [CommRing R] :
    (Function.support fun j ↦ (D.khovanovBracket hD R j).homologyEulerChar).Finite := by
  by_cases hR : Nontrivial R
  · refine (D.finite_quantumSupport_khovanovBracket hD R).subset fun j hj hK ↦ hj ?_
    exact finsum_eq_zero_of_forall_eq_zero fun i ↦ by
      rw [ModuleCat.finrank_eq_zero_of_isZero
        (ExactAt.of_isZero ((eval _ _ i).map_isZero hK)).isZero_homology,
        Nat.cast_zero, mul_zero]
  · rw [not_nontrivial_iff_subsingleton] at hR
    have hzero : (fun j ↦ (D.khovanovBracket hD R j).homologyEulerChar) = 0 := by
      funext j
      have hconst : ∀ i : ℤ,
          Module.finrank R ((D.khovanovBracket hD R j).homology i) =
            Module.finrank R ((D.khovanovBracket hD R j).homology 0) := fun i ↦ by
        have : Subsingleton ((D.khovanovBracket hD R j).homology i) := Module.subsingleton R _
        have : Subsingleton ((D.khovanovBracket hD R j).homology 0) := Module.subsingleton R _
        exact (LinearEquiv.ofSubsingleton _ _).finrank_eq
      by_cases hc : Module.finrank R ((D.khovanovBracket hD R j).homology 0) = 0
      · exact finsum_eq_zero_of_forall_eq_zero fun i ↦ by
          rw [hconst i, hc, Nat.cast_zero, mul_zero]
      · apply finsum_of_infinite_support
        have hsupp : Function.support (fun i : ℤ ↦
            (((ComplexShape.up ℤ).χ i : ℤ) *
              Module.finrank R ((D.khovanovBracket hD R j).homology i))) = Set.univ := by
          ext i
          simp only [Function.mem_support, Set.mem_univ, iff_true, hconst i]
          exact mul_ne_zero (Units.ne_zero _) (Nat.cast_ne_zero.mpr hc)
        rw [hsupp]
        exact Set.infinite_univ
    rw [hzero, Function.support_zero]
    exact Set.finite_empty

/-- **The unnormalized graded Khovanov bracket Euler characteristic** `⟨D⟩_q ∈ ℤ[T;T⁻¹]` of a
planar PD-code `D`, whose `T^j`-coefficient is the homology Euler characteristic of the quantum
component `D.khovanovBracket hD R j`. -/
def khovanovBracketEulerChar {n : ℕ} (D : PDCode n) (hD : D.IsPlanar)
    (R : Type u) [CommRing R] : ℤ[T;T⁻¹] :=
  AddMonoidAlgebra.ofCoeff <| Finsupp.ofSupportFinite
    (fun j ↦ (D.khovanovBracket hD R j).homologyEulerChar)
    (finite_support_homologyEulerChar_khovanovBracket D hD R)

/-- The `T^j`-coefficient of `khovanovBracketEulerChar D hD R` is the homology Euler characteristic
of the quantum degree-`j` bracket complex `D.khovanovBracket hD R j`. -/
@[simp]
theorem coeff_khovanovBracketEulerChar {n : ℕ} (D : PDCode n) (hD : D.IsPlanar)
    (R : Type u) [CommRing R] (j : ℤ) :
    (khovanovBracketEulerChar D hD R).coeff j = (D.khovanovBracket hD R j).homologyEulerChar := by
  rw [khovanovBracketEulerChar, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.ofSupportFinite_coe]

/-- State-sum expansion of the unnormalized graded Khovanov bracket Euler characteristic over any
nontrivial Noetherian commutative ring with the rank-nullity property. -/
theorem khovanovBracketEulerChar_eq_stateSum {n : ℕ} (D : PDCode n) (hD : D.IsPlanar)
    (R : Type u) [CommRing R] [Nontrivial R] [IsNoetherianRing R] [HasRankNullity.{u} R] :
    khovanovBracketEulerChar D hD R =
      ∑ S : Finset (Fin n), ((#S : ℤ).negOnePow : ℤ) • T (#S : ℤ) *
        (T 1 + T (-1)) ^ D.stateLoopCount (PDCode.cubeState S) := by
  refine AddMonoidAlgebra.coeff_injective <| Finsupp.ext fun j ↦ ?_
  rw [coeff_khovanovBracketEulerChar, PDCode.homologyEulerChar_khovanovBracket,
    AddMonoidAlgebra.coeff_sum]
  change _ = (Finsupp.applyAddHom j) (∑ S : Finset (Fin n), _)
  rw [map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  change _ = (((#S : ℤ).negOnePow : ℤ) • T (#S : ℤ) *
    (T 1 + T (-1)) ^ D.stateLoopCount (PDCode.cubeState S)).coeff j
  rw [smul_mul_assoc, AddMonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, coeff_T_mul,
    ← PDCode.card_resolvedCircle,
    Khovanov.coeff_pow_eq_finrank_circleQuantumGrading_piece R, smul_eq_mul]

/-- A crossingless planar PD-code with `c` circles has bracket Euler characteristic
`(T + T⁻¹)^c`. -/
theorem khovanovBracketEulerChar_eq_pow_of_zero (D : PDCode 0) (hD : D.IsPlanar)
    (R : Type u) [CommRing R] [Nontrivial R] [IsNoetherianRing R] [HasRankNullity.{u} R] :
    khovanovBracketEulerChar D hD R = (T 1 + T (-1)) ^ D.crossinglessComponentCount := by
  rw [khovanovBracketEulerChar_eq_stateSum]
  have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
    ext S
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Finset.eq_empty_of_isEmpty S
  rw [huniv, Finset.sum_singleton, Finset.card_empty, Nat.cast_zero, Int.negOnePow_zero,
    Units.val_one, one_zsmul, T_zero, one_mul, PDCode.stateLoopCount_eq_crossinglessComponentCount]

/-- Over nontrivial Noetherian rings with the rank-nullity property, `khovanovBracketEulerChar` is
independent of the coefficient ring. -/
theorem khovanovBracketEulerChar_independent_of_ring {n : ℕ} (D : PDCode n) (hD : D.IsPlanar)
    (R : Type u) [CommRing R] [Nontrivial R] [IsNoetherianRing R] [HasRankNullity.{u} R]
    (S : Type v) [CommRing S] [Nontrivial S] [IsNoetherianRing S] [HasRankNullity.{v} S] :
    khovanovBracketEulerChar D hD R = khovanovBracketEulerChar D hD S := by
  rw [khovanovBracketEulerChar_eq_stateSum D hD R, khovanovBracketEulerChar_eq_stateSum D hD S]

/-- Chain-level Euler characteristic of the mapping cone of a morphism between bounded finite-free
cochain complexes of `R`-modules: `χ(Cone(φ)) = χ(L) - χ(K)`. -/
private theorem eulerChar_mappingCone_bounded {R : Type u} [CommRing R] [StrongRankCondition R]
    {K L : CochainComplex (ModuleCat.{u} R) ℤ} {a b : ℤ}
    (hKge : K.IsStrictlyGE a) (hKle : K.IsStrictlyLE b)
    (hLge : L.IsStrictlyGE a) (hLle : L.IsStrictlyLE b)
    (hKfree : ∀ p, Module.Free R (K.X p)) (hKfin : ∀ p, Module.Finite R (K.X p))
    (hLfree : ∀ p, Module.Free R (L.X p)) (hLfin : ∀ p, Module.Finite R (L.X p))
    (φ : K ⟶ L) :
    (CochainComplex.mappingCone φ).eulerChar = L.eulerChar - K.eulerChar := by
  have hXiso : ∀ p : ℤ, (CochainComplex.mappingCone φ).X p ≅ K.X (p + 1) ⊞ L.X p := fun p ↦
    HomologicalComplex.homotopyCofiber.XIsoBiprod φ p (p + 1) rfl
  have hfin : ∀ p : ℤ,
      Module.finrank R ((CochainComplex.mappingCone φ).X p) =
        Module.finrank R (K.X (p + 1)) + Module.finrank R (L.X p) := fun p ↦ by
    rw [(hXiso p).toLinearEquiv.finrank_eq]
    have hprod : (K.X (p + 1) ⊞ L.X p : ModuleCat.{u} R) ≃ₗ[R] (K.X (p + 1) × L.X p) :=
      (ModuleCat.biprodIsoProd (K.X (p + 1)) (L.X p)).toLinearEquiv
    rw [hprod.finrank_eq, Module.finrank_prod]
  have hsuppK : GradedObject.finrankSupport K.X ⊆ (Finset.Icc a b : Set ℤ) := by
    rw [GradedObject.finrankSupport_subset_iff]
    intro p hp
    simp only [Finset.coe_Icc, Set.mem_Icc, not_and_or, not_le] at hp
    rcases hp with hlt | hgt
    · exact ModuleCat.finrank_eq_zero_of_isZero (K.isZero_of_isStrictlyGE a p hlt)
    · exact ModuleCat.finrank_eq_zero_of_isZero (K.isZero_of_isStrictlyLE b p hgt)
  have hsuppL : GradedObject.finrankSupport L.X ⊆ (Finset.Icc a b : Set ℤ) := by
    rw [GradedObject.finrankSupport_subset_iff]
    intro p hp
    simp only [Finset.coe_Icc, Set.mem_Icc, not_and_or, not_le] at hp
    rcases hp with hlt | hgt
    · exact ModuleCat.finrank_eq_zero_of_isZero (L.isZero_of_isStrictlyGE a p hlt)
    · exact ModuleCat.finrank_eq_zero_of_isZero (L.isZero_of_isStrictlyLE b p hgt)
  have hsuppC : GradedObject.finrankSupport (CochainComplex.mappingCone φ).X ⊆
      (Finset.Icc (a - 1) b : Set ℤ) := by
    rw [GradedObject.finrankSupport_subset_iff]
    intro p hp
    rw [hfin p]
    simp only [Finset.coe_Icc, Set.mem_Icc, not_and_or, not_le] at hp
    have hK0 : Module.finrank R (K.X (p + 1)) = 0 := by
      rcases hp with hlt | hgt
      · exact ModuleCat.finrank_eq_zero_of_isZero (K.isZero_of_isStrictlyGE a (p + 1) (by omega))
      · exact ModuleCat.finrank_eq_zero_of_isZero (K.isZero_of_isStrictlyLE b (p + 1) (by omega))
    have hL0 : Module.finrank R (L.X p) = 0 := by
      rcases hp with hlt | hgt
      · exact ModuleCat.finrank_eq_zero_of_isZero (L.isZero_of_isStrictlyGE a p (by omega))
      · exact ModuleCat.finrank_eq_zero_of_isZero (L.isZero_of_isStrictlyLE b p hgt)
    omega
  rw [HomologicalComplex.eulerChar_eq_sum_finSet_of_finrankSupport_subset _ _ hsuppC,
    HomologicalComplex.eulerChar_eq_sum_finSet_of_finrankSupport_subset _ _ hsuppL,
    HomologicalComplex.eulerChar_eq_sum_finSet_of_finrankSupport_subset _ _ hsuppK]
  simp only [ComplexShape.eulerCharSignsUpInt_χ, hfin, Nat.cast_add, mul_add,
    Finset.sum_add_distrib]
  have hsumL :
      ∑ p ∈ Finset.Icc (a - 1) b, (p.negOnePow : ℤ) * Module.finrank R (L.X p) =
        ∑ p ∈ Finset.Icc a b, (p.negOnePow : ℤ) * Module.finrank R (L.X p) := by
    refine (Finset.sum_subset (Finset.Icc_subset_Icc_left (by omega)) fun p hp hp' ↦ ?_).symm
    have hlt : p < a := by
      simp only [Finset.mem_Icc] at hp hp'
      omega
    rw [ModuleCat.finrank_eq_zero_of_isZero (L.isZero_of_isStrictlyGE a p hlt),
      Nat.cast_zero, mul_zero]
  have hsumK :
      ∑ p ∈ Finset.Icc (a - 1) b, (p.negOnePow : ℤ) * Module.finrank R (K.X (p + 1)) =
        -(∑ q ∈ Finset.Icc a b, (q.negOnePow : ℤ) * Module.finrank R (K.X q)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij_ne_zero (fun p _ _ ↦ p + 1) ?_ ?_ ?_ ?_
    · intro p hp hne
      simp only [Finset.mem_Icc] at hp ⊢
      constructor
      · omega
      · by_contra hgt
        apply hne
        rw [ModuleCat.finrank_eq_zero_of_isZero (K.isZero_of_isStrictlyLE b (p + 1) (by omega)),
          Nat.cast_zero, mul_zero]
    · intro p₁ _ _ p₂ _ _ h; omega
    · intro q hq hne
      refine ⟨q - 1, ?_, ?_, by omega⟩
      · simp only [Finset.mem_Icc] at hq ⊢; omega
      · intro h0
        apply hne
        have hq' : q - 1 + 1 = q := by omega
        rw [hq'] at h0
        have hneg : ((q - 1 : ℤ).negOnePow : ℤ) = -(q.negOnePow : ℤ) := by
          rw [Int.negOnePow_sub, Int.negOnePow_one]; simp
        rw [hneg] at h0
        linarith
    · intro p _ _
      have hneg : ((p + 1 : ℤ).negOnePow : ℤ) = -(p.negOnePow : ℤ) := by
        rw [Int.negOnePow_add, Int.negOnePow_one]; simp
      rw [hneg]; ring
  rw [hsumL, hsumK]
  ring

/-- Degreewise decategorification of `PDCode.khovanovBracketMappingConeIso`: at every quantum
degree `j`, the homology Euler characteristic of `D.khovanovBracket hD R j` satisfies
`χ(⟦D⟧ʲ) = χ(⟦D₀⟧ʲ) - χ(⟦D₁⟧ʲ⁻¹)`. -/
theorem homologyEulerChar_khovanovBracket_skein {n : ℕ} (D : PDCode (n + 1))
    (c : Fin (n + 1)) (hD : D.IsPlanar) (R : Type u)
    [CommRing R] [Nontrivial R] [IsNoetherianRing R] [HasRankNullity.{u} R] (j : ℤ) :
    (D.khovanovBracket hD R j).homologyEulerChar =
      ((D.resolveCrossing c true).khovanovBracket
          (hD.resolveCrossing _ c true) R j).homologyEulerChar -
      ((D.resolveCrossing c false).khovanovBracket
          (hD.resolveCrossing _ c false) R (j - 1)).homologyEulerChar := by
  have hCone := HomologicalComplex.eulerChar_eq_of_iso (D.khovanovBracketMappingConeIso c hD R j)
  rw [CochainComplex.eulerChar_shift] at hCone
  have hK_le :
      ((D.resolveCrossing c true).resolutionCube
        (hD.resolveCrossing _ c true) R j).cubeComplex.IsStrictlyLE (n : ℤ) := by
    rw [← PDCode.khovanovBracket_apply]
    infer_instance
  have hL_le :
      ((D.resolveCrossing c false).resolutionCube
        (hD.resolveCrossing _ c false) R (j - 1)).cubeComplex.IsStrictlyLE (n : ℤ) := by
    rw [← PDCode.khovanovBracket_apply]
    infer_instance
  have hCone' := eulerChar_mappingCone_bounded (a := (0 : ℤ)) (b := (n : ℤ))
    inferInstance hK_le inferInstance hL_le
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
    (NatTrans.cubeComplexMap (D.resolveCrossingSaddle c hD R j))
  rw [hCone'] at hCone
  have hD_ep : (D.khovanovBracket hD R j).eulerChar =
      (D.khovanovBracket hD R j).homologyEulerChar :=
    CochainComplex.eulerChar_eq_homologyEulerChar (D.khovanovBracket hD R j)
      (fun _ ↦ inferInstance) 0 ((n + 1 : ℕ) : ℤ)
  have h0_ep :
      ((D.resolveCrossing c true).khovanovBracket (hD.resolveCrossing _ c true) R j).eulerChar =
        ((D.resolveCrossing c true).khovanovBracket
          (hD.resolveCrossing _ c true) R j).homologyEulerChar :=
    CochainComplex.eulerChar_eq_homologyEulerChar _ (fun _ ↦ inferInstance) 0 n
  have h1_ep :
      ((D.resolveCrossing c false).khovanovBracket
          (hD.resolveCrossing _ c false) R (j - 1)).eulerChar =
        ((D.resolveCrossing c false).khovanovBracket
          (hD.resolveCrossing _ c false) R (j - 1)).homologyEulerChar :=
    CochainComplex.eulerChar_eq_homologyEulerChar _ (fun _ ↦ inferInstance) 0 n
  rw [← PDCode.khovanovBracket_apply, ← PDCode.khovanovBracket_apply] at hCone
  rw [hD_ep, h0_ep, h1_ep, Int.negOnePow_one] at hCone
  simp only [Units.val_neg, Units.val_one, neg_mul, one_mul] at hCone
  linarith

/-- **Graded Euler characteristic Kauffman bracket skein relation**: decategorifying the mapping
cone `PDCode.khovanovBracketMappingConeIso` yields `⟨D⟩_q = ⟨D₀⟩_q - q ⟨D₁⟩_q` in `ℤ[T;T⁻¹]`. -/
theorem gradedEulerChar_kauffmanBracket_skein {n : ℕ} (D : PDCode (n + 1))
    (c : Fin (n + 1)) (hD : D.IsPlanar) (R : Type u)
    [CommRing R] [Nontrivial R] [IsNoetherianRing R] [HasRankNullity.{u} R] :
    khovanovBracketEulerChar D hD R =
      khovanovBracketEulerChar (D.resolveCrossing c true) (hD.resolveCrossing _ c true) R -
        T 1 * khovanovBracketEulerChar (D.resolveCrossing c false)
          (hD.resolveCrossing _ c false) R := by
  refine AddMonoidAlgebra.coeff_injective <| Finsupp.ext fun j ↦ ?_
  rw [coeff_khovanovBracketEulerChar, homologyEulerChar_khovanovBracket_skein D c hD R j,
    AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply,
    coeff_khovanovBracketEulerChar, coeff_T_mul, coeff_khovanovBracketEulerChar]

/-- Normalization shift relating the oriented graded Khovanov Euler characteristic
`D.khovanovEulerChar hD R` to the unnormalized bracket Euler characteristic
`khovanovBracketEulerChar D.toPDCode hD R`. -/
theorem khovanovEulerChar_eq_shift_mul_khovanovBracketEulerChar {n : ℕ}
    (D : OrientedPDCode n) (hD : D.toPDCode.IsPlanar) (R : Type u)
    [CommRing R] [Nontrivial R] :
    D.khovanovEulerChar hD R =
      ((D.negativeCrossingCount : ℤ).negOnePow : ℤ) •
        T ((D.positiveCrossingCount : ℤ) - 2 * D.negativeCrossingCount) *
        khovanovBracketEulerChar D.toPDCode hD R := by
  refine AddMonoidAlgebra.coeff_injective <| Finsupp.ext fun j ↦ ?_
  rw [OrientedPDCode.coeff_khovanovEulerChar,
    OrientedPDCode.homologyEulerChar_khovanovComplex_eq_negOnePow_mul,
    smul_mul_assoc, AddMonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, coeff_T_mul,
    coeff_khovanovBracketEulerChar, smul_eq_mul]
  have hj : j - D.positiveCrossingCount + 2 * D.negativeCrossingCount =
      j - (D.positiveCrossingCount - 2 * D.negativeCrossingCount) := by ring
  rw [hj]

/-- **Kauffman bracket specialization of the graded Khovanov bracket Euler characteristic**: for any
commutative ring `A`, unit `a : Aˣ`, and nonempty planar PD-code `D : PDCode n`, substituting
`q = -a⁻²` into `⟨D⟩_q` and multiplying by `aⁿ` recovers `δ(a) · ⟨D⟩(a)`. -/
theorem eval₂_khovanovBracketEulerChar_eq_kauffmanBracket {n : ℕ} (D : PDCode n)
    (hD : D.IsPlanar) (hpos : 0 < D.componentCount)
    (R : Type u) [CommRing R] [Nontrivial R] [IsNoetherianRing R] [HasRankNullity.{u} R]
    {A : Type v} [CommRing A] (a : Aˣ) :
    (a : A) ^ n * eval₂ (Int.castRingHom A) (-(a⁻¹ ^ 2)) (khovanovBracketEulerChar D hD R) =
      TemperleyLieb.jonesDelta a * D.kauffmanBracket a := by
  rw [khovanovBracketEulerChar_eq_stateSum D hD R, map_sum, Finset.mul_sum,
    PDCode.kauffmanBracket_def, Finset.mul_sum]
  refine Fintype.sum_bijective _ PDCode.cubeState_bijective _ _ fun S ↦ ?_
  have hloop :
      eval₂ (Int.castRingHom A) (-(a⁻¹ ^ 2)) (T 1 + T (-1)) = TemperleyLieb.jonesDelta a := by
    rw [map_add, eval₂_T, eval₂_T, zpow_one, zpow_neg_one, TemperleyLieb.jonesDelta_eq_add_inv]
  have hweight :
      (a : A) ^ n * (((#S : ℤ).negOnePow : ℤ) •
        eval₂ (Int.castRingHom A) (-(a⁻¹ ^ 2)) (T (#S : ℤ))) =
        (PDCode.stateWeight (PDCode.cubeState S) a : A) := by
    rw [eval₂_T, zpow_natCast, Units.val_pow_eq_pow_val, zsmul_eq_mul]
    have hneg : (((#S : ℤ).negOnePow : ℤ) : A) = (-1 : A) ^ #S := by
      simp
    have hpow : (-1 : A) ^ #S * ((-(a⁻¹ ^ 2) : Aˣ) : A) ^ #S = ((a⁻¹ : Aˣ) : A) ^ (2 * #S) := by
      rw [← mul_pow]
      have hbase : (-1 : A) * ((-(a⁻¹ ^ 2) : Aˣ) : A) = ((a⁻¹ : Aˣ) : A) ^ 2 := by
        simp
      rw [hbase, ← pow_mul]
    have hle : #S ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ S
    have hcancel : (a : A) ^ n * ((a⁻¹ : Aˣ) : A) ^ (2 * #S) =
        (a : A) ^ (n - #S) * ((a⁻¹ : Aˣ) : A) ^ #S := by
      have ha_split : (a : A) ^ n = (a : A) ^ (n - #S) * (a : A) ^ #S := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      have h2_split : ((a⁻¹ : Aˣ) : A) ^ (2 * #S) =
          ((a⁻¹ : Aˣ) : A) ^ #S * ((a⁻¹ : Aˣ) : A) ^ #S := by
        rw [← pow_add, two_mul]
      calc (a : A) ^ n * ((a⁻¹ : Aˣ) : A) ^ (2 * #S)
          = (a : A) ^ (n - #S) * ((a : A) * ((a⁻¹ : Aˣ) : A)) ^ #S * ((a⁻¹ : Aˣ) : A) ^ #S := by
            rw [ha_split, h2_split, mul_pow]; ring
        _ = (a : A) ^ (n - #S) * ((a⁻¹ : Aˣ) : A) ^ #S := by
            simp
    have hsw : (PDCode.stateWeight (PDCode.cubeState S) a : A) =
        (a : A) ^ (n - #S) * ((a⁻¹ : Aˣ) : A) ^ #S := by
      rw [PDCode.stateWeight_def, ← Units.coeHom_apply, map_prod]
      simp only [Units.coeHom_apply]
      have hsplit := Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun i ↦ i ∉ S) (f := fun i ↦ ((bif PDCode.cubeState S i then a else a⁻¹ : Aˣ) : A))
      rw [← hsplit]
      have h1 : ∏ i ∈ Finset.univ.filter (fun i ↦ i ∉ S),
          ((bif PDCode.cubeState S i then a else a⁻¹ : Aˣ) : A) = (a : A) ^ (n - #S) := by
        have hconst : ∀ i ∈ Finset.univ.filter (fun i ↦ i ∉ S),
            ((bif PDCode.cubeState S i then a else a⁻¹ : Aˣ) : A) = (a : A) := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          rw [PDCode.cubeState_apply, decide_eq_true hi]
          rfl
        rw [Finset.prod_congr rfl hconst, Finset.prod_const]
        have hcard : #(Finset.univ.filter (fun i ↦ i ∉ S)) = n - #S := by
          have : Finset.univ.filter (fun i ↦ i ∉ S) = Sᶜ := by
            ext i; simp
          rw [this, Finset.card_compl, Fintype.card_fin]
        rw [hcard]
      have h2 : ∏ i ∈ Finset.univ.filter (fun i ↦ ¬ i ∉ S),
          ((bif PDCode.cubeState S i then a else a⁻¹ : Aˣ) : A) = ((a⁻¹ : Aˣ) : A) ^ #S := by
        have hconst : ∀ i ∈ Finset.univ.filter (fun i ↦ ¬ i ∉ S),
            ((bif PDCode.cubeState S i then a else a⁻¹ : Aˣ) : A) = ((a⁻¹ : Aˣ) : A) := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
          rw [PDCode.cubeState_apply, decide_eq_false (not_not.mpr hi)]
          rfl
        rw [Finset.prod_congr rfl hconst, Finset.prod_const]
        have hcard : #(Finset.univ.filter (fun i ↦ ¬ i ∉ S)) = #S := by
          have : Finset.univ.filter (fun i ↦ ¬ i ∉ S) = S := by
            ext i; simp
          rw [this]
        rw [hcard]
      rw [h1, h2]
    rw [hneg, hsw, ← hcancel, ← hpow]
  have hge : 1 ≤ D.stateLoopCount (PDCode.cubeState S) :=
    D.one_le_stateLoopCount_of_componentCount_pos hpos (PDCode.cubeState S)
  have hpow_loop :
      TemperleyLieb.jonesDelta a ^ D.stateLoopCount (PDCode.cubeState S) =
        TemperleyLieb.jonesDelta a *
          TemperleyLieb.jonesDelta a ^ (D.stateLoopCount (PDCode.cubeState S) - 1) := by
    conv_lhs => rw [show D.stateLoopCount (PDCode.cubeState S) =
      (D.stateLoopCount (PDCode.cubeState S) - 1) + 1 by omega, pow_succ']
  rw [map_mul, map_zsmul, map_pow, hloop, hpow_loop, ← mul_assoc, hweight]
  ring

end BracketEulerChar

/-! ### Section 3: Mirror Inversion and Jones `q ↔ q⁻¹` Bridge -/

section MirrorInversion

/-- Coefficientwise action of `LaurentPolynomial.invert`: `(invert p).coeff j = p.coeff (-j)`. -/
private theorem coeff_invert_eq (p : ℤ[T;T⁻¹]) (j : ℤ) :
    (invert p).coeff j = p.coeff (-j) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
      Finsupp.coe_add, Finsupp.coe_add, Pi.add_apply, Pi.add_apply, hp, hq]
  | C_mul_T k a =>
    rw [map_mul, invert_C, invert_T, coeff_C_mul, coeff_C_mul]
    simp only [T, AddMonoidAlgebra.coeff_single]
    by_cases h : -k = j
    · have h' : k = -j := by omega
      simp [h']
    · have h' : k ≠ -j := by omega
      simp [h, h']

/-- Mirroring a planar PD-code `D` with `n` crossings inverts `q ↦ q⁻¹` in the unnormalized
bracket Euler characteristic up to the factor `(-q)^n`. -/
theorem khovanovBracketEulerChar_mirror {n : ℕ} (D : PDCode n) (hD : D.IsPlanar)
    (hDm : D.mirror.IsPlanar) (R : Type u)
    [CommRing R] [Nontrivial R] [IsNoetherianRing R] [HasRankNullity.{u} R] :
    khovanovBracketEulerChar D.mirror hDm R =
      ((n : ℤ).negOnePow : ℤ) • T (n : ℤ) * invert (khovanovBracketEulerChar D hD R) := by
  rw [khovanovBracketEulerChar_eq_stateSum D.mirror hDm R,
    khovanovBracketEulerChar_eq_stateSum D hD R, map_sum, Finset.mul_sum]
  refine (Fintype.sum_bijective (compl : Finset (Fin n) → Finset (Fin n))
    (Function.Involutive.bijective compl_compl) _ _ fun S ↦ ?_).symm
  have hloop_inv : invert (T 1 + T (-1) : ℤ[T;T⁻¹]) = T 1 + T (-1) := by
    simp [add_comm]
  have hloop_mir :
      D.mirror.stateLoopCount (PDCode.cubeState Sᶜ) = D.stateLoopCount (PDCode.cubeState S) := by
    rw [PDCode.stateLoopCount_mirror]
    congr 1
    funext i
    rw [PDCode.cubeState_compl, Bool.not_not]
  have hle : #S ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ S
  have hcard : (#Sᶜ : ℤ) = (n : ℤ) - #S := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  rw [hloop_mir, hcard, map_mul, map_zsmul, invert_T, map_pow, hloop_inv,
    Int.negOnePow_sub, Units.val_mul]
  have hT : (T (n : ℤ) : ℤ[T;T⁻¹]) * T (-(#S : ℤ)) = T ((n : ℤ) - #S) := by
    rw [← T_add, sub_eq_add_neg]
  simp only [zsmul_eq_mul, Int.cast_mul]
  calc
    (((n : ℤ).negOnePow : ℤ) : ℤ[T;T⁻¹]) * T (n : ℤ) *
        ((((#S : ℤ).negOnePow : ℤ) : ℤ[T;T⁻¹]) * T (-(#S : ℤ)) *
          (T 1 + T (-1)) ^ D.stateLoopCount (PDCode.cubeState S))
      = (((n : ℤ).negOnePow : ℤ) : ℤ[T;T⁻¹]) * (((#S : ℤ).negOnePow : ℤ) : ℤ[T;T⁻¹]) *
          (T (n : ℤ) * T (-(#S : ℤ))) *
          (T 1 + T (-1)) ^ D.stateLoopCount (PDCode.cubeState S) := by ring
    _ = (((n : ℤ).negOnePow : ℤ) : ℤ[T;T⁻¹]) * (((#S : ℤ).negOnePow : ℤ) : ℤ[T;T⁻¹]) *
          T ((n : ℤ) - #S) * (T 1 + T (-1)) ^ D.stateLoopCount (PDCode.cubeState S) := by
      rw [hT]

/-- Coefficientwise mirror `q ↔ q⁻¹` inversion for the normalized graded Khovanov Euler
characteristic. -/
theorem coeff_khovanovEulerChar_mirror {n : ℕ} (D : OrientedPDCode n)
    (hD : D.toPDCode.IsPlanar) (hDm : D.mirror.toPDCode.IsPlanar) (R : Type u)
    [CommRing R] [Nontrivial R] [IsNoetherianRing R] [HasRankNullity.{u} R] (j : ℤ) :
    (D.mirror.khovanovEulerChar hDm R).coeff j = (D.khovanovEulerChar hD R).coeff (-j) := by
  rw [OrientedPDCode.khovanovEulerChar_mirror D hD hDm R]
  exact coeff_invert_eq (D.khovanovEulerChar hD R) j

/-- **Unified mirror `q ↔ q⁻¹` inversion theorem**: reflection simultaneously inverts `q ↦ q⁻¹` in
the graded Khovanov Euler characteristic, inverts `t ↦ t⁻¹` in the Jones polynomial, and commutes
with Khovanov's specialization `χ_q Kh(D.mirror; R) = (q + q⁻¹) J(D)⁻¹|_{t^(1/2) = -q}`. -/
theorem mirrorLink_jonesPoly_qInversion {n : ℕ} (D : OrientedPDCode n)
    (hD : D.toPDCode.IsPlanar) (hDm : D.mirror.toPDCode.IsPlanar) (R : Type u)
    [CommRing R] [Nontrivial R] [IsNoetherianRing R] [HasRankNullity.{u} R] :
    D.mirror.khovanovEulerChar hDm R = invert (D.khovanovEulerChar hD R) ∧
      D.mirror.jonesPolynomial = invert D.jonesPolynomial ∧
      (0 < D.toPDCode.componentCount →
        D.mirror.khovanovEulerChar hDm R =
          (T 1 + T (-1)) *
            eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (-genericUnit ℤ) (invert D.jonesPolynomial)) := by
  refine ⟨OrientedPDCode.khovanovEulerChar_mirror D hD hDm R,
    OrientedPDCode.jonesPolynomial_mirror D, fun hpos ↦ ?_⟩
  have hpos' : 0 < D.mirror.toPDCode.componentCount := by
    simpa only [OrientedPDCode.mirror_toPDCode, PDCode.componentCount_mirror] using hpos
  rw [OrientedPDCode.khovanovEulerChar_eq_mul_eval₂_jonesPolynomial D.mirror hDm R hpos',
    OrientedPDCode.jonesPolynomial_mirror]

end MirrorInversion

/-! ### Section 4: Low-Crossing Computations (Unknot, Positive Kink, and Hopf Link) -/

section ConcreteComputations

/-- The zero-crossing unknot has bracket Euler characteristic `T + T⁻¹`. -/
theorem khovanovBracketEulerChar_unknot (o : Bool)
    (hU : (OrientedPDCode.unknot o).toPDCode.IsPlanar) (R : Type u)
    [CommRing R] [Nontrivial R] [IsNoetherianRing R] [HasRankNullity.{u} R] :
    khovanovBracketEulerChar (OrientedPDCode.unknot o).toPDCode hU R = T 1 + T (-1) := by
  rw [khovanovBracketEulerChar_eq_pow_of_zero,
    ← (OrientedPDCode.unknot o).card_crossinglessComponents,
    OrientedPDCode.crossinglessComponents_unknot, Multiset.card_singleton, pow_one]

/-- The one-crossing kink `PDCode.kink` has bracket Euler characteristic `1 + T⁻²`, computed
directly via the skein relation at crossing `0`. -/
theorem khovanovBracketEulerChar_kink (R : Type u)
    [CommRing R] [Nontrivial R] [IsNoetherianRing R] [HasRankNullity.{u} R] :
    khovanovBracketEulerChar PDCode.kink PDCode.isPlanar_kink R = 1 + T (-2) := by
  rw [gradedEulerChar_kauffmanBracket_skein PDCode.kink 0 PDCode.isPlanar_kink R,
    khovanovBracketEulerChar_eq_pow_of_zero, khovanovBracketEulerChar_eq_pow_of_zero,
    PDCode.crossinglessComponentCount_resolveCrossing_kink_true,
    PDCode.crossinglessComponentCount_resolveCrossing_kink_false]
  simp only [sq, pow_one, add_mul, mul_add, ← T_add]
  norm_num

/-- The mirror of the one-crossing kink has bracket Euler characteristic `-(T + T³)`. -/
theorem khovanovBracketEulerChar_kink_mirror (R : Type u)
    [CommRing R] [Nontrivial R] [IsNoetherianRing R] [HasRankNullity.{u} R] :
    khovanovBracketEulerChar PDCode.kink.mirror
      ((PDCode.isPlanar_mirror PDCode.kink).mpr PDCode.isPlanar_kink) R = -(T 1 + T 3) := by
  rw [khovanovBracketEulerChar_mirror PDCode.kink PDCode.isPlanar_kink _ R,
    khovanovBracketEulerChar_kink R, map_add, map_one, invert_T]
  simp only [Nat.cast_one, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_smul, one_zsmul,
    neg_mul, mul_add, mul_one, ← T_add]
  norm_num
  ring

/-- The oriented positive one-crossing kink has normalized graded Khovanov Euler characteristic
`T + T⁻¹`. -/
theorem khovanovEulerChar_positiveKink (hK : OrientedPDCode.positiveKink.toPDCode.IsPlanar)
    (R : Type u) [CommRing R] [Nontrivial R] [IsNoetherianRing R] [HasRankNullity.{u} R] :
    OrientedPDCode.positiveKink.khovanovEulerChar hK R = T 1 + T (-1) := by
  have hp : OrientedPDCode.positiveKink.positiveCrossingCount = 1 := by
    rw [OrientedPDCode.positiveCrossingCount_def]
    simp [OrientedPDCode.crossingSign_positiveKink]
  have hn : OrientedPDCode.positiveKink.negativeCrossingCount = 0 := by
    have := OrientedPDCode.positiveKink.positiveCrossingCount_add_negativeCrossingCount
    omega
  rw [khovanovEulerChar_eq_shift_mul_khovanovBracketEulerChar OrientedPDCode.positiveKink hK R,
    hp, hn]
  have hk : khovanovBracketEulerChar OrientedPDCode.positiveKink.toPDCode hK R = 1 + T (-2) := by
    convert khovanovBracketEulerChar_kink R
    exact OrientedPDCode.toPDCode_positiveKink
  rw [hk]
  simp only [Nat.cast_zero, Int.negOnePow_zero, Units.val_one, one_zsmul, mul_zero, sub_zero,
    Nat.cast_one, mul_add, mul_one, ← T_add]
  norm_num

/-- On `positiveKink`, the `ℚ`-Khovanov cohomology in bidegree `(0, 1)` has dimension `1` and in
bidegree `(1, 1)` vanishes (`IsZero`), proved directly from the `2`-term cochain differential
and the graded Euler characteristic `T + T⁻¹`. -/
private theorem positiveKink_homology_one_one_and_zero_one
    (hK : OrientedPDCode.positiveKink.toPDCode.IsPlanar) :
    Module.finrank ℚ (OrientedPDCode.positiveKink.khovanovHomology hK ℚ 0 1) = 1 ∧
      IsZero (OrientedPDCode.positiveKink.khovanovHomology hK ℚ 1 1) := by
  let D := OrientedPDCode.positiveKink
  have hp : D.positiveCrossingCount = 1 := by
    rw [OrientedPDCode.positiveCrossingCount_def]
    simp [D, OrientedPDCode.crossingSign_positiveKink]
  have hn : D.negativeCrossingCount = 0 := by
    have := D.positiveCrossingCount_add_negativeCrossingCount
    omega
  let C := D.khovanovComplex hK ℚ 1
  let qdeg : ℤ := 1 - D.positiveCrossingCount + 2 * D.negativeCrossingCount
  let F := D.toPDCode.resolutionCube hK ℚ qdeg
  have hS0 : (#(∅ : Finset (Fin 1)) : ℤ) = (0 : ℤ) + D.negativeCrossingCount := by simp [hn]
  have hS1 : (#({0} : Finset (Fin 1)) : ℤ) = (1 : ℤ) + D.negativeCrossingCount := by simp [hn]
  let S₀ : {S : Finset (Fin 1) // (#S : ℤ) = (0 : ℤ) + D.negativeCrossingCount} := ⟨∅, hS0⟩
  let S₁ : {S : Finset (Fin 1) // (#S : ℤ) = (1 : ℤ) + D.negativeCrossingCount} := ⟨{0}, hS1⟩
  have : Subsingleton {T : Finset (Fin 1) // (#T : ℤ) = (1 : ℤ) + D.negativeCrossingCount} :=
    ⟨fun A B ↦ Subtype.ext <| by
      have hA : A.1.card = 1 := by have := A.2; omega
      have hB : B.1.card = 1 := by have := B.2; omega
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hA
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hB
      fin_cases x; fin_cases y; rw [hx, hy]⟩
  let isoX1 : F.obj {0} ≅ C.X 1 :=
    { hom := D.khovanovComplexι hK ℚ 1 S₁
      inv := D.khovanovComplexπ hK ℚ 1 S₁
      hom_inv_id := D.khovanovComplexι_π_self hK ℚ 1 S₁
      inv_hom_id := by
        have htot := D.khovanovComplex_total hK ℚ 1 (i := 1)
        rwa [Fintype.sum_eq_single S₁ (fun T hT ↦ (hT (Subsingleton.elim T S₁)).elim)] at htot }
  have hcard1 : Fintype.card (D.toPDCode.ResolvedCircle (PDCode.cubeState {0})) = 1 := by
    rw [PDCode.card_resolvedCircle, show PDCode.cubeState ({0} : Finset (Fin 1)) = fun _ ↦ false
      by funext i; fin_cases i; simp [PDCode.cubeState_apply],
      OrientedPDCode.toPDCode_positiveKink]
    exact PDCode.stateLoopCount_kink_false
  have hfinX1 : Module.finrank ℚ (C.X 1) = 1 := by
    have hnorm : F.obj {0} = ModuleCat.of ℚ ((Khovanov.circleQuantumGrading ℚ
        (D.toPDCode.ResolvedCircle (PDCode.cubeState {0}))).piece (-1)) := by
      have h := D.resolutionCube_obj_normalized hK ℚ 1 {0}
      have hsh : (1 : ℤ) - D.stateQuantumShift (PDCode.cubeState {0}) = -1 := by
        rw [OrientedPDCode.stateQuantumShift_cubeState, Finset.card_singleton, hp, hn]; omega
      rwa [hsh] at h
    rw [(isoX1.symm ≪≫ eqToIso hnorm).toLinearEquiv.finrank_eq]
    have hc := Khovanov.coeff_pow_eq_finrank_circleQuantumGrading_piece (R := ℚ)
      (ι := D.toPDCode.ResolvedCircle (PDCode.cubeState {0})) (-1)
    rw [hcard1, pow_one] at hc
    have hcoeff : ((T 1 + T (-1) : ℤ[T;T⁻¹]).coeff (-1)) = 1 := by simp [AddMonoidAlgebra.coeff_add]
    rw [hcoeff] at hc
    exact Nat.cast_injective hc.symm
  have hcard0 : D.toPDCode.stateLoopCount (PDCode.cubeState ∅) = 2 := by
    rw [show PDCode.cubeState (∅ : Finset (Fin 1)) = fun _ ↦ true by
        funext i; simp [PDCode.cubeState_apply], OrientedPDCode.toPDCode_positiveKink]
    exact PDCode.stateLoopCount_kink_true
  have hst01 : ∀ j : Fin 1, j ≠ 0 → PDCode.cubeState (∅ : Finset (Fin 1)) j =
      PDCode.cubeState ({0} : Finset (Fin 1)) j := fun j hj ↦ (hj (Fin.eq_zero j)).elim
  have hs2 : #(D.toPDCode.circlesAt (PDCode.cubeState ∅) 0) = 2 := by
    have hadd := D.toPDCode.stateLoopCount_add_card_circlesAt hst01 (c := 0)
    have hle : #(D.toPDCode.circlesAt (PDCode.cubeState ∅) 0) ≤ 2 :=
      PDCode.card_circlesAt_le_two D.toPDCode (PDCode.cubeState ∅) 0
    have hpos : 1 ≤ #(D.toPDCode.circlesAt (PDCode.cubeState {0}) 0) :=
      Finset.card_pos.mpr (PDCode.circlesAt_nonempty D.toPDCode (PDCode.cubeState {0}) 0)
    have hcard1' : D.toPDCode.stateLoopCount (PDCode.cubeState {0}) = 1 := by
      rw [← PDCode.card_resolvedCircle]; exact hcard1
    omega
  have hc02 : (⟦D.toPDCode.crossing 0 0⟧ : D.toPDCode.CrossingCircle (PDCode.cubeState ∅)) ≠
      ⟦D.toPDCode.crossing 0 2⟧ := (PDCode.card_circlesAt_eq_two_iff _ _ _).mp hs2
  let c₀ : D.toPDCode.ResolvedCircle (PDCode.cubeState ∅) := .inl ⟦D.toPDCode.crossing 0 0⟧
  let c₂ : D.toPDCode.ResolvedCircle (PDCode.cubeState ∅) := .inl ⟦D.toPDCode.crossing 0 2⟧
  have hc02' : c₀ ≠ c₂ := fun h ↦ hc02 (Sum.inl.inj h)
  let l : D.toPDCode.ResolvedCircle (PDCode.cubeState ∅) → Bool := fun x ↦ decide (x = c₀)
  have hdeg0 : Khovanov.labelingQuantumDegree (D.toPDCode.ResolvedCircle (PDCode.cubeState ∅)) l =
      0 := by
    have huniv : ({c₀, c₂} : Finset (D.toPDCode.ResolvedCircle (PDCode.cubeState ∅))) =
        Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_pair hc02', PDCode.card_resolvedCircle, hcard0]
    rw [Khovanov.labelingQuantumDegree_def, ← huniv, Finset.sum_pair hc02']
    simp [l, hc02'.symm]
  have hmem : Khovanov.circleBasis ℚ (D.toPDCode.ResolvedCircle (PDCode.cubeState ∅)) l ∈
      (Khovanov.circleQuantumGrading ℚ (D.toPDCode.ResolvedCircle (PDCode.cubeState ∅))).piece
        (qdeg - (#(∅ : Finset (Fin 1)) : ℤ)) := by
    have hq0 : qdeg - (#(∅ : Finset (Fin 1)) : ℤ) =
        Khovanov.labelingQuantumDegree (D.toPDCode.ResolvedCircle (PDCode.cubeState ∅)) l := by
      rw [hdeg0]; simp [qdeg, hp, hn]
    rw [hq0]
    exact Khovanov.circleBasis_mem_circleQuantumGrading_piece l
  let x₀ : F.obj ∅ :=
    (D.toPDCode.resolutionCubeVertexEquiv hK ℚ qdeg ∅).symm
      ⟨Khovanov.circleBasis ℚ _ l, hmem⟩
  have hx₀ : D.toPDCode.resolutionCubeι hK ℚ qdeg ∅ x₀ = Khovanov.circleBasis ℚ _ l := by
    rw [← PDCode.coe_resolutionCubeVertexEquiv]
    exact congrArg Subtype.val
      ((D.toPDCode.resolutionCubeVertexEquiv hK ℚ qdeg ∅).apply_symm_apply _)
  have hd_ne : (C.d 0 1).hom (D.khovanovComplexι hK ℚ 1 S₀ x₀) ≠ 0 := by
    intro hd0
    have hcomp := congrArg (fun f ↦ f.hom x₀) (D.ι_khovanovComplex_d hK ℚ 1 S₀)
    have h0mem : (0 : Fin 1) ∈ (S₀.1ᶜ : Finset (Fin 1)) := by simp [S₀]
    rw [Fintype.sum_eq_single ⟨0, h0mem⟩
      (fun a ha ↦ (ha (Subtype.ext (Fin.eq_zero a.1))).elim)] at hcomp
    simp only [S₀, Finset.filter_empty, Finset.card_empty, pow_zero, one_zsmul,
      ModuleCat.hom_comp, LinearMap.comp_apply] at hcomp
    let S₁' : {S : Finset (Fin 1) // (#S : ℤ) = 1 + D.negativeCrossingCount} :=
      ⟨insert 0 ∅, by simp [hn]⟩
    have hd1 : (D.khovanovComplexι hK ℚ 1 S₁').hom
        ((F.map (homOfLE (Finset.subset_insert (0 : Fin 1) ∅))).hom x₀) = 0 :=
      hcomp.symm.trans hd0
    have hd2 := congrArg (D.khovanovComplexπ hK ℚ 1 S₁').hom hd1
    have hpi := congrArg (fun f ↦
        f.hom ((F.map (homOfLE (Finset.subset_insert (0 : Fin 1) ∅))).hom x₀))
      (D.khovanovComplexι_π_self hK ℚ 1 S₁')
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply,
      map_zero] at hd2 hpi
    rw [hd2] at hpi
    have hedge := congrArg (fun f ↦ f.hom x₀)
      (D.toPDCode.resolutionCube_map_homOfLE_insert_comp_resolutionCubeι hK ℚ qdeg
        (Finset.notMem_empty 0))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at hedge
    have hpi' : ((D.toPDCode.resolutionCube hK ℚ qdeg).map
        (homOfLE (Finset.subset_insert (0 : Fin 1) ∅))).hom x₀ = 0 := hpi.symm
    rw [hpi', map_zero, hx₀] at hedge
    have hnot : ¬(l (.inl ⟦D.toPDCode.crossing 0 0⟧) = true ∧
        l (.inl ⟦D.toPDCode.crossing 0 2⟧) = true) := by
      have hne : c₂ ≠ c₀ := hc02'.symm
      change ¬(decide (c₀ = c₀) = true ∧ decide (c₂ = c₀) = true)
      simp [hne]
    rw [PDCode.resolutionEdgeMap_eq_resolutionMergeMap _ _ _ _ ℚ hs2,
      AlgHom.coe_toLinearMap, PDCode.resolutionMergeMap_circleBasis] at hedge
    split_ifs at hedge
    exact (Khovanov.circleBasis ℚ _).ne_zero _ hedge.symm
  have hrange_top : LinearMap.range (C.d 0 1).hom = ⊤ := by
    have hne : LinearMap.range (C.d 0 1).hom ≠ ⊥ := by
      rw [Submodule.ne_bot_iff]
      exact ⟨_, ⟨D.khovanovComplexι hK ℚ 1 S₀ x₀, rfl⟩, hd_ne⟩
    have hpos : 0 < Module.finrank ℚ (LinearMap.range (C.d 0 1).hom) := by
      have : Nontrivial (LinearMap.range (C.d 0 1).hom) := Submodule.nontrivial_iff_ne_bot.mpr hne
      exact Module.finrank_pos
    have hle : Module.finrank ℚ (LinearMap.range (C.d 0 1).hom) ≤ Module.finrank ℚ (C.X 1) :=
      Submodule.finrank_le _
    exact Submodule.eq_top_of_finrank_eq (by omega)
  have h11 : IsZero (D.khovanovHomology hK ℚ 1 1) := by
    let : Module.Finite ℚ ((C.sc' 0 1 2).X₂) := inferInstanceAs (Module.Finite ℚ (C.X 1))
    have hsum := CategoryTheory.ShortComplex.finrank_homology_add_finrank_range_f (C.sc' 0 1 2)
    have hiso := (C.homologyIsoSc' 0 1 2 (by simp) (by simp)).toLinearEquiv
    have hrange1 : Module.finrank ℚ (LinearMap.range (C.sc' 0 1 2).f.hom) = 1 := by
      change Module.finrank ℚ (LinearMap.range (C.d 0 1).hom) = 1
      rw [hrange_top, finrank_top, hfinX1]
    have hker1 : Module.finrank ℚ (LinearMap.ker (C.sc' 0 1 2).g.hom) ≤ 1 := by
      change Module.finrank ℚ (LinearMap.ker (C.d 1 2).hom) ≤ 1
      simpa [hfinX1] using Submodule.finrank_le (LinearMap.ker (C.d 1 2).hom)
    have hhom0 : Module.finrank ℚ (C.homology 1) = 0 := by rw [hiso.finrank_eq]; omega
    exact ModuleCat.isZero_iff_subsingleton.mpr (Module.finrank_zero_iff.mp hhom0)
  have h01 : Module.finrank ℚ (D.khovanovHomology hK ℚ 0 1) = 1 := by
    have hcoeff := D.coeff_khovanovEulerChar_eq_sum hK ℚ 1
    rw [khovanovEulerChar_positiveKink hK ℚ, hn, hp] at hcoeff
    have hicc : (Finset.Icc (-(0 : ℕ) : ℤ) (1 : ℕ)) = {0, 1} := by decide
    rw [hicc, Finset.sum_pair (by decide)] at hcoeff
    have hfin1 : Module.finrank ℚ (D.khovanovHomology hK ℚ 1 1) = 0 :=
      ModuleCat.finrank_eq_zero_of_isZero h11
    have hT : ((T 1 + T (-1) : ℤ[T;T⁻¹]).coeff 1) = 1 := by simp [AddMonoidAlgebra.coeff_add]
    simp only [Int.negOnePow_zero, Int.negOnePow_one, Units.val_one, Units.val_neg, one_mul,
      neg_mul, hfin1, Nat.cast_zero, neg_zero, add_zero, hT] at hcoeff
    omega
  exact ⟨h01, h11⟩

/-- **Complete resolution-cone computation on the one-crossing unknot (`PDCode.kink` /
`OrientedPDCode.positiveKink`)**: records the crossingless circle counts and bracket Euler
characteristics of both smoothings at crossing `0`, the skein decategorification `1 + T⁻²`, the
normalized graded Euler characteristic `T + T⁻¹` matching the crossingless unknot, and explicit
rational cohomology ranks `dim Kh^{0, 1} = 1`, `dim Kh^{0, -1} = 1`, and `Kh^{1, 1} = 0`. -/
theorem unknotCrossing_resolutionCone_compute (R : Type u)
    [CommRing R] [Nontrivial R] [IsNoetherianRing R] [HasRankNullity.{u} R]
    (hK : OrientedPDCode.positiveKink.toPDCode.IsPlanar)
    (hU : (OrientedPDCode.unknot true).toPDCode.IsPlanar) :
    (PDCode.kink.resolveCrossing 0 true).crossinglessComponentCount = 2 ∧
      (PDCode.kink.resolveCrossing 0 false).crossinglessComponentCount = 1 ∧
      khovanovBracketEulerChar (PDCode.kink.resolveCrossing 0 true)
        (PDCode.isPlanar_kink.resolveCrossing _ 0 true) R = (T 1 + T (-1)) ^ 2 ∧
      khovanovBracketEulerChar (PDCode.kink.resolveCrossing 0 false)
        (PDCode.isPlanar_kink.resolveCrossing _ 0 false) R = T 1 + T (-1) ∧
      khovanovBracketEulerChar PDCode.kink PDCode.isPlanar_kink R = 1 + T (-2) ∧
      OrientedPDCode.positiveKink.khovanovEulerChar hK R = T 1 + T (-1) ∧
      OrientedPDCode.positiveKink.khovanovEulerChar hK R =
        (OrientedPDCode.unknot true).khovanovEulerChar hU R ∧
      Module.finrank ℚ (OrientedPDCode.positiveKink.khovanovHomology hK ℚ 0 1) = 1 ∧
      Module.finrank ℚ (OrientedPDCode.positiveKink.khovanovHomology hK ℚ 0 (-1)) = 1 ∧
      IsZero (OrientedPDCode.positiveKink.khovanovHomology hK ℚ 1 1) := by
  have hU_euler : (OrientedPDCode.unknot true).khovanovEulerChar hU R = T 1 + T (-1) := by
    rw [OrientedPDCode.khovanovEulerChar_eq_enhancedStateSum,
      OrientedPDCode.enhancedStateSum_unknot]
  have hK_euler : OrientedPDCode.positiveKink.khovanovEulerChar hK R = T 1 + T (-1) :=
    khovanovEulerChar_positiveKink hK R
  obtain ⟨h01, h11⟩ := positiveKink_homology_one_one_and_zero_one hK
  have h0n1 : Module.finrank ℚ (OrientedPDCode.positiveKink.khovanovHomology hK ℚ 0 (-1)) = 1 := by
    obtain ⟨hK', hrank, _⟩ := OrientedPDCode.nontrivial_khovanovHomology_positiveKink_rat
    exact hrank
  refine ⟨PDCode.crossinglessComponentCount_resolveCrossing_kink_true,
    PDCode.crossinglessComponentCount_resolveCrossing_kink_false, ?_, ?_,
    khovanovBracketEulerChar_kink R, hK_euler, by rw [hK_euler, hU_euler], h01, h0n1, h11⟩
  · rw [khovanovBracketEulerChar_eq_pow_of_zero,
      PDCode.crossinglessComponentCount_resolveCrossing_kink_true]
  · rw [khovanovBracketEulerChar_eq_pow_of_zero,
      PDCode.crossinglessComponentCount_resolveCrossing_kink_false, pow_one]

/-- State-sum expansion for any one-crossing planar PD-code in terms of its two smoothing circle
counts. -/
private theorem khovanovBracketEulerChar_of_one (D : PDCode 1) (hD : D.IsPlanar)
    (R : Type u) [CommRing R] [Nontrivial R] [IsNoetherianRing R] [HasRankNullity.{u} R] :
    khovanovBracketEulerChar D hD R =
      (T 1 + T (-1)) ^ D.stateLoopCount (fun _ ↦ true) -
        T 1 * (T 1 + T (-1)) ^ D.stateLoopCount (fun _ ↦ false) := by
  rw [khovanovBracketEulerChar_eq_stateSum D hD R]
  have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by
    ext S
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h0 : (0 : Fin 1) ∈ S
    · right; ext i; fin_cases i; simpa using h0
    · left; ext i; fin_cases i; simpa using h0
  rw [huniv, Finset.sum_pair (by simp)]
  have hst0 : PDCode.cubeState (∅ : Finset (Fin 1)) = fun _ ↦ true := by
    funext i; simp [PDCode.cubeState_apply]
  have hst1 : PDCode.cubeState ({0} : Finset (Fin 1)) = fun _ ↦ false := by
    funext i; fin_cases i; simp [PDCode.cubeState_apply]
  rw [hst0, hst1]
  simp only [Finset.card_empty, Nat.cast_zero, Int.negOnePow_zero, Units.val_one, one_zsmul,
    T_zero, one_mul, Finset.card_singleton, Nat.cast_one, Int.negOnePow_one, Units.val_neg,
    neg_smul, neg_mul]
  ring

private abbrev hopfWord : BraidWord 2 := [(0, 1), (0, 1)]

private theorem crossingsAt_hopfWord (p : Fin 2) : hopfWord.crossingsAt p = [0, 1] := by
  rw [BraidWord.crossingsAt_cons, BraidWord.crossingsAt_cons, BraidWord.crossingsAt_nil]
  fin_cases p <;> simp [Fin.ext_iff]

private def hopfMatchingMap : Fin 2 × Fin 4 → Fin 2 × Fin 4 := fun p ↦
  (p.1 + 1, if p.2 = 0 then 1 else if p.2 = 1 then 0 else if p.2 = 2 then 3 else 2)

private def hopfMatchingPerm : Equiv.Perm (Fin 2 × Fin 4) :=
  ⟨hopfMatchingMap, hopfMatchingMap, by decide, by decide⟩

private theorem edgePair_hopfBraidClosure :
    hopfWord.closure.edgePair = PerfectMatching.congr (PDCode.crossingSlotEquiv 2)
      (PerfectMatching.mk hopfMatchingPerm (by decide) (by decide)) := by
  refine hopfWord.edgePair_closure_eq_of_outgoingSlot fun j p hj ↦ ?_
  have hlhs := hopfWord.edgePair_closure_outgoingSlot hj
  simp only [BraidWord.crossing_closure] at hlhs
  rw [hlhs]
  change (PDCode.crossingSlotEquiv 2)
      ((hopfWord.nextCrossing p) j, hopfWord.incomingSlot ((hopfWord.nextCrossing p) j) p) =
    (PerfectMatching.congr (PDCode.crossingSlotEquiv 2)
      (PerfectMatching.mk hopfMatchingPerm (by decide) (by decide))).val
      ((PDCode.crossingSlotEquiv 2) (j, hopfWord.outgoingSlot j p))
  rw [PerfectMatching.congr_val_apply, Equiv.symm_apply_apply, PerfectMatching.val_mk]
  have hnext (q : Fin 2) : hopfWord.nextCrossing q = Equiv.swap 0 1 := by
    rw [BraidWord.nextCrossing_def, crossingsAt_hopfWord]; decide
  rw [hnext]
  have hj_cases : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  rcases hopfWord.mem_crossingsAt.mp hj with rfl | rfl
  · rw [hopfWord.outgoingSlot_strand]
    rcases hj_cases with rfl | rfl <;>
      exact congrArg (PDCode.crossingSlotEquiv 2)
        (Prod.ext (by decide) (hopfWord.incomingSlot_strand _))
  · rw [hopfWord.outgoingSlot_strandSucc]
    rcases hj_cases with rfl | rfl <;>
      exact congrArg (PDCode.crossingSlotEquiv 2)
        (Prod.ext (by decide) (hopfWord.incomingSlot_strandSucc _))

private theorem edgePair_hopfBraidClosure_apply (c : Fin 2) (s : Fin 4) :
    hopfWord.closure.edgePair.val (PDCode.crossingSlotEquiv 2 (c, s)) =
      PDCode.crossingSlotEquiv 2
        (c + 1, if s = 0 then 1 else if s = 1 then 0 else if s = 2 then 3 else 2) := by
  rw [edgePair_hopfBraidClosure, PerfectMatching.congr_val_apply, Equiv.symm_apply_apply,
    PerfectMatching.val_mk]
  rfl

private theorem crossing_hopfBraidClosure (c : Fin 2) (s : Fin 4) :
    hopfWord.closure.crossing c s = PDCode.crossingSlotEquiv 2 (c, s) :=
  hopfWord.crossing_closure c s

private theorem overPair_hopfBraidClosure (c : Fin 2) : hopfWord.closure.overPair c = true := by
  rw [BraidWord.overPair_closure]; fin_cases c <;> decide

private theorem isConnected_hopfBraidClosure :
    hopfWord.closure.toPDCode.toPermutationTriple.IsConnected := by
  let D := hopfWord.closure.toPDCode
  have hrot : D.crossingRotation ∈ D.toPermutationTriple.monodromyGroup :=
    D.crossingRotation_mem_monodromyGroup
  have hep : D.edgePair.val ∈ D.toPermutationTriple.monodromyGroup :=
    D.edgePair_mem_monodromyGroup
  have hr (j : Fin 2) (t : Fin 4) : D.crossingRotation (PDCode.crossingSlotEquiv 2 (j, t)) =
      PDCode.crossingSlotEquiv 2 (j, t + 1) := by
    simpa [D, BraidWord.halfEdge_closure] using D.crossingRotation_crossing j t
  have he (j : Fin 2) (t : Fin 4) : D.edgePair.val (PDCode.crossingSlotEquiv 2 (j, t)) =
      PDCode.crossingSlotEquiv 2 (hopfMatchingPerm (j, t)) :=
    edgePair_hopfBraidClosure_apply j t
  have hreach (p : Fin 2 × Fin 4) : PDCode.crossingSlotEquiv 2 p ∈
      MulAction.orbit D.toPermutationTriple.monodromyGroup (PDCode.crossingSlotEquiv 2 (0, 0)) := by
    let r : D.toPermutationTriple.monodromyGroup := ⟨D.crossingRotation, hrot⟩
    let e : D.toPermutationTriple.monodromyGroup := ⟨D.edgePair.val, hep⟩
    rcases p with ⟨c, s⟩
    fin_cases c
    · refine ⟨r ^ s.val, ?_⟩
      fin_cases s <;>
        simp [r, Subgroup.mk_smul, Equiv.Perm.smul_def, pow_succ, Equiv.Perm.mul_apply, hr]
    · refine ⟨r ^ s.val * e * r, ?_⟩
      fin_cases s <;>
        simp [r, e, Subgroup.mk_smul, Equiv.Perm.smul_def, pow_succ, Equiv.Perm.mul_apply, hr, he,
          hopfMatchingPerm, hopfMatchingMap]
  refine PermutationTriple.isConnected_iff.mpr ⟨by decide, ⟨fun x y ↦ ?_⟩⟩
  obtain ⟨p, rfl⟩ := (PDCode.crossingSlotEquiv 2).surjective x
  obtain ⟨q, rfl⟩ := (PDCode.crossingSlotEquiv 2).surjective y
  exact MulAction.mem_orbit_trans (hreach q) (MulAction.mem_orbit_symm.mp (hreach p))

private def hopfFaceForest : List ((Fin 2 × Fin 4) × (Fin 2 × Fin 4)) :=
  [((0, 0), (1, 0)), ((0, 1), (1, 3)), ((0, 2), (1, 2)), ((0, 3), (1, 1))]

private theorem facePerm_hopfBraidClosure_eq :
    hopfWord.closure.toPDCode.facePerm = (PDCode.crossingSlotEquiv 2).permCongr
      (hopfFaceForest.reverse.map (Function.uncurry Equiv.swap)).prod := by
  have hlocal : hopfMatchingPerm * Equiv.prodCongrRight (fun _ : Fin 2 ↦ finRotate 4) =
      (hopfFaceForest.reverse.map (Function.uncurry Equiv.swap)).prod := by
    simp only [hopfFaceForest, hopfMatchingPerm]; decide
  refine Equiv.ext fun h ↦ ?_
  obtain ⟨⟨c, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv 2).surjective h
  have hr : hopfWord.closure.toPDCode.crossingRotation (PDCode.crossingSlotEquiv 2 (c, s)) =
      PDCode.crossingSlotEquiv 2 (c, s + 1) := by
    simpa [BraidWord.halfEdge_closure] using hopfWord.closure.toPDCode.crossingRotation_crossing c s
  rw [PDCode.facePerm_apply, hr, edgePair_hopfBraidClosure_apply, Equiv.permCongr_apply,
    Equiv.symm_apply_apply, ← hlocal, Equiv.Perm.mul_apply, Equiv.prodCongrRight_apply,
    finRotate_apply]
  rfl

private theorem faceCount_hopfBraidClosure : hopfWord.closure.toPDCode.faceCount = 4 := by
  have hfor : hopfFaceForest.IsSwapForest := by simp [hopfFaceForest, Equiv.swap_apply_def]
  have hcount := hfor.orbitCount_add_length
  have hlen : hopfFaceForest.length = 4 := rfl
  have hcard : Nat.card (Fin 2 × Fin 4) = 8 := by simp
  rw [hlen, hcard] at hcount
  rw [PDCode.faceCount_def, facePerm_hopfBraidClosure_eq, Equiv.orbitCount_permCongr]
  omega

/-- The standard two-crossing positive Hopf link braid closure `BraidWord.closure (n := 2)
[(0, 1), (0, 1)]` has a planar underlying PD-code. -/
theorem isPlanar_hopfBraidClosure :
    (BraidWord.closure (n := 2) [(0, 1), (0, 1)]).toPDCode.IsPlanar := by
  rw [PDCode.isPlanar_iff_faceCount_eq_of_isConnected isConnected_hopfBraidClosure]
  exact faceCount_hopfBraidClosure

private theorem isAlternating_hopfBraidClosure :
    hopfWord.closure.toPDCode.IsAlternating := by
  rw [PDCode.isAlternating_iff]
  intro h
  obtain ⟨⟨c, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv 2).surjective h
  rw [edgePair_hopfBraidClosure_apply, ← crossing_hopfBraidClosure, ← crossing_hopfBraidClosure,
    PDCode.halfEdgeIsOver_crossing, PDCode.halfEdgeIsOver_crossing, PDCode.isOver_def,
    PDCode.isOver_def, overPair_hopfBraidClosure, overPair_hopfBraidClosure]
  fin_cases c <;> fin_cases s <;> decide

private theorem isReduced_hopfBraidClosure : hopfWord.closure.toPDCode.IsReduced := by
  rw [PDCode.isReduced_iff]
  intro c
  rw [PDCode.isNugatoryCrossing_iff, PDCode.face_eq_face_iff, PDCode.face_eq_face_iff,
    crossing_hopfBraidClosure, crossing_hopfBraidClosure, crossing_hopfBraidClosure,
    crossing_hopfBraidClosure, facePerm_hopfBraidClosure_eq, Equiv.Perm.sameCycle_permCongr,
    Equiv.Perm.sameCycle_permCongr]
  have hperm_sq : ((hopfFaceForest.reverse.map (Function.uncurry Equiv.swap)).prod) ^ 2 = 1 := by
    simp only [hopfFaceForest]; decide
  have hsc : ∀ (a b : Fin 2 × Fin 4),
      ((hopfFaceForest.reverse.map (Function.uncurry Equiv.swap)).prod).SameCycle a b ↔
        a = b ∨
          (hopfFaceForest.reverse.map (Function.uncurry Equiv.swap)).prod a = b := fun a b ↦ by
    constructor
    · rintro ⟨m, rfl⟩
      have hm : m = 2 * (m / 2) + m % 2 := (Int.mul_ediv_add_emod m 2).symm
      have h2 :
          ((hopfFaceForest.reverse.map (Function.uncurry Equiv.swap)).prod) ^ (2 : ℤ) = 1 := by
        exact_mod_cast hperm_sq
      rw [hm, zpow_add, zpow_mul, h2, one_zpow, one_mul]
      have hrem : m % 2 = 0 ∨ m % 2 = 1 := by omega
      rcases hrem with h0 | h1
      · left; rw [h0]; simp
      · right; rw [h1, zpow_one]
    · rintro (rfl | rfl)
      · exact Equiv.Perm.SameCycle.refl _ _
      · exact ⟨1, by rw [zpow_one]⟩
  rw [hsc, hsc]
  revert c; simp only [hopfFaceForest]; decide

private theorem isAdequate_hopfBraidClosure : hopfWord.closure.toPDCode.IsAdequate :=
  isAlternating_hopfBraidClosure.isAdequate_iff_isReduced.mpr isReduced_hopfBraidClosure

private theorem crossinglessComponentCount_hopfBraidClosure :
    hopfWord.closure.crossinglessComponentCount = 0 := by
  rw [BraidWord.crossinglessComponentCount_closure, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _; rw [crossingsAt_hopfWord]; simp

private def hopfStateAForest : List ((Fin 2 × Fin 4) × (Fin 2 × Fin 4)) :=
  [((0, 0), (1, 0)), ((0, 1), (1, 1)), ((0, 2), (1, 2)), ((0, 3), (1, 3))]

private theorem allALoopCount_hopfBraidClosure :
    hopfWord.closure.toPDCode.allALoopCount = 2 := by
  have hfor : hopfStateAForest.IsSwapForest := by simp [hopfStateAForest, Equiv.swap_apply_def]
  have hlocal :
      Equiv.prodCongrRight (fun _ : Fin 2 ↦ PDCode.slotSmoothing true) * hopfMatchingPerm =
        (hopfStateAForest.reverse.map (Function.uncurry Equiv.swap)).prod := by
    simp only [PDCode.slotSmoothing_true, hopfStateAForest, hopfMatchingPerm]; decide
  have hstate : hopfWord.closure.toPDCode.statePerm (fun _ ↦ true) =
      (PDCode.crossingSlotEquiv 2).permCongr
        (hopfStateAForest.reverse.map (Function.uncurry Equiv.swap)).prod :=
    Equiv.ext fun h ↦ by
      obtain ⟨⟨c, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv 2).surjective h
      rw [PDCode.statePerm_apply, edgePair_hopfBraidClosure_apply, Equiv.permCongr_apply,
        Equiv.symm_apply_apply, ← hlocal, Equiv.Perm.mul_apply, Equiv.prodCongrRight_apply]
      let c' : Fin 2 := c + 1
      let s' : Fin 4 := if s = 0 then 1 else if s = 1 then 0 else if s = 2 then 3 else 2
      have hch : hopfWord.closure.toPDCode.smoothingChoice (fun _ ↦ true) c' = true := by
        rw [PDCode.smoothingChoice_of_true _ (rfl : (fun _ : Fin 2 ↦ true) c' = true),
          overPair_hopfBraidClosure]
      have hturn := hopfWord.closure.toPDCode.smoothingTurn_crossing
        (hopfWord.closure.toPDCode.smoothingChoice (fun _ ↦ true)) c' s'
      rw [BraidWord.halfEdge_closure, Equiv.Perm.coe_one, id_eq] at hturn
      rw [crossing_hopfBraidClosure, hch] at hturn
      exact hturn
  have hcount := hfor.orbitCount_add_length
  have hlen : hopfStateAForest.length = 4 := rfl
  have hcard : Nat.card (Fin 2 × Fin 4) = 8 := by simp
  rw [hlen, hcard] at hcount
  rw [PDCode.allALoopCount_def, PDCode.stateLoopCount_def, hstate, Equiv.orbitCount_permCongr,
    crossinglessComponentCount_hopfBraidClosure]
  omega

private theorem allBLoopCount_hopfBraidClosure :
    hopfWord.closure.toPDCode.allBLoopCount = 2 := by
  have h := isAlternating_hopfBraidClosure.allALoopCount_add_allBLoopCount
  rw [allALoopCount_hopfBraidClosure, faceCount_hopfBraidClosure,
    crossinglessComponentCount_hopfBraidClosure] at h
  omega

/-- Any single-crossing flip from the all-`A` smoothing of `hopfWord.closure` has `1` circle. -/
private theorem stateLoopCount_hopfLink_single_flip (c : Fin 2) :
    (hopfWord.closure.toPDCode : PDCode 2).stateLoopCount (fun i ↦ decide (i ≠ c)) = 1 := by
  have hPlus : hopfWord.closure.toPDCode.IsPlusAdequate :=
    (PDCode.isAdequate_iff.mp isAdequate_hopfBraidClosure).1
  have hc2 : #(hopfWord.closure.toPDCode.circlesAt (fun _ ↦ true) c) = 2 :=
    PDCode.isPlusAdequate_iff.mp hPlus c
  have hst : ∀ j : Fin 2, j ≠ c → (fun _ : Fin 2 ↦ true) j = decide (j ≠ c) := fun j hj ↦ by
    simp [hj]
  have hcne : (fun _ : Fin 2 ↦ true) c ≠ decide (c ≠ c) := by simp
  have ht1 := hopfWord.closure.toPDCode.card_circlesAt_eq_one_of_card_circlesAt_eq_two
    hst hcne hc2
  have hcard := hopfWord.closure.toPDCode.card_resolvedCircle_source_eq_target_add_one
    hst ht1 hc2
  rw [PDCode.card_resolvedCircle, PDCode.card_resolvedCircle] at hcard
  have hallA : hopfWord.closure.toPDCode.stateLoopCount (fun _ ↦ true) = 2 := by
    rw [← PDCode.allALoopCount_def]; exact allALoopCount_hopfBraidClosure
  have hcard' : hopfWord.closure.toPDCode.stateLoopCount (fun _ ↦ true) =
      hopfWord.closure.toPDCode.stateLoopCount (fun j ↦ decide (j ≠ c)) + 1 := hcard
  rw [hallA] at hcard'
  omega

private theorem stateLoopCount_hopfBraidClosure (s : Fin 2 → Bool) :
    (hopfWord.closure.toPDCode : PDCode 2).stateLoopCount s = if s 0 = s 1 then 2 else 1 := by
  have hallA : (hopfWord.closure.toPDCode : PDCode 2).stateLoopCount (fun _ ↦ true) = 2 := by
    simpa [PDCode.allALoopCount_def] using allALoopCount_hopfBraidClosure
  have hallB : (hopfWord.closure.toPDCode : PDCode 2).stateLoopCount (fun _ ↦ false) = 2 := by
    simpa [PDCode.allBLoopCount_def] using allBLoopCount_hopfBraidClosure
  cases h0 : s 0 <;> cases h1 : s 1 <;>
    simp only [Nat.add_one_sub_one, List.length_cons, Fin.isValue, List.length_nil, Nat.reduceAdd,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  · convert hallB using 2; funext i; fin_cases i <;> simp [h0, h1]
  · convert stateLoopCount_hopfLink_single_flip 0 using 2
    funext i; fin_cases i <;> simp [h0, h1]
  · convert stateLoopCount_hopfLink_single_flip 1 using 2
    funext i; fin_cases i <;> simp [h0, h1]
  · convert hallA using 2; funext i; fin_cases i <;> simp [h0, h1]

private theorem positiveCrossingCount_hopfBraidClosure :
    hopfWord.closure.positiveCrossingCount = 2 := by
  rw [OrientedPDCode.positiveCrossingCount_def]
  have hs : ∀ i : Fin 2, hopfWord.closure.crossingSign i = 1 := fun i ↦ by
    rw [BraidWord.crossingSign_closure]; fin_cases i <;> rfl
  simp [hs]

private theorem negativeCrossingCount_hopfBraidClosure :
    hopfWord.closure.negativeCrossingCount = 0 := by
  have h1 := hopfWord.closure.positiveCrossingCount_add_negativeCrossingCount
  have h2 := positiveCrossingCount_hopfBraidClosure
  have hlen : hopfWord.length = 2 := rfl
  omega

private theorem jonesStateWeight_hopfBraidClosure (s : Fin 2 → Bool) :
    hopfWord.closure.jonesStateWeight s =
      -T (if s 0 then (1 : ℤ) else 2) * -T (if s 1 then (1 : ℤ) else 2) := by
  have hsign : ∀ i : Fin 2, hopfWord.closure.crossingSign i = 1 := fun i ↦ by
    rw [BraidWord.crossingSign_closure]; fin_cases i <;> rfl
  rw [OrientedPDCode.jonesStateWeight_def]
  change (∏ i : Fin 2, (-T (if hopfWord.closure.crossingSign i = 1 then
      bif s i then (1 : ℤ) else 2 else bif s i then -2 else -1) : ℤ[T;T⁻¹])) = _
  rw [Fin.prod_univ_two, hsign 0, hsign 1]
  cases s 0 <;> cases s 1 <;> rfl

private theorem jonesPolynomial_hopfBraidClosure :
    hopfWord.closure.jonesPolynomial = -T 1 - T 5 := by
  rw [OrientedPDCode.jonesPolynomial_def]
  change ∑ s : Fin 2 → Bool,
    hopfWord.closure.jonesStateWeight s *
      (-(T 1 + T (-1))) ^ ((hopfWord.closure.toPDCode : PDCode 2).stateLoopCount s - 1) =
    -T 1 - T 5
  rw [← (finTwoArrowEquiv Bool).symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    Fintype.sum_bool, Fintype.sum_bool]
  simp only [finTwoArrowEquiv_symm_apply, jonesStateWeight_hopfBraidClosure,
    stateLoopCount_hopfBraidClosure, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, Nat.add_one_sub_one, Nat.sub_self, pow_one,
    pow_zero, mul_one]
  simp only [neg_mul, mul_neg, neg_neg, mul_add, ← T_add]
  norm_num
  ring

/-- The `0`-smoothing of the positive Hopf link `BraidWord.closure (n := 2) [(0, 1), (0, 1)]` at
crossing `0` has bracket Euler characteristic `1 + T⁻²`. -/
theorem khovanovBracketEulerChar_hopfLink_resolve_true (R : Type u)
    [CommRing R] [Nontrivial R] [IsNoetherianRing R] [HasRankNullity.{u} R] :
    khovanovBracketEulerChar
        ((BraidWord.closure (n := 2) [(0, 1), (0, 1)]).toPDCode.resolveCrossing 0 true)
        (isPlanar_hopfBraidClosure.resolveCrossing _ 0 true) R =
      1 + T (-2) := by
  rw [khovanovBracketEulerChar_of_one]
  have h1 : ((hopfWord.closure.toPDCode : PDCode 2).resolveCrossing 0 true).stateLoopCount
      (fun _ ↦ true) = 2 := by
    rw [← PDCode.stateLoopCount_insertNth, stateLoopCount_hopfBraidClosure]; decide
  have h2 : ((hopfWord.closure.toPDCode : PDCode 2).resolveCrossing 0 true).stateLoopCount
      (fun _ ↦ false) = 1 := by
    rw [← PDCode.stateLoopCount_insertNth, stateLoopCount_hopfBraidClosure]; decide
  refine (congrArg₂ (fun a b ↦ (T 1 + T (-1)) ^ a - T 1 * (T 1 + T (-1)) ^ b) h1 h2).trans ?_
  simp only [sq, pow_one, add_mul, mul_add, ← T_add]
  norm_num

/-- The `1`-smoothing of the positive Hopf link `BraidWord.closure (n := 2) [(0, 1), (0, 1)]` at
crossing `0` has bracket Euler characteristic `-(T + T³)`. -/
theorem khovanovBracketEulerChar_hopfLink_resolve_false (R : Type u)
    [CommRing R] [Nontrivial R] [IsNoetherianRing R] [HasRankNullity.{u} R] :
    khovanovBracketEulerChar
        ((BraidWord.closure (n := 2) [(0, 1), (0, 1)]).toPDCode.resolveCrossing 0 false)
        (isPlanar_hopfBraidClosure.resolveCrossing _ 0 false) R =
      -(T 1 + T 3) := by
  rw [khovanovBracketEulerChar_of_one]
  have h1 : ((hopfWord.closure.toPDCode : PDCode 2).resolveCrossing 0 false).stateLoopCount
      (fun _ ↦ true) = 1 := by
    rw [← PDCode.stateLoopCount_insertNth, stateLoopCount_hopfBraidClosure]; decide
  have h2 : ((hopfWord.closure.toPDCode : PDCode 2).resolveCrossing 0 false).stateLoopCount
      (fun _ ↦ false) = 2 := by
    rw [← PDCode.stateLoopCount_insertNth, stateLoopCount_hopfBraidClosure]; decide
  refine (congrArg₂ (fun a b ↦ (T 1 + T (-1)) ^ a - T 1 * (T 1 + T (-1)) ^ b) h1 h2).trans ?_
  simp only [sq, pow_one, add_mul, mul_add, ← T_add]
  norm_num
  ring

/-- The positive Hopf link `BraidWord.closure (n := 2) [(0, 1), (0, 1)]` has unnormalized bracket
Euler characteristic `T⁻² + 1 + T² + T⁴`, verified directly from the skein relation on its two
smoothings at crossing `0`. -/
theorem khovanovBracketEulerChar_hopfLink (R : Type u)
    [CommRing R] [Nontrivial R] [IsNoetherianRing R] [HasRankNullity.{u} R] :
    khovanovBracketEulerChar (BraidWord.closure (n := 2) [(0, 1), (0, 1)]).toPDCode
        isPlanar_hopfBraidClosure R =
      T (-2) + 1 + T 2 + T 4 := by
  rw [gradedEulerChar_kauffmanBracket_skein (hopfWord.closure.toPDCode : PDCode 2) 0
      isPlanar_hopfBraidClosure R,
    khovanovBracketEulerChar_hopfLink_resolve_true R,
    khovanovBracketEulerChar_hopfLink_resolve_false R]
  rw [mul_neg, sub_neg_eq_add, mul_add, ← T_add, ← T_add]
  norm_num
  ring

/-- The mirror Hopf link has normalized graded Khovanov Euler characteristic
`1 + T⁻² + T⁻⁴ + T⁻⁶`, strictly distinct from the positive Hopf link's `khovanovEulerChar`
(witnessing chirality of the oriented Hopf link). -/
theorem khovanovEulerChar_hopfLink_mirror_ne (R : Type u)
    [CommRing R] [Nontrivial R] [IsNoetherianRing R] [HasRankNullity.{u} R] :
    (BraidWord.closure (n := 2) [(0, 1), (0, 1)]).mirror.khovanovEulerChar
        (Eq.mp (congrArg PDCode.IsPlanar (OrientedPDCode.mirror_toPDCode _).symm)
          ((PDCode.isPlanar_mirror _).mpr isPlanar_hopfBraidClosure)) R =
      1 + T (-2) + T (-4) + T (-6) ∧
      (BraidWord.closure (n := 2) [(0, 1), (0, 1)]).mirror.khovanovEulerChar
        (Eq.mp (congrArg PDCode.IsPlanar (OrientedPDCode.mirror_toPDCode _).symm)
          ((PDCode.isPlanar_mirror _).mpr isPlanar_hopfBraidClosure)) R ≠
      (BraidWord.closure (n := 2) [(0, 1), (0, 1)]).khovanovEulerChar
        isPlanar_hopfBraidClosure R := by
  let H := BraidWord.closure (n := 2) [(0, 1), (0, 1)]
  have hHm : H.mirror.toPDCode.IsPlanar :=
    Eq.mp (congrArg PDCode.IsPlanar (OrientedPDCode.mirror_toPDCode _).symm)
      ((PDCode.isPlanar_mirror _).mpr isPlanar_hopfBraidClosure)
  have hHopf : H.khovanovEulerChar isPlanar_hopfBraidClosure R = 1 + T 2 + T 4 + T 6 := by
    rw [khovanovEulerChar_eq_shift_mul_khovanovBracketEulerChar H isPlanar_hopfBraidClosure R,
      positiveCrossingCount_hopfBraidClosure, negativeCrossingCount_hopfBraidClosure,
      khovanovBracketEulerChar_hopfLink R]
    simp only [Nat.cast_zero, Int.negOnePow_zero, Units.val_one, one_zsmul, mul_zero, sub_zero,
      Nat.cast_ofNat, mul_add, mul_one, ← T_add]
    norm_num
  have hMir : H.mirror.khovanovEulerChar hHm R = 1 + T (-2) + T (-4) + T (-6) := by
    rw [OrientedPDCode.khovanovEulerChar_mirror H isPlanar_hopfBraidClosure hHm R,
      hHopf, map_add, map_add, map_add, map_one, invert_T, invert_T, invert_T]
  refine ⟨hMir, fun heq ↦ ?_⟩
  rw [hMir, hHopf] at heq
  have hcoeff := congrArg (fun p : ℤ[T;T⁻¹] ↦ p.coeff 6) heq
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
    LaurentPolynomial.coeff_one, T, AddMonoidAlgebra.coeff_single] at hcoeff
  norm_num at hcoeff

/-- Exact Jones polynomial computations for the oriented Hopf link
`BraidWord.closure (n := 2) [(0, 1), (0, 1)]` and its mirror, confirming
`J(H.mirror) = invert J(H)` and chirality `J(H) ≠ J(H.mirror)`. -/
theorem jonesPolynomial_hopfLink_and_mirror :
    (BraidWord.closure (n := 2) [(0, 1), (0, 1)]).jonesPolynomial = -T 1 - T 5 ∧
      (BraidWord.closure (n := 2) [(0, 1), (0, 1)]).mirror.jonesPolynomial =
        invert (BraidWord.closure (n := 2) [(0, 1), (0, 1)]).jonesPolynomial ∧
      (BraidWord.closure (n := 2) [(0, 1), (0, 1)]).mirror.jonesPolynomial = -T (-1) - T (-5) ∧
      (BraidWord.closure (n := 2) [(0, 1), (0, 1)]).jonesPolynomial ≠
        (BraidWord.closure (n := 2) [(0, 1), (0, 1)]).mirror.jonesPolynomial := by
  have hmir : (BraidWord.closure (n := 2) [(0, 1), (0, 1)]).mirror.jonesPolynomial =
      -T (-1) - T (-5) := by
    rw [OrientedPDCode.jonesPolynomial_mirror, jonesPolynomial_hopfBraidClosure,
      map_sub, map_neg, invert_T, invert_T]
  refine ⟨jonesPolynomial_hopfBraidClosure,
    OrientedPDCode.jonesPolynomial_mirror _, hmir, fun heq ↦ ?_⟩
  rw [jonesPolynomial_hopfBraidClosure, hmir] at heq
  have hcoeff := congrArg (fun p : ℤ[T;T⁻¹] ↦ p.coeff 5) heq
  simp only [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_neg, Finsupp.coe_sub,
    Finsupp.coe_neg, Pi.sub_apply, Pi.neg_apply, T, AddMonoidAlgebra.coeff_single] at hcoeff
  norm_num at hcoeff

end ConcreteComputations

end KnotTheory.KhovanovSkeinMirrorInterop
