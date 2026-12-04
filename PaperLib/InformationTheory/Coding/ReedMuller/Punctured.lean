module

public import PaperLib.InformationTheory.Coding.CyclicCode
public import PaperLib.InformationTheory.Coding.ReedMuller.MinimumDistanceExt
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.InformationTheory.Coding.Duality
public import TauCeti.InformationTheory.Coding.MinimumDistance.Operations

import Mathlib.FieldTheory.Finite.Extension

/-!
# Punctured and Shortened Reed–Muller Codes, Cyclicity, and Majority Decoding

This module develops the Kasami–Lin–Peterson cyclic realization of punctured generalized
Reed–Muller codes over arbitrary finite fields, punctured–shortened Euclidean duality, exact
dimension, minimum Hamming distance, and zero–one weight balance for punctured and shortened binary
Reed–Muller codes, and computable bounded-distance majority-logic decoders built on
`Coding.reedMajorityDecode`, together with concrete $[7, 4, 3]_2$ and $[7, 3, 4]_2$ witnesses.

## Main declarations

* `Coding.comp_linearEquiv_mem_reedMullerCode`, `Coding.cyclicNonzeroCoordEquiv`,
  `Coding.puncturedReedMullerCyclic`, `Coding.isCyclicCode_puncturedReedMullerCyclic`,
  `Coding.exists_extension_linearEquiv_isPrimitiveRoot`, `Coding.galoisFieldTwoLinearEquiv`,
  `Coding.galoisFieldTwoPrimitiveRoot`, `Coding.isPrimitiveRoot_galoisFieldTwoPrimitiveRoot`.
* `Coding.euclideanDual_puncturedReedMullerCyclic`,
  `Coding.euclideanDual_puncture_reedMullerCode_zmod_two`,
  `Coding.euclideanDual_shorten_reedMullerCode_zmod_two`,
  `Coding.euclideanDual_puncturedReedMullerCyclic_zmod_two`.
* `Coding.finrank_puncture_reedMullerCode_zmod_two`,
  `Coding.hammingMinDist_puncture_reedMullerCode_zmod_two`,
  `Coding.hammingMinDist_puncturedReedMullerCyclic_zmod_two`,
  `Coding.shorten_reedMullerCode_zero_eq_bot`,
  `Coding.finrank_shorten_reedMullerCode_zmod_two_add_one`,
  `Coding.hammingMinDist_shorten_reedMullerCode_zmod_two`,
  `Coding.le_card_ne_zero_of_mem_shorten_reedMullerCode_zmod_two`,
  `Coding.le_card_ne_one_of_mem_shorten_reedMullerCode_zmod_two`,
  `Coding.exists_eq_zero_and_eq_one_of_mem_shorten_reedMullerCode_zmod_two`.
* `Coding.extendZeroCompl`, `Coding.puncturedReedMullerDecode`,
  `Coding.puncturedReedMullerDecode_mem`,
  `Coding.hammingDist_lt_of_puncturedReedMullerDecode_eq_some`,
  `Coding.puncturedReedMullerDecode_eq_some_of_dist_lt`,
  `Coding.puncturedReedMullerDecode_eq_none_of_forall_dist_ge`,
  `Coding.puncturedReedMullerDecodeReindex`, `Coding.shortenedReedMullerDecode`,
  `Coding.shortenedReedMullerDecode_mem`,
  `Coding.hammingDist_lt_of_shortenedReedMullerDecode_eq_some`,
  `Coding.shortenedReedMullerDecode_eq_some_of_dist_lt`,
  `Coding.shortenedReedMullerDecode_eq_none_of_forall_dist_ge`,
  `Coding.shortenedReedMullerDecodeReindex`.
* `Coding.parameters_puncture_reedMullerCode_zmod_two_one_three`,
  `Coding.nontrivial_puncture_reedMullerCode_zmod_two_one_three`,
  `Coding.parameters_shorten_reedMullerCode_zmod_two_one_three`,
  `Coding.nontrivial_shorten_reedMullerCode_zmod_two_one_three`,
  `Coding.puncturedReedMullerDecode_zmod_two_one_three_some`,
  `Coding.shortenedReedMullerDecode_zmod_two_one_three_some`.
-/

public section

open Finset Matrix Submodule TauCeti
open scoped BigOperators

namespace Coding

/-! ### 1. Kasami–Lin–Peterson cyclic punctured Reed–Muller codes -/

noncomputable section CyclicPunctured

section GeneralField

variable {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]

/-- Generalized Reed–Muller codes are invariant under precomposition with any $F$-linear
automorphism of $F^m$. -/
theorem comp_linearEquiv_mem_reedMullerCode {r : ℤ} {m : ℕ}
    (L : (Fin m → F) ≃ₗ[F] (Fin m → F)) {c : (Fin m → F) → F}
    (hc : c ∈ reedMullerCode F r m) :
    (fun x ↦ c (L x)) ∈ reedMullerCode F r m := by
  let M : Matrix (Fin m) (Fin m) F := Matrix.toLinearMapRight'.symm L.toLinearMap
  let M' : Matrix (Fin m) (Fin m) F := Matrix.toLinearMapRight'.symm L.symm.toLinearMap
  have hMM' : M * M' = 1 := Matrix.toLinearMapRight'.injective <| by
    rw [Matrix.toLinearMapRight'_mul, Matrix.toLinearMapRight'_one,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]; ext x; simp
  have hM'M : M' * M = 1 := Matrix.toLinearMapRight'.injective <| by
    rw [Matrix.toLinearMapRight'_mul, Matrix.toLinearMapRight'_one,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]; ext x; simp
  let A : GL (Fin m) F := ⟨M, M', hMM', hM'M⟩
  have hact : glFuncRep F m A c = fun x ↦ c (L x) := by
    ext x; rw [glFuncRep_apply]; change c (M.toLinearMapRight' x) = c (L x)
    rw [LinearEquiv.apply_symm_apply]; rfl
  rw [← hact]; exact glFuncRep_mem_reedMullerCode F A hc

private lemma cyclicNonzeroCoordMap_ne_zero {m : ℕ} (φ : E ≃ₗ[F] (Fin m → F)) {α : E}
    (hα : IsPrimitiveRoot α (Fintype.card F ^ m - 1))
    (i : Fin (Fintype.card F ^ m - 1)) : φ (α ^ (i : ℕ)) ≠ 0 :=
  φ.map_ne_zero_iff.mpr
    (pow_ne_zero (i : ℕ) (hα.isUnit (Nat.zero_lt_of_lt i.2).ne').ne_zero)

private lemma cyclicNonzeroCoordMap_bijective {m : ℕ} (φ : E ≃ₗ[F] (Fin m → F)) {α : E}
    (hα : IsPrimitiveRoot α (Fintype.card F ^ m - 1)) :
    Function.Bijective (fun i : Fin (Fintype.card F ^ m - 1) ↦
      (⟨φ (α ^ (i : ℕ)), Set.mem_compl_singleton_iff.mpr
        (cyclicNonzeroCoordMap_ne_zero φ hα i)⟩ : ({0}ᶜ : Set (Fin m → F)))) := by
  classical
  have hinj : Function.Injective (fun i : Fin (Fintype.card F ^ m - 1) ↦
      (⟨φ (α ^ (i : ℕ)), Set.mem_compl_singleton_iff.mpr
        (cyclicNonzeroCoordMap_ne_zero φ hα i)⟩ : ({0}ᶜ : Set (Fin m → F)))) := fun i j hij ↦
    Fin.ext (hα.pow_inj i.2 j.2 (φ.injective (congrArg Subtype.val hij)))
  have hcard : Fintype.card (Fin (Fintype.card F ^ m - 1)) =
      Fintype.card ({0}ᶜ : Set (Fin m → F)) := by
    rw [Fintype.card_fin, Fintype.card_compl_set,
      (Fintype.card_unique : Fintype.card ({0} : Set (Fin m → F)) = 1), Fintype.card_fun,
      Fintype.card_fin]
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩

/-- The Kasami–Lin–Peterson coordinate bijection
`Fin (|F| ^ m - 1) ≃ ({0}ᶜ : Set (Fin m → F))` sending `i ↦ φ (α ^ i)`, where
`φ : E ≃ₗ[F] (Fin m → F)` and `α : E` is a primitive `(|F| ^ m - 1)`-th root of unity. -/
def cyclicNonzeroCoordEquiv {m : ℕ} (φ : E ≃ₗ[F] (Fin m → F)) {α : E}
    (hα : IsPrimitiveRoot α (Fintype.card F ^ m - 1)) :
    Fin (Fintype.card F ^ m - 1) ≃ ({0}ᶜ : Set (Fin m → F)) :=
  Equiv.ofBijective (fun i ↦ ⟨φ (α ^ (i : ℕ)),
    Set.mem_compl_singleton_iff.mpr (cyclicNonzeroCoordMap_ne_zero φ hα i)⟩)
    (cyclicNonzeroCoordMap_bijective φ hα)

@[simp, grind =] theorem cyclicNonzeroCoordEquiv_apply {m : ℕ} (φ : E ≃ₗ[F] (Fin m → F)) {α : E}
    (hα : IsPrimitiveRoot α (Fintype.card F ^ m - 1)) (i : Fin (Fintype.card F ^ m - 1)) :
    (cyclicNonzeroCoordEquiv φ hα i : Fin m → F) = φ (α ^ (i : ℕ)) := by
  simp [cyclicNonzeroCoordEquiv]

variable (F) in
/-- The cyclic punctured generalized Reed–Muller code of order `r` and length `|F| ^ m - 1`
associated to `φ : E ≃ₗ[F] (Fin m → F)` and `hα : IsPrimitiveRoot α (|F| ^ m - 1)`. -/
@[expose] def puncturedReedMullerCyclic (r : ℤ) (m : ℕ) (φ : E ≃ₗ[F] (Fin m → F)) {α : E}
    (hα : IsPrimitiveRoot α (Fintype.card F ^ m - 1)) :
    LinearCode F (Fin (Fintype.card F ^ m - 1)) :=
  reindex (puncture (reedMullerCode F r m) ({0}ᶜ)) (cyclicNonzeroCoordEquiv φ hα)

variable (F) in
/-- Definitional formula for `Coding.puncturedReedMullerCyclic`. -/
theorem puncturedReedMullerCyclic_def (r : ℤ) (m : ℕ) (φ : E ≃ₗ[F] (Fin m → F)) {α : E}
    (hα : IsPrimitiveRoot α (Fintype.card F ^ m - 1)) :
    puncturedReedMullerCyclic F r m φ hα =
      reindex (puncture (reedMullerCode F r m) ({0}ᶜ)) (cyclicNonzeroCoordEquiv φ hα) := (rfl)

@[simp, grind =]
theorem mem_puncturedReedMullerCyclic_iff {r : ℤ} {m : ℕ} {φ : E ≃ₗ[F] (Fin m → F)} {α : E}
    {hα : IsPrimitiveRoot α (Fintype.card F ^ m - 1)}
    {y : Fin (Fintype.card F ^ m - 1) → F} :
    y ∈ puncturedReedMullerCyclic F r m φ hα ↔
      ∃ c ∈ reedMullerCode F r m,
        ∀ i : Fin (Fintype.card F ^ m - 1), c (φ (α ^ (i : ℕ))) = y i := by
  rw [puncturedReedMullerCyclic_def, mem_reindex]; constructor
  · rintro ⟨z, hz, hzy⟩; obtain ⟨c, hc, hcz⟩ := mem_puncture.mp hz
    exact ⟨c, hc, fun i ↦ by
      simpa [cyclicNonzeroCoordEquiv_apply] using
        (hcz (cyclicNonzeroCoordEquiv φ hα i)).trans (hzy i)⟩
  · rintro ⟨c, hc, hcy⟩
    exact ⟨fun x ↦ c x.1, mem_puncture.mpr ⟨c, hc, fun _ ↦ rfl⟩, fun i ↦ by
      simpa [cyclicNonzeroCoordEquiv_apply] using hcy i⟩

/-- **Kasami–Lin–Peterson cyclicity theorem**: for every finite field $F$, integer order
$r \in \mathbb{Z}$, variable count $m \in \mathbb{N}$, $F$-linear isomorphism
$\varphi \colon E \simeq_F F^m$, and primitive $(|F|^m - 1)$-th root of unity $\alpha \in E$,
`puncturedReedMullerCyclic F r m φ hα` is a cyclic linear code. -/
theorem isCyclicCode_puncturedReedMullerCyclic (r : ℤ) (m : ℕ) (φ : E ≃ₗ[F] (Fin m → F))
    {α : E} (hα : IsPrimitiveRoot α (Fintype.card F ^ m - 1)) :
    IsCyclicCode (puncturedReedMullerCyclic F r m φ hα) := by
  set N := Fintype.card F ^ m - 1
  by_cases hN : N = 0
  · intro v hv; have : IsEmpty (Fin N) := hN ▸ Fin.isEmpty
    rwa [Subsingleton.elim (cyclicShift F N v) v]
  · have hN_inst : NeZero N := ⟨hN⟩
    have hN_pos : 0 < N := Nat.pos_of_ne_zero hN
    have hα0 : α ≠ 0 := (hα.isUnit hN).ne_zero
    let mulInv : E ≃ₗ[F] E :=
      { toFun := fun x ↦ α⁻¹ * x, invFun := fun x ↦ α * x
        left_inv := fun x ↦ mul_inv_cancel_left₀ hα0 x
        right_inv := fun x ↦ inv_mul_cancel_left₀ hα0 x
        map_add' := fun x y ↦ mul_add α⁻¹ x y
        map_smul' := fun a x ↦ by rw [Algebra.mul_smul_comm, RingHom.id_apply] }
    let L : (Fin m → F) ≃ₗ[F] (Fin m → F) := φ.symm.trans (mulInv.trans φ)
    have hpow_mod : ∀ k : ℕ, α ^ (k % N) = α ^ k := fun k ↦ by
      conv_rhs => rw [← Nat.div_add_mod k N]
      rw [pow_add, pow_mul, hα.pow_eq_one, one_pow, one_mul]
    have hpow_pred : α ^ (N - 1) = α⁻¹ := mul_left_cancel₀ hα0 <| by
      rw [← pow_succ', Nat.sub_add_cancel hN_pos, hα.pow_eq_one, mul_inv_cancel₀ hα0]
    intro v hv; obtain ⟨c, hc, hcv⟩ := mem_puncturedReedMullerCyclic_iff.mp hv
    refine mem_puncturedReedMullerCyclic_iff.mpr
      ⟨fun x ↦ c (L x), comp_linearEquiv_mem_reedMullerCode L hc, fun i ↦ ?_⟩
    rw [cyclicShift_apply, ← hcv ((cyclicShiftPerm N).symm i), cyclicShiftPerm_symm_apply_val,
      hpow_mod, pow_add, hpow_pred, mul_comm]; simp [L, mulInv]

/-- **Euclidean dual of `puncturedReedMullerCyclic`**: over any finite field $F$, the Euclidean
dual of `puncturedReedMullerCyclic F r m φ hα` is the reindexed shortened generalized Reed–Muller
code of complementary order `m * (|F| - 1) - 1 - r`. -/
theorem euclideanDual_puncturedReedMullerCyclic (r : ℤ) (m : ℕ) (φ : E ≃ₗ[F] (Fin m → F))
    {α : E} (hα : IsPrimitiveRoot α (Fintype.card F ^ m - 1)) :
    Submodule.euclideanDual (puncturedReedMullerCyclic F r m φ hα) =
      reindex (shorten (reedMullerCode F ((m * (Fintype.card F - 1) : ℤ) - 1 - r) m) ({0}ᶜ))
        (cyclicNonzeroCoordEquiv φ hα) := by
  classical
  rw [puncturedReedMullerCyclic_def, euclideanDual_reindex, euclideanDual_puncture,
    euclideanDual_reedMullerCode]

end GeneralField

/-- Unconditional existence of cyclic punctured Reed–Muller parameters `(E, φ, α)` over any finite
field $F$ and any positive dimension $m \ge 1$. -/
theorem exists_extension_linearEquiv_isPrimitiveRoot (F : Type*) [Field F] [Fintype F]
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra F E)
      (_ : E ≃ₗ[F] (Fin m → F)) (α : E),
      IsPrimitiveRoot α (Fintype.card F ^ m - 1) := by
  have hp : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  have hm0 : NeZero m := ⟨by omega⟩
  let E := FiniteField.Extension F (ringChar F) m
  let instFinE : Fintype E := Fintype.ofFinite E
  let φ : E ≃ₗ[F] (Fin m → F) := LinearEquiv.ofFinrankEq _ _ <| by
    rw [FiniteField.finrank_extension, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Eˣ)
  have hprim : IsPrimitiveRoot (g : E) (Fintype.card F ^ m - 1) := by
    rw [IsPrimitiveRoot.coe_units_iff, IsPrimitiveRoot.iff_orderOf, hg, Nat.card_units,
      FiniteField.natCard_extension, Nat.card_eq_fintype_card]
  exact ⟨E, inferInstance, instFinE, inferInstance, φ, (g : E), hprim⟩

/-- Canonical $\mathbb{F}_2$-linear equivalence `GaloisField 2 m ≃ₗ[ZMod 2] (Fin m → ZMod 2)` for
$m \ge 1$. -/
def galoisFieldTwoLinearEquiv (m : ℕ) (hm : 1 ≤ m) :
    GaloisField 2 m ≃ₗ[ZMod 2] (Fin m → ZMod 2) :=
  LinearEquiv.ofFinrankEq _ _ <| by
    rw [GaloisField.finrank 2 (by omega), Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

private lemma exists_isPrimitiveRoot_galoisFieldTwo (m : ℕ) (hm : 1 ≤ m) :
    ∃ α : GaloisField 2 m, IsPrimitiveRoot α (Fintype.card (ZMod 2) ^ m - 1) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (GaloisField 2 m)ˣ)
  refine ⟨(g : GaloisField 2 m), ?_⟩
  rw [IsPrimitiveRoot.coe_units_iff, IsPrimitiveRoot.iff_orderOf, hg, Nat.card_units,
    GaloisField.card 2 m (by omega), ZMod.card]

/-- Chosen multiplicative generator of `(GaloisField 2 m)ˣ` for $m \ge 1$. -/
def galoisFieldTwoPrimitiveRoot (m : ℕ) (hm : 1 ≤ m) : GaloisField 2 m :=
  Classical.choose (exists_isPrimitiveRoot_galoisFieldTwo m hm)

/-- `galoisFieldTwoPrimitiveRoot m hm` is a primitive $(|\mathbb{F}_2|^m - 1)$-th root of unity in
`GaloisField 2 m`. -/
theorem isPrimitiveRoot_galoisFieldTwoPrimitiveRoot (m : ℕ) (hm : 1 ≤ m) :
    IsPrimitiveRoot (galoisFieldTwoPrimitiveRoot m hm) (Fintype.card (ZMod 2) ^ m - 1) :=
  Classical.choose_spec (exists_isPrimitiveRoot_galoisFieldTwo m hm)

end CyclicPunctured

/-! ### 2. Binary punctured/shortened duality, minimum distances, and zero–one balance -/

section BinaryParameters

private lemma card_filter_val_lt {m k : ℕ} (hk : k ≤ m) :
    #(Finset.univ.filter fun j : Fin m ↦ j.1 < k) = k :=
  (Finset.card_bij (fun (j : Fin m) _ ↦ j.1)
    (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun j hj ↦ ⟨⟨j, by have := Finset.mem_range.mp hj; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩)).trans
    (Finset.card_range k)

private lemma monomialFun_indicator_mem {k m : ℕ} {S : Finset (Fin m)} (hS : #S = k) :
    monomialFun (ZMod 2) (indicatorExponent S) ∈ reedMullerCode (ZMod 2) (k : ℤ) m := by
  refine monomialFun_mem_reedMullerCode (ZMod 2) ?_ ?_
  · rw [mem_reducedExponents_iff, ZMod.card]
    intro j; simp [indicatorExponent_apply]; split_ifs <;> omega
  · rw [← Nat.cast_sum, sum_indicatorExponent, hS]

private lemma hammingNorm_domRestrict_compl_zero {m : ℕ} {f : (Fin m → ZMod 2) → ZMod 2}
    (hf0 : f 0 = 0) :
    hammingNorm (fun j : ({0}ᶜ : Set (Fin m → ZMod 2)) ↦ f j.1) = hammingNorm f := by
  have hsplit := hammingNorm_eq_domRestrict_add_domRestrict_compl ({0}ᶜ : Set (Fin m → ZMod 2)) f
  have hcompl0 : (({0}ᶜ : Set (Fin m → ZMod 2))ᶜ).domRestrict f = 0 := by
    ext x; have hx0 : x.1 = 0 := by simpa using x.2
    simp [Set.domRestrict, hx0, hf0]
  rw [hcompl0, hammingNorm_zero, add_zero] at hsplit; exact hsplit.symm

private lemma hammingNorm_domRestrict_compl_compl_zero_eq_one {m : ℕ}
    {u : (Fin m → ZMod 2) → ZMod 2} (hu0 : u 0 ≠ 0) :
    hammingNorm ((({0}ᶜ : Set (Fin m → ZMod 2))ᶜ).domRestrict u) = 1 := by
  set z := (({0}ᶜ : Set (Fin m → ZMod 2))ᶜ).domRestrict u
  have hle : hammingNorm z ≤ 1 := by
    simpa [z, compl_compl] using (hammingNorm_le_card_fintype (x := z))
  have hne : z ≠ 0 := fun h ↦ hu0 (by simpa [z, Set.domRestrict] using congrFun h ⟨0, by simp⟩)
  have hpos : 0 < hammingNorm z := Nat.pos_of_ne_zero (hammingNorm_ne_zero_iff.mpr hne); omega

/-- Euclidean dual of the punctured binary Reed–Muller code at $0 \in \mathbb{F}_2^m$. -/
theorem euclideanDual_puncture_reedMullerCode_zmod_two (r : ℤ) (m : ℕ) :
    Submodule.euclideanDual (puncture (reedMullerCode (ZMod 2) r m) ({0}ᶜ)) =
      shorten (reedMullerCode (ZMod 2) ((m : ℤ) - 1 - r) m) ({0}ᶜ) := by
  rw [euclideanDual_puncture, euclideanDual_reedMullerCode, ZMod.card]; simp

/-- Euclidean dual of the shortened binary Reed–Muller code at $0 \in \mathbb{F}_2^m$. -/
theorem euclideanDual_shorten_reedMullerCode_zmod_two (s : ℤ) (m : ℕ) :
    Submodule.euclideanDual (shorten (reedMullerCode (ZMod 2) s m) ({0}ᶜ)) =
      puncture (reedMullerCode (ZMod 2) ((m : ℤ) - 1 - s) m) ({0}ᶜ) := by
  rw [euclideanDual_shorten, euclideanDual_reedMullerCode, ZMod.card]; simp

/-- Euclidean dual of `puncturedReedMullerCyclic` specialized to `ZMod 2`. -/
theorem euclideanDual_puncturedReedMullerCyclic_zmod_two {E : Type*} [Field E]
    [Algebra (ZMod 2) E] (r : ℤ) (m : ℕ) (φ : E ≃ₗ[ZMod 2] (Fin m → ZMod 2)) {α : E}
    (hα : IsPrimitiveRoot α (Fintype.card (ZMod 2) ^ m - 1)) :
    Submodule.euclideanDual (puncturedReedMullerCyclic (ZMod 2) r m φ hα) =
      reindex (shorten (reedMullerCode (ZMod 2) ((m : ℤ) - 1 - r) m) ({0}ᶜ))
        (cyclicNonzeroCoordEquiv φ hα) := by
  have hord : ((m * (Fintype.card (ZMod 2) - 1) : ℤ) - 1 - r) = (m : ℤ) - 1 - r := by
    rw [ZMod.card]; simp
  rw [euclideanDual_puncturedReedMullerCyclic, hord]

/-- For $r < m$, puncturing `reedMullerCode (ZMod 2) (r : ℤ) m` at $0$ preserves its dimension. -/
@[simp] theorem finrank_puncture_reedMullerCode_zmod_two {r m : ℕ} (hrm : r < m) :
    Module.finrank (ZMod 2) (puncture (reedMullerCode (ZMod 2) (r : ℤ) m) ({0}ᶜ)) =
      Module.finrank (ZMod 2) (reedMullerCode (ZMod 2) (r : ℤ) m) := by
  rw [← punctureAt_def]
  refine finrank_punctureAt_eq (reedMullerCode (ZMod 2) (r : ℤ) m) 0 ?_
  rw [hammingMinDist_reedMullerCode_zmod_two r m hrm.le]
  exact le_self_pow₀ (by decide) (by omega)

/-- **Exact minimum distance of punctured binary Reed–Muller codes**: for $r < m$,
`puncture (reedMullerCode (ZMod 2) (r : ℤ) m) ({0}ᶜ)` has minimum Hamming distance
$2^{m - r} - 1$. -/
@[simp] theorem hammingMinDist_puncture_reedMullerCode_zmod_two {r m : ℕ} (hrm : r < m) :
    (puncture (reedMullerCode (ZMod 2) (r : ℤ) m) ({0}ᶜ) :
      Set (({0}ᶜ : Set (Fin m → ZMod 2)) → ZMod 2)).hammingMinDist = 2 ^ (m - r) - 1 := by
  let S₀ : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ j.1 < r
  have hS₀_card : #S₀ = r := card_filter_val_lt hrm.le
  let w : (Fin m → ZMod 2) → ZMod 2 := monomialFun (ZMod 2) (indicatorExponent S₀)
  let a : Fin m → ZMod 2 := fun _ ↦ 1
  let x : (Fin m → ZMod 2) → ZMod 2 := aglFuncRep (ZMod 2) m (aglPureTranslation a) w
  have hx_mem : x ∈ reedMullerCode (ZMod 2) (r : ℤ) m :=
    aglFuncRep_mem_reedMullerCode (ZMod 2) (aglPureTranslation a)
      (monomialFun_indicator_mem hS₀_card)
  have hx_eq : ∀ v : Fin m → ZMod 2, x v = w (v + a) := fun v ↦ by simp [x, aglFuncRep_apply]
  have hx0 : x 0 ≠ 0 := by rw [hx_eq, zero_add]; simp [w, monomialFun_apply, a]
  have hx_norm : hammingNorm x = 2 ^ (m - r) := by
    have hbij : hammingNorm x = hammingNorm w := by
      simp only [hammingNorm]; refine Finset.card_bij (fun v _ ↦ v + a)
        (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [hx_eq] using (Finset.mem_filter.mp hv).2⟩)
        (fun _ _ _ _ h ↦ add_right_cancel h)
        (fun u hu ↦ ⟨u - a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [hx_eq, sub_add_cancel] using (Finset.mem_filter.mp hu).2⟩, sub_add_cancel u a⟩)
    rw [hbij]; simpa [w, hS₀_card] using hammingNorm_monomialFun_indicatorExponent S₀
  have hmin := hammingMinDist_reedMullerCode_zmod_two r m hrm.le
  have hd2 : 2 ≤ (reedMullerCode (ZMod 2) (r : ℤ) m :
      Set ((Fin m → ZMod 2) → ZMod 2)).hammingMinDist := by
    rw [hmin]; exact le_self_pow₀ (by decide) (by omega)
  have hpunc := hammingMinDist_punctureAt_add_one_eq (reedMullerCode (ZMod 2) (r : ℤ) m) 0 hd2
    hx_mem (hx_norm.trans hmin.symm) hx0
  rw [punctureAt_def, hmin] at hpunc; omega

/-- Minimum Hamming distance of `puncturedReedMullerCyclic` over `ZMod 2` ($r < m$). -/
@[simp] theorem hammingMinDist_puncturedReedMullerCyclic_zmod_two {E : Type*} [Field E]
    [Algebra (ZMod 2) E] {r m : ℕ} (hrm : r < m) (φ : E ≃ₗ[ZMod 2] (Fin m → ZMod 2))
    {α : E} (hα : IsPrimitiveRoot α (Fintype.card (ZMod 2) ^ m - 1)) :
    (puncturedReedMullerCyclic (ZMod 2) (r : ℤ) m φ hα :
      Set (Fin (Fintype.card (ZMod 2) ^ m - 1) → ZMod 2)).hammingMinDist = 2 ^ (m - r) - 1 := by
  rw [puncturedReedMullerCyclic_def, hammingMinDist_reindex,
    hammingMinDist_puncture_reedMullerCode_zmod_two hrm]

/-- Shortening the zero-order Reed–Muller code $\mathcal{R}_q(0, m)$ at $0 \in F^m$ yields `⊥`,
since the only constant function vanishing at $0$ is identically $0$. -/
@[simp] theorem shorten_reedMullerCode_zero_eq_bot (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    shorten (reedMullerCode F 0 m) ({0}ᶜ) = ⊥ := by
  rw [eq_bot_iff]; intro y hy; rw [Submodule.mem_bot]
  have hy' : y ∈ shortenAt (reedMullerCode F 0 m) 0 := by rwa [shortenAt_def]
  obtain ⟨c, hc, hc0, hcy⟩ := mem_shortenAt.mp hy'
  let b := reedMullerCodeBasis F 0 m
  have hsum : ↑(∑ i, b.repr ⟨c, hc⟩ i • b i) = c := congrArg Subtype.val (b.sum_repr ⟨c, hc⟩)
  have hc_const : ∀ x : Fin m → F, c x = c 0 := fun x ↦ by
    rw [← hsum, Submodule.coe_sum, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases mem_reducedExponentsLE_iff.mp i.2 with ⟨_, hisum⟩; rw [← Nat.cast_sum] at hisum
    have hi0 : i.1 = 0 := funext fun j ↦
      Finset.sum_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (Int.ofNat_le.mp hisum)) j
        (Finset.mem_univ j)
    have hbx : ∀ v : Fin m → F, ((b i : reedMullerCode F 0 m) : (Fin m → F) → F) v = 1 :=
      fun v ↦ by rw [coe_reedMullerCodeBasis_apply, hi0, monomialFun_zero, Pi.one_apply]
    simp [hbx x, hbx 0]
  ext j; rw [Pi.zero_apply, ← hcy j, hc_const j.1, hc0]

/-- Shortening `reedMullerCode (ZMod 2) (s : ℤ) m` at $0$ drops the dimension by $1$. -/
theorem finrank_shorten_reedMullerCode_zmod_two_add_one (s m : ℕ) :
    Module.finrank (ZMod 2) (shorten (reedMullerCode (ZMod 2) (s : ℤ) m) ({0}ᶜ)) + 1 =
      Module.finrank (ZMod 2) (reedMullerCode (ZMod 2) (s : ℤ) m) := by
  rw [← shortenAt_def]
  refine finrank_shortenAt_add_one_of_exists_ne_zero (reedMullerCode (ZMod 2) (s : ℤ) m) ?_
  refine ⟨monomialFun (ZMod 2) 0, monomialFun_mem_reedMullerCode (ZMod 2) ?_ (by simp), by simp⟩
  rw [mem_reducedExponents_iff, ZMod.card]; simp

/-- **Exact minimum distance of shortened binary Reed–Muller codes**: for $1 \le s \le m$,
`shorten (reedMullerCode (ZMod 2) (s : ℤ) m) ({0}ᶜ)` has minimum Hamming distance $2^{m - s}$. -/
@[simp] theorem hammingMinDist_shorten_reedMullerCode_zmod_two {s m : ℕ} (hs : 1 ≤ s)
    (hsm : s ≤ m) :
    (shorten (reedMullerCode (ZMod 2) (s : ℤ) m) ({0}ᶜ) :
      Set (({0}ᶜ : Set (Fin m → ZMod 2)) → ZMod 2)).hammingMinDist = 2 ^ (m - s) := by
  let S₀ : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ j.1 < s
  have hS₀_card : #S₀ = s := card_filter_val_lt hsm
  let x : (Fin m → ZMod 2) → ZMod 2 := monomialFun (ZMod 2) (indicatorExponent S₀)
  have hx0 : x 0 = 0 := by
    dsimp only [x]; rw [monomialFun_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin m)) ?_
    have hj0 : (⟨0, by omega⟩ : Fin m) ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
    simp [indicatorExponent_apply, hj0]
  let y : ({0}ᶜ : Set (Fin m → ZMod 2)) → ZMod 2 := fun j ↦ x j.1
  have hy_mem : y ∈ shorten (reedMullerCode (ZMod 2) (s : ℤ) m) ({0}ᶜ) := by
    rw [← shortenAt_def, mem_shortenAt]
    exact ⟨x, monomialFun_indicator_mem hS₀_card, hx0, fun _ ↦ rfl⟩
  have hy_norm : hammingNorm y = 2 ^ (m - s) := by
    rw [hammingNorm_domRestrict_compl_zero hx0]
    simpa [x, hS₀_card] using hammingNorm_monomialFun_indicatorExponent S₀
  have hy0 : y ≠ 0 := fun h ↦ by
    have hpos : 0 < 2 ^ (m - s) := Nat.pow_pos (by decide)
    rw [h, hammingNorm_zero] at hy_norm; omega
  have hne_bot : shorten (reedMullerCode (ZMod 2) (s : ℤ) m) ({0}ᶜ) ≠ ⊥ := fun hbot ↦
    hy0 ((Submodule.mem_bot (R := ZMod 2)).mp (hbot ▸ hy_mem))
  refine le_antisymm ?_ ?_
  · rw [← hy_norm]; exact Set.hammingMinDist_le_hammingNorm
      (shorten (reedMullerCode (ZMod 2) (s : ℤ) m) ({0}ᶜ)).zero_mem hy_mem hy0
  · have hle := hammingMinDist_le_hammingMinDist_shorten
      (reedMullerCode (ZMod 2) (s : ℤ) m) ({0}ᶜ) hne_bot
    rwa [hammingMinDist_reedMullerCode_zmod_two s m hsm] at hle

/-- **Nonzero coordinate count of shortened binary Reed–Muller codewords**: for $s \le m$, every
nonzero $c \in \mathrm{shorten}(\mathcal{R}_2(s, m), \{0\}^c)$ has at least $2^{m - s}$ nonzero
entries. -/
theorem le_card_ne_zero_of_mem_shorten_reedMullerCode_zmod_two {s m : ℕ} (hsm : s ≤ m)
    {c : ({0}ᶜ : Set (Fin m → ZMod 2)) → ZMod 2}
    (hc : c ∈ shorten (reedMullerCode (ZMod 2) (s : ℤ) m) ({0}ᶜ)) (hc0 : c ≠ 0) :
    2 ^ (m - s) ≤ #(Finset.univ.filter fun x : ({0}ᶜ : Set (Fin m → ZMod 2)) ↦ c x ≠ 0) := by
  rw [← shortenAt_def, mem_shortenAt] at hc; obtain ⟨f, hf, hf0, hfc⟩ := hc
  have hdom : (fun j : ({0}ᶜ : Set (Fin m → ZMod 2)) ↦ f j.1) = c := funext hfc
  have hfnz : f ≠ 0 := fun h ↦ hc0 (by rw [← hdom, h]; rfl)
  change 2 ^ (m - s) ≤ hammingNorm c; rw [← hdom, hammingNorm_domRestrict_compl_zero hf0]
  exact le_hammingNorm_of_mem_reedMullerCode_zmod_two hsm hf hfnz

/-- **Non-unit coordinate count of shortened binary Reed–Muller codewords**: for $s \le m$, every
$c \in \mathrm{shorten}(\mathcal{R}_2(s, m), \{0\}^c)$ satisfies
$\#\{x \in \{0\}^c \mid c(x) \neq 1\} \ge 2^{m - s} - 1$. -/
theorem le_card_ne_one_of_mem_shorten_reedMullerCode_zmod_two {s m : ℕ} (hsm : s ≤ m)
    {c : ({0}ᶜ : Set (Fin m → ZMod 2)) → ZMod 2}
    (hc : c ∈ shorten (reedMullerCode (ZMod 2) (s : ℤ) m) ({0}ᶜ)) :
    2 ^ (m - s) - 1 ≤ #(Finset.univ.filter fun x : ({0}ᶜ : Set (Fin m → ZMod 2)) ↦ c x ≠ 1) := by
  rw [← shortenAt_def, mem_shortenAt] at hc; obtain ⟨f, hf, hf0, hfc⟩ := hc
  have hone_mem : monomialFun (ZMod 2) 0 ∈ reedMullerCode (ZMod 2) (s : ℤ) m := by
    refine monomialFun_mem_reedMullerCode (ZMod 2) ?_ (by simp)
    rw [mem_reducedExponents_iff, ZMod.card]; simp
  let g : (Fin m → ZMod 2) → ZMod 2 := monomialFun (ZMod 2) 0 - f
  have hg_mem : g ∈ reedMullerCode (ZMod 2) (s : ℤ) m := Submodule.sub_mem _ hone_mem hf
  have hg0 : g 0 = 1 := by simp [g, hf0]
  have hgnz : g ≠ 0 := fun h ↦ one_ne_zero (hg0.symm.trans (congrFun h 0))
  have hle := le_hammingNorm_of_mem_reedMullerCode_zmod_two hsm hg_mem hgnz
  have hsplit := hammingNorm_eq_domRestrict_add_domRestrict_compl
    ({0}ᶜ : Set (Fin m → ZMod 2)) g
  have hcompl1 := hammingNorm_domRestrict_compl_compl_zero_eq_one (u := g)
    (by rw [hg0]; exact one_ne_zero)
  have hdom_eq : hammingNorm (({0}ᶜ : Set (Fin m → ZMod 2)).domRestrict g) =
      #(Finset.univ.filter fun x : ({0}ᶜ : Set (Fin m → ZMod 2)) ↦ c x ≠ 1) := by
    simp only [hammingNorm]; congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.domRestrict_apply, g,
      Pi.sub_apply, monomialFun_zero, Pi.one_apply, hfc x]
    rw [sub_ne_zero, ne_comm]
  rw [hdom_eq, hcompl1] at hsplit; omega

/-- **Zero-and-one balance for shortened binary Reed–Muller codes ($s < m$)**: every nonzero
codeword of `shorten (reedMullerCode (ZMod 2) (s : ℤ) m) ({0}ᶜ)` satisfies both weight bounds
and assumes both values `0` and `1` on `{0}ᶜ`. -/
theorem exists_eq_zero_and_eq_one_of_mem_shorten_reedMullerCode_zmod_two {s m : ℕ} (hsm : s < m)
    {c : ({0}ᶜ : Set (Fin m → ZMod 2)) → ZMod 2}
    (hc : c ∈ shorten (reedMullerCode (ZMod 2) (s : ℤ) m) ({0}ᶜ)) (hc0 : c ≠ 0) :
    2 ^ (m - s) ≤ #(Finset.univ.filter fun x : ({0}ᶜ : Set (Fin m → ZMod 2)) ↦ c x ≠ 0) ∧
      2 ^ (m - s) - 1 ≤ #(Finset.univ.filter fun x : ({0}ᶜ : Set (Fin m → ZMod 2)) ↦ c x ≠ 1) ∧
      (∃ x : ({0}ᶜ : Set (Fin m → ZMod 2)), c x = 0) ∧
      (∃ x : ({0}ᶜ : Set (Fin m → ZMod 2)), c x = 1) := by
  have h0 := le_card_ne_zero_of_mem_shorten_reedMullerCode_zmod_two hsm.le hc hc0
  have h1 := le_card_ne_one_of_mem_shorten_reedMullerCode_zmod_two hsm.le hc
  have hpow : 2 ≤ 2 ^ (m - s) := le_self_pow₀ (by decide) (by omega)
  have hpos0 : 0 < #(Finset.univ.filter fun x ↦ c x ≠ 1) := by omega
  have hpos1 : 0 < #(Finset.univ.filter fun x ↦ c x ≠ 0) := by omega
  obtain ⟨x0, hx0⟩ := Finset.card_pos.mp hpos0; obtain ⟨x1, hx1⟩ := Finset.card_pos.mp hpos1
  have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  exact ⟨h0, h1, ⟨x0, (hz2 (c x0)).resolve_right (Finset.mem_filter.mp hx0).2⟩,
    ⟨x1, (hz2 (c x1)).resolve_left (Finset.mem_filter.mp hx1).2⟩⟩

end BinaryParameters

/-! ### 3. Computable majority-logic decoders for punctured and shortened binary RM codes -/

section MajorityDecoders

/-- Computable extension of a word `w : ({0}ᶜ : Set (Fin m → ZMod 2)) → ZMod 2` to all of
`Fin m → ZMod 2` assigning `b` at `0`. -/
@[expose] def extendZeroCompl {m : ℕ} (b : ZMod 2)
    (w : ({0}ᶜ : Set (Fin m → ZMod 2)) → ZMod 2) (x : Fin m → ZMod 2) : ZMod 2 :=
  if hx : x = 0 then b else w ⟨x, Set.mem_compl_singleton_iff.mpr hx⟩

/-- Definitional formula for `Coding.extendZeroCompl`. -/
theorem extendZeroCompl_def {m : ℕ} (b : ZMod 2)
    (w : ({0}ᶜ : Set (Fin m → ZMod 2)) → ZMod 2) (x : Fin m → ZMod 2) :
    extendZeroCompl b w x =
      if hx : x = 0 then b else w ⟨x, Set.mem_compl_singleton_iff.mpr hx⟩ := (rfl)

@[simp, grind =] theorem extendZeroCompl_zero {m : ℕ} (b : ZMod 2)
    (w : ({0}ᶜ : Set (Fin m → ZMod 2)) → ZMod 2) : extendZeroCompl b w 0 = b := by
  simp [extendZeroCompl]

@[simp, grind =] theorem extendZeroCompl_coe {m : ℕ} (b : ZMod 2)
    (w : ({0}ᶜ : Set (Fin m → ZMod 2)) → ZMod 2) (j : ({0}ᶜ : Set (Fin m → ZMod 2))) :
    extendZeroCompl b w j.1 = w j := by
  simp [extendZeroCompl, Set.mem_compl_singleton_iff.mp j.2]

private lemma hammingDist_extendZeroCompl {m : ℕ} (b : ZMod 2)
    (w : ({0}ᶜ : Set (Fin m → ZMod 2)) → ZMod 2) (c : (Fin m → ZMod 2) → ZMod 2) :
    hammingDist (extendZeroCompl b w) c =
      hammingDist w (fun j : ({0}ᶜ : Set (Fin m → ZMod 2)) ↦ c j.1) +
        if b = c 0 then 0 else 1 := by
  rw [hammingDist_eq_hammingNorm,
    hammingNorm_eq_domRestrict_add_domRestrict_compl ({0}ᶜ : Set (Fin m → ZMod 2))]
  congr 1
  · rw [hammingDist_eq_hammingNorm]; congr 1; ext j; simp [Set.domRestrict]
  · by_cases hbc : b = c 0
    · rw [ite_eq_left hbc]
      have hz : (({0}ᶜ : Set (Fin m → ZMod 2))ᶜ).domRestrict (-extendZeroCompl b w + c) = 0 := by
        ext x; have hx0 : x.1 = 0 := by simpa using x.2
        rw [Set.domRestrict_apply, Pi.add_apply, Pi.neg_apply, hx0, extendZeroCompl_zero, hbc,
          neg_add_cancel]; rfl
      rw [hz, hammingNorm_zero]
    · rw [ite_eq_right hbc]; refine hammingNorm_domRestrict_compl_compl_zero_eq_one ?_
      rw [Pi.add_apply, Pi.neg_apply, extendZeroCompl_zero]; exact mt neg_add_eq_zero.mp hbc

/-- Computable bounded-distance majority-logic decoder for the punctured binary Reed–Muller code
`puncture (reedMullerCode (ZMod 2) (r : ℤ) m) ({0}ᶜ)` ($r < m$), testing both extensions of `w`
at $0 \in \mathbb{F}_2^m$ via `reedMajorityDecode`. -/
@[expose] def puncturedReedMullerDecode (r m : ℕ) (hrm : r < m)
    (w : ({0}ᶜ : Set (Fin m → ZMod 2)) → ZMod 2) :
    Option (({0}ᶜ : Set (Fin m → ZMod 2)) → ZMod 2) :=
  let tryBit (b : ZMod 2) : Option (({0}ᶜ : Set (Fin m → ZMod 2)) → ZMod 2) :=
    match reedMajorityDecode r m hrm.le (extendZeroCompl b w) with
    | some c =>
      let y : ({0}ᶜ : Set (Fin m → ZMod 2)) → ZMod 2 := fun j ↦ c j.1
      if 2 * hammingDist w y < 2 ^ (m - r) - 1 then some y else none
    | none => none
  (tryBit 0).or (tryBit 1)

/-- Definitional formula for `Coding.puncturedReedMullerDecode`. -/
theorem puncturedReedMullerDecode_def (r m : ℕ) (hrm : r < m)
    (w : ({0}ᶜ : Set (Fin m → ZMod 2)) → ZMod 2) :
    puncturedReedMullerDecode r m hrm w =
      let tryBit (b : ZMod 2) : Option (({0}ᶜ : Set (Fin m → ZMod 2)) → ZMod 2) :=
        match reedMajorityDecode r m hrm.le (extendZeroCompl b w) with
        | some c =>
          let y : ({0}ᶜ : Set (Fin m → ZMod 2)) → ZMod 2 := fun j ↦ c j.1
          if 2 * hammingDist w y < 2 ^ (m - r) - 1 then some y else none
        | none => none
      (tryBit 0).or (tryBit 1) := (rfl)

private lemma puncturedTryBit_sound {r m : ℕ} (hrm : r < m) {b : ZMod 2}
    {w y : ({0}ᶜ : Set (Fin m → ZMod 2)) → ZMod 2}
    (h : (match reedMajorityDecode r m hrm.le (extendZeroCompl b w) with
      | some c =>
        let y' : ({0}ᶜ : Set (Fin m → ZMod 2)) → ZMod 2 := fun j ↦ c j.1
        if 2 * hammingDist w y' < 2 ^ (m - r) - 1 then some y' else none
      | none => none) = some y) :
    y ∈ puncture (reedMullerCode (ZMod 2) (r : ℤ) m) ({0}ᶜ) ∧
      2 * hammingDist w y < 2 ^ (m - r) - 1 := by
  cases hdec : reedMajorityDecode r m hrm.le (extendZeroCompl b w) with
  | none => simp [hdec] at h
  | some c =>
    rw [hdec] at h; dsimp only at h; split_ifs at h with hlt; injection h with hy; rw [← hy]
    exact ⟨mem_puncture.mpr ⟨c, reedMajorityDecode_mem hdec, fun _ ↦ rfl⟩, hlt⟩

/-- Every successful output `some y` of `puncturedReedMullerDecode r m hrm w` belongs to
`puncture (reedMullerCode (ZMod 2) (r : ℤ) m) ({0}ᶜ)`. -/
theorem puncturedReedMullerDecode_mem {r m : ℕ} {hrm : r < m}
    {w y : ({0}ᶜ : Set (Fin m → ZMod 2)) → ZMod 2}
    (hdec : puncturedReedMullerDecode r m hrm w = some y) :
    y ∈ puncture (reedMullerCode (ZMod 2) (r : ℤ) m) ({0}ᶜ) := by
  rw [puncturedReedMullerDecode_def] at hdec; dsimp only at hdec
  exact (Option.or_eq_some_iff.mp hdec).elim
    (fun h0 ↦ (puncturedTryBit_sound hrm h0).1) fun ⟨_, h1⟩ ↦ (puncturedTryBit_sound hrm h1).1

/-- Every successful output `some y` of `puncturedReedMullerDecode r m hrm w` satisfies
`2 * hammingDist w y < 2 ^ (m - r) - 1`. -/
theorem hammingDist_lt_of_puncturedReedMullerDecode_eq_some {r m : ℕ} {hrm : r < m}
    {w y : ({0}ᶜ : Set (Fin m → ZMod 2)) → ZMod 2}
    (hdec : puncturedReedMullerDecode r m hrm w = some y) :
    2 * hammingDist w y < 2 ^ (m - r) - 1 := by
  rw [puncturedReedMullerDecode_def] at hdec; dsimp only at hdec
  exact (Option.or_eq_some_iff.mp hdec).elim
    (fun h0 ↦ (puncturedTryBit_sound hrm h0).2) fun ⟨_, h1⟩ ↦ (puncturedTryBit_sound hrm h1).2

/-- **Completeness of `puncturedReedMullerDecode`**: if `y ∈ puncture (reedMullerCode (ZMod 2)
(r : ℤ) m) ({0}ᶜ)` ($r < m$) satisfies `2 * hammingDist w y < 2 ^ (m - r) - 1`, then
`puncturedReedMullerDecode r m hrm w = some y`. -/
theorem puncturedReedMullerDecode_eq_some_of_dist_lt {r m : ℕ} (hrm : r < m)
    {w y : ({0}ᶜ : Set (Fin m → ZMod 2)) → ZMod 2}
    (hy : y ∈ puncture (reedMullerCode (ZMod 2) (r : ℤ) m) ({0}ᶜ))
    (hwy : 2 * hammingDist w y < 2 ^ (m - r) - 1) :
    puncturedReedMullerDecode r m hrm w = some y := by
  obtain ⟨c, hc, hcy⟩ := mem_puncture.mp hy
  have hy_eq : (fun j : ({0}ᶜ : Set (Fin m → ZMod 2)) ↦ c j.1) = y := funext hcy
  have hext_dist : 2 * hammingDist (extendZeroCompl (c 0) w) c < 2 ^ (m - r) := by
    rw [hammingDist_extendZeroCompl, hy_eq, ite_eq_left rfl, add_zero]; omega
  have hdec_c : reedMajorityDecode r m hrm.le (extendZeroCompl (c 0) w) = some c :=
    reedMajorityDecode_eq_some_of_dist_lt hrm.le hc hext_dist
  have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rw [puncturedReedMullerDecode_def]; dsimp only
  rcases hz2 (c 0) with hc0 | hc1
  · rw [← hc0, hdec_c]; dsimp only; rw [hy_eq, ite_eq_left hwy, Option.some_or]
  · cases hdec0 : reedMajorityDecode r m hrm.le (extendZeroCompl 0 w) with
    | none =>
      rw [Option.none_or, ← hc1, hdec_c]; dsimp only; rw [hy_eq, ite_eq_left hwy]
    | some c₀ =>
      dsimp only
      let y₀ : ({0}ᶜ : Set (Fin m → ZMod 2)) → ZMod 2 := fun j ↦ c₀ j.1
      by_cases hlt0 : 2 * hammingDist w y₀ < 2 ^ (m - r) - 1
      · rw [ite_eq_left hlt0, Option.some_or]
        have hy₀_mem : y₀ ∈ puncture (reedMullerCode (ZMod 2) (r : ℤ) m) ({0}ᶜ) :=
          mem_puncture.mpr ⟨c₀, reedMajorityDecode_mem hdec0, fun _ ↦ rfl⟩
        congr 1; by_contra hne
        have hd := Set.hammingMinDist_le hy₀_mem hy hne
        rw [hammingMinDist_puncture_reedMullerCode_zmod_two hrm] at hd
        have htri := hammingDist_triangle y₀ w y
        rw [hammingDist_comm y₀ w] at htri; omega
      · rw [ite_eq_right hlt0, Option.none_or, ← hc1, hdec_c]; dsimp only
        rw [hy_eq, ite_eq_left hwy]

/-- **Rejection outside radius for `puncturedReedMullerDecode`**: if every codeword in
`puncture (reedMullerCode (ZMod 2) (r : ℤ) m) ({0}ᶜ)` has `2 ^ (m - r) - 1 ≤ 2 * hammingDist w y`,
then `puncturedReedMullerDecode r m hrm w = none`. -/
theorem puncturedReedMullerDecode_eq_none_of_forall_dist_ge {r m : ℕ} (hrm : r < m)
    {w : ({0}ᶜ : Set (Fin m → ZMod 2)) → ZMod 2}
    (hw : ∀ y ∈ puncture (reedMullerCode (ZMod 2) (r : ℤ) m) ({0}ᶜ),
      2 ^ (m - r) - 1 ≤ 2 * hammingDist w y) :
    puncturedReedMullerDecode r m hrm w = none :=
  Option.eq_none_iff_forall_not_mem.mpr fun y hy ↦
    (Nat.not_lt.mpr (hw y (puncturedReedMullerDecode_mem hy)))
      (hammingDist_lt_of_puncturedReedMullerDecode_eq_some hy)

/-- Computable bounded-distance majority-logic decoder for the shortened binary Reed–Muller code
`shorten (reedMullerCode (ZMod 2) (s : ℤ) m) ({0}ᶜ)` ($s \le m$). -/
@[expose] def shortenedReedMullerDecode (s m : ℕ) (hsm : s ≤ m)
    (w : ({0}ᶜ : Set (Fin m → ZMod 2)) → ZMod 2) :
    Option (({0}ᶜ : Set (Fin m → ZMod 2)) → ZMod 2) :=
  match reedMajorityDecode s m hsm (extendZeroCompl 0 w) with
  | some c =>
    let y : ({0}ᶜ : Set (Fin m → ZMod 2)) → ZMod 2 := fun j ↦ c j.1
    if c 0 = 0 ∧ 2 * hammingDist w y < 2 ^ (m - s) then some y else none
  | none => none

/-- Definitional formula for `Coding.shortenedReedMullerDecode`. -/
theorem shortenedReedMullerDecode_def (s m : ℕ) (hsm : s ≤ m)
    (w : ({0}ᶜ : Set (Fin m → ZMod 2)) → ZMod 2) :
    shortenedReedMullerDecode s m hsm w =
      match reedMajorityDecode s m hsm (extendZeroCompl 0 w) with
      | some c =>
        let y : ({0}ᶜ : Set (Fin m → ZMod 2)) → ZMod 2 := fun j ↦ c j.1
        if c 0 = 0 ∧ 2 * hammingDist w y < 2 ^ (m - s) then some y else none
      | none => none := (rfl)

private lemma shortenedDecode_sound {s m : ℕ} {hsm : s ≤ m}
    {w y : ({0}ᶜ : Set (Fin m → ZMod 2)) → ZMod 2}
    (hdec : shortenedReedMullerDecode s m hsm w = some y) :
    y ∈ shorten (reedMullerCode (ZMod 2) (s : ℤ) m) ({0}ᶜ) ∧ 2 * hammingDist w y < 2 ^ (m - s) := by
  rw [shortenedReedMullerDecode_def] at hdec
  cases hr : reedMajorityDecode s m hsm (extendZeroCompl 0 w) with
  | none => simp [hr] at hdec
  | some c =>
    rw [hr] at hdec; dsimp only at hdec; split_ifs at hdec with hcond; injection hdec with hy
    rw [← hy, ← shortenAt_def, mem_shortenAt]
    exact ⟨⟨c, reedMajorityDecode_mem hr, hcond.1, fun _ ↦ rfl⟩, hcond.2⟩

/-- Every successful output `some y` of `shortenedReedMullerDecode s m hsm w` belongs to
`shorten (reedMullerCode (ZMod 2) (s : ℤ) m) ({0}ᶜ)`. -/
theorem shortenedReedMullerDecode_mem {s m : ℕ} {hsm : s ≤ m}
    {w y : ({0}ᶜ : Set (Fin m → ZMod 2)) → ZMod 2}
    (hdec : shortenedReedMullerDecode s m hsm w = some y) :
    y ∈ shorten (reedMullerCode (ZMod 2) (s : ℤ) m) ({0}ᶜ) := (shortenedDecode_sound hdec).1

/-- Every successful output `some y` of `shortenedReedMullerDecode s m hsm w` satisfies
`2 * hammingDist w y < 2 ^ (m - s)`. -/
theorem hammingDist_lt_of_shortenedReedMullerDecode_eq_some {s m : ℕ} {hsm : s ≤ m}
    {w y : ({0}ᶜ : Set (Fin m → ZMod 2)) → ZMod 2}
    (hdec : shortenedReedMullerDecode s m hsm w = some y) :
    2 * hammingDist w y < 2 ^ (m - s) := (shortenedDecode_sound hdec).2

/-- **Completeness of `shortenedReedMullerDecode`**: if `y ∈ shorten (reedMullerCode (ZMod 2)
(s : ℤ) m) ({0}ᶜ)` ($s \le m$) satisfies `2 * hammingDist w y < 2 ^ (m - s)`, then
`shortenedReedMullerDecode s m hsm w = some y`. -/
theorem shortenedReedMullerDecode_eq_some_of_dist_lt {s m : ℕ} (hsm : s ≤ m)
    {w y : ({0}ᶜ : Set (Fin m → ZMod 2)) → ZMod 2}
    (hy : y ∈ shorten (reedMullerCode (ZMod 2) (s : ℤ) m) ({0}ᶜ))
    (hwy : 2 * hammingDist w y < 2 ^ (m - s)) :
    shortenedReedMullerDecode s m hsm w = some y := by
  rw [← shortenAt_def, mem_shortenAt] at hy; obtain ⟨c, hc, hc0, hcy⟩ := hy
  have hy_eq : (fun j : ({0}ᶜ : Set (Fin m → ZMod 2)) ↦ c j.1) = y := funext hcy
  have hext_dist : 2 * hammingDist (extendZeroCompl 0 w) c < 2 ^ (m - s) := by
    rw [hammingDist_extendZeroCompl, hy_eq, ite_eq_left hc0.symm, add_zero]; exact hwy
  rw [shortenedReedMullerDecode_def, reedMajorityDecode_eq_some_of_dist_lt hsm hc hext_dist]
  dsimp only; rw [hy_eq, ite_eq_left ⟨hc0, hwy⟩]

/-- **Rejection outside radius for `shortenedReedMullerDecode`**: if every codeword in
`shorten (reedMullerCode (ZMod 2) (s : ℤ) m) ({0}ᶜ)` has `2 ^ (m - s) ≤ 2 * hammingDist w y`, then
`shortenedReedMullerDecode s m hsm w = none`. -/
theorem shortenedReedMullerDecode_eq_none_of_forall_dist_ge {s m : ℕ} (hsm : s ≤ m)
    {w : ({0}ᶜ : Set (Fin m → ZMod 2)) → ZMod 2}
    (hw : ∀ y ∈ shorten (reedMullerCode (ZMod 2) (s : ℤ) m) ({0}ᶜ),
      2 ^ (m - s) ≤ 2 * hammingDist w y) :
    shortenedReedMullerDecode s m hsm w = none :=
  Option.eq_none_iff_forall_not_mem.mpr fun y hy ↦
    (Nat.not_lt.mpr (hw y (shortenedReedMullerDecode_mem hy)))
      (hammingDist_lt_of_shortenedReedMullerDecode_eq_some hy)

/-! ### 4. Reindexed computable majority-logic decoders -/

private lemma hammingDist_comp_equiv {ι κ α : Type*} [Fintype ι] [Fintype κ] [DecidableEq α]
    (e : κ ≃ ι) (u v : κ → α) : hammingDist (u ∘ e.symm) (v ∘ e.symm) = hammingDist u v := by
  simp only [hammingDist]
  exact Finset.card_bij (fun i _ ↦ e.symm i)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h ↦ e.symm.injective h)
    (fun k hk ↦ ⟨e k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa using (Finset.mem_filter.mp hk).2⟩, e.symm_apply_apply k⟩)

private lemma mem_reindex_iff_comp_symm {F ι κ : Type*} [Field F] {C : LinearCode F ι}
    {e : κ ≃ ι} {y : κ → F} : y ∈ reindex C e ↔ y ∘ e.symm ∈ C := by
  rw [mem_reindex]
  refine ⟨?_, fun hy ↦ ⟨y ∘ e.symm, hy, fun k ↦ congrArg y (e.symm_apply_apply k)⟩⟩
  rintro ⟨x, hx, hxy⟩; convert hx using 1; ext i
  exact (hxy (e.symm i)).symm.trans (congrArg x (e.apply_symm_apply i))

/-- Reindexed bounded-distance majority-logic decoder for
`reindex (puncture (reedMullerCode (ZMod 2) (r : ℤ) m) ({0}ᶜ)) e` ($r < m$). -/
@[expose] def puncturedReedMullerDecodeReindex {κ : Type*} (r m : ℕ) (hrm : r < m)
    (e : κ ≃ ({0}ᶜ : Set (Fin m → ZMod 2))) (w : κ → ZMod 2) : Option (κ → ZMod 2) :=
  (puncturedReedMullerDecode r m hrm (w ∘ e.symm)).map (· ∘ e)

/-- Definitional formula for `Coding.puncturedReedMullerDecodeReindex`. -/
theorem puncturedReedMullerDecodeReindex_def {κ : Type*} (r m : ℕ) (hrm : r < m)
    (e : κ ≃ ({0}ᶜ : Set (Fin m → ZMod 2))) (w : κ → ZMod 2) :
    puncturedReedMullerDecodeReindex r m hrm e w =
      (puncturedReedMullerDecode r m hrm (w ∘ e.symm)).map (· ∘ e) := (rfl)

/-- Every successful output `some y` of `puncturedReedMullerDecodeReindex r m hrm e w` lies in
`reindex (puncture (reedMullerCode (ZMod 2) (r : ℤ) m) ({0}ᶜ)) e`. -/
theorem puncturedReedMullerDecodeReindex_mem {κ : Type*} {r m : ℕ} {hrm : r < m}
    {e : κ ≃ ({0}ᶜ : Set (Fin m → ZMod 2))} {w y : κ → ZMod 2}
    (hdec : puncturedReedMullerDecodeReindex r m hrm e w = some y) :
    y ∈ reindex (puncture (reedMullerCode (ZMod 2) (r : ℤ) m) ({0}ᶜ)) e := by
  rw [puncturedReedMullerDecodeReindex_def, Option.map_eq_some_iff] at hdec
  obtain ⟨z, hz, rfl⟩ := hdec
  exact mem_reindex.mpr ⟨z, puncturedReedMullerDecode_mem hz, fun _ ↦ rfl⟩

/-- Bounded-distance guarantee for `puncturedReedMullerDecodeReindex`. -/
theorem hammingDist_lt_of_puncturedReedMullerDecodeReindex_eq_some {κ : Type*} [Fintype κ]
    {r m : ℕ} {hrm : r < m} {e : κ ≃ ({0}ᶜ : Set (Fin m → ZMod 2))} {w y : κ → ZMod 2}
    (hdec : puncturedReedMullerDecodeReindex r m hrm e w = some y) :
    2 * hammingDist w y < 2 ^ (m - r) - 1 := by
  rw [puncturedReedMullerDecodeReindex_def, Option.map_eq_some_iff] at hdec
  obtain ⟨z, hz, rfl⟩ := hdec; have hlt := hammingDist_lt_of_puncturedReedMullerDecode_eq_some hz
  have hze : (z ∘ e) ∘ e.symm = z := by ext x; simp
  rwa [← hze, hammingDist_comp_equiv e] at hlt

/-- Completeness of `puncturedReedMullerDecodeReindex` within `2 * hammingDist w y < 2 ^ (m - r)
- 1`. -/
theorem puncturedReedMullerDecodeReindex_eq_some_of_dist_lt {κ : Type*} [Fintype κ]
    {r m : ℕ} (hrm : r < m) (e : κ ≃ ({0}ᶜ : Set (Fin m → ZMod 2))) {w y : κ → ZMod 2}
    (hy : y ∈ reindex (puncture (reedMullerCode (ZMod 2) (r : ℤ) m) ({0}ᶜ)) e)
    (hwy : 2 * hammingDist w y < 2 ^ (m - r) - 1) :
    puncturedReedMullerDecodeReindex r m hrm e w = some y := by
  rw [puncturedReedMullerDecodeReindex_def,
    puncturedReedMullerDecode_eq_some_of_dist_lt hrm (mem_reindex_iff_comp_symm.mp hy)
      (by rwa [hammingDist_comp_equiv e]), Option.map_some]; congr 1; ext k; simp

/-- Rejection outside radius for `puncturedReedMullerDecodeReindex`. -/
theorem puncturedReedMullerDecodeReindex_eq_none_of_forall_dist_ge {κ : Type*} [Fintype κ]
    {r m : ℕ} (hrm : r < m) (e : κ ≃ ({0}ᶜ : Set (Fin m → ZMod 2))) {w : κ → ZMod 2}
    (hw : ∀ y ∈ reindex (puncture (reedMullerCode (ZMod 2) (r : ℤ) m) ({0}ᶜ)) e,
      2 ^ (m - r) - 1 ≤ 2 * hammingDist w y) :
    puncturedReedMullerDecodeReindex r m hrm e w = none :=
  Option.eq_none_iff_forall_not_mem.mpr fun y hy ↦
    (Nat.not_lt.mpr (hw y (puncturedReedMullerDecodeReindex_mem hy)))
      (hammingDist_lt_of_puncturedReedMullerDecodeReindex_eq_some hy)

/-- Reindexed bounded-distance majority-logic decoder for
`reindex (shorten (reedMullerCode (ZMod 2) (s : ℤ) m) ({0}ᶜ)) e` ($s \le m$). -/
@[expose] def shortenedReedMullerDecodeReindex {κ : Type*} (s m : ℕ) (hsm : s ≤ m)
    (e : κ ≃ ({0}ᶜ : Set (Fin m → ZMod 2))) (w : κ → ZMod 2) : Option (κ → ZMod 2) :=
  (shortenedReedMullerDecode s m hsm (w ∘ e.symm)).map (· ∘ e)

/-- Definitional formula for `Coding.shortenedReedMullerDecodeReindex`. -/
theorem shortenedReedMullerDecodeReindex_def {κ : Type*} (s m : ℕ) (hsm : s ≤ m)
    (e : κ ≃ ({0}ᶜ : Set (Fin m → ZMod 2))) (w : κ → ZMod 2) :
    shortenedReedMullerDecodeReindex s m hsm e w =
      (shortenedReedMullerDecode s m hsm (w ∘ e.symm)).map (· ∘ e) := (rfl)

/-- Every successful output `some y` of `shortenedReedMullerDecodeReindex s m hsm e w` lies in
`reindex (shorten (reedMullerCode (ZMod 2) (s : ℤ) m) ({0}ᶜ)) e`. -/
theorem shortenedReedMullerDecodeReindex_mem {κ : Type*} {s m : ℕ} {hsm : s ≤ m}
    {e : κ ≃ ({0}ᶜ : Set (Fin m → ZMod 2))} {w y : κ → ZMod 2}
    (hdec : shortenedReedMullerDecodeReindex s m hsm e w = some y) :
    y ∈ reindex (shorten (reedMullerCode (ZMod 2) (s : ℤ) m) ({0}ᶜ)) e := by
  rw [shortenedReedMullerDecodeReindex_def, Option.map_eq_some_iff] at hdec
  obtain ⟨z, hz, rfl⟩ := hdec
  exact mem_reindex.mpr ⟨z, shortenedReedMullerDecode_mem hz, fun _ ↦ rfl⟩

/-- Bounded-distance guarantee for `shortenedReedMullerDecodeReindex`. -/
theorem hammingDist_lt_of_shortenedReedMullerDecodeReindex_eq_some {κ : Type*} [Fintype κ]
    {s m : ℕ} {hsm : s ≤ m} {e : κ ≃ ({0}ᶜ : Set (Fin m → ZMod 2))} {w y : κ → ZMod 2}
    (hdec : shortenedReedMullerDecodeReindex s m hsm e w = some y) :
    2 * hammingDist w y < 2 ^ (m - s) := by
  rw [shortenedReedMullerDecodeReindex_def, Option.map_eq_some_iff] at hdec
  obtain ⟨z, hz, rfl⟩ := hdec; have hlt := hammingDist_lt_of_shortenedReedMullerDecode_eq_some hz
  have hze : (z ∘ e) ∘ e.symm = z := by ext x; simp
  rwa [← hze, hammingDist_comp_equiv e] at hlt

/-- Completeness of `shortenedReedMullerDecodeReindex` within
`2 * hammingDist w y < 2 ^ (m - s)`. -/
theorem shortenedReedMullerDecodeReindex_eq_some_of_dist_lt {κ : Type*} [Fintype κ]
    {s m : ℕ} (hsm : s ≤ m) (e : κ ≃ ({0}ᶜ : Set (Fin m → ZMod 2))) {w y : κ → ZMod 2}
    (hy : y ∈ reindex (shorten (reedMullerCode (ZMod 2) (s : ℤ) m) ({0}ᶜ)) e)
    (hwy : 2 * hammingDist w y < 2 ^ (m - s)) :
    shortenedReedMullerDecodeReindex s m hsm e w = some y := by
  rw [shortenedReedMullerDecodeReindex_def,
    shortenedReedMullerDecode_eq_some_of_dist_lt hsm (mem_reindex_iff_comp_symm.mp hy)
      (by rwa [hammingDist_comp_equiv e]), Option.map_some]; congr 1; ext k; simp

/-- Rejection outside radius for `shortenedReedMullerDecodeReindex`. -/
theorem shortenedReedMullerDecodeReindex_eq_none_of_forall_dist_ge {κ : Type*} [Fintype κ]
    {s m : ℕ} (hsm : s ≤ m) (e : κ ≃ ({0}ᶜ : Set (Fin m → ZMod 2))) {w : κ → ZMod 2}
    (hw : ∀ y ∈ reindex (shorten (reedMullerCode (ZMod 2) (s : ℤ) m) ({0}ᶜ)) e,
      2 ^ (m - s) ≤ 2 * hammingDist w y) :
    shortenedReedMullerDecodeReindex s m hsm e w = none :=
  Option.eq_none_iff_forall_not_mem.mpr fun y hy ↦
    (Nat.not_lt.mpr (hw y (shortenedReedMullerDecodeReindex_mem hy)))
      (hammingDist_lt_of_shortenedReedMullerDecodeReindex_eq_some hy)

end MajorityDecoders

/-! ### 5. Concrete $[7, 4, 3]_2$ and $[7, 3, 4]_2$ witnesses ($m = 3, r = 1$) -/

section ConcreteWitnesses

private lemma finrank_reedMullerCode_zmod_two_one_three :
    Module.finrank (ZMod 2) (reedMullerCode (ZMod 2) 1 3) = 4 := by
  classical
  have heq : reducedExponentsLE (Fintype.card (ZMod 2)) 1 3 =
      {![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]} := by
    ext i; simp only [mem_reducedExponentsLE_iff, ZMod.card, Fin.sum_univ_three,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hlt, hsum⟩ ↦ ?_, fun h ↦ by rcases h with rfl | rfl | rfl | rfl <;> decide⟩
    have := hlt 0; have := hlt 1; have := hlt 2; have : i 0 + i 1 + i 2 ≤ 1 := by omega
    interval_cases h0v : i 0 <;> interval_cases h1v : i 1 <;> interval_cases h2v : i 2
    · left; ext j; fin_cases j <;> simp [h0v, h1v, h2v]
    · right; right; right; ext j; fin_cases j <;> simp [h0v, h1v, h2v]
    · right; right; left; ext j; fin_cases j <;> simp [h0v, h1v, h2v]
    · omega
    · right; left; ext j; fin_cases j <;> simp [h0v, h1v, h2v]
    all_goals omega
  rw [finrank_reedMullerCode, ← reducedExponentsLE_def, heq]; decide

/-- The punctured first-order binary Reed–Muller code `puncture (reedMullerCode (ZMod 2) 1 3)
({0}ᶜ)` has parameters `[7, 4, 3]_2` and is cyclic-realizable via `GaloisField 2 3`. -/
theorem parameters_puncture_reedMullerCode_zmod_two_one_three :
    (Fintype.card ({0}ᶜ : Set (Fin 3 → ZMod 2)),
      Module.finrank (ZMod 2) (puncture (reedMullerCode (ZMod 2) 1 3) ({0}ᶜ)),
      (puncture (reedMullerCode (ZMod 2) 1 3) ({0}ᶜ) :
        Set (({0}ᶜ : Set (Fin 3 → ZMod 2)) → ZMod 2)).hammingMinDist) = (7, 4, 3) ∧
      IsCyclicCode (puncturedReedMullerCyclic (ZMod 2) 1 3
        (galoisFieldTwoLinearEquiv 3 (by decide))
        (isPrimitiveRoot_galoisFieldTwoPrimitiveRoot 3 (by decide))) := by
  refine ⟨?_, isCyclicCode_puncturedReedMullerCyclic 1 3 _ _⟩
  have hdim := (finrank_puncture_reedMullerCode_zmod_two (r := 1) (m := 3) (by decide)).trans
    finrank_reedMullerCode_zmod_two_one_three
  have hdist : (puncture (reedMullerCode (ZMod 2) 1 3) ({0}ᶜ) :
      Set (({0}ᶜ : Set (Fin 3 → ZMod 2)) → ZMod 2)).hammingMinDist = 3 := by
    simpa using hammingMinDist_puncture_reedMullerCode_zmod_two (r := 1) (m := 3) (by decide)
  rw [Nat.cast_one] at hdim
  rw [show Fintype.card ({0}ᶜ : Set (Fin 3 → ZMod 2)) = 7 by decide, hdim, hdist]

/-- `puncture (reedMullerCode (ZMod 2) 1 3) ({0}ᶜ)` is `[Nontrivial]`. -/
theorem nontrivial_puncture_reedMullerCode_zmod_two_one_three :
    Nontrivial (puncture (reedMullerCode (ZMod 2) 1 3) ({0}ᶜ)) := by
  refine (Module.finrank_pos_iff (R := ZMod 2)).mp ?_
  have hdim := (finrank_puncture_reedMullerCode_zmod_two (r := 1) (m := 3) (by decide)).trans
    finrank_reedMullerCode_zmod_two_one_three
  rw [Nat.cast_one] at hdim; omega

/-- The shortened first-order binary Reed–Muller code `shorten (reedMullerCode (ZMod 2) 1 3)
({0}ᶜ)` equals the Euclidean dual of `puncture (reedMullerCode (ZMod 2) 1 3) ({0}ᶜ)` and has
parameters `[7, 3, 4]_2`. -/
theorem parameters_shorten_reedMullerCode_zmod_two_one_three :
    Submodule.euclideanDual (puncture (reedMullerCode (ZMod 2) 1 3) ({0}ᶜ)) =
      shorten (reedMullerCode (ZMod 2) 1 3) ({0}ᶜ) ∧
    (Fintype.card ({0}ᶜ : Set (Fin 3 → ZMod 2)),
      Module.finrank (ZMod 2) (shorten (reedMullerCode (ZMod 2) 1 3) ({0}ᶜ)),
      (shorten (reedMullerCode (ZMod 2) 1 3) ({0}ᶜ) :
        Set (({0}ᶜ : Set (Fin 3 → ZMod 2)) → ZMod 2)).hammingMinDist) = (7, 3, 4) := by
  refine ⟨by simp, ?_⟩
  have hdim1 := finrank_shorten_reedMullerCode_zmod_two_add_one 1 3
  rw [Nat.cast_one, finrank_reedMullerCode_zmod_two_one_three] at hdim1
  have hdist : (shorten (reedMullerCode (ZMod 2) 1 3) ({0}ᶜ) :
      Set (({0}ᶜ : Set (Fin 3 → ZMod 2)) → ZMod 2)).hammingMinDist = 4 := by
    simpa using hammingMinDist_shorten_reedMullerCode_zmod_two (s := 1) (m := 3)
      (by decide) (by decide)
  rw [show Fintype.card ({0}ᶜ : Set (Fin 3 → ZMod 2)) = 7 by decide,
    show Module.finrank (ZMod 2) (shorten (reedMullerCode (ZMod 2) 1 3) ({0}ᶜ)) = 3 by omega, hdist]

/-- `shorten (reedMullerCode (ZMod 2) 1 3) ({0}ᶜ)` is `[Nontrivial]`. -/
theorem nontrivial_shorten_reedMullerCode_zmod_two_one_three :
    Nontrivial (shorten (reedMullerCode (ZMod 2) 1 3) ({0}ᶜ)) := by
  refine (Module.finrank_pos_iff (R := ZMod 2)).mp ?_
  have hdim1 := finrank_shorten_reedMullerCode_zmod_two_add_one 1 3
  rw [Nat.cast_one, finrank_reedMullerCode_zmod_two_one_three] at hdim1; omega

private lemma hammingDist_add_single_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → ZMod 2) (p : ι) : hammingDist (y + (Pi.single p 1 : ι → ZMod 2)) y = 1 := by
  have hfilt : (Finset.univ.filter fun j : ι ↦
      (y + (Pi.single p 1 : ι → ZMod 2)) j ≠ y j) = {p} := by
    ext j; by_cases hj : j = p
    · subst hj; simp
    · simp [hj]
  rw [hammingDist, hfilt, Finset.card_singleton]

/-- Concrete $[7, 4, 3]_2$ punctured decoding witness: corrupting the nonzero punctured codeword
$y(x) = x_0 + 1$ (weight $3$, lifting to $c(0) = 1$) at a single nonzero coordinate is uniquely
corrected by `puncturedReedMullerDecode 1 3 _`. -/
theorem puncturedReedMullerDecode_zmod_two_one_three_some :
    let c : (Fin 3 → ZMod 2) → ZMod 2 :=
      monomialFun (ZMod 2) 0 + monomialFun (ZMod 2) (indicatorExponent {0})
    let y : ({0}ᶜ : Set (Fin 3 → ZMod 2)) → ZMod 2 := fun j ↦ c j.1
    let p₀ : ({0}ᶜ : Set (Fin 3 → ZMod 2)) := ⟨![1, 0, 0], by decide⟩
    let w : ({0}ᶜ : Set (Fin 3 → ZMod 2)) → ZMod 2 := y + Pi.single p₀ 1
    y ∈ puncture (reedMullerCode (ZMod 2) 1 3) ({0}ᶜ) ∧ y ≠ 0 ∧ hammingNorm y = 3 ∧
      puncturedReedMullerDecode 1 3 (by decide) w = some y := by
  intro c y p₀ w
  have hc0_mem : monomialFun (ZMod 2) 0 ∈ reedMullerCode (ZMod 2) 1 3 := by
    refine monomialFun_mem_reedMullerCode (ZMod 2) ?_ (by decide)
    rw [mem_reducedExponents_iff, ZMod.card]; decide
  have hy_mem : y ∈ puncture (reedMullerCode (ZMod 2) 1 3) ({0}ᶜ) :=
    mem_puncture.mpr
      ⟨c, Submodule.add_mem _ hc0_mem (monomialFun_indicator_mem (k := 1) (by decide)), fun _ ↦ rfl⟩
  have hy_eq : y = fun j : ({0}ᶜ : Set (Fin 3 → ZMod 2)) ↦ 1 + j.1 0 := by
    ext j; simp [y, c, monomialFun_apply, indicatorExponent_apply]
  have hy_norm : hammingNorm y = 3 := by rw [hy_eq]; decide
  have hy_ne : y ≠ 0 := fun h ↦ by rw [h, hammingNorm_zero] at hy_norm; omega
  have hdist : hammingDist w y = 1 := hammingDist_add_single_one y p₀
  exact ⟨hy_mem, hy_ne, hy_norm,
    puncturedReedMullerDecode_eq_some_of_dist_lt (by decide) hy_mem (by rw [hdist]; decide)⟩

/-- Concrete $[7, 3, 4]_2$ shortened decoding witness: corrupting the nonzero shortened codeword
$y(x) = x_0$ (weight $4$, $3$ zeros) at a single nonzero coordinate is uniquely corrected by
`shortenedReedMullerDecode 1 3 _`. -/
theorem shortenedReedMullerDecode_zmod_two_one_three_some :
    let c : (Fin 3 → ZMod 2) → ZMod 2 := monomialFun (ZMod 2) (indicatorExponent {0})
    let y : ({0}ᶜ : Set (Fin 3 → ZMod 2)) → ZMod 2 := fun j ↦ c j.1
    let p₀ : ({0}ᶜ : Set (Fin 3 → ZMod 2)) := ⟨![1, 0, 0], by decide⟩
    let w : ({0}ᶜ : Set (Fin 3 → ZMod 2)) → ZMod 2 := y + Pi.single p₀ 1
    y ∈ shorten (reedMullerCode (ZMod 2) 1 3) ({0}ᶜ) ∧ y ≠ 0 ∧ hammingNorm y = 4 ∧
      shortenedReedMullerDecode 1 3 (by decide) w = some y := by
  intro c y p₀ w
  have hc_mem : c ∈ reedMullerCode (ZMod 2) 1 3 := monomialFun_indicator_mem (k := 1) (by decide)
  have hc0 : c 0 = 0 := by dsimp only [c]; simp [monomialFun_apply, indicatorExponent_apply]
  have hy_mem : y ∈ shorten (reedMullerCode (ZMod 2) 1 3) ({0}ᶜ) := by
    rw [← shortenAt_def, mem_shortenAt]; exact ⟨c, hc_mem, hc0, fun _ ↦ rfl⟩
  have hy_norm : hammingNorm y = 4 := by
    rw [hammingNorm_domRestrict_compl_zero hc0]
    simpa [c] using hammingNorm_monomialFun_indicatorExponent (m := 3) {0}
  have hy_ne : y ≠ 0 := fun h ↦ by rw [h, hammingNorm_zero] at hy_norm; omega
  have hdist : hammingDist w y = 1 := hammingDist_add_single_one y p₀
  exact ⟨hy_mem, hy_ne, hy_norm,
    shortenedReedMullerDecode_eq_some_of_dist_lt (by decide) hy_mem (by rw [hdist]; decide)⟩

end ConcreteWitnesses

end Coding
