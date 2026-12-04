module

public import PaperLib.RepresentationTheory.PadicGroups.IwahoriBruhatDecomposition
public import PaperLib.RepresentationTheory.PadicGroups.IwahoriHecke.ConvRelations

import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Double-Coset Basis, Length-Additive Convolution, and the Concrete Iwahori–Matsumoto Basis

Combining the Bruhat–Iwahori double-coset bijection and Schubert cardinality formulas of
`PaperLib.RepresentationTheory.PadicGroups.IwahoriBruhatDecomposition` with the reflection
quadratic and single-step convolution relations of
`PaperLib.RepresentationTheory.PadicGroups.IwahoriHecke.ConvRelations`, this module establishes
that the characteristic double-coset operators `PadicGroups.heckeConvT F ϖ R w` form an
`IwahoriMatsumotoBasis` of the concrete convolution algebra `PadicGroups.IwahoriConvHecke F n R`
at parameter `q = Nat.card 𝓀[F]` over any commutative ring `R`:

1. **Double-coset bijection and general degree formula**: the canonical equivalence
   `PadicGroups.heckeConvCosetEquiv` identifying `ExtendedAffineWeyl n` with
   `HeckeCoset (⊤) (iwahoriSubgroup F n) (iwahoriSubgroup F n)`, and the general degree identity
   `PadicGroups.heckeConvCoset_degree_eq` proving `(heckeConvCoset F ϖ w).degree = q^{ℓ(w)}` for
   all `w ∈ W̃_n`.
2. **Length-additive braid multiplication**: root-transvection conjugation bridges discharging the
   positivity hypotheses of `heckeConvT_simpleFiniteRefl_mul_of_conj_mem` and
   `heckeConvT_affineRefl_mul_of_conj_mem`, subadditivity `PadicGroups.iwahoriLength_mul_le`, and
   the general length-additive convolution law `PadicGroups.heckeConvT_mul_of_length_add`
   (`ℓ(w₁ * w₂) = ℓ(w₁) + ℓ(w₂) → T_{w₁} * T_{w₂} = T_{w₁ * w₂}`).
3. **Bundled `IwahoriMatsumotoBasis`**: the `R`-linear basis `PadicGroups.iwahoriConvBasis` and the
   bundled structure `PadicGroups.iwahoriConvMatsumotoBasis` on `IwahoriConvHecke F n R`.

## Main declarations

* `PadicGroups.heckeConvCosetEquiv`, `PadicGroups.heckeConvCoset_injective`,
  `PadicGroups.heckeConvCoset_surjective`, `PadicGroups.heckeConvCoset_eq_iff`
* `PadicGroups.heckeConvLeftQuotientEquiv`, `PadicGroups.heckeConvCoset_degree_eq`
* `PadicGroups.heckeConvT_simpleFiniteRefl_mul_of_length_succ`,
  `PadicGroups.heckeConvT_affineRefl_mul_of_length_succ`,
  `PadicGroups.heckeConvT_simple_mul_of_length_succ`,
  `PadicGroups.iwahoriLength_simple_mul_le`,
  `PadicGroups.heckeConvT_mul_of_length_add`
* `PadicGroups.iwahoriConvLinearEquiv`, `PadicGroups.iwahoriConvBasis`,
  `PadicGroups.iwahoriConvMatsumotoBasis`

## References

* N. Iwahori and H. Matsumoto (1965), *On some Bruhat decomposition and the structure of the
  Hecke rings of p-adic Chevalley groups*, Publ. Math. IHES 25, 5–48.
* D. Bump (1997), *Automorphic Forms and Representations*, Cambridge University Press,
  Sections 4.6–4.7.
-/

@[expose] public section

namespace PadicGroups

open Matrix ValuativeRel IsLocalRing DoubleCoset
open scoped Pointwise HeckeCosetModule

/-! ### 1. Bruhat–Iwahori Equivalence on `HeckeCoset` and General Degree Formula -/

section CosetBijectionAndDegree

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Canonical bijection between `ExtendedAffineWeyl n` and the Iwahori `HeckeCoset` carrier
`I_n(F) \ GL_n(F) / I_n(F)` induced by `w ↦ heckeConvCoset F ϖ w`. -/
noncomputable def heckeConvCosetEquiv {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ) (n : ℕ) :
    ExtendedAffineWeyl n ≃
      HeckeCoset (⊤ : Submonoid (Matrix.GeneralLinearGroup (Fin n) F))
        (iwahoriSubgroup F n) (iwahoriSubgroup F n) where
  toFun w := heckeConvCoset F ϖ w
  invFun D := iwahoriBruhatIndex F hϖ n (D.rep : Matrix.GeneralLinearGroup (Fin n) F)
  left_inv w := by
    have hmemDC :
        ((heckeConvCoset F ϖ w).rep : Matrix.GeneralLinearGroup (Fin n) F) ∈
          DoubleCoset.doubleCoset (monomialGL ϖ w)
            (iwahoriSubgroup F n : Set (Matrix.GeneralLinearGroup (Fin n) F))
            (iwahoriSubgroup F n) :=
      HeckeCoset.rep_mk_mem_doubleCoset (H₁ := iwahoriSubgroup F n)
        (H₂ := iwahoriSubgroup F n) ⟨monomialGL ϖ w, Submonoid.mem_top _⟩
    rw [← iwahoriDoubleCosetSet_eq_doubleCoset ϖ w] at hmemDC
    exact (iwahoriBruhatIndex_eq_iff F hϖ).mpr hmemDC
  right_inv D := by
    set w := iwahoriBruhatIndex F hϖ n (D.rep : Matrix.GeneralLinearGroup (Fin n) F)
    have hmem : (D.rep : Matrix.GeneralLinearGroup (Fin n) F) ∈ iwahoriDoubleCosetSet F ϖ w :=
      mem_iwahoriDoubleCosetSet_iwahoriBruhatIndex F hϖ n (D.rep : _)
    rcases hmem with ⟨h₁, hh₁, h₂, hh₂, heq⟩
    have hsymm :
        monomialGL ϖ w ∈
          DoubleCoset.doubleCoset (D.rep : Matrix.GeneralLinearGroup (Fin n) F)
            (iwahoriSubgroup F n : Set (Matrix.GeneralLinearGroup (Fin n) F))
            (iwahoriSubgroup F n) := by
      refine DoubleCoset.mem_doubleCoset.mpr
        ⟨h₁⁻¹, (iwahoriSubgroup F n).inv_mem hh₁,
         h₂⁻¹, (iwahoriSubgroup F n).inv_mem hh₂, ?_⟩
      rw [heq]
      group
    exact (HeckeCoset.mk_eq_mk_of_mem hsymm).trans (HeckeCoset.mk_rep D)

@[simp]
theorem heckeConvCosetEquiv_apply {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ) (n : ℕ)
    (w : ExtendedAffineWeyl n) :
    heckeConvCosetEquiv F hϖ n w = heckeConvCoset F ϖ w :=
  rfl

@[simp]
theorem heckeConvCosetEquiv_symm_apply {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ) (n : ℕ)
    (D : HeckeCoset (⊤ : Submonoid (Matrix.GeneralLinearGroup (Fin n) F))
      (iwahoriSubgroup F n) (iwahoriSubgroup F n)) :
    (heckeConvCosetEquiv F hϖ n).symm D =
      iwahoriBruhatIndex F hϖ n (D.rep : Matrix.GeneralLinearGroup (Fin n) F) :=
  rfl

/-- Injectivity of `w ↦ heckeConvCoset F ϖ w` for any uniformizer `ϖ`. -/
theorem heckeConvCoset_injective {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ) (n : ℕ) :
    Function.Injective (heckeConvCoset F ϖ (n := n)) :=
  (heckeConvCosetEquiv F hϖ n).injective

/-- Surjectivity of `w ↦ heckeConvCoset F ϖ w` onto all Iwahori double cosets of `GL_n(F)`. -/
theorem heckeConvCoset_surjective {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ) (n : ℕ) :
    Function.Surjective (heckeConvCoset F ϖ (n := n)) :=
  (heckeConvCosetEquiv F hϖ n).surjective

/-- Two extended affine Weyl elements yield the same Iwahori `HeckeCoset` iff they are equal. -/
theorem heckeConvCoset_eq_iff {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ) {n : ℕ}
    {w₁ w₂ : ExtendedAffineWeyl n} :
    heckeConvCoset F ϖ w₁ = heckeConvCoset F ϖ w₂ ↔ w₁ = w₂ :=
  (heckeConvCoset_injective F hϖ n).eq_iff

/-- Canonical equivalence between the left-coset slice `iwahoriDoubleCosetLeftQuotient F ϖ w` and
the `HeckeCoset.smulOrbit` of `monomialGL ϖ w` over `1`. -/
noncomputable def heckeConvLeftQuotientEquiv (ϖ : Fˣ) {n : ℕ} (w : ExtendedAffineWeyl n) :
    iwahoriDoubleCosetLeftQuotient F ϖ w ≃
      {q : HeckeCoset (⊤ : Submonoid (Matrix.GeneralLinearGroup (Fin n) F))
          ⊥ (iwahoriSubgroup F n) //
        q ∈ HeckeCoset.smulOrbit (iwahoriSubgroup F n)
          ⟨monomialGL ϖ w, Submonoid.mem_top _⟩ 1} := by
  classical
  let e : (Matrix.GeneralLinearGroup (Fin n) F ⧸ iwahoriSubgroup F n) ≃
      HeckeCoset (⊤ : Submonoid (Matrix.GeneralLinearGroup (Fin n) F))
        ⊥ (iwahoriSubgroup F n) :=
    Equiv.ofBijective
      (Quotient.lift
        (fun g : Matrix.GeneralLinearGroup (Fin n) F ↦
          HeckeCoset.mk ⊥ (iwahoriSubgroup F n) ⟨g, Submonoid.mem_top _⟩)
        (fun g₁ g₂ hrel ↦
          HeckeCoset.mk_bot_eq_mk_bot.mpr (QuotientGroup.leftRel_apply.mp hrel)))
      ⟨by
        rintro ⟨g₁⟩ ⟨g₂⟩ heq
        exact QuotientGroup.eq.mpr (HeckeCoset.mk_bot_eq_mk_bot.mp heq),
       fun q ↦ ⟨QuotientGroup.mk (q.rep : Matrix.GeneralLinearGroup (Fin n) F),
         HeckeCoset.mk_rep q⟩⟩
  refine Equiv.subtypeEquiv e fun x ↦ ?_
  refine Quotient.inductionOn x fun g ↦ ?_
  change (QuotientGroup.mk g : Matrix.GeneralLinearGroup (Fin n) F ⧸ iwahoriSubgroup F n) ∈
      iwahoriDoubleCosetLeftQuotient F ϖ w ↔
    HeckeCoset.mk ⊥ (iwahoriSubgroup F n) ⟨g, Submonoid.mem_top _⟩ ∈
      HeckeCoset.smulOrbit (iwahoriSubgroup F n)
        ⟨monomialGL ϖ w, Submonoid.mem_top _⟩ 1
  rw [mem_iwahoriDoubleCosetLeftQuotient_mk_iff, HeckeCoset.mk_bot_mem_smulOrbit_iff]
  change g ∈ iwahoriDoubleCosetSet F ϖ w ↔
    (1 : Matrix.GeneralLinearGroup (Fin n) F)⁻¹ * g ∈
      DoubleCoset.doubleCoset (monomialGL ϖ w)
        (iwahoriSubgroup F n : Set (Matrix.GeneralLinearGroup (Fin n) F))
        (iwahoriSubgroup F n)
  rw [inv_one, one_mul, ← iwahoriDoubleCosetSet_eq_doubleCoset ϖ w]

/-- General Schubert degree formula: for every uniformizer `ϖ` and `w ∈ ExtendedAffineWeyl n`,
`(heckeConvCoset F ϖ w).degree = (Nat.card 𝓀[F]) ^ (iwahoriLength w)`. -/
theorem heckeConvCoset_degree_eq {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ) {n : ℕ}
    (w : ExtendedAffineWeyl n) :
    (heckeConvCoset F ϖ w).degree = (Nat.card 𝓀[F]) ^ (iwahoriLength w) := by
  classical
  set D := heckeConvCoset F ϖ w
  set g : (⊤ : Submonoid (Matrix.GeneralLinearGroup (Fin n) F)) :=
    ⟨monomialGL ϖ w, Submonoid.mem_top _⟩
  have hdeg : D.degree = (HeckeCoset.smulOrbit (iwahoriSubgroup F n) g 1).card := by
    rw [← HeckeCoset.smulOrbit_congr_left 1 (HeckeCoset.mk_rep D),
      HeckeCoset.smulOrbit_card, HeckeCoset.degree_eq_card_decompQuotient]
  have hcard_orb :
      (HeckeCoset.smulOrbit (iwahoriSubgroup F n) g 1).card =
        Nat.card {q // q ∈ HeckeCoset.smulOrbit (iwahoriSubgroup F n) g 1} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hdeg, hcard_orb, ← Nat.card_congr (heckeConvLeftQuotientEquiv F ϖ w),
    iwahoriDoubleCosetLeftQuotient_natCard F hϖ w]

end CosetBijectionAndDegree

/-! ### 2. Length-Additive Convolution Multiplication across `ExtendedAffineWeyl n` -/

section LengthAdditiveConvolution

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Identification of `glTransv` on `(i, i + 1)` with `affineRootTransvection` at
`simpleFiniteRoot i hi`. -/
theorem glTransv_eq_affineRootTransvection_simple (ϖ : Fˣ) {n : ℕ}
    (i : Fin n) (hi : i.val + 1 < n) (c : 𝒪[F]) :
    glTransv F i ⟨i.val + 1, hi⟩ (Fin.ne_of_lt (Nat.lt_succ_self i.val)) c =
      affineRootTransvection ϖ (simpleFiniteRoot i hi) (c : F) := by
  apply Units.ext
  ext a b
  rw [glTransv_def, TauCeti.coe_transvectionUnit_eq_one_add_single]
  change (1 + Matrix.single i ⟨i.val + 1, hi⟩ (c : F) : Matrix (Fin n) (Fin n) F) a b =
    Matrix.transvection (simpleFiniteRoot i hi).row (simpleFiniteRoot i hi).col
      ((c : F) * (ϖ : F) ^ (simpleFiniteRoot i hi).height) a b
  rw [Matrix.transvection, simpleFiniteRoot_row, simpleFiniteRoot_col,
    simpleFiniteRoot_height, zpow_zero, mul_one]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Identification of `glAffineRootTransv` with `affineRootTransvection` at
`lowestAffineRoot n hn`. -/
theorem glAffineRootTransv_eq_affineRootTransvection_lowest (ϖ : Fˣ) {n : ℕ}
    (hn : 2 ≤ n) (c : 𝒪[F]) :
    glAffineRootTransv F ϖ hn c =
      affineRootTransvection ϖ (lowestAffineRoot n hn) (c : F) := by
  apply Units.ext
  ext a b
  have hne : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  change ((TauCeti.transvectionUnit hne ((c : F) * (ϖ : F))).1 : Matrix (Fin n) (Fin n) F) a b =
    Matrix.transvection (lowestAffineRoot n hn).row (lowestAffineRoot n hn).col
      ((c : F) * (ϖ : F) ^ (lowestAffineRoot n hn).height) a b
  rw [TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.transvection,
    lowestAffineRoot_row, lowestAffineRoot_col, lowestAffineRoot_height, zpow_one]

/-- Single-step convolution law for finite simple reflections: if
`iwahoriLength (simpleFiniteRefl i hi * w) = iwahoriLength w + 1`, then
`T_{s_i} * T_w = T_{s_i * w}`. -/
theorem heckeConvT_simpleFiniteRefl_mul_of_length_succ {ϖ : Fˣ}
    (hϖ : TauCeti.IsUniformizer F ϖ) (R : Type*) [CommRing R] {n : ℕ}
    (i : Fin n) (hi : i.val + 1 < n) (w : ExtendedAffineWeyl n)
    (hlen : iwahoriLength (simpleFiniteRefl i hi * w) = iwahoriLength w + 1) :
    heckeConvT F ϖ R (simpleFiniteRefl i hi) * heckeConvT F ϖ R w =
      heckeConvT F ϖ R (simpleFiniteRefl i hi * w) := by
  have hpos : IsPositiveAffineRoot (affineRootAct w⁻¹ (simpleFiniteRoot i hi)) := by
    by_contra hneg
    have hdec := iwahoriLength_simpleFiniteRefl_mul_add_one_of_neg i hi hneg
    omega
  refine heckeConvT_simpleFiniteRefl_mul_of_conj_mem F ϖ R i hi w (fun c ↦ ?_) ?_
  · rw [glTransv_eq_affineRootTransvection_simple F ϖ i hi c]
    have hconj :
        (monomialGL ϖ w)⁻¹ *
            affineRootTransvection ϖ (simpleFiniteRoot i hi) (c : F) *
            monomialGL ϖ w =
          affineRootTransvection ϖ (affineRootAct w⁻¹ (simpleFiniteRoot i hi)) (c : F) := by
      have hw_inv : (monomialGL ϖ w)⁻¹ = monomialGL ϖ w⁻¹ := (map_inv (monomialGL ϖ) w).symm
      have hw_inv_inv : monomialGL ϖ w = (monomialGL ϖ w⁻¹)⁻¹ := by
        rw [← hw_inv, inv_inv]
      conv_lhs =>
        rw [hw_inv]
        arg 2
        rw [hw_inv_inv]
      exact monomialGL_conj_affineRootTransvection ϖ w⁻¹ (simpleFiniteRoot i hi) (c : F)
    rw [hconj]
    exact affineRootTransvection_mem_iwahoriSubgroup F hϖ hpos c
  · rw [heckeConvCoset_degree_eq F hϖ, heckeConvCoset_degree_eq F hϖ, hlen, pow_succ']

/-- Single-step convolution law for the lowest-alcove affine reflection: if
`iwahoriLength (affineRefl n hn * w) = iwahoriLength w + 1`, then
`T_{s_0} * T_w = T_{s_0 * w}`. -/
theorem heckeConvT_affineRefl_mul_of_length_succ {ϖ : Fˣ}
    (hϖ : TauCeti.IsUniformizer F ϖ) (R : Type*) [CommRing R] {n : ℕ}
    (hn : 2 ≤ n) (w : ExtendedAffineWeyl n)
    (hlen : iwahoriLength (affineRefl n hn * w) = iwahoriLength w + 1) :
    heckeConvT F ϖ R (affineRefl n hn) * heckeConvT F ϖ R w =
      heckeConvT F ϖ R (affineRefl n hn * w) := by
  have hpos : IsPositiveAffineRoot (affineRootAct w⁻¹ (lowestAffineRoot n hn)) := by
    by_contra hneg
    have hdec := iwahoriLength_affineRefl_mul_add_one_of_neg n hn hneg
    omega
  refine heckeConvT_affineRefl_mul_of_conj_mem F hϖ R hn w (fun c ↦ ?_) ?_
  · rw [glAffineRootTransv_eq_affineRootTransvection_lowest F ϖ hn c]
    have hconj :
        (monomialGL ϖ w)⁻¹ *
            affineRootTransvection ϖ (lowestAffineRoot n hn) (c : F) *
            monomialGL ϖ w =
          affineRootTransvection ϖ (affineRootAct w⁻¹ (lowestAffineRoot n hn)) (c : F) := by
      have hw_inv : (monomialGL ϖ w)⁻¹ = monomialGL ϖ w⁻¹ := (map_inv (monomialGL ϖ) w).symm
      have hw_inv_inv : monomialGL ϖ w = (monomialGL ϖ w⁻¹)⁻¹ := by
        rw [← hw_inv, inv_inv]
      conv_lhs =>
        rw [hw_inv]
        arg 2
        rw [hw_inv_inv]
      exact monomialGL_conj_affineRootTransvection ϖ w⁻¹ (lowestAffineRoot n hn) (c : F)
    rw [hconj]
    exact affineRootTransvection_mem_iwahoriSubgroup F hϖ hpos c
  · rw [heckeConvCoset_degree_eq F hϖ, heckeConvCoset_degree_eq F hϖ, hlen, pow_succ']

/-- Unified single-step convolution law for any simple affine reflection `s`
(`IsSimpleAffineRefl s`) with `iwahoriLength (s * w) = iwahoriLength w + 1`. -/
theorem heckeConvT_simple_mul_of_length_succ {ϖ : Fˣ}
    (hϖ : TauCeti.IsUniformizer F ϖ) (R : Type*) [CommRing R] {n : ℕ}
    {s : ExtendedAffineWeyl n} (hs : IsSimpleAffineRefl s) (w : ExtendedAffineWeyl n)
    (hlen : iwahoriLength (s * w) = iwahoriLength w + 1) :
    heckeConvT F ϖ R s * heckeConvT F ϖ R w = heckeConvT F ϖ R (s * w) := by
  rcases hs with ⟨i, hi, rfl⟩ | ⟨hn, rfl⟩
  · exact heckeConvT_simpleFiniteRefl_mul_of_length_succ F hϖ R i hi w hlen
  · exact heckeConvT_affineRefl_mul_of_length_succ F hϖ R hn w hlen

/-- Left-multiplying by any simple affine reflection increases `iwahoriLength` by at most `1`. -/
theorem iwahoriLength_simple_mul_le {n : ℕ} {s : ExtendedAffineWeyl n}
    (hs : IsSimpleAffineRefl s) (w : ExtendedAffineWeyl n) :
    iwahoriLength (s * w) ≤ iwahoriLength w + 1 := by
  rcases hs with ⟨i, hi, rfl⟩ | ⟨hn, rfl⟩
  · rw [iwahoriLength_simpleFiniteRefl_mul]
    split_ifs
    · exact le_rfl
    · omega
  · rw [iwahoriLength_affineRefl_mul]
    split_ifs
    · exact le_rfl
    · omega

/-- **Length-Additive Convolution Theorem**: for any non-archimedean local field `F`, uniformizer
`ϖ`, commutative ring `R`, and `w₁, w₂ ∈ ExtendedAffineWeyl n`, if
`iwahoriLength (w₁ * w₂) = iwahoriLength w₁ + iwahoriLength w₂`, then
`heckeConvT F ϖ R w₁ * heckeConvT F ϖ R w₂ = heckeConvT F ϖ R (w₁ * w₂)`. -/
theorem heckeConvT_mul_of_length_add {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ)
    (R : Type*) [CommRing R] {n : ℕ} (w₁ w₂ : ExtendedAffineWeyl n)
    (hadd : iwahoriLength (w₁ * w₂) = iwahoriLength w₁ + iwahoriLength w₂) :
    heckeConvT F ϖ R w₁ * heckeConvT F ϖ R w₂ = heckeConvT F ϖ R (w₁ * w₂) := by
  by_cases hn0 : n = 0
  · subst hn0
    have hw₁ : w₁ = 1 := by
      apply ExtendedAffineWeyl.ext
      · funext i
        exact Fin.elim0 i
      · exact Subsingleton.elim _ _
    have hw₂ : w₂ = 1 := by
      apply ExtendedAffineWeyl.ext
      · funext i
        exact Fin.elim0 i
      · exact Subsingleton.elim _ _
    rw [hw₁, hw₂, mul_one, heckeConvT_one, mul_one]
  · have _ : NeZero n := ⟨hn0⟩
    suffices h : ∀ k : ℕ, ∀ u v : ExtendedAffineWeyl n,
        iwahoriLength u = k →
        iwahoriLength (u * v) = iwahoriLength u + iwahoriLength v →
        heckeConvT F ϖ R u * heckeConvT F ϖ R v = heckeConvT F ϖ R (u * v) from
      h (iwahoriLength w₁) w₁ w₂ rfl hadd
    intro k
    induction k with
    | zero =>
        intro u v hu0 _
        obtain ⟨r, rfl⟩ := (iwahoriLength_eq_zero_iff_exists_omegaShift_zpow u).mp hu0
        exact (heckeConvT_omegaShift_zpow_mul F hϖ R r v).symm
    | succ m ih =>
        intro u v hum huv
        have hpos : 0 < iwahoriLength u := by omega
        obtain ⟨s, hs, hdesc⟩ := iwahoriLength_exists_simple_descent_of_pos hpos
        set u' := s * u
        have hu'_len : iwahoriLength u' = m := by omega
        have hsu' : s * u' = u := by
          dsimp [u']
          rw [← mul_assoc, mul_self_of_isSimpleAffineRefl hs, one_mul]
        have hsu'_len : iwahoriLength (s * u') = iwahoriLength u' + 1 := by
          rw [hsu']
          omega
        have hle₁ : iwahoriLength (u * v) ≤ iwahoriLength (u' * v) + 1 := by
          rw [← hsu', mul_assoc]
          exact iwahoriLength_simple_mul_le hs (u' * v)
        have hle₂ : iwahoriLength (u' * v) ≤ iwahoriLength u' + iwahoriLength v :=
          iwahoriLength_mul_le u' v
        have hu'v_add : iwahoriLength (u' * v) = iwahoriLength u' + iwahoriLength v := by
          omega
        have hsu'v_len : iwahoriLength (s * (u' * v)) = iwahoriLength (u' * v) + 1 := by
          rw [← mul_assoc, hsu']
          omega
        have hTs_u' : heckeConvT F ϖ R s * heckeConvT F ϖ R u' = heckeConvT F ϖ R u := by
          rw [heckeConvT_simple_mul_of_length_succ F hϖ R hs u' hsu'_len, hsu']
        have hTu'_v : heckeConvT F ϖ R u' * heckeConvT F ϖ R v = heckeConvT F ϖ R (u' * v) :=
          ih u' v hu'_len hu'v_add
        have hTs_u'v :
            heckeConvT F ϖ R s * heckeConvT F ϖ R (u' * v) = heckeConvT F ϖ R (u * v) := by
          rw [heckeConvT_simple_mul_of_length_succ F hϖ R hs (u' * v) hsu'v_len,
            ← mul_assoc, hsu']
        calc
          heckeConvT F ϖ R u * heckeConvT F ϖ R v
            = (heckeConvT F ϖ R s * heckeConvT F ϖ R u') * heckeConvT F ϖ R v := by rw [hTs_u']
          _ = heckeConvT F ϖ R s * (heckeConvT F ϖ R u' * heckeConvT F ϖ R v) := by rw [mul_assoc]
          _ = heckeConvT F ϖ R s * heckeConvT F ϖ R (u' * v) := by rw [hTu'_v]
          _ = heckeConvT F ϖ R (u * v) := hTs_u'v

end LengthAdditiveConvolution

/-! ### 3. `R`-Linear Basis and Bundled `IwahoriMatsumotoBasis` on `IwahoriConvHecke` -/

section ConcreteMatsumotoBasis

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Canonical `R`-linear equivalence `IwahoriConvHecke F n R ≃ₗ[R] (ExtendedAffineWeyl n →₀ R)`
sending `f` to `w ↦ f (heckeConvCoset F ϖ w)`. -/
noncomputable def iwahoriConvLinearEquiv {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ)
    (R : Type*) [CommRing R] (n : ℕ) :
    IwahoriConvHecke F n R ≃ₗ[R] (ExtendedAffineWeyl n →₀ R) :=
  (LinearEquiv.symm
    { toFun := HeckeCosetModule.of
      invFun := HeckeCosetModule.of.symm
      left_inv := HeckeCosetModule.of.left_inv
      right_inv := HeckeCosetModule.of.right_inv
      map_add' := fun f g ↦ by
        ext D
        rw [HeckeCosetModule.of_apply, Finsupp.add_apply, HeckeCosetModule.add_apply,
          HeckeCosetModule.of_apply, HeckeCosetModule.of_apply]
      map_smul' := fun r f ↦ by
        ext D
        rw [RingHom.id_apply, HeckeCosetModule.of_apply, Finsupp.smul_apply, smul_eq_mul,
          HeckeCosetModule.smul_apply, HeckeCosetModule.of_apply] }).trans
    (Finsupp.domLCongr (heckeConvCosetEquiv F hϖ n).symm)

/-- The Iwahori–Matsumoto `R`-linear basis `w ↦ heckeConvT F ϖ R w` of `IwahoriConvHecke F n R`. -/
noncomputable def iwahoriConvBasis {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ)
    (R : Type*) [CommRing R] (n : ℕ) :
    Module.Basis (ExtendedAffineWeyl n) R (IwahoriConvHecke F n R) :=
  Module.Basis.ofRepr (iwahoriConvLinearEquiv F hϖ R n)

@[simp]
theorem iwahoriConvBasis_apply {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ)
    (R : Type*) [CommRing R] (n : ℕ) (w : ExtendedAffineWeyl n) :
    iwahoriConvBasis F hϖ R n w = heckeConvT F ϖ R w := by
  classical
  ext D
  unfold iwahoriConvBasis iwahoriConvLinearEquiv
  change HeckeCosetModule.of
      ((Finsupp.domLCongr (heckeConvCosetEquiv F hϖ n).symm).symm (Finsupp.single w 1)) D =
    heckeConvT F ϖ R w D
  rw [HeckeCosetModule.of_apply, Finsupp.domLCongr_symm, Finsupp.domLCongr_apply,
    Equiv.symm_symm, Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain,
    Finsupp.mapDomain_single, heckeConvCosetEquiv_apply, heckeConvT_def,
    HeckeCosetModule.single_apply, Finsupp.single_apply]

@[simp]
theorem iwahoriConvBasis_repr_apply {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ)
    (R : Type*) [CommRing R] (n : ℕ) (f : IwahoriConvHecke F n R) (w : ExtendedAffineWeyl n) :
    (iwahoriConvBasis F hϖ R n).repr f w = f (heckeConvCoset F ϖ w) := by
  unfold iwahoriConvBasis iwahoriConvLinearEquiv
  change (Finsupp.domLCongr (heckeConvCosetEquiv F hϖ n).symm) (HeckeCosetModule.of.symm f) w =
    f (heckeConvCoset F ϖ w)
  rw [Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain,
    Finsupp.mapDomain_equiv_apply, Equiv.symm_symm, heckeConvCosetEquiv_apply]
  change (HeckeCosetModule.of (HeckeCosetModule.of.symm f)) (heckeConvCoset F ϖ w) =
    f (heckeConvCoset F ϖ w)
  rw [Equiv.apply_symm_apply]

/-- **Concrete `IwahoriMatsumotoBasis` Instance**: over any non-archimedean local field `F` with
uniformizer `ϖ` and any commutative ring `R`, the characteristic double-coset operators
`w ↦ heckeConvT F ϖ R w` equip `IwahoriConvHecke F n R` with an `IwahoriMatsumotoBasis` at
parameter `q = (Nat.card 𝓀[F] : R)`. -/
noncomputable def iwahoriConvMatsumotoBasis {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ)
    (R : Type*) [CommRing R] (n : ℕ) :
    IwahoriMatsumotoBasis R (Nat.card 𝓀[F]) n (IwahoriConvHecke F n R) where
  basis := iwahoriConvBasis F hϖ R n
  basis_one := by
    rw [iwahoriConvBasis_apply, heckeConvT_one]
  mul_of_length_add w₁ w₂ hadd := by
    rw [iwahoriConvBasis_apply, iwahoriConvBasis_apply, iwahoriConvBasis_apply]
    exact heckeConvT_mul_of_length_add F hϖ R w₁ w₂ hadd
  quadratic_finite i hi := by
    rw [iwahoriConvBasis_apply]
    exact heckeConvT_quadratic_finite F ϖ R i hi
  quadratic_affine hn := by
    rw [iwahoriConvBasis_apply]
    exact heckeConvT_quadratic_affine F hϖ R hn

@[simp]
theorem iwahoriConvMatsumotoBasis_basis_apply {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ)
    (R : Type*) [CommRing R] (n : ℕ) (w : ExtendedAffineWeyl n) :
    (iwahoriConvMatsumotoBasis F hϖ R n).basis w = heckeConvT F ϖ R w :=
  iwahoriConvBasis_apply F hϖ R n w

end ConcreteMatsumotoBasis

end PadicGroups
