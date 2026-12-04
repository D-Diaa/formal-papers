module

public import PaperLib.FieldTheory.Galois.ArtinSchreier
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IsSepClosed
public import TauCeti.FieldTheory.ArtinSchreier.Additive

import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Trace.Basic

/-!
# Additive Hilbert's Theorem 90, Cyclic `p`-Extensions, and Artin–Schreier Duality

This module bridges `TauCeti.FieldTheory.ArtinSchreier.Basic`,
`TauCeti.FieldTheory.ArtinSchreier.Additive`, `PaperLib.Algebra.CharP.ArtinSchreier`, and
`PaperLib.FieldTheory.Galois.ArtinSchreier` to establish five pillars of Artin–Schreier Galois
theory:

1. **Prime-field kernel of `℘(x) = x ^ p - x` and additive-polynomial bridge**:
   identifies `(ExpChar.artinSchreierHom K p).ker` with the prime additive subgroup
   `primeFieldAddSubgroup K p = (ZMod.castHom dvd_rfl K).range.toAddSubgroup`, packages the
   additive equivalence `artinSchreierKerAddEquivZMod : ker ≃+ ZMod p`, computes
   `(primeFieldAddSubgroup K p).additivePolynomial = X ^ p - X`, and bridges
   `AddSubgroup.artinSchreierTranslationHom` with `TauCeti.ArtinSchreier.translationHom`.
2. **Irreducible-vs-completely-split dichotomy for `X ^ p - X - a`**:
   equivalences between splitting, membership in `(ExpChar.artinSchreierHom K p).range`,
   existence of a root in `K`, irreducibility, and non-vanishing in `Field.ArtinSchreierCoker K p`,
   culminating in the exclusive dichotomy `artinSchreierPoly_irred_or_splits_bridge`.
3. **Additive Hilbert's Theorem 90 and cyclic `p`-extension classification**:
   defines `galDiffLinearMap K L σ : L →ₗ[K] L` (`x ↦ σ x - x`), proves `additiveHilbert90_cyclic`
   for arbitrary finite cyclic Galois extensions in any characteristic via
   `IsGalois.exists_normalBasis_trace_eq_one`, establishes exactness
   `additiveHilbert90_cyclicP_exact` for cyclic degree-`p` extensions in characteristic `p`, and
   classifies degree-`p` Galois extensions and `Multiplicative (ZMod p)`-Galois extensions as
   Artin–Schreier extensions (`exists_artinSchreier_gen_of_finrank_eq_prime`,
   `exists_artinSchreier_gen_of_gal_equiv_zmod`).
4. **Artin–Schreier duality**:
   defines `IsFiniteElemAbelianPExt K Ω p E`, `artinSchreierField K Ω p W`, and
   `artinSchreierSubspace K Ω p E`, and constructs the order isomorphism
   `elementaryAbelianPSubgroupsBijection` between finite-dimensional `(ZMod p)`-subspaces of
   `Field.ArtinSchreierCoker K p` and finite elementary abelian `p`-extensions of `K` inside a
   separably closed field `Ω`, together with degree (`p ^ dim W`) and Galois-group
   (`Fin (dim W) → Multiplicative (ZMod p)`) identifications.
5. **Non-vacuity witnesses**:
   explicit positive and negative witnesses for `IsFiniteElemAbelianPExt` over `ZMod 2`
   (including `⊥`, a degree-`2` Artin–Schreier extension in `AlgebraicClosure (ZMod 2)`, and
   failure of exponent `2` on `GaloisField 2 4`) and the dichotomy witness over `ZMod 2`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `PaperLib.FieldTheory.ArtinSchreierInterop.artinSchreierOp_addMonoidHom_ker_eq_zmodP`,
  `PaperLib.FieldTheory.ArtinSchreierInterop.artinSchreierKerAddEquivZMod`,
  `PaperLib.FieldTheory.ArtinSchreierInterop.primeFieldAddSubgroup`,
  `PaperLib.FieldTheory.ArtinSchreierInterop.additivePolynomial_primeFieldAddSubgroup`,
  `PaperLib.FieldTheory.ArtinSchreierInterop.artinSchreierTranslationHom_primeField_eq`
* `PaperLib.FieldTheory.ArtinSchreierInterop.artinSchreierPoly_splits_iff_mem_range`,
  `PaperLib.FieldTheory.ArtinSchreierInterop.artinSchreierPoly_irred_iff_notMem_range`,
  `PaperLib.FieldTheory.ArtinSchreierInterop.artinSchreierPoly_irred_or_splits_bridge`
* `PaperLib.FieldTheory.ArtinSchreierInterop.galDiffLinearMap`,
  `PaperLib.FieldTheory.ArtinSchreierInterop.additiveHilbert90_cyclic`,
  `PaperLib.FieldTheory.ArtinSchreierInterop.additiveHilbert90_cyclicP_exact`,
  `PaperLib.FieldTheory.ArtinSchreierInterop.exists_artinSchreier_gen_of_finrank_eq_prime`,
  `PaperLib.FieldTheory.ArtinSchreierInterop.exists_artinSchreier_gen_of_gal_equiv_zmod`
* `PaperLib.FieldTheory.ArtinSchreierInterop.IsFiniteElemAbelianPExt`,
  `PaperLib.FieldTheory.ArtinSchreierInterop.artinSchreierField`,
  `PaperLib.FieldTheory.ArtinSchreierInterop.artinSchreierSubspace`,
  `PaperLib.FieldTheory.ArtinSchreierInterop.elementaryAbelianPSubgroupsBijection`,
  `PaperLib.FieldTheory.ArtinSchreierInterop.finrank_elementaryAbelianPSubgroupsBijection`,
  `PaperLib.FieldTheory.ArtinSchreierInterop.gal_elementaryAbelianPSubgroupsBijection`
* `PaperLib.FieldTheory.ArtinSchreierInterop.isFiniteElemAbelianPExt_bot_zmod_two`,
  `PaperLib.FieldTheory.ArtinSchreierInterop.exists_nontrivial_isFiniteElemAbelianPExt_zmod_two`,
  `PaperLib.FieldTheory.ArtinSchreierInterop.not_isFiniteElemAbelianPExt_galoisField_two_four`
-/

public section

open Polynomial IntermediateField

namespace PaperLib.FieldTheory.ArtinSchreierInterop

/-! ### 1. Kernel `𝔽_p` of `℘(x) = x ^ p - x` and Additive-Polynomial Bridge -/

section KernelAndAdditiveBridge

variable (K : Type*) [Field K] (p : ℕ) [CharP K p]

/-- The prime-field additive subgroup `(ZMod.castHom (dvd_rfl : p ∣ p) K).range.toAddSubgroup`
inside a field `K` of characteristic `p`. -/
def primeFieldAddSubgroup : AddSubgroup K :=
  (ZMod.castHom (dvd_rfl : p ∣ p) K).range.toAddSubgroup

/-- Definitional unfolding of `primeFieldAddSubgroup`. -/
theorem primeFieldAddSubgroup_def :
    primeFieldAddSubgroup K p = (ZMod.castHom (dvd_rfl : p ∣ p) K).range.toAddSubgroup := by rfl

variable [Fact p.Prime]

/-- The additive kernel of `ExpChar.artinSchreierHom K p` is the prime subfield additive
subgroup `(ZMod.castHom (dvd_rfl : p ∣ p) K).range.toAddSubgroup`. -/
theorem artinSchreierOp_addMonoidHom_ker_eq_zmodP :
    (ExpChar.artinSchreierHom K p).ker =
      (ZMod.castHom (dvd_rfl : p ∣ p) K).range.toAddSubgroup := by
  rw [← ExpChar.iterateArtinSchreierHom_one, ExpChar.ker_iterateArtinSchreierHom,
    ExpChar.frobeniusFixedSubring_one_eq_range_castHom]

variable {K} in
/-- An element lies in `(ExpChar.artinSchreierHom K p).ker` iff it is `ZMod.cast c` for some
`c : ZMod p`. -/
theorem mem_ker_artinSchreierHom_iff_exists_zmod (x : K) :
    x ∈ (ExpChar.artinSchreierHom K p).ker ↔ ∃ c : ZMod p, x = (ZMod.cast c : K) := by
  rw [artinSchreierOp_addMonoidHom_ker_eq_zmodP, Subring.mem_toAddSubgroup, RingHom.mem_range]
  simp [ZMod.castHom_apply, eq_comm]

variable {K} in
/-- `ExpChar.artinSchreierHom K p x = 0` iff `x = ZMod.cast c` for some `c : ZMod p`. -/
theorem artinSchreierHom_eq_zero_iff_exists_zmod (x : K) :
    ExpChar.artinSchreierHom K p x = 0 ↔ ∃ c : ZMod p, x = (ZMod.cast c : K) := by
  rw [← AddMonoidHom.mem_ker, mem_ker_artinSchreierHom_iff_exists_zmod]

variable {K} in
/-- Two elements have the same Artin–Schreier image iff they differ by a prime-field element. -/
theorem artinSchreierHom_eq_iff_exists_zmod (x y : K) :
    ExpChar.artinSchreierHom K p x = ExpChar.artinSchreierHom K p y ↔
      ∃ c : ZMod p, x = y + (ZMod.cast c : K) := by
  rw [← sub_eq_zero, ← map_sub, artinSchreierHom_eq_zero_iff_exists_zmod]
  exact exists_congr fun c ↦ sub_eq_iff_eq_add'

/-- Canonical additive equivalence `(ExpChar.artinSchreierHom K p).ker ≃+ ZMod p`. -/
noncomputable def artinSchreierKerAddEquivZMod :
    (ExpChar.artinSchreierHom K p).ker ≃+ ZMod p where
  toFun x := (ExpChar.frobeniusFixedSubringOneEquivZMod K p).symm
    ⟨x.1, by
      rw [← Subring.mem_toAddSubgroup, ← ExpChar.ker_iterateArtinSchreierHom,
        ExpChar.iterateArtinSchreierHom_one]; exact x.2⟩
  invFun c := ⟨(ZMod.cast c : K), (mem_ker_artinSchreierHom_iff_exists_zmod p _).mpr ⟨c, rfl⟩⟩
  left_inv x := by
    ext
    change (ZMod.cast ((ExpChar.frobeniusFixedSubringOneEquivZMod K p).symm ⟨x.1, _⟩) : K) = x.1
    rw [← ZMod.castHom_apply (h := dvd_rfl),
      ← ExpChar.coe_frobeniusFixedSubringOneEquivZMod_apply, RingEquiv.apply_symm_apply]
  right_inv c := ExpChar.frobeniusFixedSubringOneEquivZMod_symm_cast K p c _
  map_add' x y := by rw [← map_add (ExpChar.frobeniusFixedSubringOneEquivZMod K p).symm]; rfl

/-- Definitional evaluation of `artinSchreierKerAddEquivZMod` as a function. -/
theorem artinSchreierKerAddEquivZMod_def :
    (artinSchreierKerAddEquivZMod K p : (ExpChar.artinSchreierHom K p).ker → ZMod p) =
      fun x ↦ (ExpChar.frobeniusFixedSubringOneEquivZMod K p).symm
        ⟨x.1, by
          rw [← Subring.mem_toAddSubgroup, ← ExpChar.ker_iterateArtinSchreierHom,
            ExpChar.iterateArtinSchreierHom_one]; exact x.2⟩ := by rfl

/-- Pointwise evaluation of `artinSchreierKerAddEquivZMod` via
`ExpChar.frobeniusFixedSubringOneEquivZMod`. -/
theorem artinSchreierKerAddEquivZMod_apply (x : (ExpChar.artinSchreierHom K p).ker) :
    artinSchreierKerAddEquivZMod K p x =
      (ExpChar.frobeniusFixedSubringOneEquivZMod K p).symm
        ⟨x.1, by
          rw [← Subring.mem_toAddSubgroup, ← ExpChar.ker_iterateArtinSchreierHom,
            ExpChar.iterateArtinSchreierHom_one]; exact x.2⟩ := by rfl

/-- Coercion to `K` of `(artinSchreierKerAddEquivZMod K p).symm c` equals `ZMod.cast c`. -/
@[simp, grind =]
theorem artinSchreierKerAddEquivZMod_symm_apply (c : ZMod p) :
    ((artinSchreierKerAddEquivZMod K p).symm c : K) = (ZMod.cast c : K) := by rfl

/-- Casting `artinSchreierKerAddEquivZMod K p x` back into `K` recovers `x.1`. -/
@[simp, grind =]
theorem zmodCast_artinSchreierKerAddEquivZMod
    (x : (ExpChar.artinSchreierHom K p).ker) :
    (ZMod.cast (artinSchreierKerAddEquivZMod K p x) : K) = x.1 := by
  obtain ⟨c, hc⟩ := (mem_ker_artinSchreierHom_iff_exists_zmod p x.1).mp x.2
  have hx : x = (artinSchreierKerAddEquivZMod K p).symm c := by
    ext
    simp [hc]
  rw [hx, AddEquiv.apply_symm_apply, artinSchreierKerAddEquivZMod_symm_apply]

/-- The additive kernel of `ExpChar.artinSchreierHom K p` has cardinality `p`. -/
theorem natCard_ker_artinSchreierHom :
    Nat.card (ExpChar.artinSchreierHom K p).ker = p := by
  rw [Nat.card_congr (artinSchreierKerAddEquivZMod K p).toEquiv, Nat.card_zmod]

/-- `primeFieldAddSubgroup K p` coincides with `(ExpChar.artinSchreierHom K p).ker`. -/
theorem primeFieldAddSubgroup_eq_ker_artinSchreierHom :
    primeFieldAddSubgroup K p = (ExpChar.artinSchreierHom K p).ker := by
  rw [primeFieldAddSubgroup_def, artinSchreierOp_addMonoidHom_ker_eq_zmodP]

variable {K} in
/-- Membership characterization for `primeFieldAddSubgroup K p`. -/
@[grind =]
theorem mem_primeFieldAddSubgroup_iff (x : K) :
    x ∈ primeFieldAddSubgroup K p ↔ ∃ c : ZMod p, x = (ZMod.cast c : K) := by
  rw [primeFieldAddSubgroup_eq_ker_artinSchreierHom, mem_ker_artinSchreierHom_iff_exists_zmod]

/-- Canonical additive equivalence `primeFieldAddSubgroup K p ≃+ ZMod p`. -/
noncomputable def primeFieldAddEquivZMod : primeFieldAddSubgroup K p ≃+ ZMod p :=
  (AddEquiv.addSubgroupCongr (primeFieldAddSubgroup_eq_ker_artinSchreierHom K p)).trans
    (artinSchreierKerAddEquivZMod K p)

/-- Coercion of `(primeFieldAddEquivZMod K p).symm c` to `K` is `ZMod.cast c`. -/
@[simp, grind =]
theorem primeFieldAddEquivZMod_symm_apply (c : ZMod p) :
    ((primeFieldAddEquivZMod K p).symm c : K) = (ZMod.cast c : K) := by
  simp [primeFieldAddEquivZMod]

/-- Casting `primeFieldAddEquivZMod K p x` back into `K` recovers `x.1`. -/
@[simp, grind =]
theorem zmodCast_primeFieldAddEquivZMod (x : primeFieldAddSubgroup K p) :
    (ZMod.cast (primeFieldAddEquivZMod K p x) : K) = x.1 := by
  simp [primeFieldAddEquivZMod]

/-- `primeFieldAddSubgroup K p` is finite. -/
theorem finite_primeFieldAddSubgroup : Finite (primeFieldAddSubgroup K p) :=
  Finite.of_equiv (ZMod p) (primeFieldAddEquivZMod K p).toEquiv.symm

/-- `primeFieldAddSubgroup K p` has cardinality `p`. -/
theorem natCard_primeFieldAddSubgroup : Nat.card (primeFieldAddSubgroup K p) = p := by
  rw [Nat.card_congr (primeFieldAddEquivZMod K p).toEquiv, Nat.card_zmod]

/-- The additive polynomial of `primeFieldAddSubgroup K p` is `X ^ p - X`. -/
theorem additivePolynomial_primeFieldAddSubgroup [Fintype (primeFieldAddSubgroup K p)] :
    (primeFieldAddSubgroup K p).additivePolynomial = X ^ p - X := by
  rw [AddSubgroup.additivePolynomial_eq_prod]
  let e : primeFieldAddSubgroup K p ≃ ZMod p := (primeFieldAddEquivZMod K p).toEquiv
  have hprod :
      ∏ c : primeFieldAddSubgroup K p, (X - C (c : K)) =
        ∏ c : ZMod p, (X - C (ZMod.cast c : K)) := by
    refine Fintype.prod_equiv e _ (fun c : ZMod p ↦ (X - C (ZMod.cast c : K))) fun x ↦ ?_
    simp [e]
  have h0 : aeval (0 : K) (artinSchreier p (0 : K)) = 0 := by
    rw [aeval_artinSchreier_eq_zero_iff, zero_pow (Fact.out : p.Prime).ne_zero, sub_zero, map_zero]
  have hmap := map_artinSchreier_eq_prod (K := K) (L := K) p h0
  rw [Polynomial.map_artinSchreier, map_zero, artinSchreier_def, C_0, sub_zero] at hmap
  simpa [hprod, zero_add] using hmap.symm

/-- Subtracting `C a` from `(primeFieldAddSubgroup K p).additivePolynomial` gives
`Polynomial.artinSchreier p a`. -/
theorem additivePolynomial_sub_C_primeFieldAddSubgroup [Fintype (primeFieldAddSubgroup K p)]
    (a : K) :
    (primeFieldAddSubgroup K p).additivePolynomial - C a = artinSchreier p a := by
  rw [additivePolynomial_primeFieldAddSubgroup, artinSchreier_def]

/-- Bridging `AddSubgroup.artinSchreierTranslationHom` on `primeFieldAddSubgroup K p` with
`TauCeti.ArtinSchreier.translationHom`. -/
theorem artinSchreierTranslationHom_primeField_eq {L : Type*} [Field L] [Algebra K L]
    [Fintype (primeFieldAddSubgroup K p)] {u : K} {y : L}
    (hy : y ^ p - y = algebraMap K L u)
    (hy' : aeval y (primeFieldAddSubgroup K p).additivePolynomial = algebraMap K L u) :
    (primeFieldAddEquivZMod K p).toMultiplicative.toMonoidHom.comp
        ((primeFieldAddSubgroup K p).artinSchreierTranslationHom hy') =
      TauCeti.ArtinSchreier.translationHom hy := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  ext1 σ
  apply Multiplicative.toAdd.injective
  apply (ZMod.castHom (dvd_rfl : p ∣ p) L).injective
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ZMod.castHom_apply, ZMod.castHom_apply]
  have hcast :
      (ZMod.cast (primeFieldAddEquivZMod K p
        ((primeFieldAddSubgroup K p).artinSchreierTranslationHom hy' σ).toAdd) : K) =
        (((primeFieldAddSubgroup K p).artinSchreierTranslationHom hy' σ).toAdd : K) :=
    zmodCast_primeFieldAddEquivZMod K p _
  have hmap := congrArg (algebraMap K L) hcast
  rw [RingHom.map_zmodCast (algebraMap K L)] at hmap
  change (ZMod.cast (primeFieldAddEquivZMod K p
    ((primeFieldAddSubgroup K p).artinSchreierTranslationHom hy' σ).toAdd) : L) =
    (ZMod.cast (TauCeti.ArtinSchreier.translationHom hy σ).toAdd : L)
  rw [hmap]
  have h1 := AddSubgroup.aut_apply_eq_add_artinSchreierTranslationHom
    (primeFieldAddSubgroup K p) hy' σ
  have h2 := TauCeti.ArtinSchreier.aut_apply_eq_add_translationHom hy σ
  exact add_left_cancel (h1.symm.trans h2)

end KernelAndAdditiveBridge

/-! ### 2. Irreducible-vs-Completely-Split Dichotomy for `X ^ p - X - a` -/

section Dichotomy

variable {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- `Polynomial.artinSchreier p a` splits over `K` iff `a` lies in the image of
`ExpChar.artinSchreierHom K p`. -/
theorem artinSchreierPoly_splits_iff_mem_range (a : K) :
    (artinSchreier p a).Splits ↔ a ∈ (ExpChar.artinSchreierHom K p).range := by
  refine ⟨fun hs ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · have hdeg : (artinSchreier p a).degree ≠ 0 := by
      rw [degree_artinSchreier (Fact.out : p.Prime).one_lt]
      exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    obtain ⟨x, hx⟩ := hs.exists_eval_eq_zero hdeg
    exact ⟨x, sub_eq_zero.mp (by simpa using hx)⟩
  · have hroot : aeval x (artinSchreier p a) = 0 := by
      rw [aeval_artinSchreier_eq_zero_iff, Algebra.algebraMap_self, RingHom.id_apply]
      exact hx
    have hs := splits_artinSchreier_of_aeval_eq_zero (K := K) (L := K) p hroot
    rwa [Algebra.algebraMap_self, Polynomial.map_id] at hs

/-- `Polynomial.artinSchreier p a` is irreducible over `K` iff `a` is not in the image of
`ExpChar.artinSchreierHom K p`. -/
theorem artinSchreierPoly_irred_iff_notMem_range (a : K) :
    Irreducible (artinSchreier p a) ↔ a ∉ (ExpChar.artinSchreierHom K p).range := by
  rw [irreducible_artinSchreier_iff]
  simp [AddMonoidHom.mem_range]

/-- `Polynomial.artinSchreier p a` is irreducible over `K` iff `Field.artinSchreierCokerMk K p a`
is nonzero. -/
theorem artinSchreierPoly_irred_iff_cokerMk_ne_zero (a : K) :
    Irreducible (artinSchreier p a) ↔ Field.artinSchreierCokerMk K p a ≠ 0 := by
  rw [artinSchreierPoly_irred_iff_notMem_range, AddMonoidHom.mem_range]
  simp [Field.artinSchreierCokerMk_eq_zero_iff]

/-- `Polynomial.artinSchreier p a` is irreducible over `K` iff it does not split over `K`. -/
theorem artinSchreierPoly_irred_iff_not_splits (a : K) :
    Irreducible (artinSchreier p a) ↔ ¬ (artinSchreier p a).Splits := by
  rw [artinSchreierPoly_irred_iff_notMem_range, artinSchreierPoly_splits_iff_mem_range]

/-- `Polynomial.artinSchreier p a` has a root in `K` iff it splits over `K`. -/
theorem artinSchreierPoly_has_root_iff_splits (a : K) :
    (∃ θ : K, (artinSchreier p a).IsRoot θ) ↔ (artinSchreier p a).Splits := by
  rw [artinSchreierPoly_splits_iff_mem_range]
  simp [Polynomial.IsRoot, sub_eq_zero, AddMonoidHom.mem_range]

/-- **Artin–Schreier dichotomy over `K`**: `Polynomial.artinSchreier p a` is either irreducible
or completely split as `∏ c : ZMod p, (X - C (θ + (ZMod.cast c : K)))` for a root `θ : K`. -/
theorem artinSchreierPoly_irred_or_splits_bridge (a : K) :
    Xor (Irreducible (artinSchreier p a))
      ((artinSchreier p a).Splits ∧
        ∃ θ : K, artinSchreier p a = ∏ c : ZMod p, (X - C (θ + (ZMod.cast c : K)))) := by
  by_cases ha : a ∈ (ExpChar.artinSchreierHom K p).range
  · refine Or.inr ⟨⟨(artinSchreierPoly_splits_iff_mem_range p a).mpr ha, ?_⟩, ?_⟩
    · obtain ⟨θ, hθ⟩ := ha
      have hroot : aeval θ (artinSchreier p a) = 0 := by
        rw [aeval_artinSchreier_eq_zero_iff, Algebra.algebraMap_self, RingHom.id_apply]
        exact hθ
      refine ⟨θ, ?_⟩
      have hprod := map_artinSchreier_eq_prod (K := K) (L := K) p hroot
      rwa [Algebra.algebraMap_self, Polynomial.map_id] at hprod
    · exact (artinSchreierPoly_irred_iff_notMem_range p a).not.mpr (not_not.mpr ha)
  · refine Or.inl ⟨(artinSchreierPoly_irred_iff_notMem_range p a).mpr ha, ?_⟩
    rintro ⟨hs, -⟩
    exact ha ((artinSchreierPoly_splits_iff_mem_range p a).mp hs)

end Dichotomy

/-! ### 3. Additive Hilbert's Theorem 90 and Cyclic `p`-Extension Classification -/

section AdditiveHilbert90

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

/-- The `K`-linear difference operator `x ↦ σ x - x` associated to `σ : Gal(L/K)`. -/
def galDiffLinearMap (σ : Gal(L/K)) : L →ₗ[K] L :=
  σ.toLinearMap - LinearMap.id

/-- Definitional unfolding of `galDiffLinearMap`. -/
theorem galDiffLinearMap_def (σ : Gal(L/K)) :
    galDiffLinearMap K L σ = σ.toLinearMap - LinearMap.id := by rfl

/-- Pointwise evaluation of `galDiffLinearMap K L σ` as `σ x - x`. -/
@[simp, grind =]
theorem galDiffLinearMap_apply (σ : Gal(L/K)) (x : L) :
    galDiffLinearMap K L σ x = σ x - x := by rfl

/-- Membership characterization for `LinearMap.ker (galDiffLinearMap K L σ)`. -/
theorem mem_ker_galDiffLinearMap_iff (σ : Gal(L/K)) (x : L) :
    x ∈ LinearMap.ker (galDiffLinearMap K L σ) ↔ σ x = x := by
  rw [LinearMap.mem_ker, galDiffLinearMap_apply, sub_eq_zero]

private lemma sum_zpowers_eq_sum_gal [FiniteDimensional K L] (σ : Gal(L/K))
    (hσ : Subgroup.zpowers σ = ⊤) (f : Gal(L/K) → L) :
    ∑ i ∈ Finset.range (Nat.card Gal(L/K)), f (σ ^ i) = ∑ τ : Gal(L/K), f τ := by
  have hord : orderOf σ = Nat.card Gal(L/K) := orderOf_eq_card_of_zpowers_eq_top hσ
  have hord_pos : 0 < orderOf σ := by
    rw [hord, Nat.card_eq_fintype_card]
    exact Fintype.card_pos
  have hinj : ∀ a ∈ Finset.range (Nat.card Gal(L/K)),
      ∀ b ∈ Finset.range (Nat.card Gal(L/K)), σ ^ a = σ ^ b → a = b := by
    intro a ha b hb hab
    rw [Finset.mem_range, ← hord] at ha hb
    exact pow_injOn_Iio_orderOf ha hb hab
  refine Finset.sum_bij (fun i _ ↦ σ ^ i) (fun _ _ ↦ Finset.mem_univ _) hinj ?_ (fun _ _ ↦ rfl)
  intro τ _
  have hmem : τ ∈ Subgroup.zpowers σ := hσ.symm ▸ Subgroup.mem_top τ
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hk : σ ^ (k % ↑(orderOf σ)) = σ ^ k := zpow_mod_orderOf σ k
  have hmod_nn : 0 ≤ k % ↑(orderOf σ) := Int.emod_nonneg k (Nat.cast_ne_zero.mpr hord_pos.ne')
  have hmod_lt : k % ↑(orderOf σ) < orderOf σ :=
    Int.emod_lt_of_pos k (Nat.cast_pos.mpr hord_pos)
  refine ⟨(k % ↑(orderOf σ)).toNat, Finset.mem_range.mpr ?_, ?_⟩
  · rw [← hord]
    exact Int.toNat_lt hmod_nn |>.mpr hmod_lt
  · rw [← zpow_natCast, Int.toNat_of_nonneg hmod_nn, hk]

private lemma trace_sub_aut_eq_zero [FiniteDimensional K L] [IsGalois K L]
    (σ : Gal(L/K)) (y : L) : Algebra.trace K L (σ y - y) = 0 := by
  apply (algebraMap K L).injective
  rw [map_zero, trace_eq_sum_automorphisms]
  simp only [map_sub, Finset.sum_sub_distrib]
  have hperm : ∑ τ : Gal(L/K), τ (σ y) = ∑ τ : Gal(L/K), τ y := by
    simpa [AlgEquiv.mul_apply] using Equiv.sum_comp (Equiv.mulRight σ) (fun τ : Gal(L/K) ↦ τ y)
  rw [hperm, sub_self]

/-- **Additive Hilbert's Theorem 90 for cyclic Galois extensions** (arbitrary characteristic):
for any finite Galois extension `L / K` whose Galois group is generated by `σ`,
`Algebra.trace K L x = 0 ↔ ∃ y : L, σ y - y = x`. -/
theorem additiveHilbert90_cyclic [FiniteDimensional K L] [IsGalois K L]
    (σ : Gal(L/K)) (hσ : Subgroup.zpowers σ = ⊤) (x : L) :
    Algebra.trace K L x = 0 ↔ ∃ y : L, σ y - y = x := by
  refine ⟨fun htr ↦ ?_, ?_⟩
  · let n : ℕ := Nat.card Gal(L/K)
    have hord : orderOf σ = n := orderOf_eq_card_of_zpowers_eq_top hσ
    have hpow_n : σ ^ n = 1 := hord ▸ pow_orderOf_eq_one σ
    obtain ⟨α, -, -, -, hα⟩ := IsGalois.exists_normalBasis_trace_eq_one K L
    have hsum_α : ∑ i ∈ Finset.range n, (σ ^ i) α = 1 :=
      (sum_zpowers_eq_sum_gal K L σ hσ (fun τ ↦ τ α)).trans hα
    have hsum_x : ∑ i ∈ Finset.range n, (σ ^ i) x = 0 := by
      rw [sum_zpowers_eq_sum_gal K L σ hσ (fun τ ↦ τ x), ← trace_eq_sum_automorphisms, htr,
        map_zero]
    let S : ℕ → L := fun i ↦ ∑ j ∈ Finset.range i, (σ ^ j) x
    have hS0 : S 0 = 0 := by simp [S]
    have hSn : S n = 0 := hsum_x
    have hσS : ∀ i : ℕ, σ (S i) = S (i + 1) - x := fun i ↦ by
      have h1 : σ (S i) = ∑ j ∈ Finset.range i, (σ ^ (j + 1)) x := by
        simp only [S, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_succ', AlgEquiv.mul_apply]
      have h2 : S (i + 1) = (∑ j ∈ Finset.range i, (σ ^ (j + 1)) x) + x := by
        simpa [S] using Finset.sum_range_succ' (fun j ↦ (σ ^ j) x) i
      rw [h1, h2, add_sub_cancel_right]
    let y : L := - ∑ i ∈ Finset.range n, S i * (σ ^ i) α
    refine ⟨y, ?_⟩
    have hshiftS :
        ∑ i ∈ Finset.range n, S (i + 1) * (σ ^ (i + 1)) α =
          ∑ i ∈ Finset.range n, S i * (σ ^ i) α := by
      have hL := Finset.sum_range_succ' (fun i ↦ S i * (σ ^ i) α) n
      have hR := Finset.sum_range_succ (fun i ↦ S i * (σ ^ i) α) n
      rw [hS0, zero_mul, add_zero] at hL
      rw [hSn, zero_mul, add_zero] at hR
      exact hL.symm.trans hR
    have hshiftα : ∑ i ∈ Finset.range n, (σ ^ (i + 1)) α = 1 := by
      have hL := Finset.sum_range_succ' (fun i ↦ (σ ^ i) α) n
      have hR := Finset.sum_range_succ (fun i ↦ (σ ^ i) α) n
      have hpow0 : (σ ^ 0) α = (σ ^ n) α := by simp [hpow_n]
      rw [hL] at hR
      rw [hpow0, hsum_α] at hR
      exact add_right_cancel hR
    have hσy : σ y = y + x := by
      calc
        σ y = - ∑ i ∈ Finset.range n, σ (S i) * (σ ^ (i + 1)) α := by
          simp only [y, map_neg, map_sum, map_mul]
          refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ ?_)
          rw [pow_succ', AlgEquiv.mul_apply]
        _ = - ∑ i ∈ Finset.range n, (S (i + 1) - x) * (σ ^ (i + 1)) α := by
          refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ ?_)
          rw [hσS i]
        _ = - (∑ i ∈ Finset.range n, S (i + 1) * (σ ^ (i + 1)) α) +
              x * ∑ i ∈ Finset.range n, (σ ^ (i + 1)) α := by
          simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
          ring
        _ = y + x := by
          rw [hshiftS, hshiftα, mul_one]
    rw [hσy, add_sub_cancel_left]
  · rintro ⟨y, rfl⟩
    exact trace_sub_aut_eq_zero K L σ y

private lemma fixed_of_zpowers_eq_top {σ : Gal(L/K)} (hσ : Subgroup.zpowers σ = ⊤)
    {x : L} (hx : σ x = x) (τ : Gal(L/K)) : τ x = x := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hσ.symm ▸ Subgroup.mem_top τ)
  have hpow : ∀ (ρ : Gal(L/K)), ρ x = x → ∀ n : ℕ, (ρ ^ n) x = x := fun ρ hρ n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, AlgEquiv.mul_apply, hρ, ih]
  have hinv : σ⁻¹ x = x := by
    calc σ⁻¹ x = σ⁻¹ (σ x) := by rw [hx]
      _ = (σ⁻¹ * σ) x := rfl
      _ = x := by rw [inv_mul_cancel]; rfl
  cases k with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hpow σ hx n
  | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact hpow σ⁻¹ hinv (n + 1)

private lemma ker_galDiffLinearMap_eq_range_algebraMap [FiniteDimensional K L] [IsGalois K L]
    (σ : Gal(L/K)) (hσ : Subgroup.zpowers σ = ⊤) :
    LinearMap.ker (galDiffLinearMap K L σ) = LinearMap.range (Algebra.linearMap K L) := by
  ext x
  rw [mem_ker_galDiffLinearMap_iff, LinearMap.mem_range]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · exact (IsGalois.mem_range_algebraMap_iff_fixed x).mpr (fixed_of_zpowers_eq_top K L hσ hx)
  · rintro ⟨c, rfl⟩
    exact σ.commutes c

/-- **Exactness of the additive Hilbert 90 sequence for cyclic degree-`p` extensions**:
`0 → K → L →[σ - id] L →[Tr_{L/K}] K → 0`, together with `(1 : L) ∈ range (σ - id)` for any
nontrivial `σ : Gal(L/K)`. -/
theorem additiveHilbert90_cyclicP_exact (p : ℕ) [Fact p.Prime] [CharP K p]
    [FiniteDimensional K L] [IsGalois K L] (hdeg : Module.finrank K L = p)
    (σ : Gal(L/K)) (hσ : σ ≠ 1) :
    LinearMap.ker (galDiffLinearMap K L σ) = LinearMap.range (Algebra.linearMap K L) ∧
      LinearMap.range (galDiffLinearMap K L σ) = LinearMap.ker (Algebra.trace K L) ∧
      Function.Surjective (Algebra.trace K L) ∧
      (1 : L) ∈ LinearMap.range (galDiffLinearMap K L σ) := by
  have hcard : Nat.card Gal(L/K) = p := by rw [IsGalois.card_aut_eq_finrank, hdeg]
  have hgen : Subgroup.zpowers σ = ⊤ := by
    have hdvd : Nat.card (Subgroup.zpowers σ) ∣ p :=
      hcard ▸ Subgroup.card_subgroup_dvd_card _
    rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd _ hdvd with h1 | hp
    · have : Subsingleton (Subgroup.zpowers σ) := Finite.card_le_one_iff_subsingleton.mp h1.le
      exact absurd (congrArg Subtype.val (Subsingleton.elim ⟨σ, Subgroup.mem_zpowers σ⟩ 1)) hσ
    · exact Subgroup.eq_top_of_card_eq _ (hp.trans hcard.symm)
  have hrange : LinearMap.range (galDiffLinearMap K L σ) = LinearMap.ker (Algebra.trace K L) := by
    ext x
    rw [LinearMap.mem_range, LinearMap.mem_ker, additiveHilbert90_cyclic K L σ hgen x]
    simp only [galDiffLinearMap_apply, eq_comm]
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have htr1 : Algebra.trace K L (1 : L) = 0 := by
    apply (algebraMap K L).injective
    rw [map_zero, trace_eq_sum_automorphisms]
    simp only [map_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [← Nat.card_eq_fintype_card, hcard, CharP.cast_eq_zero]
  exact ⟨ker_galDiffLinearMap_eq_range_algebraMap K L σ hgen, hrange,
    Algebra.trace_surjective K L, hrange.symm ▸ LinearMap.mem_ker.mpr htr1⟩

/-- **Artin–Schreier classification of degree-`p` Galois extensions**: every finite Galois
extension `L / K` of prime degree `p = char K` is generated by an irreducible Artin–Schreier root
`θ ^ p - θ = algebraMap K L a`. -/
theorem exists_artinSchreier_gen_of_finrank_eq_prime (p : ℕ) [Fact p.Prime] [CharP K p]
    [FiniteDimensional K L] [IsGalois K L] (hdeg : Module.finrank K L = p) :
    ∃ (a : K) (θ : L), θ ^ p - θ = algebraMap K L a ∧ θ ∉ (⊥ : IntermediateField K L) ∧
      K⟮θ⟯ = ⊤ ∧ Irreducible (artinSchreier p a) := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hcyc : IsCyclic Gal(L/K) :=
    isCyclic_of_prime_card (p := p) (by rw [IsGalois.card_aut_eq_finrank, hdeg])
  obtain ⟨σ, hσ_gen⟩ := IsCyclic.exists_generator (α := Gal(L/K))
  have hσ : Subgroup.zpowers σ = ⊤ := eq_top_iff.mpr fun τ _ ↦ hσ_gen τ
  have hσ_ne : σ ≠ 1 := fun h1 ↦ (Fact.out : p.Prime).ne_one <| by
    have : Unique Gal(L/K) := ⟨⟨1⟩, fun x ↦ by obtain ⟨k, rfl⟩ := hσ_gen x; simp [h1]⟩
    rw [← hdeg, ← IsGalois.card_aut_eq_finrank, Nat.card_unique]
  obtain ⟨θ, hθ_diff⟩ := (additiveHilbert90_cyclicP_exact K L p hdeg σ hσ_ne).2.2.2
  rw [galDiffLinearMap_apply] at hθ_diff
  have hσθ : σ θ = θ + 1 := eq_add_of_sub_eq' hθ_diff
  have hσ_fix : σ (θ ^ p - θ) = θ ^ p - θ := by
    rw [map_sub, map_pow, hσθ, add_pow_char, one_pow]; ring
  have hfix : ∀ τ : Gal(L/K), τ (θ ^ p - θ) = θ ^ p - θ :=
    fixed_of_zpowers_eq_top K L hσ hσ_fix
  obtain ⟨a, ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (θ ^ p - θ)).mpr hfix
  have hθ_eq : θ ^ p - θ = algebraMap K L a := ha.symm
  have hroot : aeval θ (artinSchreier p a) = 0 :=
    (aeval_artinSchreier_eq_zero_iff p a θ).mpr hθ_eq
  have hnot : θ ∉ (⊥ : IntermediateField K L) := by
    intro hmem
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hmem
    have hfixθ : σ θ = θ := hc ▸ σ.commutes c
    rw [hfixθ, sub_self] at hθ_diff
    exact zero_ne_one hθ_diff
  have hfin_adjoin : Module.finrank K K⟮θ⟯ = p :=
    IntermediateField.finrank_adjoin_eq_of_aeval_artinSchreier_eq_zero p hroot hnot
  have htop : K⟮θ⟯ = ⊤ := by
    have : FiniteDimensional K K⟮θ⟯ :=
      IntermediateField.finiteDimensional_adjoin_of_aeval_artinSchreier_eq_zero
        (Fact.out : p.Prime).one_lt hroot
    have hsub : K⟮θ⟯.toSubmodule = (⊤ : Submodule K L) :=
      Submodule.eq_top_of_finrank_eq (hfin_adjoin.trans hdeg.symm)
    ext x
    exact (Submodule.ext_iff.mp hsub x).trans (by simp)
  have hirr : Irreducible (artinSchreier p a) := by
    rw [irreducible_artinSchreier_iff]
    intro w hw
    have hroot_w : aeval (algebraMap K L w) (artinSchreier p a) = 0 := by
      rw [aeval_artinSchreier_eq_zero_iff, ← map_pow, ← map_sub, hw]
    obtain ⟨c, hc⟩ := (aeval_artinSchreier_eq_zero_iff_exists_zmod p hroot_w θ).mp hroot
    apply hnot
    rw [hc, ← ZMod.natCast_val c]
    exact (⊥ : IntermediateField K L).add_mem
      (IntermediateField.algebraMap_mem _ w) (IntermediateField.natCast_mem _ _)
  exact ⟨a, θ, hθ_eq, hnot, htop, hirr⟩

/-- Corollary of `exists_artinSchreier_gen_of_finrank_eq_prime` when
`Gal(L/K) ≃* Multiplicative (ZMod p)`. -/
theorem exists_artinSchreier_gen_of_gal_equiv_zmod (p : ℕ) [Fact p.Prime] [CharP K p]
    [FiniteDimensional K L] [IsGalois K L]
    (hgal : Nonempty (Gal(L/K) ≃* Multiplicative (ZMod p))) :
    ∃ (a : K) (θ : L), θ ^ p - θ = algebraMap K L a ∧ θ ∉ (⊥ : IntermediateField K L) ∧
      K⟮θ⟯ = ⊤ ∧ Irreducible (artinSchreier p a) := by
  obtain ⟨e⟩ := hgal
  have hdeg : Module.finrank K L = p := by
    rw [← IsGalois.card_aut_eq_finrank, Nat.card_congr e.toEquiv,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  exact exists_artinSchreier_gen_of_finrank_eq_prime K L p hdeg

end AdditiveHilbert90

/-! ### 4. Artin–Schreier Duality -/

section ArtinSchreierDuality

section FiniteElemAbelian

variable (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω] (p : ℕ)

/-- An intermediate field `E / K` inside `Ω` is a **finite elementary abelian `p`-extension**
if `E / K` is finite Galois and `Gal(E/K)` is abelian of exponent dividing `p`. -/
def IsFiniteElemAbelianPExt (E : IntermediateField K Ω) : Prop :=
  FiniteDimensional K E ∧ IsGalois K E ∧
    (∀ σ τ : Gal(E/K), σ * τ = τ * σ) ∧ (∀ σ : Gal(E/K), σ ^ p = 1)

/-- Characterization of `IsFiniteElemAbelianPExt K Ω p E`. -/
@[grind =]
theorem isFiniteElemAbelianPExt_iff (E : IntermediateField K Ω) :
    IsFiniteElemAbelianPExt K Ω p E ↔
      FiniteDimensional K E ∧ IsGalois K E ∧
        (∀ σ τ : Gal(E/K), σ * τ = τ * σ) ∧ (∀ σ : Gal(E/K), σ ^ p = 1) :=
  Iff.rfl

/-- The trivial intermediate field `⊥` is a finite elementary abelian `p`-extension. -/
theorem isFiniteElemAbelianPExt_bot :
    IsFiniteElemAbelianPExt K Ω p (⊥ : IntermediateField K Ω) := by
  have : Subsingleton Gal((⊥ : IntermediateField K Ω)/K) :=
    Finite.card_le_one_iff_subsingleton.mp <| by
      rw [IsGalois.card_aut_eq_finrank, IntermediateField.finrank_bot]
  exact ⟨inferInstance, inferInstance, fun _ _ ↦ Subsingleton.elim _ _,
    fun _ ↦ Subsingleton.elim _ _⟩

/-- Any simple Artin–Schreier extension `K⟮θ⟯ / K` inside `Ω` is a finite elementary abelian
`p`-extension. -/
theorem isFiniteElemAbelianPExt_adjoin_artinSchreier [Fact p.Prime] [CharP K p]
    {a : K} {θ : Ω} (hθ : θ ^ p - θ = algebraMap K Ω a) :
    IsFiniteElemAbelianPExt K Ω p K⟮θ⟯ := by
  have hroot : aeval θ (artinSchreier p a) = 0 :=
    (aeval_artinSchreier_eq_zero_iff p a θ).mpr hθ
  have hfd : FiniteDimensional K K⟮θ⟯ :=
    IntermediateField.finiteDimensional_adjoin_of_aeval_artinSchreier_eq_zero
      (Fact.out : p.Prime).one_lt hroot
  have hgal : IsGalois K K⟮θ⟯ :=
    IntermediateField.isGalois_adjoin_of_aeval_artinSchreier_eq_zero p hroot
  refine ⟨hfd, hgal, ?_, ?_⟩
  · by_cases hmem : θ ∈ (⊥ : IntermediateField K Ω)
    · have hbot : K⟮θ⟯ = ⊥ := IntermediateField.adjoin_simple_eq_bot_iff.mpr hmem
      have : Subsingleton Gal(K⟮θ⟯/K) :=
        Finite.card_le_one_iff_subsingleton.mp <| by
          rw [IsGalois.card_aut_eq_finrank, hbot, IntermediateField.finrank_bot]
      exact fun _ _ ↦ Subsingleton.elim _ _
    · let e := IntermediateField.artinSchreierAutEquivZMod p hroot hmem
      intro σ τ
      exact e.injective (by rw [map_mul, map_mul, mul_comm])
  · by_cases hmem : θ ∈ (⊥ : IntermediateField K Ω)
    · have hbot : K⟮θ⟯ = ⊥ := IntermediateField.adjoin_simple_eq_bot_iff.mpr hmem
      have : Subsingleton Gal(K⟮θ⟯/K) :=
        Finite.card_le_one_iff_subsingleton.mp <| by
          rw [IsGalois.card_aut_eq_finrank, hbot, IntermediateField.finrank_bot]
      exact fun _ ↦ Subsingleton.elim _ _
    · let e := IntermediateField.artinSchreierAutEquivZMod p hroot hmem
      intro σ
      apply e.injective
      apply Multiplicative.toAdd.injective
      rw [map_pow, map_one, toAdd_pow, toAdd_one, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

/-- The compositum `E₁ ⊔ E₂` of two finite elementary abelian `p`-extensions is again a finite
elementary abelian `p`-extension. -/
theorem isFiniteElemAbelianPExt_sup {E₁ E₂ : IntermediateField K Ω}
    (h₁ : IsFiniteElemAbelianPExt K Ω p E₁) (h₂ : IsFiniteElemAbelianPExt K Ω p E₂) :
    IsFiniteElemAbelianPExt K Ω p (E₁ ⊔ E₂) := by
  have := h₁.1
  have := h₁.2.1
  have := h₂.1
  have := h₂.2.1
  have hfd : FiniteDimensional K ↥(E₁ ⊔ E₂) := IntermediateField.finiteDimensional_sup E₁ E₂
  have hgal : IsGalois K ↥(E₁ ⊔ E₂) := show IsGalois K ↥(E₁ ⊔ E₂) from ⟨⟩
  have hinj := IntermediateField.restrictNormalHomSupProd_injective E₁ E₂
  refine ⟨hfd, hgal, ?_, ?_⟩
  · intro σ τ
    apply hinj
    ext1
    · simp only [map_mul, Prod.fst_mul]
      exact h₁.2.2.1 _ _
    · simp only [map_mul, Prod.snd_mul]
      exact h₂.2.2.1 _ _
  · intro σ
    apply hinj
    ext1
    · simp [h₁.2.2.2 _]
    · simp [h₂.2.2.2 _]

end FiniteElemAbelian

section ArtinSchreierSubspaceAndField

variable (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- The intermediate field of `Ω / K` generated by all roots `θ : Ω` of `X ^ p - X - a` with
`Field.artinSchreierCokerMk K p a ∈ W`. -/
def artinSchreierField (W : Submodule (ZMod p) (Field.ArtinSchreierCoker K p)) :
    IntermediateField K Ω :=
  IntermediateField.adjoin K
    { θ : Ω | ∃ a : K, Field.artinSchreierCokerMk K p a ∈ W ∧ θ ^ p - θ = algebraMap K Ω a }

/-- Definitional unfolding of `artinSchreierField`. -/
theorem artinSchreierField_def (W : Submodule (ZMod p) (Field.ArtinSchreierCoker K p)) :
    artinSchreierField K Ω p W =
      IntermediateField.adjoin K
        { θ : Ω | ∃ a : K,
          Field.artinSchreierCokerMk K p a ∈ W ∧ θ ^ p - θ = algebraMap K Ω a } := by rfl

/-- `artinSchreierField K Ω p` is monotone with respect to subspace inclusion. -/
theorem artinSchreierField_mono : Monotone (artinSchreierField K Ω p) := by
  intro W₁ W₂ hle
  refine IntermediateField.adjoin.mono K _ _ ?_
  rintro θ ⟨a, ha, hθ⟩
  exact ⟨a, hle ha, hθ⟩

private lemma mem_intermediateField_of_artinSchreier_eq {E : IntermediateField K Ω}
    {a b : K} {θ : Ω} (hθ : θ ^ p - θ = algebraMap K Ω a)
    (hc : Field.artinSchreierCokerMk K p a = Field.artinSchreierCokerMk K p b)
    {ψ : Ω} (hψ_mem : ψ ∈ E) (hψ : ψ ^ p - ψ = algebraMap K Ω b) : θ ∈ E := by
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  obtain ⟨u, hu⟩ := (Field.artinSchreierCokerMk_eq_iff p a b).mp hc
  have hsum : (ψ + algebraMap K Ω u) ^ p - (ψ + algebraMap K Ω u) = algebraMap K Ω a := by
    rw [add_pow_char]
    have heq : ψ ^ p + (algebraMap K Ω u) ^ p - (ψ + algebraMap K Ω u) =
        (ψ ^ p - ψ) + algebraMap K Ω (u ^ p - u) := by
      rw [map_sub, map_pow]
      ring
    rw [heq, hψ, hu, ← map_add, add_sub_cancel]
  have hr1 : aeval (ψ + algebraMap K Ω u) (artinSchreier p a) = 0 :=
    (aeval_artinSchreier_eq_zero_iff p a _).mpr hsum
  have hr2 : aeval θ (artinSchreier p a) = 0 :=
    (aeval_artinSchreier_eq_zero_iff p a θ).mpr hθ
  obtain ⟨c, hc'⟩ := (aeval_artinSchreier_eq_zero_iff_exists_zmod p hr1 θ).mp hr2
  rw [hc', ← ZMod.natCast_val c]
  exact E.add_mem (E.add_mem hψ_mem (E.algebraMap_mem u)) (IntermediateField.natCast_mem E _)

/-- The trivial subspace `⊥` maps under `artinSchreierField K Ω p` to `⊥`. -/
theorem artinSchreierField_bot :
    artinSchreierField K Ω p ⊥ = ⊥ := by
  rw [artinSchreierField_def, IntermediateField.adjoin_eq_bot_iff]
  rintro θ ⟨a, ha, hθ⟩
  rw [Submodule.mem_bot] at ha
  obtain ⟨w, hw⟩ := (Field.artinSchreierCokerMk_eq_zero_iff p a).mp ha
  have hroot_w : aeval (algebraMap K Ω w) (artinSchreier p a) = 0 := by
    rw [aeval_artinSchreier_eq_zero_iff, ← map_pow, ← map_sub, hw]
  have hroot_θ : aeval θ (artinSchreier p a) = 0 :=
    (aeval_artinSchreier_eq_zero_iff p a θ).mpr hθ
  obtain ⟨c, hc⟩ := (aeval_artinSchreier_eq_zero_iff_exists_zmod p hroot_w θ).mp hroot_θ
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  rw [hc, ← ZMod.natCast_val c]
  exact (⊥ : IntermediateField K Ω).add_mem
    (IntermediateField.algebraMap_mem _ w) (IntermediateField.natCast_mem _ _)

/-- Over a separably closed field `Ω`, `artinSchreierField K Ω p` preserves finite joins
`W₁ ⊔ W₂`. -/
theorem artinSchreierField_sup [IsSepClosed Ω]
    (W₁ W₂ : Submodule (ZMod p) (Field.ArtinSchreierCoker K p)) :
    artinSchreierField K Ω p (W₁ ⊔ W₂) =
      artinSchreierField K Ω p W₁ ⊔ artinSchreierField K Ω p W₂ := by
  refine le_antisymm ?_ (sup_le (artinSchreierField_mono K Ω p le_sup_left)
    (artinSchreierField_mono K Ω p le_sup_right))
  rw [artinSchreierField_def, IntermediateField.adjoin_le_iff]
  rintro θ ⟨a, ha, hθ⟩
  obtain ⟨w₁, hw₁, w₂, hw₂, hsum⟩ := Submodule.mem_sup.mp ha
  obtain ⟨a₁, ha₁⟩ := Field.artinSchreierCokerMk_surjective K p w₁
  obtain ⟨a₂, ha₂⟩ := Field.artinSchreierCokerMk_surjective K p w₂
  obtain ⟨θ₁, hθ₁⟩ := exists_aeval_artinSchreier_eq_zero_of_isSepClosed Ω
    (Fact.out : p.Prime).one_lt a₁
  obtain ⟨θ₂, hθ₂⟩ := exists_aeval_artinSchreier_eq_zero_of_isSepClosed Ω
    (Fact.out : p.Prime).one_lt a₂
  have hθ₁' : θ₁ ^ p - θ₁ = algebraMap K Ω a₁ :=
    (aeval_artinSchreier_eq_zero_iff p a₁ θ₁).mp hθ₁
  have hθ₂' : θ₂ ^ p - θ₂ = algebraMap K Ω a₂ :=
    (aeval_artinSchreier_eq_zero_iff p a₂ θ₂).mp hθ₂
  have hmem₁ : θ₁ ∈ artinSchreierField K Ω p W₁ ⊔ artinSchreierField K Ω p W₂ :=
    IsConcreteLE.le_iff.mp (le_sup_left : artinSchreierField K Ω p W₁ ≤ _)
      (IntermediateField.subset_adjoin K _ ⟨a₁, ha₁.symm ▸ hw₁, hθ₁'⟩)
  have hmem₂ : θ₂ ∈ artinSchreierField K Ω p W₁ ⊔ artinSchreierField K Ω p W₂ :=
    IsConcreteLE.le_iff.mp (le_sup_right : _ ≤ artinSchreierField K Ω p W₁ ⊔ _)
      (IntermediateField.subset_adjoin K _ ⟨a₂, ha₂.symm ▸ hw₂, hθ₂'⟩)
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have hψ : (θ₁ + θ₂) ^ p - (θ₁ + θ₂) = algebraMap K Ω (a₁ + a₂) := by
    rw [add_pow_char, map_add]
    calc
      θ₁ ^ p + θ₂ ^ p - (θ₁ + θ₂) = (θ₁ ^ p - θ₁) + (θ₂ ^ p - θ₂) := by ring
      _ = algebraMap K Ω a₁ + algebraMap K Ω a₂ := by rw [hθ₁', hθ₂']
  have hc : Field.artinSchreierCokerMk K p a = Field.artinSchreierCokerMk K p (a₁ + a₂) := by
    rw [map_add, ha₁, ha₂, hsum]
  exact mem_intermediateField_of_artinSchreier_eq K Ω p hθ hc
    ((artinSchreierField K Ω p W₁ ⊔ artinSchreierField K Ω p W₂).add_mem hmem₁ hmem₂) hψ

/-- For every finite-dimensional `(ZMod p)`-subspace `W`, `artinSchreierField K Ω p W` is a
finite elementary abelian `p`-extension of `K`. -/
theorem isFiniteElemAbelianPExt_artinSchreierField
    (W : Submodule (ZMod p) (Field.ArtinSchreierCoker K p)) [FiniteDimensional (ZMod p) W] :
    IsFiniteElemAbelianPExt K Ω p (artinSchreierField K Ω p W) := by
  classical
  have hfinW : Finite W := Module.finite_of_finite (ZMod p)
  let _ : Fintype W := Fintype.ofFinite W
  let P (w : W) : Prop :=
    ∃ (a : K) (θ : Ω), Field.artinSchreierCokerMk K p a = w.1 ∧ θ ^ p - θ = algebraMap K Ω a
  let genField (w : W) : IntermediateField K Ω :=
    if h : P w then K⟮h.choose_spec.choose⟯ else ⊥
  have hgenExt : ∀ w : W, IsFiniteElemAbelianPExt K Ω p (genField w) := fun w ↦ by
    by_cases h : P w
    · simp only [genField, dite_eq_left h]
      exact isFiniteElemAbelianPExt_adjoin_artinSchreier K Ω p h.choose_spec.choose_spec.2
    · simp only [genField, dite_eq_right h]
      exact isFiniteElemAbelianPExt_bot K Ω p
  have hsupExt : ∀ t : Finset W, IsFiniteElemAbelianPExt K Ω p (t.sup genField) := fun t ↦ by
    induction t using Finset.induction_on with
    | empty =>
      simpa using isFiniteElemAbelianPExt_bot K Ω p
    | insert w s _ ih =>
      rw [Finset.sup_insert]
      exact isFiniteElemAbelianPExt_sup K Ω p (hgenExt w) ih
  have heq : artinSchreierField K Ω p W = Finset.univ.sup genField := by
    refine le_antisymm ?_ ?_
    · rw [artinSchreierField_def, IntermediateField.adjoin_le_iff]
      rintro θ ⟨a, ha, hθ⟩
      let w : W := ⟨Field.artinSchreierCokerMk K p a, ha⟩
      have hw : P w := ⟨a, θ, rfl, hθ⟩
      let a₀ : K := hw.choose
      let θ₀ : Ω := hw.choose_spec.choose
      have ha₀ : Field.artinSchreierCokerMk K p a₀ = w.1 := hw.choose_spec.choose_spec.1
      have hθ₀ : θ₀ ^ p - θ₀ = algebraMap K Ω a₀ := hw.choose_spec.choose_spec.2
      have hgen_le : genField w ≤ Finset.univ.sup genField := Finset.le_sup (Finset.mem_univ w)
      have hmem_θ₀ : θ₀ ∈ Finset.univ.sup genField := by
        apply hgen_le
        simp only [genField, dite_eq_left hw]
        exact IntermediateField.mem_adjoin_simple_self K θ₀
      exact mem_intermediateField_of_artinSchreier_eq K Ω p hθ ha₀.symm hmem_θ₀ hθ₀
    · refine Finset.sup_le fun w _ ↦ ?_
      by_cases h : P w
      · simp only [genField, dite_eq_left h, IntermediateField.adjoin_le_iff,
          Set.singleton_subset_iff]
        exact IntermediateField.subset_adjoin K _
          ⟨h.choose, h.choose_spec.choose_spec.1.symm ▸ w.2, h.choose_spec.choose_spec.2⟩
      · simp only [genField, dite_eq_right h, bot_le]
  rw [heq]
  exact hsupExt Finset.univ

private lemma artinSchreierField_eq_compositum [IsSepClosed Ω]
    (W : Submodule (ZMod p) (Field.ArtinSchreierCoker K p)) [FiniteDimensional (ZMod p) W] :
    ∃ (θ : Fin (Module.finrank (ZMod p) W) → Ω),
      (∀ i, aeval (θ i) (artinSchreier p ((Classical.choose
        (Field.artinSchreierCokerMk_surjective K p (Module.finBasis (ZMod p) W i :
          Field.ArtinSchreierCoker K p))))) = 0) ∧
      artinSchreierField K Ω p W =
        (⨆ i : Fin (Module.finrank (ZMod p) W), K⟮θ i⟯) ∧
      Module.finrank K (artinSchreierField K Ω p W) = p ^ Module.finrank (ZMod p) W ∧
      Nonempty (Gal(↥(artinSchreierField K Ω p W)/K) ≃*
        (Fin (Module.finrank (ZMod p) W) → Multiplicative (ZMod p))) := by
  let n : ℕ := Module.finrank (ZMod p) W
  let b : Module.Basis (Fin n) (ZMod p) W := Module.finBasis (ZMod p) W
  let a : Fin n → K := fun i ↦
    Classical.choose
      (Field.artinSchreierCokerMk_surjective K p (b i : Field.ArtinSchreierCoker K p))
  have ha : ∀ i, Field.artinSchreierCokerMk K p (a i) = b i := fun i ↦
    Classical.choose_spec (Field.artinSchreierCokerMk_surjective K p
      (b i : Field.ArtinSchreierCoker K p))
  have hli : LinearIndependent (ZMod p) (fun i : Fin n ↦ Field.artinSchreierCokerMk K p (a i)) := by
    have hfun : (fun i : Fin n ↦ Field.artinSchreierCokerMk K p (a i)) =
        fun i ↦ W.subtype (b i) := funext ha
    rw [hfun]
    exact b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  obtain ⟨θ, E, _, _, hθ, hE_eq, hdeg, hgal_iso⟩ :=
    IntermediateField.exists_elementaryAbelian_artinSchreier_compositum (Ω := Ω) p hli
  have heq : artinSchreierField K Ω p W = E := by
    refine le_antisymm ?_ ?_
    · rw [artinSchreierField_def, IntermediateField.adjoin_le_iff]
      rintro ψ ⟨c, hc, hψ⟩
      let r : Fin n → ZMod p := fun i ↦ b.repr ⟨Field.artinSchreierCokerMk K p c, hc⟩ i
      have hrepr : (⟨Field.artinSchreierCokerMk K p c, hc⟩ : W) = ∑ i : Fin n, r i • b i :=
        (b.sum_repr ⟨Field.artinSchreierCokerMk K p c, hc⟩).symm
      have hc_sum : Field.artinSchreierCokerMk K p c =
          Field.artinSchreierCokerMk K p (∑ i : Fin n, (ZMod.cast (r i) : K) * a i) := by
        have hval := congrArg Subtype.val hrepr
        simpa [map_sum, Field.artinSchreierCokerMk_zmodCast_mul, ha] using hval
      let ψ₀ : Ω := ∑ i : Fin n, (ZMod.cast (r i) : Ω) * θ i
      have hψ₀_mem : ψ₀ ∈ E := by
        refine E.sum_mem fun i _ ↦ E.mul_mem ?_ ?_
        · rw [← ZMod.natCast_val (r i)]
          exact IntermediateField.natCast_mem E _
        · rw [hE_eq]
          exact le_iSup (fun j ↦ K⟮θ j⟯) i (IntermediateField.mem_adjoin_simple_self K (θ i))
      have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
      have hψ₀_pow : ψ₀ ^ p - ψ₀ = algebraMap K Ω (∑ i : Fin n, (ZMod.cast (r i) : K) * a i) := by
        have hsum_pow : (∑ i : Fin n, (ZMod.cast (r i) : Ω) * θ i) ^ p =
            ∑ i : Fin n, ((ZMod.cast (r i) : Ω) * θ i) ^ p :=
          sum_pow_char p (Finset.univ : Finset (Fin n)) (fun i ↦ (ZMod.cast (r i) : Ω) * θ i)
        calc
          ψ₀ ^ p - ψ₀ =
              (∑ i : Fin n, ((ZMod.cast (r i) : Ω) * θ i) ^ p) -
                ∑ i : Fin n, (ZMod.cast (r i) : Ω) * θ i := by
            simp only [ψ₀, hsum_pow]
          _ = ∑ i : Fin n, ((ZMod.cast (r i) : Ω) * (θ i ^ p - θ i)) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [mul_pow, ← ZMod.cast_pow' (r i) p, ZMod.pow_card, mul_sub]
          _ = algebraMap K Ω (∑ i : Fin n, (ZMod.cast (r i) : K) * a i) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_mul, RingHom.map_zmodCast (algebraMap K Ω),
              (aeval_artinSchreier_eq_zero_iff p (a i) (θ i)).mp (hθ i)]
      exact mem_intermediateField_of_artinSchreier_eq K Ω p hψ hc_sum hψ₀_mem hψ₀_pow
    · rw [hE_eq]
      refine iSup_le fun i ↦ ?_
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact IntermediateField.subset_adjoin K _ ⟨a i, ha i ▸ (b i).2,
        (aeval_artinSchreier_eq_zero_iff p (a i) (θ i)).mp (hθ i)⟩
  exact ⟨θ, hθ, by rw [heq]; exact hE_eq, by rw [heq]; exact hdeg, by rw [heq]; exact hgal_iso⟩

/-- Over a separably closed field `Ω`, `[artinSchreierField K Ω p W : K] = p ^ dim W` for
every finite-dimensional `(ZMod p)`-subspace `W`. -/
theorem finrank_artinSchreierField [IsSepClosed Ω]
    (W : Submodule (ZMod p) (Field.ArtinSchreierCoker K p)) [FiniteDimensional (ZMod p) W] :
    Module.finrank K (artinSchreierField K Ω p W) = p ^ Module.finrank (ZMod p) W :=
  (artinSchreierField_eq_compositum K Ω p W).choose_spec.2.2.1

/-- The `(ZMod p)`-subspace of `Field.ArtinSchreierCoker K p` consisting of classes `cokerMk a`
whose Artin–Schreier polynomial `X ^ p - X - a` splits in `E`. -/
def artinSchreierSubspace (E : IntermediateField K Ω) :
    Submodule (ZMod p) (Field.ArtinSchreierCoker K p) where
  carrier :=
    { c | ∃ a : K, Field.artinSchreierCokerMk K p a = c ∧ ∃ θ : E, θ ^ p - θ = algebraMap K E a }
  zero_mem' := ⟨0, map_zero _, 0, by
    rw [zero_pow (Fact.out : p.Prime).ne_zero, sub_zero, map_zero]⟩
  add_mem' := by
    rintro c₁ c₂ ⟨a₁, rfl, θ₁, hθ₁⟩ ⟨a₂, rfl, θ₂, hθ₂⟩
    have : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
    refine ⟨a₁ + a₂, map_add _ _ _, θ₁ + θ₂, ?_⟩
    rw [add_pow_char, map_add]
    calc
      θ₁ ^ p + θ₂ ^ p - (θ₁ + θ₂) = (θ₁ ^ p - θ₁) + (θ₂ ^ p - θ₂) := by ring
      _ = algebraMap K E a₁ + algebraMap K E a₂ := by rw [hθ₁, hθ₂]
  smul_mem' := by
    rintro r c ⟨a, rfl, θ, hθ⟩
    have : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
    refine ⟨(ZMod.cast r : K) * a, Field.artinSchreierCokerMk_zmodCast_mul p r a,
      (ZMod.cast r : E) * θ, ?_⟩
    rw [mul_pow, ← ZMod.cast_pow' r p, ZMod.pow_card, ← mul_sub, hθ,
      map_mul, RingHom.map_zmodCast (algebraMap K E)]

/-- Definitional carrier characterization of `artinSchreierSubspace`. -/
theorem artinSchreierSubspace_def (E : IntermediateField K Ω) :
    (artinSchreierSubspace K Ω p E : Set (Field.ArtinSchreierCoker K p)) =
      { c | ∃ a : K, Field.artinSchreierCokerMk K p a = c ∧
        ∃ θ : E, θ ^ p - θ = algebraMap K E a } := by rfl

/-- Membership characterization for `artinSchreierSubspace K Ω p E`. -/
@[grind =]
theorem mem_artinSchreierSubspace_iff (E : IntermediateField K Ω)
    (c : Field.ArtinSchreierCoker K p) :
    c ∈ artinSchreierSubspace K Ω p E ↔
      ∃ a : K, Field.artinSchreierCokerMk K p a = c ∧ ∃ θ : E, θ ^ p - θ = algebraMap K E a :=
  Iff.rfl

/-- `artinSchreierSubspace K Ω p` is monotone with respect to intermediate-field inclusion. -/
theorem artinSchreierSubspace_mono : Monotone (artinSchreierSubspace K Ω p) := by
  intro E₁ E₂ hle c hc
  obtain ⟨a, ha, θ, hθ⟩ := (mem_artinSchreierSubspace_iff K Ω p E₁ c).mp hc
  refine (mem_artinSchreierSubspace_iff K Ω p E₂ c).mpr ⟨a, ha, ⟨θ.1, hle θ.2⟩, ?_⟩
  exact Subtype.ext (by simpa using congrArg Subtype.val hθ)

/-- The trivial intermediate field `⊥` maps under `artinSchreierSubspace K Ω p` to `⊥`. -/
theorem artinSchreierSubspace_bot :
    artinSchreierSubspace K Ω p (⊥ : IntermediateField K Ω) = ⊥ := by
  rw [eq_bot_iff]
  intro c hc
  obtain ⟨a, rfl, θ, hθ⟩ := (mem_artinSchreierSubspace_iff K Ω p ⊥ c).mp hc
  obtain ⟨w, hw⟩ := IntermediateField.mem_bot.mp θ.2
  have hθw : θ = algebraMap K (⊥ : IntermediateField K Ω) w := Subtype.ext hw.symm
  rw [hθw, ← map_pow, ← map_sub] at hθ
  have ha : w ^ p - w = a := (algebraMap K (⊥ : IntermediateField K Ω)).injective hθ
  rw [Submodule.mem_bot, Field.artinSchreierCokerMk_eq_zero_iff]
  exact ⟨w, ha⟩

private lemma artinSchreierSubspace_artinSchreierField_fd [IsSepClosed Ω]
    (W : Submodule (ZMod p) (Field.ArtinSchreierCoker K p)) [FiniteDimensional (ZMod p) W] :
    artinSchreierSubspace K Ω p (artinSchreierField K Ω p W) = W := by
  refine le_antisymm ?_ ?_
  · intro c hc
    obtain ⟨b, rfl, ψ, hψ⟩ := (mem_artinSchreierSubspace_iff K Ω p _ c).mp hc
    by_contra hnot
    let n : ℕ := Module.finrank (ZMod p) W
    let bas : Module.Basis (Fin n) (ZMod p) W := Module.finBasis (ZMod p) W
    let a : Fin n → K := fun i ↦
      Classical.choose (Field.artinSchreierCokerMk_surjective K p
        (bas i : Field.ArtinSchreierCoker K p))
    have ha : ∀ i, Field.artinSchreierCokerMk K p (a i) = bas i := fun i ↦
      Classical.choose_spec (Field.artinSchreierCokerMk_surjective K p
        (bas i : Field.ArtinSchreierCoker K p))
    let a' : Fin (n + 1) → K := Fin.snoc a b
    have hli : LinearIndependent (ZMod p)
        (fun j : Fin (n + 1) ↦ Field.artinSchreierCokerMk K p (a' j)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hlast : g (Fin.last n) • Field.artinSchreierCokerMk K p b =
          -(∑ i : Fin n, g i.castSucc • Field.artinSchreierCokerMk K p (a i)) := by
        rw [Fin.sum_univ_castSucc] at hg
        simp only [a', Fin.snoc_castSucc, Fin.snoc_last] at hg
        exact eq_neg_of_add_eq_zero_right hg
      have hg_last : g (Fin.last n) = 0 := by
        by_contra hgn0
        have hmem_neg :
            -(∑ i : Fin n, g i.castSucc • Field.artinSchreierCokerMk K p (a i)) ∈ W :=
          W.neg_mem (W.sum_mem fun i _ ↦ W.smul_mem _ (ha i ▸ (bas i).2))
        rw [← hlast] at hmem_neg
        have hinv := W.smul_mem (g (Fin.last n))⁻¹ hmem_neg
        rw [smul_smul, inv_mul_cancel₀ hgn0, one_smul] at hinv
        exact hnot hinv
      have hsum0 : ∑ i : Fin n, g i.castSucc • bas i = 0 := by
        apply Subtype.ext
        simp only [Submodule.coe_sum, Submodule.coe_smul, ZeroMemClass.coe_zero]
        rw [Fin.sum_univ_castSucc] at hg
        simpa [a', hg_last, ha] using hg
      have hli_bas := Fintype.linearIndependent_iff.mp bas.linearIndependent
        (fun i : Fin n ↦ g i.castSucc) hsum0
      intro j
      exact Fin.lastCases hg_last hli_bas j
    obtain ⟨θ', E', _, _, hθ', hE'_eq, hdeg', -⟩ :=
      IntermediateField.exists_elementaryAbelian_artinSchreier_compositum (Ω := Ω) p hli
    have hE'_le : E' ≤ artinSchreierField K Ω p W := by
      rw [hE'_eq]
      refine iSup_le fun j ↦ ?_
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · have hψ_Ω : (ψ : Ω) ^ p - (ψ : Ω) = algebraMap K Ω b := by
          simpa using congrArg Subtype.val hψ
        have hj : a' (Fin.last n) = b := by simp [a']
        have hroot' := hθ' (Fin.last n)
        rw [hj] at hroot'
        exact mem_intermediateField_of_artinSchreier_eq K Ω p
          ((aeval_artinSchreier_eq_zero_iff p b _).mp hroot') rfl ψ.2 hψ_Ω
      · have hj : a' i.castSucc = a i := by simp [a']
        have hroot' := hθ' i.castSucc
        rw [hj] at hroot'
        exact IntermediateField.subset_adjoin K _ ⟨a i, ha i ▸ (bas i).2,
          (aeval_artinSchreier_eq_zero_iff p (a i) _).mp hroot'⟩
    have hE := isFiniteElemAbelianPExt_artinSchreierField K Ω p W
    have := hE.1
    have hdeg_E : Module.finrank K (artinSchreierField K Ω p W) = p ^ n :=
      finrank_artinSchreierField K Ω p W
    have hle_fin : Module.finrank K E' ≤ Module.finrank K (artinSchreierField K Ω p W) :=
      Submodule.finrank_mono
        (show E'.toSubmodule ≤ (artinSchreierField K Ω p W).toSubmodule from
          fun _ hx ↦ hE'_le hx)
    rw [hdeg', hdeg_E] at hle_fin
    have hpow_lt : p ^ n < p ^ (n + 1) :=
      Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (Nat.lt_succ_self n)
    omega
  · intro c hc
    obtain ⟨a, rfl⟩ := Field.artinSchreierCokerMk_surjective K p c
    obtain ⟨θ, hθ⟩ := exists_aeval_artinSchreier_eq_zero_of_isSepClosed Ω
      (Fact.out : p.Prime).one_lt a
    have hθ' : θ ^ p - θ = algebraMap K Ω a :=
      (aeval_artinSchreier_eq_zero_iff p a θ).mp hθ
    have hmem : θ ∈ artinSchreierField K Ω p W :=
      IntermediateField.subset_adjoin K _ ⟨a, hc, hθ'⟩
    exact (mem_artinSchreierSubspace_iff K Ω p _ _).mpr
      ⟨a, rfl, ⟨θ, hmem⟩, Subtype.ext (by simpa using hθ')⟩

/-- Over a separably closed field `Ω`,
`artinSchreierSubspace K Ω p (artinSchreierField K Ω p W) = W` for every `(ZMod p)`-subspace `W`
of `Field.ArtinSchreierCoker K p`. -/
theorem artinSchreierSubspace_artinSchreierField [IsSepClosed Ω]
    (W : Submodule (ZMod p) (Field.ArtinSchreierCoker K p)) :
    artinSchreierSubspace K Ω p (artinSchreierField K Ω p W) = W := by
  refine le_antisymm ?_ ?_
  · intro c hc
    obtain ⟨b, rfl, ψ, hψ⟩ := (mem_artinSchreierSubspace_iff K Ω p _ c).mp hc
    obtain ⟨T, hTS, hψT⟩ := IntermediateField.exists_finset_of_mem_adjoin ψ.2
    have ha_exists : ∀ t : T, ∃ a : K,
        Field.artinSchreierCokerMk K p a ∈ W ∧ (t : Ω) ^ p - (t : Ω) = algebraMap K Ω a :=
      fun t ↦ hTS t.2
    let W₀ : Submodule (ZMod p) (Field.ArtinSchreierCoker K p) :=
      Submodule.span (ZMod p) (Set.range fun t : T ↦
        Field.artinSchreierCokerMk K p (ha_exists t).choose)
    have hW₀_le : W₀ ≤ W := Submodule.span_le.mpr <| by
      rintro _ ⟨t, rfl⟩
      exact (ha_exists t).choose_spec.1
    have : FiniteDimensional (ZMod p) W₀ :=
      Module.Finite.of_fg (Submodule.fg_span (Set.finite_range _))
    have hT_le : IntermediateField.adjoin K (T : Set Ω) ≤ artinSchreierField K Ω p W₀ := by
      rw [IntermediateField.adjoin_le_iff]
      intro y hy
      exact IntermediateField.subset_adjoin K _
        ⟨(ha_exists ⟨y, hy⟩).choose,
          Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩,
          (ha_exists ⟨y, hy⟩).choose_spec.2⟩
    have hmem_W₀ : Field.artinSchreierCokerMk K p b ∈ artinSchreierSubspace K Ω p
        (artinSchreierField K Ω p W₀) :=
      (mem_artinSchreierSubspace_iff K Ω p _ _).mpr
        ⟨b, rfl, ⟨ψ.1, hT_le hψT⟩, Subtype.ext (by simpa using congrArg Subtype.val hψ)⟩
    rw [artinSchreierSubspace_artinSchreierField_fd K Ω p W₀] at hmem_W₀
    exact hW₀_le hmem_W₀
  · intro c hc
    obtain ⟨a, rfl⟩ := Field.artinSchreierCokerMk_surjective K p c
    obtain ⟨θ, hθ⟩ := exists_aeval_artinSchreier_eq_zero_of_isSepClosed Ω
      (Fact.out : p.Prime).one_lt a
    have hθ' : θ ^ p - θ = algebraMap K Ω a :=
      (aeval_artinSchreier_eq_zero_iff p a θ).mp hθ
    have hmem : θ ∈ artinSchreierField K Ω p W :=
      IntermediateField.subset_adjoin K _ ⟨a, hc, hθ'⟩
    exact (mem_artinSchreierSubspace_iff K Ω p _ _).mpr
      ⟨a, rfl, ⟨θ, hmem⟩, Subtype.ext (by simpa using hθ')⟩

/-- For any finite elementary abelian `p`-extension `E / K` inside `Ω`,
`artinSchreierField K Ω p (artinSchreierSubspace K Ω p E) = E`. -/
theorem artinSchreierField_artinSchreierSubspace (E : IntermediateField K Ω)
    (hE : IsFiniteElemAbelianPExt K Ω p E) :
    artinSchreierField K Ω p (artinSchreierSubspace K Ω p E) = E := by
  let E₀ : IntermediateField K Ω := artinSchreierField K Ω p (artinSchreierSubspace K Ω p E)
  have hE₀_le : E₀ ≤ E := by
    dsimp only [E₀]
    rw [artinSchreierField_def, IntermediateField.adjoin_le_iff]
    rintro θ ⟨a, ha, hθ⟩
    obtain ⟨b, hb, ψ, hψ⟩ := (mem_artinSchreierSubspace_iff K Ω p E _).mp ha
    have hψ_Ω : (ψ : Ω) ^ p - (ψ : Ω) = algebraMap K Ω b := by
      simpa using congrArg Subtype.val hψ
    exact mem_intermediateField_of_artinSchreier_eq K Ω p hθ hb.symm ψ.2 hψ_Ω
  refine le_antisymm hE₀_le ?_
  have hfdE := hE.1
  have hgalE := hE.2.1
  let E₀' : IntermediateField K E := E₀.comap (IsScalarTower.toAlgHom K E Ω)
  suffices htop : E₀' = ⊤ by
    intro x hx
    have hx' : (⟨x, hx⟩ : E) ∈ E₀' := htop.symm ▸ IntermediateField.mem_top
    exact hx'
  rw [← IsGalois.fixedField_fixingSubgroup E₀']
  suffices hfix_bot : E₀'.fixingSubgroup = ⊥ by
    rw [hfix_bot, IntermediateField.fixedField_bot]
  by_contra hne_bot
  obtain ⟨σ, hσ_mem, hσ_ne⟩ : ∃ σ ∈ E₀'.fixingSubgroup, σ ≠ 1 := by
    by_contra hno
    push Not at hno
    exact hne_bot (eq_bot_iff.mpr fun σ hσ ↦ hno σ hσ)
  let _ : AddCommGroup (Additive Gal(E/K)) :=
    { __ := (inferInstance : AddGroup (Additive Gal(E/K)))
      add_comm := fun a b ↦ hE.2.2.1 a b }
  let _ : Module (ZMod p) (Additive Gal(E/K)) := AddCommGroup.zmodModule fun x ↦ by
    change Additive.ofMul (Additive.toMul x ^ p) = 0
    rw [hE.2.2.2 (Additive.toMul x)]
    rfl
  have hv_ne : (Additive.ofMul σ : Additive Gal(E/K)) ≠ 0 := fun h0 ↦
    hσ_ne (Additive.ofMul.injective h0)
  obtain ⟨f, hf⟩ :=
    @Module.Projective.exists_dual_eq_one (Additive Gal(E/K)) _ (ZMod p) _ _
      (@Module.Projective.of_free (ZMod p) _ (Additive Gal(E/K)) _ _
        (@Module.Free.of_divisionRing (ZMod p) (Additive Gal(E/K)) _ _ _))
      (Additive.ofMul σ) hv_ne
  let χ : Gal(E/K) →* Multiplicative (ZMod p) :=
    { toFun := fun τ ↦ Multiplicative.ofAdd (f.toFun (Additive.ofMul τ))
      map_one' := by
        change Multiplicative.ofAdd (f 0) = 1
        rw [map_zero, ofAdd_zero]
      map_mul' := fun τ₁ τ₂ ↦ by
        change Multiplicative.ofAdd (f (Additive.ofMul τ₁ + Additive.ofMul τ₂)) =
          Multiplicative.ofAdd (f (Additive.ofMul τ₁)) *
            Multiplicative.ofAdd (f (Additive.ofMul τ₂))
        rw [map_add, ofAdd_add] }
  have hχ_σ : χ σ = Multiplicative.ofAdd 1 := by
    change Multiplicative.ofAdd (f (Additive.ofMul σ)) = Multiplicative.ofAdd 1
    rw [hf]
  have hχ_surj : Function.Surjective χ := fun c ↦ by
    refine ⟨σ ^ c.toAdd.val, ?_⟩
    rw [map_pow, hχ_σ, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val]
    exact ofAdd_toAdd c
  let H : Subgroup Gal(E/K) := χ.ker
  have hH_norm : H.Normal := χ.normal_ker
  let FH : IntermediateField K E := IntermediateField.fixedField H
  have hgal_FH : IsGalois K FH := IsGalois.of_fixedField_normal_subgroup H
  have hfd_FH : FiniteDimensional K FH := FH.finiteDimensional_left
  let qEquiv : Gal(FH/K) ≃* Multiplicative (ZMod p) :=
    (IsGalois.normalAutEquivQuotient H).symm.trans
      (QuotientGroup.quotientKerEquivOfSurjective χ hχ_surj)
  obtain ⟨a, θ, hθ_eq, -, hθ_top, -⟩ :=
    exists_artinSchreier_gen_of_gal_equiv_zmod K FH p ⟨qEquiv⟩
  have hθ_E : (θ : E) ^ p - (θ : E) = algebraMap K E a := by
    simpa using congrArg (Subtype.val : ↥FH → ↥E) hθ_eq
  have hθ_Ω : ((θ : E) : Ω) ^ p - ((θ : E) : Ω) = algebraMap K Ω a := by
    simpa using congrArg (Subtype.val : ↥E → Ω) hθ_E
  have ha_sub : Field.artinSchreierCokerMk K p a ∈ artinSchreierSubspace K Ω p E :=
    (mem_artinSchreierSubspace_iff K Ω p E _).mpr ⟨a, rfl, (θ : E), hθ_E⟩
  have hθ_E₀ : ((θ : E) : Ω) ∈ E₀ :=
    IntermediateField.subset_adjoin K _ ⟨a, ha_sub, hθ_Ω⟩
  have hθ_E₀' : (θ : E) ∈ E₀' := hθ_E₀
  have hFH_le : FH ≤ E₀' := by
    let E₀_in_FH : IntermediateField K FH := E₀'.comap (IsScalarTower.toAlgHom K FH E)
    have hθ_in : θ ∈ E₀_in_FH := hθ_E₀'
    have hadj : K⟮θ⟯ ≤ E₀_in_FH :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hθ_in)
    rw [hθ_top] at hadj
    intro x hx
    exact hadj (IntermediateField.mem_top : (⟨x, hx⟩ : FH) ∈ ⊤)
  have hσ_H : σ ∈ H := by
    have hle_fix : E₀'.fixingSubgroup ≤ FH.fixingSubgroup :=
      IntermediateField.fixingSubgroup_le hFH_le
    rw [IntermediateField.fixingSubgroup_fixedField] at hle_fix
    exact hle_fix hσ_mem
  have hχ_one : χ σ = 1 := hσ_H
  rw [hχ_σ] at hχ_one
  exact one_ne_zero (Multiplicative.ofAdd.injective hχ_one)

private lemma finiteDimensional_artinSchreierSubspace_of_isGalois
    (E : IntermediateField K Ω) [FiniteDimensional K E] [IsGalois K E] :
    FiniteDimensional (ZMod p) (artinSchreierSubspace K Ω p E) := by
  let S := artinSchreierSubspace K Ω p E
  let ex (c : S) : ∃ a : K, Field.artinSchreierCokerMk K p a = c.1 ∧
      ∃ θ : E, θ ^ p - θ = algebraMap K E a :=
    (mem_artinSchreierSubspace_iff K Ω p E c.1).mp c.2
  let aOf (c : S) : K := (ex c).choose
  let θOf (c : S) : E := (ex c).choose_spec.2.choose
  let hθOf (c : S) : (θOf c) ^ p - θOf c = algebraMap K E (aOf c) :=
    (ex c).choose_spec.2.choose_spec
  let φ : S → (Gal(E/K) → ZMod p) := fun c σ ↦
    (TauCeti.ArtinSchreier.translationHom (hθOf c) σ).toAdd
  have hφ_inj : Function.Injective φ := by
    intro c₁ c₂ heq
    apply Subtype.ext
    have ha₁ : Field.artinSchreierCokerMk K p (aOf c₁) = c₁.1 := (ex c₁).choose_spec.1
    have ha₂ : Field.artinSchreierCokerMk K p (aOf c₂) = c₂.1 := (ex c₂).choose_spec.1
    have hfix : ∀ σ : Gal(E/K), σ (θOf c₁ - θOf c₂) = θOf c₁ - θOf c₂ := fun σ ↦ by
      have h1 := TauCeti.ArtinSchreier.aut_apply_eq_add_translationHom (hθOf c₁) σ
      have h2 := TauCeti.ArtinSchreier.aut_apply_eq_add_translationHom (hθOf c₂) σ
      have hσ_eq : (TauCeti.ArtinSchreier.translationHom (hθOf c₁) σ).toAdd =
          (TauCeti.ArtinSchreier.translationHom (hθOf c₂) σ).toAdd := congrFun heq σ
      rw [map_sub, h1, h2, hσ_eq]
      ring
    obtain ⟨w, hw⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (θOf c₁ - θOf c₂)).mpr hfix
    have : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
    have hpow : algebraMap K E (w ^ p - w) = algebraMap K E (aOf c₁ - aOf c₂) := by
      rw [map_sub, map_pow, hw, sub_pow_char]
      calc
        θOf c₁ ^ p - θOf c₂ ^ p - (θOf c₁ - θOf c₂) =
            (θOf c₁ ^ p - θOf c₁) - (θOf c₂ ^ p - θOf c₂) := by ring
        _ = algebraMap K E (aOf c₁ - aOf c₂) := by rw [hθOf c₁, hθOf c₂, map_sub]
    have hw_eq : w ^ p - w = aOf c₁ - aOf c₂ := (algebraMap K E).injective hpow
    rw [← ha₁, ← ha₂]
    exact (Field.artinSchreierCokerMk_eq_iff p _ _).mpr ⟨w, hw_eq⟩
  have hfin : Finite S := Finite.of_injective φ hφ_inj
  exact Module.Finite.of_finite

/-- If `E / K` is finite-dimensional inside `Ω`, then `artinSchreierSubspace K Ω p E` is
finite-dimensional over `ZMod p`. -/
theorem finiteDimensional_artinSchreierSubspace (E : IntermediateField K Ω)
    [FiniteDimensional K E] :
    FiniteDimensional (ZMod p) (artinSchreierSubspace K Ω p E) := by
  let S := separableClosure K E
  have : FiniteDimensional K S := inferInstance
  let φ : S →ₐ[K] AlgebraicClosure K := IsSepClosed.lift
  let F := IntermediateField.map φ ⊤
  let eMap : S ≃ₐ[K] F :=
    (IntermediateField.topEquiv (F := K) (E := S)).symm.trans (IntermediateField.equivMap ⊤ φ)
  have hfdF : FiniteDimensional K F := Module.Finite.equiv eMap.toLinearEquiv
  have hsepF : Algebra.IsSeparable K F := AlgEquiv.Algebra.isSeparable eMap
  let M : IntermediateField K (AlgebraicClosure K) :=
    IntermediateField.normalClosure K F (AlgebraicClosure K)
  have hfdM : FiniteDimensional K M := normalClosure.is_finiteDimensional K F _
  have hnormM : Normal K M := normalClosure.normal K F _
  have hsepM : Algebra.IsSeparable K M := IntermediateField.normalClosure.isSeparable K _ _
  have hgalM : IsGalois K M := isGalois_iff.mpr ⟨hsepM, hnormM⟩
  have hfinM : FiniteDimensional (ZMod p) (artinSchreierSubspace K (AlgebraicClosure K) p M) :=
    finiteDimensional_artinSchreierSubspace_of_isGalois K (AlgebraicClosure K) p M
  let ι : artinSchreierSubspace K Ω p E →ₗ[ZMod p]
      artinSchreierSubspace K (AlgebraicClosure K) p M :=
    { toFun := fun c ↦ ⟨c.1, by
        obtain ⟨a, ha, θ, hθ⟩ := (mem_artinSchreierSubspace_iff K Ω p E c.1).mp c.2
        have hsep_θ : IsSeparable K θ :=
          Polynomial.Separable.of_dvd (Polynomial.separable_artinSchreier p a)
            (minpoly.dvd K θ ((aeval_artinSchreier_eq_zero_iff p a θ).mpr hθ))
        have hmem_S : θ ∈ S := mem_separableClosure_iff.mpr hsep_θ
        have hmem_F : φ ⟨θ, hmem_S⟩ ∈ F :=
          (IntermediateField.mem_map ⊤).mpr ⟨⟨θ, hmem_S⟩, IntermediateField.mem_top, rfl⟩
        let θM : M := ⟨φ ⟨θ, hmem_S⟩, IntermediateField.le_normalClosure F hmem_F⟩
        refine (mem_artinSchreierSubspace_iff K (AlgebraicClosure K) p M c.1).mpr ⟨a, ha, θM, ?_⟩
        apply Subtype.ext
        have hφ_eq : φ ⟨θ, hmem_S⟩ ^ p - φ ⟨θ, hmem_S⟩ = algebraMap K (AlgebraicClosure K) a := by
          rw [← map_pow, ← map_sub]
          have hS_eq : (⟨θ, hmem_S⟩ : S) ^ p - ⟨θ, hmem_S⟩ = algebraMap K S a :=
            Subtype.ext (by simpa using hθ)
          rw [hS_eq, AlgHom.commutes]
        simpa [θM] using hφ_eq⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact Module.Finite.of_injective ι fun _ _ h ↦
    Subtype.ext (by simpa [ι] using congrArg Subtype.val h)

/-- **Artin–Schreier duality**: over a separably closed field `Ω`, `artinSchreierField K Ω p`
and `artinSchreierSubspace K Ω p` induce an order isomorphism between finite-dimensional
`(ZMod p)`-subspaces of `Field.ArtinSchreierCoker K p` and finite elementary abelian
`p`-extensions of `K` inside `Ω`. -/
noncomputable def elementaryAbelianPSubgroupsBijection [IsSepClosed Ω] :
    { W : Submodule (ZMod p) (Field.ArtinSchreierCoker K p) // FiniteDimensional (ZMod p) W } ≃o
      { E : IntermediateField K Ω // IsFiniteElemAbelianPExt K Ω p E } where
  toFun W := ⟨artinSchreierField K Ω p W.1,
    @isFiniteElemAbelianPExt_artinSchreierField K Ω _ _ _ p _ _ W.1 W.2⟩
  invFun E := ⟨artinSchreierSubspace K Ω p E.1,
    @finiteDimensional_artinSchreierSubspace K Ω _ _ _ p _ _ E.1 E.2.1⟩
  left_inv W := Subtype.ext (artinSchreierSubspace_artinSchreierField K Ω p W.1)
  right_inv E := Subtype.ext (artinSchreierField_artinSchreierSubspace K Ω p E.1 E.2)
  map_rel_iff' {W₁ W₂} := by
    refine ⟨fun hle ↦ ?_, fun hle ↦ artinSchreierField_mono K Ω p hle⟩
    have hle' : artinSchreierField K Ω p W₁.1 ≤ artinSchreierField K Ω p W₂.1 := hle
    have hsub := artinSchreierSubspace_mono K Ω p hle'
    rwa [artinSchreierSubspace_artinSchreierField, artinSchreierSubspace_artinSchreierField]
      at hsub

/-- Definitional evaluation of `elementaryAbelianPSubgroupsBijection`. -/
theorem elementaryAbelianPSubgroupsBijection_def [IsSepClosed Ω]
    (W : { W : Submodule (ZMod p) (Field.ArtinSchreierCoker K p) //
      FiniteDimensional (ZMod p) W }) :
    elementaryAbelianPSubgroupsBijection K Ω p W =
      ⟨artinSchreierField K Ω p W.1,
        @isFiniteElemAbelianPExt_artinSchreierField K Ω _ _ _ p _ _ W.1 W.2⟩ := by rfl

/-- Underlying intermediate field of `elementaryAbelianPSubgroupsBijection K Ω p W`. -/
@[simp, grind =]
theorem elementaryAbelianPSubgroupsBijection_apply [IsSepClosed Ω]
    (W : { W : Submodule (ZMod p) (Field.ArtinSchreierCoker K p) //
      FiniteDimensional (ZMod p) W }) :
    (elementaryAbelianPSubgroupsBijection K Ω p W : IntermediateField K Ω) =
      artinSchreierField K Ω p W.1 := by rfl

/-- Underlying `(ZMod p)`-subspace of `(elementaryAbelianPSubgroupsBijection K Ω p).symm E`. -/
@[simp, grind =]
theorem elementaryAbelianPSubgroupsBijection_symm_apply [IsSepClosed Ω]
    (E : { E : IntermediateField K Ω // IsFiniteElemAbelianPExt K Ω p E }) :
    ((elementaryAbelianPSubgroupsBijection K Ω p).symm E :
        Submodule (ZMod p) (Field.ArtinSchreierCoker K p)) =
      artinSchreierSubspace K Ω p E.1 := by rfl

/-- Degree of the Artin–Schreier extension corresponding to `W` under
`elementaryAbelianPSubgroupsBijection`. -/
theorem finrank_elementaryAbelianPSubgroupsBijection [IsSepClosed Ω]
    (W : { W : Submodule (ZMod p) (Field.ArtinSchreierCoker K p) //
      FiniteDimensional (ZMod p) W }) :
    Module.finrank K (elementaryAbelianPSubgroupsBijection K Ω p W : IntermediateField K Ω) =
      p ^ Module.finrank (ZMod p) W.1 := by
  have := W.2
  rw [elementaryAbelianPSubgroupsBijection_apply, finrank_artinSchreierField]

/-- Galois-group classification of the Artin–Schreier extension corresponding to `W` under
`elementaryAbelianPSubgroupsBijection`. -/
theorem gal_elementaryAbelianPSubgroupsBijection [IsSepClosed Ω]
    (W : { W : Submodule (ZMod p) (Field.ArtinSchreierCoker K p) //
      FiniteDimensional (ZMod p) W }) :
    Nonempty (Gal(↥(elementaryAbelianPSubgroupsBijection K Ω p W :
        IntermediateField K Ω)/K) ≃*
      (Fin (Module.finrank (ZMod p) W.1) → Multiplicative (ZMod p))) := by
  have := W.2
  rw [elementaryAbelianPSubgroupsBijection_apply]
  exact (artinSchreierField_eq_compositum K Ω p W.1).choose_spec.2.2.2

/-- Bundled Artin–Schreier duality theorem packaging the order isomorphism
`elementaryAbelianPSubgroupsBijection` together with its explicit formulas and degree law. -/
theorem elementaryAbelianP_subgroups_bijection [IsSepClosed Ω] :
    ∃ e : { W : Submodule (ZMod p) (Field.ArtinSchreierCoker K p) //
        FiniteDimensional (ZMod p) W } ≃o
      { E : IntermediateField K Ω // IsFiniteElemAbelianPExt K Ω p E },
      (∀ W, (e W : IntermediateField K Ω) = artinSchreierField K Ω p W.1) ∧
      (∀ E, (e.symm E : Submodule (ZMod p) (Field.ArtinSchreierCoker K p)) =
        artinSchreierSubspace K Ω p E.1) ∧
      (∀ W, Module.finrank K (e W : IntermediateField K Ω) = p ^ Module.finrank (ZMod p) W.1) :=
  ⟨elementaryAbelianPSubgroupsBijection K Ω p,
    elementaryAbelianPSubgroupsBijection_apply K Ω p,
    elementaryAbelianPSubgroupsBijection_symm_apply K Ω p,
    finrank_elementaryAbelianPSubgroupsBijection K Ω p⟩

end ArtinSchreierSubspaceAndField

end ArtinSchreierDuality

/-! ### 5. Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Positive witness for `IsFiniteElemAbelianPExt`: the trivial subextension `⊥` over `ZMod 2`
inside `AlgebraicClosure (ZMod 2)`. -/
theorem isFiniteElemAbelianPExt_bot_zmod_two :
    IsFiniteElemAbelianPExt (ZMod 2) (AlgebraicClosure (ZMod 2)) 2 ⊥ :=
  isFiniteElemAbelianPExt_bot (ZMod 2) (AlgebraicClosure (ZMod 2)) 2

/-- Positive nontrivial witness for `IsFiniteElemAbelianPExt`: a quadratic Artin–Schreier
extension `E / ZMod 2` inside `AlgebraicClosure (ZMod 2)` of degree `2`. -/
theorem exists_nontrivial_isFiniteElemAbelianPExt_zmod_two :
    ∃ E : IntermediateField (ZMod 2) (AlgebraicClosure (ZMod 2)),
      IsFiniteElemAbelianPExt (ZMod 2) (AlgebraicClosure (ZMod 2)) 2 E ∧
        Module.finrank (ZMod 2) E = 2 := by
  let c : Field.ArtinSchreierCoker (ZMod 2) 2 := Field.artinSchreierCokerMk (ZMod 2) 2 1
  have hc_ne : c ≠ 0 := by
    intro h0
    obtain ⟨w, hw⟩ := (Field.artinSchreierCokerMk_eq_zero_iff (k := ZMod 2) 2 1).mp h0
    fin_cases w <;> revert hw <;> decide
  let W : Submodule (ZMod 2) (Field.ArtinSchreierCoker (ZMod 2) 2) := Submodule.span (ZMod 2) {c}
  have hW_fin : FiniteDimensional (ZMod 2) W :=
    Module.Finite.of_fg (Submodule.fg_span (Set.finite_singleton c))
  have hdim : Module.finrank (ZMod 2) W = 1 := by
    rw [finrank_span_singleton hc_ne]
  let E := artinSchreierField (ZMod 2) (AlgebraicClosure (ZMod 2)) 2 W
  refine ⟨E, isFiniteElemAbelianPExt_artinSchreierField (ZMod 2) (AlgebraicClosure (ZMod 2)) 2 W,
    ?_⟩
  rw [show E = artinSchreierField (ZMod 2) (AlgebraicClosure (ZMod 2)) 2 W from rfl,
    finrank_artinSchreierField, hdim, pow_one]

/-- Negative witness for `IsFiniteElemAbelianPExt`: `GaloisField 2 4` over `ZMod 2` is finite
abelian Galois of degree `4`, hence fails the exponent-`2` condition. -/
theorem not_isFiniteElemAbelianPExt_galoisField_two_four :
    ¬ IsFiniteElemAbelianPExt (ZMod 2) (GaloisField 2 4) 2 ⊤ := by
  intro hE
  let σ : Gal(GaloisField 2 4/ZMod 2) :=
    FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) (GaloisField 2 4)
  let σ_top : Gal(↥(⊤ : IntermediateField (ZMod 2) (GaloisField 2 4))/ZMod 2) :=
    (IntermediateField.topEquiv (F := ZMod 2) (E := GaloisField 2 4)).trans
      (σ.trans (IntermediateField.topEquiv (F := ZMod 2) (E := GaloisField 2 4)).symm)
  have hpow : σ_top ^ 2 = 1 := hE.2.2.2 σ_top
  have hpow_σ : σ ^ 2 = 1 := by
    ext x
    have hx' := congrArg Subtype.val (AlgEquiv.congr_fun hpow ⟨x, IntermediateField.mem_top⟩)
    dsimp [σ_top, pow_two] at hx'
    exact hx'
  have hord : orderOf σ = 4 := by
    rw [FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, GaloisField.finrank 2 (by norm_num)]
  have hdvd : 4 ∣ 2 := hord ▸ orderOf_dvd_of_pow_eq_one hpow_σ
  omega

/-- Dichotomy witness over `ZMod 2`: `X ^ 2 - X` splits completely and is reducible, while
`X ^ 2 - X - 1` is irreducible and does not split. -/
private theorem artinSchreierPoly_zmod_two_dichotomy_witness :
    (artinSchreier 2 (0 : ZMod 2)).Splits ∧
      ¬ Irreducible (artinSchreier 2 (0 : ZMod 2)) ∧
      Irreducible (artinSchreier 2 (1 : ZMod 2)) ∧
      ¬ (artinSchreier 2 (1 : ZMod 2)).Splits := by
  have h0_mem : (0 : ZMod 2) ∈ (ExpChar.artinSchreierHom (ZMod 2) 2).range :=
    ⟨0, by simp⟩
  have h1_nmem : (1 : ZMod 2) ∉ (ExpChar.artinSchreierHom (ZMod 2) 2).range := by
    rintro ⟨w, hw⟩
    fin_cases w <;> revert hw <;> decide
  refine ⟨(artinSchreierPoly_splits_iff_mem_range 2 (0 : ZMod 2)).mpr h0_mem,
    (artinSchreierPoly_irred_iff_notMem_range 2 (0 : ZMod 2)).not.mpr (not_not.mpr h0_mem),
    (artinSchreierPoly_irred_iff_notMem_range 2 (1 : ZMod 2)).mpr h1_nmem,
    (artinSchreierPoly_splits_iff_mem_range 2 (1 : ZMod 2)).not.mpr h1_nmem⟩

end NonVacuityWitnesses

end PaperLib.FieldTheory.ArtinSchreierInterop
