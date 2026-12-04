module

public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherCriterion

import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherBase
import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherLocal
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.GroupTheory.GroupAction.Jordan
import Mathlib.GroupTheory.Sylow
import TauCeti.FieldTheory.Finite.FactorizationPattern
import TauCeti.FieldTheory.GaloisGroups.FrobeniusOrbits
import TauCeti.GroupTheory.Perm.MultipleTransitivity
import TauCeti.GroupTheory.Perm.Partition
import TauCeti.GroupTheory.Perm.Recognition
import TauCeti.NumberTheory.NumberField.Frobenius
import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
import TauCeti.NumberTheory.NumberField.SplittingField
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Approximation
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Global Realization and Proof of Schacher's Admissibility Theorem

This module completes the pure-proof under standard Lean axioms of Schacher's global admissibility
theorem
(`TauCeti.Algebra.exists_numberField_isBrauerAdmissibleGroup_proof`): every finite group `G` is
Brauer-admissible over some algebraic number field `K`.

## Proof architecture

1. **Dedekind's theorem and three-place `S_n`-criterion over any number field `F₀`**
   (`surjective_rootPerm_of_three_places`): for a monic polynomial `f ∈ (𝓞 F₀)[X]` of degree
   `n ≥ 2` with irreducible reduction at `w₁`, `(1, n - 1)` reduction at `w₂`, and
   single-quadratic plus odd-factors reduction at `w₃`, the root permutation action of
   `Gal(f.SplittingField / F₀)` is bijective onto `Equiv.Perm (fF.rootSet fF.SplittingField)`.
2. **Local-to-global conjugation (`exists_place_finrank_eq_of_localModel`)**: given a local
   degree-`n` separable model `h` for a subgroup `P ≤ G₀` at a place `v` of `F₀` and a global
   monic `f ∈ (𝓞 F₀)[X]` sufficiently close to `h` at `v` with full symmetric Galois group
   `S_n`, a suitable conjugate of a place `w₀` of `L = f.SplittingField` above `v` has
   decomposition group inside the regular Cayley copy `H ≅ G₀` of `Gal(L / F₀)` and yields a
   place `u` of `K = L ^ H` above `v` with `[L_w : K_u] = |P|`.
3. **Global assembly (`exists_numberField_isBrauerAdmissibleGroup_proof`)**: combine
   `SchacherBase.exists_base_numberField`, `SchacherLocal`, simultaneous approximation
   (`HeightOneSpectrum.exists_forall_valued_sub_le`), and Schacher's double-place criterion
   (`isBrauerAdmissibleGroup_iff_exists_double_place`).
-/

public section

noncomputable section

open Polynomial IsDedekindDomain
open scoped NumberField ValuativeRel AdicCompletionExtension Pointwise

namespace TauCeti.Algebra

universe u

section DedekindOverNumberField

/-- Direct permutation action of `Gal(f.SplittingField / F)` on `f.rootSet f.SplittingField`,
avoiding the `Algebra f.SplittingField f.SplittingField` diamond. -/
private def rootPerm {F : Type*} [Field F] (f : F[X]) :
    (f.SplittingField ≃ₐ[F] f.SplittingField) →* Equiv.Perm (f.rootSet f.SplittingField) where
  toFun σ :=
    { toFun := fun r ↦ ⟨σ r.1, Polynomial.rootSet_mapsTo σ.toAlgHom r.2⟩
      invFun := fun r ↦ ⟨σ.symm r.1, Polynomial.rootSet_mapsTo σ.symm.toAlgHom r.2⟩
      left_inv := fun r ↦ Subtype.ext (σ.symm_apply_apply r.1)
      right_inv := fun r ↦ Subtype.ext (σ.apply_symm_apply r.1) }
  map_one' := by ext r; rfl
  map_mul' _ _ := by ext r; rfl

@[simp]
private theorem coe_rootPerm_apply {F : Type*} [Field F] (f : F[X])
    (σ : f.SplittingField ≃ₐ[F] f.SplittingField) (r : f.rootSet f.SplittingField) :
    (rootPerm f σ r : f.SplittingField) = σ r := rfl

private theorem rootPerm_injective {F : Type*} [Field F] (f : F[X]) :
    Function.Injective (rootPerm f) := by
  rw [injective_iff_map_eq_one]
  intro σ hσ
  have hadj : Algebra.adjoin F (f.rootSet f.SplittingField) = ⊤ :=
    Polynomial.IsSplittingField.adjoin_rootSet f.SplittingField f
  apply AlgEquiv.coe_toAlgHom_injective
  refine AlgHom.ext_of_adjoin_eq_top hadj fun x hx ↦ ?_
  have h1 := congrArg
    (fun π : Equiv.Perm (f.rootSet f.SplittingField) ↦ (π ⟨x, hx⟩ : f.SplittingField)) hσ
  simpa using h1

/-- The roots of a monic polynomial `f ∈ (𝓞 F₀)[X]` splitting in a number field `L / F₀` are
algebraic integers in `𝓞 L`. -/
private theorem exists_multiset_map_algebraMap_eq_roots_nf
    {F₀ L : Type*} [Field F₀] [Field L] [NumberField L] [Algebra F₀ L]
    {f : (𝓞 F₀)[X]} (hf : f.Monic)
    (hsplit : ((f.map (algebraMap (𝓞 F₀) F₀)).map (algebraMap F₀ L)).Splits) :
    ∃ t : Multiset (𝓞 L),
      t.map (algebraMap (𝓞 L) L) =
        ((f.map (algebraMap (𝓞 F₀) F₀)).map (algebraMap F₀ L)).roots ∧
      f.map (algebraMap (𝓞 F₀) (𝓞 L)) = (t.map fun a ↦ X - C a).prod := by
  classical
  set fL := (f.map (algebraMap (𝓞 F₀) F₀)).map (algebraMap F₀ L) with hfL
  have hint_F₀ : ∀ x ∈ fL.roots, IsIntegral (𝓞 F₀) x := fun x hx ↦
    ⟨f, hf, by
      have h0 : fL.eval x = 0 := (Polynomial.mem_roots'.mp hx).2
      rw [hfL, Polynomial.map_map, ← Polynomial.eval₂_eq_eval_map] at h0
      simpa [Polynomial.aeval_def, IsScalarTower.algebraMap_eq (𝓞 F₀) F₀ L] using h0⟩
  have hint_Z : ∀ x ∈ fL.roots, IsIntegral ℤ x := fun x hx ↦
    isIntegral_trans (R := ℤ) (A := 𝓞 F₀) (B := L) x (hint_F₀ x hx)
  obtain ⟨t, ht⟩ : ∃ t : Multiset (𝓞 L), t.map (algebraMap (𝓞 L) L) = fL.roots :=
    ⟨fL.roots.attach.map fun x ↦ IsIntegralClosure.mk' (𝓞 L) x.1 (hint_Z x.1 x.2), by
      simp [Multiset.map_map, IsIntegralClosure.algebraMap_mk']⟩
  refine ⟨t, ht, ?_⟩
  refine Polynomial.map_injective _ (FaithfulSMul.algebraMap_injective (𝓞 L) L) ?_
  have hmap_eq : (f.map (algebraMap (𝓞 F₀) (𝓞 L))).map (algebraMap (𝓞 L) L) = fL := by
    simp only [hfL, Polynomial.map_map]
    congr 1
  rw [hmap_eq, hsplit.eq_prod_roots_of_monic ((hf.map _).map _), ← ht]
  simp [Polynomial.map_multiset_prod, Multiset.map_map]

/-- **Dedekind's theorem over a number field `F₀`.** If `f ∈ (𝓞 F₀)[X]` is monic and
squarefree modulo a finite place `w` of `F₀`, then `fF` is separable over `F₀` and some
`σ ∈ Gal(fF.SplittingField / F₀)` induces a root permutation whose full cycle type equals the
multiset of degrees of the irreducible factors of `f mod w`. -/
private theorem exists_rootPerm_fullCycleType_eq_of_squarefree_mod
    {F₀ : Type*} [Field F₀] [NumberField F₀]
    {f : (𝓞 F₀)[X]} (hf : f.Monic) (w : HeightOneSpectrum (𝓞 F₀))
    (hsq : Squarefree (f.map (Ideal.Quotient.mk w.asIdeal))) :
    let fF := f.map (algebraMap (𝓞 F₀) F₀)
    fF.Separable ∧
      ∃ σ : fF.SplittingField ≃ₐ[F₀] fF.SplittingField,
        let _ : Fintype (fF.rootSet fF.SplittingField) := Fintype.ofFinite _
        let _ : DecidableEq (fF.rootSet fF.SplittingField) := Classical.decEq _
        let _ : Field (𝓞 F₀ ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
        let _ : DecidableEq (𝓞 F₀ ⧸ w.asIdeal) := Classical.decEq _
        (rootPerm fF σ).fullCycleType =
          (UniqueFactorizationMonoid.normalizedFactors
            (f.map (Ideal.Quotient.mk w.asIdeal))).map natDegree := by
  classical
  set fF := f.map (algebraMap (𝓞 F₀) F₀) with hfF
  let L := fF.SplittingField
  have _ : NumberField L := Polynomial.SplittingField.instNumberField fF
  have hsplit_L : (fF.map (algebraMap F₀ L)).Splits :=
    Polynomial.SplittingField.splits fF
  obtain ⟨t, ht, hfO⟩ := exists_multiset_map_algebraMap_eq_roots_nf (L := L) hf hsplit_L
  obtain ⟨Q, hQm, hQw⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) w.asIdeal
  have _ : Q.IsPrime := hQm.isPrime
  have _ : Q.LiesOver w.asIdeal := hQw
  have hQ_ne : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q
  have _ : w.asIdeal.IsMaximal := w.isMaximal
  let _ : Field (𝓞 F₀ ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
  let _ : Field (𝓞 L ⧸ Q) := Ideal.Quotient.field Q
  have _ : Finite (𝓞 F₀ ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  have _ : Finite (𝓞 L ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient hQ_ne
  let _ : Fintype (𝓞 F₀ ⧸ w.asIdeal) := Fintype.ofFinite _
  let ι : (𝓞 F₀ ⧸ w.asIdeal) →+* (𝓞 L ⧸ Q) :=
    Ideal.quotientMap Q (algebraMap (𝓞 F₀) (𝓞 L))
      (Ideal.LiesOver.over (P := Q) (p := w.asIdeal)).le
  let _ : Algebra (𝓞 F₀ ⧸ w.asIdeal) (𝓞 L ⧸ Q) := ι.toAlgebra
  have _ : Algebra.IsAlgebraic (𝓞 F₀ ⧸ w.asIdeal) (𝓞 L ⧸ Q) :=
    Algebra.IsAlgebraic.of_finite _ _
  let g := f.map (Ideal.Quotient.mk w.asIdeal)
  have hsep_g : g.Separable := PerfectField.separable_iff_squarefree.mpr hsq
  have hg_map : g.map (algebraMap (𝓞 F₀ ⧸ w.asIdeal) (𝓞 L ⧸ Q)) =
      ((t.map (Ideal.Quotient.mk Q)).map fun a ↦ X - C a).prod := by
    have hcomp :
        (algebraMap (𝓞 F₀ ⧸ w.asIdeal) (𝓞 L ⧸ Q)).comp (Ideal.Quotient.mk w.asIdeal) =
          (Ideal.Quotient.mk Q).comp (algebraMap (𝓞 F₀) (𝓞 L)) := by
      ext x
      rfl
    rw [show g = f.map (Ideal.Quotient.mk w.asIdeal) from rfl, Polynomial.map_map, hcomp,
      ← Polynomial.map_map, hfO]
    simp [Polynomial.map_multiset_prod, Multiset.map_map]
  have hroots_g : (g.map (algebraMap (𝓞 F₀ ⧸ w.asIdeal) (𝓞 L ⧸ Q))).roots =
      t.map (Ideal.Quotient.mk Q) := by
    rw [hg_map, Polynomial.roots_multiset_prod_X_sub_C]
  have hnodup_Q : (t.map (Ideal.Quotient.mk Q)).Nodup :=
    hroots_g ▸ Polynomial.nodup_roots hsep_g.map
  have hnodup_t : t.Nodup := Multiset.Nodup.of_map _ hnodup_Q
  have hnodup_L : (fF.map (algebraMap F₀ L)).roots.Nodup := by
    rw [← ht]
    exact hnodup_t.map (FaithfulSMul.algebraMap_injective (𝓞 L) L)
  have hfF_sep : fF.Separable :=
    (Polynomial.nodup_aroots_iff_of_splits (hf.map _).ne_zero hsplit_L).mp hnodup_L
  have _ : IsGalois F₀ L := IsGalois.of_separable_splitting_field hfF_sep
  have hsplit_g : (g.map (algebraMap (𝓞 F₀ ⧸ w.asIdeal) (𝓞 L ⧸ Q))).Splits := by
    rw [hg_map]
    refine Splits.multisetProd fun p hp ↦ ?_
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hp
    exact Splits.X_sub_C a
  have _ : Fact ((g.map (algebraMap (𝓞 F₀ ⧸ w.asIdeal) (𝓞 L ⧸ Q))).Splits) :=
    ⟨hsplit_g⟩
  have hmem_L (x : L) : x ∈ fF.rootSet L ↔ ∃ a ∈ t, algebraMap (𝓞 L) L a = x := by
    rw [Polynomial.rootSet_def, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.aroots_def,
      ← ht, Multiset.mem_map]
  have hmem_Q (z : 𝓞 L ⧸ Q) :
      z ∈ g.rootSet (𝓞 L ⧸ Q) ↔ z ∈ t.map (Ideal.Quotient.mk Q) := by
    rw [Polynomial.rootSet_def, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.aroots_def,
      hroots_g]
  let red (x : fF.rootSet L) : g.rootSet (𝓞 L ⧸ Q) :=
    ⟨Ideal.Quotient.mk Q ((hmem_L x.1).mp x.2).choose,
      (hmem_Q _).mpr (Multiset.mem_map_of_mem _ ((hmem_L x.1).mp x.2).choose_spec.1)⟩
  have hred (x : fF.rootSet L) (y : 𝓞 L) (hy : algebraMap (𝓞 L) L y = x.1) :
      (red x : 𝓞 L ⧸ Q) = Ideal.Quotient.mk Q y := by
    obtain rfl : ((hmem_L x.1).mp x.2).choose = y :=
      FaithfulSMul.algebraMap_injective (𝓞 L) L
        (((hmem_L x.1).mp x.2).choose_spec.2.trans hy.symm)
    rfl
  have hred_bij : Function.Bijective red := by
    refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ hxy ↦ ?_, fun z ↦ ?_⟩
    · obtain ⟨a, ha, rfl⟩ := (hmem_L x).mp hx
      obtain ⟨b, hb, rfl⟩ := (hmem_L y).mp hy
      rw [Subtype.ext_iff, hred _ a rfl, hred _ b rfl] at hxy
      obtain rfl := Multiset.inj_on_of_nodup_map hnodup_Q a ha b hb hxy
      rfl
    · obtain ⟨a, ha, hz⟩ := Multiset.mem_map.mp ((hmem_Q z.1).mp z.2)
      refine ⟨⟨_, (hmem_L _).mpr ⟨a, ha, rfl⟩⟩, Subtype.ext ?_⟩
      rw [hred _ a rfl, hz]
  let e : fF.rootSet L ≃ g.rootSet (𝓞 L ⧸ Q) := Equiv.ofBijective red hred_bij
  obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt F₀ Q hQ_ne
  refine ⟨hfF_sep, σ, ?_⟩
  dsimp only
  let _ : Fintype (fF.rootSet L) := Fintype.ofFinite _
  let _ : Fintype (g.rootSet (𝓞 L ⧸ Q)) := g.rootSetFintype (𝓞 L ⧸ Q)
  have h1 : (Equiv.permCongr e (rootPerm fF σ)).fullCycleType =
      (UniqueFactorizationMonoid.normalizedFactors g).map natDegree := by
    refine TauCeti.FiniteField.fullCycleType_eq_map_natDegree_normalizedFactors (𝓞 L ⧸ Q) hsq _
      fun z ↦ ?_
    obtain ⟨x, rfl⟩ := e.surjective z
    obtain ⟨y, hy_mem, hy⟩ := (hmem_L x.1).mp x.2
    have hσy : algebraMap (𝓞 L) L (σ • y) = (rootPerm fF σ x : L) := by
      rw [NumberField.algebraMap_smul_eq_apply, hy]
      rfl
    have hcard :
        Nat.card (𝓞 F₀ ⧸ Q.under (𝓞 F₀)) = Fintype.card (𝓞 F₀ ⧸ w.asIdeal) := by
      rw [← Ideal.LiesOver.over (P := Q) (p := w.asIdeal), Nat.card_eq_fintype_card]
    have hfrob : Ideal.Quotient.mk Q (σ • y) =
        (Ideal.Quotient.mk Q y) ^ Fintype.card (𝓞 F₀ ⧸ w.asIdeal) := by
      rw [← map_pow, Ideal.Quotient.eq, ← hcard]
      exact hσ y
    rw [Equiv.permCongr_apply, e.symm_apply_apply]
    change (red (rootPerm fF σ x) : 𝓞 L ⧸ Q) =
      (red x : 𝓞 L ⧸ Q) ^ Fintype.card (𝓞 F₀ ⧸ w.asIdeal)
    rw [hred _ _ hσy, hred x y hy, hfrob]
  convert (Equiv.Perm.fullCycleType_permCongr e (rootPerm fF σ)).symm.trans h1

/-- **Three-place `S_n`-criterion over a number field `F₀`.** If `f ∈ (𝓞 F₀)[X]` is monic of
degree `n ≥ 2` and reduces modulo three places `w₁, w₂, w₃` to an irreducible polynomial, a
squarefree `(1, n - 1)`-polynomial, and a squarefree single-quadratic plus odd-factors polynomial
respectively, then `fF` is separable and `rootPerm fF` is surjective onto `S_n`. -/
private theorem surjective_rootPerm_of_three_places
    {F₀ : Type*} [Field F₀] [NumberField F₀]
    {f : (𝓞 F₀)[X]} (hf : f.Monic) (hdeg : 2 ≤ f.natDegree)
    (w₁ w₂ w₃ : HeightOneSpectrum (𝓞 F₀))
    (hw₁ : Irreducible (f.map (Ideal.Quotient.mk w₁.asIdeal)))
    (hw₂_sq : Squarefree (f.map (Ideal.Quotient.mk w₂.asIdeal)))
    (hw₂_fac :
      let _ : Field (𝓞 F₀ ⧸ w₂.asIdeal) := Ideal.Quotient.field w₂.asIdeal
      let _ : DecidableEq (𝓞 F₀ ⧸ w₂.asIdeal) := Classical.decEq _
      (UniqueFactorizationMonoid.normalizedFactors
        (f.map (Ideal.Quotient.mk w₂.asIdeal))).map natDegree = {1, f.natDegree - 1})
    (hw₃_sq : Squarefree (f.map (Ideal.Quotient.mk w₃.asIdeal)))
    (hw₃_two :
      let _ : Field (𝓞 F₀ ⧸ w₃.asIdeal) := Ideal.Quotient.field w₃.asIdeal
      let _ : DecidableEq (𝓞 F₀ ⧸ w₃.asIdeal) := Classical.decEq _
      ((UniqueFactorizationMonoid.normalizedFactors
        (f.map (Ideal.Quotient.mk w₃.asIdeal))).map natDegree).count 2 = 1)
    (hw₃_odd :
      let _ : Field (𝓞 F₀ ⧸ w₃.asIdeal) := Ideal.Quotient.field w₃.asIdeal
      let _ : DecidableEq (𝓞 F₀ ⧸ w₃.asIdeal) := Classical.decEq _
      ∀ d ∈ (UniqueFactorizationMonoid.normalizedFactors
        (f.map (Ideal.Quotient.mk w₃.asIdeal))).map natDegree, d ≠ 2 → Odd d) :
    let fF := f.map (algebraMap (𝓞 F₀) F₀)
    fF.Separable ∧ Function.Surjective (rootPerm fF) := by
  classical
  set fF := f.map (algebraMap (𝓞 F₀) F₀) with hfF
  let L := fF.SplittingField
  let _ : Fintype (fF.rootSet L) := Fintype.ofFinite _
  let _ : DecidableEq (fF.rootSet L) := Classical.decEq _
  obtain ⟨hfF_sep, σ₁, hσ₁⟩ :=
    exists_rootPerm_fullCycleType_eq_of_squarefree_mod hf w₁ hw₁.squarefree
  refine ⟨hfF_sep, ?_⟩
  have hcard : Fintype.card (fF.rootSet L) = f.natDegree := by
    have h1 := Polynomial.card_rootSet_eq_natDegree hfF_sep (Polynomial.SplittingField.splits fF)
    rw [hf.natDegree_map] at h1
    convert h1
  let G_im : Subgroup (Equiv.Perm (fF.rootSet L)) := (rootPerm fF).range
  -- Place `w₁`: irreducible reduction gives a full `n`-cycle, hence transitivity.
  have hπ₁_full : (rootPerm fF σ₁).fullCycleType = {f.natDegree} := by
    let _ : Field (𝓞 F₀ ⧸ w₁.asIdeal) := Ideal.Quotient.field w₁.asIdeal
    let _ : DecidableEq (𝓞 F₀ ⧸ w₁.asIdeal) := Classical.decEq _
    have hmon1 : (f.map (Ideal.Quotient.mk w₁.asIdeal)).Monic := hf.map _
    have hfac1 : UniqueFactorizationMonoid.normalizedFactors
        (f.map (Ideal.Quotient.mk w₁.asIdeal)) = {f.map (Ideal.Quotient.mk w₁.asIdeal)} := by
      rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hw₁, hmon1.normalize_eq_self]
    rw [hσ₁, hfac1, Multiset.map_singleton, hf.natDegree_map]
  have hπ₁_cyc : (rootPerm fF σ₁).cycleType = {f.natDegree} := by
    rw [← Equiv.Perm.filter_fullCycleType_eq_cycleType, hπ₁_full]
    simp [hdeg]
  obtain ⟨hcyc₁, hsupp₁_card⟩ := Equiv.Perm.cycleType_eq_singleton_iff.mp hπ₁_cyc
  have hsupp₁ : (rootPerm fF σ₁).support = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hsupp₁_card, hcard])
  have htrans : MulAction.IsPretransitive G_im (fF.rootSet L) := by
    refine ⟨fun x y ↦ ?_⟩
    have hx : x ∈ (rootPerm fF σ₁).support := hsupp₁ ▸ Finset.mem_univ x
    have hy : y ∈ (rootPerm fF σ₁).support := hsupp₁ ▸ Finset.mem_univ y
    have hsame : (rootPerm fF σ₁).SameCycle x y := hcyc₁.sameCycle
      ((Equiv.Perm.mem_support).mp hx) ((Equiv.Perm.mem_support).mp hy)
    obtain ⟨k, hk⟩ := hsame
    exact ⟨⟨(rootPerm fF σ₁) ^ k,
      zpow_mem (MonoidHom.mem_range.mpr ⟨σ₁, rfl⟩) k⟩, hk⟩
  -- Place `w₃`: single quadratic factor + odd others gives a transposition `τ ∈ G_im`.
  obtain ⟨_, σ₃, hσ₃⟩ :=
    exists_rootPerm_fullCycleType_eq_of_squarefree_mod hf w₃ hw₃_sq
  have hcount2 : (rootPerm fF σ₃).cycleType.count 2 = 1 := by
    rw [← Equiv.Perm.count_fullCycleType_of_ne_one _ (by decide), hσ₃]
    exact hw₃_two
  have hodd3 : ∀ k ∈ (rootPerm fF σ₃).cycleType, k ≠ 2 → Odd k := by
    intro k hk hk2
    have hk' : k ∈ (rootPerm fF σ₃).fullCycleType := by
      rw [← Equiv.Perm.filter_fullCycleType_eq_cycleType] at hk
      exact Multiset.mem_of_mem_filter hk
    rw [hσ₃] at hk'
    exact hw₃_odd k hk' hk2
  obtain ⟨k, -, hτ_swap⟩ := (rootPerm fF σ₃).exists_odd_isSwap_pow hcount2 hodd3
  let τ : Equiv.Perm (fF.rootSet L) := (rootPerm fF σ₃) ^ k
  have hτ_mem : τ ∈ G_im := pow_mem (MonoidHom.mem_range.mpr ⟨σ₃, rfl⟩) k
  -- Split into `n = 2` (prime degree) vs `n ≥ 3` (use `w₂` for primitivity).
  rw [← MonoidHom.range_eq_top]
  rcases hdeg.eq_or_lt with h2 | h3
  · refine TauCeti.subgroup_eq_top_of_isPretransitive_of_prime_card_of_isSwap_mem htrans
      (by rw [Nat.card_eq_fintype_card, hcard, ← h2]; exact Nat.prime_two) τ hτ_swap hτ_mem
  · obtain ⟨_, σ₂, hσ₂⟩ :=
      exists_rootPerm_fullCycleType_eq_of_squarefree_mod hf w₂ hw₂_sq
    have hπ₂_cyc : (rootPerm fF σ₂).cycleType = {f.natDegree - 1} := by
      rw [← Equiv.Perm.filter_fullCycleType_eq_cycleType, hσ₂, hw₂_fac]
      have hn : 2 ≤ f.natDegree - 1 := by omega
      simp [hn, Multiset.filter_singleton]
    obtain ⟨hcyc₂, hsupp₂_card⟩ := Equiv.Perm.cycleType_eq_singleton_iff.mp hπ₂_cyc
    have hprim := TauCeti.isPreprimitive_of_isCycle_mem_of_card_support_add_one_eq_card
      G_im hcyc₂ (MonoidHom.mem_range.mpr ⟨σ₂, rfl⟩) (by rw [hsupp₂_card, hcard]; omega)
    exact Equiv.Perm.subgroup_eq_top_of_isPreprimitive_of_isSwap_mem hprim τ hτ_swap hτ_mem

end DedekindOverNumberField

section GlobalRealization

/-- Action of `σ : L ≃ₐ[F₀] L` on a height-one prime `w₀` of `𝓞 L` lying over `v`, giving
another height-one prime `w` with `w.asIdeal = σ • w₀.asIdeal` still lying over `v`. -/
private def smulHeightOneSpectrum
    {F₀ L : Type*} [Field F₀] [Field L] [Algebra F₀ L]
    (σ : L ≃ₐ[F₀] L) (w₀ : HeightOneSpectrum (𝓞 L)) : HeightOneSpectrum (𝓞 L) where
  asIdeal := σ • w₀.asIdeal
  isPrime := by
    let e := MulSemiringAction.toRingEquiv (L ≃ₐ[F₀] L) (𝓞 L) σ
    change (Ideal.map e w₀.asIdeal).IsPrime
    exact Ideal.map_isPrime_of_equiv e
  ne_bot := by
    let e := MulSemiringAction.toRingEquiv (L ≃ₐ[F₀] L) (𝓞 L) σ
    change Ideal.map e w₀.asIdeal ≠ ⊥
    intro hbot
    apply w₀.ne_bot
    rw [eq_bot_iff]
    intro x hx
    have h0 : e x = 0 := Ideal.mem_bot.mp (hbot ▸ Ideal.mem_map_of_mem e hx)
    exact Ideal.mem_bot.mpr (e.injective (h0.trans (map_zero e).symm))

private theorem smulHeightOneSpectrum_liesOver
    {F₀ L : Type*} [Field F₀] [Field L] [NumberField L] [Algebra F₀ L]
    (v : HeightOneSpectrum (𝓞 F₀)) (σ : L ≃ₐ[F₀] L) (w₀ : HeightOneSpectrum (𝓞 L))
    [w₀.asIdeal.LiesOver v.asIdeal] :
    (smulHeightOneSpectrum σ w₀).asIdeal.LiesOver v.asIdeal := by
  refine ⟨?_⟩
  ext x
  rw [Ideal.mem_comap]
  let e := MulSemiringAction.toRingEquiv (L ≃ₐ[F₀] L) (𝓞 L) σ
  change x ∈ v.asIdeal ↔ algebraMap (𝓞 F₀) (𝓞 L) x ∈ Ideal.map e w₀.asIdeal
  rw [Ideal.mem_map_iff_of_surjective _ e.surjective]
  have hfix : e (algebraMap (𝓞 F₀) (𝓞 L) x) = algebraMap (𝓞 F₀) (𝓞 L) x := by
    apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    change algebraMap (𝓞 L) L (σ • algebraMap (𝓞 F₀) (𝓞 L) x) =
      algebraMap (𝓞 L) L (algebraMap (𝓞 F₀) (𝓞 L) x)
    rw [NumberField.algebraMap_smul_eq_apply,
      ← IsScalarTower.algebraMap_apply (𝓞 F₀) (𝓞 L) L,
      IsScalarTower.algebraMap_apply (𝓞 F₀) F₀ L, AlgEquiv.commutes]
  constructor
  · intro hx
    rw [Ideal.LiesOver.over (P := w₀.asIdeal) (p := v.asIdeal)] at hx
    exact ⟨algebraMap (𝓞 F₀) (𝓞 L) x, Ideal.mem_comap.mp hx, hfix⟩
  · rintro ⟨y, hy, hyx⟩
    have hy_eq : y = algebraMap (𝓞 F₀) (𝓞 L) x := e.injective (hyx.trans hfix.symm)
    rw [hy_eq] at hy
    rw [Ideal.LiesOver.over (P := w₀.asIdeal) (p := v.asIdeal)]
    exact hy

/-- Constructing a monic polynomial `X ^ n + ∑ m : Fin n, C (c m) * X ^ m` and recording its
coefficients, degree, and monicity. -/
private def mkMonicPoly {R : Type*} [CommRing R] (n : ℕ) (c : Fin n → R) : R[X] :=
  X ^ n + ∑ m : Fin n, C (c m) * X ^ m.1

private theorem coeff_finset_sum {R ι : Type*} [CommRing R] (s : Finset ι) (g : ι → R[X])
    (k : ℕ) : (∑ m ∈ s, g m).coeff k = ∑ m ∈ s, (g m).coeff k := by
  change (Polynomial.lcoeff R k) (∑ m ∈ s, g m) = ∑ m ∈ s, (Polynomial.lcoeff R k) (g m)
  exact map_sum (Polynomial.lcoeff R k) g s

private theorem coeff_mkMonicPoly_lt {R : Type*} [CommRing R] (n : ℕ) (c : Fin n → R)
    {k : ℕ} (hk : k < n) : (mkMonicPoly n c).coeff k = c ⟨k, hk⟩ := by
  rw [mkMonicPoly, Polynomial.coeff_add, Polynomial.coeff_X_pow, coeff_finset_sum,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hk.ne), zero_add]
  rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin n)]
  · simp
  · intro m _ hm
    have hne : k ≠ m.1 := fun h ↦ hm (Fin.ext h.symm)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem coeff_mkMonicPoly_eq {R : Type*} [CommRing R] (n : ℕ) (c : Fin n → R) :
    (mkMonicPoly n c).coeff n = 1 := by
  rw [mkMonicPoly, Polynomial.coeff_add, Polynomial.coeff_X_pow, coeff_finset_sum]
  simp only [↓reduceIte]
  have h0 : ∑ m : Fin n, (C (c m) * X ^ m.1).coeff n = 0 :=
    Finset.sum_eq_zero fun m _ ↦ by
      have hne : n ≠ m.1 := ne_of_gt m.2
      simp [hne]
  rw [h0, add_zero]

private theorem coeff_mkMonicPoly_gt {R : Type*} [CommRing R] (n : ℕ) (c : Fin n → R)
    {k : ℕ} (hk : n < k) : (mkMonicPoly n c).coeff k = 0 := by
  rw [mkMonicPoly, Polynomial.coeff_add, Polynomial.coeff_X_pow, coeff_finset_sum,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hk.ne'), zero_add]
  exact Finset.sum_eq_zero fun m _ ↦ by
    have hne : k ≠ m.1 := by omega
    simp [hne]

private theorem natDegree_mkMonicPoly {R : Type*} [CommRing R] [Nontrivial R]
    (n : ℕ) (c : Fin n → R) : (mkMonicPoly n c).natDegree = n := by
  refine le_antisymm ?_ ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    exact fun k hk ↦ coeff_mkMonicPoly_gt n c hk
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [coeff_mkMonicPoly_eq]
    exact one_ne_zero

private theorem monic_mkMonicPoly {R : Type*} [CommRing R] [Nontrivial R]
    (n : ℕ) (c : Fin n → R) : (mkMonicPoly n c).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_mkMonicPoly, coeff_mkMonicPoly_eq]

/-- Bundled local realization package at a finite place `v` of `F₀` for a subgroup `P ≤ G₀`:
a local Galois extension `M / (F₀)_v` with Galois group `P`, a monic degree-`|G₀|` separable
model `h ∈ 𝒪[(F₀)_v][X]` with equivariant root labeling `ψ`, and a Hensel perturbation bound
`T : ℕ`. -/
private structure LocalModel (G₀ : Type) [Group G₀] (F₀ : Type)
    [Field F₀] [NumberField F₀]
    (v : HeightOneSpectrum (𝓞 F₀)) (P : Subgroup G₀) where
  M : IntermediateField (v.adicCompletion F₀) (SeparableClosure (v.adicCompletion F₀))
  hfin : FiniteDimensional (v.adicCompletion F₀) M
  hgal : IsGalois (v.adicCompletion F₀) M
  e : (M ≃ₐ[v.adicCompletion F₀] M) ≃* P
  h : 𝒪[v.adicCompletion F₀][X]
  h_mon : h.Monic
  h_deg : h.natDegree = Nat.card G₀
  h_sep : (h.map (algebraMap 𝒪[v.adicCompletion F₀] (v.adicCompletion F₀))).Separable
  h_split : Polynomial.IsSplittingField (v.adicCompletion F₀) M
    (h.map (algebraMap 𝒪[v.adicCompletion F₀] (v.adicCompletion F₀)))
  ψ : G₀ ≃ (h.map (algebraMap 𝒪[v.adicCompletion F₀] (v.adicCompletion F₀))).rootSet M
  hψ : ∀ (σ : M ≃ₐ[v.adicCompletion F₀] M) (g : G₀),
    (ψ ((e σ : G₀) * g) : M) = σ (ψ g : M)
  T : ℕ
  hT : ∀ f_O : 𝒪[v.adicCompletion F₀][X], f_O.Monic → f_O.natDegree = Nat.card G₀ →
    (∀ k : ℕ, f_O.coeff k - h.coeff k ∈ 𝓂[v.adicCompletion F₀] ^ T) →
    (f_O.map (algebraMap 𝒪[v.adicCompletion F₀] (v.adicCompletion F₀))).Separable ∧
    Polynomial.IsSplittingField (v.adicCompletion F₀) M
      (f_O.map (algebraMap 𝒪[v.adicCompletion F₀] (v.adicCompletion F₀))) ∧
    ∃ φ : (h.map (algebraMap 𝒪[v.adicCompletion F₀] (v.adicCompletion F₀))).rootSet M ≃
        (f_O.map (algebraMap 𝒪[v.adicCompletion F₀] (v.adicCompletion F₀))).rootSet M,
      ∀ (σ : M ≃ₐ[v.adicCompletion F₀] M)
        (r r' : (h.map (algebraMap 𝒪[v.adicCompletion F₀] (v.adicCompletion F₀))).rootSet M),
        (r' : M) = σ (r : M) → (φ r' : M) = σ (φ r : M)

/-- Construct a `LocalModel` at a place `v` of `F₀` lying above `p` for a Sylow `p`-subgroup
`P : Sylow p G₀`. -/
private theorem exists_localModel
    (G₀ : Type) [Group G₀] [Finite G₀] (F₀ : Type) [Field F₀] [NumberField F₀]
    (p : ℕ) [Fact p.Prime] (P : Sylow p G₀) (v : HeightOneSpectrum (𝓞 F₀))
    [v.asIdeal.LiesOver (ratPlace p Fact.out).asIdeal]
    (hmu : ∃ ζ : v.adicCompletion F₀, IsPrimitiveRoot ζ p)
    (hmu4 : p = 2 → ∃ ζ : v.adicCompletion F₀, IsPrimitiveRoot ζ 4)
    (hdeg : 2 * Nat.card G₀ ≤
      Module.finrank ((ratPlace p Fact.out).adicCompletion ℚ) (v.adicCompletion F₀)) :
    Nonempty (LocalModel G₀ F₀ v P.toSubgroup) := by
  let E := v.adicCompletion F₀
  have _ : Finite (𝓞 F₀ ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have hP_le : Nat.card P ≤ Nat.card G₀ :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  obtain ⟨M, hMfin, hMgal, ⟨e⟩⟩ :=
    exists_local_isGalois_mulEquiv_adicCompletion p P P.isPGroup v
      hmu hmu4 (le_trans (Nat.mul_le_mul_left 2 hP_le) hdeg)
  let _ := hMfin; let _ := hMgal
  let eSub : (M ≃ₐ[E] M) ≃* P.toSubgroup := e
  obtain ⟨h, hh_mon, hh_deg, hh_sep, hh_split, ψ, hψ⟩ :=
    exists_local_separable_model G₀ P.toSubgroup E M eSub
  obtain ⟨T, hT⟩ := exists_local_perturbation_bound E M h hh_mon hh_sep hh_split
  exact ⟨{
    M := M
    hfin := hMfin
    hgal := hMgal
    e := eSub
    h := h
    h_mon := hh_mon
    h_deg := hh_deg
    h_sep := hh_sep
    h_split := hh_split
    ψ := ψ
    hψ := hψ
    T := T
    hT := fun f_O hf_mon hf_deg hf_close ↦
      hT f_O hf_mon (hf_deg.trans hh_deg.symm) hf_close }⟩

/-- Local-to-global conjugation: if `f ∈ (𝓞 F₀)[X]` has full symmetric Galois group
`S_{|G₀|}`, `H = ι.range ≤ Gal(L / F₀)` is the regular Cayley copy of `G₀` acting via
`η : G₀ ≃ fF.rootSet L`, `K = L ^ H`, and `f` approximates a `LocalModel` for `P` at `v` to
precision `T`, then there exist `u` of `𝓞 K` above `v` and `w` of `𝓞 L` above `u` with
`[L_w : K_u] = |P|`. -/
private theorem exists_place_finrank_eq_of_localModel
    {G₀ : Type} [Group G₀]
    {F₀ : Type} [Field F₀] [NumberField F₀]
    {f : (𝓞 F₀)[X]} (hf_mon : f.Monic) (hf_deg : f.natDegree = Nat.card G₀)
    (hfF_sep : (f.map (algebraMap (𝓞 F₀) F₀)).Separable)
    (galEquiv : ((f.map (algebraMap (𝓞 F₀) F₀)).SplittingField ≃ₐ[F₀]
      (f.map (algebraMap (𝓞 F₀) F₀)).SplittingField) ≃*
      Equiv.Perm ((f.map (algebraMap (𝓞 F₀) F₀)).rootSet
        (f.map (algebraMap (𝓞 F₀) F₀)).SplittingField))
    (hgal_apply :
      ∀ σ r, ((galEquiv σ r) : (f.map (algebraMap (𝓞 F₀) F₀)).SplittingField) = σ r)
    (η : G₀ ≃ (f.map (algebraMap (𝓞 F₀) F₀)).rootSet
      (f.map (algebraMap (𝓞 F₀) F₀)).SplittingField)
    (ι : G₀ →* ((f.map (algebraMap (𝓞 F₀) F₀)).SplittingField ≃ₐ[F₀]
      (f.map (algebraMap (𝓞 F₀) F₀)).SplittingField))
    (hι_apply :
      ∀ x y : G₀, (ι x) (η y : (f.map (algebraMap (𝓞 F₀) F₀)).SplittingField) =
        (η (x * y) : (f.map (algebraMap (𝓞 F₀) F₀)).SplittingField))
    {v : HeightOneSpectrum (𝓞 F₀)} {P : Subgroup G₀} (lm : LocalModel G₀ F₀ v P)
    (hclose : ∀ k < Nat.card G₀,
      Valued.v (((lm.h.coeff k : 𝒪[v.adicCompletion F₀]) : v.adicCompletion F₀) -
        algebraMap (𝓞 F₀) (v.adicCompletion F₀) (f.coeff k)) ≤
        WithZero.exp (-(lm.T : ℤ))) :
    let fF := f.map (algebraMap (𝓞 F₀) F₀)
    let L := fF.SplittingField
    let _ : NumberField L := Polynomial.SplittingField.instNumberField fF
    let K := IntermediateField.fixedField ι.range
    let _ : NumberField K := NumberField.of_module_finite F₀ K
    ∃ (u : HeightOneSpectrum (𝓞 K)) (_ : u.asIdeal.LiesOver v.asIdeal)
      (w : HeightOneSpectrum (𝓞 L)) (_ : w.asIdeal.LiesOver u.asIdeal),
      Module.finrank (u.adicCompletion K) (w.adicCompletion L) = Nat.card P := by
  classical
  let fF : F₀[X] := f.map (algebraMap (𝓞 F₀) F₀)
  have hfF_deg : fF.natDegree = Nat.card G₀ := by rw [hf_mon.natDegree_map, hf_deg]
  let L := fF.SplittingField
  have _ : NumberField L := Polynomial.SplittingField.instNumberField fF
  have _ : IsGalois F₀ L := IsGalois.of_separable_splitting_field hfF_sep
  let H : Subgroup (L ≃ₐ[F₀] L) := ι.range
  let K := IntermediateField.fixedField H
  have _ : NumberField K := NumberField.of_module_finite F₀ K
  let E := v.adicCompletion F₀
  have _ : Finite (𝓞 F₀ ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let _ := lm.hfin; let _ := lm.hgal
  -- Map `f` to `𝒪[E][X]` and verify closeness to `lm.h` modulo `𝓂[E] ^ lm.T`.
  let φ_O : 𝓞 F₀ →+* 𝒪[E] :=
    (v.integerEquivAdicCompletionIntegers (K := F₀)).symm.toRingHom.comp
      (algebraMap (𝓞 F₀) (v.adicCompletionIntegers F₀))
  let f_O : 𝒪[E][X] := f.map φ_O
  let f_E : E[X] := f_O.map (algebraMap 𝒪[E] E)
  have hf_E_eq : f_E = fF.map (algebraMap F₀ E) := by
    simp only [f_E, f_O, fF, Polynomial.map_map]
    refine congrArg (f.map ·) (RingHom.ext fun x ↦ ?_)
    simp only [RingHom.comp_apply, φ_O, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    change ((v.integerEquivAdicCompletionIntegers (K := F₀)).symm
      (algebraMap (𝓞 F₀) (v.adicCompletionIntegers F₀) x) : E) = _
    rw [v.coe_integerEquivAdicCompletionIntegers_symm]
    rfl
  have hf_O_mon : f_O.Monic := hf_mon.map _
  have hf_O_deg : f_O.natDegree = Nat.card G₀ := by rw [hf_mon.natDegree_map, hf_deg]
  have hf_O_close (k : ℕ) : f_O.coeff k - lm.h.coeff k ∈ 𝓂[E] ^ lm.T := by
    rcases lt_or_ge k (Nat.card G₀) with hlt | hge
    · rw [v.mem_maximalIdeal_integer_pow_iff]
      have hcoeff_eq : ((f_O.coeff k : 𝒪[E]) : E) = algebraMap (𝓞 F₀) E (f.coeff k) := by
        rw [Polynomial.coeff_map]
        simp only [φ_O, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
        exact v.coe_integerEquivAdicCompletionIntegers_symm _
      change Valued.v (((f_O.coeff k : 𝒪[E]) : E) - ((lm.h.coeff k : 𝒪[E]) : E)) ≤ _
      rw [hcoeff_eq, Valuation.map_sub_swap]
      exact hclose k hlt
    · rcases hge.eq_or_lt with rfl | hgt
      · have h1 : f_O.coeff (Nat.card G₀) = 1 := by
          rw [← hf_O_deg, hf_O_mon.coeff_natDegree]
        have h2 : lm.h.coeff (Nat.card G₀) = 1 := by
          rw [← lm.h_deg, lm.h_mon.coeff_natDegree]
        rw [h1, h2, sub_self]
        exact Ideal.zero_mem _
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [lm.h_deg]; exact hgt), sub_self]
        exact Ideal.zero_mem _
  -- Perturb `lm.h` to `f_E`: `lm.M` is a splitting field of `f_E` with root labeling `α`.
  obtain ⟨hf_E_sep, hf_E_split, φ_loc, hφ_loc⟩ := lm.hT f_O hf_O_mon hf_O_deg hf_O_close
  let α : G₀ ≃ f_E.rootSet lm.M := lm.ψ.trans φ_loc
  have hα_equiv (σ : lm.M ≃ₐ[E] lm.M) (g : G₀) :
      (α ((lm.e σ : G₀) * g) : lm.M) = σ (α g : lm.M) :=
    hφ_loc σ (lm.ψ g) (lm.ψ ((lm.e σ : G₀) * g)) (lm.hψ σ g)
  -- Pick `w₀` of `𝓞 L` above `v` and show `w₀.adicCompletion L` splits `f_E`.
  obtain ⟨w₀, hw₀_over⟩ := exists_heightOneSpectrum_liesOver (L := L) v
  have _ : w₀.asIdeal.LiesOver v.asIdeal := hw₀_over
  let Lw₀ := w₀.adicCompletion L
  have _ : IsGalois E Lw₀ := HeightOneSpectrum.isGalois_adicCompletion v w₀
  have hf_E_Lw₀ : f_E.map (algebraMap E Lw₀) =
      (fF.map (algebraMap F₀ L)).map (algebraMap L Lw₀) := by
    rw [hf_E_eq]
    simp only [Polynomial.map_map]
    refine congrArg (fun φ : F₀ →+* Lw₀ ↦ fF.map φ) (RingHom.ext fun x ↦ ?_)
    simp only [RingHom.comp_apply]
    rw [← IsScalarTower.algebraMap_apply F₀ E Lw₀,
      ← IsScalarTower.algebraMap_apply F₀ L Lw₀]
  have hsplit_Lw₀ : (f_E.map (algebraMap E Lw₀)).Splits :=
    hf_E_Lw₀ ▸ (Polynomial.SplittingField.splits fF).map _
  have hadj_Lw₀ : Algebra.adjoin E (f_E.rootSet Lw₀) = ⊤ := by
    let A : IntermediateField E Lw₀ := IntermediateField.adjoin E (f_E.rootSet Lw₀)
    have hfix : A.fixingSubgroup = ⊥ := by
      rw [eq_bot_iff]
      intro τ hτ
      obtain ⟨σ, hσ⟩ := HeightOneSpectrum.decompositionHom_surjective v w₀ τ
      have hσ_fix : galEquiv (σ : L ≃ₐ[F₀] L) = 1 := by
        ext r
        apply (algebraMap L Lw₀).injective
        have hr_mem : algebraMap L Lw₀ r.1 ∈ f_E.rootSet Lw₀ := by
          rw [Polynomial.mem_rootSet]
          refine ⟨hf_E_sep.ne_zero, ?_⟩
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hf_E_Lw₀,
            Polynomial.eval_map_apply]
          have hr0 := Polynomial.aeval_eq_zero_of_mem_rootSet r.2
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hr0
          rw [hr0, map_zero]
        have hτ_r : τ (algebraMap L Lw₀ r.1) = algebraMap L Lw₀ r.1 :=
          hτ ⟨algebraMap L Lw₀ r.1, IntermediateField.subset_adjoin E _ hr_mem⟩
        rw [← hσ, HeightOneSpectrum.decompositionHom_algebraMap] at hτ_r
        rw [hgal_apply]
        exact hτ_r
      have hσ1 : (σ : L ≃ₐ[F₀] L) = 1 :=
        galEquiv.injective (hσ_fix.trans (map_one galEquiv).symm)
      have hσ_sub1 : σ = 1 := Subtype.ext hσ1
      rw [← hσ, hσ_sub1, map_one]
      exact Subgroup.one_mem _
    have hA_top : A = ⊤ := by
      rw [← IsGalois.fixedField_fixingSubgroup A, hfix, IntermediateField.fixedField_bot]
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ A.toSubalgebra := by rw [hA_top]; trivial
    rwa [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
      (fun y _ ↦ (Algebra.IsIntegral.isIntegral y).isAlgebraic)] at hx
  have _ : Polynomial.IsSplittingField E Lw₀ f_E := ⟨hsplit_Lw₀, hadj_Lw₀⟩
  have _ : Polynomial.IsSplittingField E lm.M f_E := hf_E_split
  let θ : Lw₀ ≃ₐ[E] lm.M :=
    (Polynomial.IsSplittingField.algEquiv Lw₀ f_E).trans
      (Polynomial.IsSplittingField.algEquiv lm.M f_E).symm
  -- Identify `fF.rootSet L ≃ f_E.rootSet lm.M` along `θ ∘ algebraMap L Lw₀`.
  let emb : fF.rootSet L → f_E.rootSet lm.M := fun r ↦
    ⟨θ (algebraMap L Lw₀ r.1), by
      rw [Polynomial.mem_rootSet]
      refine ⟨hf_E_sep.ne_zero, ?_⟩
      rw [Polynomial.aeval_algHom_apply]
      have hr0 : aeval (algebraMap L Lw₀ r.1) f_E = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hf_E_Lw₀,
          Polynomial.eval_map_apply]
        have h0 := Polynomial.aeval_eq_zero_of_mem_rootSet r.2
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at h0
        rw [h0, map_zero]
      rw [hr0, map_zero]⟩
  have hemb_inj : Function.Injective emb := fun r₁ r₂ h ↦
    Subtype.ext ((algebraMap L Lw₀).injective (θ.injective (Subtype.ext_iff.mp h)))
  have hcard_M : Nat.card (fF.rootSet L) = Nat.card (f_E.rootSet lm.M) := by
    let _ : Fintype (fF.rootSet L) := Fintype.ofFinite _
    let _ : Fintype (f_E.rootSet lm.M) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have h1 := Polynomial.card_rootSet_eq_natDegree hfF_sep (Polynomial.SplittingField.splits fF)
    have h2 := Polynomial.card_rootSet_eq_natDegree hf_E_sep
      (Polynomial.IsSplittingField.splits lm.M f_E)
    have hdeg_eq : f_E.natDegree = fF.natDegree := by
      rw [hf_O_mon.natDegree_map, hf_O_deg, hfF_deg]
    rw [hdeg_eq] at h2
    have h1' : Fintype.card (fF.rootSet L) = fF.natDegree := by convert h1
    have h2' : Fintype.card (f_E.rootSet lm.M) = fF.natDegree := by convert h2
    exact h1'.trans h2'.symm
  let β : fF.rootSet L ≃ f_E.rootSet lm.M :=
    Equiv.ofBijective emb ((Nat.bijective_iff_injective_and_card emb).mpr ⟨hemb_inj, hcard_M⟩)
  let γ : G₀ ≃ fF.rootSet L := α.trans β.symm
  -- Every `σ ∈ D(w₀)` acts on `γ g` as left multiplication by some `p_σ ∈ P`.
  have hD_act (σ : MulAction.stabilizer (L ≃ₐ[F₀] L) w₀.asIdeal) :
      ∃ p_σ : P,
        ∀ g : G₀, (σ : L ≃ₐ[F₀] L) (γ g : L) = (γ ((p_σ : G₀) * g) : L) := by
    let τ_M : lm.M ≃ₐ[E] lm.M :=
      AlgEquiv.autCongr θ (HeightOneSpectrum.decompositionHom v w₀ σ)
    refine ⟨lm.e τ_M, fun g ↦ ?_⟩
    apply (algebraMap L Lw₀).injective
    apply θ.injective
    have hβγ (x : G₀) : θ (algebraMap L Lw₀ (γ x : L)) = (α x : lm.M) :=
      congrArg Subtype.val (β.apply_symm_apply (α x))
    calc θ (algebraMap L Lw₀ ((σ : L ≃ₐ[F₀] L) (γ g : L)))
        = θ (HeightOneSpectrum.decompositionHom v w₀ σ (algebraMap L Lw₀ (γ g : L))) := by
            rw [HeightOneSpectrum.decompositionHom_algebraMap]
      _ = τ_M (θ (algebraMap L Lw₀ (γ g : L))) := by simp [τ_M, AlgEquiv.autCongr_apply]
      _ = τ_M (α g : lm.M) := by rw [hβγ g]
      _ = (α ((lm.e τ_M : G₀) * g) : lm.M) := (hα_equiv τ_M g).symm
      _ = θ (algebraMap L Lw₀ (γ ((lm.e τ_M : G₀) * g) : L)) := (hβγ _).symm
  -- Conjugate `w₀` by `g₀` carrying `γ g ↦ η g` so `D(g₀ • w₀) ≤ H`.
  let g₀ : L ≃ₐ[F₀] L := galEquiv.symm (γ.symm.trans η)
  have hg₀_apply (g : G₀) : g₀ (γ g : L) = (η g : L) := by
    have h1 : galEquiv g₀ = γ.symm.trans η := galEquiv.apply_symm_apply _
    have h2 := congrArg (fun π : Equiv.Perm (fF.rootSet L) ↦ (π (γ g) : L)) h1
    rw [hgal_apply] at h2
    simpa using h2
  let w : HeightOneSpectrum (𝓞 L) := smulHeightOneSpectrum g₀ w₀
  have hw_over : w.asIdeal.LiesOver v.asIdeal := smulHeightOneSpectrum_liesOver v g₀ w₀
  have _ : w.asIdeal.LiesOver v.asIdeal := hw_over
  have hDw_le : MulAction.stabilizer (L ≃ₐ[F₀] L) w.asIdeal ≤ H := by
    intro τ hτ
    have hσ_mem :
        g₀⁻¹ * τ * g₀ ∈ MulAction.stabilizer (L ≃ₐ[F₀] L) w₀.asIdeal := by
      change (g₀⁻¹ * τ * g₀) • w₀.asIdeal = w₀.asIdeal
      rw [mul_smul, mul_smul]
      have hτw : τ • (g₀ • w₀.asIdeal) = g₀ • w₀.asIdeal := hτ
      rw [hτw, inv_smul_smul]
    obtain ⟨p_σ, hp_σ⟩ := hD_act ⟨g₀⁻¹ * τ * g₀, hσ_mem⟩
    refine ⟨(p_σ : G₀), ?_⟩
    apply galEquiv.injective
    ext r
    obtain ⟨g, rfl⟩ := η.surjective r
    rw [hgal_apply, hgal_apply, hι_apply, ← hg₀_apply ((p_σ : G₀) * g), ← hp_σ g]
    change g₀ ((g₀⁻¹ * τ * g₀) (γ g : L)) = τ (η g : L)
    simp [AlgEquiv.mul_apply, hg₀_apply g]
  -- Project `w` down to `u = w.under (𝓞 K)` and compute `[L_w : K_u] = |P|`.
  let u : HeightOneSpectrum (𝓞 K) := w.under (𝓞 K)
  have hu_over_v : u.asIdeal.LiesOver v.asIdeal := by
    refine ⟨?_⟩
    change v.asIdeal = (w.asIdeal.under (𝓞 K)).under (𝓞 F₀)
    rw [Ideal.under_under]
    exact Ideal.LiesOver.over
  have hw_over_u : w.asIdeal.LiesOver u.asIdeal := ⟨rfl⟩
  have _ : u.asIdeal.LiesOver v.asIdeal := hu_over_v
  have _ : w.asIdeal.LiesOver u.asIdeal := hw_over_u
  have hKu_deg1 : Module.finrank E (u.adicCompletion K) = 1 :=
    (HeightOneSpectrum.finrank_adicCompletion_fixedField_eq_one_iff v w H u).mpr hDw_le
  have hLw_deg : Module.finrank E (w.adicCompletion L) = Nat.card P := by
    let cong : Lw₀ ≃ₐ[E] w.adicCompletion L := HeightOneSpectrum.completionCongr v g₀ rfl
    have h1 : Module.finrank E (w.adicCompletion L) = Module.finrank E lm.M :=
      (cong.toLinearEquiv.symm.trans θ.toLinearEquiv).finrank_eq
    rw [h1, ← IsGalois.card_aut_eq_finrank E lm.M, Nat.card_congr lm.e.toEquiv]
  have hmul := finrank_adicCompletion_tower v u w
  rw [hKu_deg1, one_mul, hLw_deg] at hmul
  exact ⟨u, hu_over_v, w, hw_over_u, hmul⟩

/-- Proof of Schacher's theorem for a finite group `G₀ : Type` with `2 ≤ Nat.card G₀`. -/
private theorem exists_numberField_isBrauerAdmissibleGroup_of_two_le
    (G₀ : Type) [Group G₀] [Finite G₀] (hG2 : 2 ≤ Nat.card G₀) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K), IsBrauerAdmissibleGroup K G₀ := by
  classical
  set n := Nat.card G₀
  set S : Finset ℕ := n.primeFactors
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors hp
  have hS_ne : S.Nonempty := by
    obtain ⟨p, hp_pr, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp_pr, hp_dvd, by omega⟩⟩
  -- Step 1: Build base number field `F₀` with double places of local degree `≥ 2 * n`.
  obtain ⟨F₀, hF₀f, hF₀nf, hF₀⟩ :=
    exists_base_numberField S hS_ne hS_prime (2 * n) (by omega)
  let _ := hF₀f; let _ := hF₀nf
  choose v₁ v₂ hv₁ hv₂ hv_ne hv₁_deg hv₂_deg hv₁_mu hv₂_mu hv₁_mu4 hv₂_mu4 using hF₀
  let vPlace : S × Fin 2 → HeightOneSpectrum (𝓞 F₀) := fun idx ↦
    if idx.2 = 0 then v₁ idx.1.1 idx.1.2 else v₂ idx.1.1 idx.1.2
  have hvPlace_over (idx : S × Fin 2) :
      (vPlace idx).asIdeal.LiesOver (ratPlace idx.1.1 (hS_prime idx.1.1 idx.1.2)).asIdeal := by
    rcases idx with ⟨⟨p, hp⟩, i⟩
    fin_cases i
    · exact hv₁ p hp
    · exact hv₂ p hp
  have hvPlace_deg (idx : S × Fin 2) :
      2 * n ≤ Module.finrank ((ratPlace idx.1.1 (hS_prime idx.1.1 idx.1.2)).adicCompletion ℚ)
        ((vPlace idx).adicCompletion F₀) := by
    rcases idx with ⟨⟨p, hp⟩, i⟩
    fin_cases i
    · exact hv₁_deg p hp
    · exact hv₂_deg p hp
  have hvPlace_mu (idx : S × Fin 2) :
      ∃ ζ : (vPlace idx).adicCompletion F₀, IsPrimitiveRoot ζ idx.1.1 := by
    rcases idx with ⟨⟨p, hp⟩, i⟩
    fin_cases i
    · exact hv₁_mu p hp
    · exact hv₂_mu p hp
  have hvPlace_mu4 (idx : S × Fin 2) :
      idx.1.1 = 2 → ∃ ζ : (vPlace idx).adicCompletion F₀, IsPrimitiveRoot ζ 4 := by
    rcases idx with ⟨⟨p, hp⟩, i⟩
    fin_cases i
    · exact hv₁_mu4 p hp
    · exact hv₂_mu4 p hp
  have hvPlace_inj : Function.Injective vPlace := by
    rintro ⟨⟨p, hp⟩, i⟩ ⟨⟨q, hq⟩, j⟩ heq
    have _ := hvPlace_over ⟨⟨p, hp⟩, i⟩
    have _ := hvPlace_over ⟨⟨q, hq⟩, j⟩
    have hpq : p = q := by
      by_contra hne
      exact ne_of_liesOver_ratPlace_ne (hS_prime p hp) (hS_prime q hq) hne heq
    subst hpq
    have hij : i = j := by
      fin_cases i <;> fin_cases j
      · rfl
      · exfalso; exact hv_ne p hp heq
      · exfalso; exact hv_ne p hp heq.symm
      · rfl
    subst hij
    rfl
  -- Step 2: At each `vPlace idx`, pick a Sylow subgroup `P_sylow idx` and a bundled `LocalModel`.
  let P_sylow : ∀ idx : S × Fin 2, Sylow idx.1.1 G₀ := fun idx ↦
    have _ : Fact idx.1.1.Prime := ⟨hS_prime idx.1.1 idx.1.2⟩
    Classical.arbitrary (Sylow idx.1.1 G₀)
  let lm : ∀ idx : S × Fin 2,
      LocalModel G₀ F₀ (vPlace idx) (P_sylow idx).toSubgroup := fun idx ↦
    have _ : Fact idx.1.1.Prime := ⟨hS_prime idx.1.1 idx.1.2⟩
    have _ := hvPlace_over idx
    (exists_localModel G₀ F₀ idx.1.1 (P_sylow idx) (vPlace idx)
      (hvPlace_mu idx) (hvPlace_mu4 idx) (hvPlace_deg idx)).some
  -- Step 3: Pick 3 auxiliary places `w₁, w₂, w₃` disjoint from each other and from `vPlace`.
  obtain ⟨r₁, hr₁_ge, hr₁_pr⟩ := Nat.exists_infinite_primes (S.sup id + 1)
  obtain ⟨r₂, hr₂_ge, hr₂_pr⟩ := Nat.exists_infinite_primes (r₁ + 1)
  obtain ⟨r₃, hr₃_ge, hr₃_pr⟩ := Nat.exists_infinite_primes (r₂ + 1)
  obtain ⟨w₁, hw₁_over⟩ :=
    exists_heightOneSpectrum_liesOver (L := F₀) (ratPlace r₁ hr₁_pr)
  obtain ⟨w₂, hw₂_over⟩ :=
    exists_heightOneSpectrum_liesOver (L := F₀) (ratPlace r₂ hr₂_pr)
  obtain ⟨w₃, hw₃_over⟩ :=
    exists_heightOneSpectrum_liesOver (L := F₀) (ratPlace r₃ hr₃_pr)
  have _ : w₁.asIdeal.LiesOver (ratPlace r₁ hr₁_pr).asIdeal := hw₁_over
  have _ : w₂.asIdeal.LiesOver (ratPlace r₂ hr₂_pr).asIdeal := hw₂_over
  have _ : w₃.asIdeal.LiesOver (ratPlace r₃ hr₃_pr).asIdeal := hw₃_over
  have hw₁₂ : w₁ ≠ w₂ := ne_of_liesOver_ratPlace_ne hr₁_pr hr₂_pr (by omega)
  have hw₁₃ : w₁ ≠ w₃ := ne_of_liesOver_ratPlace_ne hr₁_pr hr₃_pr (by omega)
  have hw₂₃ : w₂ ≠ w₃ := ne_of_liesOver_ratPlace_ne hr₂_pr hr₃_pr (by omega)
  have hw_ne_v (idx : S × Fin 2) :
      w₁ ≠ vPlace idx ∧ w₂ ≠ vPlace idx ∧ w₃ ≠ vPlace idx := by
    have _ := hvPlace_over idx
    have hle : idx.1.1 ≤ S.sup id := Finset.le_sup (f := id) idx.1.2
    exact ⟨ne_of_liesOver_ratPlace_ne hr₁_pr (hS_prime _ idx.1.2) (by omega),
      ne_of_liesOver_ratPlace_ne hr₂_pr (hS_prime _ idx.1.2) (by omega),
      ne_of_liesOver_ratPlace_ne hr₃_pr (hS_prime _ idx.1.2) (by omega)⟩
  -- Step 4: Choose finite-field patterns at `w₁, w₂, w₃` and lift coefficients to `𝓞 F₀`.
  have _ : w₁.asIdeal.IsMaximal := w₁.isMaximal
  have _ : w₂.asIdeal.IsMaximal := w₂.isMaximal
  have _ : w₃.asIdeal.IsMaximal := w₃.isMaximal
  let _ : Field (𝓞 F₀ ⧸ w₁.asIdeal) := Ideal.Quotient.field w₁.asIdeal
  let _ : Field (𝓞 F₀ ⧸ w₂.asIdeal) := Ideal.Quotient.field w₂.asIdeal
  let _ : Field (𝓞 F₀ ⧸ w₃.asIdeal) := Ideal.Quotient.field w₃.asIdeal
  have _ : Finite (𝓞 F₀ ⧸ w₁.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w₁.ne_bot
  have _ : Finite (𝓞 F₀ ⧸ w₂.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w₂.ne_bot
  have _ : Finite (𝓞 F₀ ⧸ w₃.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w₃.ne_bot
  obtain ⟨g₁, hg₁_mon, hg₁_irr, hg₁_deg⟩ :=
    TauCeti.exists_monic_irreducible_natDegree_eq (𝓞 F₀ ⧸ w₁.asIdeal) n (by omega)
  obtain ⟨g₂, hg₂_mon, hg₂_deg, hg₂_sq, hg₂_fac⟩ :=
    TauCeti.exists_monic_squarefree_map_natDegree_normalizedFactors_eq_pair_one_sub_one
      (𝓞 F₀ ⧸ w₂.asIdeal) n hG2
  obtain ⟨g₃, hg₃_mon, hg₃_deg, hg₃_sq, hg₃_two, hg₃_odd⟩ :=
    TauCeti.exists_monic_squarefree_count_two_map_natDegree_normalizedFactors_eq_one_and_odd
      (𝓞 F₀ ⧸ w₃.asIdeal) n hG2
  choose a₁ ha₁ using
    fun k : Fin n ↦ Ideal.Quotient.mk_surjective (I := w₁.asIdeal) (g₁.coeff k.1)
  choose a₂ ha₂ using
    fun k : Fin n ↦ Ideal.Quotient.mk_surjective (I := w₂.asIdeal) (g₂.coeff k.1)
  choose a₃ ha₃ using
    fun k : Fin n ↦ Ideal.Quotient.mk_surjective (I := w₃.asIdeal) (g₃.coeff k.1)
  -- Step 5: Simultaneously approximate all `n` coefficients across `{w₁, w₂, w₃} ∪ V`.
  let U : Finset (HeightOneSpectrum (𝓞 F₀)) :=
    insert w₁ (insert w₂ (insert w₃ (Finset.univ.image vPlace)))
  let target (k : Fin n) :
      ∀ v : HeightOneSpectrum (𝓞 F₀), v.adicCompletionIntegers F₀ := fun v ↦
    if h1 : v = w₁ then h1 ▸ algebraMap (𝓞 F₀) (w₁.adicCompletionIntegers F₀) (a₁ k)
    else if h2 : v = w₂ then
      h2 ▸ algebraMap (𝓞 F₀) (w₂.adicCompletionIntegers F₀) (a₂ k)
    else if h3 : v = w₃ then
      h3 ▸ algebraMap (𝓞 F₀) (w₃.adicCompletionIntegers F₀) (a₃ k)
    else if hv : ∃ idx : S × Fin 2, vPlace idx = v then
      hv.choose_spec ▸
        ((vPlace hv.choose).integerEquivAdicCompletionIntegers (K := F₀)
          ((lm hv.choose).h.coeff k.1))
    else 0
  let prec : HeightOneSpectrum (𝓞 F₀) → ℕ := fun v ↦
    if v = w₁ then 1
    else if v = w₂ then 1
    else if v = w₃ then 1
    else if hv : ∃ idx : S × Fin 2, vPlace idx = v then (lm hv.choose).T
    else 0
  choose c hc using fun k : Fin n ↦
    HeightOneSpectrum.exists_forall_valued_sub_le (R := 𝓞 F₀) (K := F₀) U (target k) prec
  let f : (𝓞 F₀)[X] := mkMonicPoly n c
  have hf_mon : f.Monic := monic_mkMonicPoly n c
  have hf_deg : f.natDegree = n := natDegree_mkMonicPoly n c
  -- Verify `f mod w_j = g_j` for `j ∈ {1, 2, 3}`.
  have hmod_eq (w : HeightOneSpectrum (𝓞 F₀)) (g : (𝓞 F₀ ⧸ w.asIdeal)[X])
      (hg_mon : g.Monic) (hg_deg : g.natDegree = n)
      (a : Fin n → 𝓞 F₀)
      (ha : ∀ k : Fin n, Ideal.Quotient.mk w.asIdeal (a k) = g.coeff k.1)
      (happrox : ∀ k : Fin n,
        Valued.v
          ((algebraMap (𝓞 F₀) (w.adicCompletionIntegers F₀) (a k) : w.adicCompletion F₀) -
            algebraMap (𝓞 F₀) (w.adicCompletion F₀) (c k)) ≤ WithZero.exp (-(1 : ℤ))) :
      f.map (Ideal.Quotient.mk w.asIdeal) = g := by
    ext k
    rw [Polynomial.coeff_map]
    rcases lt_trichotomy k n with hlt | rfl | hgt
    · rw [coeff_mkMonicPoly_lt n c hlt, ← ha ⟨k, hlt⟩, Ideal.Quotient.eq]
      have hd := happrox ⟨k, hlt⟩
      have hsub : (algebraMap (𝓞 F₀) (w.adicCompletionIntegers F₀) (a ⟨k, hlt⟩) :
            w.adicCompletion F₀) -
            algebraMap (𝓞 F₀) (w.adicCompletion F₀) (c ⟨k, hlt⟩) =
          algebraMap (𝓞 F₀) (w.adicCompletion F₀) (a ⟨k, hlt⟩ - c ⟨k, hlt⟩) := by
        rw [map_sub]; rfl
      rw [hsub] at hd
      have hv_eq :
          Valued.v (algebraMap (𝓞 F₀) (w.adicCompletion F₀) (a ⟨k, hlt⟩ - c ⟨k, hlt⟩)) =
            w.intValuation (a ⟨k, hlt⟩ - c ⟨k, hlt⟩) := by
        rw [IsScalarTower.algebraMap_apply (𝓞 F₀) F₀ (w.adicCompletion F₀)]
        change Valued.v (((algebraMap (𝓞 F₀) F₀ (a ⟨k, hlt⟩ - c ⟨k, hlt⟩)) : F₀) :
          w.adicCompletion F₀) = _
        rw [w.valuedAdicCompletion_eq_valuation', w.valuation_of_algebraMap]
      rw [hv_eq] at hd
      have hmem : a ⟨k, hlt⟩ - c ⟨k, hlt⟩ ∈ w.asIdeal := by
        simpa using (w.intValuation_le_pow_iff_mem _ 1).mp (by simpa using hd)
      simpa [neg_sub] using w.asIdeal.neg_mem hmem
    · rw [coeff_mkMonicPoly_eq, map_one, ← hg_deg, hg_mon.coeff_natDegree]
    · rw [coeff_mkMonicPoly_gt n c hgt, map_zero,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  have hf_mod1 : f.map (Ideal.Quotient.mk w₁.asIdeal) = g₁ :=
    hmod_eq w₁ g₁ hg₁_mon hg₁_deg a₁ ha₁ fun k ↦ by
      have h := hc k w₁ (Finset.mem_insert_self _ _)
      simp only [target, prec, ↓reduceDIte, ↓reduceIte, Nat.cast_one] at h
      exact h
  have hf_mod2 : f.map (Ideal.Quotient.mk w₂.asIdeal) = g₂ :=
    hmod_eq w₂ g₂ hg₂_mon hg₂_deg a₂ ha₂ fun k ↦ by
      have h := hc k w₂ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      simp only [target, prec, hw₁₂.symm, ↓reduceDIte, ↓reduceIte, Nat.cast_one] at h
      exact h
  have hf_mod3 : f.map (Ideal.Quotient.mk w₃.asIdeal) = g₃ :=
    hmod_eq w₃ g₃ hg₃_mon hg₃_deg a₃ ha₃ fun k ↦ by
      have h := hc k w₃ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_self _ _)))
      simp only [target, prec, hw₁₃.symm, hw₂₃.symm, ↓reduceDIte, ↓reduceIte, Nat.cast_one] at h
      exact h
  -- Step 6: Global splitting field `L`, full symmetric Galois group, and fixed field `K = L ^ H`.
  let fF : F₀[X] := f.map (algebraMap (𝓞 F₀) F₀)
  have hfF_deg : fF.natDegree = n := by rw [hf_mon.natDegree_map, hf_deg]
  obtain ⟨hfF_sep, hsurj⟩ :=
    surjective_rootPerm_of_three_places hf_mon (by omega) w₁ w₂ w₃
      (hf_mod1 ▸ hg₁_irr) (hf_mod2 ▸ hg₂_sq) (by rw [hf_mod2, hf_deg]; exact hg₂_fac)
      (hf_mod3 ▸ hg₃_sq) (by rw [hf_mod3]; exact hg₃_two) (by rw [hf_mod3]; exact hg₃_odd)
  let L : Type := fF.SplittingField
  have _ : NumberField L := Polynomial.SplittingField.instNumberField fF
  have _ : IsGalois F₀ L := IsGalois.of_separable_splitting_field hfF_sep
  let galEquiv : (L ≃ₐ[F₀] L) ≃* Equiv.Perm (fF.rootSet L) :=
    MulEquiv.ofBijective (rootPerm fF) ⟨rootPerm_injective fF, hsurj⟩
  let _ : Fintype G₀ := Fintype.ofFinite G₀
  let _ : Fintype (fF.rootSet L) := Fintype.ofFinite _
  have hcard_roots : Fintype.card G₀ = Fintype.card (fF.rootSet L) := by
    have h1 := Polynomial.card_rootSet_eq_natDegree hfF_sep (Polynomial.SplittingField.splits fF)
    have h2 : Fintype.card (fF.rootSet L) = n := by
      rw [← hfF_deg]
      convert h1
    rw [← Nat.card_eq_fintype_card]
    exact h2.symm
  let η : G₀ ≃ fF.rootSet L := Fintype.equivOfCardEq hcard_roots
  let cayley : G₀ →* Equiv.Perm G₀ := MulAction.toPermHom G₀ G₀
  have hcayley_inj : Function.Injective cayley := fun x y hxy ↦ by
    have h1 := Equiv.Perm.ext_iff.mp hxy 1
    simpa [cayley] using h1
  let ι : G₀ →* (L ≃ₐ[F₀] L) :=
    galEquiv.symm.toMonoidHom.comp ((Equiv.permCongrHom η).toMonoidHom.comp cayley)
  have hι_inj : Function.Injective ι :=
    galEquiv.symm.injective.comp ((Equiv.permCongrHom η).injective.comp hcayley_inj)
  have hι_apply (x y : G₀) : (ι x) (η y : L) = (η (x * y) : L) := by
    have h1 : rootPerm fF (ι x) = Equiv.permCongr η (cayley x) := by
      change galEquiv (galEquiv.symm (Equiv.permCongr η (cayley x))) = _
      exact galEquiv.apply_symm_apply _
    have h2 := congrArg (fun π : Equiv.Perm (fF.rootSet L) ↦ (π (η y) : L)) h1
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, cayley,
      MulAction.toPermHom_apply, MulAction.toPerm_apply, smul_eq_mul] at h2
    exact h2
  let H : Subgroup (L ≃ₐ[F₀] L) := ι.range
  let K : Type := IntermediateField.fixedField H
  have _ : NumberField K := NumberField.of_module_finite F₀ K
  have _ : IsGalois K L := IsGalois.tower_top_of_isGalois F₀ (IntermediateField.fixedField H) L
  let eGal_K : (L ≃ₐ[K] L) ≃* G₀ :=
    (IntermediateField.subgroupEquivAlgEquiv H).symm.trans
      (MulEquiv.ofBijective ι.rangeRestrict ⟨fun a b hab ↦ hι_inj (Subtype.ext_iff.mp hab),
        ι.rangeRestrict_surjective⟩).symm
  -- Step 7: Verify Schacher's double-place criterion for `L / K` at every `p ∣ n`.
  refine ⟨K, inferInstance, inferInstance,
    (isBrauerAdmissibleGroup_iff_exists_double_place K G₀).mpr ⟨inferInstance, L, inferInstance,
      inferInstance, inferInstance, inferInstance, ⟨eGal_K⟩, fun p hp_pr hp_dvd ↦ ?_⟩⟩
  have hp_mem : p ∈ S := Nat.mem_primeFactors.mpr ⟨hp_pr, hp_dvd, by omega⟩
  have _ : Fact p.Prime := ⟨hp_pr⟩
  have hclose_at (idx : S × Fin 2) (k : ℕ) (hk : k < n) :
      Valued.v ((((lm idx).h.coeff k : 𝒪[(vPlace idx).adicCompletion F₀]) :
          (vPlace idx).adicCompletion F₀) -
        algebraMap (𝓞 F₀) ((vPlace idx).adicCompletion F₀) (f.coeff k)) ≤
        WithZero.exp (-((lm idx).T : ℤ)) := by
    have hv_mem : vPlace idx ∈ U := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ idx))))
    have hdiff := hc ⟨k, hk⟩ (vPlace idx) hv_mem
    have hne := hw_ne_v idx
    have hex : ∃ idx' : S × Fin 2, vPlace idx' = vPlace idx := ⟨idx, rfl⟩
    have htarg : (target ⟨k, hk⟩ (vPlace idx) : (vPlace idx).adicCompletion F₀) =
        (((lm idx).h.coeff k : 𝒪[(vPlace idx).adicCompletion F₀]) :
          (vPlace idx).adicCompletion F₀) := by
      simp only [target, hne.1.symm, hne.2.1.symm, hne.2.2.symm, ↓reduceDIte, hex]
      have h1 : ∀ (j : S × Fin 2) (hj : vPlace j = vPlace idx),
          ((hj ▸ (vPlace j).integerEquivAdicCompletionIntegers (K := F₀)
            ((lm j).h.coeff k) : (vPlace idx).adicCompletionIntegers F₀) :
            (vPlace idx).adicCompletion F₀) =
          (((lm idx).h.coeff k : 𝒪[(vPlace idx).adicCompletion F₀]) :
            (vPlace idx).adicCompletion F₀) := by
        rintro j hj
        have hj_eq : j = idx := hvPlace_inj hj
        subst hj_eq
        exact (vPlace j).coe_integerEquivAdicCompletionIntegers _
      exact h1 hex.choose hex.choose_spec
    have hpr : prec (vPlace idx) = (lm idx).T := by
      simp only [prec, hne.1.symm, hne.2.1.symm, hne.2.2.symm, ↓reduceIte, hex, ↓reduceDIte]
      exact congrArg (fun j ↦ (lm j).T) (hvPlace_inj hex.choose_spec)
    rw [htarg, hpr] at hdiff
    rw [coeff_mkMonicPoly_lt n c hk]
    exact hdiff
  have hplace_one (i : Fin 2) :
      let idx : S × Fin 2 := (⟨p, hp_mem⟩, i)
      ∃ (u : HeightOneSpectrum (𝓞 K)) (_ : u.asIdeal.LiesOver (vPlace idx).asIdeal)
        (w : HeightOneSpectrum (𝓞 L)) (_ : w.asIdeal.LiesOver u.asIdeal),
        p ^ n.factorization p ∣
          Module.finrank (u.adicCompletion K) (w.adicCompletion L) := by
    let idx : S × Fin 2 := (⟨p, hp_mem⟩, i)
    obtain ⟨u, hu_over, w, hw_over, hfin⟩ :=
      exists_place_finrank_eq_of_localModel hf_mon hf_deg hfF_sep galEquiv
        (fun _ _ ↦ rfl) η ι hι_apply (lm idx) (hclose_at idx)
    have hcard_P : Nat.card (P_sylow idx).toSubgroup = p ^ n.factorization p :=
      (P_sylow idx).card_eq_multiplicity
    exact ⟨u, hu_over, w, hw_over, by rw [hfin, hcard_P]⟩
  obtain ⟨u₁, hu₁_over, w₁_L, hw₁_L_over, hdvd₁⟩ := hplace_one 0
  obtain ⟨u₂, hu₂_over, w₂_L, hw₂_L_over, hdvd₂⟩ := hplace_one 1
  have hu_ne : u₁ ≠ u₂ := by
    intro heq
    subst heq
    have h1 : u₁.asIdeal.under (𝓞 F₀) = (v₁ p hp_mem).asIdeal :=
      (Ideal.LiesOver.over (P := u₁.asIdeal) (p := (vPlace (⟨p, hp_mem⟩, 0)).asIdeal)).symm
    have h2 : u₁.asIdeal.under (𝓞 F₀) = (v₂ p hp_mem).asIdeal :=
      (Ideal.LiesOver.over (P := u₁.asIdeal) (p := (vPlace (⟨p, hp_mem⟩, 1)).asIdeal)).symm
    exact hv_ne p hp_mem (HeightOneSpectrum.ext (h1.symm.trans h2))
  exact ⟨u₁, u₂, hu_ne, w₁_L, w₂_L, hw₁_L_over, hw₂_L_over, hdvd₁, hdvd₂⟩

/-- **Schacher's global admissibility theorem**: every finite group `G` is `K`-admissible over
some algebraic number field `K`. -/
theorem exists_numberField_isBrauerAdmissibleGroup_proof (G : Type u) [Group G] [Finite G] :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K), IsBrauerAdmissibleGroup K G := by
  by_cases hG2 : 2 ≤ Nat.card G
  · obtain ⟨G₀, hG₀g, hG₀fin, ⟨eG⟩⟩ :=
      Finite.exists_type_univ_nonempty_mulEquiv.{u, 0} G
    let _ := hG₀g; let _ : Finite G₀ := inferInstance
    have hG₀2 : 2 ≤ Nat.card G₀ := (Nat.card_congr eG.toEquiv).symm ▸ hG2
    obtain ⟨K, hKf, hKnf, hKG₀⟩ :=
      exists_numberField_isBrauerAdmissibleGroup_of_two_le G₀ hG₀2
    let _ := hKf; let _ := hKnf
    exact ⟨K, hKf, hKnf, IsBrauerAdmissibleGroup.of_ringEquiv_of_mulEquiv (hG := hKG₀)
      (RingEquiv.refl K) eG.symm⟩
  · -- Trivial group (`|G| = 1`): realized over `K = ℚ` by `L = ℚ`.
    have hcard1 : Nat.card G = 1 := by
      have hpos : 0 < Nat.card G := Nat.card_pos
      omega
    have _ : Subsingleton G := (Nat.card_eq_one_iff_unique.mp hcard1).1
    refine ⟨ℚ, inferInstance, inferInstance,
      (isBrauerAdmissibleGroup_iff_exists_double_place ℚ G).mpr
        ⟨inferInstance, ℚ, inferInstance, inferInstance, inferInstance, inferInstance, ⟨{
          toFun := fun _ ↦ 1
          invFun := fun _ ↦ 1
          left_inv := fun _ ↦ Subsingleton.elim _ _
          right_inv := fun _ ↦ Subsingleton.elim _ _
          map_mul' := fun _ _ ↦ by simp }⟩, fun p hp_pr hp_dvd ↦ ?_⟩⟩
    rw [hcard1] at hp_dvd
    exact absurd (Nat.le_of_dvd zero_lt_one hp_dvd) (not_le_of_gt hp_pr.one_lt)

end GlobalRealization

end TauCeti.Algebra

end
