/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.RelativeProj.PartialMap.Domain
public import PaperLib.AlgebraicGeometry.RelativeProj.PartialMap.RadicalMap
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Basic

import PaperLib.AlgebraicGeometry.RelativeProj.DegreeZero.Emptiness
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Sections
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

/-!
# Degree Truncation of Graded Quasi-Coherent Algebras and Separating Witnesses

For an `ℕ`-graded commutative `𝒪_X`-algebra `A` and a cutoff `d₀ : ℕ`, this module constructs the
**`d₀`-truncated graded algebra** `truncatedAlgebra A d₀` (with degree-`0` component `A_0`, zero in
intermediate degrees `0 < n < d₀`, and `A_n` for `n ≥ d₀`), proves that its homogeneous components
are quasi-coherent whenever those of `A` are, constructs the canonical graded inclusion
`truncatedInclusion A d₀ : truncatedAlgebra A d₀ ⟶ A`, and deduces from the eventual isomorphism
criterion in `PaperLib.AlgebraicGeometry.RelativeProj.PartialMap.RadicalMap` the canonical
`X`-scheme isomorphism `relativeProjTruncatedIso A d₀ : Proj_X(A) ≅ Proj_X(A_{≥ d₀})`.

We also provide the bundled `GradedQuasicoherentAlgebra` API and separating witnesses over
`Spec (.of R)` (for any nontrivial commutative ring `R`) and `Spec ℚ`:
1. The coordinate inclusion `specRatCoordSymHom : Sym(𝒪^2) ⟶ Sym(𝒪^3)` over `Spec ℚ`, whose
   relative domain of definition satisfies `⊥ < relativeProjDomainOpen specRatCoordSymHom < ⊤`.
2. The degree-`2` truncation of `Sym(𝒪)` over `Spec (.of R)` (`unitTruncatedTwoWitness_spec`,
   specialized to `Spec ℚ` as `specRatUnitTruncatedTwoWitness`), which fails the unradicalized
   irrelevant-ideal containment on `⊤` while satisfying the radical containment on all affine opens
   and inducing an isomorphism of nonempty schemes.

All declarations live in `namespace PaperLib` and are proved under standard Lean axioms.

## Main definitions

* `PaperLib.AlgebraicGeometry.ProjectiveSpectrum.truncatedAlgebra` and
  `PaperLib.AlgebraicGeometry.ProjectiveSpectrum.truncatedInclusion`: the `d₀`-truncated graded
  `𝒪_X`-algebra `A_{≥ d₀}` and its canonical graded algebra inclusion `A_{≥ d₀} ⟶ A`.
* `PaperLib.AlgebraicGeometry.ProjectiveSpectrum.relativeProjTruncatedIso`: the canonical
  `X`-scheme isomorphism `Proj_X(A) ≅ Proj_X(A_{≥ d₀})`.
* `PaperLib.AlgebraicGeometry.GradedQuasicoherentAlgebra.truncated`,
  `PaperLib.AlgebraicGeometry.GradedQuasicoherentAlgebra.truncatedInclusion`, and
  `PaperLib.AlgebraicGeometry.GradedQuasicoherentAlgebra.relativeProjTruncatedIso`: bundled
  `GradedQuasicoherentAlgebra` truncation API.
* `PaperLib.AlgebraicGeometry.GradedQuasicoherentAlgebra.specRatCoordSymHom`: the coordinate
  inclusion `Sym_{𝒪_{Spec ℚ}}(𝒪^2) ⟶ Sym_{𝒪_{Spec ℚ}}(𝒪^3)`.

## Main results

* `PaperLib.AlgebraicGeometry.ProjectiveSpectrum.truncatedAlgebra_X_of_pos`,
  `PaperLib.AlgebraicGeometry.ProjectiveSpectrum.truncatedAlgebra_X_zero`,
  `PaperLib.AlgebraicGeometry.ProjectiveSpectrum.truncatedAlgebra_X_of_ge`,
  `PaperLib.AlgebraicGeometry.ProjectiveSpectrum.truncatedAlgebra_X_of_pos_of_lt`,
  `PaperLib.AlgebraicGeometry.ProjectiveSpectrum.one_truncatedAlgebra`,
  `PaperLib.AlgebraicGeometry.ProjectiveSpectrum.mul_truncatedAlgebra_of_pos`,
  `PaperLib.AlgebraicGeometry.ProjectiveSpectrum.mul_truncatedAlgebra_of_neg`, and
  `PaperLib.AlgebraicGeometry.ProjectiveSpectrum.isQuasicoherent_truncatedAlgebra`: component, unit,
  multiplication, and quasi-coherence API for `truncatedAlgebra A d₀`.
* `PaperLib.AlgebraicGeometry.ProjectiveSpectrum.truncatedInclusion_hom_hom_of_pos`,
  `PaperLib.AlgebraicGeometry.ProjectiveSpectrum.truncatedInclusion_hom_hom_zero`,
  `PaperLib.AlgebraicGeometry.ProjectiveSpectrum.truncatedInclusion_hom_hom_of_pos_of_lt`,
  `PaperLib.AlgebraicGeometry.ProjectiveSpectrum.isIso_truncatedInclusion_zero`,
  `PaperLib.AlgebraicGeometry.ProjectiveSpectrum.isIso_truncatedInclusion_of_ge`,
  `PaperLib.AlgebraicGeometry.ProjectiveSpectrum.eventually_isIso_truncatedInclusion`,
  `PaperLib.AlgebraicGeometry.ProjectiveSpectrum.irrelevant_le_radical_map_truncatedInclusion`,
  `PaperLib.AlgebraicGeometry.ProjectiveSpectrum.relativeProjTruncatedIso_hom`,
  `PaperLib.AlgebraicGeometry.ProjectiveSpectrum.relativeProjTruncatedIso_hom_relativeProjToBase`,
  and
  `PaperLib.AlgebraicGeometry.ProjectiveSpectrum.relativeProjTruncatedIso_inv_relativeProjToBase`:
  eventual isomorphism, radical-irrelevant containment, and base-compatibility laws.
* In `PaperLib.AlgebraicGeometry.GradedQuasicoherentAlgebra`: `truncated_obj`,
  `truncatedInclusion_hom`, `relativeProjTruncatedIso_hom`,
  `relativeProjTruncatedIso_hom_relativeProjToBase`, and
  `relativeProjTruncatedIso_inv_relativeProjToBase`: bundled truncation projection and
  base-compatibility lemmas.
* In `PaperLib.AlgebraicGeometry.GradedQuasicoherentAlgebra`:
  `bot_lt_relativeProjDomainOpen_specRatCoordSymHom_and_lt_top`,
  `unitTruncatedTwoWitness_spec`, and `specRatUnitTruncatedTwoWitness`: non-vacuity and
  strict-radical separating witnesses over `Spec (.of R)` and `Spec ℚ`.

## References

* [R. Hartshorne, *Algebraic geometry*][har77] (1977), Graduate Texts in Mathematics **52**,
  Springer-Verlag, New York-Heidelberg, Ch. II, §7; Exercise II.5.16, ISBN 0-387-90244-9,
  MR463157.
* [A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique: I. Le langage des
  schémas*][grothendieck-1971] (1971), Grundlehren der mathematischen Wissenschaften **166**,
  Springer-Verlag New York, Ch. I, ISBN 978-3-540-05113-8.
* [The Stacks Project Authors, *Stacks Project*][stacks-project] (2018),
  `https://stacks.math.columbia.edu`, Tags 01M1, 01NM, 01NQ.

## Tags

relative Proj, graded quasi-coherent algebra, degree truncation, partial morphism,
irrelevant ideal
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry DirectSum Opposite
open TauCeti.AlgebraicGeometry

open scoped ZeroObject

universe u

namespace PaperLib

/-! ### Private Graded-Ring Helpers for Separating Witnesses -/

section WitnessHelpers

variable {A₁ A₂ B₁ B₂ σ₁ σ₂ τ₁ τ₂ : Type u}
  [CommRing A₁] [CommRing A₂] [CommRing B₁] [CommRing B₂]
  [SetLike σ₁ A₁] [AddSubgroupClass σ₁ A₁] [SetLike σ₂ A₂] [AddSubgroupClass σ₂ A₂]
  [SetLike τ₁ B₁] [AddSubgroupClass τ₁ B₁] [SetLike τ₂ B₂] [AddSubgroupClass τ₂ B₂]
  {𝒜₁ : ℕ → σ₁} {𝒜₂ : ℕ → σ₂} {ℬ₁ : ℕ → τ₁} {ℬ₂ : ℕ → τ₂}
  [GradedRing 𝒜₁] [GradedRing 𝒜₂] [GradedRing ℬ₁] [GradedRing ℬ₂]

private lemma bot_lt_domainOpen_of_gradedEquiv
    (f₁ : 𝒜₁ →+*ᵍ ℬ₁) (f₂ : 𝒜₂ →+*ᵍ ℬ₂)
    (eA : 𝒜₁ →+*ᵍ 𝒜₂) (eAinv : 𝒜₂ →+*ᵍ 𝒜₁) (heA_right : ∀ y, eA (eAinv y) = y)
    (eB : ℬ₁ →+*ᵍ ℬ₂) (eBinv : ℬ₂ →+*ᵍ ℬ₁) (heB_right : ∀ y, eB (eBinv y) = y)
    (hcomm : ∀ x, eB (f₁ x) = f₂ (eA x))
    (h : ⊥ < Proj.domainOpen f₂ ∧ Proj.domainOpen f₂ < ⊤) :
    ⊥ < Proj.domainOpen f₁ ∧ Proj.domainOpen f₁ < ⊤ := by
  have hirrelB : HomogeneousIdeal.irrelevant ℬ₂ ≤ (HomogeneousIdeal.irrelevant ℬ₁).map eB :=
    HomogeneousIdeal.irrelevant_le_map_of_surjective eB fun y ↦ ⟨eBinv y, heB_right y⟩
  have hmem (q : _root_.ProjectiveSpectrum ℬ₂) :
      _root_.AlgebraicGeometry.ProjectiveSpectrum.comap eB hirrelB q ∈
          _root_.ProjectiveSpectrum.domainOpen f₁ ↔
        q ∈ _root_.ProjectiveSpectrum.domainOpen f₂ := by
    rw [_root_.ProjectiveSpectrum.mem_domainOpen_iff_exists,
      _root_.ProjectiveSpectrum.mem_domainOpen_iff_exists]
    refine ⟨?_, ?_⟩
    · rintro ⟨d, hd, a, ha, hfa⟩
      exact ⟨d, hd, eA a, Graded.map_mem eA ha, by rwa [← hcomm a]⟩
    · rintro ⟨d, hd, a, ha, hfa⟩
      refine ⟨d, hd, eAinv a, Graded.map_mem eAinv ha, ?_⟩
      change eB (f₁ (eAinv a)) ∉ q.asHomogeneousIdeal
      rwa [hcomm, heA_right]
  refine ⟨bot_lt_iff_ne_bot.mpr fun hbot ↦ ?_, lt_top_iff_ne_top.mpr fun htop ↦ ?_⟩
  · have hnonempty :
        (_root_.ProjectiveSpectrum.domainOpen f₂ :
          Set (_root_.ProjectiveSpectrum ℬ₂)).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      exact h.1.ne' (TopologicalSpace.Opens.coe_inj.mp hempty)
    obtain ⟨q, hq⟩ := hnonempty
    have hq' :
        _root_.AlgebraicGeometry.ProjectiveSpectrum.comap eB hirrelB q ∈ Proj.domainOpen f₁ :=
      (hmem q).mpr hq
    rw [hbot] at hq'; exact hq'
  · have hnotall :
        ∃ q : _root_.ProjectiveSpectrum ℬ₂, q ∉ _root_.ProjectiveSpectrum.domainOpen f₂ := by
      by_contra hall; push Not at hall
      exact h.2.ne (eq_top_iff.mpr fun q _ ↦ hall q)
    obtain ⟨q, hq⟩ := hnotall
    have hq' :
        _root_.AlgebraicGeometry.ProjectiveSpectrum.comap eB hirrelB q ∈ Proj.domainOpen f₁ := by
      rw [htop]; trivial
    exact hq ((hmem q).mp hq')

private lemma decompose_zero_and_one_of_mem_map_irrelevant
    (f : ℬ₁ →+*ᵍ 𝒜₁) (hB1 : ∀ b ∈ ℬ₁ 1, f b = 0)
    {z : A₁} (hz : z ∈ ((HomogeneousIdeal.irrelevant ℬ₁).map f).toIdeal) :
    (DirectSum.decompose 𝒜₁ z 0 : A₁) = 0 ∧ (DirectSum.decompose 𝒜₁ z 1 : A₁) = 0 := by
  classical
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ ?_) (fun r x _ hx ↦ ?_) hz
  · rintro _ ⟨b, hb, rfl⟩
    have hdec (n : ℕ) : (DirectSum.decompose 𝒜₁ (f b) n : A₁) =
        f (DirectSum.decompose ℬ₁ b n : B₁) := f.map_directSumDecompose.symm
    refine ⟨?_, ?_⟩
    · have hb0 : (DirectSum.decompose ℬ₁ b 0 : B₁) = 0 := by
        simpa [GradedRing.proj_apply] using (HomogeneousIdeal.mem_irrelevant_iff ℬ₁ b).mp hb
      rw [hdec 0, hb0, map_zero]
    · rw [hdec 1]; exact hB1 _ (DirectSum.decompose ℬ₁ b 1).2
  · have hadd (k : ℕ) : (DirectSum.decompose 𝒜₁ (x + y) k : A₁) =
        (DirectSum.decompose 𝒜₁ x k : A₁) + (DirectSum.decompose 𝒜₁ y k : A₁) := by
      rw [← GradedRing.proj_apply, map_add, GradedRing.proj_apply, GradedRing.proj_apply]
    rw [hadd 0, hadd 1, hx.1, hy.1, hx.2, hy.2, add_zero]
    exact ⟨rfl, rfl⟩
  · rw [smul_eq_mul]
    refine ⟨?_, ?_⟩
    · rw [DirectSum.decompose_mul, DirectSum.coe_mul_apply 𝒜₁]
      refine Finset.sum_eq_zero fun pq hpq ↦ ?_
      have : pq.1 + pq.2 = 0 := (Finset.mem_filter.mp hpq).2
      rw [show pq.2 = 0 by omega, hx.1, mul_zero]
    · rw [DirectSum.decompose_mul, DirectSum.coe_mul_apply 𝒜₁]
      refine Finset.sum_eq_zero fun pq hpq ↦ ?_
      have : pq.1 + pq.2 = 1 := (Finset.mem_filter.mp hpq).2
      rcases (by omega : pq.2 = 0 ∨ pq.2 = 1) with h0 | h1
      · rw [h0, hx.1, mul_zero]
      · rw [h1, hx.2, mul_zero]

end WitnessHelpers

/-! ### 1. Degree-Truncated Graded Algebras and Canonical Truncation Isomorphism -/

namespace AlgebraicGeometry.ProjectiveSpectrum

noncomputable section Truncation

variable {X : Scheme.{u}} (A : CommMon (GradedObject ℕ X.Modules)) (d₀ : ℕ)

private def truncComp : GradedObject ℕ X.Modules := fun n ↦
  if n = 0 ∨ d₀ ≤ n then A.X n else 0

private lemma truncComp_of_pos (n : ℕ) (hn : n = 0 ∨ d₀ ≤ n) :
    truncComp A d₀ n = A.X n := by simp [truncComp, hn]

private lemma truncComp_of_neg (n : ℕ) (hn : ¬ (n = 0 ∨ d₀ ≤ n)) :
    truncComp A d₀ n = 0 := by simp [truncComp, hn]

private lemma isZero_truncComp_of_neg (n : ℕ) (hn : ¬ (n = 0 ∨ d₀ ≤ n)) :
    IsZero (truncComp A d₀ n) := by
  rw [truncComp_of_neg A d₀ n hn]; exact isZero_zero X.Modules

private lemma isZero_tensor_left {M N : X.Modules} (hM : IsZero M) : IsZero (M ⊗ N) :=
  ((curriedTensor X.Modules).flip.obj N).map_isZero hM

private lemma isZero_tensor_right {M N : X.Modules} (hN : IsZero N) : IsZero (M ⊗ N) :=
  ((curriedTensor X.Modules).obj M).map_isZero hN

private def truncOne : 𝟙_ X.Modules ⟶ truncComp A d₀ 0 :=
  A.toMon.one ≫ eqToHom (truncComp_of_pos A d₀ 0 (Or.inl rfl)).symm

private def truncMul (i j : ℕ) :
    truncComp A d₀ i ⊗ truncComp A d₀ j ⟶ truncComp A d₀ (i + j) :=
  if h : (i = 0 ∨ d₀ ≤ i) ∧ (j = 0 ∨ d₀ ≤ j) then
    (eqToHom (truncComp_of_pos A d₀ i h.1) ⊗ₘ eqToHom (truncComp_of_pos A d₀ j h.2)) ≫
      A.toMon.mul i j ≫ eqToHom (truncComp_of_pos A d₀ (i + j) (by omega)).symm
  else 0

private lemma truncMul_of_pos {i j : ℕ} (hi : i = 0 ∨ d₀ ≤ i) (hj : j = 0 ∨ d₀ ≤ j) :
    truncMul A d₀ i j =
      (eqToHom (truncComp_of_pos A d₀ i hi) ⊗ₘ eqToHom (truncComp_of_pos A d₀ j hj)) ≫
        A.toMon.mul i j ≫ eqToHom (truncComp_of_pos A d₀ (i + j) (by omega)).symm := by
  simp [truncMul, hi, hj]

private lemma one_mul_eqToHom {n : ℕ} {M₀ Mₙ M₀ₙ : X.Modules}
    (h₀ : M₀ = A.X 0) (hₙ : Mₙ = A.X n) (h₀ₙ : M₀ₙ = A.X (0 + n)) (h_eq : Mₙ = M₀ₙ) :
    ((A.toMon.one ≫ eqToHom h₀.symm) ▷ Mₙ) ≫
        ((eqToHom h₀ ⊗ₘ eqToHom hₙ) ≫ A.toMon.mul 0 n ≫ eqToHom h₀ₙ.symm) =
      (λ_ Mₙ).hom ≫ eqToHom h_eq := by
  subst h₀ hₙ h₀ₙ; simp only [eqToHom_refl, id_tensorHom_id, Category.id_comp]
  exact Mon.one_mul A.toMon n

private lemma mul_one_eqToHom {n : ℕ} {M₀ Mₙ Mₙ₀ : X.Modules}
    (h₀ : M₀ = A.X 0) (hₙ : Mₙ = A.X n) (hₙ₀ : Mₙ₀ = A.X (n + 0)) (h_eq : Mₙ = Mₙ₀) :
    (Mₙ ◁ (A.toMon.one ≫ eqToHom h₀.symm)) ≫
        ((eqToHom hₙ ⊗ₘ eqToHom h₀) ≫ A.toMon.mul n 0 ≫ eqToHom hₙ₀.symm) =
      (ρ_ Mₙ).hom ≫ eqToHom h_eq := by
  subst h₀ hₙ hₙ₀; simp only [eqToHom_refl, id_tensorHom_id, Category.id_comp, Category.comp_id]
  exact Mon.mul_one A.toMon n

private lemma mul_assoc_eqToHom {i j k : ℕ} {Mi Mj Mk Mij Mjk Mijk₁ Mijk₂ : X.Modules}
    (hi : Mi = A.X i) (hj : Mj = A.X j) (hk : Mk = A.X k)
    (hij : Mij = A.X (i + j)) (hjk : Mjk = A.X (j + k))
    (hijk₁ : Mijk₁ = A.X (i + j + k)) (hijk₂ : Mijk₂ = A.X (i + (j + k)))
    (h_eq : Mijk₂ = Mijk₁) :
    (((eqToHom hi ⊗ₘ eqToHom hj) ≫ A.toMon.mul i j ≫ eqToHom hij.symm) ▷ Mk) ≫
        ((eqToHom hij ⊗ₘ eqToHom hk) ≫ A.toMon.mul (i + j) k ≫ eqToHom hijk₁.symm) =
      (α_ Mi Mj Mk).hom ≫
        (Mi ◁ ((eqToHom hj ⊗ₘ eqToHom hk) ≫ A.toMon.mul j k ≫ eqToHom hjk.symm)) ≫
        ((eqToHom hi ⊗ₘ eqToHom hjk) ≫ A.toMon.mul i (j + k) ≫ eqToHom hijk₂.symm) ≫
        eqToHom h_eq := by
  subst hi hj hk hij hjk hijk₁ hijk₂; simp only [eqToHom_refl, id_tensorHom_id, Category.id_comp]
  exact Mon.mul_assoc A.toMon i j k

private lemma mul_comm_eqToHom {i j : ℕ} {Mi Mj Mij Mji : X.Modules}
    (hi : Mi = A.X i) (hj : Mj = A.X j) (hij : Mij = A.X (i + j)) (hji : Mji = A.X (j + i))
    (h_eq : Mij = Mji) :
    (β_ Mi Mj).hom ≫ ((eqToHom hj ⊗ₘ eqToHom hi) ≫ A.toMon.mul j i ≫ eqToHom hji.symm) =
      ((eqToHom hi ⊗ₘ eqToHom hj) ≫ A.toMon.mul i j ≫ eqToHom hij.symm) ≫ eqToHom h_eq := by
  subst hi hj hij hji; simp only [eqToHom_refl, id_tensorHom_id, Category.id_comp]
  exact CommMon.mul_comm A i j

private lemma truncMul_one_mul (n : ℕ) :
    (truncOne A d₀ ▷ truncComp A d₀ n) ≫ truncMul A d₀ 0 n =
      (λ_ (truncComp A d₀ n)).hom ≫ eqToHom (congrArg (truncComp A d₀) (zero_add n).symm) := by
  by_cases hn : n = 0 ∨ d₀ ≤ n
  · rw [truncMul_of_pos A d₀ (Or.inl rfl) hn]
    exact one_mul_eqToHom A (truncComp_of_pos A d₀ 0 (Or.inl rfl)) (truncComp_of_pos A d₀ n hn)
      (truncComp_of_pos A d₀ (0 + n) (by omega)) _
  · exact (isZero_truncComp_of_neg A d₀ (0 + n) (by omega)).eq_of_tgt _ _

private lemma truncMul_mul_one (n : ℕ) :
    (truncComp A d₀ n ◁ truncOne A d₀) ≫ truncMul A d₀ n 0 =
      (ρ_ (truncComp A d₀ n)).hom ≫ eqToHom (congrArg (truncComp A d₀) (add_zero n).symm) := by
  by_cases hn : n = 0 ∨ d₀ ≤ n
  · rw [truncMul_of_pos A d₀ hn (Or.inl rfl)]
    exact mul_one_eqToHom A (truncComp_of_pos A d₀ 0 (Or.inl rfl)) (truncComp_of_pos A d₀ n hn)
      (truncComp_of_pos A d₀ (n + 0) (by omega)) _
  · exact (isZero_truncComp_of_neg A d₀ (n + 0) (by omega)).eq_of_tgt _ _

private lemma truncMul_assoc (i j k : ℕ) :
    (truncMul A d₀ i j ▷ truncComp A d₀ k) ≫ truncMul A d₀ (i + j) k =
      (α_ _ _ _).hom ≫ (truncComp A d₀ i ◁ truncMul A d₀ j k) ≫ truncMul A d₀ i (j + k) ≫
        eqToHom (congrArg (truncComp A d₀) (add_assoc i j k).symm) := by
  by_cases hi : i = 0 ∨ d₀ ≤ i
  · by_cases hj : j = 0 ∨ d₀ ≤ j
    · by_cases hk : k = 0 ∨ d₀ ≤ k
      · rw [truncMul_of_pos A d₀ hi hj, truncMul_of_pos A d₀ (by omega) hk,
          truncMul_of_pos A d₀ hj hk, truncMul_of_pos A d₀ hi (by omega)]
        exact mul_assoc_eqToHom A
          (truncComp_of_pos A d₀ i hi) (truncComp_of_pos A d₀ j hj) (truncComp_of_pos A d₀ k hk)
          (truncComp_of_pos A d₀ (i + j) (by omega)) (truncComp_of_pos A d₀ (j + k) (by omega))
          (truncComp_of_pos A d₀ (i + j + k) (by omega))
          (truncComp_of_pos A d₀ (i + (j + k)) (by omega)) _
      · exact (isZero_tensor_right (isZero_truncComp_of_neg A d₀ k hk)).eq_of_src _ _
    · exact (isZero_tensor_left (isZero_tensor_right
        (isZero_truncComp_of_neg A d₀ j hj))).eq_of_src _ _
  · exact (isZero_tensor_left (isZero_tensor_left
      (isZero_truncComp_of_neg A d₀ i hi))).eq_of_src _ _

private lemma truncMul_comm (i j : ℕ) :
    (β_ (truncComp A d₀ i) (truncComp A d₀ j)).hom ≫ truncMul A d₀ j i =
      truncMul A d₀ i j ≫ eqToHom (congrArg (truncComp A d₀) (add_comm i j)) := by
  by_cases hi : i = 0 ∨ d₀ ≤ i
  · by_cases hj : j = 0 ∨ d₀ ≤ j
    · rw [truncMul_of_pos A d₀ hj hi, truncMul_of_pos A d₀ hi hj]
      exact mul_comm_eqToHom A
        (truncComp_of_pos A d₀ i hi) (truncComp_of_pos A d₀ j hj)
        (truncComp_of_pos A d₀ (i + j) (by omega)) (truncComp_of_pos A d₀ (j + i) (by omega)) _
    · exact (isZero_tensor_right (isZero_truncComp_of_neg A d₀ j hj)).eq_of_src _ _
  · exact (isZero_tensor_left (isZero_truncComp_of_neg A d₀ i hi)).eq_of_src _ _

/-- The **`d₀`-truncated graded `𝒪_X`-algebra** `A_{≥ d₀}` of an `ℕ`-graded commutative
`𝒪_X`-algebra `A`, with degree-`n` component `A_0` for `n = 0`, `0` for `0 < n < d₀`, and `A_n`
for `d₀ ≤ n`. -/
def truncatedAlgebra : CommMon (GradedObject ℕ X.Modules) :=
  @CommMon.mk _ _ _ _ (truncComp A d₀)
    (GradedObject.monObjOfHomogeneous (truncComp A d₀) (truncOne A d₀) (truncMul A d₀)
      (truncMul_one_mul A d₀) (truncMul_mul_one A d₀) (truncMul_assoc A d₀))
    (GradedObject.isCommMonObj_monObjOfHomogeneous (truncComp A d₀) (truncOne A d₀)
      (truncMul A d₀) (truncMul_one_mul A d₀) (truncMul_mul_one A d₀) (truncMul_assoc A d₀)
      (truncMul_comm A d₀))

/-- Degree-`n` component of `truncatedAlgebra A d₀` when `n = 0` or `d₀ ≤ n`. -/
theorem truncatedAlgebra_X_of_pos (n : ℕ) (hn : n = 0 ∨ d₀ ≤ n) :
    (truncatedAlgebra A d₀).X n = A.X n := truncComp_of_pos A d₀ n hn

/-- In degree `0`, `(truncatedAlgebra A d₀).X 0 = A.X 0`. -/
@[simp]
theorem truncatedAlgebra_X_zero : (truncatedAlgebra A d₀).X 0 = A.X 0 :=
  truncatedAlgebra_X_of_pos A d₀ 0 (Or.inl rfl)

/-- In degrees `n ≥ d₀`, `(truncatedAlgebra A d₀).X n = A.X n`. -/
theorem truncatedAlgebra_X_of_ge {n : ℕ} (hn : d₀ ≤ n) :
    (truncatedAlgebra A d₀).X n = A.X n := truncatedAlgebra_X_of_pos A d₀ n (Or.inr hn)

/-- In truncated intermediate degrees `0 < n < d₀`, `(truncatedAlgebra A d₀).X n = 0`. -/
theorem truncatedAlgebra_X_of_pos_of_lt {n : ℕ} (h0 : 0 < n) (hd : n < d₀) :
    (truncatedAlgebra A d₀).X n = 0 := truncComp_of_neg A d₀ n (by omega)

/-- The unit of `truncatedAlgebra A d₀` is the unit of `A` transported along
`(truncatedAlgebra A d₀).X 0 = A.X 0`. -/
@[simp]
theorem one_truncatedAlgebra :
    (truncatedAlgebra A d₀).toMon.one =
      A.toMon.one ≫ eqToHom (truncatedAlgebra_X_zero A d₀).symm :=
  (Mon.one_eq _).trans <|
    (congrArg (GradedObject.Monoidal.tensorUnit₀.inv ≫ ·)
      (GradedObject.Monoidal.oneOfDegreeZero_zero (truncComp A d₀) (truncOne A d₀))).trans
      (Iso.inv_hom_id_assoc _ _)

/-- For degrees `i, j ∈ {0} ∪ [d₀, ∞)`, the homogeneous multiplication of `truncatedAlgebra A d₀`
is the homogeneous multiplication of `A` transported along component identifications. -/
theorem mul_truncatedAlgebra_of_pos {i j : ℕ} (hi : i = 0 ∨ d₀ ≤ i) (hj : j = 0 ∨ d₀ ≤ j) :
    (truncatedAlgebra A d₀).toMon.mul i j =
      (eqToHom (truncatedAlgebra_X_of_pos A d₀ i hi) ⊗ₘ
        eqToHom (truncatedAlgebra_X_of_pos A d₀ j hj)) ≫
        A.toMon.mul i j ≫
        eqToHom (truncatedAlgebra_X_of_pos A d₀ (i + j) (by omega)).symm :=
  (Mon.mul_eq _ i j).trans <|
    (GradedObject.Monoidal.ιTensorObj_mulOfHomogeneous _ (truncMul A d₀) i j (i + j) rfl).trans
      ((Category.comp_id _).trans (truncMul_of_pos A d₀ hi hj))

/-- Whenever at least one factor lies in the truncated range `0 < n < d₀`, the homogeneous
multiplication of `truncatedAlgebra A d₀` vanishes. -/
theorem mul_truncatedAlgebra_of_neg {i j : ℕ}
    (h : ¬ ((i = 0 ∨ d₀ ≤ i) ∧ (j = 0 ∨ d₀ ≤ j))) :
    (truncatedAlgebra A d₀).toMon.mul i j = 0 := by
  have hmul : (truncatedAlgebra A d₀).toMon.mul i j = truncMul A d₀ i j :=
    (Mon.mul_eq _ i j).trans <|
      (GradedObject.Monoidal.ιTensorObj_mulOfHomogeneous _ (truncMul A d₀) i j (i + j) rfl).trans
        (Category.comp_id _)
  have hzero : truncMul A d₀ i j = 0 := by simp [truncMul, h]
  exact hmul.trans hzero

/-- Every homogeneous component of `truncatedAlgebra A d₀` is quasi-coherent whenever `A` has
quasi-coherent components. -/
instance isQuasicoherent_truncatedAlgebra [∀ n, (A.X n).IsQuasicoherent] (n : ℕ) :
    ((truncatedAlgebra A d₀).X n).IsQuasicoherent := by
  by_cases hn : n = 0 ∨ d₀ ≤ n
  · rw [truncatedAlgebra_X_of_pos A d₀ n hn]; infer_instance
  · rw [show (truncatedAlgebra A d₀).X n = 0 from truncComp_of_neg A d₀ n hn]
    exact isQuasicoherent_of_isColimit (fun ⟨j⟩ ↦ j.elim) (isZero_zero X.Modules).isInitial

private def truncInclHom : truncComp A d₀ ⟶ A.X := fun n ↦
  if hn : n = 0 ∨ d₀ ≤ n then eqToHom (truncComp_of_pos A d₀ n hn) else 0

private lemma truncInclHom_of_pos (n : ℕ) (hn : n = 0 ∨ d₀ ≤ n) :
    truncInclHom A d₀ n = eqToHom (truncComp_of_pos A d₀ n hn) := by simp [truncInclHom, hn]

private lemma truncInclHom_of_neg (n : ℕ) (hn : ¬ (n = 0 ∨ d₀ ≤ n)) :
    truncInclHom A d₀ n = 0 := by simp [truncInclHom, hn]

private lemma one_hom_eqToHom {M₀ : X.Modules} (h₀ : M₀ = A.toMon.X 0) :
    (A.toMon.one ≫ eqToHom h₀.symm) ≫ eqToHom h₀ = A.toMon.one := by
  subst h₀; simp only [eqToHom_refl, Category.comp_id]

private lemma mul_hom_eqToHom {i j : ℕ} {Mi Mj Mij : X.Modules}
    (hi : Mi = A.toMon.X i) (hj : Mj = A.toMon.X j) (hij : Mij = A.toMon.X (i + j)) :
    ((eqToHom hi ⊗ₘ eqToHom hj) ≫ A.toMon.mul i j ≫ eqToHom hij.symm) ≫ eqToHom hij =
      (eqToHom hi ⊗ₘ eqToHom hj) ≫ A.toMon.mul i j := by
  subst hi hj hij; simp only [eqToHom_refl, Category.comp_id]

private lemma isMonHom_truncInclHom :
    @IsMonHom (GradedObject ℕ X.Modules) _ _ (truncComp A d₀) A.X
      (GradedObject.monObjOfHomogeneous (truncComp A d₀) (truncOne A d₀) (truncMul A d₀)
        (truncMul_one_mul A d₀) (truncMul_mul_one A d₀) (truncMul_assoc A d₀))
      _ (truncInclHom A d₀) := by
  refine @GradedObject.isMonHom_of_homogeneous ℕ X.Modules _ _ _ _ _ _ _ _ _ _ _
    (truncComp A d₀) A.X
    (GradedObject.monObjOfHomogeneous (truncComp A d₀) (truncOne A d₀) (truncMul A d₀)
      (truncMul_one_mul A d₀) (truncMul_mul_one A d₀) (truncMul_assoc A d₀))
    _ (truncInclHom A d₀) ?_ fun i j ↦ ?_
  · change GradedObject.Monoidal.oneOfDegreeZero (truncComp A d₀) (truncOne A d₀) 0 ≫
        truncInclHom A d₀ 0 = MonObj.one (X := A.toMon.X) 0
    rw [GradedObject.Monoidal.oneOfDegreeZero_zero, Category.assoc,
      truncInclHom_of_pos A d₀ 0 (Or.inl rfl)]
    have h2 : GradedObject.Monoidal.tensorUnit₀.hom ≫ A.toMon.one =
        MonObj.one (X := A.toMon.X) 0 := by rw [Mon.one_eq, Iso.hom_inv_id_assoc]
    exact (congrArg (GradedObject.Monoidal.tensorUnit₀.hom ≫ ·)
      (one_hom_eqToHom A (truncComp_of_pos A d₀ 0 (Or.inl rfl)))).trans h2
  · change GradedObject.Monoidal.ιTensorObj (truncComp A d₀) (truncComp A d₀) i j (i + j) rfl ≫
        GradedObject.Monoidal.mulOfHomogeneous (truncComp A d₀) (truncMul A d₀) (i + j) ≫
        truncInclHom A d₀ (i + j) =
      (truncInclHom A d₀ i ⊗ₘ truncInclHom A d₀ j) ≫
        GradedObject.Monoidal.ιTensorObj A.toMon.X A.toMon.X i j (i + j) rfl ≫
          MonObj.mul (X := A.toMon.X) (i + j)
    rw [GradedObject.Monoidal.ιTensorObj_mulOfHomogeneous_assoc, eqToHom_refl, Category.id_comp]
    refine Eq.trans ?_
      (congrArg ((truncInclHom A d₀ i ⊗ₘ truncInclHom A d₀ j) ≫ ·) (Mon.mul_eq A.toMon i j))
    by_cases hi : i = 0 ∨ d₀ ≤ i
    · by_cases hj : j = 0 ∨ d₀ ≤ j
      · have hij : i + j = 0 ∨ d₀ ≤ i + j := by omega
        rw [truncMul_of_pos A d₀ hi hj, truncInclHom_of_pos A d₀ i hi,
          truncInclHom_of_pos A d₀ j hj, truncInclHom_of_pos A d₀ (i + j) hij]
        exact mul_hom_eqToHom A (truncComp_of_pos A d₀ i hi)
          (truncComp_of_pos A d₀ j hj) (truncComp_of_pos A d₀ (i + j) hij)
      · exact (isZero_tensor_right (isZero_truncComp_of_neg A d₀ j hj)).eq_of_src _ _
    · exact (isZero_tensor_left (isZero_truncComp_of_neg A d₀ i hi)).eq_of_src _ _

/-- The canonical graded algebra inclusion `truncatedAlgebra A d₀ ⟶ A`, equal to the identity in
degrees `0` and `n ≥ d₀` and `0` in degrees `0 < n < d₀`. -/
def truncatedInclusion : truncatedAlgebra A d₀ ⟶ A :=
  CommMon.homMk (Mon.Hom.mk' (M := (truncatedAlgebra A d₀).toMon) (N := A.toMon)
    (truncInclHom A d₀) (isMonHom_truncInclHom A d₀).one_hom (isMonHom_truncInclHom A d₀).mul_hom)

/-- In degrees `n = 0` or `n ≥ d₀`, `truncatedInclusion A d₀` is the canonical identity
`eqToHom`. -/
theorem truncatedInclusion_hom_hom_of_pos (n : ℕ) (hn : n = 0 ∨ d₀ ≤ n) :
    (truncatedInclusion A d₀).hom.hom n = eqToHom (truncatedAlgebra_X_of_pos A d₀ n hn) :=
  truncInclHom_of_pos A d₀ n hn

/-- In degree `0`, `(truncatedInclusion A d₀).hom.hom 0` is
`eqToHom (truncatedAlgebra_X_zero A d₀)`. -/
@[simp]
theorem truncatedInclusion_hom_hom_zero :
    (truncatedInclusion A d₀).hom.hom 0 = eqToHom (truncatedAlgebra_X_zero A d₀) :=
  truncatedInclusion_hom_hom_of_pos A d₀ 0 (Or.inl rfl)

/-- In truncated intermediate degrees `0 < n < d₀`, `truncatedInclusion A d₀` is the zero
morphism. -/
theorem truncatedInclusion_hom_hom_of_pos_of_lt {n : ℕ} (h0 : 0 < n) (hd : n < d₀) :
    (truncatedInclusion A d₀).hom.hom n = 0 :=
  truncInclHom_of_neg A d₀ n (by omega)

/-- `truncatedInclusion A d₀` is an isomorphism in degree `0`. -/
theorem isIso_truncatedInclusion_zero : IsIso ((truncatedInclusion A d₀).hom.hom 0) := by
  rw [truncatedInclusion_hom_hom_zero]
  exact (eqToIso (truncatedAlgebra_X_zero A d₀)).isIso_hom

/-- `truncatedInclusion A d₀` is an isomorphism in every degree `n ≥ d₀`. -/
theorem isIso_truncatedInclusion_of_ge {n : ℕ} (hn : d₀ ≤ n) :
    IsIso ((truncatedInclusion A d₀).hom.hom n) := by
  rw [truncatedInclusion_hom_hom_of_pos A d₀ n (Or.inr hn)]
  exact (eqToIso (truncatedAlgebra_X_of_pos A d₀ n (Or.inr hn))).isIso_hom

/-- `truncatedInclusion A d₀` is an isomorphism in all degrees `n ≥ max d₀ 1`. -/
theorem eventually_isIso_truncatedInclusion :
    ∃ d₁ : ℕ, ∀ n ≥ d₁, IsIso ((truncatedInclusion A d₀).hom.hom n) :=
  ⟨max d₀ 1, fun _ hn ↦ isIso_truncatedInclusion_of_ge A d₀ ((le_max_left d₀ 1).trans hn)⟩

/-- `truncatedInclusion A d₀` satisfies the radical-irrelevant condition on every affine open. -/
theorem irrelevant_le_radical_map_truncatedInclusion [∀ n, (A.X n).IsQuasicoherent] :
    ∀ U : X.Opens, IsAffineOpen U →
      HomogeneousIdeal.irrelevant (A.gradedSectionsGrading U) ≤
        ((HomogeneousIdeal.irrelevant ((truncatedAlgebra A d₀).gradedSectionsGrading U)).map
          (CommMon.gradedSectionsGradedHom (truncatedInclusion A d₀) U)).radical :=
  CommMon.irrelevant_le_radical_map_of_eventually_isIso (truncatedInclusion A d₀)
    (eventually_isIso_truncatedInclusion A d₀)

/-- **Canonical degree-truncation isomorphism** `Proj_X(A) ≅ Proj_X(A_{≥ d₀})` over `X`. -/
@[expose]
def relativeProjTruncatedIso [∀ n, (A.X n).IsQuasicoherent] :
    A.relativeProj ≅ (truncatedAlgebra A d₀).relativeProj :=
  CommMon.relativeProjIsoOfEventuallyIsIso (truncatedInclusion A d₀)
    (eventually_isIso_truncatedInclusion A d₀)

/-- The forward morphism of `relativeProjTruncatedIso A d₀` is
`CommMon.relativeProjMapOfIrrelevantLERadical (truncatedInclusion A d₀)`. -/
@[simp]
theorem relativeProjTruncatedIso_hom [∀ n, (A.X n).IsQuasicoherent] :
    (relativeProjTruncatedIso A d₀).hom =
      CommMon.relativeProjMapOfIrrelevantLERadical (truncatedInclusion A d₀)
        (irrelevant_le_radical_map_truncatedInclusion A d₀) :=
  CommMon.relativeProjIsoOfEventuallyIsIso_hom (truncatedInclusion A d₀)
    (eventually_isIso_truncatedInclusion A d₀)

/-- The forward morphism of `relativeProjTruncatedIso A d₀` lies over `X`. -/
@[reassoc]
theorem relativeProjTruncatedIso_hom_relativeProjToBase [∀ n, (A.X n).IsQuasicoherent] :
    (relativeProjTruncatedIso A d₀).hom ≫ (truncatedAlgebra A d₀).relativeProjToBase =
      A.relativeProjToBase :=
  CommMon.relativeProjIsoOfEventuallyIsIso_hom_relativeProjToBase _ _

/-- The inverse morphism of `relativeProjTruncatedIso A d₀` lies over `X`. -/
@[reassoc (attr := simp)]
theorem relativeProjTruncatedIso_inv_relativeProjToBase [∀ n, (A.X n).IsQuasicoherent] :
    (relativeProjTruncatedIso A d₀).inv ≫ A.relativeProjToBase =
      (truncatedAlgebra A d₀).relativeProjToBase :=
  CommMon.relativeProjIsoOfEventuallyIsIso_inv_relativeProjToBase _ _

end Truncation

end AlgebraicGeometry.ProjectiveSpectrum

/-! ### 2. `GradedQuasicoherentAlgebra` Truncation API and Separating Witnesses -/

namespace AlgebraicGeometry.GradedQuasicoherentAlgebra

noncomputable section BundledTruncation

variable {X : Scheme.{u}}

/-- The `d₀`-truncated graded quasi-coherent algebra `A_{≥ d₀} ∈ GradedQuasicoherentAlgebra X`. -/
@[expose]
def truncated (A : GradedQuasicoherentAlgebra X) (d₀ : ℕ) : GradedQuasicoherentAlgebra X :=
  ⟨ProjectiveSpectrum.truncatedAlgebra A.obj d₀,
    (isGradedQuasicoherentAlgebra_iff _).mpr fun _ ↦ inferInstance⟩

/-- Underlying algebra of `PaperLib.AlgebraicGeometry.GradedQuasicoherentAlgebra.truncated A d₀`. -/
theorem truncated_obj (A : GradedQuasicoherentAlgebra X) (d₀ : ℕ) :
    (truncated A d₀).obj = ProjectiveSpectrum.truncatedAlgebra A.obj d₀ := rfl

/-- Canonical graded inclusion `truncated A d₀ ⟶ A` in `GradedQuasicoherentAlgebra X`. -/
@[expose]
def truncatedInclusion (A : GradedQuasicoherentAlgebra X) (d₀ : ℕ) : truncated A d₀ ⟶ A :=
  ObjectProperty.homMk (ProjectiveSpectrum.truncatedInclusion A.obj d₀)

/-- Underlying morphism of
`PaperLib.AlgebraicGeometry.GradedQuasicoherentAlgebra.truncatedInclusion A d₀`. -/
theorem truncatedInclusion_hom (A : GradedQuasicoherentAlgebra X) (d₀ : ℕ) :
    (truncatedInclusion A d₀).hom = ProjectiveSpectrum.truncatedInclusion A.obj d₀ := rfl

/-- Canonical degree-truncation isomorphism `Proj_X(A) ≅ Proj_X(A_{≥ d₀})` over `X` for
`A : GradedQuasicoherentAlgebra X`. -/
@[expose]
def relativeProjTruncatedIso (A : GradedQuasicoherentAlgebra X) (d₀ : ℕ) :
    A.obj.relativeProj ≅ (truncated A d₀).obj.relativeProj :=
  ProjectiveSpectrum.relativeProjTruncatedIso A.obj d₀

/-- The forward morphism of
`PaperLib.AlgebraicGeometry.GradedQuasicoherentAlgebra.relativeProjTruncatedIso` is
`CommMon.relativeProjMapOfIrrelevantLERadical`. -/
@[simp]
theorem relativeProjTruncatedIso_hom (A : GradedQuasicoherentAlgebra X) (d₀ : ℕ) :
    (relativeProjTruncatedIso A d₀).hom =
      CommMon.relativeProjMapOfIrrelevantLERadical (truncatedInclusion A d₀).hom
        (ProjectiveSpectrum.irrelevant_le_radical_map_truncatedInclusion A.obj d₀) :=
  ProjectiveSpectrum.relativeProjTruncatedIso_hom A.obj d₀

/-- The forward morphism of
`PaperLib.AlgebraicGeometry.GradedQuasicoherentAlgebra.relativeProjTruncatedIso` lies over `X`. -/
@[reassoc]
theorem relativeProjTruncatedIso_hom_relativeProjToBase (A : GradedQuasicoherentAlgebra X)
    (d₀ : ℕ) :
    (relativeProjTruncatedIso A d₀).hom ≫ (truncated A d₀).obj.relativeProjToBase =
      A.obj.relativeProjToBase :=
  ProjectiveSpectrum.relativeProjTruncatedIso_hom_relativeProjToBase A.obj d₀

/-- The inverse morphism of
`PaperLib.AlgebraicGeometry.GradedQuasicoherentAlgebra.relativeProjTruncatedIso` lies over `X`. -/
@[reassoc (attr := simp)]
theorem relativeProjTruncatedIso_inv_relativeProjToBase (A : GradedQuasicoherentAlgebra X)
    (d₀ : ℕ) :
    (relativeProjTruncatedIso A d₀).inv ≫ A.obj.relativeProjToBase =
      (truncated A d₀).obj.relativeProjToBase :=
  ProjectiveSpectrum.relativeProjTruncatedIso_inv_relativeProjToBase A.obj d₀

end BundledTruncation

noncomputable section SeparatingWitnesses

attribute [local instance] MvPolynomial.gradedAlgebra

open TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra
  (relativeProjDomainOpen relativeProjGradedSymmetricAlgebraUnitIso)

private def freeSectionsBasis (X : Scheme.{u}) (I : Type u) [Finite I] (U : X.Opens) :
    Module.Basis I Γ(X, U)
      ((Scheme.Modules.sectionsFunctor U).obj (QuasicoherentSheaf.free X I).obj) :=
  TauCeti.SheafOfModules.freeBasis (R := X.sheaf) I (op U)

private lemma freeSectionsBasis_apply (X : Scheme.{u}) (I : Type u) [Finite I] (U : X.Opens)
    (i : I) :
    freeSectionsBasis X I U i =
      (_root_.SheafOfModules.freeSection (R := X.ringCatSheaf) i).eval (op U) :=
  TauCeti.SheafOfModules.freeBasis_apply (R := X.sheaf) I (op U) i

private def freeCoordHom (X : Scheme.{u}) {I J : Type u} [Finite I] [Finite J] (e : I → J) :
    QuasicoherentSheaf.free X I ⟶ QuasicoherentSheaf.free X J :=
  ObjectProperty.homMk <|
    (_root_.SheafOfModules.freeHomEquiv (R := X.ringCatSheaf) (I := I)
      (QuasicoherentSheaf.free X J).obj).symm
      (fun i ↦ _root_.SheafOfModules.freeSection (R := X.ringCatSheaf) (e i))

private lemma freeCoordHom_sections_basis (X : Scheme.{u}) {I J : Type u} [Finite I] [Finite J]
    (e : I → J) (U : X.Opens) (i : I) :
    ((Scheme.Modules.sectionsFunctor U).map (freeCoordHom X e).hom).hom
        (freeSectionsBasis X I U i) =
      freeSectionsBasis X J U (e i) := by
  rw [freeSectionsBasis_apply, freeSectionsBasis_apply]
  exact congrArg (fun t : (QuasicoherentSheaf.free X J).obj.sections ↦ t.eval (op U))
    (_root_.SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection _ i)

private def symFreeSectionsToMvPoly (X : Scheme.{u}) {R : Type u} [CommRing R] (I : Type u)
    [Finite I] {U : X.Opens} (hU : IsAffineOpen U) (eR : Γ(X, U) ≃+* R) :
    (⨁ n, Γ(((gradedSymmetricAlgebra X).obj (QuasicoherentSheaf.free X I)).obj.X n, U)) ≃+*
      MvPolynomial I R :=
  ((gradedSymmetricAlgebraSectionsEquiv (QuasicoherentSheaf.free X I) hU).symm.toRingEquiv.trans
    (SymmetricAlgebra.equivMvPolynomial (freeSectionsBasis X I U)).toRingEquiv).trans
      (MvPolynomial.mapEquiv I eR)

private lemma symFreeSectionsToMvPoly_apply (X : Scheme.{u}) {R : Type u} [CommRing R]
    (I : Type u) [Finite I] {U : X.Opens} (hU : IsAffineOpen U) (eR : Γ(X, U) ≃+* R) (x) :
    symFreeSectionsToMvPoly X I hU eR x =
      MvPolynomial.map eR.toRingHom
        (SymmetricAlgebra.equivMvPolynomial (freeSectionsBasis X I U)
          ((gradedSymmetricAlgebraSectionsEquiv (QuasicoherentSheaf.free X I) hU).symm x)) :=
  rfl

private lemma symFreeSectionsToMvPoly_mem_grade_iff (X : Scheme.{u}) {R : Type u} [CommRing R]
    (I : Type u) [Finite I] {U : X.Opens} (hU : IsAffineOpen U) (eR : Γ(X, U) ≃+* R) (n : ℕ)
    (x) :
    x ∈ ((gradedSymmetricAlgebra X).obj (QuasicoherentSheaf.free X I)).obj.gradedSectionsGrading
          U n ↔
      symFreeSectionsToMvPoly X I hU eR x ∈ MvPolynomial.homogeneousSubmodule I R n := by
  let eSec := gradedSymmetricAlgebraSectionsEquiv (QuasicoherentSheaf.free X I) hU
  let b := freeSectionsBasis X I U
  have h1 : x ∈ ((gradedSymmetricAlgebra X).obj
        (QuasicoherentSheaf.free X I)).obj.gradedSectionsGrading U n ↔
      (SymmetricAlgebra.equivMvPolynomial b (eSec.symm x)).IsHomogeneous n := by
    conv_lhs => rw [← eSec.apply_symm_apply x]
    rw [gradedSymmetricAlgebraSectionsEquiv_mem_grade_iff,
      ← SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff _ _ b]
  rw [h1, symFreeSectionsToMvPoly_apply, MvPolynomial.mem_homogeneousSubmodule]
  refine ⟨fun hx ↦ hx.map eR.toRingHom, fun hx ↦ ?_⟩
  have hcomp : eR.symm.toRingHom.comp eR.toRingHom = RingHom.id _ :=
    RingHom.ext eR.symm_apply_apply
  simpa only [MvPolynomial.map_map, hcomp, MvPolynomial.map_id, RingHom.id_apply] using
    hx.map eR.symm.toRingHom

private def symFreeSectionsGradedHom (X : Scheme.{u}) {R : Type u} [CommRing R] (I : Type u)
    [Finite I] {U : X.Opens} (hU : IsAffineOpen U) (eR : Γ(X, U) ≃+* R) :
    (((gradedSymmetricAlgebra X).obj
        (QuasicoherentSheaf.free X I)).obj.gradedSectionsGrading U) →+*ᵍ
      MvPolynomial.homogeneousSubmodule I R where
  __ := (symFreeSectionsToMvPoly X I hU eR).toRingHom
  map_mem := fun {n _} hx ↦ (symFreeSectionsToMvPoly_mem_grade_iff X I hU eR n _).mp hx

private def symFreeSectionsGradedHomInv (X : Scheme.{u}) {R : Type u} [CommRing R] (I : Type u)
    [Finite I] {U : X.Opens} (hU : IsAffineOpen U) (eR : Γ(X, U) ≃+* R) :
    MvPolynomial.homogeneousSubmodule I R →+*ᵍ
      (((gradedSymmetricAlgebra X).obj
        (QuasicoherentSheaf.free X I)).obj.gradedSectionsGrading U) where
  __ := (symFreeSectionsToMvPoly X I hU eR).symm.toRingHom
  map_mem := fun {n y} hy ↦
    (symFreeSectionsToMvPoly_mem_grade_iff X I hU eR n _).mpr <| by
      change symFreeSectionsToMvPoly X I hU eR ((symFreeSectionsToMvPoly X I hU eR).symm y) ∈ _
      rwa [(symFreeSectionsToMvPoly X I hU eR).apply_symm_apply]

private lemma symFreeSectionsToMvPoly_naturality (X : Scheme.{u}) {R : Type u} [CommRing R]
    {I J : Type u} [Finite I] [Finite J] (e : I → J) {U : X.Opens} (hU : IsAffineOpen U)
    (eR : Γ(X, U) ≃+* R) (x) :
    symFreeSectionsToMvPoly X J hU eR
        (CommMon.gradedSectionsGradedHom ((gradedSymmetricAlgebra X).map (freeCoordHom X e)).hom
          U x) =
      MvPolynomial.rename e (symFreeSectionsToMvPoly X I hU eR x) := by
  let eSecI := gradedSymmetricAlgebraSectionsEquiv (QuasicoherentSheaf.free X I) hU
  let eSecJ := gradedSymmetricAlgebraSectionsEquiv (QuasicoherentSheaf.free X J) hU
  let bI := freeSectionsBasis X I U
  let bJ := freeSectionsBasis X J U
  let a := eSecI.symm x
  have hnat : CommMon.gradedSectionsGradedHom
        ((gradedSymmetricAlgebra X).map (freeCoordHom X e)).hom U x =
      eSecJ (SymmetricAlgebra.map Γ(X, U)
        ((Scheme.Modules.sectionsFunctor U).map (freeCoordHom X e).hom).hom a) := by
    rw [← eSecI.apply_symm_apply x, CommMon.gradedSectionsGradedHom_apply]
    exact gradedSymmetricAlgebraSectionsEquiv_naturality
      (F := QuasicoherentSheaf.free X I) (freeCoordHom X e) hU a
  change MvPolynomial.mapEquiv J eR ((SymmetricAlgebra.equivMvPolynomial bJ) (eSecJ.symm
      (CommMon.gradedSectionsGradedHom
        ((gradedSymmetricAlgebra X).map (freeCoordHom X e)).hom U x))) =
    MvPolynomial.rename e
      (MvPolynomial.mapEquiv I eR ((SymmetricAlgebra.equivMvPolynomial bI) a))
  rw [hnat, AlgEquiv.symm_apply_apply,
    SymmetricAlgebra.equivMvPolynomial_map bI bJ _ e (freeCoordHom_sections_basis X e U) a]
  exact MvPolynomial.map_rename eR.toRingHom e _

/-- The coordinate inclusion `Sym_{𝒪_{Spec ℚ}}(𝒪^2) ⟶ Sym_{𝒪_{Spec ℚ}}(𝒪^3)` in
`GradedQuasicoherentAlgebra (Spec (.of ℚ))`. -/
def specRatCoordSymHom :
    (gradedSymmetricAlgebra (Spec (.of ℚ))).obj
        (QuasicoherentSheaf.free (Spec (.of ℚ)) (Fin 2)) ⟶
      (gradedSymmetricAlgebra (Spec (.of ℚ))).obj
        (QuasicoherentSheaf.free (Spec (.of ℚ)) (Fin 3)) :=
  (gradedSymmetricAlgebra (Spec (.of ℚ))).map (freeCoordHom (Spec (.of ℚ)) Fin.castSucc)

private lemma bot_lt_relativeProjDomainOpen_of_chart {X : Scheme.{u}}
    {A B : GradedQuasicoherentAlgebra X} (φ : B ⟶ A) (U : X.AffineZariskiSite)
    (h : ⊥ < Proj.domainOpen (CommMon.gradedSectionsGradedHom φ.hom U.toOpens) ∧
      Proj.domainOpen (CommMon.gradedSectionsGradedHom φ.hom U.toOpens) < ⊤) :
    ⊥ < CommMon.relativeProjDomainOpen φ.hom ∧ CommMon.relativeProjDomainOpen φ.hom < ⊤ := by
  have hpre := CommMon.relativeProjCover_f_preimage_relativeProjDomainOpen φ.hom U
  refine ⟨bot_lt_iff_ne_bot.mpr fun hbot ↦ h.1.ne' ?_,
    lt_top_iff_ne_top.mpr fun htop ↦ h.2.ne ?_⟩
  · rw [← hpre, hbot, Scheme.Hom.preimage_bot]; rfl
  · rw [← hpre, htop, Scheme.Hom.preimage_top]; rfl

private lemma bot_lt_domainOpen_symFreeCoordHom (X : Scheme.{u}) {R : Type u} [CommRing R]
    {I J : Type u} [Finite I] [Finite J] (e : I → J) {U : X.Opens} (hU : IsAffineOpen U)
    (eR : Γ(X, U) ≃+* R)
    (f₂ : MvPolynomial.homogeneousSubmodule I R →+*ᵍ MvPolynomial.homogeneousSubmodule J R)
    (hf₂ : ∀ p, f₂ p = MvPolynomial.rename e p)
    (h : ⊥ < Proj.domainOpen f₂ ∧ Proj.domainOpen f₂ < ⊤) :
    ⊥ < Proj.domainOpen (CommMon.gradedSectionsGradedHom
          ((gradedSymmetricAlgebra X).map (freeCoordHom X e)).hom U) ∧
      Proj.domainOpen (CommMon.gradedSectionsGradedHom
          ((gradedSymmetricAlgebra X).map (freeCoordHom X e)).hom U) < ⊤ :=
  bot_lt_domainOpen_of_gradedEquiv
    (CommMon.gradedSectionsGradedHom
      ((gradedSymmetricAlgebra X).map (freeCoordHom X e)).hom U) f₂
    (symFreeSectionsGradedHom X I hU eR) (symFreeSectionsGradedHomInv X I hU eR)
    (symFreeSectionsToMvPoly X I hU eR).apply_symm_apply
    (symFreeSectionsGradedHom X J hU eR) (symFreeSectionsGradedHomInv X J hU eR)
    (symFreeSectionsToMvPoly X J hU eR).apply_symm_apply
    (fun x ↦ (symFreeSectionsToMvPoly_naturality X e hU eR x).trans (hf₂ _).symm)
    h

/-- **Proper nonempty relative domain witness over `Spec ℚ`.** For the coordinate inclusion
`ψ : Sym_{𝒪}(𝒪^2) ⟶ Sym_{𝒪}(𝒪^3)` over `Spec ℚ`, the relative domain of definition satisfies
`⊥ < relativeProjDomainOpen ψ ∧ relativeProjDomainOpen ψ < ⊤`. -/
theorem bot_lt_relativeProjDomainOpen_specRatCoordSymHom_and_lt_top :
    ⊥ < relativeProjDomainOpen specRatCoordSymHom ∧
      relativeProjDomainOpen specRatCoordSymHom < ⊤ :=
  bot_lt_relativeProjDomainOpen_of_chart specRatCoordSymHom
    ⟨⊤, isAffineOpen_top (Spec (.of ℚ))⟩
    (bot_lt_domainOpen_symFreeCoordHom (Spec (.of ℚ)) Fin.castSucc (isAffineOpen_top _)
      (Scheme.ΓSpecIso (CommRingCat.of ℚ)).commRingCatIsoToRingEquiv
      Proj.mvPolyCastSuccHom
      (fun p ↦ RingHom.congr_fun Proj.mvPolyCastSuccHom_def p)
      Proj.bot_lt_domainOpen_mvPolyCastSuccHom_and_lt_top)

/-- **Strict-radical separation witness over `Spec (.of R)`.** For any nontrivial commutative ring
`R`, `A = Sym_{𝒪}(𝒪)` over `X = Spec (.of R)`, and cutoff `d₀ = 2`, the canonical truncation
inclusion `truncatedInclusion A 2` fails the unradicalized irrelevant-ideal containment on `⊤`,
satisfies the radical containment on all affine opens, and induces an isomorphism of nonempty
schemes `Proj_X(A) ≅ Proj_X(A_{≥ 2})`. -/
theorem unitTruncatedTwoWitness_spec (R : Type u) [CommRing R] [Nontrivial R] :
    let X : Scheme.{u} := Spec (.of R)
    let A : GradedQuasicoherentAlgebra X :=
      (gradedSymmetricAlgebra X).obj (𝟙_ (QuasicoherentSheaf X))
    ¬ (HomogeneousIdeal.irrelevant (A.obj.gradedSectionsGrading ⊤) ≤
        (HomogeneousIdeal.irrelevant ((truncated A 2).obj.gradedSectionsGrading ⊤)).map
          (CommMon.gradedSectionsGradedHom (truncatedInclusion A 2).hom ⊤)) ∧
      (∀ U : X.Opens, IsAffineOpen U →
        HomogeneousIdeal.irrelevant (A.obj.gradedSectionsGrading U) ≤
          ((HomogeneousIdeal.irrelevant ((truncated A 2).obj.gradedSectionsGrading U)).map
            (CommMon.gradedSectionsGradedHom (truncatedInclusion A 2).hom U)).radical) ∧
      Nonempty A.obj.relativeProj ∧
      Nonempty (truncated A 2).obj.relativeProj ∧
      Nonempty (A.obj.relativeProj ≅ (truncated A 2).obj.relativeProj) := by
  intro X A
  have hiso := relativeProjTruncatedIso A 2
  have hR : Nonempty X := inferInstanceAs (Nonempty (PrimeSpectrum R))
  obtain ⟨xR⟩ := hR
  refine ⟨fun hle ↦ ?_, ProjectiveSpectrum.irrelevant_le_radical_map_truncatedInclusion A.obj 2,
    ⟨(relativeProjGradedSymmetricAlgebraUnitIso X).inv xR⟩,
    ⟨hiso.hom ((relativeProjGradedSymmetricAlgebraUnitIso X).inv xR)⟩, ⟨hiso⟩⟩
  let htop : IsAffineOpen (⊤ : X.Opens) := isAffineOpen_top X
  let eTop := gradedSymmetricAlgebraSectionsEquiv (𝟙_ (QuasicoherentSheaf X)) htop
  let M := (Scheme.Modules.sectionsFunctor (⊤ : X.Opens)).obj
    (𝟙_ (QuasicoherentSheaf X)).obj
  let x := eTop (SymmetricAlgebra.ι Γ(X, ⊤) M (show M from (1 : Γ(X, ⊤))))
  have hx_mem : x ∈ A.obj.gradedSectionsGrading ⊤ 1 :=
    (gradedSymmetricAlgebraSectionsEquiv_mem_grade_iff _ htop 1 _).mpr
      (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule _ _ _)
  have hx_ne : x ≠ 0 := by
    intro h0
    let evLin : M →ₗ[Γ(X, ⊤)] Γ(X, ⊤) :=
      { toFun := fun s ↦ (show Γ(X, ⊤) from s)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun r s ↦ Scheme.Modules.unit_smul_eq_mul X ⊤ r s }
    have h1eq0 : (1 : Γ(X, ⊤)) = 0 := by
      have h := congrArg (SymmetricAlgebra.lift evLin)
        (eTop.injective (h0.trans (map_zero eTop).symm))
      exact (SymmetricAlgebra.lift_ι_apply evLin (show M from (1 : Γ(X, ⊤)))).symm.trans
        (h.trans (map_zero _))
    exact one_ne_zero (by
      simpa only [map_one, map_zero] using congrArg (Scheme.ΓSpecIso (CommRingCat.of R)).hom h1eq0)
  have hB1 : ∀ b ∈ (truncated A 2).obj.gradedSectionsGrading ⊤ 1,
      CommMon.gradedSectionsGradedHom (truncatedInclusion A 2).hom ⊤ b = 0 := by
    intro b hb
    obtain ⟨s, rfl⟩ := DirectSum.mem_summand.mp hb
    rw [CommMon.gradedSectionsGradedHom_apply, CommMon.gradedSectionsMap_of,
      truncatedInclusion_hom,
      ProjectiveSpectrum.truncatedInclusion_hom_hom_of_pos_of_lt A.obj 2 one_pos (by omega)]
    exact map_zero (DirectSum.of (fun n ↦ Γ(A.obj.X n, ⊤)) 1)
  have hdec1 := (decompose_zero_and_one_of_mem_map_irrelevant
    (CommMon.gradedSectionsGradedHom (truncatedInclusion A 2).hom ⊤) hB1
    (hle (HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos hx_mem))).2
  rw [DirectSum.decompose_of_mem_same (A.obj.gradedSectionsGrading ⊤) hx_mem] at hdec1
  exact hx_ne hdec1

/-- **Strict-radical separation witness over `Spec ℚ`.** For `A = Sym_{𝒪}(𝒪)` over `Spec ℚ` and
cutoff `d₀ = 2`, the canonical truncation inclusion `truncatedInclusion A 2` fails the unradicalized
irrelevant-ideal containment on `⊤`, satisfies the radical containment on all affine opens, and
induces an isomorphism of nonempty schemes `Proj_X(A) ≅ Proj_X(A_{≥ 2})`. -/
theorem specRatUnitTruncatedTwoWitness :
    let X : Scheme.{0} := Spec (.of ℚ)
    let A : GradedQuasicoherentAlgebra X :=
      (gradedSymmetricAlgebra X).obj (𝟙_ (QuasicoherentSheaf X))
    ¬ (HomogeneousIdeal.irrelevant (A.obj.gradedSectionsGrading ⊤) ≤
        (HomogeneousIdeal.irrelevant ((truncated A 2).obj.gradedSectionsGrading ⊤)).map
          (CommMon.gradedSectionsGradedHom (truncatedInclusion A 2).hom ⊤)) ∧
      (∀ U : X.Opens, IsAffineOpen U →
        HomogeneousIdeal.irrelevant (A.obj.gradedSectionsGrading U) ≤
          ((HomogeneousIdeal.irrelevant ((truncated A 2).obj.gradedSectionsGrading U)).map
            (CommMon.gradedSectionsGradedHom (truncatedInclusion A 2).hom U)).radical) ∧
      Nonempty A.obj.relativeProj ∧
      Nonempty (truncated A 2).obj.relativeProj ∧
      Nonempty (A.obj.relativeProj ≅ (truncated A 2).obj.relativeProj) :=
  unitTruncatedTwoWitness_spec ℚ

end SeparatingWitnesses

end AlgebraicGeometry.GradedQuasicoherentAlgebra

end PaperLib
