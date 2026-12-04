module

public import PaperLib.AlgebraicGeometry.Modules.GoodFiltration.FilteredResolution
public import PaperLib.AlgebraicGeometry.Modules.GoodFiltration.FilteredSpectralBound
public import PaperLib.RingTheory.WeylAlgebra.HomologicalDuality

import PaperLib.Algebra.DirectSum.Homogeneous
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.Algebra.Homology.ChainComplex.Exact

/-!
# Graded-Dual Spectral Complex for Strict Free Resolutions over the Weyl Algebra

Constructs the Bernstein-transposed graded involution `twistGradedAlgEquiv` on
`MvPolynomial (σ ⊕ σ) K`, the shifted good dual filtration `dualFiltration` on the dual cochain
complex of a `StrictBernsteinFreeResolution`, and the graded-dual spectral-page identification
between the `E_1` graded cohomology `gradedCochainH` and the homogeneous pieces of
`Ext^j(gr M, G)` over characteristic-zero fields under standard Lean axioms.

## Main definitions

* `PaperLib.WeylAlgebra.twistGradedAlgEquiv`: graded `K`-algebra involution on
  `MvPolynomial (σ ⊕ σ) K` fixing `X (.inl i)` and negating `X (.inr i)`.
* `PaperLib.WeylAlgebra.toFiniteProjResolution`: conversion of a `StrictBernsteinFreeResolution`
  into a `FiniteProjResolution` of length `2 * Fintype.card σ`.
* `PaperLib.WeylAlgebra.dualMaxShift` and `PaperLib.WeylAlgebra.dShift`: uniform shift bound and
  complementary dual shifts for a `StrictBernsteinFreeResolution`.
* `PaperLib.WeylAlgebra.dualFreeEquiv` and `PaperLib.WeylAlgebra.dualFiltration`: left
  `WeylAlgebra K σ`-linear identification of the dual of a finite free module and its shifted good
  filtration.
* `PaperLib.WeylAlgebra.gradedResAug`, `PaperLib.WeylAlgebra.gradedResDiff`,
  `PaperLib.WeylAlgebra.gradedDualPiece`, `PaperLib.WeylAlgebra.gradedDualDiff`,
  `PaperLib.WeylAlgebra.gradedDualCoboundary`, `PaperLib.WeylAlgebra.gradedDualH`, and
  `PaperLib.WeylAlgebra.gradedDualHPiece`: associated graded free resolution, `ℤ`-graded dual
  complex, and `ℤ`-graded cohomology pieces.
* `PaperLib.WeylAlgebra.gradedDualHEquivExt` and
  `PaperLib.WeylAlgebra.gradedCochainHDualFiltrationEquiv`: identification of `gradedDualH` with
  `Ext^j(gr M, MvPolynomial (σ ⊕ σ) K)` and of the `(j, p)`-graded cohomology of `dualFiltration`
  with `gradedDualHPiece`.

## Main results

* `PaperLib.WeylAlgebra.mem_gradedZPiece_twistGradedAlgEquiv_iff`: `twistGradedAlgEquiv` preserves
  every `ℤ`-graded piece `gradedZPiece`.
* `PaperLib.WeylAlgebra.associatedGradedBernsteinEquiv_twistGradedAlgEquiv_symm_symbol` and
  `PaperLib.WeylAlgebra.twistGradedAlgEquiv_symm_symbol_twist`: compatibility of
  `twistGradedAlgEquiv` with the principal symbol of `WeylAlgebra.twist`.
* `PaperLib.WeylAlgebra.isGoodModuleFiltration_dualFiltration` and
  `PaperLib.WeylAlgebra.isFilteredLinearMap_dualProjDiff`: `dualFiltration` is a good Bernstein
  module filtration and `dualProjDiff` is filtered.
* `PaperLib.WeylAlgebra.isInternal_gradedDualPiece` and
  `PaperLib.WeylAlgebra.isInternal_gradedDualHPiece`: internal `ℤ`-graded direct-sum
  decompositions on the graded dual complex and its cohomology.

## References

* Jan-Erik Roos, *Détermination de la dimension homologique globale des algèbres de Weyl*,
  C. R. Acad. Sci. Paris (1972).
* Jan-Erik Björk, *Rings of Differential Operators*, North-Holland Mathematical Library 21,
  North-Holland, 1979, Chapter 2.
* Ryoshi Hotta, Kiyoshi Takeuchi, and Toshiyuki Tanisaki, *D-Modules, Perverse Sheaves, and
  Representation Theory*, Progress in Mathematics, Birkhäuser, 2008, Section 2.6.
-/

public section

universe u

open scoped DirectSum

namespace PaperLib.WeylAlgebra

open _root_.WeylAlgebra _root_.Algebra.Filtration PaperLib.Algebra.Filtration
  PaperLib.MvPolynomial CategoryTheory

/-! ### Section 1: Graded Transposition -/

section GradedTwist

/-- Graded `K`-algebra involution on `MvPolynomial (σ ⊕ σ) K` fixing `X (.inl i)` and negating
`X (.inr i)`. -/
@[expose] noncomputable def twistGradedAlgEquiv (K σ : Type*) [CommRing K] :
    MvPolynomial (σ ⊕ σ) K ≃ₐ[K] MvPolynomial (σ ⊕ σ) K :=
  let f : MvPolynomial (σ ⊕ σ) K →ₐ[K] MvPolynomial (σ ⊕ σ) K := MvPolynomial.aeval
    (Sum.elim (fun i ↦ MvPolynomial.X (.inl i)) (fun i ↦ -MvPolynomial.X (.inr i)))
  AlgEquiv.ofAlgHom f f (MvPolynomial.algHom_ext fun u ↦ by rcases u with i | i <;> simp [f])
    (MvPolynomial.algHom_ext fun u ↦ by rcases u with i | i <;> simp [f])

/-- Evaluating `twistGradedAlgEquiv` on the position variable `X (.inl i)`. -/
@[simp, grind =] theorem twistGradedAlgEquiv_X_inl (K : Type*) {σ : Type*} [CommRing K]
    (i : σ) :
    twistGradedAlgEquiv K σ (MvPolynomial.X (.inl i)) = MvPolynomial.X (.inl i) := by
  simp [twistGradedAlgEquiv]

/-- Evaluating `twistGradedAlgEquiv` on the derivation variable `X (.inr i)`. -/
@[simp, grind =] theorem twistGradedAlgEquiv_X_inr (K : Type*) {σ : Type*} [CommRing K]
    (i : σ) :
    twistGradedAlgEquiv K σ (MvPolynomial.X (.inr i)) = -MvPolynomial.X (.inr i) := by
  simp [twistGradedAlgEquiv]

/-- `twistGradedAlgEquiv` is its own inverse equivalence. -/
@[simp, grind =] theorem twistGradedAlgEquiv_symm (K σ : Type*) [CommRing K] :
    (twistGradedAlgEquiv K σ).symm = twistGradedAlgEquiv K σ := rfl

/-- Applying `twistGradedAlgEquiv` twice is the identity. -/
@[simp, grind =] theorem twistGradedAlgEquiv_apply_apply (K : Type*) {σ : Type*} [CommRing K]
    (p : MvPolynomial (σ ⊕ σ) K) :
    twistGradedAlgEquiv K σ (twistGradedAlgEquiv K σ p) = p :=
  (twistGradedAlgEquiv K σ).symm_apply_apply p

private lemma twistGradedAlgEquiv_mem_homogeneousSubmodule {K σ : Type*} [CommRing K] (m : ℕ)
    {p : MvPolynomial (σ ⊕ σ) K} (hp : p ∈ MvPolynomial.homogeneousSubmodule (σ ⊕ σ) K m) :
    twistGradedAlgEquiv K σ p ∈ MvPolynomial.homogeneousSubmodule (σ ⊕ σ) K m := by
  classical
  rw [MvPolynomial.mem_homogeneousSubmodule] at hp; rw [← p.support_sum_monomial_coeff, map_sum]
  refine Submodule.sum_mem _ fun s hs ↦ ?_
  have hdeg : (s.sum fun _ d ↦ d) = m := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hp (MvPolynomial.mem_support_iff.mp hs)
  rw [show MvPolynomial.monomial s (p.coeff s) = p.coeff s • MvPolynomial.monomial s 1 by
    simp [MvPolynomial.smul_monomial], map_smul]
  refine Submodule.smul_mem _ _ ?_; rw [← hdeg]; clear hs hdeg hp m p
  induction s using Finsupp.induction with
  | zero =>
    rw [MvPolynomial.monomial_zero', map_one, map_one, Finsupp.sum_zero_index,
      MvPolynomial.mem_homogeneousSubmodule]; exact MvPolynomial.isHomogeneous_one _ _
  | single_add u d s' _ _ ih =>
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl,
      show MvPolynomial.monomial (Finsupp.single u d + s') (1 : K) = MvPolynomial.X u ^ d *
        MvPolynomial.monomial s' 1 by rw [MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul_monomial, one_mul], map_mul, map_pow]
    have hu : (twistGradedAlgEquiv K σ (MvPolynomial.X u)).IsHomogeneous 1 := match u with
      | .inl _ => by simp [MvPolynomial.isHomogeneous_X]
      | .inr _ => by simp [(MvPolynomial.isHomogeneous_X K _).neg]
    exact (by simpa only [one_mul] using hu.pow d :
      (twistGradedAlgEquiv K σ (MvPolynomial.X u) ^ d).IsHomogeneous d).mul ih

/-- `twistGradedAlgEquiv K σ` preserves every `ℤ`-graded piece `gradedZPiece`. -/
@[simp] theorem mem_gradedZPiece_twistGradedAlgEquiv_iff {K σ : Type*} [CommRing K] (c : ℤ)
    (p : MvPolynomial (σ ⊕ σ) K) :
    twistGradedAlgEquiv K σ p ∈ gradedZPiece K (σ ⊕ σ) c ↔ p ∈ gradedZPiece K (σ ⊕ σ) c := by
  have hfwd (q : MvPolynomial (σ ⊕ σ) K) (hq : q ∈ gradedZPiece K (σ ⊕ σ) c) :
      twistGradedAlgEquiv K σ q ∈ gradedZPiece K (σ ⊕ σ) c := by
    rcases lt_or_ge c 0 with hc | hc
    · rw [gradedZPiece_of_neg K (σ ⊕ σ) hc, Submodule.mem_bot] at hq; simp [hq]
    · lift c to ℕ using hc; rw [gradedZPiece_natCast] at hq ⊢
      exact twistGradedAlgEquiv_mem_homogeneousSubmodule c hq
  exact ⟨fun h ↦ by simpa only [twistGradedAlgEquiv_apply_apply] using hfwd _ h, hfwd p⟩

private lemma symbol_congr_bernstein' {K σ : Type*} [CommRing K] {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (u : bernsteinFiltration K σ m₁) (v : bernsteinFiltration K σ m₂) (huv : u.1 = v.1) :
    symbol (bernsteinFiltration K σ) m₁ u = symbol (bernsteinFiltration K σ) m₂ v := by
  subst hm; exact congrArg _ (Subtype.ext huv)

private noncomputable def grTwistEquiv (K σ : Type*) [CommRing K] [IsDomain K] [CharZero K] :
    AssociatedGraded (bernsteinFiltration K σ) ≃ₐ[K]
      AssociatedGraded (bernsteinFiltration K σ) :=
  (associatedGradedBernsteinEquiv K σ).symm.trans
    ((twistGradedAlgEquiv K σ).trans (associatedGradedBernsteinEquiv K σ))

private lemma twist_symbol_step_one {K σ : Type*} [CommRing K] [IsDomain K] [CharZero K]
    (u : bernsteinFiltration K σ 1) :
    grTwistEquiv K σ (symbol (bernsteinFiltration K σ) 1 u) = symbol (bernsteinFiltration K σ) 1
      ⟨twist u.1, (twist_mem_bernsteinFiltration_iff u.1 1).mpr u.2⟩ := by
  let B := bernsteinFiltration K σ
  let tw {v : WeylAlgebra K σ} (hv : v ∈ B 1) : B 1 :=
    ⟨twist v, (twist_mem_bernsteinFiltration_iff v 1).mpr hv⟩
  have hsub {v : WeylAlgebra K σ} (h : v ∈ Submodule.span K (generators K σ)) : v ∈ B 1 := by
    dsimp only [B]; rw [bernsteinFiltration_one]; exact Submodule.mem_sup_right h
  rcases u with ⟨u, hu₀⟩
  rcases Submodule.mem_sup.mp ((bernsteinFiltration_one (k := K) (σ := σ)) ▸ hu₀) with
    ⟨u₁, hu₁, u₂, hu₂, hsum⟩
  rcases Submodule.mem_one.mp hu₁ with ⟨r, rfl⟩
  have hsym (w v : WeylAlgebra K σ) (hw1 : w ∈ B 1) (hv1 : v ∈ B 1)
      (hw2 : algebraMap K _ r = w - v) : symbol B 1 ⟨w, hw1⟩ = symbol B 1 ⟨v, hv1⟩ := by
    rw [← sub_eq_zero, ← map_sub, symbol_eq_zero_iff, prev_succ]; dsimp only [B]
    rw [bernsteinFiltration_zero]; exact Submodule.mem_one.mpr ⟨r, hw2⟩
  rw [hsym u u₂ hu₀ (hsub hu₂) (by rw [← hsum, add_sub_cancel_right]),
    hsym (twist u) (twist u₂) (tw hu₀).2 (tw (hsub hu₂)).2
      (by rw [← hsum, twist_add, add_sub_cancel_right, twist_algebraMap])]
  refine Submodule.span_induction (p := fun v hv ↦
      grTwistEquiv K σ (symbol B 1 ⟨v, hsub hv⟩) = symbol B 1 (tw (hsub hv)))
    ?_ (by simp [show (⟨0, hsub (zero_mem _)⟩ : B 1) = 0 from rfl,
      show tw (hsub (zero_mem _)) = 0 from Subtype.ext twist_zero])
    (fun a b ha hb iha ihb ↦ by
      rw [show (⟨a + b, hsub (add_mem ha hb)⟩ : B 1) = ⟨a, hsub ha⟩ + ⟨b, hsub hb⟩ from rfl,
        show tw (hsub (add_mem ha hb)) = tw (hsub ha) + tw (hsub hb) from
          Subtype.ext (twist_add a b), map_add, map_add, map_add, iha, ihb])
    (fun c a ha iha ↦ by
      rw [show (⟨c • a, hsub (Submodule.smul_mem _ c ha)⟩ : B 1) = c • ⟨a, hsub ha⟩ from rfl,
        show tw (hsub (Submodule.smul_mem _ c ha)) = c • tw (hsub ha) from
          Subtype.ext (twist_smul c a), map_smul, map_smul, map_smul, iha]) hu₂
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · rw [show tw (X_mem_bernsteinFiltration_one i) = ⟨X K i, X_mem_bernsteinFiltration_one i⟩
      from Subtype.ext (twist_X i)]; simp [grTwistEquiv, B]
  · rw [show tw (D_mem_bernsteinFiltration_one i) = -⟨D K i, D_mem_bernsteinFiltration_one i⟩
      from Subtype.ext (twist_D i), map_neg]; simp [grTwistEquiv, B]

/-- `twistGradedAlgEquiv K σ` intertwines the associated graded symbol of `WeylAlgebra.twist`
with the associated graded symbol in `MvPolynomial (σ ⊕ σ) K`. -/
theorem associatedGradedBernsteinEquiv_twistGradedAlgEquiv_symm_symbol {K σ : Type*}
    [CommRing K] [IsDomain K] [CharZero K] (m : ℕ) (w : WeylAlgebra K σ)
    (hw : w ∈ bernsteinFiltration K σ m) :
    associatedGradedBernsteinEquiv K σ (twistGradedAlgEquiv K σ
      ((associatedGradedBernsteinEquiv K σ).symm (symbol (bernsteinFiltration K σ) m ⟨w, hw⟩))) =
      symbol (bernsteinFiltration K σ) m
        ⟨twist w, (twist_mem_bernsteinFiltration_iff w m).mpr hw⟩ := by
  let B := bernsteinFiltration K σ
  let tw {k : ℕ} {z : WeylAlgebra K σ} (hz : z ∈ B k) : B k :=
    ⟨twist z, (twist_mem_bernsteinFiltration_iff z k).mpr hz⟩
  change grTwistEquiv K σ (symbol B m ⟨w, hw⟩) = symbol B m (tw hw)
  induction m generalizing w with
  | zero =>
    have hw0 := hw; rw [bernsteinFiltration_zero] at hw0
    rcases Submodule.mem_one.mp hw0 with ⟨r, rfl⟩
    rw [show tw hw = ⟨algebraMap K _ r, hw⟩ from Subtype.ext (twist_algebraMap r),
      symbol_algebraMap, AlgEquiv.commutes]
  | succ m ihm =>
    have hm' : w ∈ B 1 * B m := by
      rw [bernsteinFiltration_eq_pow_generators] at hw; dsimp only [B]
      rw [bernsteinFiltration_one, bernsteinFiltration_eq_pow_generators, ← pow_succ']; exact hw
    refine (Submodule.mul_induction_on hm' (C := fun z ↦ ∃ hz : z ∈ B (m + 1),
        grTwistEquiv K σ (symbol B (m + 1) ⟨z, hz⟩) = symbol B (m + 1) (tw hz))
      (fun g hg u hu ↦ by
        have h1m : 1 + m = m + 1 := Nat.add_comm 1 m
        have hmul : g * u ∈ B (1 + m) := SetLike.mul_mem_graded hg hu
        have hgu : g * u ∈ B (m + 1) := h1m ▸ hmul; refine ⟨hgu, ?_⟩
        rw [symbol_congr_bernstein' h1m.symm ⟨g * u, hgu⟩ ⟨g * u, hmul⟩ rfl,
          symbol_congr_bernstein' h1m.symm (tw hgu) (tw hmul) rfl, ← symbol_mul_symbol B ⟨g, hg⟩
          ⟨u, hu⟩, map_mul, twist_symbol_step_one ⟨g, hg⟩, ihm u hu, symbol_mul_symbol B (tw hg)
          (tw hu), ← sub_eq_zero, ← map_sub, symbol_eq_zero_iff]
        change twist g * twist u - twist (g * u) ∈ prev B (1 + m)
        rw [twist_mul, ← Ring.lie_def, Nat.add_comm 1 m, prev_succ]
        exact bernsteinFiltration_mono (by omega)
          (lie_mem_bernsteinFiltration_sub_two (tw hg).2 (tw hu).2))
      (fun x y ⟨hxB, ihx⟩ ⟨hyB, ihy⟩ ↦ have hxy := (B (m + 1)).add_mem hxB hyB; ⟨hxy, by
        rw [show (⟨x + y, hxy⟩ : B (m + 1)) = ⟨x, hxB⟩ + ⟨y, hyB⟩ from rfl,
          show tw hxy = tw hxB + tw hyB from Subtype.ext (twist_add x y),
          map_add, map_add, map_add, ihx, ihy]⟩)).2

/-- Applying `twistGradedAlgEquiv` to the polynomial preimage of the symbol of `twist w`
recovers the polynomial preimage of the symbol of `w`. -/
theorem twistGradedAlgEquiv_symm_symbol_twist {K σ : Type*} [CommRing K] [IsDomain K]
    [CharZero K] (m : ℕ) (w : WeylAlgebra K σ) (hw : w ∈ bernsteinFiltration K σ m) :
    twistGradedAlgEquiv K σ ((associatedGradedBernsteinEquiv K σ).symm
      (symbol (bernsteinFiltration K σ) m
        ⟨twist w, (twist_mem_bernsteinFiltration_iff w m).mpr hw⟩)) =
      (associatedGradedBernsteinEquiv K σ).symm (symbol (bernsteinFiltration K σ) m ⟨w, hw⟩) := by
  have h := congrArg (fun z ↦ twistGradedAlgEquiv K σ ((associatedGradedBernsteinEquiv K σ).symm z))
    (associatedGradedBernsteinEquiv_twistGradedAlgEquiv_symm_symbol m w hw)
  simpa only [AlgEquiv.symm_apply_apply, twistGradedAlgEquiv_apply_apply] using h.symm

end GradedTwist

private lemma pi_eq_sum_smul_single {R : Type*} [Semiring R] {r : ℕ} (x : Fin r → R) :
    x = ∑ i : Fin r, x i • Pi.single i (1 : R) := by ext l; simp [Finset.sum_apply, Pi.single_apply]

/-! ### Section 2: Dual Filtration on `StrictBernsteinFreeResolution` -/

section GradedDualBridge

variable {K σ N : Type u} [Field K] [CharZero K] [Fintype σ]
  [AddCommGroup N] [Module K N] [Module (WeylAlgebra K σ) N]
  [IsScalarTower K (WeylAlgebra K σ) N] {Γ : ℕ → Submodule K N}
  [IsModuleFiltration (bernsteinFiltration K σ) (prev (bernsteinFiltration K σ)) Γ (modulePrev Γ)]
  (P : StrictBernsteinFreeResolution K σ Γ)

/-- View a `StrictBernsteinFreeResolution K σ Γ` as a `FiniteProjResolution` of length
`2 * Fintype.card σ`. -/
@[expose] noncomputable def toFiniteProjResolution :
    FiniteProjResolution (WeylAlgebra K σ) N (2 * Fintype.card σ) where
  obj j := Fin (P.rank j) → WeylAlgebra K σ
  addCommGroup _ := inferInstance; module _ := inferInstance
  finite _ := inferInstance; projective _ := inferInstance
  subsingleton_of_gt j hj := by rw [P.rank_eq_zero j hj]; exact inferInstance
  aug := P.aug; diff := P.diff; surjective_aug := P.surjective_aug
  exact_zero := P.exact_zero; exact_succ := P.exact_succ

/-- Uniform upper bound on all shifts `P.shift j i` across `StrictBernsteinFreeResolution`. -/
@[expose] def dualMaxShift : ℕ :=
  (Finset.range (2 * Fintype.card σ + 1)).sup fun j ↦ Finset.univ.sup (P.shift j)

omit [CharZero K] in
/-- Every shift `P.shift j i` of `P` is bounded above by `dualMaxShift P`. -/
theorem shift_le_dualMaxShift (j : ℕ) (i : Fin (P.rank j)) :
    P.shift j i ≤ dualMaxShift P := by
  by_cases hj : j ≤ 2 * Fintype.card σ
  · exact le_trans (Finset.le_sup (Finset.mem_univ i)) (Finset.le_sup
      (f := fun k ↦ Finset.univ.sup (P.shift k)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  · have hr := P.rank_eq_zero j (Nat.lt_of_not_ge hj); have hlt := i.isLt; omega

/-- Complementary dual shift `dualMaxShift P - P.shift j i`. -/
@[expose] def dShift (j : ℕ) (i : Fin (P.rank j)) : ℕ := dualMaxShift P - P.shift j i

/-- Canonical left `WeylAlgebra K σ`-linear equivalence identifying
`WeylDualHom K σ (Fin (P.rank j) → WeylAlgebra K σ)` with `Fin (P.rank j) → WeylAlgebra K σ`. -/
@[expose] def dualFreeEquiv (j : ℕ) :
    WeylDualHom K σ (Fin (P.rank j) → WeylAlgebra K σ) ≃ₗ[WeylAlgebra K σ]
      (Fin (P.rank j) → WeylAlgebra K σ) where
  toFun φ i := twist (φ.toLinearMap (Pi.single i 1))
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp
  invFun v := ⟨{ toFun := fun x ↦ ∑ i : Fin (P.rank j), x i * twist (v i)
                 map_add' := fun _ _ ↦ by simp [add_mul, Finset.sum_add_distrib]
                 map_smul' := fun _ _ ↦ by simp [smul_eq_mul, Finset.mul_sum, mul_assoc] }⟩
  left_inv φ := WeylDualHom.ext (LinearMap.ext fun x ↦ by
    classical
    change ∑ i : Fin (P.rank j), x i * twist (twist (φ.toLinearMap (Pi.single i 1))) = _
    simp_rw [twist_twist, ← smul_eq_mul, ← map_smul, ← map_sum, ← pi_eq_sum_smul_single x])
  right_inv v := by ext i; simp [Pi.single_apply]

omit [CharZero K] in
/-- Coordinate evaluation of `dualFreeEquiv`. -/
@[simp] theorem dualFreeEquiv_apply (j : ℕ)
    (φ : WeylDualHom K σ (Fin (P.rank j) → WeylAlgebra K σ)) (i : Fin (P.rank j)) :
    dualFreeEquiv P j φ i = twist (φ.toLinearMap (Pi.single i 1)) := rfl

omit [CharZero K] in
/-- Evaluation formula for `(dualFreeEquiv P j).symm`. -/
@[simp] theorem dualFreeEquiv_symm_apply (j : ℕ)
    (v x : Fin (P.rank j) → WeylAlgebra K σ) :
    ((dualFreeEquiv P j).symm v).toLinearMap x = ∑ i : Fin (P.rank j), x i * twist (v i) := rfl

/-- Shifted good filtration on `WeylDualHom K σ (Fin (P.rank j) → WeylAlgebra K σ)`. -/
@[expose] noncomputable def dualFiltration (j : ℕ) :
    ℕ → Submodule K (WeylDualHom K σ (Fin (P.rank j) → WeylAlgebra K σ)) :=
  pullbackModuleFiltration (shiftedFreeFiltration K σ (dShift P j))
    (dualFreeEquiv P j).toLinearMap

omit [CharZero K] in
/-- Membership characterization for `dualFiltration P j m`. -/
theorem mem_dualFiltration_iff (j m : ℕ)
    (φ : WeylDualHom K σ (Fin (P.rank j) → WeylAlgebra K σ)) :
    φ ∈ dualFiltration P j m ↔ ∀ i : Fin (P.rank j), if dShift P j i ≤ m then
        φ.toLinearMap (Pi.single i 1) ∈ bernsteinFiltration K σ (m - dShift P j i)
      else φ.toLinearMap (Pi.single i 1) = 0 := by
  simp only [dualFiltration, mem_pullbackModuleFiltration_iff, LinearEquiv.coe_toLinearMap,
    mem_shiftedFreeFiltration_iff, dualFreeEquiv_apply, twist_mem_bernsteinFiltration_iff]
  refine forall_congr' fun i ↦ ?_; split_ifs with hi
  · exact Iff.rfl
  · exact ⟨fun h ↦ by simpa only [twist_twist, twist_zero] using congrArg twist h,
      fun h ↦ by rw [h, twist_zero]⟩

/-- Graded scalar multiplication instance for `dualFiltration P j`. -/
noncomputable instance instGradedSMulDualFiltration (j : ℕ) :
    SetLike.GradedSMul (bernsteinFiltration K σ) (dualFiltration P j) :=
  instGradedSMulPullbackModuleFiltration (bernsteinFiltration K σ)
    (shiftedFreeFiltration K σ (dShift P j)) (dualFreeEquiv P j).toLinearMap

/-- Module filtration instance for `dualFiltration P j`. -/
noncomputable instance instIsModuleFiltrationDualFiltration (j : ℕ) :
    IsModuleFiltration (bernsteinFiltration K σ) (prev (bernsteinFiltration K σ))
      (dualFiltration P j) (modulePrev (dualFiltration P j)) :=
  instIsModuleFiltrationPullbackModuleFiltration (bernsteinFiltration K σ)
    (shiftedFreeFiltration K σ (dShift P j)) (dualFreeEquiv P j).toLinearMap

/-- Exhaustivity instance for `dualFiltration P j`. -/
noncomputable instance instIsExhaustiveModuleDualFiltration (j : ℕ) :
    IsExhaustiveModule (dualFiltration P j) :=
  instIsExhaustiveModulePullbackModuleFiltration (shiftedFreeFiltration K σ (dShift P j))
    (dualFreeEquiv P j).toLinearMap

/-- `dualFiltration P j` is a good `bernsteinFiltration K σ`-module filtration. -/
theorem isGoodModuleFiltration_dualFiltration (j : ℕ) :
    IsGoodModuleFiltration (bernsteinFiltration K σ) (dualFiltration P j) :=
  isGoodModuleFiltration_pullback_of_injective
    (isGoodModuleFiltration_shiftedFreeFiltration K σ (dShift P j)) (dualFreeEquiv P j).injective

/-- Each step `dualFiltration P j m` is finite-dimensional over `K`. -/
instance instModuleFiniteDualFiltration (j m : ℕ) : Module.Finite K (dualFiltration P j m) :=
  Module.Finite.of_injective (LinearMap.codRestrict (shiftedFreeFiltration K σ (dShift P j) m)
    (((dualFreeEquiv P j).restrictScalars K).toLinearMap.comp (dualFiltration P j m).subtype)
    fun φ ↦ (mem_pullbackModuleFiltration_iff _ _ m φ.1).mp φ.2)
    fun _ _ h ↦ Subtype.ext ((dualFreeEquiv P j).injective (congrArg Subtype.val h))

omit [CharZero K] in
private lemma diff_pi_single_mem (j : ℕ) (k : Fin (P.rank (j + 1))) :
    P.diff j (Pi.single k 1) ∈ shiftedFreeFiltration K σ (P.shift j) (P.shift (j + 1) k) :=
  (isFilteredLinearMap_iff _ _ (P.diff j)).mp (P.isFiltered_diff j) _ fun i ↦ by
    by_cases hik : i = k <;> simp [hik]

omit [CharZero K] in
private lemma isFilteredLinearMap_dualPrecomp (j : ℕ) :
    IsFilteredLinearMap (dualFiltration P j) (dualFiltration P (j + 1))
      (WeylDualHom.precomp (P.diff j)) := by
  classical
  rw [isFilteredLinearMap_iff]; intro m φ hφ; rw [mem_dualFiltration_iff] at hφ ⊢; intro k
  change if dShift P (j + 1) k ≤ m then
      φ.toLinearMap (P.diff j (Pi.single k 1)) ∈ bernsteinFiltration K σ (m - dShift P (j + 1) k)
    else φ.toLinearMap (P.diff j (Pi.single k 1)) = 0
  have hu := diff_pi_single_mem P j k
  have hzero (i : Fin (P.rank j)) (hnot : ¬ (P.shift j i ≤ P.shift (j + 1) k ∧ dShift P j i ≤ m)) :
      P.diff j (Pi.single k 1) i * φ.toLinearMap (Pi.single i 1) = 0 := by
    by_cases hij : P.shift j i ≤ P.shift (j + 1) k
    · have hφi := hφ i; simp [show ¬ dShift P j i ≤ m from fun h ↦ hnot ⟨hij, h⟩] at hφi
      simp [hφi]
    · have hui := hu i; simp [hij] at hui; simp [hui]
  rw [pi_eq_sum_smul_single (P.diff j (Pi.single k 1)), map_sum]; split_ifs with hmk
  · refine Submodule.sum_mem _ fun i _ ↦ ?_; rw [map_smul, smul_eq_mul]
    by_cases hc : P.shift j i ≤ P.shift (j + 1) k ∧ dShift P j i ≤ m
    · have hui := hu i; have hφi := hφ i; simp only [hc.1, ↓reduceIte] at hui
      simp only [hc.2, ↓reduceIte] at hφi; have := shift_le_dualMaxShift P j i
      have := shift_le_dualMaxShift P (j + 1) k
      rw [show m - dShift P (j + 1) k = (P.shift (j + 1) k - P.shift j i) + (m - dShift P j i)
        by dsimp [dShift] at *; omega]; exact SetLike.mul_mem_graded hui hφi
    · rw [hzero i hc]; exact zero_mem _
  · refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [map_smul, smul_eq_mul]
    refine hzero i fun ⟨hij, hmi⟩ ↦ ?_
    have := shift_le_dualMaxShift P j i; have := shift_le_dualMaxShift P (j + 1) k
    dsimp [dShift] at hmk hmi; omega

omit [CharZero K] in
/-- The dual differential `dualProjDiff (toFiniteProjResolution P) j` is filtered with respect to
`dualFiltration P`. -/
theorem isFilteredLinearMap_dualProjDiff (j : ℕ) :
    IsFilteredLinearMap (dualFiltration P j) (dualFiltration P (j + 1))
      (dualProjDiff (toFiniteProjResolution P) j) :=
  (isFilteredLinearMap_iff _ _ _).mpr fun _ _ hφ ↦
    (isFilteredLinearMap_iff _ _ _).mp (isFilteredLinearMap_dualPrecomp P j) _ hφ

end GradedDualBridge

/-! ### Section 3: Dual Graded Complex and Spectral Identification -/

section GradedDualComplex

open Limits CochainComplex

variable {K σ N : Type u} [Field K] [CharZero K] [Fintype σ]
  [AddCommGroup N] [Module K N] [Module (WeylAlgebra K σ) N]
  [IsScalarTower K (WeylAlgebra K σ) N] {Γ : ℕ → Submodule K N}
  [IsModuleFiltration (bernsteinFiltration K σ) (prev (bernsteinFiltration K σ)) Γ (modulePrev Γ)]
  (P : StrictBernsteinFreeResolution K σ Γ)

/-- Graded augmentation on `Fin (P.rank 0) → MvPolynomial (σ ⊕ σ) K`. -/
noncomputable def gradedResAug :
    (Fin (P.rank 0) → MvPolynomial (σ ⊕ σ) K) →ₗ[MvPolynomial (σ ⊕ σ) K] GradedAssocMod K σ Γ :=
  (mapGradedAssocMod K σ P.isFiltered_aug).comp
    (gradedAssocShiftedFreeEquiv K σ (P.shift 0)).toLinearMap

/-- Graded resolution differential on `Fin (P.rank ·) → MvPolynomial (σ ⊕ σ) K`. -/
noncomputable def gradedResDiff (j : ℕ) :
    (Fin (P.rank (j + 1)) → MvPolynomial (σ ⊕ σ) K) →ₗ[MvPolynomial (σ ⊕ σ) K]
      (Fin (P.rank j) → MvPolynomial (σ ⊕ σ) K) :=
  (gradedAssocShiftedFreeEquiv K σ (P.shift j)).symm.toLinearMap.comp
    ((mapGradedAssocMod K σ (P.isFiltered_diff j)).comp
      (gradedAssocShiftedFreeEquiv K σ (P.shift (j + 1))).toLinearMap)

private lemma surjective_gradedResAug : Function.Surjective (gradedResAug P) :=
  P.surjective_graded_aug.comp (gradedAssocShiftedFreeEquiv K σ (P.shift 0)).surjective

private lemma exact_gradedRes_zero : Function.Exact (gradedResDiff P 0) (gradedResAug P) :=
  fun x ↦ ⟨fun hx ↦ let ⟨y, hy⟩ := (P.exact_graded_zero _).mp hx
    ⟨(gradedAssocShiftedFreeEquiv K σ (P.shift 1)).symm y, by simp [gradedResDiff, hy]⟩,
    fun ⟨w, hw⟩ ↦ hw ▸ by
      simp only [gradedResDiff, gradedResAug, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply]
      exact (P.exact_graded_zero _).mpr ⟨gradedAssocShiftedFreeEquiv K σ (P.shift 1) w, rfl⟩⟩

private lemma exact_gradedRes_succ (j : ℕ) :
    Function.Exact (gradedResDiff P (j + 1)) (gradedResDiff P j) := fun x ↦ ⟨fun hx ↦ by
  obtain ⟨y, hy⟩ := (P.exact_graded_succ j _).mp
    ((gradedAssocShiftedFreeEquiv K σ (P.shift j)).symm.injective (hx.trans (map_zero _).symm))
  refine ⟨(gradedAssocShiftedFreeEquiv K σ (P.shift (j + 2))).symm y, ?_⟩
  apply (gradedAssocShiftedFreeEquiv K σ (P.shift (j + 1))).injective; simp [gradedResDiff, hy],
  fun ⟨w, hw⟩ ↦ hw ▸ by
    simp only [gradedResDiff, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
    rw [(P.exact_graded_succ j _).mpr ⟨gradedAssocShiftedFreeEquiv K σ (P.shift (j + 2)) w, rfl⟩,
      map_zero]⟩

/-- Internal `ℤ`-grading on `Fin (P.rank j) → MvPolynomial (σ ⊕ σ) K` for the dual graded complex:
`piece j c = { v | ∀ i, v i ∈ gradedZPiece K (σ ⊕ σ) (c + P.shift j i) }`. -/
@[expose] noncomputable def gradedDualPiece (j : ℕ) (c : ℤ) :
    Submodule K (Fin (P.rank j) → MvPolynomial (σ ⊕ σ) K) where
  carrier := {v | ∀ i : Fin (P.rank j), v i ∈ gradedZPiece K (σ ⊕ σ) (c + P.shift j i)}
  zero_mem' _ := zero_mem _
  add_mem' ha hb i := Submodule.add_mem _ (ha i) (hb i)
  smul_mem' r _ hv i := Submodule.smul_mem _ r (hv i)

omit [CharZero K] in
/-- Membership characterization for `gradedDualPiece P j c`. -/
@[grind =] theorem mem_gradedDualPiece_iff (j : ℕ) (c : ℤ)
    (v : Fin (P.rank j) → MvPolynomial (σ ⊕ σ) K) :
    v ∈ gradedDualPiece P j c ↔
      ∀ i : Fin (P.rank j), v i ∈ gradedZPiece K (σ ⊕ σ) (c + P.shift j i) := Iff.rfl

omit [CharZero K] in
/-- `gradedDualPiece P j c` vanishes in all degrees `c < -(dualMaxShift P : ℤ)`. -/
theorem gradedDualPiece_of_lt_neg_maxShift (j : ℕ) {c : ℤ}
    (hc : c < -(dualMaxShift P : ℤ)) : gradedDualPiece P j c = ⊥ := by
  rw [eq_bot_iff]; intro v hv; rw [Submodule.mem_bot]; funext i
  have hle := shift_le_dualMaxShift P j i; have hvi := hv i
  rwa [gradedZPiece_of_neg K (σ ⊕ σ) (by omega), Submodule.mem_bot] at hvi

omit [CharZero K] in
/-- `gradedDualPiece P j` gives an internal `ℤ`-graded decomposition of
`Fin (P.rank j) → MvPolynomial (σ ⊕ σ) K`. -/
theorem isInternal_gradedDualPiece (j : ℕ) :
    DirectSum.IsInternal (gradedDualPiece P j) := by
  classical
  let M := gradedZPiece K (σ ⊕ σ)
  have hGint := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top M).mp
    (DirectSum.Decomposition.isInternal M)
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨fun c ↦ Submodule.disjoint_def.mpr fun v hvc hsup ↦ funext fun i ↦
      Submodule.disjoint_def.mp (hGint.1 (c + P.shift j i)) (v i) (hvc i) ?_,
    top_unique fun v _ ↦ ?_⟩
  · refine Submodule.iSup_induction (p := fun p ↦ ⨆ (_ : p ≠ c), gradedDualPiece P j p)
      (motive := fun w ↦ w i ∈ ⨆ m ≠ c + (P.shift j i : ℤ), M m) hsup
      (fun p _ hx ↦ Submodule.iSup_induction (p := fun _ : p ≠ c ↦ gradedDualPiece P j p)
        (motive := fun w ↦ w i ∈ ⨆ m ≠ c + (P.shift j i : ℤ), M m) hx
        (fun hpc _ hy ↦ Submodule.mem_iSup_of_mem (p + (P.shift j i : ℤ))
          (Submodule.mem_iSup_of_mem (fun h ↦ hpc (add_right_cancel h)) (hy i)))
        (by simp) fun _ _ ha hb ↦ by simpa using add_mem ha hb)
      (by simp) fun _ _ ha hb ↦ by simpa using add_mem ha hb
  · rw [show v = ∑ i : Fin (P.rank j), Pi.single i (v i) from
      funext fun k ↦ by simp [Pi.single_apply]]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.iSup_induction M
      (motive := fun g ↦ Pi.single i g ∈ ⨆ c, gradedDualPiece P j c)
      (hGint.2.ge (Submodule.mem_top : v i ∈ ⊤))
      (fun m g hg ↦ Submodule.mem_iSup_of_mem (m - P.shift j i) fun k ↦ by
        by_cases hki : k = i <;> [ (subst hki; simpa [sub_add_cancel] using hg);
          simp [Pi.single_eq_of_ne hki] ])
      (by simp) fun _ _ ha hb ↦ by rw [Pi.single_add]; exact add_mem ha hb

/-- Internal decomposition instance for `gradedDualPiece P j`. -/
noncomputable instance instDecompositionGradedDualPiece (j : ℕ) :
    DirectSum.Decomposition (gradedDualPiece P j) :=
  (isInternal_gradedDualPiece P j).chooseDecomposition

/-- Graded scalar multiplication instance for `gradedDualPiece P j`. -/
noncomputable instance instGradedSMulGradedDualPiece (j : ℕ) :
    SetLike.GradedSMul (gradedZPiece K (σ ⊕ σ)) (gradedDualPiece P j) where
  smul_mem {a b p v} hp hv i := by
    rw [vadd_eq_add, Pi.smul_apply, smul_eq_mul, add_assoc]
    exact SetLike.GradedMul.mul_mem hp (hv i)

private lemma gradedResDiff_pi_single_mem (j : ℕ) (k : Fin (P.rank (j + 1))) (i : Fin (P.rank j)) :
    gradedResDiff P j (Pi.single k 1) i ∈
      gradedZPiece K (σ ⊕ σ) ((P.shift (j + 1) k : ℤ) - P.shift j i) := by
  have h1 (l : Fin (P.rank (j + 1))) : (Pi.single k (1 : MvPolynomial (σ ⊕ σ) K) :
      Fin (P.rank (j + 1)) → MvPolynomial (σ ⊕ σ) K) l ∈
      gradedZPiece K (σ ⊕ σ) ((P.shift (j + 1) k : ℤ) - P.shift (j + 1) l) := by
    by_cases hlk : l = k <;> [ (subst hlk; simp [gradedZPiece_zero]);
      simp [Pi.single_eq_of_ne hlk] ]
  have hmap := mapGradedAssocMod_mem_gradedAssocZPiece K σ (P.isFiltered_diff j)
    ((gradedAssocShiftedFreeEquiv_mem_iff K σ (P.shift (j + 1)) (P.shift (j + 1) k)
      (Pi.single k 1)).mp h1)
  exact (gradedAssocShiftedFreeEquiv_mem_iff K σ (P.shift j) (P.shift (j + 1) k)
    (gradedResDiff P j (Pi.single k 1))).mpr (by simpa [gradedResDiff] using hmap) i

/-- Dual `MvPolynomial (σ ⊕ σ) K`-linear differential `precomp (gradedResDiff P j)`. -/
@[expose] noncomputable def gradedDualDiff (j : ℕ) :
    (Fin (P.rank j) → MvPolynomial (σ ⊕ σ) K) →ₗ[MvPolynomial (σ ⊕ σ) K]
      (Fin (P.rank (j + 1)) → MvPolynomial (σ ⊕ σ) K) where
  toFun v k := ∑ i : Fin (P.rank j), gradedResDiff P j (Pi.single k 1) i * v i
  map_add' _ _ := by funext k; simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    funext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Coordinate formula for `gradedDualDiff P j v k`. -/
@[simp] theorem gradedDualDiff_apply (j : ℕ) (v : Fin (P.rank j) → MvPolynomial (σ ⊕ σ) K)
    (k : Fin (P.rank (j + 1))) :
    gradedDualDiff P j v k = ∑ i : Fin (P.rank j), gradedResDiff P j (Pi.single k 1) i * v i := rfl

/-- `gradedDualDiff P j` preserves every `ℤ`-graded piece `gradedDualPiece`. -/
theorem gradedDualDiff_mem_gradedDualPiece (j : ℕ) (c : ℤ)
    {v : Fin (P.rank j) → MvPolynomial (σ ⊕ σ) K} (hv : v ∈ gradedDualPiece P j c) :
    gradedDualDiff P j v ∈ gradedDualPiece P (j + 1) c := fun k ↦ by
  rw [gradedDualDiff_apply]; refine Submodule.sum_mem _ fun i _ ↦ ?_
  have hm := SetLike.GradedMul.mul_mem (gradedResDiff_pi_single_mem P j k i) (hv i)
  rwa [show ((P.shift (j + 1) k : ℤ) - P.shift j i) + (c + P.shift j i) =
    c + P.shift (j + 1) k by ring] at hm

/-- Ambient coboundary `MvPolynomial (σ ⊕ σ) K`-submodule of `gradedDualDiff P`. -/
@[expose] noncomputable def gradedDualCoboundary :
    (j : ℕ) → Submodule (MvPolynomial (σ ⊕ σ) K) (Fin (P.rank j) → MvPolynomial (σ ⊕ σ) K)
  | 0 => ⊥ | j' + 1 => LinearMap.range (gradedDualDiff P j')

/-- At degree `0`, `gradedDualCoboundary P 0 = ⊥`. -/
@[simp] theorem gradedDualCoboundary_zero : gradedDualCoboundary P 0 = ⊥ := rfl

/-- At degree `j + 1`, `gradedDualCoboundary P (j + 1) = LinearMap.range (gradedDualDiff P j)`. -/
@[simp] theorem gradedDualCoboundary_succ (j : ℕ) :
    gradedDualCoboundary P (j + 1) = LinearMap.range (gradedDualDiff P j) := rfl

/-- Degree-`j` cohomology of the `MvPolynomial (σ ⊕ σ) K`-linear dual complex. -/
abbrev gradedDualH (j : ℕ) : Type u :=
  LinearMap.ker (gradedDualDiff P j) ⧸
    (gradedDualCoboundary P j).comap (LinearMap.ker (gradedDualDiff P j)).subtype

/-- Internal `ℤ`-graded piece `gradedDualHPiece P j c ≤ gradedDualH P j`. -/
@[expose] noncomputable def gradedDualHPiece (j : ℕ) (c : ℤ) : Submodule K (gradedDualH P j) :=
  ((gradedDualPiece P j c).comap
      ((LinearMap.ker (gradedDualDiff P j)).subtype.restrictScalars K)).map
    (((gradedDualCoboundary P j).comap
      (LinearMap.ker (gradedDualDiff P j)).subtype).mkQ.restrictScalars K)

/-- Membership characterization for `gradedDualHPiece P j c`. -/
theorem mem_gradedDualHPiece_iff (j : ℕ) (c : ℤ) (ξ : gradedDualH P j) :
    ξ ∈ gradedDualHPiece P j c ↔ ∃ z : LinearMap.ker (gradedDualDiff P j),
      (z : Fin (P.rank j) → MvPolynomial (σ ⊕ σ) K) ∈ gradedDualPiece P j c ∧
      Submodule.Quotient.mk z = ξ := by simp [gradedDualHPiece]

/-- `gradedDualHPiece P j c` vanishes for `c < -(dualMaxShift P : ℤ)`. -/
theorem gradedDualHPiece_of_lt_neg_maxShift (j : ℕ) {c : ℤ} (hc : c < -(dualMaxShift P : ℤ)) :
    gradedDualHPiece P j c = ⊥ := eq_bot_iff.mpr fun ξ hξ ↦ by
  obtain ⟨z, hz, rfl⟩ := (mem_gradedDualHPiece_iff P j c ξ).mp hξ
  rw [gradedDualPiece_of_lt_neg_maxShift P j hc, Submodule.mem_bot] at hz
  rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero, show z = 0 from Subtype.ext hz]
  exact zero_mem _

private noncomputable def gradedDualZPiece (j : ℕ) (c : ℤ) :
    Submodule K (LinearMap.ker (gradedDualDiff P j)) :=
  (gradedDualPiece P j c).comap ((LinearMap.ker (gradedDualDiff P j)).subtype.restrictScalars K)

private lemma isInternal_gradedDualZPiece (j : ℕ) : DirectSum.IsInternal (gradedDualZPiece P j) :=
  TauCeti.DirectSum.isInternal_comap (gradedDualPiece P j) (gradedDualZPiece P j)
    ((LinearMap.ker (gradedDualDiff P j)).subtype.restrictScalars K) Subtype.val_injective
    (fun _ _ ↦ Iff.rfl) fun c z ↦ ⟨⟨_, (Submodule.isHomogeneous_comap Function.injective_id
      (fun d _ hx ↦ gradedDualDiff_mem_gradedDualPiece P j d hx)
      (Submodule.isHomogeneous_bot (gradedDualPiece P (j + 1)))) c z.2⟩, rfl⟩

private noncomputable instance instDecompositionGradedDualZPiece (j : ℕ) :
    DirectSum.Decomposition (gradedDualZPiece P j) :=
  (isInternal_gradedDualZPiece P j).chooseDecomposition

private noncomputable def gradedDualHProj (j : ℕ) (c : ℤ) : gradedDualH P j →+ gradedDualH P j :=
  let Z := LinearMap.ker (gradedDualDiff P j); let B' := (gradedDualCoboundary P j).comap Z.subtype
  QuotientAddGroup.map B'.toAddSubgroup B'.toAddSubgroup
    (TauCeti.homogeneousComponent (gradedDualZPiece P j) c).toAddMonoidHom fun z hz ↦ by
      have hB_hom : DirectSum.SetLike.IsHomogeneous (gradedDualPiece P j)
          ((gradedDualCoboundary P j).restrictScalars K) := by
        cases j with
        | zero => exact Submodule.isHomogeneous_bot _
        | succ j' =>
          rw [gradedDualCoboundary_succ, LinearMap.range_eq_map]
          exact Submodule.isHomogeneous_map (fun a _ hx ↦ gradedDualDiff_mem_gradedDualPiece P
            j' a hx) (Submodule.isHomogeneous_top (gradedDualPiece P j'))
      rw [AddSubgroup.mem_comap, LinearMap.toAddMonoidHom_coe, TauCeti.homogeneousComponent_apply]
      change (Z.subtype.restrictScalars K) (DirectSum.decompose (gradedDualZPiece P j) z c) ∈
        gradedDualCoboundary P j
      rw [TauCeti.DirectSum.map_decompose_restrict (gradedDualPiece P j) (gradedDualZPiece P j)
        (Z.subtype.restrictScalars K) (fun _ _ ↦ Iff.rfl) c z]; exact hB_hom c hz

private lemma gradedDualHProj_coeAddMonoidHom (j : ℕ)
    (w : ⨁ c : ℤ, gradedDualHPiece P j c) (c : ℤ) :
    gradedDualHProj P j c (DirectSum.coeAddMonoidHom (gradedDualHPiece P j) w) =
      (w c : gradedDualH P j) := by
  induction w using DirectSum.induction_on with
  | zero => exact map_zero (gradedDualHProj P j c)
  | of c' x =>
    rw [DirectSum.coeAddMonoidHom_of]
    obtain ⟨z, hz, hzx⟩ := (mem_gradedDualHPiece_iff P j c' x.1).mp x.2; rw [← hzx]
    change Submodule.Quotient.mk (p := (gradedDualCoboundary P j).comap _)
      (TauCeti.homogeneousComponent (gradedDualZPiece P j) c z) = _
    by_cases hc : c' = c
    · subst hc; rw [TauCeti.homogeneousComponent_apply_of_mem (gradedDualZPiece P j) hz,
        DirectSum.of_eq_same, hzx]
    · rw [TauCeti.homogeneousComponent_apply_of_mem_ne (gradedDualZPiece P j) hz hc,
        Submodule.Quotient.mk_zero, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hc), ZeroMemClass.coe_zero]
  | add x y hx hy =>
    rw [map_add, (gradedDualHProj P j c).map_add, hx, hy, DirectSum.add_apply, Submodule.coe_add]

/-- `gradedDualHPiece P j` yields an internal `ℤ`-graded decomposition of `gradedDualH P j`. -/
theorem isInternal_gradedDualHPiece (j : ℕ) : DirectSum.IsInternal (gradedDualHPiece P j) := by
  refine ⟨fun x y hxy ↦ DirectSum.ext fun c ↦ Subtype.ext ?_, fun ξ ↦ ?_⟩
  · have hpc := congrArg (gradedDualHProj P j c) hxy
    rwa [gradedDualHProj_coeAddMonoidHom, gradedDualHProj_coeAddMonoidHom] at hpc
  · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
    refine Submodule.iSup_induction (gradedDualZPiece P j) (motive := fun z ↦ ∃ w,
        DirectSum.coeAddMonoidHom (gradedDualHPiece P j) w = (Submodule.Quotient.mk z :
          gradedDualH P j))
      (by rw [(isInternal_gradedDualZPiece P j).submodule_iSup_eq_top]; exact Submodule.mem_top)
      (fun c w hw ↦ ⟨DirectSum.of _ c ⟨Submodule.Quotient.mk w, ⟨w, hw, rfl⟩⟩,
        DirectSum.coeAddMonoidHom_of _ _ _⟩) ⟨0, map_zero _⟩
      fun _ _ ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ ↦ ⟨w₁ + w₂, by rw [map_add, hw₁, hw₂, Submodule.Quotient.mk_add]⟩

/-- Internal decomposition instance for `gradedDualHPiece P j`. -/
noncomputable instance instDecompositionGradedDualHPiece (j : ℕ) :
    DirectSum.Decomposition (gradedDualHPiece P j) :=
  (isInternal_gradedDualHPiece P j).chooseDecomposition

/-- Graded scalar multiplication instance for `gradedDualHPiece P j`. -/
noncomputable instance instGradedSMulGradedDualHPiece (j : ℕ) :
    SetLike.GradedSMul (gradedZPiece K (σ ⊕ σ)) (gradedDualHPiece P j) where
  smul_mem {a b p ξ} hp hξ := by
    obtain ⟨z, hz, rfl⟩ := (mem_gradedDualHPiece_iff P j b ξ).mp hξ
    rw [vadd_eq_add, ← Submodule.Quotient.mk_smul]
    exact (mem_gradedDualHPiece_iff P j (a + b) _).mpr
      ⟨p • z, SetLike.GradedSMul.smul_mem hp hz, rfl⟩

private noncomputable def grDualEquiv (r : ℕ) :
    ((Fin r → MvPolynomial (σ ⊕ σ) K) →ₗ[MvPolynomial (σ ⊕ σ) K] MvPolynomial (σ ⊕ σ) K) ≃ₗ[
      MvPolynomial (σ ⊕ σ) K] (Fin r → MvPolynomial (σ ⊕ σ) K) where
  toFun ψ i := ψ (Pi.single i 1)
  map_add' _ _ := by funext i; simp
  map_smul' _ _ := by funext i; simp
  invFun v :=
    { toFun := fun w ↦ ∑ i : Fin r, w i * v i
      map_add' := fun _ _ ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [smul_eq_mul, Finset.mul_sum, mul_assoc] }
  left_inv ψ := LinearMap.ext fun w ↦ by
    change ∑ i : Fin r, w i * ψ (Pi.single i 1) = ψ w
    simp_rw [← smul_eq_mul, ← map_smul, ← map_sum, ← pi_eq_sum_smul_single w]
  right_inv v := by funext i; simp [Pi.single_apply]

private noncomputable abbrev gradedResObj (k : ℕ) :
    ModuleCat.{u} (MvPolynomial (σ ⊕ σ) K) :=
  ModuleCat.of (MvPolynomial (σ ⊕ σ) K) (Fin (P.rank k) → MvPolynomial (σ ⊕ σ) K)

private lemma gradedResDiff_comp (k : ℕ) :
    ModuleCat.ofHom (gradedResDiff P (k + 1)) ≫ ModuleCat.ofHom (gradedResDiff P k) = 0 :=
  ModuleCat.hom_ext (LinearMap.ext fun x ↦ (exact_gradedRes_succ P k _).mpr ⟨x, rfl⟩)

private noncomputable def gradedResComplex :
    ChainComplex (ModuleCat.{u} (MvPolynomial (σ ⊕ σ) K)) ℕ :=
  ChainComplex.of (gradedResObj P) (fun k ↦ ModuleCat.ofHom (gradedResDiff P k))
    (gradedResDiff_comp P)

private lemma gradedResComplex_d_succ (k : ℕ) :
    (gradedResComplex P).d (k + 1) k = ModuleCat.ofHom (gradedResDiff P k) := by
  dsimp only [gradedResComplex]; exact ChainComplex.of_d _ _ k

private lemma gradedResComplex_d_one_zero_aug :
    (gradedResComplex P).d 1 0 ≫ ModuleCat.ofHom (gradedResAug P) = 0 :=
  ModuleCat.hom_ext (LinearMap.ext fun x ↦ by
    have hx : ((gradedResComplex P).d 1 0) x = gradedResDiff P 0 x := congrArg
      (fun f : (gradedResComplex P).X 1 ⟶ (gradedResComplex P).X 0 ↦ f.hom x)
      (gradedResComplex_d_succ P 0)
    change gradedResAug P (((gradedResComplex P).d 1 0) x) = 0
    rw [hx]; exact (exact_gradedRes_zero P _).mpr ⟨x, rfl⟩)

private noncomputable def gradedResProjectiveResolution :
    CategoryTheory.ProjectiveResolution
      (ModuleCat.of (MvPolynomial (σ ⊕ σ) K) (GradedAssocMod K σ Γ)) where
  complex := gradedResComplex P
  projective k := ModuleCat.projective_of_categoryTheory_projective (gradedResObj P k)
  π := (ChainComplex.toSingle₀Equiv (gradedResComplex P) _).symm
    ⟨ModuleCat.ofHom (gradedResAug P), gradedResComplex_d_one_zero_aug P⟩
  quasiIso := @ChainComplex.quasiIso_toSingle₀Equiv_symm _ _ _ _ (gradedResComplex P)
    (ModuleCat.ofHom (gradedResAug P)) _
    ((ModuleCat.epi_iff_surjective _).mpr (surjective_gradedResAug P))
    (ChainComplex.of_exact_d_one_zero (gradedResObj P) (fun k ↦ ModuleCat.ofHom (gradedResDiff P k))
      (gradedResDiff_comp P) (ModuleCat.ofHom (gradedResAug P))
      (ModuleCat.hom_ext (LinearMap.ext fun x ↦ (exact_gradedRes_zero P _).mpr ⟨x, rfl⟩))
      (hε' := gradedResComplex_d_one_zero_aug P)
      ((ShortComplex.moduleCat_exact_iff _).mpr fun x hx ↦ (exact_gradedRes_zero P x).mp hx))
    fun k ↦ ChainComplex.of_exactAt_succ (gradedResObj P)
      (fun k ↦ ModuleCat.ofHom (gradedResDiff P k)) (gradedResDiff_comp P) k
      ((ShortComplex.moduleCat_exact_iff _).mpr fun x hx ↦ (exact_gradedRes_succ P k x).mp hx)

private lemma extMk_zero_eq_zero_iff' {C : Type*} [Category C] [Abelian C] [HasExt C]
    {X Y : C} (Q : ProjectiveResolution X) (f : Q.complex.X 0 ⟶ Y) (hf : Q.complex.d 1 0 ≫ f = 0) :
    Q.extMk f 1 rfl hf = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  simp only [ProjectiveResolution.extMk, ← Q.extEquivCohomologyClass.apply_eq_iff_eq,
    Equiv.apply_symm_apply, ProjectiveResolution.extEquivCohomologyClass_zero,
    HomComplex.CohomologyClass.mk_eq_zero_iff] at h
  rw [HomComplex.Cocycle.toSingleMk_mem_coboundaries_iff _ _ _ _ _ 1 (by lia)] at h
  obtain ⟨g, hg⟩ := h
  rw [(CochainComplex.isZero_of_isStrictlyLE Q.cochainComplex 0 1 (by lia)).eq_of_src g 0,
    Limits.comp_zero] at hg
  exact (cancel_epi (Q.cochainComplexXIso (-0) 0 rfl).hom).mp (by simpa using hg.symm)

private noncomputable abbrev gradedDualToMor (k : ℕ)
    (v : Fin (P.rank k) → MvPolynomial (σ ⊕ σ) K) :
    (gradedResProjectiveResolution P).complex.X k ⟶
      ModuleCat.of (MvPolynomial (σ ⊕ σ) K) (MvPolynomial (σ ⊕ σ) K) :=
  ModuleCat.ofHom ((grDualEquiv (P.rank k)).symm v)

private lemma gradedDualDiff_eq_comp (k : ℕ) (v : Fin (P.rank k) → MvPolynomial (σ ⊕ σ) K) :
    gradedDualDiff P k v = grDualEquiv (P.rank (k + 1))
      ((gradedResProjectiveResolution P).complex.d (k + 1) k ≫ gradedDualToMor P k v).hom := by
  funext l; change gradedDualDiff P k v l = ((gradedResComplex P).d (k + 1) k ≫
    gradedDualToMor P k v).hom (Pi.single l 1); rw [gradedResComplex_d_succ]; rfl

private lemma gradedDualToMor_diff (k : ℕ) (v : Fin (P.rank k) → MvPolynomial (σ ⊕ σ) K) :
    (gradedResProjectiveResolution P).complex.d (k + 1) k ≫ gradedDualToMor P k v =
      gradedDualToMor P (k + 1) (gradedDualDiff P k v) :=
  ModuleCat.hom_ext (by
    rw [gradedDualDiff_eq_comp P k v]
    exact ((grDualEquiv (P.rank (k + 1))).symm_apply_apply _).symm)

private lemma gradedDualToExtCycle_cond (j : ℕ) (φ : LinearMap.ker (gradedDualDiff P j)) :
    (gradedResProjectiveResolution P).complex.d (j + 1) j ≫ gradedDualToMor P j φ.1 = 0 := by
  rw [gradedDualToMor_diff, LinearMap.mem_ker.mp φ.2]
  exact ModuleCat.hom_ext (LinearMap.ext fun _ ↦ by dsimp [gradedDualToMor]; rw [map_zero]; rfl)

private noncomputable def gradedDualToExtCycle (j : ℕ) :
    LinearMap.ker (gradedDualDiff P j) →ₗ[MvPolynomial (σ ⊕ σ) K] Abelian.Ext.{u}
      (ModuleCat.of (MvPolynomial (σ ⊕ σ) K) (GradedAssocMod K σ Γ))
      (ModuleCat.of (MvPolynomial (σ ⊕ σ) K) (MvPolynomial (σ ⊕ σ) K)) j where
  toFun φ := (gradedResProjectiveResolution P).extMk (gradedDualToMor P j φ.1) (j + 1) rfl
    (gradedDualToExtCycle_cond P j φ)
  map_add' _ _ := by
    rw [ProjectiveResolution.add_extMk]; congr 1
    exact ModuleCat.hom_ext (map_add (grDualEquiv (P.rank j)).symm _ _)
  map_smul' r _ := by
    rw [RingHom.id_apply, ProjectiveResolution.smul_extMk]; congr 1
    exact ModuleCat.hom_ext (map_smul (grDualEquiv (P.rank j)).symm r _)

private lemma gradedDualToExtCycle_ker (j : ℕ) :
    LinearMap.ker (gradedDualToExtCycle P j) =
      (gradedDualCoboundary P j).comap (LinearMap.ker (gradedDualDiff P j)).subtype := by
  ext φ; simp only [gradedDualToExtCycle, LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk,
    Submodule.mem_comap, Submodule.subtype_apply]
  cases j with
  | zero =>
    rw [extMk_zero_eq_zero_iff', gradedDualCoboundary_zero, Submodule.mem_bot]
    refine ⟨fun h ↦ (grDualEquiv (P.rank 0)).symm.injective (LinearMap.ext fun x ↦ ?_),
      fun h ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ by change ∑ i, x i * φ.1 i = 0; simp [h])⟩
    have hx := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) x
    change ((grDualEquiv (P.rank 0)).symm φ.1) x = 0 at hx; simpa using hx
  | succ j' =>
    rw [(gradedResProjectiveResolution P).extMk_eq_zero_iff _ _ rfl _ j' rfl,
      gradedDualCoboundary_succ, LinearMap.mem_range]
    refine ⟨fun ⟨g, hg⟩ ↦ ⟨grDualEquiv (P.rank j') g.hom, ?_⟩,
      fun ⟨w, hw⟩ ↦ ⟨gradedDualToMor P j' w, by rw [gradedDualToMor_diff, hw]⟩⟩
    have hto : gradedDualToMor P j' (grDualEquiv (P.rank j') g.hom) = g :=
      ModuleCat.hom_ext ((grDualEquiv (P.rank j')).symm_apply_apply g.hom)
    rw [gradedDualDiff_eq_comp P j', hto, hg]
    exact (grDualEquiv (P.rank (j' + 1))).apply_symm_apply _

private lemma gradedDualToExtCycle_surjective (j : ℕ) :
    Function.Surjective (gradedDualToExtCycle P j) := by
  intro α; obtain ⟨f, hf, hα⟩ := (gradedResProjectiveResolution P).extMk_surjective α (j + 1) rfl
  have hto : gradedDualToMor P j (grDualEquiv (P.rank j) f.hom) = f :=
    ModuleCat.hom_ext ((grDualEquiv (P.rank j)).symm_apply_apply f.hom)
  have hker : grDualEquiv (P.rank j) f.hom ∈ LinearMap.ker (gradedDualDiff P j) := by
    rw [LinearMap.mem_ker, gradedDualDiff_eq_comp P j, hto, hf]; exact map_zero _
  refine ⟨⟨grDualEquiv (P.rank j) f.hom, hker⟩, ?_⟩
  change (gradedResProjectiveResolution P).extMk
    (gradedDualToMor P j (grDualEquiv (P.rank j) f.hom)) (j + 1) rfl
    (gradedDualToExtCycle_cond P j ⟨grDualEquiv (P.rank j) f.hom, hker⟩) = α
  simp_rw [hto]; exact hα

/-- `MvPolynomial (σ ⊕ σ) K`-linear isomorphism between `gradedDualH P j` and
`Ext^j_G(gr M, G)`. -/
noncomputable def gradedDualHEquivExt (j : ℕ) :
    gradedDualH P j ≃ₗ[MvPolynomial (σ ⊕ σ) K] Abelian.Ext.{u}
      (ModuleCat.of (MvPolynomial (σ ⊕ σ) K) (GradedAssocMod K σ Γ))
      (ModuleCat.of (MvPolynomial (σ ⊕ σ) K) (MvPolynomial (σ ⊕ σ) K)) j :=
  (Submodule.quotEquivOfEq _ _ (gradedDualToExtCycle_ker P j).symm).trans
    ((gradedDualToExtCycle P j).quotKerEquivOfSurjective (gradedDualToExtCycle_surjective P j))

omit [Fintype σ] in
private lemma symm_symbol_mem_gradedZPiece {m : ℕ} {u : bernsteinFiltration K σ m} :
    (associatedGradedBernsteinEquiv K σ).symm (symbol (bernsteinFiltration K σ) m u) ∈
      gradedZPiece K (σ ⊕ σ) m := by
  rw [gradedZPiece_natCast]
  have hr : symbol (bernsteinFiltration K σ) m u ∈
      LinearMap.range (DirectSum.lof K ℕ (GradedPiece (bernsteinFiltration K σ)) m) :=
    ⟨principalSymbol (bernsteinFiltration K σ) m u, rfl⟩
  rw [← map_homogeneousSubmodule_associatedGradedBernsteinEquiv K σ m] at hr
  obtain ⟨_, hf, hfe⟩ := hr; rw [← hfe]; simpa using hf

omit [CharZero K] in
private lemma dualFiltration_coord_mem {j p : ℕ}
    {φ : WeylDualHom K σ (Fin (P.rank j) → WeylAlgebra K σ)} (hφ : φ ∈ dualFiltration P j p)
    {i : Fin (P.rank j)} (hi : dShift P j i ≤ p) :
    φ.toLinearMap (Pi.single i 1) ∈ bernsteinFiltration K σ (p - dShift P j i) := by
  have h := (mem_dualFiltration_iff P j p φ).mp hφ i; simpa [hi] using h

private noncomputable def dualGrCoord {j p : ℕ} (φ : dualFiltration P j p)
    (i : Fin (P.rank j)) : MvPolynomial (σ ⊕ σ) K :=
  if hi : dShift P j i ≤ p then
    (associatedGradedBernsteinEquiv K σ).symm (symbol (bernsteinFiltration K σ) (p - dShift P j i)
      ⟨φ.1.toLinearMap (Pi.single i 1), dualFiltration_coord_mem P φ.2 hi⟩) else 0

private noncomputable def gradedDualPieceHom (j p : ℕ) :
    dualFiltration P j p →ₗ[K] gradedDualPiece P j ((p : ℤ) - dualMaxShift P) where
  toFun φ := ⟨dualGrCoord P φ, fun i ↦ by
    by_cases hi : dShift P j i ≤ p <;> [skip; simp [dualGrCoord, hi]]
    simp only [dualGrCoord, hi, ↓reduceDIte]; have := shift_le_dualMaxShift P j i
    rw [show (p : ℤ) - dualMaxShift P + P.shift j i = ((p - dShift P j i : ℕ) : ℤ) by
      dsimp [dShift] at *; omega]; exact symm_symbol_mem_gradedZPiece⟩
  map_add' φ₁ φ₂ := Subtype.ext <| funext fun i ↦ by
    by_cases hi : dShift P j i ≤ p <;> [skip; simp [dualGrCoord, hi]]
    simp only [dualGrCoord, hi, ↓reduceDIte, Pi.add_apply, Submodule.coe_add]
    rw [show (⟨(φ₁.1 + φ₂.1).toLinearMap (Pi.single i 1), _⟩ :
        bernsteinFiltration K σ (p - dShift P j i)) =
      ⟨φ₁.1.toLinearMap (Pi.single i 1), dualFiltration_coord_mem P φ₁.2 hi⟩ +
      ⟨φ₂.1.toLinearMap (Pi.single i 1), dualFiltration_coord_mem P φ₂.2 hi⟩ from rfl,
      map_add, map_add]
  map_smul' r φ := Subtype.ext <| funext fun i ↦ by
    by_cases hi : dShift P j i ≤ p <;> [skip; simp [dualGrCoord, hi]]
    simp only [dualGrCoord, hi, ↓reduceDIte, Pi.smul_apply, SetLike.val_smul, RingHom.id_apply]
    rw [show (⟨(r • φ.1).toLinearMap (Pi.single i 1), _⟩ :
        bernsteinFiltration K σ (p - dShift P j i)) =
      r • ⟨φ.1.toLinearMap (Pi.single i 1), dualFiltration_coord_mem P φ.2 hi⟩ from rfl,
      map_smul, map_smul]

private lemma gradedDualPieceHom_ker (j p : ℕ) :
    LinearMap.ker (gradedDualPieceHom P j p) =
      (modulePrev (dualFiltration P j) p).comap (dualFiltration P j p).subtype := by
  classical
  ext φ; rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply]
  have hker_iff : gradedDualPieceHom P j p φ = 0 ↔ ∀ i : Fin (P.rank j), if hi : dShift P j i ≤ p
      then φ.1.toLinearMap (Pi.single i 1) ∈ prev (bernsteinFiltration K σ) (p - dShift P j i)
      else True := by
    rw [Subtype.ext_iff, funext_iff]; refine forall_congr' fun i ↦ ?_
    change dualGrCoord P φ i = 0 ↔ _; by_cases hi : dShift P j i ≤ p
    · simp only [dualGrCoord, hi, ↓reduceDIte,
        map_eq_zero_iff _ (associatedGradedBernsteinEquiv K σ).symm.injective, symbol_eq_zero_iff]
    · simp [dualGrCoord, hi]
  rw [hker_iff]; cases p with
  | zero =>
    rw [modulePrev_zero, Submodule.mem_bot]
    refine ⟨fun h ↦ WeylDualHom.ext (LinearMap.ext fun x ↦ ?_), fun h i ↦ by
      have h0 : φ.1 = 0 := h; by_cases hi : dShift P j i ≤ 0 <;> simp [hi, h0]⟩
    rw [pi_eq_sum_smul_single x, map_sum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]; have h1 := h i
    have h2 := (mem_dualFiltration_iff P j 0 φ.1).mp φ.2 i
    split_ifs at h1 h2 with hi
    · rw [Nat.zero_sub, prev_zero, Submodule.mem_bot] at h1; rw [h1, mul_zero]
    · rw [h2, mul_zero]
  | succ p' =>
    rw [modulePrev_succ, mem_dualFiltration_iff]; refine forall_congr' fun i ↦ ?_
    have h2 := (mem_dualFiltration_iff P j (p' + 1) φ.1).mp φ.2 i
    by_cases hi1 : dShift P j i ≤ p' + 1 <;> by_cases hi0 : dShift P j i ≤ p'
    · simp only [hi1, hi0, ↓reduceIte, ↓reduceDIte]
      rw [show p' + 1 - dShift P j i = (p' - dShift P j i) + 1 by omega, prev_succ]
    · simp only [hi1, hi0, ↓reduceIte, ↓reduceDIte]
      rw [show p' + 1 - dShift P j i = 0 by omega, prev_zero, Submodule.mem_bot]
    · omega
    · simp only [hi1, hi0, ↓reduceIte, ↓reduceDIte] at h2 ⊢; exact ⟨fun _ ↦ h2, fun _ ↦ trivial⟩

private lemma gradedDualPieceHom_surjective (j p : ℕ) :
    Function.Surjective (gradedDualPieceHom P j p) := by
  classical
  intro ⟨v, hv⟩
  have hlift (i : Fin (P.rank j)) : ∃ a : WeylAlgebra K σ,
      (if dShift P j i ≤ p then a ∈ bernsteinFiltration K σ (p - dShift P j i) else a = 0) ∧
      (∀ (hi : dShift P j i ≤ p) (ha : a ∈ bernsteinFiltration K σ (p - dShift P j i)),
        (associatedGradedBernsteinEquiv K σ).symm
          (symbol (bernsteinFiltration K σ) (p - dShift P j i) ⟨a, ha⟩) = v i) := by
    by_cases hi : dShift P j i ≤ p
    · have := shift_le_dualMaxShift P j i; have hvi := hv i
      rw [show (p : ℤ) - dualMaxShift P + P.shift j i = ((p - dShift P j i : ℕ) : ℤ) by
        dsimp [dShift] at *; omega, gradedZPiece_natCast] at hvi
      have hmem : associatedGradedBernsteinEquiv K σ (v i) ∈ LinearMap.range
          (DirectSum.lof K ℕ (GradedPiece (bernsteinFiltration K σ)) (p - dShift P j i)) := by
        rw [← map_homogeneousSubmodule_associatedGradedBernsteinEquiv]; exact ⟨v i, hvi, rfl⟩
      obtain ⟨u, hu⟩ := hmem; obtain ⟨a, rfl⟩ := principalSymbol_surjective _ _ u
      refine ⟨a.1, by simp [hi, a.2], fun _ _ ↦ (associatedGradedBernsteinEquiv K σ).injective ?_⟩
      rw [symbol_def, AlgEquiv.apply_symm_apply]; exact hu
    · exact ⟨0, by simp [hi], fun h' ↦ absurd h' hi⟩
  choose a ha_mem ha_sym using hlift; let φ₀ := (dualFreeEquiv P j).symm (fun i ↦ twist (a i))
  have hφ₀_single (i : Fin (P.rank j)) : φ₀.toLinearMap (Pi.single i 1) = a i := by
    simp [φ₀, Pi.single_apply]
  have hφ₀_mem : φ₀ ∈ dualFiltration P j p :=
    (mem_dualFiltration_iff P j p φ₀).mpr fun i ↦ by rw [hφ₀_single]; exact ha_mem i
  refine ⟨⟨φ₀, hφ₀_mem⟩, Subtype.ext <| funext fun i ↦ ?_⟩
  change dualGrCoord P ⟨φ₀, hφ₀_mem⟩ i = v i; by_cases hi : dShift P j i ≤ p
  · simp only [dualGrCoord, hi, ↓reduceDIte]
    rw [show symbol (bernsteinFiltration K σ) (p - dShift P j i)
        ⟨φ₀.toLinearMap (Pi.single i 1), dualFiltration_coord_mem P hφ₀_mem hi⟩ =
      symbol (bernsteinFiltration K σ) (p - dShift P j i) ⟨a i, by simpa [hi] using ha_mem i⟩
        from congrArg _ (Subtype.ext (hφ₀_single i))]
    exact ha_sym i hi _
  · have := shift_le_dualMaxShift P j i; have hvi := hv i
    rw [gradedZPiece_of_neg K (σ ⊕ σ) (by dsimp [dShift] at hi; omega),
      Submodule.mem_bot] at hvi; simp [dualGrCoord, hi, hvi]

private noncomputable def gradedDualPieceEquiv (j p : ℕ) :
    GradedModulePiece (dualFiltration P j) p ≃ₗ[K]
      gradedDualPiece P j ((p : ℤ) - dualMaxShift P) :=
  (Submodule.quotEquivOfEq _ _ (gradedDualPieceHom_ker P j p).symm).trans
    ((gradedDualPieceHom P j p).quotKerEquivOfSurjective (gradedDualPieceHom_surjective P j p))

private lemma gradedDualPieceEquiv_symbol (j p : ℕ) (φ : dualFiltration P j p)
    (i : Fin (P.rank j)) :
    (gradedDualPieceEquiv P j p (modulePrincipalSymbol (dualFiltration P j) p φ) :
      Fin (P.rank j) → MvPolynomial (σ ⊕ σ) K) i = dualGrCoord P φ i := rfl

private noncomputable abbrev gdDiff (j p : ℕ) :
    GradedModulePiece (dualFiltration P j) p →ₗ[K] GradedModulePiece (dualFiltration P (j + 1)) p :=
  gradedDiff (dualFiltration P) (dualProjDiff (toFiniteProjResolution P))
    (isFilteredLinearMap_dualProjDiff P) j p

private lemma gradedResDiff_pi_single_coord (j : ℕ) (k : Fin (P.rank (j + 1)))
    (i : Fin (P.rank j)) (hu : P.diff j (Pi.single k 1) ∈
      shiftedFreeFiltration K σ (P.shift j) (P.shift (j + 1) k)) :
    gradedResDiff P j (Pi.single k 1) i = if hi : P.shift j i ≤ P.shift (j + 1) k then
        (associatedGradedBernsteinEquiv K σ).symm
          (symbol (bernsteinFiltration K σ) (P.shift (j + 1) k - P.shift j i)
            ⟨P.diff j (Pi.single k 1) i,
              by simpa [hi] using mem_shiftedFreeFiltration_iff.mp hu i⟩) else 0 := by
  have hres : gradedResDiff P j (Pi.single k 1) =
      (gradedAssocShiftedFreeEquiv K σ (P.shift j)).symm
        ⟨moduleSymbol (shiftedFreeFiltration K σ (P.shift j)) (P.shift (j + 1) k)
          ⟨P.diff j (Pi.single k 1), hu⟩⟩ := by
    dsimp only [gradedResDiff]; rw [LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, gradedAssocShiftedFreeEquiv_pi_single,
      mapGradedAssocMod_moduleSymbol]
  rw [hres, gradedAssocShiftedFreeEquiv_symm_moduleSymbol]

private lemma gradedDualPieceEquiv_comm_diff (j p : ℕ)
    (x : GradedModulePiece (dualFiltration P j) p) :
    (gradedDualPieceEquiv P (j + 1) p (gdDiff P j p x) :
      Fin (P.rank (j + 1)) → MvPolynomial (σ ⊕ σ) K) =
      gradedDualDiff P j (gradedDualPieceEquiv P j p x).1 := by
  classical
  let B := bernsteinFiltration K σ
  obtain ⟨φ, rfl⟩ := modulePrincipalSymbol_surjective (dualFiltration P j) p x; funext k
  rw [gradedDiff_principalSymbol (dualFiltration P) _ (isFilteredLinearMap_dualProjDiff P) j p φ,
    gradedDualPieceEquiv_symbol, dualGrCoord, gradedDualDiff_apply]
  have hu := diff_pi_single_mem P j k; by_cases hk : dShift P (j + 1) k ≤ p
  · rw [dite_eq_left_of_eq_true (eq_true hk)]; dsimp only
    have hdeg_of (i : Fin (P.rank j)) (hij : P.shift j i ≤ P.shift (j + 1) k)
        (hi : dShift P j i ≤ p) :
        (P.shift (j + 1) k - P.shift j i) + (p - dShift P j i) = p - dShift P (j + 1) k := by
      have := shift_le_dualMaxShift P j i; have := shift_le_dualMaxShift P (j + 1) k
      dsimp [dShift] at hi hk ⊢; omega
    let g_term : Fin (P.rank j) → B (p - dShift P (j + 1) k) := fun i ↦
      if hc : P.shift j i ≤ P.shift (j + 1) k ∧ dShift P j i ≤ p then
        ⟨P.diff j (Pi.single k 1) i * φ.1.toLinearMap (Pi.single i 1), hdeg_of i hc.1 hc.2 ▸
          SetLike.mul_mem_graded (by simpa [hc.1] using mem_shiftedFreeFiltration_iff.mp hu i)
            (dualFiltration_coord_mem P φ.2 hc.2)⟩ else 0
    have hsum_val : (∑ i : Fin (P.rank j), g_term i : B (p - dShift P (j + 1) k)).1 =
        (WeylDualHom.precomp (P.diff j) φ.1).toLinearMap (Pi.single k 1) := by
      rw [Submodule.coe_sum]
      change ∑ i : Fin (P.rank j), (g_term i).1 = φ.1.toLinearMap (P.diff j (Pi.single k 1))
      conv_rhs => rw [pi_eq_sum_smul_single (P.diff j (Pi.single k 1)), map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_smul, smul_eq_mul]
      by_cases hij : P.shift j i ≤ P.shift (j + 1) k
      · by_cases hi : dShift P j i ≤ p
        · simp [g_term, hij, hi]
        · have hφ0 : φ.1.toLinearMap (Pi.single i 1) = 0 := by
            have := (mem_dualFiltration_iff P j p φ.1).mp φ.2 i; simpa [hi] using this
          simp [g_term, hij, hi, hφ0]
      · simp [g_term, hij, show P.diff j (Pi.single k 1) i = 0 by
          simpa [hij] using mem_shiftedFreeFiltration_iff.mp hu i]
    have hmem_pre : (WeylDualHom.precomp (P.diff j) φ.1).toLinearMap (Pi.single k 1) ∈
        B (p - dShift P (j + 1) k) :=
      hsum_val ▸ (∑ i : Fin (P.rank j), g_term i).2
    change (associatedGradedBernsteinEquiv K σ).symm (symbol B (p - dShift P (j + 1) k)
      ⟨(WeylDualHom.precomp (P.diff j) φ.1).toLinearMap (Pi.single k 1), hmem_pre⟩) = _
    rw [show (⟨(WeylDualHom.precomp (P.diff j) φ.1).toLinearMap (Pi.single k 1), hmem_pre⟩ :
        B (p - dShift P (j + 1) k)) = ∑ i : Fin (P.rank j), g_term i from
        Subtype.ext hsum_val.symm, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [gradedResDiff_pi_single_coord P j k i hu, gradedDualPieceEquiv_symbol, dualGrCoord]
    by_cases hij : P.shift j i ≤ P.shift (j + 1) k <;> [skip; simp [g_term, hij]]
    by_cases hi : dShift P j i ≤ p <;> [skip; simp [g_term, hij, hi]]
    simp only [g_term, hij, hi, and_self, ↓reduceDIte, ← map_mul]; congr 1
    have hui : P.diff j (Pi.single k 1) i ∈ B (P.shift (j + 1) k - P.shift j i) := by
      simpa [hij] using mem_shiftedFreeFiltration_iff.mp hu i
    rw [symbol_congr_bernstein' (hdeg_of i hij hi).symm ⟨_, _⟩
      ⟨_, SetLike.mul_mem_graded hui (dualFiltration_coord_mem P φ.2 hi)⟩ rfl,
      ← symbol_mul_symbol B ⟨_, hui⟩ ⟨_, dualFiltration_coord_mem P φ.2 hi⟩]
  · rw [dite_eq_right_of_eq_false (eq_false hk)]; symm; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [gradedResDiff_pi_single_coord P j k i hu, gradedDualPieceEquiv_symbol, dualGrCoord]
    by_cases hij : P.shift j i ≤ P.shift (j + 1) k <;> [skip; simp [hij]]
    have hi : ¬ dShift P j i ≤ p := by
      have := shift_le_dualMaxShift P j i; have := shift_le_dualMaxShift P (j + 1) k
      dsimp [dShift] at hk ⊢; omega
    simp [hij, hi]

private lemma gradedDualPieceEquiv_mem_ker {j p : ℕ} (x : LinearMap.ker (gdDiff P j p)) :
    (gradedDualPieceEquiv P j p x.1).1 ∈ LinearMap.ker (gradedDualDiff P j) := by
  rw [LinearMap.mem_ker, ← gradedDualPieceEquiv_comm_diff P j p x.1,
    LinearMap.mem_ker.mp x.2, map_zero]; rfl

private noncomputable def gradedDualKerMap (j p : ℕ) :
    LinearMap.ker (gdDiff P j p) →ₗ[K] LinearMap.ker (gradedDualDiff P j) where
  toFun x := ⟨(gradedDualPieceEquiv P j p x.1).1, gradedDualPieceEquiv_mem_ker P x⟩
  map_add' _ _ := Subtype.ext (by simp only [Submodule.coe_add, map_add])
  map_smul' _ _ := Subtype.ext (by simp only [SetLike.val_smul, map_smul]; rfl)

private noncomputable def gradedCochainH_hom (j p : ℕ) :
    LinearMap.ker (gdDiff P j p) →ₗ[K] gradedDualHPiece P j ((p : ℤ) - dualMaxShift P) where
  toFun x := ⟨(Submodule.Quotient.mk (gradedDualKerMap P j p x) : gradedDualH P j),
    (mem_gradedDualHPiece_iff P j _ _).mpr
      ⟨gradedDualKerMap P j p x, (gradedDualPieceEquiv P j p x.1).2, rfl⟩⟩
  map_add' _ _ := Subtype.ext (by dsimp only; rw [map_add, Submodule.Quotient.mk_add]; rfl)
  map_smul' r x := Subtype.ext <| by
    change Submodule.Quotient.mk (gradedDualKerMap P j p (r • x)) =
      r • (Submodule.Quotient.mk (gradedDualKerMap P j p x) : gradedDualH P j)
    rw [(gradedDualKerMap P j p).map_smul r x]
    have h2 := ((gradedDualCoboundary P j).comap
      (LinearMap.ker (gradedDualDiff P j)).subtype).mkQ.map_smul
      (MvPolynomial.C (σ := σ ⊕ σ) r) (gradedDualKerMap P j p x)
    simp only [MvPolynomial.C_eq_algebraMap, algebraMap_smul] at h2
    exact h2

private theorem gradedCochainH_hom_ker (j p : ℕ) :
    LinearMap.ker (gradedCochainH_hom P j p) =
      (gradedCoboundary (dualFiltration P) (dualProjDiff (toFiniteProjResolution P))
        (isFilteredLinearMap_dualProjDiff P) j p).comap (LinearMap.ker (gdDiff P j p)).subtype := by
  ext x; rw [LinearMap.mem_ker, Subtype.ext_iff, ZeroMemClass.coe_zero, Submodule.mem_comap,
    Submodule.subtype_apply]
  change (Submodule.Quotient.mk (gradedDualKerMap P j p x) : gradedDualH P j) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply]
  cases j with
  | zero =>
    change (gradedDualPieceEquiv P 0 p x.1).1 ∈ (⊥ : Submodule _ _) ↔ x.1 ∈ (⊥ : Submodule _ _)
    simp only [Submodule.mem_bot]
    exact ⟨fun h ↦ (gradedDualPieceEquiv P 0 p).injective
      ((Subtype.ext h).trans (map_zero _).symm), fun h ↦ by simp [h]⟩
  | succ j' =>
    change (gradedDualPieceEquiv P (j' + 1) p x.1).1 ∈ LinearMap.range (gradedDualDiff P j') ↔
      x.1 ∈ LinearMap.range (gdDiff P j' p)
    simp only [LinearMap.mem_range]; refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨w, hw⟩ ↦
      ⟨(gradedDualPieceEquiv P j' p w).1, by rw [← gradedDualPieceEquiv_comm_diff, hw]⟩⟩
    refine ⟨(gradedDualPieceEquiv P j' p).symm
      (DirectSum.decompose (gradedDualPiece P j') w ((p : ℤ) - dualMaxShift P)), ?_⟩
    apply (gradedDualPieceEquiv P (j' + 1) p).injective; apply Subtype.ext
    rw [gradedDualPieceEquiv_comm_diff, LinearEquiv.apply_symm_apply]
    have hmap := DirectSum.map_decompose_shift (gradedDualPiece P j') (gradedDualPiece P (j' + 1))
      (gradedDualDiff P j').toAddMonoidHom id Function.injective_id
      (fun a _ hx ↦ gradedDualDiff_mem_gradedDualPiece P j' a hx) ((p : ℤ) - dualMaxShift P) w
    simp only [LinearMap.toAddMonoidHom_coe, id_eq] at hmap
    rw [hmap, hw, DirectSum.decompose_of_mem_same (gradedDualPiece P (j' + 1))
      (gradedDualPieceEquiv P (j' + 1) p x.1).2]

/-- `K`-linear isomorphism identifying the `(j, p)`-graded cohomology of `dualFiltration` with
the degree `(p : ℤ) - dualMaxShift P` piece of `gradedDualH P j`. -/
noncomputable def gradedCochainHDualFiltrationEquiv (j p : ℕ) :
    gradedCochainH (dualFiltration P) (dualProjDiff (toFiniteProjResolution P))
      (isFilteredLinearMap_dualProjDiff P) j p ≃ₗ[K]
      gradedDualHPiece P j ((p : ℤ) - dualMaxShift P) :=
  (Submodule.quotEquivOfEq _ _ (gradedCochainH_hom_ker P j p).symm).trans
    ((gradedCochainH_hom P j p).quotKerEquivOfSurjective fun ⟨ξ, hξ⟩ ↦ by
      obtain ⟨z, hz, rfl⟩ := (mem_gradedDualHPiece_iff P j ((p : ℤ) - dualMaxShift P) ξ).mp hξ
      let x := (gradedDualPieceEquiv P j p).symm ⟨z.1, hz⟩
      have hx : x ∈ LinearMap.ker (gdDiff P j p) := by
        rw [LinearMap.mem_ker]; apply (gradedDualPieceEquiv P (j + 1) p).injective; rw [map_zero]
        apply Subtype.ext; rw [gradedDualPieceEquiv_comm_diff, LinearEquiv.apply_symm_apply]
        exact LinearMap.mem_ker.mp z.2
      have hval : (gradedDualKerMap P j p ⟨x, hx⟩).1 = z.1 := by
        change (gradedDualPieceEquiv P j p ((gradedDualPieceEquiv P j p).symm ⟨z.1, hz⟩)).1 = z.1
        rw [LinearEquiv.apply_symm_apply]
      exact ⟨⟨x, hx⟩, Subtype.ext (congrArg (fun u : LinearMap.ker (gradedDualDiff P j) ↦
        (Submodule.Quotient.mk u : gradedDualH P j)) (Subtype.ext hval))⟩)

end GradedDualComplex

end PaperLib.WeylAlgebra
