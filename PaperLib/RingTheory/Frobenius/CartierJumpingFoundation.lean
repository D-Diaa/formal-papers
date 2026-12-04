module

public import PaperLib.RingTheory.Frobenius.CartierJumpingFoundation.DiagonalThreshold
public import PaperLib.RingTheory.Frobenius.CartierJumpingFoundation.GaugeBounded
public import PaperLib.RingTheory.Frobenius.TestIdealScheme

import Mathlib.Algebra.Field.ZMod

/-!
# Scheme-Level Discreteness, Rationality, and Mod-$p$ Threshold Limits

This module builds on the gauge-bounded Cartier theory in
`PaperLib.RingTheory.Frobenius.CartierJumpingFoundation.GaugeBounded` and the explicit diagonal
and deformed hypersurface computations in
`PaperLib.RingTheory.Frobenius.CartierJumpingFoundation.DiagonalThreshold` to establish:

1. **Rationality of $F$-pure thresholds on essentially finite-type regular $F$-finite rings**:
   for every faithful proper ideal $I$ in a finite-type $k$-algebra $R$ with flat and finite
   Frobenius over an $F$-finite field $k$ of prime characteristic $p$
   (`Ideal.fPureThreshold_rat_of_finiteType`), or in any localization $S$ of $R$
   (`IsLocalization.fPureThreshold_rat_of_finiteType`), the $F$-pure threshold
   `fPureThreshold p` is a positive rational number.
2. **Scheme-level discreteness and rationality of $F$-jumping numbers**: for any quasi-compact
   scheme $Y$ that is locally isomorphic to localizations of finite-type regular $F$-finite
   algebras over $F$-finite fields of characteristic $p$
   (`AlgebraicGeometry.Scheme.IsEssentiallyFiniteTypeFFiniteRegularOfChar`), the global
   $F$-jumping numbers of every ideal sheaf `I : Y.IdealSheafData` are positive rational numbers
   with only finitely many lying in $(-\infty, B]$ for every $B \in \mathbb{R}$
   (`AlgebraicGeometry.Scheme.fJumpingNumbers_discrete_and_rat_of_essFiniteType`), and the global
   $F$-pure threshold of any faithful proper ideal sheaf is a positive rational number
   (`AlgebraicGeometry.Scheme.fPureThreshold_rat_of_essFiniteType`), together with non-vacuity
   witnesses (`AlgebraicGeometry.Scheme.spec_of_isFFiniteRegularOfChar_isEssentiallyFiniteType`,
   `AlgebraicGeometry.Scheme.spec_zmod_isEssentiallyFiniteTypeFFiniteRegularOfChar`).
3. **Characteristic-zero / mod-$p$ asymptotic comparison for explicit plane singularities**:
   upper bounds, sharp equality characterizations at $p \equiv 1$, strict separation, and
   $\lim_{p \to \infty}$ convergence to the log canonical threshold for the cusp $x^2 + y^3$,
   the diagonal curves $x^a + y^b$, and the deformed curve $x^5 + x^3 y^2 + y^4$.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `Ideal.fPureThreshold_rat_of_finiteType`, `IsLocalization.fPureThreshold_rat_of_finiteType`
- `AlgebraicGeometry.Scheme.IsEssentiallyFiniteTypeFFiniteRegularOfChar`,
  `AlgebraicGeometry.Scheme.isEssentiallyFiniteTypeFFiniteRegularOfChar_def`,
  `AlgebraicGeometry.Scheme.isEssentiallyFiniteTypeFFiniteRegularOfChar_iff`,
  `AlgebraicGeometry.Scheme.IsEssentiallyFiniteTypeFFiniteRegularOfChar.isFFiniteRegularOfChar`,
  `AlgebraicGeometry.Scheme.fJumpingNumbers_discrete_and_rat_of_essFiniteType`,
  `AlgebraicGeometry.Scheme.fPureThreshold_rat_of_essFiniteType`,
  `AlgebraicGeometry.Scheme.spec_of_isFFiniteRegularOfChar_isEssentiallyFiniteType`,
  `AlgebraicGeometry.Scheme.spec_zmod_isEssentiallyFiniteTypeFFiniteRegularOfChar`
- `MvPolynomial.fPureThreshold_cusp_le`, `MvPolynomial.fPureThreshold_cusp_eq_five_sixths_iff`,
  `MvPolynomial.fPureThreshold_cusp_tendsto`,
  `MvPolynomial.fPureThreshold_diagonal_le`, `MvPolynomial.fPureThreshold_diagonal_eq_lct_iff`,
  `MvPolynomial.fPureThreshold_diagonal_tendsto`,
  `MvPolynomial.fPureThreshold_deformed_four_five_le`,
  `MvPolynomial.fPureThreshold_deformed_four_five_eq_lct_iff`,
  `MvPolynomial.fPureThreshold_five_four_lt_deformed_lt_lct`,
  `MvPolynomial.fPureThreshold_deformed_four_five_tendsto`
-/

public section

namespace PaperLib

universe u

/-! ### 1. Rationality of $F$-pure thresholds on essentially finite-type regular $F$-finite rings -/

namespace Ideal

open _root_.Ideal

/-- **Rationality of $F$-pure thresholds for finite-type regular $F$-finite $k$-algebras**:
for any faithful proper ideal `I` in a finite-type $k$-algebra `R` with flat and finite Frobenius
over an $F$-finite field `k` of prime characteristic `p`, `I.fPureThreshold p` is a positive
rational number. -/
theorem fPureThreshold_rat_of_finiteType (k : Type*) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (hk : (frobenius k p).Finite) {R : Type*} [CommRing R] [Algebra k R]
    [Algebra.FiniteType k R] [CharP R p] (hflat : (frobenius R p).Flat)
    (hfin : (frobenius R p).Finite) {I : Ideal R}
    (hann : (I : Submodule R R).annihilator = ⊥) (hI_ne : I ≠ ⊤) :
    ∃ q : ℚ, 0 < q ∧ (q : ℝ) = I.fPureThreshold p := by
  have _ : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  exact Algebra.FiniteType.fJumpingNumbers_rat k p hk hflat hfin I _
    (Ideal.fPureThreshold_mem_fJumpingNumbers p hflat hfin hann hI_ne)

end Ideal

namespace IsLocalization

/-- **Rationality of $F$-pure thresholds for essentially finite-type regular $F$-finite rings**:
for any localization `S` of a finite-type $k$-algebra `R` with flat and finite Frobenius over an
$F$-finite field `k` of prime characteristic `p`, and any faithful proper ideal `J : Ideal S`,
`J.fPureThreshold p` is a positive rational number. -/
theorem fPureThreshold_rat_of_finiteType (k : Type*) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (hk : (frobenius k p).Finite) {R : Type*} [CommRing R] [Algebra k R]
    [Algebra.FiniteType k R] [CharP R p] (hflat : (frobenius R p).Flat)
    (hfin : (frobenius R p).Finite) (W : Submonoid R) {S : Type*} [CommRing S] [Algebra R S]
    [IsLocalization W S] [CharP S p] (hflat_S : (frobenius S p).Flat)
    (hfin_S : (frobenius S p).Finite) {J : Ideal S}
    (hann : (J : Submodule S S).annihilator = ⊥) (hJ_ne : J ≠ ⊤) :
    ∃ q : ℚ, 0 < q ∧ (q : ℝ) = J.fPureThreshold p := by
  have _ : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  have _ : IsNoetherianRing S := IsLocalization.isNoetherianRing W S ‹_›
  exact IsLocalization.fJumpingNumbers_rat_of_finiteType k p hk hflat hfin W S J _
    (Ideal.fPureThreshold_mem_fJumpingNumbers p hflat_S hfin_S hann hJ_ne)

end IsLocalization

/-! ### 2. Scheme-level discreteness and rationality -/

namespace AlgebraicGeometry.Scheme

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

/-- Predicate expressing that a scheme `Y` is regular and $F$-finite of prime characteristic `p`
and admits an affine open cover whose section rings are ring-isomorphic to localizations of
finite-type regular $F$-finite algebras over $F$-finite fields of characteristic `p`. -/
def IsEssentiallyFiniteTypeFFiniteRegularOfChar (p : ℕ) (Y : Scheme.{u}) : Prop :=
  Y.IsFFiniteRegularOfChar p ∧
    ∃ (_ : Fact p.Prime), ∀ y : Y, ∃ U : Y.affineOpens, y ∈ U.1 ∧
      ∃ (k : Type u) (_ : Field k) (_ : CharP k p) (_ : (_root_.frobenius k p).Finite)
        (A : Type u) (_ : CommRing A) (_ : Algebra k A) (_ : Algebra.FiniteType k A)
        (_ : CharP A p) (_ : (_root_.frobenius A p).Flat) (_ : (_root_.frobenius A p).Finite)
        (W : Submonoid A) (S : Type u) (_ : CommRing S) (_ : Algebra A S)
        (_ : IsLocalization W S),
        Nonempty (S ≃+* Γ(Y, U.1))

/-- Definitional unfolding of
`PaperLib.AlgebraicGeometry.Scheme.IsEssentiallyFiniteTypeFFiniteRegularOfChar`. -/
theorem isEssentiallyFiniteTypeFFiniteRegularOfChar_def (p : ℕ) (Y : Scheme.{u}) :
    IsEssentiallyFiniteTypeFFiniteRegularOfChar p Y =
      (Y.IsFFiniteRegularOfChar p ∧
        ∃ (_ : Fact p.Prime), ∀ y : Y, ∃ U : Y.affineOpens, y ∈ U.1 ∧
          ∃ (k : Type u) (_ : Field k) (_ : CharP k p) (_ : (_root_.frobenius k p).Finite)
            (A : Type u) (_ : CommRing A) (_ : Algebra k A) (_ : Algebra.FiniteType k A)
            (_ : CharP A p) (_ : (_root_.frobenius A p).Flat) (_ : (_root_.frobenius A p).Finite)
            (W : Submonoid A) (S : Type u) (_ : CommRing S) (_ : Algebra A S)
            (_ : IsLocalization W S),
            Nonempty (S ≃+* Γ(Y, U.1))) := by
  rfl

/-- Equivalence characterization for
`PaperLib.AlgebraicGeometry.Scheme.IsEssentiallyFiniteTypeFFiniteRegularOfChar`. -/
theorem isEssentiallyFiniteTypeFFiniteRegularOfChar_iff (p : ℕ) (Y : Scheme.{u}) :
    IsEssentiallyFiniteTypeFFiniteRegularOfChar p Y ↔
      Y.IsFFiniteRegularOfChar p ∧
        ∃ (_ : Fact p.Prime), ∀ y : Y, ∃ U : Y.affineOpens, y ∈ U.1 ∧
          ∃ (k : Type u) (_ : Field k) (_ : CharP k p) (_ : (_root_.frobenius k p).Finite)
            (A : Type u) (_ : CommRing A) (_ : Algebra k A) (_ : Algebra.FiniteType k A)
            (_ : CharP A p) (_ : (_root_.frobenius A p).Flat) (_ : (_root_.frobenius A p).Finite)
            (W : Submonoid A) (S : Type u) (_ : CommRing S) (_ : Algebra A S)
            (_ : IsLocalization W S),
            Nonempty (S ≃+* Γ(Y, U.1)) := by
  rfl

/-- Extracting `IsFFiniteRegularOfChar` from `IsEssentiallyFiniteTypeFFiniteRegularOfChar`. -/
theorem IsEssentiallyFiniteTypeFFiniteRegularOfChar.isFFiniteRegularOfChar {p : ℕ}
    {Y : Scheme.{u}} (hY : IsEssentiallyFiniteTypeFFiniteRegularOfChar p Y) :
    Y.IsFFiniteRegularOfChar p :=
  hY.1

private lemma fJumpingNumbers_ringEquiv_chart {p : ℕ} [Fact p.Prime] {Y : Scheme.{u}}
    (U : Y.affineOpens) (I : Y.IdealSheafData)
    {k : Type u} [Field k] [CharP k p] (hk : (_root_.frobenius k p).Finite)
    {A : Type u} [CommRing A] [Algebra k A] [Algebra.FiniteType k A] [CharP A p]
    (hflat : (_root_.frobenius A p).Flat) (hfin : (_root_.frobenius A p).Finite)
    (W : Submonoid A) {S : Type u} [CommRing S] [Algebra A S] [IsLocalization W S]
    (e : S ≃+* Γ(Y, U.1)) :
    (∀ c ∈ (I.ideal U).fJumpingNumbers p, ∃ q : ℚ, 0 < q ∧ (q : ℝ) = c) ∧
      (∀ B : ℝ, ((I.ideal U).fJumpingNumbers p ∩ Set.Iic B).Finite) := by
  let J : Ideal S := (I.ideal U).map e.symm.toRingHom
  have hmap : J.map e.toRingHom = I.ideal U := by
    dsimp [J]
    rw [Ideal.map_map]
    have hcomp : (e : S →+* Γ(Y, U.1)).comp (e.symm : Γ(Y, U.1) →+* S) = RingHom.id _ := by
      ext x
      simp
    rw [hcomp, Ideal.map_id]
  have heq : (I.ideal U).fJumpingNumbers p = J.fJumpingNumbers p := by
    rw [← hmap, Ideal.fJumpingNumbers_ringEquiv e p J]
  rw [heq]
  exact ⟨IsLocalization.fJumpingNumbers_rat_of_finiteType k p hk hflat hfin W S J,
    IsLocalization.fJumpingNumbers_locallyFinite_of_finiteType k p hk hflat hfin W S J⟩

/-- **Scheme-level discreteness and rationality of $F$-jumping numbers**: on any quasi-compact
scheme `Y` satisfying `Y.IsEssentiallyFiniteTypeFFiniteRegularOfChar p`, for every ideal sheaf
`I : Y.IdealSheafData`, every $F$-jumping number of `I` is a positive rational number and only
finitely many $F$-jumping numbers lie in `(-∞, B]` for every `B : ℝ`. -/
theorem fJumpingNumbers_discrete_and_rat_of_essFiniteType {p : ℕ} {Y : Scheme.{u}}
    [CompactSpace Y] (hY : IsEssentiallyFiniteTypeFFiniteRegularOfChar p Y)
    (I : Y.IdealSheafData) :
    (∀ c ∈ Y.fJumpingNumbers p I, ∃ q : ℚ, 0 < q ∧ (q : ℝ) = c) ∧
      (∀ B : ℝ, (Y.fJumpingNumbers p I ∩ Set.Iic B).Finite) := by
  classical
  obtain ⟨hreg, hp, hloc⟩ := hY
  choose U hyU hchart using hloc
  have hcov_all : Set.univ ⊆ ⋃ y : Y, (U y).1.1 := fun y _ ↦
    Set.mem_iUnion.mpr ⟨y, hyU y⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun y : Y ↦ ((U y).1 : Set Y))
    (fun y ↦ (U y).1.2) hcov_all
  have hcov : ⨆ y : s, (U y.1).1 = ⊤ := by
    rw [← TopologicalSpace.Opens.coe_inj, TopologicalSpace.Opens.coe_iSup,
      TopologicalSpace.Opens.coe_top, Set.eq_univ_iff_forall]
    intro x
    obtain ⟨y, hys, hxy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact Set.mem_iUnion.mpr ⟨⟨y, hys⟩, hxy⟩
  have hunion : Y.fJumpingNumbers p I = ⋃ y : s, (I.ideal (U y.1)).fJumpingNumbers p :=
    Y.fJumpingNumbers_eq_iUnion_of_iSup_eq_top hreg (fun y : s ↦ U y.1) hcov I
  have hchart_props : ∀ y : s,
      (∀ c ∈ (I.ideal (U y.1)).fJumpingNumbers p, ∃ q : ℚ, 0 < q ∧ (q : ℝ) = c) ∧
        (∀ B : ℝ, ((I.ideal (U y.1)).fJumpingNumbers p ∩ Set.Iic B).Finite) := fun y ↦ by
    obtain ⟨k, _, _, hk, A, _, _, _, _, hflat, hfin, W, S, _, _, _, ⟨e⟩⟩ := hchart y.1
    exact fJumpingNumbers_ringEquiv_chart (U y.1) I hk hflat hfin W e
  refine ⟨fun c hc ↦ ?_, fun B ↦ ?_⟩
  · rw [hunion, Set.mem_iUnion] at hc
    obtain ⟨y, hcy⟩ := hc
    exact (hchart_props y).1 c hcy
  · rw [hunion, Set.iUnion_inter]
    exact Set.finite_iUnion fun y ↦ (hchart_props y).2 B

/-- **Scheme-level rationality of $F$-pure thresholds**: on any quasi-compact scheme `Y` satisfying
`IsEssentiallyFiniteTypeFFiniteRegularOfChar p Y`, if `I : Y.IdealSheafData` is a proper ideal
sheaf whose affine chart ideals have zero annihilator, then `Y.fPureThreshold p I` is a positive
rational number. -/
theorem fPureThreshold_rat_of_essFiniteType {p : ℕ} {Y : Scheme.{u}} [CompactSpace Y]
    (hY : IsEssentiallyFiniteTypeFFiniteRegularOfChar p Y) {I : Y.IdealSheafData}
    (hI_ne : I ≠ ⊤)
    (hann : ∀ U : Y.affineOpens,
      ((I.ideal U : Submodule Γ(Y, U.1) Γ(Y, U.1)).annihilator = ⊥)) :
    ∃ q : ℚ, 0 < q ∧ (q : ℝ) = Y.fPureThreshold p I := by
  classical
  obtain ⟨hrat, hfin⟩ := fJumpingNumbers_discrete_and_rat_of_essFiniteType hY I
  obtain ⟨⟨hp, hYU⟩, _, hloc⟩ := hY
  choose U hyU _ using hloc
  have hcov_all : Set.univ ⊆ ⋃ y : Y, (U y).1.1 := fun y _ ↦
    Set.mem_iUnion.mpr ⟨y, hyU y⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun y : Y ↦ ((U y).1 : Set Y))
    (fun y ↦ (U y).1.2) hcov_all
  have hcov : ⨆ y : s, (U y.1).1 = ⊤ := by
    rw [← TopologicalSpace.Opens.coe_inj, TopologicalSpace.Opens.coe_iSup,
      TopologicalSpace.Opens.coe_top, Set.eq_univ_iff_forall]
    intro x
    obtain ⟨y, hys, hxy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact Set.mem_iUnion.mpr ⟨⟨y, hys⟩, hxy⟩
  have hex_ne : ∃ y : s, I.ideal (U y.1) ≠ ⊤ := by
    by_contra hall
    push Not at hall
    exact hI_ne (IdealSheafData.ext_of_iSup_eq_top (fun y : s ↦ U y.1) hcov hall)
  obtain ⟨y₀, hy₀_ne⟩ := hex_ne
  have hy₀_nonempty : ((U y₀.1).1 : Set Y).Nonempty := ⟨y₀.1, hyU y₀.1⟩
  obtain ⟨_, _, hflat₀, hfin₀⟩ := hYU (U y₀.1) hy₀_nonempty
  set b : ℝ := (I.ideal (U y₀.1)).fPureThreshold p
  have hb_mem : b ∈ Y.fJumpingNumbers p I := by
    rw [Y.fJumpingNumbers_eq_iUnion_of_iSup_eq_top ⟨hp, hYU⟩ (fun y : s ↦ U y.1) hcov I]
    exact Set.mem_iUnion.mpr
      ⟨y₀, Ideal.fPureThreshold_mem_fJumpingNumbers p hflat₀ hfin₀ (hann (U y₀.1)) hy₀_ne⟩
  let T : Set ℝ := Y.fJumpingNumbers p I ∩ Set.Iic b
  have hT_fin : T.Finite := hfin b
  have hT_ne : hT_fin.toFinset.Nonempty := ⟨b, hT_fin.mem_toFinset.mpr ⟨hb_mem, le_rfl⟩⟩
  let m : ℝ := hT_fin.toFinset.min' hT_ne
  have hm_mem : m ∈ Y.fJumpingNumbers p I :=
    (hT_fin.mem_toFinset.mp (Finset.min'_mem hT_fin.toFinset hT_ne)).1
  have hm_le : ∀ x ∈ Y.fJumpingNumbers p I, m ≤ x := fun x hx ↦ by
    by_cases hxb : x ≤ b
    · exact Finset.min'_le hT_fin.toFinset x (hT_fin.mem_toFinset.mpr ⟨hx, hxb⟩)
    · have hm_le_b : m ≤ b :=
        (hT_fin.mem_toFinset.mp (Finset.min'_mem hT_fin.toFinset hT_ne)).2
      linarith
  have hm_eq : Y.fPureThreshold p I = m := by
    rw [fPureThreshold_def]
    exact le_antisymm (csInf_le ⟨0, fun x hx ↦ ((Y.mem_fJumpingNumbers_iff p I x).mp hx).1.le⟩
      hm_mem) (le_csInf ⟨m, hm_mem⟩ hm_le)
  rw [hm_eq]
  exact hrat m hm_mem

/-- **Affine finite-type witness**: if `A` is a finite-type regular $F$-finite algebra over an
$F$-finite field `k` of prime characteristic `p` and `Spec (.of A)` satisfies
`IsFFiniteRegularOfChar p`, then `Spec (.of A)` satisfies
`IsEssentiallyFiniteTypeFFiniteRegularOfChar p`. -/
theorem spec_of_isFFiniteRegularOfChar_isEssentiallyFiniteType (k : Type u) [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] (hk : (_root_.frobenius k p).Finite) (A : Type u) [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] [CharP A p] (hflat : (_root_.frobenius A p).Flat)
    (hfin : (_root_.frobenius A p).Finite)
    (hreg : (Spec (.of A)).IsFFiniteRegularOfChar p) :
    IsEssentiallyFiniteTypeFFiniteRegularOfChar p (Spec (.of A)) := by
  refine ⟨hreg, ‹_›, fun y ↦ ⟨⟨⊤, isAffineOpen_top (Spec (.of A))⟩, trivial, ?_⟩⟩
  have hloc : IsLocalization (⊥ : Submonoid A) A :=
    { map_units := fun x ↦ by
        have hx : (x : A) = 1 := Submonoid.mem_bot.mp x.2
        rw [hx, map_one]
        exact isUnit_one
      surj := fun x ↦ ⟨(x, 1), by simp⟩
      exists_of_eq := fun h ↦ ⟨1, by simpa using h⟩ }
  exact ⟨k, ‹_›, ‹_›, hk, A, ‹_›, ‹_›, ‹_›, ‹_›, hflat, hfin, ⊥, A, ‹_›, Algebra.id A, hloc,
    ⟨(Scheme.ΓSpecIso (.of A)).symm.commRingCatIsoToRingEquiv⟩⟩

/-- **Unconditional non-vacuity witness**: for every prime `p`, the affine point scheme
`Spec (.of (ZMod p))` satisfies `IsEssentiallyFiniteTypeFFiniteRegularOfChar p`. -/
theorem spec_zmod_isEssentiallyFiniteTypeFFiniteRegularOfChar (p : ℕ) [hp : Fact p.Prime] :
    IsEssentiallyFiniteTypeFFiniteRegularOfChar p (Spec (.of (ZMod p))) := by
  have _ : ExpChar (ZMod p) p := .prime hp.out
  have hbij : Function.Bijective (_root_.frobenius (ZMod p) p) := by
    have hinj : Function.Injective (_root_.frobenius (ZMod p) p) :=
      (_root_.frobenius (ZMod p) p).injective
    exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  have hflat : (_root_.frobenius (ZMod p) p).Flat := by
    let _ : Algebra (ZMod p) (ZMod p) := (_root_.frobenius (ZMod p) p).toAlgebra
    exact RingHom.Flat.of_bijective hbij
  have hfin : (_root_.frobenius (ZMod p) p).Finite :=
    RingHom.Finite.of_surjective (_root_.frobenius (ZMod p) p) hbij.2
  exact spec_of_isFFiniteRegularOfChar_isEssentiallyFiniteType (ZMod p) p hfin (ZMod p)
    hflat hfin (spec_zmod_isFFiniteRegularOfChar p)

end AlgebraicGeometry.Scheme

/-! ### 3. Characteristic-zero / mod-$p$ asymptotic comparison theorems -/

namespace MvPolynomial

open _root_.MvPolynomial

/-- **Upper bound for the cusp $F$-pure threshold**: for every prime `p ≥ 5`, the $F$-pure
threshold of `x^2 + y^3` in `(ZMod p)[x, y]` is at most its log canonical threshold `5 / 6`. -/
theorem fPureThreshold_cusp_le (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    (Ideal.span {(X 0 ^ 2 + X 1 ^ 3 : MvPolynomial (Fin 2) (ZMod p))}).fPureThreshold p ≤
      5 / 6 := by
  rw [fPureThreshold_cusp p hp5]
  split_ifs
  · exact le_rfl
  · have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
    have hpos : (0 : ℝ) < 1 / (6 * (p : ℝ)) := by positivity
    linarith

/-- **Equality characterization for the cusp $F$-pure threshold**: for every prime `p ≥ 5`,
`fpt_p(x^2 + y^3) = 5 / 6` if and only if `p ≡ 1 (mod 6)`. -/
theorem fPureThreshold_cusp_eq_five_sixths_iff (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    (Ideal.span {(X 0 ^ 2 + X 1 ^ 3 : MvPolynomial (Fin 2) (ZMod p))}).fPureThreshold p = 5 / 6 ↔
      p % 6 = 1 := by
  rw [fPureThreshold_cusp p hp5]
  split_ifs with h1
  · simp [h1]
  · refine ⟨fun heq ↦ False.elim ?_, fun h ↦ (h1 h).elim⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
    have hpos : (0 : ℝ) < 1 / (6 * (p : ℝ)) := by positivity
    linarith

/-- **Mod-$p$ convergence for the cusp $x^2 + y^3$**: as the prime `p → ∞`, the $F$-pure
threshold of `x^2 + y^3` in `(ZMod p)[x, y]` converges to its log canonical threshold `5 / 6`. -/
theorem fPureThreshold_cusp_tendsto :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N < p →
      |(Ideal.span {(X 0 ^ 2 + X 1 ^ 3 : MvPolynomial (Fin 2) (ZMod p))}).fPureThreshold p -
        5 / 6| < ε := by
  intro ε hε
  refine ⟨max 5 ⌈1 / (6 * ε)⌉₊, fun p hp hNp ↦ ?_⟩
  have hp5 : 5 ≤ p := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hNp)
  rw [fPureThreshold_cusp p hp5]
  split_ifs
  · simpa only [sub_self, abs_zero] using hε
  · have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
    have hceil_lt : (⌈1 / (6 * ε)⌉₊ : ℝ) < (p : ℝ) := by
      exact_mod_cast lt_of_le_of_lt (le_max_right _ _) hNp
    have hlt_p : 1 / (6 * ε) < (p : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) hceil_lt
    have hsub : (5 : ℝ) / 6 - 1 / (6 * (p : ℝ)) - 5 / 6 = -(1 / (6 * (p : ℝ))) := by ring
    rw [hsub, abs_neg, abs_of_pos (by positivity)]
    have hmul : 1 < 6 * (p : ℝ) * ε := by
      have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 6 * ε)).mp hlt_p
      linarith
    exact (div_lt_iff₀ (by positivity : (0 : ℝ) < 6 * (p : ℝ))).mpr (by linarith)

/-- **Upper bound for diagonal hypersurface $F$-pure thresholds**: for `2 ≤ a`, `2 ≤ b` with
`a + b < a * b` and any prime `p` satisfying `p % (a * b) = 1 ∨ p % (a * b) = a * b - 1`,
`fpt_p(x^a + y^b) ≤ (a + b) / (a * b)`. -/
theorem fPureThreshold_diagonal_le {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a + b < a * b)
    (p : ℕ) [hp : Fact p.Prime] (hp_mod : p % (a * b) = 1 ∨ p % (a * b) = a * b - 1) :
    (Ideal.span {(X 0 ^ a + X 1 ^ b : MvPolynomial (Fin 2) (ZMod p))}).fPureThreshold p ≤
      ((a : ℝ) + (b : ℝ)) / ((a : ℝ) * (b : ℝ)) := by
  rcases hp_mod with h1 | hpred
  · rw [fPureThreshold_diagonal_of_mod_eq_one ha hb hab p h1]
  · rw [fPureThreshold_diagonal_of_mod_eq_pred ha hb hab p hpred]
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
    have hab_r : (a : ℝ) + (b : ℝ) < (a : ℝ) * (b : ℝ) := by exact_mod_cast hab
    have hdiff : ((a : ℝ) + (b : ℝ)) / ((a : ℝ) * (b : ℝ)) -
        (((a : ℝ) + (b : ℝ)) * (p : ℝ) - ((a : ℝ) * (b : ℝ) - (a : ℝ) - (b : ℝ))) /
          ((a : ℝ) * (b : ℝ) * (p : ℝ)) =
        ((a : ℝ) * (b : ℝ) - (a : ℝ) - (b : ℝ)) / ((a : ℝ) * (b : ℝ) * (p : ℝ)) := by
      field_simp
      ring
    have hpos : (0 : ℝ) <
        ((a : ℝ) * (b : ℝ) - (a : ℝ) - (b : ℝ)) / ((a : ℝ) * (b : ℝ) * (p : ℝ)) :=
      div_pos (by linarith) (by positivity)
    linarith

/-- **Equality characterization for diagonal hypersurface $F$-pure thresholds**: for `2 ≤ a`,
`2 ≤ b` with `a + b < a * b` and any prime `p` satisfying
`p % (a * b) = 1 ∨ p % (a * b) = a * b - 1`, `fpt_p(x^a + y^b) = (a + b) / (a * b)` if and only if
`p ≡ 1 (mod a * b)`. -/
theorem fPureThreshold_diagonal_eq_lct_iff {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hab : a + b < a * b) (p : ℕ) [hp : Fact p.Prime]
    (hp_mod : p % (a * b) = 1 ∨ p % (a * b) = a * b - 1) :
    (Ideal.span {(X 0 ^ a + X 1 ^ b : MvPolynomial (Fin 2) (ZMod p))}).fPureThreshold p =
      ((a : ℝ) + (b : ℝ)) / ((a : ℝ) * (b : ℝ)) ↔ p % (a * b) = 1 := by
  rcases hp_mod with h1 | hpred
  · simp [fPureThreshold_diagonal_of_mod_eq_one ha hb hab p h1, h1]
  · have hne1 : p % (a * b) ≠ 1 := by
      have hab4 : 4 ≤ a * b := by nlinarith
      omega
    rw [fPureThreshold_diagonal_of_mod_eq_pred ha hb hab p hpred]
    refine ⟨fun heq ↦ False.elim ?_, fun h ↦ (hne1 h).elim⟩
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
    have hab_r : (a : ℝ) + (b : ℝ) < (a : ℝ) * (b : ℝ) := by exact_mod_cast hab
    have hdiff : ((a : ℝ) + (b : ℝ)) / ((a : ℝ) * (b : ℝ)) -
        (((a : ℝ) + (b : ℝ)) * (p : ℝ) - ((a : ℝ) * (b : ℝ) - (a : ℝ) - (b : ℝ))) /
          ((a : ℝ) * (b : ℝ) * (p : ℝ)) =
        ((a : ℝ) * (b : ℝ) - (a : ℝ) - (b : ℝ)) / ((a : ℝ) * (b : ℝ) * (p : ℝ)) := by
      field_simp
      ring
    have hpos : (0 : ℝ) <
        ((a : ℝ) * (b : ℝ) - (a : ℝ) - (b : ℝ)) / ((a : ℝ) * (b : ℝ) * (p : ℝ)) :=
      div_pos (by linarith) (by positivity)
    linarith

/-- **Mod-$p$ convergence for diagonal plane curves $x^a + y^b$**: along primes satisfying
`p ≡ ±1 (mod a * b)`, `fpt_p(x^a + y^b)` converges to the log canonical threshold
`(a + b) / (a * b)` as `p → ∞`. -/
theorem fPureThreshold_diagonal_tendsto {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hab : a + b < a * b) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime],
      (p % (a * b) = 1 ∨ p % (a * b) = a * b - 1) → N < p →
      |(Ideal.span {(X 0 ^ a + X 1 ^ b : MvPolynomial (Fin 2) (ZMod p))}).fPureThreshold p -
        ((a : ℝ) + (b : ℝ)) / ((a : ℝ) * (b : ℝ))| < ε := by
  intro ε hε
  refine ⟨⌈1 / ε⌉₊, fun p hp hp_mod hNp ↦ ?_⟩
  rcases hp_mod with h1 | hpred
  · rw [fPureThreshold_diagonal_of_mod_eq_one ha hb hab p h1, sub_self, abs_zero]
    exact hε
  · rw [fPureThreshold_diagonal_of_mod_eq_pred ha hb hab p hpred]
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
    have hab_r : (a : ℝ) + (b : ℝ) < (a : ℝ) * (b : ℝ) := by exact_mod_cast hab
    have hsub : (((a : ℝ) + (b : ℝ)) * (p : ℝ) - ((a : ℝ) * (b : ℝ) - (a : ℝ) - (b : ℝ))) /
          ((a : ℝ) * (b : ℝ) * (p : ℝ)) -
        ((a : ℝ) + (b : ℝ)) / ((a : ℝ) * (b : ℝ)) =
        -(((a : ℝ) * (b : ℝ) - (a : ℝ) - (b : ℝ)) / ((a : ℝ) * (b : ℝ) * (p : ℝ))) := by
      field_simp
      ring
    rw [hsub, abs_neg, abs_of_pos (div_pos (by linarith) (by positivity))]
    have hlt_one : ((a : ℝ) * (b : ℝ) - (a : ℝ) - (b : ℝ)) / ((a : ℝ) * (b : ℝ) * (p : ℝ)) <
        1 / (p : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hp_pos]
      nlinarith
    have hceil_lt : (⌈1 / ε⌉₊ : ℝ) < (p : ℝ) := by exact_mod_cast hNp
    have h1_lt : 1 / ε < (p : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) hceil_lt
    have hinv_lt : 1 / (p : ℝ) < ε := by
      rw [div_lt_iff₀ hp_pos]
      have hmul := (div_lt_iff₀ hε).mp h1_lt
      linarith
    exact lt_trans hlt_one hinv_lt

/-- **Upper bound for the deformed hypersurface $x^5 + x^3 y^2 + y^4$**: for every prime `p`
with `p % 20 = 1 ∨ p % 20 = 19`, `fpt_p(x^5 + x^3 y^2 + y^4) ≤ 9 / 20`. -/
theorem fPureThreshold_deformed_four_five_le (p : ℕ) [Fact p.Prime]
    (hp20 : p % 20 = 1 ∨ p % 20 = 19) :
    (Ideal.span {(X 0 ^ 5 + X 0 ^ 3 * X 1 ^ 2 + X 1 ^ 4 :
      MvPolynomial (Fin 2) (ZMod p))}).fPureThreshold p ≤ 9 / 20 := by
  rw [fPureThreshold_deformed_four_five p hp20]
  split_ifs with h1
  · exact le_rfl
  · have h19 : p % 20 = 19 := hp20.resolve_left h1
    have hp19 : (19 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 19 ≤ p by omega)
    have hdiff : (9 : ℝ) / 20 - (9 * (p : ℝ) - 11) / (20 * ((p : ℝ) - 1)) =
        1 / (10 * ((p : ℝ) - 1)) := by
      have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp
      ring
    have hpos : (0 : ℝ) < 1 / (10 * ((p : ℝ) - 1)) := div_pos zero_lt_one (by linarith)
    linarith

/-- **Equality characterization for $x^5 + x^3 y^2 + y^4$**: for every prime `p` with
`p % 20 = 1 ∨ p % 20 = 19`, `fpt_p(x^5 + x^3 y^2 + y^4) = 9 / 20` if and only if
`p ≡ 1 (mod 20)`. -/
theorem fPureThreshold_deformed_four_five_eq_lct_iff (p : ℕ) [Fact p.Prime]
    (hp20 : p % 20 = 1 ∨ p % 20 = 19) :
    (Ideal.span {(X 0 ^ 5 + X 0 ^ 3 * X 1 ^ 2 + X 1 ^ 4 :
      MvPolynomial (Fin 2) (ZMod p))}).fPureThreshold p = 9 / 20 ↔ p % 20 = 1 := by
  rw [fPureThreshold_deformed_four_five p hp20]
  split_ifs with h1
  · simp [h1]
  · refine ⟨fun heq ↦ False.elim ?_, fun h ↦ (h1 h).elim⟩
    have h19 : p % 20 = 19 := hp20.resolve_left h1
    have hp19 : (19 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 19 ≤ p by omega)
    have hdiff : (9 : ℝ) / 20 - (9 * (p : ℝ) - 11) / (20 * ((p : ℝ) - 1)) =
        1 / (10 * ((p : ℝ) - 1)) := by
      have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp
      ring
    have hpos : (0 : ℝ) < 1 / (10 * ((p : ℝ) - 1)) := div_pos zero_lt_one (by linarith)
    linarith

/-- **Strict three-way separation at `p ≡ 19 (mod 20)`**:
`fpt_p(x^5 + y^4) < fpt_p(x^5 + x^3 y^2 + y^4) < 9 / 20`. -/
theorem fPureThreshold_five_four_lt_deformed_lt_lct (p : ℕ) [Fact p.Prime] (hp : p % 20 = 19) :
    (Ideal.span {(X 0 ^ 5 + X 1 ^ 4 : MvPolynomial (Fin 2) (ZMod p))}).fPureThreshold p <
      (Ideal.span {(X 0 ^ 5 + X 0 ^ 3 * X 1 ^ 2 + X 1 ^ 4 :
        MvPolynomial (Fin 2) (ZMod p))}).fPureThreshold p ∧
    (Ideal.span {(X 0 ^ 5 + X 0 ^ 3 * X 1 ^ 2 + X 1 ^ 4 :
      MvPolynomial (Fin 2) (ZMod p))}).fPureThreshold p < 9 / 20 := by
  refine ⟨fPureThreshold_five_four_lt_deformed p hp, ?_⟩
  have hle := fPureThreshold_deformed_four_five_le p (Or.inr hp)
  have hne : (Ideal.span {(X 0 ^ 5 + X 0 ^ 3 * X 1 ^ 2 + X 1 ^ 4 :
      MvPolynomial (Fin 2) (ZMod p))}).fPureThreshold p ≠ 9 / 20 := by
    intro heq
    have h1 := (fPureThreshold_deformed_four_five_eq_lct_iff p (Or.inr hp)).mp heq
    omega
  exact lt_of_le_of_ne hle hne

/-- **Mod-$p$ convergence for the deformed curve $x^5 + x^3 y^2 + y^4$**: along primes satisfying
`p ≡ ±1 (mod 20)`, `fpt_p(x^5 + x^3 y^2 + y^4)` converges to `9 / 20` as `p → ∞`. -/
theorem fPureThreshold_deformed_four_five_tendsto :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime],
      (p % 20 = 1 ∨ p % 20 = 19) → N < p →
      |(Ideal.span {(X 0 ^ 5 + X 0 ^ 3 * X 1 ^ 2 + X 1 ^ 4 :
        MvPolynomial (Fin 2) (ZMod p))}).fPureThreshold p - 9 / 20| < ε := by
  intro ε hε
  refine ⟨⌈1 / ε⌉₊ + 1, fun p _ hp20 hNp ↦ ?_⟩
  rw [fPureThreshold_deformed_four_five p hp20]
  split_ifs with h1
  · simpa only [sub_self, abs_zero] using hε
  · have h19 : p % 20 = 19 := hp20.resolve_left h1
    have hp19 : (19 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 19 ≤ p by omega)
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hsub : (9 * (p : ℝ) - 11) / (20 * ((p : ℝ) - 1)) - 9 / 20 =
        -(1 / (10 * ((p : ℝ) - 1))) := by
      have hp1_ne : (p : ℝ) - 1 ≠ 0 := hp1_pos.ne'
      field_simp
      ring
    rw [hsub, abs_neg, abs_of_pos (div_pos zero_lt_one (by linarith))]
    have hceil_lt : (⌈1 / ε⌉₊ : ℝ) < (p : ℝ) - 1 := by
      have hcast : (⌈1 / ε⌉₊ : ℝ) + 1 < (p : ℝ) := by exact_mod_cast hNp
      linarith
    have h1_lt : 1 / ε < (p : ℝ) - 1 := lt_of_le_of_lt (Nat.le_ceil _) hceil_lt
    have hmul : 1 < ((p : ℝ) - 1) * ε := by
      have h := (div_lt_iff₀ hε).mp h1_lt
      linarith
    exact (div_lt_iff₀ (by linarith : (0 : ℝ) < 10 * ((p : ℝ) - 1))).mpr (by nlinarith)

end MvPolynomial

end PaperLib

end
