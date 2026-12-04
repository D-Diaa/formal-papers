module

public import PaperLib.NumberTheory.QuadraticForm.Meyer
public import TauCeti.NumberTheory.QuadraticForm.Global.WittLocalization

import PaperLib.NumberTheory.NumberField.TotallyPositiveUnits
import Mathlib.Algebra.Field.Shrink
import Mathlib.Algebra.Ring.Shrink
import Mathlib.RingTheory.Finiteness.Small
import TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.LowRank
import TauCeti.NumberTheory.HilbertSymbol.Pfister
import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Padic
import TauCeti.NumberTheory.LocalField.QuadraticForm.PadicTwo
import TauCeti.NumberTheory.QuadraticForm.Global.Transport

/-!
# Witt Ring Local-Global Injectivity and the Weak Hasse–Minkowski Theorem

Let $K$ be an algebraic number field (in an arbitrary universe). Combining Hasse–Minkowski isotropy
in rank $\ge 3$ (`QuadraticForm.not_anisotropic_of_isLocallyIsotropic_of_three_le_finrank`) with the
global square theorem (`NumberField.isSquare_of_forall_isSquare_local`) and Witt decomposition,
this module proves injectivity of the global-to-local Witt ring homomorphism
$$W(K) \longrightarrow \prod_v W(K_v) \times \prod_w W(\mathbb{R})$$
together with the Weak Hasse–Minkowski theorem for global isometry, global invariant classification,
full local-to-global isotropy in all ranks, and local-to-global scalar representation:

1. **Anisotropic dimension and Witt-index algebra** (`TauCeti.RegularFormClass`): over any field $F$
   with $2 \in F^\times$, subadditivity and the reverse triangle inequality for the rank of
   `anisotropicPart`, the dichotomy $\mathrm{rk}((x \perp \langle a \rangle)_{\mathrm{an}}) =
   \mathrm{rk}(x_{\mathrm{an}}) \mp 1$, anisotropic line splitting, and rank-$1$ recovery from
   `signedDiscr`.
2. **Witt ring local-global injectivity** (`TauCeti.WittRing`): `globalToLocal K` is injective for
   every number field `K : Type*`, characterizing vanishing of `wittClass` and of `anisotropicPart`
   across all finite and real completions.
3. **Weak Hasse–Minkowski and scalar representation** (`TauCeti.RegularFormClass`,
   `QuadraticForm`): local equivalence of regular-form classes coincides with equality,
   nondegenerate finite-dimensional quadratic forms over `K : Type*` are globally isometric iff
   they are locally equivalent (equivalently, iff their `globalInvariants` agree),
   finite-dimensional forms of any rank are isotropic iff locally isotropic, and regular forms
   represent a scalar iff they represent it locally.
4. **Concrete witnesses and sharpness over $\mathbb{Q}$**: Witt equivalence vs. isometry on
   $\langle 1, 1, 1, -1 \rangle$, $\langle 1, 1 \rangle$, and $\langle 1, -1 \rangle$; separation by
   real and dyadic invariants on $\langle 1, 1, 1, 1 \rangle$, $\langle 1, 1, -1, -1 \rangle$, and
   $\langle -1, -1, -1, -1 \rangle$ (locally isometric at every finite prime yet globally
   inequivalent); and the exact finite-place anisotropy locus $\{2, 3\}$ of
   `sharpnessRankFourFormRat` ($\langle 1, -2, 3, -6 \rangle$).

## Main declarations

* `TauCeti.RegularFormClass.anisotropicPart_rank_add_le`,
  `TauCeti.RegularFormClass.anisotropicPart_rank_sub_le_add`,
  `TauCeti.RegularFormClass.anisotropicPart_rank_add_mk_rankOne_eq_sub_one_or_add_one`,
  `TauCeti.RegularFormClass.anisotropicPart_rank_add_mk_rankOne_eq_sub_one_iff`,
  `TauCeti.RegularFormClass.anisotropicPart_eq_anisotropicPart_add_mk_rankOne`,
  `TauCeti.RegularFormClass.anisotropicPart_eq_mk_rankOne_of_rank_eq_one`.
* `TauCeti.RegularFormClass.atRealPlace`,
  `TauCeti.RegularFormClass.anisotropicPart_eq_zero_iff_forall_completion`,
  `TauCeti.WittRing.globalToLocal_injective`,
  `TauCeti.WittRing.globalToLocal_eq_zero_iff_eq_zero`,
  `TauCeti.WittRing.wittClass_eq_iff_globalToLocal_eq`.
* `TauCeti.RegularFormClass.LocallyEquivalent`,
  `TauCeti.RegularFormClass.eq_iff_locallyEquivalent`,
  `QuadraticForm.equivalent_iff_locallyEquivalent`,
  `QuadraticForm.equivalent_iff_globalInvariants_eq`,
  `QuadraticForm.not_anisotropic_of_isLocallyIsotropic`,
  `QuadraticForm.isLocallyIsotropic_iff_not_anisotropic`,
  `QuadraticForm.mem_unitValueSet_iff_locallyRepresentsScalar`,
  `QuadraticForm.represents_iff_locallyRepresentsScalar`.
* `QuadraticForm.wittClass_four_three_one_neg_one_eq`,
  `QuadraticForm.not_equivalent_four_ones_two_ones_two_neg_ones`,
  `QuadraticForm.equivalent_atFinitePlace_four_ones_four_neg_ones`,
  `QuadraticForm.not_equivalent_four_ones_four_neg_ones`,
  `QuadraticForm.not_anisotropic_sharpnessRankFourFormRat_atFinitePlace_of_ne`,
  `QuadraticForm.anisotropic_sharpnessRankFourFormRat_atFinitePlace_iff`.
-/

@[expose] public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.InfinitePlace
  QuadraticMap TauCeti
open scoped TensorProduct

/-! ### 1. Anisotropic dimension and Witt-index algebra -/

namespace TauCeti.RegularFormClass

section AnisotropicDimension

variable {F : Type*} [Field F] [Invertible (2 : F)]

private lemma anisotropicPart_rank_le (c : RegularFormClass F) :
    c.anisotropicPart.rank ≤ c.rank := by
  have h := rank_eq_two_mul_wittIndex_add c
  omega

private lemma anisotropicPart_add_eq (x y : RegularFormClass F) :
    (x + y).anisotropicPart = (x.anisotropicPart + y.anisotropicPart).anisotropicPart :=
  wittClass_eq_iff_anisotropicPart_eq.mp <| by
    rw [map_add, map_add, wittClass_anisotropicPart, wittClass_anisotropicPart]

private lemma mk_rankOne_neg_add_self (a : Fˣ) :
    Quotient.mk (regularFormSetoid F) ⟨1, fun _ ↦ -a⟩ +
      Quotient.mk (regularFormSetoid F) ⟨1, fun _ ↦ a⟩ = hyperbolicClass F := by
  refine eq_hyperbolicClass_of_rank_eq_two_of_discr_eq_neg_one (by simp) ?_
  rw [discr_add, discr_mk, discr_mk, Fin.prod_univ_one, Fin.prod_univ_one, ← squareClass_mul,
    squareClass_eq_iff_isSquare_mul]
  exact ⟨a, Units.ext (by simp)⟩

private lemma anisotropicPart_add_mk_rankOne (x : RegularFormClass F) (a : Fˣ) :
    (x + Quotient.mk (regularFormSetoid F) ⟨1, fun _ ↦ a⟩).anisotropicPart =
      (x.anisotropicPart + Quotient.mk (regularFormSetoid F) ⟨1, fun _ ↦ a⟩).anisotropicPart := by
  have hr : anisotropicPart (Quotient.mk (regularFormSetoid F) ⟨1, fun _ ↦ a⟩) =
      Quotient.mk (regularFormSetoid F) ⟨1, fun _ ↦ a⟩ :=
    anisotropicPart_eq_self (anisotropic_of_rank_le_one (by rw [rank_mk]))
  rw [anisotropicPart_add_eq, hr]

/-- Subadditivity of anisotropic dimension under orthogonal sum: for any regular-form classes
`x` and `y`, `(x + y).anisotropicPart.rank ≤ x.anisotropicPart.rank + y.anisotropicPart.rank`. -/
theorem anisotropicPart_rank_add_le (x y : RegularFormClass F) :
    (x + y).anisotropicPart.rank ≤ x.anisotropicPart.rank + y.anisotropicPart.rank := by
  rw [anisotropicPart_add_eq x y]
  exact (anisotropicPart_rank_le _).trans (by rw [rank_add])

/-- Reverse triangle inequality for anisotropic dimension under orthogonal sum:
`(x.anisotropicPart.rank : ℤ) - y.anisotropicPart.rank ≤ (x + y).anisotropicPart.rank`. -/
theorem anisotropicPart_rank_sub_le_add (x y : RegularFormClass F) :
    (x.anisotropicPart.rank : ℤ) - y.anisotropicPart.rank ≤ (x + y).anisotropicPart.rank := by
  let y' : RegularFormClass F :=
    Quotient.mk (regularFormSetoid F) ⟨1, fun _ ↦ (-1 : Fˣ)⟩ * y.anisotropicPart
  have hx_eq : x.anisotropicPart = ((x + y) + y').anisotropicPart := by
    refine wittClass_eq_iff_anisotropicPart_eq.mp ?_
    have hy0 : wittClass y.anisotropicPart + wittClass y' = 0 := by
      rw [← map_add, add_neg_one_mul, map_nsmul, wittClass_hyperbolicClass, smul_zero]
    rw [map_add, map_add, ← wittClass_anisotropicPart y, add_assoc, hy0, add_zero]
  have hle1 : x.anisotropicPart.rank ≤ (x + y).anisotropicPart.rank + y'.anisotropicPart.rank :=
    hx_eq ▸ anisotropicPart_rank_add_le (x + y) y'
  have hle2 : y'.anisotropicPart.rank ≤ y.anisotropicPart.rank :=
    (anisotropicPart_rank_le y').trans (by simp [y'])
  omega

/-- Adjoining a rank-one class `⟨a⟩` to `x` either decreases the anisotropic rank by `1` (when
`1 ≤ x.anisotropicPart.rank`) or increases it by `1`. -/
theorem anisotropicPart_rank_add_mk_rankOne_eq_sub_one_or_add_one
    (x : RegularFormClass F) (a : Fˣ) :
    (1 ≤ x.anisotropicPart.rank ∧
      (x + Quotient.mk (regularFormSetoid F) ⟨1, fun _ ↦ a⟩).anisotropicPart.rank =
        x.anisotropicPart.rank - 1) ∨
    (x + Quotient.mk (regularFormSetoid F) ⟨1, fun _ ↦ a⟩).anisotropicPart.rank =
      x.anisotropicPart.rank + 1 := by
  have hr : (anisotropicPart (Quotient.mk (regularFormSetoid F) ⟨1, fun _ ↦ a⟩)).rank = 1 := by
    rw [anisotropicPart_eq_self (anisotropic_of_rank_le_one (by rw [rank_mk])), rank_mk]
  have hsub := anisotropicPart_rank_sub_le_add x (Quotient.mk (regularFormSetoid F) ⟨1, fun _ ↦ a⟩)
  rw [hr, anisotropicPart_add_mk_rankOne] at hsub
  rw [anisotropicPart_add_mk_rankOne]
  set r : RegularFormClass F := Quotient.mk (regularFormSetoid F) ⟨1, fun _ ↦ a⟩
  have hz_decomp := rank_eq_two_mul_wittIndex_add (x.anisotropicPart + r)
  rw [rank_add, show r.rank = 1 by simp [r]] at hz_decomp
  have hw_le : (x.anisotropicPart + r).wittIndex ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hw_le with hw0 | hw1
  · right; omega
  · left; omega

/-- Adjoining `⟨a⟩` to `x` decreases the anisotropic rank by `1` if and only if
`1 ≤ x.anisotropicPart.rank` and `x.anisotropicPart + ⟨a⟩` is isotropic. -/
theorem anisotropicPart_rank_add_mk_rankOne_eq_sub_one_iff
    (x : RegularFormClass F) (a : Fˣ) :
    (x + Quotient.mk (regularFormSetoid F) ⟨1, fun _ ↦ a⟩).anisotropicPart.rank =
        x.anisotropicPart.rank - 1 ↔
      1 ≤ x.anisotropicPart.rank ∧
        ¬ (x.anisotropicPart + Quotient.mk (regularFormSetoid F) ⟨1, fun _ ↦ a⟩).Anisotropic := by
  have hor := anisotropicPart_rank_add_mk_rankOne_eq_sub_one_or_add_one x a
  rw [anisotropicPart_add_mk_rankOne] at hor ⊢
  set r : RegularFormClass F := Quotient.mk (regularFormSetoid F) ⟨1, fun _ ↦ a⟩
  have hz_decomp := rank_eq_two_mul_wittIndex_add (x.anisotropicPart + r)
  rw [rank_add, show r.rank = 1 by simp [r]] at hz_decomp
  constructor
  · intro h
    rcases hor with ⟨hpos, -⟩ | hadd
    · have hw_ne : (x.anisotropicPart + r).wittIndex ≠ 0 := by omega
      exact ⟨hpos, fun hani ↦ hw_ne (wittIndex_eq_zero_iff.mpr hani)⟩
    · omega
  · rintro ⟨_, hnot_ani⟩
    rcases hor with ⟨_, hsub⟩ | hadd
    · exact hsub
    · exact absurd (wittIndex_eq_zero_iff.mp (by omega)) hnot_ani

/-- Adjoining `⟨a⟩` to `x` increases the anisotropic rank by `1` if and only if
`x.anisotropicPart + ⟨a⟩` remains anisotropic. -/
theorem anisotropicPart_rank_add_mk_rankOne_eq_add_one_iff
    (x : RegularFormClass F) (a : Fˣ) :
    (x + Quotient.mk (regularFormSetoid F) ⟨1, fun _ ↦ a⟩).anisotropicPart.rank =
        x.anisotropicPart.rank + 1 ↔
      (x.anisotropicPart + Quotient.mk (regularFormSetoid F) ⟨1, fun _ ↦ a⟩).Anisotropic := by
  rw [anisotropicPart_add_mk_rankOne]
  set r : RegularFormClass F := Quotient.mk (regularFormSetoid F) ⟨1, fun _ ↦ a⟩
  have hz_decomp := rank_eq_two_mul_wittIndex_add (x.anisotropicPart + r)
  rw [rank_add, show r.rank = 1 by simp [r]] at hz_decomp
  rw [← wittIndex_eq_zero_iff]
  omega

/-- If adjoining `⟨-a⟩` drops the anisotropic rank of `c` by `1`, then `⟨a⟩` splits off as an
orthogonal summand of `c.anisotropicPart`. -/
theorem anisotropicPart_eq_anisotropicPart_add_mk_rankOne {c : RegularFormClass F} {a : Fˣ}
    (h : (c + Quotient.mk (regularFormSetoid F) ⟨1, fun _ ↦ -a⟩).anisotropicPart.rank + 1 =
      c.anisotropicPart.rank) :
    c.anisotropicPart =
      (c + Quotient.mk (regularFormSetoid F) ⟨1, fun _ ↦ -a⟩).anisotropicPart +
        Quotient.mk (regularFormSetoid F) ⟨1, fun _ ↦ a⟩ := by
  set rNeg : RegularFormClass F := Quotient.mk (regularFormSetoid F) ⟨1, fun _ ↦ -a⟩
  set rPos : RegularFormClass F := Quotient.mk (regularFormSetoid F) ⟨1, fun _ ↦ a⟩
  set b : RegularFormClass F := (c + rNeg).anisotropicPart
  have hwitt : wittClass c = wittClass (b + rPos) := by
    have hr0 : wittClass rNeg + wittClass rPos = 0 := by
      rw [← map_add, mk_rankOne_neg_add_self, wittClass_hyperbolicClass]
    rw [map_add, wittClass_anisotropicPart, map_add, add_assoc, hr0, add_zero]
  have han_eq : c.anisotropicPart = (b + rPos).anisotropicPart :=
    wittClass_eq_iff_anisotropicPart_eq.mp hwitt
  have hdecomp := rank_eq_two_mul_wittIndex_add (b + rPos)
  rw [rank_add, show rPos.rank = 1 by simp [rPos], ← han_eq, ← h] at hdecomp
  have hw0 : (b + rPos).wittIndex = 0 := by omega
  rw [han_eq, anisotropicPart_eq_self (wittIndex_eq_zero_iff.mp hw0)]

/-- If `c.anisotropicPart` has rank `1` and `c.signedDiscr = squareClass d`, then
`c.anisotropicPart = ⟨d⟩`. -/
theorem anisotropicPart_eq_mk_rankOne_of_rank_eq_one {c : RegularFormClass F} {d : Fˣ}
    (hr : c.anisotropicPart.rank = 1) (hd : squareClass d = c.signedDiscr) :
    c.anisotropicPart = Quotient.mk (regularFormSetoid F) ⟨1, fun _ ↦ d⟩ := by
  have hsd : c.anisotropicPart.signedDiscr = squareClass d := by
    rw [← WittRing.signedDiscr_wittClass, wittClass_anisotropicPart,
      WittRing.signedDiscr_wittClass, hd]
  have hdiscr : c.anisotropicPart.discr =
      discr (Quotient.mk (regularFormSetoid F) ⟨1, fun _ ↦ d⟩) := by
    rw [← signedDiscr_eq_discr_of_rank_le_one hr.le, hsd, discr_mk, Fin.prod_univ_one]
  refine eq_of_discr_eq_of_hasseInvariant_eq (by simp [hr]) (by omega) hdiscr ?_
  rw [hasseInvariant_eq_one_of_rank_le_one hr.le,
    hasseInvariant_eq_one_of_rank_le_one (by simp)]

end AnisotropicDimension

/-! ### 2. Real-place localization of regular-form classes -/

section RealLocalization

variable {K : Type*} [Field K] [Invertible (2 : K)]

/-- Localization of regular-form classes at a real place `w` of `K`, given by scalar extension
along `embedding_of_isReal w.2 : K →+* ℝ`. -/
noncomputable def atRealPlace (w : {w : InfinitePlace K // w.IsReal}) :
    RegularFormClass K →+* RegularFormClass ℝ :=
  @baseChangeHom K ℝ _ _ (embedding_of_isReal w.2).toAlgebra _ _

/-- Definitional characterization of `TauCeti.RegularFormClass.atRealPlace` via
`baseChangeHom`. -/
theorem atRealPlace_def (w : {w : InfinitePlace K // w.IsReal}) :
    atRealPlace w = @baseChangeHom K ℝ _ _ (embedding_of_isReal w.2).toAlgebra _ _ :=
  (rfl)

/-- Action of `atRealPlace` on a diagonal presentation. -/
@[simp, grind =]
theorem atRealPlace_mk (w : {w : InfinitePlace K // w.IsReal}) (p : RegularFormPresentation K) :
    atRealPlace w (Quotient.mk (regularFormSetoid K) p) =
      Quotient.mk (regularFormSetoid ℝ) ⟨p.1, fun i ↦ unitAtRealPlace w (p.2 i)⟩ := by
  let _ : Algebra K ℝ := (embedding_of_isReal w.2).toAlgebra
  rw [atRealPlace_def, baseChangeHom_apply, baseChange_mk]
  refine congrArg (Quotient.mk (regularFormSetoid ℝ))
    (RegularFormPresentation.ext (by simp) fun i ↦ Units.ext ?_)
  simp [RingHom.algebraMap_toAlgebra]

/-- Localization at a real place preserves rank. -/
@[simp, grind =]
theorem rank_atRealPlace (w : {w : InfinitePlace K // w.IsReal}) (c : RegularFormClass K) :
    (atRealPlace w c).rank = c.rank :=
  Quotient.inductionOn c fun p ↦ by rw [atRealPlace_mk, rank_mk, rank_mk]

/-- Compatibility of `RegularFormClass.atRealPlace` with `QuadraticForm.atRealPlace`. -/
@[simp, grind =]
theorem atRealPlace_formClass {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Q : _root_.QuadraticForm K V) (hQ : Q.Nondegenerate)
    (w : {w : InfinitePlace K // w.IsReal}) :
    atRealPlace w (formClass Q hQ) =
      formClass (Q.atRealPlace w) (QuadraticForm.Nondegenerate.atRealPlace hQ w) := by
  let _ : Algebra K ℝ := (embedding_of_isReal w.2).toAlgebra
  rw [atRealPlace_def, baseChangeHom_apply]
  exact (QuadraticForm.formClass_atRealPlace Q hQ w).symm

/-- Compatibility of `RegularFormClass.atRealPlace` with `WittRing.atRealPlace`. -/
@[simp, grind =]
theorem wittClass_atRealPlace (w : {w : InfinitePlace K // w.IsReal}) (c : RegularFormClass K) :
    wittClass (atRealPlace w c) = WittRing.atRealPlace w (wittClass c) := by
  let _ : Algebra K ℝ := (embedding_of_isReal w.2).toAlgebra
  rw [atRealPlace_def, baseChangeHom_apply, WittRing.atRealPlace_def, WittRing.baseChange_wittClass]

end RealLocalization

end TauCeti.RegularFormClass

/-! ### 3. Witt ring local-global injectivity -/

section WittInjectivity

private lemma wittRing_baseChange_comp_eq
    {F₁ F₂ F₃ F₄ : Type*} [Field F₁] [Field F₂] [Field F₃] [Field F₄]
    [Invertible (2 : F₁)] [Invertible (2 : F₂)] [Invertible (2 : F₃)] [Invertible (2 : F₄)]
    [Algebra F₁ F₂] [Algebra F₂ F₄] [Algebra F₁ F₃] [Algebra F₃ F₄]
    (h : ∀ r : F₁, algebraMap F₂ F₄ (algebraMap F₁ F₂ r) =
      algebraMap F₃ F₄ (algebraMap F₁ F₃ r))
    (x : WittRing F₁) :
    WittRing.baseChange (L := F₄) (WittRing.baseChange (L := F₂) x) =
      WittRing.baseChange (L := F₄) (WittRing.baseChange (L := F₃) x) := by
  obtain ⟨q, rfl⟩ := wittClass_surjective x
  refine Quotient.inductionOn q fun p ↦ ?_
  simp only [WittRing.baseChange_wittClass, RegularFormClass.baseChange_mk]
  refine congrArg wittClass (congrArg (Quotient.mk (regularFormSetoid F₄)) ?_)
  refine RegularFormPresentation.ext (by simp) fun i ↦ Units.ext ?_
  simp only [RegularFormPresentation.baseChange_apply, Units.coe_map, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, Fin.cast_cast]
  exact h (p.2 _)

private lemma not_anisotropic_of_wittClass_formClass_eq_zero
    {F V : Type*} [Field F] [Invertible (2 : F)] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {Q : _root_.QuadraticForm F V} (hQ : Q.Nondegenerate)
    (hV : 1 ≤ Module.finrank F V) (hw : wittClass (formClass Q hQ) = 0) :
    ¬ Q.Anisotropic := by
  intro hani
  have hc_ani : (formClass Q hQ).Anisotropic := (Q.anisotropic_formClass hQ).mpr hani
  have han0 : (formClass Q hQ).anisotropicPart = 0 := wittClass_eq_zero_iff.mp hw
  rw [RegularFormClass.anisotropicPart_eq_self hc_ani, formClass_eq_zero_iff] at han0
  omega

namespace TauCeti.WittRing

private theorem globalToLocal_eq_zero_zero {K₀ : Type} [Field K₀] [NumberField K₀]
    {x : WittRing K₀} (hx : globalToLocal K₀ x = 0) : x = 0 := by
  obtain ⟨c, rfl⟩ := wittClass_surjective x
  rw [← wittClass_anisotropicPart c] at hx ⊢
  set a := c.anisotropicPart
  have ha : a.Anisotropic := RegularFormClass.anisotropic_anisotropicPart c
  obtain ⟨hdim, hdisc_fin, -, hsig_real⟩ := (globalToLocal_eq_zero_iff (wittClass a)).mp hx
  rw [dimMod2_wittClass, ZMod.natCast_eq_zero_iff_even] at hdim
  rcases (by omega : a.rank = 0 ∨ a.rank = 1 ∨ a.rank = 2 ∨ 3 ≤ a.rank) with h0 | h1 | h2 | h3
  · rw [RegularFormClass.rank_eq_zero_iff.mp h0, map_zero]
  · exfalso
    rw [h1] at hdim
    exact Nat.not_even_one hdim
  · exfalso
    let u : K₀ˣ := Additive.toMul (Quotient.out a.signedDiscr)
    have hu : squareClass u = a.signedDiscr := squareClass_toMul_out a.signedDiscr
    have hsq_u : IsSquare u := NumberField.isSquare_of_forall_isSquare_local
      (fun v ↦ by
        have hv := hdisc_fin v
        rw [signedDiscr_wittClass, ← hu, ← v.squareClass_unitAtFinitePlace u,
          squareClass_eq_zero_iff] at hv
        exact hv)
      (fun w ↦ by
        let _ : Algebra K₀ ℝ := (embedding_of_isReal w.2).toAlgebra
        have hw0 : atRealPlace w (wittClass a) = 0 :=
          equivInt.injective (by rw [equivInt_apply, map_zero, hsig_real w])
        have hsd := congrArg signedDiscr hw0
        rw [atRealPlace_def, signedDiscr_baseChange, signedDiscr_wittClass, ← hu, signedDiscr_zero,
          RingHom.algebraMap_toAlgebra, ← squareClass_unitAtRealPlace w u,
          squareClass_eq_zero_iff] at hsd
        obtain ⟨r, hr⟩ := hsd
        have hrval : embedding_of_isReal w.2 (u : K₀) = (r : ℝ) * (r : ℝ) := by
          simpa using congrArg Units.val hr
        rw [hrval]
        exact mul_self_pos.mpr r.ne_zero)
    have hsd0 : a.signedDiscr = 0 := by
      rw [← hu, (TauCeti.squareClass_eq_zero_iff u).mpr hsq_u]
    have hdiscr : a.discr = squareClass (-1 : K₀ˣ) := by
      rw [RegularFormClass.discr_eq_sign_add_signedDiscr, h2, hsd0]
      simp
    exact (RegularFormClass.not_anisotropic_iff_discr_eq_neg_one_of_rank_eq_two h2).mpr hdiscr ha
  · exfalso
    obtain ⟨p, hp⟩ := Quotient.exists_rep a
    let Q := presentedForm p
    have hQ : Q.Nondegenerate := nondegenerate_presentedForm p
    have hfc : formClass Q hQ = a := by rw [formClass_presentedForm, hp]
    have hp_rank : p.1 = a.rank := by rw [← hp, RegularFormClass.rank_mk]
    have hfinrank : 3 ≤ Module.finrank K₀ (Fin p.1 → K₀) := by
      rw [Module.finrank_fin_fun, hp_rank]; exact h3
    have hwitt := hx
    rw [← hfc, globalToLocal_wittClass_formClass] at hwitt
    have hloc : Q.IsLocallyIsotropic := (QuadraticForm.isLocallyIsotropic_iff Q).mpr
      ⟨fun v ↦ not_anisotropic_of_wittClass_formClass_eq_zero
          (QuadraticForm.Nondegenerate.atFinitePlace hQ v) (by simp; omega)
          (congrFun (congrArg Prod.fst hwitt) v),
        fun w ↦ not_anisotropic_of_wittClass_formClass_eq_zero
          (QuadraticForm.Nondegenerate.atRealPlace hQ w) (by simp; omega)
          (congrFun (congrArg Prod.snd hwitt) w)⟩
    exact QuadraticForm.not_anisotropic_of_isLocallyIsotropic_of_three_le_finrank Q hfinrank hloc
      ((Q.anisotropic_formClass hQ).mp (hfc ▸ ha))

/-- **Witt ring local-global injectivity** (Hasse–Minkowski for Witt rings): over every number
field `K`, the global-to-local ring homomorphism
`globalToLocal K : WittRing K →+* (∏_v WittRing K_v) × (∏_w WittRing ℝ)` is injective. -/
theorem globalToLocal_injective {K : Type*} [Field K] [NumberField K] :
    Function.Injective (globalToLocal K) := by
  refine (injective_iff_map_eq_zero (globalToLocal K)).mpr fun x hx ↦ ?_
  have : Small.{0} K := Module.Finite.small.{0} ℚ K
  let K₀ := Shrink.{0} K
  let e : K₀ ≃+* K := Shrink.ringEquiv K
  have : NumberField K₀ := .of_ringEquiv K K₀ e.symm
  let _ : Algebra K K₀ := e.symm.toRingHom.toAlgebra
  let _ : Algebra K₀ K := e.toRingHom.toAlgebra
  let x₀ : WittRing K₀ := baseChange (K := K) (L := K₀) x
  have hx_back : baseChange (K := K₀) (L := K) x₀ = x := by
    have hcomp := wittRing_baseChange_comp_eq (F₁ := K) (F₂ := K₀) (F₃ := K) (F₄ := K)
      (fun r ↦ by simp [RingHom.algebraMap_toAlgebra]) x
    simpa using hcomp
  have hx₀_loc : globalToLocal K₀ x₀ = 0 := by
    refine Prod.ext (funext fun v₀ ↦ ?_) (funext fun w₀ ↦ ?_)
    · let v : HeightOneSpectrum (𝓞 K) :=
        HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) v₀
      have hvw : v.asIdeal = Ideal.map (RingOfIntegers.mapRingEquiv e) v₀.asIdeal :=
        asIdeal_equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) v₀
      have he_val (y : K₀) : v.valuation K (e y) = v₀.valuation K₀ y := by
        simpa using valuation_ringEquivOfRingEquiv (K := K₀) (K' := K)
          (RingOfIntegers.mapRingEquiv e) hvw y
      let E : v₀.adicCompletion K₀ ≃+* v.adicCompletion K := adicCompletionCongr v₀ v e he_val
      let _ : Algebra (v.adicCompletion K) (v₀.adicCompletion K₀) := E.symm.toRingHom.toAlgebra
      have hcomm (r : K) : algebraMap K₀ (v₀.adicCompletion K₀) (e.symm r) =
          E.symm (algebraMap K (v.adicCompletion K) r) :=
        E.injective (by simp [E, adicCompletionCongr_algebraMap])
      have hcomp := wittRing_baseChange_comp_eq
        (F₁ := K) (F₂ := K₀) (F₃ := v.adicCompletion K) (F₄ := v₀.adicCompletion K₀)
        (fun r ↦ by simpa [RingHom.algebraMap_toAlgebra] using hcomm r) x
      have hv0 : (globalToLocal K x).1 v = 0 := by rw [hx]; rfl
      rw [globalToLocal_apply_fst, Prod.fst_zero, Pi.zero_apply]
      exact hcomp.trans (by rw [← globalToLocal_apply_fst, hv0, map_zero])
    · let w : {w : InfinitePlace K // w.IsReal} := realEquivOfRingEquiv e w₀
      let _ : Algebra K₀ ℝ := (embedding_of_isReal w₀.2).toAlgebra
      let _ : Algebra K ℝ := (embedding_of_isReal w.2).toAlgebra
      have hcomm (r : K) : embedding_of_isReal w₀.2 (e.symm r) = embedding_of_isReal w.2 r := by
        simp [w]
      have hcomp := wittRing_baseChange_comp_eq (F₁ := K) (F₂ := K₀) (F₃ := ℝ) (F₄ := ℝ)
        (fun r ↦ by simpa [RingHom.algebraMap_toAlgebra] using hcomm r) x
      have hw0 : (globalToLocal K x).2 w = 0 := by rw [hx]; rfl
      rw [globalToLocal_apply_snd, Prod.snd_zero, Pi.zero_apply, atRealPlace_def]
      exact hcomp.trans (by
        rw [WittRing.baseChange_self, RingHom.id_apply, ← atRealPlace_def,
          ← globalToLocal_apply_snd, hw0])
  rw [← hx_back, globalToLocal_eq_zero_zero hx₀_loc, map_zero]

/-- A global Witt class over a number field `K` vanishes under `globalToLocal K` if and only if it
is zero in `WittRing K`. -/
@[simp, grind =]
theorem globalToLocal_eq_zero_iff_eq_zero {K : Type*} [Field K] [NumberField K]
    (x : WittRing K) :
    globalToLocal K x = 0 ↔ x = 0 :=
  map_eq_zero_iff (globalToLocal K) globalToLocal_injective

/-- Two regular-form classes over a number field `K` have the same Witt class if and only if their
images under `globalToLocal K` agree. -/
theorem wittClass_eq_iff_globalToLocal_eq {K : Type*} [Field K] [NumberField K]
    {x y : RegularFormClass K} :
    wittClass x = wittClass y ↔
      globalToLocal K (wittClass x) = globalToLocal K (wittClass y) :=
  globalToLocal_injective.eq_iff.symm

end TauCeti.WittRing

namespace TauCeti.RegularFormClass

/-- The anisotropic part of a regular-form class over a number field `K` vanishes if and only if
its base change to every finite completion and every real place has vanishing anisotropic part. -/
theorem anisotropicPart_eq_zero_iff_forall_completion {K : Type*} [Field K] [NumberField K]
    (c : RegularFormClass K) :
    c.anisotropicPart = 0 ↔
      (∀ v : HeightOneSpectrum (𝓞 K),
        (c.baseChange (v.adicCompletion K)).anisotropicPart = 0) ∧
      ∀ w : {w : InfinitePlace K // w.IsReal},
        (atRealPlace w c).anisotropicPart = 0 := by
  rw [← wittClass_eq_zero_iff, ← WittRing.globalToLocal_eq_zero_iff_eq_zero, Prod.ext_iff,
    funext_iff, funext_iff]
  simp only [WittRing.globalToLocal_apply_fst, WittRing.globalToLocal_apply_snd, Prod.fst_zero,
    Prod.snd_zero, Pi.zero_apply, WittRing.baseChange_wittClass, ← wittClass_atRealPlace,
    wittClass_eq_zero_iff]

end TauCeti.RegularFormClass

end WittInjectivity

/-! ### 4. Weak Hasse–Minkowski, global isotropy, and scalar representation -/

namespace TauCeti.RegularFormClass

section WeakHasseMinkowski

variable {K : Type*} [Field K] [NumberField K]

/-- Two regular-form classes over a number field `K` are locally equivalent if their localizations
agree at every finite place and every real place. -/
def LocallyEquivalent (x y : RegularFormClass K) : Prop :=
  (∀ v : HeightOneSpectrum (𝓞 K),
      x.baseChange (v.adicCompletion K) = y.baseChange (v.adicCompletion K)) ∧
    ∀ w : {w : InfinitePlace K // w.IsReal},
      atRealPlace w x = atRealPlace w y

/-- Definitional unfolding of `TauCeti.RegularFormClass.LocallyEquivalent`. -/
theorem locallyEquivalent_def (x y : RegularFormClass K) :
    x.LocallyEquivalent y =
      ((∀ v : HeightOneSpectrum (𝓞 K),
          x.baseChange (v.adicCompletion K) = y.baseChange (v.adicCompletion K)) ∧
        ∀ w : {w : InfinitePlace K // w.IsReal},
          atRealPlace w x = atRealPlace w y) :=
  (rfl)

/-- Equivalence characterization of `TauCeti.RegularFormClass.LocallyEquivalent`. -/
@[simp, grind =]
theorem locallyEquivalent_iff (x y : RegularFormClass K) :
    x.LocallyEquivalent y ↔
      (∀ v : HeightOneSpectrum (𝓞 K),
          x.baseChange (v.adicCompletion K) = y.baseChange (v.adicCompletion K)) ∧
        ∀ w : {w : InfinitePlace K // w.IsReal},
          atRealPlace w x = atRealPlace w y :=
  Iff.rfl

/-- Compatibility of `RegularFormClass.LocallyEquivalent` with `QuadraticForm.LocallyEquivalent`. -/
theorem locallyEquivalent_formClass_iff
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    (Q₁ : _root_.QuadraticForm K V₁) (hQ₁ : Q₁.Nondegenerate)
    (Q₂ : _root_.QuadraticForm K V₂) (hQ₂ : Q₂.Nondegenerate) :
    (formClass Q₁ hQ₁).LocallyEquivalent (formClass Q₂ hQ₂) ↔ Q₁.LocallyEquivalent Q₂ := by
  rw [locallyEquivalent_iff, QuadraticForm.locallyEquivalent_iff]
  refine and_congr (forall_congr' fun v ↦ ?_) (forall_congr' fun w ↦ ?_)
  · rw [← QuadraticForm.formClass_atFinitePlace Q₁ hQ₁ v,
      ← QuadraticForm.formClass_atFinitePlace Q₂ hQ₂ v, formClass_eq_iff]
  · rw [atRealPlace_formClass, atRealPlace_formClass, formClass_eq_iff]

/-- **Weak Hasse–Minkowski theorem for regular-form classes**: two regular-form classes over a
number field `K` are equal if and only if they are locally equivalent at every finite and real
place. -/
theorem eq_iff_locallyEquivalent {x y : RegularFormClass K} :
    x = y ↔ x.LocallyEquivalent y := by
  refine ⟨fun h ↦ h ▸ ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩, fun ⟨hfin, hreal⟩ ↦ ?_⟩
  have hrank : x.rank = y.rank := by
    let v₀ : HeightOneSpectrum (𝓞 K) := Classical.arbitrary _
    simpa using congrArg rank (hfin v₀)
  have hwitt_loc : WittRing.globalToLocal K (wittClass x) =
      WittRing.globalToLocal K (wittClass y) := by
    refine Prod.ext (funext fun v ↦ ?_) (funext fun w ↦ ?_)
    · rw [WittRing.globalToLocal_apply_fst, WittRing.globalToLocal_apply_fst,
        WittRing.baseChange_wittClass, WittRing.baseChange_wittClass, hfin v]
    · rw [WittRing.globalToLocal_apply_snd, WittRing.globalToLocal_apply_snd,
        ← wittClass_atRealPlace, ← wittClass_atRealPlace, hreal w]
  have han : x.anisotropicPart = y.anisotropicPart :=
    wittClass_eq_iff_anisotropicPart_eq.mp
      (WittRing.wittClass_eq_iff_globalToLocal_eq.mpr hwitt_loc)
  have hdx := rank_eq_two_mul_wittIndex_add x
  have hdy := rank_eq_two_mul_wittIndex_add y
  rw [hrank, han] at hdx
  have hwi : x.wittIndex = y.wittIndex := by omega
  rw [wittDecomposition x, wittDecomposition y, hwi, han]

end WeakHasseMinkowski

end TauCeti.RegularFormClass

namespace QuadraticForm

section GlobalEquivalenceAndIsotropy

variable {K : Type*} [Field K] [NumberField K]

/-- **Weak Hasse–Minkowski theorem**: two nondegenerate quadratic forms on finite-dimensional
spaces over an arbitrary number field `K : Type*` are globally isometric if and only if they are
locally isometric at every finite and real place of `K`. -/
theorem equivalent_iff_locallyEquivalent
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    {Q₁ : _root_.QuadraticForm K V₁} {Q₂ : _root_.QuadraticForm K V₂}
    (hQ₁ : Q₁.Nondegenerate) (hQ₂ : Q₂.Nondegenerate) :
    Q₁.Equivalent Q₂ ↔ Q₁.LocallyEquivalent Q₂ := by
  rw [← formClass_eq_iff Q₁ hQ₁ Q₂ hQ₂, RegularFormClass.eq_iff_locallyEquivalent,
    RegularFormClass.locallyEquivalent_formClass_iff]

/-- **Global invariant classification of quadratic forms**: two nondegenerate quadratic forms on
finite-dimensional spaces over a number field `K : Type*` are globally isometric if and only if
their global invariant systems (`rank`, `discr`, `finiteHasse`, and `realPositiveIndex`) agree. -/
theorem equivalent_iff_globalInvariants_eq
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    {Q₁ : _root_.QuadraticForm K V₁} {Q₂ : _root_.QuadraticForm K V₂}
    (hQ₁ : Q₁.Nondegenerate) (hQ₂ : Q₂.Nondegenerate) :
    Q₁.Equivalent Q₂ ↔ Q₁.globalInvariants hQ₁ = Q₂.globalInvariants hQ₂ :=
  ⟨fun h ↦ h.globalInvariants_eq hQ₁ hQ₂,
    fun h ↦ (equivalent_iff_locallyEquivalent hQ₁ hQ₂).mpr
      (LocallyEquivalent.of_globalInvariants_eq h)⟩

private lemma anisotropic_weightedSumSquares_congr_ringEquiv
    {F₁ F₂ : Type*} [Field F₁] [Field F₂] {n : ℕ} (φ : F₁ ≃+* F₂) (a : Fin n → F₁) :
    (weightedSumSquares F₁ a).Anisotropic ↔
      (weightedSumSquares F₂ (fun i ↦ φ (a i))).Anisotropic := by
  constructor
  · intro h y hy
    have hx : weightedSumSquares F₁ a (fun i ↦ φ.symm (y i)) = 0 := φ.injective <| by
      rw [map_zero, weightedSumSquares_apply, map_sum]
      simpa [weightedSumSquares_apply, smul_eq_mul] using hy
    have h0 := h (fun i ↦ φ.symm (y i)) hx
    funext i
    simpa using congrArg φ (congrFun h0 i)
  · intro h x hx
    have hy : weightedSumSquares F₂ (fun i ↦ φ (a i)) (fun i ↦ φ (x i)) = 0 := by
      rw [weightedSumSquares_apply]
      simpa [weightedSumSquares_apply, smul_eq_mul, map_sum] using congrArg φ hx
    have h0 := h (fun i ↦ φ (x i)) hy
    funext i
    exact φ.injective (by simpa using congrFun h0 i)

/-- **Full Hasse–Minkowski isotropy theorem** over an arbitrary number field `K : Type*`: every
quadratic form on a finite-dimensional `K`-vector space (of any rank) that is locally isotropic at
all finite and real places of `K` is isotropic over `K`. -/
theorem not_anisotropic_of_isLocallyIsotropic
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Q : _root_.QuadraticForm K V) (hloc : Q.IsLocallyIsotropic) :
    ¬ Q.Anisotropic := by
  by_cases hQ : Q.Nondegenerate
  swap
  · exact fun hani ↦ hQ hani.nondegenerate
  rcases (by omega : Module.finrank K V ≤ 1 ∨ Module.finrank K V = 2 ∨ 3 ≤ Module.finrank K V)
    with h1 | h2 | h3
  · let v₀ : HeightOneSpectrum (𝓞 K) := Classical.arbitrary _
    have hQv := Nondegenerate.atFinitePlace hQ v₀
    have hani_v : (Q.atFinitePlace v₀).Anisotropic :=
      ((Q.atFinitePlace v₀).anisotropic_formClass hQv).mp
        (RegularFormClass.anisotropic_of_rank_le_one (by simp [h1]))
    exact absurd hani_v ((isLocallyIsotropic_iff Q).mp hloc |>.1 v₀)
  · have hwitt_loc : WittRing.globalToLocal K (wittClass (formClass Q hQ)) = 0 := by
      rw [WittRing.globalToLocal_wittClass_formClass]
      refine Prod.ext (funext fun v ↦ ?_) (funext fun w ↦ ?_)
      · dsimp only
        have hQv := Nondegenerate.atFinitePlace hQ v
        have hhyp := RegularFormClass.eq_hyperbolicClass_of_rank_eq_two_of_not_anisotropic
          (c := formClass (Q.atFinitePlace v) hQv) (by simp [h2])
          (by rw [anisotropic_formClass]; exact ((isLocallyIsotropic_iff Q).mp hloc).1 v)
        rw [hhyp, wittClass_hyperbolicClass, Prod.fst_zero, Pi.zero_apply]
      · dsimp only
        have hQw := Nondegenerate.atRealPlace hQ w
        have hhyp := RegularFormClass.eq_hyperbolicClass_of_rank_eq_two_of_not_anisotropic
          (c := formClass (Q.atRealPlace w) hQw) (by simp [h2])
          (by rw [anisotropic_formClass]; exact ((isLocallyIsotropic_iff Q).mp hloc).2 w)
        rw [hhyp, wittClass_hyperbolicClass, Prod.snd_zero, Pi.zero_apply]
    exact not_anisotropic_of_wittClass_formClass_eq_zero hQ (by omega)
      ((WittRing.globalToLocal_eq_zero_iff_eq_zero _).mp hwitt_loc)
  · obtain ⟨⟨n, a⟩, hp⟩ := exists_presentedForm_equivalent Q hQ
    have hn : 3 ≤ n := by
      have hfin := hp.some.toLinearEquiv.finrank_eq
      dsimp only at hfin
      rw [Module.finrank_fin_fun] at hfin
      omega
    have hloc_p : (presentedForm ⟨n, a⟩).IsLocallyIsotropic :=
      (LocallyEquivalent.of_equivalent hp).isLocallyIsotropic_iff.mp hloc
    rw [hp.anisotropic_iff]
    have : Small.{0} K := Module.Finite.small.{0} ℚ K
    let K₀ := Shrink.{0} K
    let e : K₀ ≃+* K := Shrink.ringEquiv K
    have : NumberField K₀ := .of_ringEquiv K K₀ e.symm
    let p₀ : RegularFormPresentation K₀ := ⟨n, fun i ↦ Units.map (e.symm : K →* K₀) (a i)⟩
    have hani_iff : (presentedForm ⟨n, a⟩).Anisotropic ↔ (presentedForm p₀).Anisotropic := by
      rw [presentedForm_eq_weightedSumSquares_coe, presentedForm_eq_weightedSumSquares_coe]
      exact anisotropic_weightedSumSquares_congr_ringEquiv e.symm (fun i ↦ (a i : K))
    rw [hani_iff]
    refine not_anisotropic_of_isLocallyIsotropic_of_three_le_finrank (presentedForm p₀)
      (by simpa [p₀, Module.finrank_fin_fun] using hn)
      ((isLocallyIsotropic_iff _).mpr ⟨fun v₀ ↦ ?_, fun w₀ ↦ ?_⟩)
    · let v : HeightOneSpectrum (𝓞 K) :=
        HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) v₀
      have hvw : v.asIdeal = Ideal.map (RingOfIntegers.mapRingEquiv e) v₀.asIdeal :=
        asIdeal_equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) v₀
      have he_val (y : K₀) : v.valuation K (e y) = v₀.valuation K₀ y := by
        simpa using valuation_ringEquivOfRingEquiv (K := K₀) (K' := K)
          (RingOfIntegers.mapRingEquiv e) hvw y
      let E : v₀.adicCompletion K₀ ≃+* v.adicCompletion K := adicCompletionCongr v₀ v e he_val
      have hv := ((isLocallyIsotropic_iff _).mp hloc_p).1 v
      rw [presentedForm_eq_weightedSumSquares_coe,
        Equivalent.anisotropic_iff ⟨atFinitePlaceWeightedSumSquares v _⟩] at hv
      rw [presentedForm_eq_weightedSumSquares_coe,
        Equivalent.anisotropic_iff ⟨atFinitePlaceWeightedSumSquares v₀ _⟩]
      have hweights : (fun i ↦ E (algebraMap K₀ (v₀.adicCompletion K₀) (p₀.2 i : K₀))) =
          fun i ↦ algebraMap K (v.adicCompletion K) (a i : K) := by
        funext i
        simp [E, p₀, adicCompletionCongr_algebraMap]
      rwa [anisotropic_weightedSumSquares_congr_ringEquiv E, hweights]
    · let w : {w : InfinitePlace K // w.IsReal} := realEquivOfRingEquiv e w₀
      have hw := ((isLocallyIsotropic_iff _).mp hloc_p).2 w
      rw [presentedForm_eq_weightedSumSquares_coe,
        Equivalent.anisotropic_iff ⟨atRealPlaceWeightedSumSquares w _⟩] at hw
      rw [presentedForm_eq_weightedSumSquares_coe,
        Equivalent.anisotropic_iff ⟨atRealPlaceWeightedSumSquares w₀ _⟩]
      have hweights : (fun i ↦ embedding_of_isReal w₀.2 (p₀.2 i : K₀)) =
          fun i ↦ embedding_of_isReal w.2 (a i : K) := by
        funext i
        simp [w, p₀]
      rwa [hweights]

/-- **Full Hasse–Minkowski isotropy equivalence** over an arbitrary number field `K : Type*`: a
quadratic form on a finite-dimensional `K`-vector space is locally isotropic if and only if it is
globally isotropic. -/
theorem isLocallyIsotropic_iff_not_anisotropic
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Q : _root_.QuadraticForm K V) :
    Q.IsLocallyIsotropic ↔ ¬ Q.Anisotropic :=
  ⟨not_anisotropic_of_isLocallyIsotropic Q, Q.isLocallyIsotropic_of_not_anisotropic⟩

/-- **Hasse–Minkowski scalar representation theorem for units**: a nondegenerate quadratic form `Q`
on a finite-dimensional space over an arbitrary number field `K : Type*` represents a unit `c : Kˣ`
globally if and only if `Q` locally represents `c` at every finite and real place of `K`. -/
theorem mem_unitValueSet_iff_locallyRepresentsScalar
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {Q : _root_.QuadraticForm K V} (hQ : Q.Nondegenerate) (c : Kˣ) :
    c ∈ Q.unitValueSet ↔ Q.LocallyRepresentsScalar (c : K) := by
  refine ⟨fun h ↦ LocallyRepresentsScalar.of_represents (mem_unitValueSet.mp h), fun hloc ↦ ?_⟩
  rw [mem_unitValueSet_iff_not_anisotropic_prod Q hQ c,
    Equivalent.anisotropic_iff ⟨IsometryEquiv.prodComm _ _⟩]
  exact not_anisotropic_of_isLocallyIsotropic _ hloc.isLocallyIsotropic_smul_sq_prod

/-- **Hasse–Minkowski scalar representation theorem**: a nondegenerate quadratic form `Q` on a
finite-dimensional space over `K : Type*` represents a scalar `a : K` globally if and only if it
locally represents `a` at every finite and real place of `K`. -/
theorem represents_iff_locallyRepresentsScalar
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {Q : _root_.QuadraticForm K V} (hQ : Q.Nondegenerate) (a : K) :
    QuadraticMap.Represents Q a ↔ Q.LocallyRepresentsScalar a := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨fun h ↦ LocallyRepresentsScalar.of_represents h, fun _ ↦ represents_zero Q⟩
  · simpa using mem_unitValueSet_iff_locallyRepresentsScalar hQ (Units.mk0 a ha)

end GlobalEquivalenceAndIsotropy

/-! ### 5. Concrete non-vacuity and sharpness witnesses over `ℚ` -/

section RatWitnesses

/-- Preferred `ℚ`-algebra structure on the `v`-adic completion `v.adicCompletion ℚ` (matching
`Padic.adicCompletionEquiv` over the generic `CharZero` algebra). -/
noncomputable local instance (priority := high) instAlgebraRatAdicCompletion
    (v : HeightOneSpectrum (𝓞 ℚ)) : Algebra ℚ (v.adicCompletion ℚ) :=
  instAlgebraAdicCompletion (𝓞 ℚ) ℚ v

private noncomputable def padicRingEquiv (p : Nat.Primes) [Fact p.1.Prime] :
    ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p).adicCompletion ℚ ≃+* ℚ_[p.1] :=
  (Padic.adicCompletionEquiv (𝓞 ℚ) p).symm.toAlgEquiv.toRingEquiv

private lemma formClass_weightedSumSquares_rat {n : ℕ} (w : Fin n → ℚˣ)
    {c : Fin n → ℚ} (hc : (fun i ↦ (w i : ℚ)) = c)
    (h : (weightedSumSquares ℚ c).Nondegenerate) :
    formClass (weightedSumSquares ℚ c) h = Quotient.mk (regularFormSetoid ℚ) ⟨n, w⟩ := by
  refine formClass_mk _ h ⟨n, w⟩ ?_
  rw [presentedForm_eq_weightedSumSquares_coe, hc]
  exact Equivalent.refl _

/-- The regular rational quaternary form `⟨1, 1, 1, -1⟩` has the same Witt class in `WittRing ℚ`
as `⟨1, 1⟩`, yet differs in Witt class from `⟨1, -1⟩` and is not globally isometric to `⟨1, 1⟩`. -/
theorem wittClass_four_three_one_neg_one_eq :
    let h₄ : (weightedSumSquares ℚ ![(1 : ℚ), 1, 1, -1]).Nondegenerate :=
      nondegenerate_weightedSumSquares fun i ↦
        isRegular_iff_ne_zero.mpr (by fin_cases i <;> norm_num)
    let h₂ : (weightedSumSquares ℚ ![(1 : ℚ), 1]).Nondegenerate :=
      nondegenerate_weightedSumSquares fun i ↦
        isRegular_iff_ne_zero.mpr (by fin_cases i <;> norm_num)
    let hₕ : (weightedSumSquares ℚ ![(1 : ℚ), -1]).Nondegenerate :=
      nondegenerate_weightedSumSquares fun i ↦
        isRegular_iff_ne_zero.mpr (by fin_cases i <;> norm_num)
    wittClass (formClass (weightedSumSquares ℚ ![(1 : ℚ), 1, 1, -1]) h₄) =
        wittClass (formClass (weightedSumSquares ℚ ![(1 : ℚ), 1]) h₂) ∧
      wittClass (formClass (weightedSumSquares ℚ ![(1 : ℚ), 1, 1, -1]) h₄) ≠
        wittClass (formClass (weightedSumSquares ℚ ![(1 : ℚ), -1]) hₕ) ∧
      ¬ (weightedSumSquares ℚ ![(1 : ℚ), 1, 1, -1]).Equivalent
        (weightedSumSquares ℚ ![(1 : ℚ), 1]) := by
  intro h₄ h₂ hₕ
  have hfc₄ : formClass (weightedSumSquares ℚ ![(1 : ℚ), 1, 1, -1]) h₄ =
      Quotient.mk (regularFormSetoid ℚ) ⟨2, ![1, 1]⟩ + hyperbolicClass ℚ := by
    rw [hyperbolicClass_def, RegularFormClass.mk_add_mk, RegularFormPresentation.append_def]
    exact formClass_weightedSumSquares_rat _ (by funext i; fin_cases i <;> decide) h₄
  have hfc₂ : formClass (weightedSumSquares ℚ ![(1 : ℚ), 1]) h₂ =
      Quotient.mk (regularFormSetoid ℚ) ⟨2, ![1, 1]⟩ :=
    formClass_weightedSumSquares_rat _ (by funext i; fin_cases i <;> simp) h₂
  have hfcₕ : formClass (weightedSumSquares ℚ ![(1 : ℚ), -1]) hₕ = hyperbolicClass ℚ := by
    rw [hyperbolicClass_def]
    exact formClass_weightedSumSquares_rat _ (by funext i; fin_cases i <;> simp) hₕ
  refine ⟨by rw [hfc₄, hfc₂, map_add, wittClass_hyperbolicClass, add_zero], ?_,
    fun heq ↦ by simpa using heq.some.toLinearEquiv.finrank_eq⟩
  rw [hfc₄, hfcₕ, map_add, wittClass_hyperbolicClass, add_zero]
  intro heq
  have han0 := wittClass_eq_zero_iff.mp heq
  rw [RegularFormClass.anisotropicPart_eq_self
    ((RegularFormClass.anisotropic_mk _).mpr anisotropic_presentedForm_one_one)] at han0
  simpa using congrArg RegularFormClass.rank han0

/-- The quaternary forms `⟨1, 1, 1, 1⟩` and `⟨1, 1, -1, -1⟩` over `ℚ` share the same rank (`4`)
and trivial global discriminant (`0`), yet have distinct Witt classes and are not globally
isometric. -/
theorem not_equivalent_four_ones_two_ones_two_neg_ones :
    let h₁ : (weightedSumSquares ℚ ![(1 : ℚ), 1, 1, 1]).Nondegenerate :=
      nondegenerate_weightedSumSquares fun i ↦
        isRegular_iff_ne_zero.mpr (by fin_cases i <;> norm_num)
    let h₂ : (weightedSumSquares ℚ ![(1 : ℚ), 1, -1, -1]).Nondegenerate :=
      nondegenerate_weightedSumSquares fun i ↦
        isRegular_iff_ne_zero.mpr (by fin_cases i <;> norm_num)
    RegularFormClass.discr (formClass (weightedSumSquares ℚ ![(1 : ℚ), 1, 1, 1]) h₁) =
        RegularFormClass.discr (formClass (weightedSumSquares ℚ ![(1 : ℚ), 1, -1, -1]) h₂) ∧
      wittClass (formClass (weightedSumSquares ℚ ![(1 : ℚ), 1, 1, 1]) h₁) ≠
        wittClass (formClass (weightedSumSquares ℚ ![(1 : ℚ), 1, -1, -1]) h₂) ∧
      ¬ (weightedSumSquares ℚ ![(1 : ℚ), 1, 1, 1]).Equivalent
        (weightedSumSquares ℚ ![(1 : ℚ), 1, -1, -1]) := by
  intro h₁ h₂
  have hfc₁ : formClass (weightedSumSquares ℚ ![(1 : ℚ), 1, 1, 1]) h₁ =
      Quotient.mk (regularFormSetoid ℚ) ⟨4, ![1, 1, 1, 1]⟩ :=
    formClass_weightedSumSquares_rat _ (by funext i; fin_cases i <;> simp) h₁
  have hfc₂ : formClass (weightedSumSquares ℚ ![(1 : ℚ), 1, -1, -1]) h₂ =
      Quotient.mk (regularFormSetoid ℚ) ⟨4, ![1, 1, -1, -1]⟩ :=
    formClass_weightedSumSquares_rat _ (by funext i; fin_cases i <;> simp) h₂
  have hwitt_ne : wittClass (formClass (weightedSumSquares ℚ ![(1 : ℚ), 1, 1, 1]) h₁) ≠
      wittClass (formClass (weightedSumSquares ℚ ![(1 : ℚ), 1, -1, -1]) h₂) := by
    intro hw
    have hsig := congrArg WittRing.signature hw
    rw [WittRing.signature_wittClass, WittRing.signature_wittClass, hfc₁, hfc₂] at hsig
    have hs1 : RegularFormClass.signature
        (Quotient.mk (regularFormSetoid ℚ) ⟨4, ![1, 1, 1, 1]⟩) = 4 := by
      rw [RegularFormClass.mk_succ_eq_mk_rankOne_add (n := 3), RegularFormClass.signature_add,
        RegularFormClass.mk_succ_eq_mk_rankOne_add (n := 2), RegularFormClass.signature_add,
        RegularFormClass.mk_succ_eq_mk_rankOne_add (n := 1), RegularFormClass.signature_add]
      have ht : (fun i : Fin 1 ↦ (![(1 : ℚˣ), 1, 1, 1] i.succ.succ.succ : ℚˣ)) = fun _ ↦ 1 := by
        funext i; fin_cases i; rfl
      rw [ht]
      repeat rw [RegularFormClass.signature_mk_rankOne]
      norm_num
    have hs2 : RegularFormClass.signature
        (Quotient.mk (regularFormSetoid ℚ) ⟨4, ![1, 1, -1, -1]⟩) = 0 := by
      rw [RegularFormClass.mk_succ_eq_mk_rankOne_add (n := 3), RegularFormClass.signature_add,
        RegularFormClass.mk_succ_eq_mk_rankOne_add (n := 2), RegularFormClass.signature_add,
        RegularFormClass.mk_succ_eq_mk_rankOne_add (n := 1), RegularFormClass.signature_add]
      have ht : (fun i : Fin 1 ↦ (![(1 : ℚˣ), 1, -1, -1] i.succ.succ.succ : ℚˣ)) =
          fun _ ↦ -1 := by
        funext i; fin_cases i; rfl
      rw [ht]
      repeat rw [RegularFormClass.signature_mk_rankOne]
      norm_num
    omega
  refine ⟨?_, hwitt_ne,
    fun heq ↦ hwitt_ne (congrArg wittClass ((formClass_eq_iff _ h₁ _ h₂).mpr heq))⟩
  rw [hfc₁, hfc₂, RegularFormClass.discr_mk, RegularFormClass.discr_mk, Fin.prod_univ_four,
    Fin.prod_univ_four]
  simp

/-- **Sharpness of real places in Weak Hasse–Minkowski**: the quaternary forms `⟨1, 1, 1, 1⟩` and
`⟨-1, -1, -1, -1⟩` over `ℚ` are isometric at **every** finite place `v` of `ℚ` (including `p = 2`),
because both have rank `4`, trivial discriminant, and finite Hasse sign `(-1, -1)_v ^ 6 = 1`. -/
theorem equivalent_atFinitePlace_four_ones_four_neg_ones (v : HeightOneSpectrum (𝓞 ℚ)) :
    (atFinitePlace (weightedSumSquares ℚ ![(1 : ℚ), 1, 1, 1]) v).Equivalent
      (atFinitePlace (weightedSumSquares ℚ ![(-1 : ℚ), -1, -1, -1]) v) := by
  have h₁ : (weightedSumSquares ℚ ![(1 : ℚ), 1, 1, 1]).Nondegenerate :=
    nondegenerate_weightedSumSquares fun i ↦
      isRegular_iff_ne_zero.mpr (by fin_cases i <;> norm_num)
  have h₂ : (weightedSumSquares ℚ ![(-1 : ℚ), -1, -1, -1]).Nondegenerate :=
    nondegenerate_weightedSumSquares fun i ↦
      isRegular_iff_ne_zero.mpr (by fin_cases i <;> norm_num)
  have hw₁ : (fun i : Fin 4 ↦ ((![(1 : ℚˣ), 1, 1, 1] i : ℚˣ) : ℚ)) = ![(1 : ℚ), 1, 1, 1] := by
    funext i; fin_cases i <;> simp
  have hw₂ : (fun i : Fin 4 ↦ ((![(-1 : ℚˣ), -1, -1, -1] i : ℚˣ) : ℚ)) =
      ![(-1 : ℚ), -1, -1, -1] := by
    funext i; fin_cases i <;> simp
  rw [equivalent_atFinitePlace_iff_finrank_eq_and_discr_eq_and_finiteHasse_eq _ h₁ _ h₂ v]
  refine ⟨rfl, ?_, ?_⟩
  · rw [formClass_weightedSumSquares_rat _ hw₁ h₁, formClass_weightedSumSquares_rat _ hw₂ h₂,
      RegularFormClass.discr_mk, RegularFormClass.discr_mk, Fin.prod_univ_four, Fin.prod_univ_four]
    simp
  · rw [finiteHasse_eq_prod_hilbertSymbol _ h₁ (by rw [hw₁]; exact Equivalent.refl _) v,
      finiteHasse_eq_prod_hilbertSymbol _ h₂ (by rw [hw₂]; exact Equivalent.refl _) v]
    have hconst₁ (i j : Fin 4) :
        hilbertSymbol (v.unitAtFinitePlace (![(1 : ℚˣ), 1, 1, 1] i))
          (v.unitAtFinitePlace (![(1 : ℚˣ), 1, 1, 1] j)) = 1 := by
      fin_cases i <;> fin_cases j <;> simp
    let s : ℤˣ := hilbertSymbol (v.unitAtFinitePlace (-1)) (v.unitAtFinitePlace (-1))
    have hconst₂ (i j : Fin 4) :
        hilbertSymbol (v.unitAtFinitePlace (![(-1 : ℚˣ), -1, -1, -1] i))
          (v.unitAtFinitePlace (![(-1 : ℚˣ), -1, -1, -1] j)) = s := by
      fin_cases i <;> fin_cases j <;> rfl
    simp only [hconst₁, hconst₂, Finset.prod_const_one, Finset.prod_const]
    rw [Fin.prod_univ_four, ← pow_add, ← pow_add, ← pow_add]
    have hc : (Finset.Ioi (0 : Fin 4)).card + (Finset.Ioi (1 : Fin 4)).card +
        (Finset.Ioi (2 : Fin 4)).card + (Finset.Ioi (3 : Fin 4)).card = 6 := by decide
    rw [hc, show (6 : ℕ) = 2 * 3 from rfl, pow_mul, Int.units_sq, one_pow]

/-- Despite being isometric at every finite place of `ℚ`, `⟨1, 1, 1, 1⟩` and `⟨-1, -1, -1, -1⟩` are
not globally isometric over `ℚ` (separated at the unique real place). -/
theorem not_equivalent_four_ones_four_neg_ones :
    ¬ (weightedSumSquares ℚ ![(1 : ℚ), 1, 1, 1]).Equivalent
      (weightedSumSquares ℚ ![(-1 : ℚ), -1, -1, -1]) := by
  intro ⟨e⟩
  have hval := e.symm.map_app ![1, 0, 0, 0]
  have hrhs : weightedSumSquares ℚ ![(-1 : ℚ), -1, -1, -1] ![1, 0, 0, 0] = -1 := by
    rw [weightedSumSquares_apply, Fin.sum_univ_four]; norm_num [Fin.val_succ]
  have hpos : (0 : ℚ) ≤ weightedSumSquares ℚ ![(1 : ℚ), 1, 1, 1] (e.symm ![1, 0, 0, 0]) := by
    rw [weightedSumSquares_apply]
    exact Finset.sum_nonneg fun i _ ↦ by
      fin_cases i <;> exact mul_nonneg (by norm_num) (mul_self_nonneg _)
  linarith

private lemma anisotropic_sharpnessRankFourFormRat_iff_hilbertSymbol (p : Nat.Primes)
    [Fact p.1.Prime] :
    (sharpnessRankFourFormRat.atFinitePlace
      ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p)).Anisotropic ↔
      hilbertSymbol (Units.mk0 (2 : ℚ_[p.1]) two_ne_zero)
        (Units.mk0 (-3 : ℚ_[p.1]) (by norm_num)) = -1 := by
  let v := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p
  let K := v.adicCompletion ℚ
  let a : Kˣ := Units.mk0 2 two_ne_zero
  let b : Kˣ := Units.mk0 (-3) (neg_ne_zero.mpr three_ne_zero)
  have hcoeff : (fun i : Fin 4 ↦ algebraMap ℚ K (![(1 : ℚ), -2, 3, -6] i)) =
      ![(1 : K), -(a : K), -(b : K), (a : K) * b] := by
    funext i; fin_cases i <;> simp [a, b]; ring
  have hani_eq : (sharpnessRankFourFormRat.atFinitePlace v).Anisotropic ↔
      (weightedSumSquares K fun i ↦ algebraMap ℚ K (![(1 : ℚ), -2, 3, -6] i)).Anisotropic := by
    rw [sharpnessRankFourFormRat_def]
    exact Equivalent.anisotropic_iff ⟨atFinitePlaceWeightedSumSquares v ![(1 : ℚ), -2, 3, -6]⟩
  rw [hani_eq, hcoeff, ← (_root_.QuaternionAlgebra.equivalent_normForm_weightedSumSquares
      (a : K) (b : K)).anisotropic_iff, ← TauCeti.anisotropic_pfisterFormClass_two_iff a b,
    TauCeti.anisotropic_pfisterFormClass_two_iff_hilbertSymbol_eq_neg_one a b,
    ← hilbertSymbol_units_map_ringEquiv (padicRingEquiv p)]
  have ha_eq : Units.map (padicRingEquiv p : K →* ℚ_[p.1]) a =
      Units.mk0 (2 : ℚ_[p.1]) two_ne_zero := by ext; simp [padicRingEquiv, a, map_ofNat]
  have hb_eq : Units.map (padicRingEquiv p : K →* ℚ_[p.1]) b =
      Units.mk0 (-3 : ℚ_[p.1]) (by norm_num) := by ext; simp [padicRingEquiv, b, map_ofNat]
  rw [ha_eq, hb_eq]

/-- `sharpnessRankFourFormRat` (`⟨1, -2, 3, -6⟩`) is locally isotropic at every finite place `v` of
`ℚ` away from `2` and `3`. -/
theorem not_anisotropic_sharpnessRankFourFormRat_atFinitePlace_of_ne
    (v : HeightOneSpectrum (𝓞 ℚ))
    (hv2 : (Rat.HeightOneSpectrum.primesEquiv v).1 ≠ 2)
    (hv3 : (Rat.HeightOneSpectrum.primesEquiv v).1 ≠ 3) :
    ¬ (sharpnessRankFourFormRat.atFinitePlace v).Anisotropic := by
  obtain ⟨p, rfl⟩ := Rat.HeightOneSpectrum.primesEquiv.symm.surjective v
  simp only [Equiv.apply_symm_apply] at hv2 hv3
  let _ : Fact p.1.Prime := ⟨p.2⟩
  rw [anisotropic_sharpnessRankFourFormRat_iff_hilbertSymbol p]
  have hm : ¬ (p.1 : ℤ) ∣ (2 : ℤ) := fun hdvd ↦ by
    have hle : p.1 ≤ 2 := by exact_mod_cast Int.le_of_dvd (by norm_num) hdvd
    have hp2 := p.2.two_le; omega
  have hn : ¬ (p.1 : ℤ) ∣ (-3 : ℤ) := by
    rw [dvd_neg]; intro hdvd
    rcases (Nat.dvd_prime Nat.prime_three).mp (Int.ofNat_dvd.mp hdvd) with h1 | h3
    · exact p.2.ne_one h1
    · exact hv3 h3
  have h1 := TauCeti.Padic.hilbertSymbol_intCast_intCast_eq_one hv2 hm hn
  simp only [Int.cast_ofNat, Int.cast_neg] at h1
  rw [h1]; decide

/-- Exact finite-place anisotropy locus of `sharpnessRankFourFormRat` (`⟨1, -2, 3, -6⟩`): its
localization at `v : HeightOneSpectrum (𝓞 ℚ)` is anisotropic if and only if `v` lies over `2` or
`3` (illustrating Hilbert reciprocity `(-1)_2 · (-1)_3 = +1` for `(2, -3)_ℚ`). -/
theorem anisotropic_sharpnessRankFourFormRat_atFinitePlace_iff (v : HeightOneSpectrum (𝓞 ℚ)) :
    (sharpnessRankFourFormRat.atFinitePlace v).Anisotropic ↔
      (Rat.HeightOneSpectrum.primesEquiv v).1 = 2 ∨
        (Rat.HeightOneSpectrum.primesEquiv v).1 = 3 := by
  refine ⟨fun hani ↦ by
    by_contra hne; push Not at hne
    exact not_anisotropic_sharpnessRankFourFormRat_atFinitePlace_of_ne v hne.1 hne.2 hani, ?_⟩
  rintro (hv2 | hv3)
  · obtain ⟨p, rfl⟩ := Rat.HeightOneSpectrum.primesEquiv.symm.surjective v
    simp only [Equiv.apply_symm_apply] at hv2
    have hp2 : p = ⟨2, Nat.prime_two⟩ := Subtype.ext hv2
    subst hp2
    rw [anisotropic_sharpnessRankFourFormRat_iff_hilbertSymbol ⟨2, Nat.prime_two⟩]
    have hfactor : Units.mk0 (-3 : ℚ_[2]) (by norm_num) =
        (-1 : ℚ_[2]ˣ) * Units.mk0 (3 : ℚ_[2]) (by norm_num) := by ext; norm_num
    have h2m1 : hilbertSymbol (Units.mk0 (2 : ℚ_[2]) two_ne_zero) (-1) = 1 := by
      rw [hilbertSymbol_comm]; exact (hilbertSymbol_eq_one_iff _ _).mpr ⟨1, 1, by norm_num⟩
    have h23 : hilbertSymbol (Units.mk0 (2 : ℚ_[2]) two_ne_zero)
        (Units.mk0 (3 : ℚ_[2]) (by norm_num)) = -1 := by
      apply Units.ext
      have hχ := TauCeti.coe_hilbertSymbol_two_natCast_padicTwo (n := 3) (by decide)
      simpa using hχ.trans (by decide : (ZMod.χ₈ 3 : ℤ) = -1)
    rw [hfactor, hilbertSymbol_mul_right two_ne_zero, h2m1, h23, one_mul]
  · exact anisotropic_sharpnessRankFourFormRat_atFinitePlace v hv3

end RatWitnesses

end QuadraticForm
