/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Determinant.Orientation.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.LinearAlgebra.Ray

/-!
# Four-Term Exact Sequence Orientations and the `TauCeti.detLineFourTermEquiv` Bridge

For a four-term exact sequence $0 \to A \xrightarrow{f} B \xrightarrow{g} C \xrightarrow{h} D \to 0$
of finite-dimensional vector spaces over a strictly linearly ordered field $K$, splicing through the
image $\mathrm{im}(g)$ yields a well-defined orientation comparison sign
$\sigma_{f, g, h}(o_A, o_B, o_C, o_D) \in \mathbb{Z}^\times$ (`PaperLib.Orientation.fourTermSign`)
and unique induced fourth orientation `PaperLib.Orientation.ofFourTerm`, bridged directly to
`TauCeti.detLineFourTermEquiv` via `PaperLib.Orientation.rayOfNeZero_detLineFourTermEquiv_tmul` and
`PaperLib.Orientation.fourTermSign_eq_one_iff_sameRay_detLineFourTermEquiv`. All results are proved
unconditionally under standard Lean axioms.

## Main declarations

- `PaperLib.Orientation.fourTerm_finrank_range_add_eq`,
  `PaperLib.Orientation.fourTerm_add_finrank_range_eq`: dimension identities across the image
  splice $\mathrm{im}(g)$.
- `PaperLib.Orientation.fourTerm_relSign_mul_eq`, `PaperLib.Orientation.fourTermSign`,
  `PaperLib.Orientation.ofFourTerm`: four-term exact sequence splicing sign cancellation, relative
  sign, and induced orientation.
- `PaperLib.Orientation.rayOfNeZero_detLineFourTermEquiv_tmul`,
  `PaperLib.Orientation.fourTermSign_eq_one_iff_sameRay_detLineFourTermEquiv`,
  `PaperLib.Orientation.fourTermSign_eq_one_iff_forall_sameRay_detLineFourTermEquiv`,
  `PaperLib.Orientation.ofFourTerm_eq_iff_sameRay_detLineFourTermEquiv`: bridge to
  `TauCeti.detLineFourTermEquiv`.
- `PaperLib.Orientation.ratFourTermMid`, `PaperLib.Orientation.rat_fourTermSign_eq_one`,
  `PaperLib.Orientation.rat_fourTermSign_eq_neg_one`: concrete positive and negative witnesses over
  $\mathbb{Q}$.

## References

* [W. Greub, *Multilinear Algebra*][greub_1978] (1978), Springer,
  doi:10.1007/978-1-4613-9425-9.
* [F. F. Knudsen and D. Mumford, *The projectivity of the moduli space of stable curves. I:
  Preliminaries on det and Div*][knudsen_mumford_1976] (1976), Mathematica Scandinavica,
  doi:10.7146/math.scand.a-11642.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer, doi:10.1007/978-1-4613-0041-0.

## Tags

determinant line, exact sequence, four-term exact sequence, orientation, positive ray
-/

public section
noncomputable section

open Module TensorProduct

namespace PaperLib

namespace Orientation

/-! ### Four-term exact sequence orientations and the `TauCeti.detLineFourTermEquiv` bridge -/

section FourTerm

variable {K A B C D : Type*} [Field K]
  [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  [AddCommGroup C] [Module K C] [AddCommGroup D] [Module K D]
  {f : A →ₗ[K] B} {g : B →ₗ[K] C} {h : C →ₗ[K] D} {a b c d : ℕ}

private lemma coe_ιMulti_reindex_finCongr {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {m n : ℕ} (hmn : m = n) (B : Basis (Fin m) R M) :
    (exteriorPower.ιMulti R n ⇑(B.reindex (finCongr hmn)) : ExteriorAlgebra R M) =
      ExteriorAlgebra.ιMulti R m ⇑B := by
  have hcoe : ⇑(B.reindex (finCongr hmn)) = ⇑B ∘ Fin.cast hmn.symm := by funext k; simp
  rw [exteriorPower.ιMulti_apply_coe, hcoe, TauCeti.ExteriorAlgebra.ιMulti_comp_cast]

/-- Dimension identity $\dim(\mathrm{im}\,g) + \dim D = \dim C$ for an exact sequence
$B \xrightarrow{g} C \xrightarrow{h} D \to 0$. -/
theorem fourTerm_finrank_range_add_eq [FiniteDimensional K C] {r : ℕ} (hgh : Function.Exact g h)
    (hh : Function.Surjective h) (hc : finrank K C = c) (hd : finrank K D = d)
    (hr : finrank K (LinearMap.range g) = r) : r + d = c := by
  have hdim := hgh.range_subtype.finrank_eq_add (LinearMap.range g).injective_subtype hh
  omega

section FourTermFinDim

variable [FiniteDimensional K A] [FiniteDimensional K C]

/-- Dimension identity $\dim A + \dim(\mathrm{im}\,g) = \dim B$ for an exact sequence
$0 \to A \xrightarrow{f} B \xrightarrow{g} C$. -/
theorem fourTerm_add_finrank_range_eq {r : ℕ} (hf : Function.Injective f)
    (hfg : Function.Exact f g) (ha : finrank K A = a) (hb : finrank K B = b)
    (hr : finrank K (LinearMap.range g) = r) : a + r = b := by
  have : FiniteDimensional K B := TauCeti.finiteDimensional_of_exact hfg
  have hdim := hfg.rangeRestrict.finrank_eq_add hf g.surjective_rangeRestrict
  omega

/-- For nonzero $\eta_B \in \det_K B$ and $\psi_C \in (\det_K C)^*$, their image under
`TauCeti.detLineFourTermEquiv` is nonzero. -/
theorem detLineFourTermEquiv_tmul_ne_zero (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hgh : Function.Exact g h) (hh : Function.Surjective h)
    {ηB : TauCeti.detLine K B} {ψC : Dual K (TauCeti.detLine K C)} (hηB : ηB ≠ 0) (hψC : ψC ≠ 0) :
    TauCeti.detLineFourTermEquiv hf hfg hgh hh (ηB ⊗ₜ ψC) ≠ 0 :=
  (TauCeti.detLineFourTermEquiv hf hfg hgh hh).map_ne_zero_iff.2 (TauCeti.tmul_ne_zero hηB hψC)

section FourTermOrdered

variable [LinearOrder K] [IsStrictOrderedRing K]
  (hf : Function.Injective f) (hfg : Function.Exact f g)
  (hgh : Function.Exact g h) (hh : Function.Surjective h)

/-- **Image-splicing sign cancellation for four-term exact sequences**: the product in
$\mathbb{Z}^\times$ of the relative sign comparing $o_B$ with the short exact orientation of
$(o_A, o_I)$ on $0 \to A \to B \to \mathrm{im}(g) \to 0$ and the relative sign comparing $o_C$
with the short exact orientation of $(o_I, o_D)$ on $0 \to \mathrm{im}(g) \to C \to D \to 0$ is
independent of the auxiliary orientation $o_I$ on $\mathrm{im}(g)$. -/
theorem fourTerm_relSign_mul_eq [FiniteDimensional K D] {r : ℕ}
    (oA : _root_.Orientation K A (Fin a)) (oB : _root_.Orientation K B (Fin b))
    (oC : _root_.Orientation K C (Fin c)) (oD : _root_.Orientation K D (Fin d))
    (ha : finrank K A = a) (hb : finrank K B = b) (hc : finrank K C = c) (hd : finrank K D = d)
    (hr : finrank K (LinearMap.range g) = r)
    (oI oI' : _root_.Orientation K (LinearMap.range g) (Fin r)) :
    relSign oB (_root_.Orientation.reindex K B
        (finCongr (fourTerm_add_finrank_range_eq hf hfg ha hb hr))
        (_root_.Orientation.ofExact hf hfg.rangeRestrict g.surjective_rangeRestrict oA oI ha hr)) *
      relSign oC (_root_.Orientation.reindex K C
        (finCongr (fourTerm_finrank_range_add_eq hgh hh hc hd hr))
        (_root_.Orientation.ofExact (LinearMap.range g).injective_subtype hgh.range_subtype hh oI
          oD hr hd)) =
    relSign oB (_root_.Orientation.reindex K B
        (finCongr (fourTerm_add_finrank_range_eq hf hfg ha hb hr))
        (_root_.Orientation.ofExact hf hfg.rangeRestrict g.surjective_rangeRestrict oA oI' ha hr)) *
      relSign oC (_root_.Orientation.reindex K C
        (finCongr (fourTerm_finrank_range_add_eq hgh hh hc hd hr))
        (_root_.Orientation.ofExact (LinearMap.range g).injective_subtype hgh.range_subtype hh oI'
          oD hr hd)) := by
  have : FiniteDimensional K B := TauCeti.finiteDimensional_of_exact hfg
  let bI := finBasisOfFinrankEq K (LinearMap.range g) hr
  suffices ∀ x : _root_.Orientation K (LinearMap.range g) (Fin r),
      relSign oB (_root_.Orientation.reindex K B
          (finCongr (fourTerm_add_finrank_range_eq hf hfg ha hb hr))
          (_root_.Orientation.ofExact hf hfg.rangeRestrict g.surjective_rangeRestrict oA x ha hr)) *
        relSign oC (_root_.Orientation.reindex K C
          (finCongr (fourTerm_finrank_range_add_eq hgh hh hc hd hr))
          (_root_.Orientation.ofExact (LinearMap.range g).injective_subtype hgh.range_subtype hh x
            oD hr hd)) =
      relSign oB (_root_.Orientation.reindex K B
          (finCongr (fourTerm_add_finrank_range_eq hf hfg ha hb hr))
          (_root_.Orientation.ofExact hf hfg.rangeRestrict g.surjective_rangeRestrict oA
            bI.orientation ha hr)) *
        relSign oC (_root_.Orientation.reindex K C
          (finCongr (fourTerm_finrank_range_add_eq hgh hh hc hd hr))
          (_root_.Orientation.ofExact (LinearMap.range g).injective_subtype hgh.range_subtype hh
            bI.orientation oD hr hd)) by
    rw [this oI, this oI']
  intro x
  rcases bI.orientation_eq_or_eq_neg x with rfl | rfl
  · rfl
  · rw [_root_.Orientation.ofExact_neg_right, _root_.Orientation.ofExact_neg_left,
      _root_.Orientation.reindex_neg, _root_.Orientation.reindex_neg,
      relSign_neg_right_of_finrank_eq _ _ hb, relSign_neg_right_of_finrank_eq _ _ hc, neg_mul_neg]

/-- The **four-term exact sequence orientation sign**
$\sigma_{f, g, h}(o_A, o_B, o_C, o_D) \in \mathbb{Z}^\times$ comparing $(o_A, o_B, o_C, o_D)$
across $0 \to A \xrightarrow{f} B \xrightarrow{g} C \xrightarrow{h} D \to 0$ by splicing through
$\mathrm{im}(g)$. -/
def fourTermSign (oA : _root_.Orientation K A (Fin a)) (oB : _root_.Orientation K B (Fin b))
    (oC : _root_.Orientation K C (Fin c)) (oD : _root_.Orientation K D (Fin d))
    (ha : finrank K A = a) (hb : finrank K B = b) (hc : finrank K C = c) (hd : finrank K D = d) :
    ℤˣ :=
  have : FiniteDimensional K D := Module.Finite.of_surjective h hh
  let oI := (finBasis K (LinearMap.range g)).orientation
  relSign oB (_root_.Orientation.reindex K B
      (finCongr (fourTerm_add_finrank_range_eq hf hfg ha hb rfl))
      (_root_.Orientation.ofExact hf hfg.rangeRestrict g.surjective_rangeRestrict oA oI ha rfl)) *
    relSign oC (_root_.Orientation.reindex K C
      (finCongr (fourTerm_finrank_range_add_eq hgh hh hc hd rfl))
      (_root_.Orientation.ofExact (LinearMap.range g).injective_subtype hgh.range_subtype hh oI oD
        rfl hd))

/-- Definitional formula for `PaperLib.Orientation.fourTermSign`. -/
theorem fourTermSign_def [FiniteDimensional K D]
    (oA : _root_.Orientation K A (Fin a)) (oB : _root_.Orientation K B (Fin b))
    (oC : _root_.Orientation K C (Fin c)) (oD : _root_.Orientation K D (Fin d))
    (ha : finrank K A = a) (hb : finrank K B = b) (hc : finrank K C = c) (hd : finrank K D = d) :
    fourTermSign hf hfg hgh hh oA oB oC oD ha hb hc hd =
      relSign oB (_root_.Orientation.reindex K B
          (finCongr (fourTerm_add_finrank_range_eq hf hfg ha hb rfl))
          (_root_.Orientation.ofExact hf hfg.rangeRestrict g.surjective_rangeRestrict oA
            (finBasis K (LinearMap.range g)).orientation ha rfl)) *
        relSign oC (_root_.Orientation.reindex K C
          (finCongr (fourTerm_finrank_range_add_eq hgh hh hc hd rfl))
          (_root_.Orientation.ofExact (LinearMap.range g).injective_subtype hgh.range_subtype hh
            (finBasis K (LinearMap.range g)).orientation oD rfl hd)) := by
  rfl

/-- `PaperLib.Orientation.fourTermSign` may be evaluated using any auxiliary orientation `oI` of
`LinearMap.range g` of any matching index size `r`. -/
theorem fourTermSign_eq_relSign_mul [FiniteDimensional K D] {r : ℕ}
    (oA : _root_.Orientation K A (Fin a)) (oB : _root_.Orientation K B (Fin b))
    (oC : _root_.Orientation K C (Fin c)) (oD : _root_.Orientation K D (Fin d))
    (ha : finrank K A = a) (hb : finrank K B = b) (hc : finrank K C = c) (hd : finrank K D = d)
    (hr : finrank K (LinearMap.range g) = r)
    (oI : _root_.Orientation K (LinearMap.range g) (Fin r)) :
    fourTermSign hf hfg hgh hh oA oB oC oD ha hb hc hd =
      relSign oB (_root_.Orientation.reindex K B
          (finCongr (fourTerm_add_finrank_range_eq hf hfg ha hb hr))
          (_root_.Orientation.ofExact hf hfg.rangeRestrict g.surjective_rangeRestrict
            oA oI ha hr)) *
        relSign oC (_root_.Orientation.reindex K C
          (finCongr (fourTerm_finrank_range_add_eq hgh hh hc hd hr))
          (_root_.Orientation.ofExact (LinearMap.range g).injective_subtype hgh.range_subtype hh oI
            oD hr hd)) := by
  subst hr
  rw [fourTermSign_def]
  exact fourTerm_relSign_mul_eq hf hfg hgh hh oA oB oC oD ha hb hc hd rfl
    (finBasis K (LinearMap.range g)).orientation oI

/-- The unique induced orientation $\mathrm{orient}^4_{f, g, h}(o_A, o_B, o_C)$ of $D$ in an exact
sequence $0 \to A \xrightarrow{f} B \xrightarrow{g} C \xrightarrow{h} D \to 0$ satisfying
`fourTermSign hf hfg hgh hh oA oB oC oD ha hb hc hd = 1`. -/
def ofFourTerm (oA : _root_.Orientation K A (Fin a)) (oB : _root_.Orientation K B (Fin b))
    (oC : _root_.Orientation K C (Fin c))
    (ha : finrank K A = a) (hb : finrank K B = b) (hc : finrank K C = c) (hd : finrank K D = d) :
    _root_.Orientation K D (Fin d) :=
  have : FiniteDimensional K D := Module.Finite.of_surjective h hh
  let oI := _root_.Orientation.cokerOfExact hf hfg.rangeRestrict g.surjective_rangeRestrict oA
    (_root_.Orientation.reindex K B
      (finCongr (fourTerm_add_finrank_range_eq hf hfg ha hb rfl).symm) oB) ha rfl
  _root_.Orientation.cokerOfExact (LinearMap.range g).injective_subtype hgh.range_subtype hh oI
    (_root_.Orientation.reindex K C
      (finCongr (fourTerm_finrank_range_add_eq hgh hh hc hd rfl).symm) oC) rfl hd

/-- Definitional formula for `PaperLib.Orientation.ofFourTerm` via iterated cokernel orientations.
-/
theorem ofFourTerm_def [FiniteDimensional K D]
    (oA : _root_.Orientation K A (Fin a)) (oB : _root_.Orientation K B (Fin b))
    (oC : _root_.Orientation K C (Fin c))
    (ha : finrank K A = a) (hb : finrank K B = b) (hc : finrank K C = c) (hd : finrank K D = d) :
    ofFourTerm hf hfg hgh hh oA oB oC ha hb hc hd =
      _root_.Orientation.cokerOfExact (LinearMap.range g).injective_subtype hgh.range_subtype hh
        (_root_.Orientation.cokerOfExact hf hfg.rangeRestrict g.surjective_rangeRestrict oA
          (_root_.Orientation.reindex K B
            (finCongr (fourTerm_add_finrank_range_eq hf hfg ha hb rfl).symm) oB) ha rfl)
        (_root_.Orientation.reindex K C
          (finCongr (fourTerm_finrank_range_add_eq hgh hh hc hd rfl).symm) oC) rfl hd := by
  rfl

/-- **Characterization of the induced fourth orientation**: `ofFourTerm` is the unique orientation
`oD` of $D$ for which `fourTermSign` equals `1`. -/
theorem ofFourTerm_eq_iff (oA : _root_.Orientation K A (Fin a))
    (oB : _root_.Orientation K B (Fin b)) (oC : _root_.Orientation K C (Fin c))
    (oD : _root_.Orientation K D (Fin d))
    (ha : finrank K A = a) (hb : finrank K B = b) (hc : finrank K C = c) (hd : finrank K D = d) :
    ofFourTerm hf hfg hgh hh oA oB oC ha hb hc hd = oD ↔
      fourTermSign hf hfg hgh hh oA oB oC oD ha hb hc hd = 1 := by
  have : FiniteDimensional K D := Module.Finite.of_surjective h hh
  set hAB := fourTerm_add_finrank_range_eq hf hfg ha hb rfl
  set hCD := fourTerm_finrank_range_add_eq hgh hh hc hd rfl
  set oI := _root_.Orientation.cokerOfExact hf hfg.rangeRestrict g.surjective_rangeRestrict oA
    (_root_.Orientation.reindex K B (finCongr hAB.symm) oB) ha rfl
  have hAB_cancel : (finCongr hAB.symm).trans (finCongr hAB) = Equiv.refl _ := by ext; simp
  have hCD_cancel : (finCongr hCD.symm).trans (finCongr hCD) = Equiv.refl _ := by ext; simp
  have hCD_cancel' : (finCongr hCD).trans (finCongr hCD.symm) = Equiv.refl _ := by ext; simp
  rw [ofFourTerm_def, fourTermSign_eq_relSign_mul hf hfg hgh hh oA oB oC oD ha hb hc hd rfl oI]
  have hoB : _root_.Orientation.reindex K B (finCongr hAB)
      (_root_.Orientation.ofExact hf hfg.rangeRestrict g.surjective_rangeRestrict oA oI ha rfl) =
      oB := by
    rw [_root_.Orientation.ofExact_cokerOfExact, ← _root_.Orientation.reindex_trans, hAB_cancel,
      _root_.Orientation.reindex_refl]
    rfl
  rw [hoB, relSign_self, one_mul, relSign_eq_one_iff, _root_.Orientation.cokerOfExact_eq_iff]
  constructor
  · intro hC
    rw [hC, ← _root_.Orientation.reindex_trans, hCD_cancel, _root_.Orientation.reindex_refl]
    rfl
  · intro hC
    rw [hC, ← _root_.Orientation.reindex_trans, hCD_cancel', _root_.Orientation.reindex_refl]
    rfl

/-- The induced fourth orientation `PaperLib.Orientation.ofFourTerm` has four-term sign `+1`. -/
@[simp, grind =]
theorem fourTermSign_ofFourTerm (oA : _root_.Orientation K A (Fin a))
    (oB : _root_.Orientation K B (Fin b)) (oC : _root_.Orientation K C (Fin c))
    (ha : finrank K A = a) (hb : finrank K B = b) (hc : finrank K C = c) (hd : finrank K D = d) :
    fourTermSign hf hfg hgh hh oA oB oC (ofFourTerm hf hfg hgh hh oA oB oC ha hb hc hd)
      ha hb hc hd = 1 :=
  (ofFourTerm_eq_iff hf hfg hgh hh oA oB oC _ ha hb hc hd).1 rfl

/-- Reversing the first orientation negates `PaperLib.Orientation.fourTermSign`. -/
@[simp, grind =]
theorem fourTermSign_neg_first (oA : _root_.Orientation K A (Fin a))
    (oB : _root_.Orientation K B (Fin b)) (oC : _root_.Orientation K C (Fin c))
    (oD : _root_.Orientation K D (Fin d))
    (ha : finrank K A = a) (hb : finrank K B = b) (hc : finrank K C = c) (hd : finrank K D = d) :
    fourTermSign hf hfg hgh hh (-oA) oB oC oD ha hb hc hd =
      -fourTermSign hf hfg hgh hh oA oB oC oD ha hb hc hd := by
  have : FiniteDimensional K B := TauCeti.finiteDimensional_of_exact hfg
  have : FiniteDimensional K D := Module.Finite.of_surjective h hh
  rw [fourTermSign_def, fourTermSign_def, _root_.Orientation.ofExact_neg_left,
    _root_.Orientation.reindex_neg, relSign_neg_right_of_finrank_eq _ _ hb, neg_mul]

/-- Reversing the second orientation negates `PaperLib.Orientation.fourTermSign`. -/
@[simp, grind =]
theorem fourTermSign_neg_second (oA : _root_.Orientation K A (Fin a))
    (oB : _root_.Orientation K B (Fin b)) (oC : _root_.Orientation K C (Fin c))
    (oD : _root_.Orientation K D (Fin d))
    (ha : finrank K A = a) (hb : finrank K B = b) (hc : finrank K C = c) (hd : finrank K D = d) :
    fourTermSign hf hfg hgh hh oA (-oB) oC oD ha hb hc hd =
      -fourTermSign hf hfg hgh hh oA oB oC oD ha hb hc hd := by
  have : FiniteDimensional K B := TauCeti.finiteDimensional_of_exact hfg
  have : FiniteDimensional K D := Module.Finite.of_surjective h hh
  rw [fourTermSign_def, fourTermSign_def, relSign_neg_left_of_finrank_eq _ _ hb, neg_mul]

/-- Reversing the third orientation negates `PaperLib.Orientation.fourTermSign`. -/
@[simp, grind =]
theorem fourTermSign_neg_third (oA : _root_.Orientation K A (Fin a))
    (oB : _root_.Orientation K B (Fin b)) (oC : _root_.Orientation K C (Fin c))
    (oD : _root_.Orientation K D (Fin d))
    (ha : finrank K A = a) (hb : finrank K B = b) (hc : finrank K C = c) (hd : finrank K D = d) :
    fourTermSign hf hfg hgh hh oA oB (-oC) oD ha hb hc hd =
      -fourTermSign hf hfg hgh hh oA oB oC oD ha hb hc hd := by
  have : FiniteDimensional K D := Module.Finite.of_surjective h hh
  rw [fourTermSign_def, fourTermSign_def, relSign_neg_left_of_finrank_eq _ _ hc, mul_neg]

/-- Reversing the fourth orientation negates `PaperLib.Orientation.fourTermSign`. -/
@[simp, grind =]
theorem fourTermSign_neg_fourth (oA : _root_.Orientation K A (Fin a))
    (oB : _root_.Orientation K B (Fin b)) (oC : _root_.Orientation K C (Fin c))
    (oD : _root_.Orientation K D (Fin d))
    (ha : finrank K A = a) (hb : finrank K B = b) (hc : finrank K C = c) (hd : finrank K D = d) :
    fourTermSign hf hfg hgh hh oA oB oC (-oD) ha hb hc hd =
      -fourTermSign hf hfg hgh hh oA oB oC oD ha hb hc hd := by
  have : FiniteDimensional K D := Module.Finite.of_surjective h hh
  rw [fourTermSign_def, fourTermSign_def, _root_.Orientation.ofExact_neg_right,
    _root_.Orientation.reindex_neg, relSign_neg_right_of_finrank_eq _ _ hc, mul_neg]

/-- Reversing the first orientation negates `PaperLib.Orientation.ofFourTerm`. -/
@[simp, grind =]
theorem ofFourTerm_neg_first (oA : _root_.Orientation K A (Fin a))
    (oB : _root_.Orientation K B (Fin b)) (oC : _root_.Orientation K C (Fin c))
    (ha : finrank K A = a) (hb : finrank K B = b) (hc : finrank K C = c) (hd : finrank K D = d) :
    ofFourTerm hf hfg hgh hh (-oA) oB oC ha hb hc hd =
      -ofFourTerm hf hfg hgh hh oA oB oC ha hb hc hd := by
  rw [ofFourTerm_eq_iff, fourTermSign_neg_first, fourTermSign_neg_fourth, neg_neg,
    fourTermSign_ofFourTerm]

/-- Reversing the second orientation negates `PaperLib.Orientation.ofFourTerm`. -/
@[simp, grind =]
theorem ofFourTerm_neg_second (oA : _root_.Orientation K A (Fin a))
    (oB : _root_.Orientation K B (Fin b)) (oC : _root_.Orientation K C (Fin c))
    (ha : finrank K A = a) (hb : finrank K B = b) (hc : finrank K C = c) (hd : finrank K D = d) :
    ofFourTerm hf hfg hgh hh oA (-oB) oC ha hb hc hd =
      -ofFourTerm hf hfg hgh hh oA oB oC ha hb hc hd := by
  rw [ofFourTerm_eq_iff, fourTermSign_neg_second, fourTermSign_neg_fourth, neg_neg,
    fourTermSign_ofFourTerm]

/-- Reversing the third orientation negates `PaperLib.Orientation.ofFourTerm`. -/
@[simp, grind =]
theorem ofFourTerm_neg_third (oA : _root_.Orientation K A (Fin a))
    (oB : _root_.Orientation K B (Fin b)) (oC : _root_.Orientation K C (Fin c))
    (ha : finrank K A = a) (hb : finrank K B = b) (hc : finrank K C = c) (hd : finrank K D = d) :
    ofFourTerm hf hfg hgh hh oA oB (-oC) ha hb hc hd =
      -ofFourTerm hf hfg hgh hh oA oB oC ha hb hc hd := by
  rw [ofFourTerm_eq_iff, fourTermSign_neg_third, fourTermSign_neg_fourth, neg_neg,
    fourTermSign_ofFourTerm]

/-- Scaling the first orientation by a unit $u \in K^\times$ scales
`PaperLib.Orientation.ofFourTerm` by $u$. -/
@[simp]
theorem ofFourTerm_units_smul_first (u : Kˣ) (oA : _root_.Orientation K A (Fin a))
    (oB : _root_.Orientation K B (Fin b)) (oC : _root_.Orientation K C (Fin c))
    (ha : finrank K A = a) (hb : finrank K B = b) (hc : finrank K C = c) (hd : finrank K D = d) :
    ofFourTerm hf hfg hgh hh (u • oA) oB oC ha hb hc hd =
      u • ofFourTerm hf hfg hgh hh oA oB oC ha hb hc hd :=
  Module.Ray.units_smul_of_map_neg (F := (ofFourTerm hf hfg hgh hh · oB oC ha hb hc hd))
    (ofFourTerm_neg_first hf hfg hgh hh · oB oC ha hb hc hd) u oA

/-- Scaling the second orientation by a unit $u \in K^\times$ scales
`PaperLib.Orientation.ofFourTerm` by $u$. -/
@[simp]
theorem ofFourTerm_units_smul_second (u : Kˣ) (oA : _root_.Orientation K A (Fin a))
    (oB : _root_.Orientation K B (Fin b)) (oC : _root_.Orientation K C (Fin c))
    (ha : finrank K A = a) (hb : finrank K B = b) (hc : finrank K C = c) (hd : finrank K D = d) :
    ofFourTerm hf hfg hgh hh oA (u • oB) oC ha hb hc hd =
      u • ofFourTerm hf hfg hgh hh oA oB oC ha hb hc hd :=
  Module.Ray.units_smul_of_map_neg (F := (ofFourTerm hf hfg hgh hh oA · oC ha hb hc hd))
    (ofFourTerm_neg_second hf hfg hgh hh oA · oC ha hb hc hd) u oB

/-- Scaling the third orientation by a unit $u \in K^\times$ scales
`PaperLib.Orientation.ofFourTerm` by $u$. -/
@[simp]
theorem ofFourTerm_units_smul_third (u : Kˣ) (oA : _root_.Orientation K A (Fin a))
    (oB : _root_.Orientation K B (Fin b)) (oC : _root_.Orientation K C (Fin c))
    (ha : finrank K A = a) (hb : finrank K B = b) (hc : finrank K C = c) (hd : finrank K D = d) :
    ofFourTerm hf hfg hgh hh oA oB (u • oC) ha hb hc hd =
      u • ofFourTerm hf hfg hgh hh oA oB oC ha hb hc hd :=
  Module.Ray.units_smul_of_map_neg (F := (ofFourTerm hf hfg hgh hh oA oB · ha hb hc hd))
    (ofFourTerm_neg_third hf hfg hgh hh oA oB · ha hb hc hd) u oC

section FourTermDetLineBridge

variable [FiniteDimensional K B] [FiniteDimensional K D]

/-- **Signed ray bridge for `TauCeti.detLineFourTermEquiv`**: if $\eta_A, \eta_B$ represent
`toDetLineRay oA` and `toDetLineRay oB` while $\psi_C, \psi_D$ represent
`detLineDualRayEquiv oC` and `detLineDualRayEquiv oD`, then `TauCeti.detLineFourTermEquiv` maps
the ray of $\eta_B \otimes \psi_C$ to `fourTermSign` times the ray of $\eta_A \otimes \psi_D$. -/
theorem rayOfNeZero_detLineFourTermEquiv_tmul
    (oA : _root_.Orientation K A (Fin (finrank K A)))
    (oB : _root_.Orientation K B (Fin (finrank K B)))
    (oC : _root_.Orientation K C (Fin (finrank K C)))
    (oD : _root_.Orientation K D (Fin (finrank K D)))
    {ηA : TauCeti.detLine K A} (hηA : ηA ≠ 0) (hoA : rayOfNeZero K ηA hηA = toDetLineRay oA)
    {ηB : TauCeti.detLine K B} (hηB : ηB ≠ 0) (hoB : rayOfNeZero K ηB hηB = toDetLineRay oB)
    {ψC : Dual K (TauCeti.detLine K C)} (hψC : ψC ≠ 0)
    (hoC : rayOfNeZero K ψC hψC = detLineDualRayEquiv oC)
    {ψD : Dual K (TauCeti.detLine K D)} (hψD : ψD ≠ 0)
    (hoD : rayOfNeZero K ψD hψD = detLineDualRayEquiv oD) :
    rayOfNeZero K (TauCeti.detLineFourTermEquiv hf hfg hgh hh (ηB ⊗ₜ ψC))
        (detLineFourTermEquiv_tmul_ne_zero hf hfg hgh hh hηB hψC) =
      Units.map (Int.castRingHom K).toMonoidHom
        (fourTermSign hf hfg hgh hh oA oB oC oD rfl rfl rfl rfl) •
        rayOfNeZero K (ηA ⊗ₜ ψD) (TauCeti.tmul_ne_zero hηA hψD) := by
  let bA := finBasis K A
  let bI := finBasis K (LinearMap.range g)
  let bD := finBasis K D
  obtain ⟨v, bB, hv, hbB⟩ := Basis.exists_coe_eq_append_lift hf hfg.rangeRestrict
    g.surjective_rangeRestrict bA bI
  obtain ⟨z, bC, hz, hbC⟩ := Basis.exists_coe_eq_append_lift
    (LinearMap.range g).injective_subtype hgh.range_subtype hh bI bD
  have hv_sub : (LinearMap.range g).subtype ∘ ⇑bI = g ∘ v := by
    rw [← hv, ← Function.comp_assoc, ← LinearMap.coe_comp, LinearMap.subtype_comp_rangeRestrict]
  have hAB : finrank K A + finrank K (LinearMap.range g) = finrank K B :=
    fourTerm_add_finrank_range_eq hf hfg rfl rfl rfl
  have hCD : finrank K (LinearMap.range g) + finrank K D = finrank K C :=
    fourTerm_finrank_range_add_eq hgh hh rfl rfl rfl
  let bB' : Basis (Fin (finrank K B)) K B := bB.reindex (finCongr hAB)
  let bC' : Basis (Fin (finrank K C)) K C := bC.reindex (finCongr hCD)
  set β : TauCeti.detLine K B := exteriorPower.ιMulti K _ ⇑bB'
  set γ : TauCeti.detLine K C := exteriorPower.ιMulti K _ ⇑bC'
  have hβ : (β : ExteriorAlgebra K B) = ExteriorAlgebra.ιMulti K _ (Fin.append (f ∘ bA) v) := by
    rw [coe_ιMulti_reindex_finCongr, hbB]
  have hγ : (γ : ExteriorAlgebra K C) = ExteriorAlgebra.ιMulti K _ (Fin.append (g ∘ v) z) := by
    rw [coe_ιMulti_reindex_finCongr, hbC, hv_sub]
  let ξ : Dual K (TauCeti.detLine K D) := exteriorPower.alternatingMapLinearEquiv bD.det
  have hξ_ne0 : ξ ≠ 0 := exteriorPower.alternatingMapLinearEquiv.map_ne_zero_iff.2 bD.det_ne_zero
  have hξ_one : ξ (exteriorPower.ιMulti K _ (h ∘ z)) = 1 := by
    rw [hz]; simp [ξ, Basis.det_self]
  have htmul := TauCeti.detLineFourTermEquiv_tmul_eq_smul_tmul hf hfg hgh hh ⇑bA v z hβ hγ ψC hξ_one
  obtain ⟨cA, hcA, hcA_eq⟩ := ((ray_eq_iff (signBasis_smul_ιMulti_ne_zero oA bA) hηA).1
    ((toDetLineRay_eq_rayOfNeZero oA bA).symm.trans hoA.symm)).exists_pos_left
      (signBasis_smul_ιMulti_ne_zero oA bA) hηA
  obtain ⟨cB, hcB, hcB_eq⟩ := ((ray_eq_iff (signBasis_smul_ιMulti_ne_zero oB bB') hηB).1
    ((toDetLineRay_eq_rayOfNeZero oB bB').symm.trans hoB.symm)).exists_pos_left
      (signBasis_smul_ιMulti_ne_zero oB bB') hηB
  have hξ_ne : ((oD.signBasis bD : ℤ) : K) • ξ ≠ 0 :=
    smul_ne_zero (Int.cast_ne_zero.mpr (Units.ne_zero (oD.signBasis bD))) hξ_ne0
  have hξ_ray : rayOfNeZero K (((oD.signBasis bD : ℤ) : K) • ξ) hξ_ne = detLineDualRayEquiv oD := by
    conv_rhs => rw [← rayOfNeZero_signBasis_smul_det oD bD, detLineDualRayEquiv_apply]
    congr 1
    exact (map_smul exteriorPower.alternatingMapLinearEquiv _ _).symm
  obtain ⟨cD, hcD, hcD_eq⟩ := ((ray_eq_iff hξ_ne hψD).1
    (hξ_ray.trans hoD.symm)).exists_pos_left hξ_ne hψD
  have hcC : 0 < ψC (((oC.signBasis bC' : ℤ) : K) • γ) :=
    (rayOfNeZero_eq_toDetLineRay_iff_dual oC hψC hoC (signBasis_smul_ιMulti_ne_zero oC bC')).1
      (toDetLineRay_eq_rayOfNeZero oC bC').symm
  have hψC_γ : ψC γ = ((oC.signBasis bC' : ℤ) : K) * ψC (((oC.signBasis bC' : ℤ) : K) • γ) := by
    rw [map_smul, smul_eq_mul, ← mul_assoc, oC.signBasis_cast_mul_self bC', one_mul]
  have hbB₁ (i : Fin (finrank K A)) : bB (Fin.castAdd _ i) = f (bA i) := by
    simpa using congrFun hbB (Fin.castAdd _ i)
  have hbB₂ (j : Fin (finrank K (LinearMap.range g))) :
      g.rangeRestrict (bB (Fin.natAdd _ j)) = bI j := by
    simpa [Function.comp_apply, ← hv] using
      congrArg g.rangeRestrict (congrFun hbB (Fin.natAdd (finrank K A) j))
  have hbC₁ (i : Fin (finrank K (LinearMap.range g))) :
      bC (Fin.castAdd _ i) = (LinearMap.range g).subtype (bI i) := by
    simpa using congrFun hbC (Fin.castAdd _ i)
  have hbC₂ (j : Fin (finrank K D)) : h (bC (Fin.natAdd _ j)) = bD j := by
    simpa [Function.comp_apply, ← hz] using
      congrArg h (congrFun hbC (Fin.natAdd (finrank K (LinearMap.range g)) j))
  have hsign : fourTermSign hf hfg hgh hh oA oB oC oD rfl rfl rfl rfl =
      (oB.signBasis bB' * oA.signBasis bA) * (oC.signBasis bC' * oD.signBasis bD) := by
    rw [fourTermSign_eq_relSign_mul hf hfg hgh hh oA oB oC oD rfl rfl rfl rfl rfl bI.orientation,
      relSign_eq_signBasis_mul_signBasis oB _ bB', relSign_eq_signBasis_mul_signBasis oC _ bC',
      _root_.Orientation.signBasis_reindex, _root_.Orientation.signBasis_reindex,
      _root_.Orientation.signBasis_ofExact hf hfg.rangeRestrict g.surjective_rangeRestrict oA
        bI.orientation rfl rfl bA bI bB hbB₁ hbB₂,
      _root_.Orientation.signBasis_ofExact (LinearMap.range g).injective_subtype hgh.range_subtype
        hh bI.orientation oD rfl rfl bI bD bC hbC₁ hbC₂,
      _root_.Orientation.signBasis_orientation, mul_one, one_mul]
  have hsign_mul :
      ((fourTermSign hf hfg hgh hh oA oB oC oD rfl rfl rfl rfl : ℤ) : K) *
        (((oA.signBasis bA : ℤ) : K) * ((oD.signBasis bD : ℤ) : K)) =
      ((oB.signBasis bB' : ℤ) : K) * ((oC.signBasis bC' : ℤ) : K) := by
    have hu : fourTermSign hf hfg hgh hh oA oB oC oD rfl rfl rfl rfl *
        (oA.signBasis bA * oD.signBasis bD) = oB.signBasis bB' * oC.signBasis bC' := by
      rw [hsign]
      rcases Int.units_eq_one_or (oA.signBasis bA) with h1 | h1 <;>
        rcases Int.units_eq_one_or (oB.signBasis bB') with h2 | h2 <;>
        rcases Int.units_eq_one_or (oC.signBasis bC') with h3 | h3 <;>
        rcases Int.units_eq_one_or (oD.signBasis bD) with h4 | h4 <;>
        simp [h1, h2, h3, h4]
    exact_mod_cast hu
  set t₀ : TauCeti.detLine K A ⊗[K] Dual K (TauCeti.detLine K D) :=
    exteriorPower.ιMulti K _ ⇑bA ⊗ₜ ξ
  have ht₀ : t₀ ≠ 0 :=
    TauCeti.tmul_ne_zero (PaperLib.Module.Basis.exteriorPower_ιMulti_ne_zero bA) hξ_ne0
  have hLHS : TauCeti.detLineFourTermEquiv hf hfg hgh hh (ηB ⊗ₜ ψC) =
      ((cB * ψC (((oC.signBasis bC' : ℤ) : K) • γ)) *
        (((oB.signBasis bB' : ℤ) : K) * ((oC.signBasis bC' : ℤ) : K))) • t₀ := by
    rw [← hcB_eq, smul_smul, ← smul_tmul', map_smul, htmul, hψC_γ, smul_smul]
    congr 1
    ring
  have hRHS : (Units.map (Int.castRingHom K).toMonoidHom
      (fourTermSign hf hfg hgh hh oA oB oC oD rfl rfl rfl rfl) : Kˣ) • (ηA ⊗ₜ ψD) =
      ((cA * cD) * (((oB.signBasis bB' : ℤ) : K) * ((oC.signBasis bC' : ℤ) : K))) • t₀ := by
    rw [← hcA_eq, ← hcD_eq, smul_smul, smul_smul, smul_tmul_smul, Units.smul_def, smul_smul]
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      Int.coe_castRingHom]
    congr 1
    calc ((fourTermSign hf hfg hgh hh oA oB oC oD rfl rfl rfl rfl : ℤ) : K) *
            ((cA * ((oA.signBasis bA : ℤ) : K)) * (cD * ((oD.signBasis bD : ℤ) : K)))
        = (cA * cD) *
            (((fourTermSign hf hfg hgh hh oA oB oC oD rfl rfl rfl rfl : ℤ) : K) *
              (((oA.signBasis bA : ℤ) : K) * ((oD.signBasis bD : ℤ) : K))) := by ring
      _ = (cA * cD) * (((oB.signBasis bB' : ℤ) : K) * ((oC.signBasis bC' : ℤ) : K)) := by
            rw [hsign_mul]
  rw [smul_rayOfNeZero, ray_eq_iff, hLHS, hRHS,
    mul_smul (cB * ψC (((oC.signBasis bC' : ℤ) : K) • γ)), mul_smul (cA * cD)]
  have hbc0 : ((oB.signBasis bB' : ℤ) : K) * ((oC.signBasis bC' : ℤ) : K) ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr (Units.ne_zero _)) (Int.cast_ne_zero.mpr (Units.ne_zero _))
  exact (SameRay.sameRay_pos_smul_left _ (mul_pos hcB hcC)).trans_of_ne_zero
    (SameRay.sameRay_pos_smul_right _ (mul_pos hcA hcD)) (smul_ne_zero hbc0 ht₀)

/-- **Determinant-line compatibility of four-term exact sequence orientations**: for representatives
$\eta_A \in \rho_A(o_A)$, $\eta_B \in \rho_B(o_B)$, $\psi_C \in \rho_C^*(o_C)$, and
$\psi_D \in \rho_D^*(o_D)$, the four-term sign equals $+1$ iff
$\Phi_{f, g, h}(\eta_B \otimes \psi_C)$ is nonzero and lies on the same ray as
$\eta_A \otimes \psi_D$. -/
theorem fourTermSign_eq_one_iff_sameRay_detLineFourTermEquiv
    (oA : _root_.Orientation K A (Fin (finrank K A)))
    (oB : _root_.Orientation K B (Fin (finrank K B)))
    (oC : _root_.Orientation K C (Fin (finrank K C)))
    (oD : _root_.Orientation K D (Fin (finrank K D)))
    {ηA : TauCeti.detLine K A} (hηA : ηA ≠ 0) (hoA : rayOfNeZero K ηA hηA = toDetLineRay oA)
    {ηB : TauCeti.detLine K B} (hηB : ηB ≠ 0) (hoB : rayOfNeZero K ηB hηB = toDetLineRay oB)
    {ψC : Dual K (TauCeti.detLine K C)} (hψC : ψC ≠ 0)
    (hoC : rayOfNeZero K ψC hψC = detLineDualRayEquiv oC)
    {ψD : Dual K (TauCeti.detLine K D)} (hψD : ψD ≠ 0)
    (hoD : rayOfNeZero K ψD hψD = detLineDualRayEquiv oD) :
    fourTermSign hf hfg hgh hh oA oB oC oD rfl rfl rfl rfl = 1 ↔
      TauCeti.detLineFourTermEquiv hf hfg hgh hh (ηB ⊗ₜ ψC) ≠ 0 ∧
        SameRay K (TauCeti.detLineFourTermEquiv hf hfg hgh hh (ηB ⊗ₜ ψC)) (ηA ⊗ₜ ψD) := by
  have hne := detLineFourTermEquiv_tmul_ne_zero hf hfg hgh hh hηB hψC
  have hAD : ηA ⊗ₜ[K] ψD ≠ 0 := TauCeti.tmul_ne_zero hηA hψD
  have hray := rayOfNeZero_detLineFourTermEquiv_tmul hf hfg hgh hh oA oB oC oD
    hηA hoA hηB hoB hψC hoC hψD hoD
  rw [and_iff_right hne, ← ray_eq_iff hne hAD, hray]
  rcases Int.units_eq_one_or (fourTermSign hf hfg hgh hh oA oB oC oD rfl rfl rfl rfl) with hs | hs
  · simp [hs]
  · rw [hs, smul_rayOfNeZero, ray_eq_iff, Units.smul_def]
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      Int.coe_castRingHom, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    refine iff_of_false (by decide) fun h ↦ hAD ?_
    have hnt : (-1 : K) • (ηA ⊗ₜ[K] ψD) ≠ 0 := smul_ne_zero (neg_ne_zero.mpr one_ne_zero) hAD
    obtain ⟨r₁, r₂, hr₁, hr₂, heq⟩ := h.exists_pos hnt hAD
    have hsum : (r₁ + r₂) • (ηA ⊗ₜ[K] ψD) = 0 := by
      rw [add_smul, ← heq, smul_smul, ← add_smul, mul_neg_one, add_neg_cancel, zero_smul]
    simpa [(add_pos hr₁ hr₂).ne'] using congrArg ((r₁ + r₂)⁻¹ • ·) hsum

/-- Universal form of `PaperLib.Orientation.fourTermSign_eq_one_iff_sameRay_detLineFourTermEquiv`
over all representatives $\eta_A \in \rho_A(o_A)$ and $\psi_D \in \rho_D^*(o_D)$. -/
theorem fourTermSign_eq_one_iff_forall_sameRay_detLineFourTermEquiv
    (oA : _root_.Orientation K A (Fin (finrank K A)))
    (oB : _root_.Orientation K B (Fin (finrank K B)))
    (oC : _root_.Orientation K C (Fin (finrank K C)))
    (oD : _root_.Orientation K D (Fin (finrank K D)))
    {ηB : TauCeti.detLine K B} (hηB : ηB ≠ 0) (hoB : rayOfNeZero K ηB hηB = toDetLineRay oB)
    {ψC : Dual K (TauCeti.detLine K C)} (hψC : ψC ≠ 0)
    (hoC : rayOfNeZero K ψC hψC = detLineDualRayEquiv oC) :
    fourTermSign hf hfg hgh hh oA oB oC oD rfl rfl rfl rfl = 1 ↔
      ∀ (ηA : TauCeti.detLine K A) (hηA : ηA ≠ 0), rayOfNeZero K ηA hηA = toDetLineRay oA →
        ∀ (ψD : Dual K (TauCeti.detLine K D)) (hψD : ψD ≠ 0),
          rayOfNeZero K ψD hψD = detLineDualRayEquiv oD →
            TauCeti.detLineFourTermEquiv hf hfg hgh hh (ηB ⊗ₜ ψC) ≠ 0 ∧
              SameRay K (TauCeti.detLineFourTermEquiv hf hfg hgh hh (ηB ⊗ₜ ψC)) (ηA ⊗ₜ ψD) := by
  refine ⟨fun h1 ηA hηA hoA ψD hψD hoD ↦
    (fourTermSign_eq_one_iff_sameRay_detLineFourTermEquiv hf hfg hgh hh oA oB oC oD
      hηA hoA hηB hoB hψC hoC hψD hoD).1 h1, fun hall ↦ ?_⟩
  exact (fourTermSign_eq_one_iff_sameRay_detLineFourTermEquiv hf hfg hgh hh oA oB oC oD
    (toDetLineRay oA).someVector_ne_zero (toDetLineRay oA).someVector_ray hηB hoB hψC hoC
    (detLineDualRayEquiv oD).someVector_ne_zero (detLineDualRayEquiv oD).someVector_ray).2
    (hall _ (toDetLineRay oA).someVector_ne_zero (toDetLineRay oA).someVector_ray _
      (detLineDualRayEquiv oD).someVector_ne_zero (detLineDualRayEquiv oD).someVector_ray)

/-- Characterization of `PaperLib.Orientation.ofFourTerm` via `TauCeti.detLineFourTermEquiv`. -/
theorem ofFourTerm_eq_iff_sameRay_detLineFourTermEquiv
    (oA : _root_.Orientation K A (Fin (finrank K A)))
    (oB : _root_.Orientation K B (Fin (finrank K B)))
    (oC : _root_.Orientation K C (Fin (finrank K C)))
    (oD : _root_.Orientation K D (Fin (finrank K D)))
    {ηA : TauCeti.detLine K A} (hηA : ηA ≠ 0) (hoA : rayOfNeZero K ηA hηA = toDetLineRay oA)
    {ηB : TauCeti.detLine K B} (hηB : ηB ≠ 0) (hoB : rayOfNeZero K ηB hηB = toDetLineRay oB)
    {ψC : Dual K (TauCeti.detLine K C)} (hψC : ψC ≠ 0)
    (hoC : rayOfNeZero K ψC hψC = detLineDualRayEquiv oC)
    {ψD : Dual K (TauCeti.detLine K D)} (hψD : ψD ≠ 0)
    (hoD : rayOfNeZero K ψD hψD = detLineDualRayEquiv oD) :
    ofFourTerm hf hfg hgh hh oA oB oC rfl rfl rfl rfl = oD ↔
      TauCeti.detLineFourTermEquiv hf hfg hgh hh (ηB ⊗ₜ ψC) ≠ 0 ∧
        SameRay K (TauCeti.detLineFourTermEquiv hf hfg hgh hh (ηB ⊗ₜ ψC)) (ηA ⊗ₜ ψD) :=
  (ofFourTerm_eq_iff hf hfg hgh hh oA oB oC oD rfl rfl rfl rfl).trans
    (fourTermSign_eq_one_iff_sameRay_detLineFourTermEquiv hf hfg hgh hh oA oB oC oD
      hηA hoA hηB hoB hψC hoC hψD hoD)

end FourTermDetLineBridge

end FourTermOrdered

end FourTermFinDim

end FourTerm

/-! ### Non-vacuity and non-tautology witnesses over `ℚ` -/

section RatWitnesses

/-- Connecting map $(x, y) \mapsto (y, 0)$ of the concrete four-term exact sequence
$0 \to \mathbb{Q} \to \mathbb{Q} \times \mathbb{Q} \to \mathbb{Q} \times \mathbb{Q} \to
\mathbb{Q} \to 0$. -/
def ratFourTermMid : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ :=
  (LinearMap.inl ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ ℚ)

/-- Definitional formula for `PaperLib.Orientation.ratFourTermMid`. -/
theorem ratFourTermMid_def :
    ratFourTermMid = (LinearMap.inl ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ ℚ) := by
  rfl

/-- Evaluating `PaperLib.Orientation.ratFourTermMid` on `(x₁, x₂)` yields `(x₂, 0)`. -/
@[simp, grind =]
theorem ratFourTermMid_apply (x : ℚ × ℚ) : ratFourTermMid x = (x.2, 0) := by
  rfl

/-- Exactness at the second term of the concrete four-term sequence over `ℚ`. -/
theorem exact_inl_ratFourTermMid : Function.Exact (LinearMap.inl ℚ ℚ ℚ) ratFourTermMid := by
  rintro ⟨x, y⟩
  simp only [ratFourTermMid_apply, Prod.mk_eq_zero, and_true, Set.mem_range, LinearMap.inl_apply,
    Prod.mk.injEq]
  exact ⟨fun hy ↦ ⟨x, rfl, hy.symm⟩, fun ⟨a, _, hy⟩ ↦ hy.symm⟩

/-- Exactness at the third term of the concrete four-term sequence over `ℚ`. -/
theorem exact_ratFourTermMid_snd : Function.Exact ratFourTermMid (LinearMap.snd ℚ ℚ ℚ) := by
  rintro ⟨u, v⟩
  simp only [LinearMap.snd_apply, Set.mem_range, ratFourTermMid_apply, Prod.mk.injEq]
  exact ⟨fun hv ↦ ⟨(0, u), rfl, hv.symm⟩, fun ⟨p, _, hv⟩ ↦ hv.symm⟩

/-- Positive witness over $\mathbb{Q}$: for the nontrivial four-term exact sequence
$0 \to \mathbb{Q} \xrightarrow{x \mapsto (x, 0)} \mathbb{Q} \times \mathbb{Q}
\xrightarrow{(x, y) \mapsto (y, 0)} \mathbb{Q} \times \mathbb{Q}
\xrightarrow{(u, v) \mapsto v} \mathbb{Q} \to 0$, the standard basis orientations give
`fourTermSign = 1`. -/
theorem rat_fourTermSign_eq_one :
    fourTermSign (LinearMap.inl_injective (R := ℚ) (M := ℚ) (M₂ := ℚ))
      exact_inl_ratFourTermMid exact_ratFourTermMid_snd LinearMap.snd_surjective
      (Basis.singleton (Fin 1) ℚ).orientation (Basis.finTwoProd ℚ).orientation
      (Basis.finTwoProd ℚ).orientation (Basis.singleton (Fin 1) ℚ).orientation
      (finrank_self ℚ) (by simp [finrank_self]) (by simp [finrank_self]) (finrank_self ℚ) = 1 := by
  have heq : LinearMap.range ratFourTermMid = LinearMap.range (LinearMap.inl ℚ ℚ ℚ) := by
    ext ⟨u, v⟩
    simp only [LinearMap.mem_range, ratFourTermMid_apply, LinearMap.inl_apply, Prod.mk.injEq]
    exact ⟨fun ⟨p, hp⟩ ↦ ⟨p.2, hp.1, hp.2⟩, fun ⟨a, hu, hv⟩ ↦ ⟨(0, a), hu, hv⟩⟩
  let eI : ℚ ≃ₗ[ℚ] LinearMap.range ratFourTermMid :=
    (LinearEquiv.ofInjective (LinearMap.inl ℚ ℚ ℚ) LinearMap.inl_injective).trans
      (LinearEquiv.ofEq _ _ heq.symm)
  let bI : Basis (Fin 1) ℚ (LinearMap.range ratFourTermMid) := (Basis.singleton (Fin 1) ℚ).map eI
  have hbI0 : (bI 0 : ℚ × ℚ) = (1, 0) := by simp [bI, eI]
  have hr : finrank ℚ (LinearMap.range ratFourTermMid) = 1 := by
    rw [finrank_eq_card_basis bI, Fintype.card_fin]
  rw [fourTermSign_eq_relSign_mul _ _ _ _ _ _ _ _ _ _ _ _ hr bI.orientation]
  have hB : _root_.Orientation.ofExact (LinearMap.inl_injective (R := ℚ) (M := ℚ) (M₂ := ℚ))
      exact_inl_ratFourTermMid.rangeRestrict ratFourTermMid.surjective_rangeRestrict
      (Basis.singleton (Fin 1) ℚ).orientation bI.orientation (finrank_self ℚ) hr =
        (Basis.finTwoProd ℚ).orientation := by
    refine _root_.Orientation.ofExact_orientation _ _ _ (Basis.singleton (Fin 1) ℚ) bI
      (Basis.finTwoProd ℚ) (fun i ↦ ?_) (fun j ↦ ?_) (finrank_self ℚ) hr
    · rw [Subsingleton.elim i 0]; simp
    · rw [Subsingleton.elim j 0]; ext <;> simp [hbI0]
  have hC : _root_.Orientation.ofExact (LinearMap.range ratFourTermMid).injective_subtype
      exact_ratFourTermMid_snd.range_subtype LinearMap.snd_surjective
      bI.orientation (Basis.singleton (Fin 1) ℚ).orientation hr (finrank_self ℚ) =
        (Basis.finTwoProd ℚ).orientation := by
    refine _root_.Orientation.ofExact_orientation _ _ _ bI (Basis.singleton (Fin 1) ℚ)
      (Basis.finTwoProd ℚ) (fun i ↦ ?_) (fun j ↦ ?_) hr (finrank_self ℚ)
    · rw [Subsingleton.elim i 0]; simp [hbI0]
    · rw [Subsingleton.elim j 0]; simp
  rw [hB, hC, finCongr_refl, _root_.Orientation.reindex_refl, Equiv.refl_apply, relSign_self,
    mul_one]

/-- Negative witness over $\mathbb{Q}$: reversing the final orientation in the nontrivial four-term
exact sequence over $\mathbb{Q}$ flips `fourTermSign` to `-1`. -/
theorem rat_fourTermSign_eq_neg_one :
    fourTermSign (LinearMap.inl_injective (R := ℚ) (M := ℚ) (M₂ := ℚ))
      exact_inl_ratFourTermMid exact_ratFourTermMid_snd LinearMap.snd_surjective
      (Basis.singleton (Fin 1) ℚ).orientation (Basis.finTwoProd ℚ).orientation
      (Basis.finTwoProd ℚ).orientation (-(Basis.singleton (Fin 1) ℚ).orientation)
      (finrank_self ℚ) (by simp [finrank_self]) (by simp [finrank_self]) (finrank_self ℚ) = -1 := by
  rw [fourTermSign_neg_fourth, rat_fourTermSign_eq_one]

end RatWitnesses

end Orientation

end PaperLib
