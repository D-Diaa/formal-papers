module

public import PaperLib.CategoryTheory.OmegaCategory.Corepresentable
public import PaperLib.CategoryTheory.OmegaCategory.Pasting

/-!
# Internal Hom $\omega^+$-Category Structure over $2_\omega$

This module constructs the single-sorted $\omega^+$-category structure on the internal hom carrier
`CategoryTheory.OmegaPlusCat.InternalHomCarrier A B` (`prodObj A twoOmegaObj ⟶ B`) of $\omega^+$-
functors $A \times 2_\omega \to B$, bundles it as `CategoryTheory.OmegaPlusCat.internalHomObj A B`,
and defines the postcomposition exponential functor `CategoryTheory.OmegaPlusCat.expFunctor A`:
1. **Carrier, Unbundled Evaluation Interface, and Coface/Pasting Operations**:
   The hom-set carrier `InternalHomCarrier A B`, evaluation and construction bridges
   (`InternalHomCarrier.eval`, `InternalHomCarrier.isFunctor_eval`, `InternalHomCarrier.ofEval`,
   `InternalHomCarrier.ext_eval`), level-$n$ coface source and target maps (`internalHomSrc`,
   `internalHomTgt`), composability bridge `isPastingComposable_of_src_eq_tgt`, and level-$n$
   functorial pasting composition `internalHomComp`.
2. **Single-Sorted $\omega^+$-Category Structure, Bundled `internalHomObj`, and `expFunctor`**:
   Levelwise single-sorted $1$-categories `internalHomLevel`, pairwise strict $2$-category
   compatibility `isStreetTwoCat_internalHomLevel`, the single-sorted $\omega^+$-category
   `internalHom`, the bundled internal hom object `internalHomObj`, postcomposition
   $\omega^+$-functoriality `isOmegaPlusFunctor_postcomp`, the covariant internal hom functor
   `expFunctor`, and nontriviality of `InternalHomCarrier A B` whenever `A` is nonempty and `B`
   is nontrivial.

## Main declarations

- `CategoryTheory.OmegaPlusCat.InternalHomCarrier`,
  `CategoryTheory.OmegaPlusCat.InternalHomCarrier.eval`,
  `CategoryTheory.OmegaPlusCat.InternalHomCarrier.isFunctor_eval`,
  `CategoryTheory.OmegaPlusCat.InternalHomCarrier.ofEval`,
  `CategoryTheory.OmegaPlusCat.InternalHomCarrier.ext_eval`
- `CategoryTheory.OmegaPlusCat.internalHomSrc`, `CategoryTheory.OmegaPlusCat.internalHomTgt`,
  `CategoryTheory.OmegaPlusCat.isPastingComposable_of_src_eq_tgt`,
  `CategoryTheory.OmegaPlusCat.internalHomComp`
- `CategoryTheory.OmegaPlusCat.internalHomLevel`,
  `CategoryTheory.OmegaPlusCat.isStreetTwoCat_internalHomLevel`,
  `CategoryTheory.OmegaPlusCat.internalHom`, `CategoryTheory.OmegaPlusCat.internalHomObj`
- `CategoryTheory.OmegaPlusCat.isOmegaPlusFunctor_postcomp`,
  `CategoryTheory.OmegaPlusCat.expFunctor`,
  `CategoryTheory.OmegaPlusCat.instNontrivialInternalHomCarrier`,
  `CategoryTheory.OmegaPlusCat.exists_nontrivial_internalHom`
-/

@[expose] public section

namespace CategoryTheory

universe u

namespace OmegaPlusCat

section CarrierAndEvaluation

/-- Carrier type of the internal hom $[A, B]$ in `OmegaPlusCat.{u}`, consisting of
$\omega^+$-functors `prodObj A twoOmegaObj ⟶ B`. -/
abbrev InternalHomCarrier (A B : OmegaPlusCat.{u}) : Type u :=
  prodObj A twoOmegaObj.{u} ⟶ B

/-- Unbundle an element `F : InternalHomCarrier A B` as a map `A × TwoOmega → B` by lifting the
second coordinate into `ULift.{u} TwoOmega`. -/
def InternalHomCarrier.eval {A B : OmegaPlusCat.{u}} (F : InternalHomCarrier A B) :
    A × TwoOmega → B :=
  fun p ↦ F.fn (p.1, ULift.up p.2)

/-- Unfolding equation for `InternalHomCarrier.eval`. -/
lemma InternalHomCarrier.eval_def {A B : OmegaPlusCat.{u}} (F : InternalHomCarrier A B) :
    InternalHomCarrier.eval F = fun p ↦ F.fn (p.1, ULift.up p.2) := rfl

/-- Evaluation of a morphism constructed with `OmegaPlusCat.Hom.mk'` on `A × TwoOmega`. -/
@[simp, grind =]
lemma InternalHomCarrier.eval_mk' {A B : OmegaPlusCat.{u}} (f : prodObj A twoOmegaObj.{u} → B)
    (hf : IsOmegaPlusFunctor (prodObj A twoOmegaObj.{u}).str B.str f)
    (a : A) (z : TwoOmega) :
    InternalHomCarrier.eval (Hom.mk' (X := prodObj A twoOmegaObj.{u}) (Y := B) f hf) (a, z) =
      f (a, ULift.up z) := rfl

/-- For every `F : InternalHomCarrier A B`, the unbundled map `InternalHomCarrier.eval F` is an
$\omega^+$-functor from `A.str.prod twoOmega` to `B.str`. -/
lemma InternalHomCarrier.isFunctor_eval {A B : OmegaPlusCat.{u}} (F : InternalHomCarrier A B) :
    IsOmegaPlusFunctor (A.str.prod twoOmega) B.str (InternalHomCarrier.eval F) := by
  have hup : IsOmegaPlusFunctor (A.str.prod twoOmega) (prodObj A twoOmegaObj.{u}).str
      (fun p : A × TwoOmega ↦ (p.1, ULift.up p.2)) :=
    isOmegaPlusFunctor_prodMk (isOmegaPlusFunctor_fst A.str twoOmega)
      ((isOmegaPlusFunctor_snd A.str twoOmega).comp isOmegaPlusFunctor_twoOmegaULift_up)
  exact hup.comp F.isFunctor

/-- Construct an element of `InternalHomCarrier A B` from an unbundled map `f : A × TwoOmega → B`
and a proof that `f` is an $\omega^+$-functor from `A.str.prod twoOmega` to `B.str`. -/
def InternalHomCarrier.ofEval {A B : OmegaPlusCat.{u}} (f : A × TwoOmega → B)
    (hf : IsOmegaPlusFunctor (A.str.prod twoOmega) B.str f) :
    InternalHomCarrier A B :=
  Hom.mk' (X := prodObj A twoOmegaObj.{u}) (Y := B) (fun p ↦ f (p.1, p.2.down))
    ((isOmegaPlusFunctor_prodMk (isOmegaPlusFunctor_fst A.str twoOmegaULift.{u})
      ((isOmegaPlusFunctor_snd A.str twoOmegaULift.{u}).comp
        isOmegaPlusFunctor_twoOmegaULift_down)).comp hf)

/-- Unfolding equation for `InternalHomCarrier.ofEval`. -/
lemma InternalHomCarrier.ofEval_def {A B : OmegaPlusCat.{u}} (f : A × TwoOmega → B)
    (hf : IsOmegaPlusFunctor (A.str.prod twoOmega) B.str f) :
    InternalHomCarrier.ofEval f hf =
      Hom.mk' (X := prodObj A twoOmegaObj.{u}) (Y := B) (fun p ↦ f (p.1, p.2.down))
        (InternalHomCarrier.ofEval f hf).isFunctor := rfl

/-- Underlying cell map of `InternalHomCarrier.ofEval`. -/
@[simp, grind =]
lemma InternalHomCarrier.ofEval_fn {A B : OmegaPlusCat.{u}} (f : A × TwoOmega → B)
    (hf : IsOmegaPlusFunctor (A.str.prod twoOmega) B.str f) (p : A × ULift.{u} TwoOmega) :
    (InternalHomCarrier.ofEval f hf).fn p = f (p.1, p.2.down) := rfl

/-- Evaluating `InternalHomCarrier.ofEval f hf` recovers `f`. -/
@[simp, grind =]
lemma InternalHomCarrier.eval_ofEval {A B : OmegaPlusCat.{u}} (f : A × TwoOmega → B)
    (hf : IsOmegaPlusFunctor (A.str.prod twoOmega) B.str f) :
    InternalHomCarrier.eval (InternalHomCarrier.ofEval f hf) = f := rfl

/-- Two elements of `InternalHomCarrier A B` are equal if their evaluations on `A × TwoOmega`
coincide pointwise. -/
lemma InternalHomCarrier.ext_eval {A B : OmegaPlusCat.{u}} {F G : InternalHomCarrier A B}
    (h : ∀ (a : A) (z : TwoOmega),
      InternalHomCarrier.eval F (a, z) = InternalHomCarrier.eval G (a, z)) :
    F = G :=
  Hom.ext_fn (funext fun p ↦ h p.1 p.2.down)

/-- Level-`n` source $s_n F$ of `F : InternalHomCarrier A B`, given by precomposition with
$\mathrm{id}_A \times \sigma_n$. -/
def internalHomSrc {A B : OmegaPlusCat.{u}} (n : ℕ) (F : InternalHomCarrier A B) :
    InternalHomCarrier A B :=
  prodLift (prodFst A twoOmegaObj.{u}) (prodSnd A twoOmegaObj.{u} ≫ twoOmegaCofaceSrc.{u} n) ≫ F

/-- Unfolding equation for `OmegaPlusCat.internalHomSrc`. -/
lemma internalHomSrc_def {A B : OmegaPlusCat.{u}} (n : ℕ) (F : InternalHomCarrier A B) :
    internalHomSrc n F =
      prodLift (prodFst A twoOmegaObj.{u})
        (prodSnd A twoOmegaObj.{u} ≫ twoOmegaCofaceSrc.{u} n) ≫ F := rfl

/-- Pointwise evaluation of `internalHomSrc n F` on `A × TwoOmega`. -/
@[simp, grind =]
lemma internalHomSrc_eval {A B : OmegaPlusCat.{u}} (n : ℕ) (F : InternalHomCarrier A B)
    (a : A) (z : TwoOmega) :
    InternalHomCarrier.eval (internalHomSrc n F) (a, z) =
      InternalHomCarrier.eval F (a, twoOmegaCofaceSrcMap n z) := rfl

/-- Level-`n` target $t_n F$ of `F : InternalHomCarrier A B`, given by precomposition with
$\mathrm{id}_A \times \tau_n$. -/
def internalHomTgt {A B : OmegaPlusCat.{u}} (n : ℕ) (F : InternalHomCarrier A B) :
    InternalHomCarrier A B :=
  prodLift (prodFst A twoOmegaObj.{u}) (prodSnd A twoOmegaObj.{u} ≫ twoOmegaCofaceTgt.{u} n) ≫ F

/-- Unfolding equation for `OmegaPlusCat.internalHomTgt`. -/
lemma internalHomTgt_def {A B : OmegaPlusCat.{u}} (n : ℕ) (F : InternalHomCarrier A B) :
    internalHomTgt n F =
      prodLift (prodFst A twoOmegaObj.{u})
        (prodSnd A twoOmegaObj.{u} ≫ twoOmegaCofaceTgt.{u} n) ≫ F := rfl

/-- Pointwise evaluation of `internalHomTgt n F` on `A × TwoOmega`. -/
@[simp, grind =]
lemma internalHomTgt_eval {A B : OmegaPlusCat.{u}} (n : ℕ) (F : InternalHomCarrier A B)
    (a : A) (z : TwoOmega) :
    InternalHomCarrier.eval (internalHomTgt n F) (a, z) =
      InternalHomCarrier.eval F (a, twoOmegaCofaceTgtMap n z) := rfl

/-- Equality `internalHomSrc n F = internalHomTgt n G` yields the unbundled coface composability
condition `IsPastingComposable n F.eval G.eval`. -/
lemma isPastingComposable_of_src_eq_tgt {A B : OmegaPlusCat.{u}} {n : ℕ}
    {F G : InternalHomCarrier A B} (h : internalHomSrc n F = internalHomTgt n G) :
    IsPastingComposable n (InternalHomCarrier.eval F) (InternalHomCarrier.eval G) := by
  rw [isPastingComposable_iff]
  intro a z
  have hz := congrArg (fun H ↦ InternalHomCarrier.eval H (a, z)) h
  rwa [internalHomSrc_eval, internalHomTgt_eval] at hz

/-- Level-`n` composition $F *_n G$ of `F, G : InternalHomCarrier A B` with
`internalHomSrc n F = internalHomTgt n G`, defined via `pastingMap`. -/
def internalHomComp {A B : OmegaPlusCat.{u}} (n : ℕ) (F G : InternalHomCarrier A B)
    (h : internalHomSrc n F = internalHomTgt n G) : InternalHomCarrier A B :=
  InternalHomCarrier.ofEval
    (pastingMap n (InternalHomCarrier.eval F) (InternalHomCarrier.eval G)
      (InternalHomCarrier.isFunctor_eval F) (InternalHomCarrier.isFunctor_eval G)
      (isPastingComposable_of_src_eq_tgt h))
    (isOmegaPlusFunctor_pastingMap n
      (InternalHomCarrier.eval F) (InternalHomCarrier.eval G)
      (InternalHomCarrier.isFunctor_eval F) (InternalHomCarrier.isFunctor_eval G)
      (isPastingComposable_of_src_eq_tgt h))

/-- Unfolding equation for `OmegaPlusCat.internalHomComp`. -/
lemma internalHomComp_def {A B : OmegaPlusCat.{u}} (n : ℕ) (F G : InternalHomCarrier A B)
    (h : internalHomSrc n F = internalHomTgt n G) :
    internalHomComp n F G h =
      InternalHomCarrier.ofEval
        (pastingMap n (InternalHomCarrier.eval F) (InternalHomCarrier.eval G)
          (InternalHomCarrier.isFunctor_eval F) (InternalHomCarrier.isFunctor_eval G)
          (isPastingComposable_of_src_eq_tgt h))
        (isOmegaPlusFunctor_pastingMap n
          (InternalHomCarrier.eval F) (InternalHomCarrier.eval G)
          (InternalHomCarrier.isFunctor_eval F) (InternalHomCarrier.isFunctor_eval G)
          (isPastingComposable_of_src_eq_tgt h)) := rfl

/-- Pointwise evaluation of `internalHomComp n F G h` via `pastingMap`. -/
@[simp, grind =]
lemma internalHomComp_eval {A B : OmegaPlusCat.{u}} (n : ℕ) (F G : InternalHomCarrier A B)
    (h : internalHomSrc n F = internalHomTgt n G) (p : A × TwoOmega) :
    InternalHomCarrier.eval (internalHomComp n F G h) p =
      pastingMap n (InternalHomCarrier.eval F) (InternalHomCarrier.eval G)
        (InternalHomCarrier.isFunctor_eval F) (InternalHomCarrier.isFunctor_eval G)
        (isPastingComposable_of_src_eq_tgt h) p := rfl

end CarrierAndEvaluation

section OmegaPlusCatStructure

private lemma internalHomSrc_comp {A B : OmegaPlusCat.{u}} (n : ℕ)
    {F G : InternalHomCarrier A B} (h : internalHomSrc n F = internalHomTgt n G) :
    internalHomSrc n (internalHomComp n F G h) = internalHomSrc n G :=
  InternalHomCarrier.ext_eval fun a z ↦ by
    rw [internalHomSrc_eval, internalHomSrc_eval, internalHomComp_eval,
      pastingMap_twoOmegaCofaceSrcMap]

private lemma internalHomTgt_comp {A B : OmegaPlusCat.{u}} (n : ℕ)
    {F G : InternalHomCarrier A B} (h : internalHomSrc n F = internalHomTgt n G) :
    internalHomTgt n (internalHomComp n F G h) = internalHomTgt n F :=
  InternalHomCarrier.ext_eval fun a z ↦ by
    rw [internalHomTgt_eval, internalHomTgt_eval, internalHomComp_eval,
      pastingMap_twoOmegaCofaceTgtMap]

private lemma internalHomComp_right_id {A B : OmegaPlusCat.{u}} (n : ℕ)
    {F V : InternalHomCarrier A B} (hV : internalHomTgt n V = V)
    (h : internalHomSrc n F = internalHomTgt n V) :
    internalHomComp n F V h = F := by
  refine InternalHomCarrier.ext_eval fun a z ↦ ?_
  rw [internalHomComp_eval]
  have hV_eq : ∀ (c : A) (w : TwoOmega), V.eval (c, twoOmegaCofaceTgtMap n w) = V.eval (c, w) :=
    fun c w ↦ by
      simpa only [internalHomTgt_eval] using congrArg (fun H ↦ H.eval (c, w)) hV
  have hFV : ∀ (c : A) (w : TwoOmega), F.eval (c, twoOmegaCofaceSrcMap n w) = V.eval (c, w) :=
    fun c w ↦ by
      have hw := congrArg (fun H ↦ H.eval (c, w)) h
      rw [internalHomSrc_eval, internalHomTgt_eval] at hw
      exact hw.trans (hV_eq c w)
  cases hz : z.above n
  · rcases TwoOmega.cases_of_above_eq_false hz with ⟨ε, m, hlt, rfl⟩ | rfl | rfl
    · exact pastingMap_cell_lt_eq_F n _ _ _ _ _ a ε hlt
    · rw [pastingMap_cell_false_n n _ _ _ _ _ a, ← hFV a (.cell false n),
        twoOmegaCofaceSrcMap_cell_ge false le_rfl]
    · exact pastingMap_cell_true_n n _ _ _ _ _ a
  · rw [pastingMap_of_above_true n _ _ _ _ _ a hz]
    have hv_id : B.str.tgt n (V.eval (A.str.src n a, z)) = V.eval (A.str.src n a, z) := by
      rw [← V.isFunctor_eval.map_tgt n (A.str.src n a, z),
        StreetOmegaPlusCat.prod_tgt, A.str.tgt_src n a, twoOmega_tgt,
        twoOmegaTgt_of_above_true hz, ← hV_eq _ z, twoOmegaCofaceTgtMap_of_above_true hz]
    exact B.str.comp_right_id n hv_id _

private lemma internalHomComp_left_id {A B : OmegaPlusCat.{u}} (n : ℕ)
    {U F : InternalHomCarrier A B} (hU : internalHomSrc n U = U)
    (h : internalHomSrc n U = internalHomTgt n F) :
    internalHomComp n U F h = F := by
  refine InternalHomCarrier.ext_eval fun a z ↦ ?_
  rw [internalHomComp_eval]
  have hU_eq : ∀ (c : A) (w : TwoOmega), U.eval (c, twoOmegaCofaceSrcMap n w) = U.eval (c, w) :=
    fun c w ↦ by
      simpa only [internalHomSrc_eval] using congrArg (fun H ↦ H.eval (c, w)) hU
  have hUF : ∀ (c : A) (w : TwoOmega), U.eval (c, w) = F.eval (c, twoOmegaCofaceTgtMap n w) :=
    fun c w ↦ by
      have hw := congrArg (fun H ↦ H.eval (c, w)) h
      rw [internalHomSrc_eval, internalHomTgt_eval] at hw
      exact (hU_eq c w).symm.trans hw
  cases hz : z.above n
  · rcases TwoOmega.cases_of_above_eq_false hz with ⟨ε, m, hlt, rfl⟩ | rfl | rfl
    · exact pastingMap_cell_lt_eq_G n _ _ _ _ _ a ε hlt
    · exact pastingMap_cell_false_n n _ _ _ _ _ a
    · rw [pastingMap_cell_true_n n _ _ _ _ _ a, hUF a (.cell true n),
        twoOmegaCofaceTgtMap_cell_ge true le_rfl]
  · rw [pastingMap_of_above_true' n _ _ _ _ _ a hz]
    have hu_id : B.str.src n (U.eval (A.str.tgt n a, z)) = U.eval (A.str.tgt n a, z) := by
      rw [← U.isFunctor_eval.map_src n (A.str.tgt n a, z),
        StreetOmegaPlusCat.prod_src, A.str.src_tgt n a, twoOmega_src,
        twoOmegaSrc_of_above_true hz, ← hU_eq _ z, twoOmegaCofaceSrcMap_of_above_true hz]
    exact B.str.comp_left_id n hu_id _

private lemma internalHomComp_assoc {A B : OmegaPlusCat.{u}} (n : ℕ)
    {F G H : InternalHomCarrier A B}
    (hFG : internalHomSrc n F = internalHomTgt n G)
    (hGH : internalHomSrc n G = internalHomTgt n H)
    (hF_GH : internalHomSrc n F = internalHomTgt n (internalHomComp n G H hGH))
    (hFG_H : internalHomSrc n (internalHomComp n F G hFG) = internalHomTgt n H) :
    internalHomComp n F (internalHomComp n G H hGH) hF_GH =
      internalHomComp n (internalHomComp n F G hFG) H hFG_H := by
  refine InternalHomCarrier.ext_eval fun a z ↦ ?_
  rw [internalHomComp_eval, internalHomComp_eval]
  cases hz : z.above n
  · rcases TwoOmega.cases_of_above_eq_false hz with ⟨ε, m, hlt, rfl⟩ | rfl | rfl
    · rw [pastingMap_cell_lt_eq_G n _ _ _ _ _ a ε hlt,
        pastingMap_cell_lt_eq_G n _ _ _ _ _ a ε hlt,
        internalHomComp_eval, pastingMap_cell_lt_eq_G n _ _ _ _ _ a ε hlt]
    · rw [pastingMap_cell_false_n n _ _ _ _ _ a,
        pastingMap_cell_false_n n _ _ _ _ _ a,
        internalHomComp_eval, pastingMap_cell_false_n n _ _ _ _ _ a]
    · rw [pastingMap_cell_true_n n _ _ _ _ _ a,
        pastingMap_cell_true_n n _ _ _ _ _ a,
        internalHomComp_eval, pastingMap_cell_true_n n _ _ _ _ _ a]
  · rw [pastingMap_of_above_true n _ _ _ _ _ a hz,
      pastingMap_of_above_true n _ _ _ _ _ a hz]
    have hsa : A.str.src n (A.str.src n a) = A.str.src n a := A.str.src_src n a
    have hc1 := pasting_comp_cond n _ _ F.isFunctor_eval G.isFunctor_eval
      (isPastingComposable_of_src_eq_tgt hFG) a hz
    have hc2 : B.str.src n (G.eval (A.str.src n a, z)) =
        B.str.tgt n (H.eval (A.str.src n a, z)) := by
      have hc2' := pasting_comp_cond n _ _ G.isFunctor_eval H.isFunctor_eval
        (isPastingComposable_of_src_eq_tgt hGH) (A.str.src n a) hz
      rwa [hsa] at hc2'
    have hGH_eval' : (internalHomComp n G H hGH).eval (A.str.src n a, z) =
        B.str.comp n (G.eval (A.str.src n a, z)) (H.eval (A.str.src n a, z)) hc2 := by
      rw [internalHomComp_eval, pastingMap_of_above_true n _ _ _ _ _ _ hz]
      exact StreetOmegaPlusCat.comp_congr_cells rfl (by rw [hsa]) _ hc2
    have hFG_eval : (internalHomComp n F G hFG).eval (a, z) =
        B.str.comp n (F.eval (a, z)) (G.eval (A.str.src n a, z)) hc1 := by
      rw [internalHomComp_eval, pastingMap_of_above_true n _ _ _ _ _ a hz]
    have ha_bc : B.str.src n (F.eval (a, z)) =
        B.str.tgt n (B.str.comp n (G.eval (A.str.src n a, z))
          (H.eval (A.str.src n a, z)) hc2) := by
      rw [← hGH_eval']
      exact pasting_comp_cond n _ _ F.isFunctor_eval
        (internalHomComp n G H hGH).isFunctor_eval
        (isPastingComposable_of_src_eq_tgt hF_GH) a hz
    have hab_c : B.str.src n (B.str.comp n (F.eval (a, z))
          (G.eval (A.str.src n a, z)) hc1) =
        B.str.tgt n (H.eval (A.str.src n a, z)) := by
      rw [← hFG_eval]
      exact pasting_comp_cond n _ _ (internalHomComp n F G hFG).isFunctor_eval
        H.isFunctor_eval (isPastingComposable_of_src_eq_tgt hFG_H) a hz
    exact (StreetOmegaPlusCat.comp_congr_cells rfl hGH_eval' _ ha_bc).trans
      ((B.str.comp_assoc' n hc1 hc2 ha_bc hab_c).trans
        (StreetOmegaPlusCat.comp_congr_cells hFG_eval.symm rfl hab_c _))

/-- Level-`n` single-sorted $1$-category structure on `InternalHomCarrier A B`. -/
def internalHomLevel (A B : OmegaPlusCat.{u}) (n : ℕ) :
    StreetOneCat (InternalHomCarrier A B) where
  src := internalHomSrc n
  tgt := internalHomTgt n
  comp := internalHomComp n
  src_src F := InternalHomCarrier.ext_eval fun a z ↦ by
    rw [internalHomSrc_eval, internalHomSrc_eval, internalHomSrc_eval, twoOmegaCofaceSrcMap_idem]
  tgt_src F := InternalHomCarrier.ext_eval fun a z ↦ by
    rw [internalHomTgt_eval, internalHomSrc_eval, internalHomSrc_eval, twoOmegaCofaceTgtMap_src]
  tgt_tgt F := InternalHomCarrier.ext_eval fun a z ↦ by
    rw [internalHomTgt_eval, internalHomTgt_eval, internalHomTgt_eval, twoOmegaCofaceTgtMap_idem]
  src_tgt F := InternalHomCarrier.ext_eval fun a z ↦ by
    rw [internalHomSrc_eval, internalHomTgt_eval, internalHomTgt_eval, twoOmegaCofaceSrcMap_tgt]
  src_comp h := by exact internalHomSrc_comp n h
  tgt_comp_eq h := by exact internalHomTgt_comp n h
  comp_right_id hv h := by exact internalHomComp_right_id n hv h
  comp_left_id hu h := by exact internalHomComp_left_id n hu h
  comp_assoc' h₁ h₂ h₃ h₄ := by exact internalHomComp_assoc n h₁ h₂ h₃ h₄

/-- Unfolding equation for `OmegaPlusCat.internalHomLevel`. -/
lemma internalHomLevel_def (A B : OmegaPlusCat.{u}) (n : ℕ) :
    internalHomLevel A B n =
      { src := internalHomSrc n
        tgt := internalHomTgt n
        comp := internalHomComp n
        src_src := (internalHomLevel A B n).src_src
        tgt_src := (internalHomLevel A B n).tgt_src
        tgt_tgt := (internalHomLevel A B n).tgt_tgt
        src_tgt := (internalHomLevel A B n).src_tgt
        src_comp := (internalHomLevel A B n).src_comp
        tgt_comp_eq := (internalHomLevel A B n).tgt_comp_eq
        comp_right_id := (internalHomLevel A B n).comp_right_id
        comp_left_id := (internalHomLevel A B n).comp_left_id
        comp_assoc' := (internalHomLevel A B n).comp_assoc' } := rfl

/-- Source map of `OmegaPlusCat.internalHomLevel A B n`. -/
@[simp, grind =]
lemma internalHomLevel_src (A B : OmegaPlusCat.{u}) (n : ℕ) (F : InternalHomCarrier A B) :
    (internalHomLevel A B n).src F = internalHomSrc n F := rfl

/-- Target map of `OmegaPlusCat.internalHomLevel A B n`. -/
@[simp, grind =]
lemma internalHomLevel_tgt (A B : OmegaPlusCat.{u}) (n : ℕ) (F : InternalHomCarrier A B) :
    (internalHomLevel A B n).tgt F = internalHomTgt n F := rfl

/-- Partial composition in `OmegaPlusCat.internalHomLevel A B n`. -/
@[simp, grind =]
lemma internalHomLevel_comp (A B : OmegaPlusCat.{u}) (n : ℕ) (F G : InternalHomCarrier A B)
    (h : (internalHomLevel A B n).src F = (internalHomLevel A B n).tgt G) :
    (internalHomLevel A B n).comp F G h = internalHomComp n F G h := rfl

private lemma internalHomSrc_high_comp_low {A B : OmegaPlusCat.{u}} {m n : ℕ} (hmn : m < n)
    (F G : InternalHomCarrier A B) (h : internalHomSrc m F = internalHomTgt m G) :
    ∃ h' : internalHomSrc m (internalHomSrc n F) = internalHomTgt m (internalHomSrc n G),
      internalHomSrc n (internalHomComp m F G h) =
        internalHomComp m (internalHomSrc n F) (internalHomSrc n G) h' := by
  have hco := twoOmegaCoface_comm_of_lt hmn
  have h' : internalHomSrc m (internalHomSrc n F) = internalHomTgt m (internalHomSrc n G) := by
    refine InternalHomCarrier.ext_eval fun a z ↦ ?_
    rw [internalHomSrc_eval, internalHomSrc_eval, internalHomTgt_eval, internalHomSrc_eval,
      hco.2.1 z, hco.2.2.2.2.2.2.2 z]
    simpa only [internalHomSrc_eval, internalHomTgt_eval] using
      congrArg (fun H ↦ H.eval (a, z)) h
  refine ⟨h', InternalHomCarrier.ext_eval fun a z ↦ ?_⟩
  rw [internalHomSrc_eval, internalHomComp_eval, internalHomComp_eval]
  cases hz : z.above m
  · rcases TwoOmega.cases_of_above_eq_false hz with ⟨ε, k, hlt, rfl⟩ | rfl | rfl
    · have hkn : k < n := lt_trans hlt hmn
      rw [twoOmegaCofaceSrcMap_cell_lt ε hkn,
        pastingMap_cell_lt_eq_G m _ _ _ _ _ a ε hlt,
        pastingMap_cell_lt_eq_G m _ _ _ _ _ a ε hlt,
        internalHomSrc_eval, twoOmegaCofaceSrcMap_cell_lt ε hkn]
    · rw [twoOmegaCofaceSrcMap_cell_lt false hmn,
        pastingMap_cell_false_n m _ _ _ _ _ a, pastingMap_cell_false_n m _ _ _ _ _ a,
        internalHomSrc_eval, twoOmegaCofaceSrcMap_cell_lt false hmn]
    · rw [twoOmegaCofaceSrcMap_cell_lt true hmn,
        pastingMap_cell_true_n m _ _ _ _ _ a, pastingMap_cell_true_n m _ _ _ _ _ a,
        internalHomSrc_eval, twoOmegaCofaceSrcMap_cell_lt true hmn]
  · have hzn : (twoOmegaCofaceSrcMap n z).above m = true := by
      rw [twoOmegaCofaceSrcMap_above_eq hmn, hz]
    rw [pastingMap_of_above_true m _ _ _ _ _ a hzn,
      pastingMap_of_above_true m _ _ _ _ _ a hz]
    rfl

private lemma internalHomTgt_high_comp_low {A B : OmegaPlusCat.{u}} {m n : ℕ} (hmn : m < n)
    (F G : InternalHomCarrier A B) (h : internalHomSrc m F = internalHomTgt m G) :
    ∃ h' : internalHomSrc m (internalHomTgt n F) = internalHomTgt m (internalHomTgt n G),
      internalHomTgt n (internalHomComp m F G h) =
        internalHomComp m (internalHomTgt n F) (internalHomTgt n G) h' := by
  have hco := twoOmegaCoface_comm_of_lt hmn
  have h' : internalHomSrc m (internalHomTgt n F) = internalHomTgt m (internalHomTgt n G) := by
    refine InternalHomCarrier.ext_eval fun a z ↦ ?_
    rw [internalHomSrc_eval, internalHomTgt_eval, internalHomTgt_eval, internalHomTgt_eval,
      hco.2.2.2.2.2.1 z, hco.2.2.2.1 z]
    simpa only [internalHomSrc_eval, internalHomTgt_eval] using
      congrArg (fun H ↦ H.eval (a, z)) h
  refine ⟨h', InternalHomCarrier.ext_eval fun a z ↦ ?_⟩
  rw [internalHomTgt_eval, internalHomComp_eval, internalHomComp_eval]
  cases hz : z.above m
  · rcases TwoOmega.cases_of_above_eq_false hz with ⟨ε, k, hlt, rfl⟩ | rfl | rfl
    · have hkn : k < n := lt_trans hlt hmn
      rw [twoOmegaCofaceTgtMap_cell_lt ε hkn,
        pastingMap_cell_lt_eq_G m _ _ _ _ _ a ε hlt,
        pastingMap_cell_lt_eq_G m _ _ _ _ _ a ε hlt,
        internalHomTgt_eval, twoOmegaCofaceTgtMap_cell_lt ε hkn]
    · rw [twoOmegaCofaceTgtMap_cell_lt false hmn,
        pastingMap_cell_false_n m _ _ _ _ _ a, pastingMap_cell_false_n m _ _ _ _ _ a,
        internalHomTgt_eval, twoOmegaCofaceTgtMap_cell_lt false hmn]
    · rw [twoOmegaCofaceTgtMap_cell_lt true hmn,
        pastingMap_cell_true_n m _ _ _ _ _ a, pastingMap_cell_true_n m _ _ _ _ _ a,
        internalHomTgt_eval, twoOmegaCofaceTgtMap_cell_lt true hmn]
  · have hzn : (twoOmegaCofaceTgtMap n z).above m = true := by
      rw [twoOmegaCofaceTgtMap_above_eq hmn, hz]
    rw [pastingMap_of_above_true m _ _ _ _ _ a hzn,
      pastingMap_of_above_true m _ _ _ _ _ a hz]
    rfl

private lemma internalHom_interchange_above_high {A B : OmegaPlusCat.{u}} {m n : ℕ} (hmn : m < n)
    {F₁ F₂ G₁ G₂ : InternalHomCarrier A B}
    (hF : internalHomSrc n F₁ = internalHomTgt n F₂)
    (hG : internalHomSrc n G₁ = internalHomTgt n G₂)
    (h₁ : internalHomSrc m F₁ = internalHomTgt m G₁)
    (h₂ : internalHomSrc m F₂ = internalHomTgt m G₂)
    (ho₀ : internalHomSrc m (internalHomComp n F₁ F₂ hF) =
      internalHomTgt m (internalHomComp n G₁ G₂ hG))
    (ho₁ : internalHomSrc n (internalHomComp m F₁ G₁ h₁) =
      internalHomTgt n (internalHomComp m F₂ G₂ h₂))
    (a : A) {z : TwoOmega} (hzm : z.above m = true) (hzn : z.above n = true) :
    B.str.comp m ((internalHomComp n F₁ F₂ hF).eval (a, z))
        ((internalHomComp n G₁ G₂ hG).eval (A.str.src m a, z))
        (pasting_comp_cond m _ _
          (internalHomComp n F₁ F₂ hF).isFunctor_eval
          (internalHomComp n G₁ G₂ hG).isFunctor_eval
          (isPastingComposable_of_src_eq_tgt ho₀) a hzm) =
      B.str.comp n ((internalHomComp m F₁ G₁ h₁).eval (a, z))
        ((internalHomComp m F₂ G₂ h₂).eval (A.str.src n a, z))
        (pasting_comp_cond n _ _
          (internalHomComp m F₁ G₁ h₁).isFunctor_eval
          (internalHomComp m F₂ G₂ h₂).isFunctor_eval
          (isPastingComposable_of_src_eq_tgt ho₁) a hzn) := by
  have hsa_nm : A.str.src n (A.str.src m a) = A.str.src m a := A.str.src_high_src_low hmn a
  have hsa_mn : A.str.src m (A.str.src n a) = A.str.src m a := A.str.src_low_src_high hmn a
  have hcF_z := pasting_comp_cond n _ _ F₁.isFunctor_eval F₂.isFunctor_eval
    (isPastingComposable_of_src_eq_tgt hF) a hzn
  have hev_F : (internalHomComp n F₁ F₂ hF).eval (a, z) =
      B.str.comp n (F₁.eval (a, z)) (F₂.eval (A.str.src n a, z)) hcF_z := by
    rw [internalHomComp_eval, pastingMap_of_above_true n _ _ _ _ _ a hzn]
  have hcG_z : B.str.src n (G₁.eval (A.str.src m a, z)) =
      B.str.tgt n (G₂.eval (A.str.src m a, z)) := by
    have hc' := pasting_comp_cond n _ _ G₁.isFunctor_eval G₂.isFunctor_eval
      (isPastingComposable_of_src_eq_tgt hG) (A.str.src m a) hzn
    rwa [hsa_nm] at hc'
  have hev_G : (internalHomComp n G₁ G₂ hG).eval (A.str.src m a, z) =
      B.str.comp n (G₁.eval (A.str.src m a, z)) (G₂.eval (A.str.src m a, z)) hcG_z := by
    rw [internalHomComp_eval, pastingMap_of_above_true n _ _ _ _ _ _ hzn]
    exact StreetOmegaPlusCat.comp_congr_cells rfl (by rw [hsa_nm]) _ hcG_z
  have hc1_z := pasting_comp_cond m _ _ F₁.isFunctor_eval G₁.isFunctor_eval
    (isPastingComposable_of_src_eq_tgt h₁) a hzm
  have hev_1 : (internalHomComp m F₁ G₁ h₁).eval (a, z) =
      B.str.comp m (F₁.eval (a, z)) (G₁.eval (A.str.src m a, z)) hc1_z := by
    rw [internalHomComp_eval, pastingMap_of_above_true m _ _ _ _ _ a hzm]
  have hc2_z : B.str.src m (F₂.eval (A.str.src n a, z)) =
      B.str.tgt m (G₂.eval (A.str.src m a, z)) := by
    have hc' := pasting_comp_cond m _ _ F₂.isFunctor_eval G₂.isFunctor_eval
      (isPastingComposable_of_src_eq_tgt h₂) (A.str.src n a) hzm
    rwa [hsa_mn] at hc'
  have hev_2 : (internalHomComp m F₂ G₂ h₂).eval (A.str.src n a, z) =
      B.str.comp m (F₂.eval (A.str.src n a, z)) (G₂.eval (A.str.src m a, z)) hc2_z := by
    rw [internalHomComp_eval, pastingMap_of_above_true m _ _ _ _ _ _ hzm]
    exact StreetOmegaPlusCat.comp_congr_cells rfl (by rw [hsa_mn]) _ hc2_z
  have ho₀_z : B.str.src m (B.str.comp n (F₁.eval (a, z)) (F₂.eval (A.str.src n a, z)) hcF_z) =
      B.str.tgt m (B.str.comp n (G₁.eval (A.str.src m a, z))
        (G₂.eval (A.str.src m a, z)) hcG_z) := by
    rw [← hev_F, ← hev_G]
    exact pasting_comp_cond m _ _ (internalHomComp n F₁ F₂ hF).isFunctor_eval
      (internalHomComp n G₁ G₂ hG).isFunctor_eval
      (isPastingComposable_of_src_eq_tgt ho₀) a hzm
  have ho₁_z : B.str.src n (B.str.comp m (F₁.eval (a, z)) (G₁.eval (A.str.src m a, z)) hc1_z) =
      B.str.tgt n (B.str.comp m (F₂.eval (A.str.src n a, z))
        (G₂.eval (A.str.src m a, z)) hc2_z) := by
    rw [← hev_1, ← hev_2]
    exact pasting_comp_cond n _ _ (internalHomComp m F₁ G₁ h₁).isFunctor_eval
      (internalHomComp m F₂ G₂ h₂).isFunctor_eval
      (isPastingComposable_of_src_eq_tgt ho₁) a hzn
  exact (StreetOmegaPlusCat.comp_congr_cells hev_F hev_G _ ho₀_z).trans
    ((B.str.interchange hmn hcF_z hcG_z hc1_z hc2_z ho₀_z ho₁_z).trans
      (StreetOmegaPlusCat.comp_congr_cells hev_1.symm hev_2.symm ho₁_z _))

private lemma internalHom_interchange {A B : OmegaPlusCat.{u}} {m n : ℕ} (hmn : m < n)
    (F₁ F₂ G₁ G₂ : InternalHomCarrier A B)
    (hF : internalHomSrc n F₁ = internalHomTgt n F₂)
    (hG : internalHomSrc n G₁ = internalHomTgt n G₂)
    (h₁ : internalHomSrc m F₁ = internalHomTgt m G₁)
    (h₂ : internalHomSrc m F₂ = internalHomTgt m G₂) :
    ∃ (ho₀ : (internalHomLevel A B m).src ((internalHomLevel A B n).comp F₁ F₂ hF) =
        (internalHomLevel A B m).tgt ((internalHomLevel A B n).comp G₁ G₂ hG))
      (ho₁ : (internalHomLevel A B n).src ((internalHomLevel A B m).comp F₁ G₁ h₁) =
        (internalHomLevel A B n).tgt ((internalHomLevel A B m).comp F₂ G₂ h₂)),
      (internalHomLevel A B m).comp
          ((internalHomLevel A B n).comp F₁ F₂ hF)
          ((internalHomLevel A B n).comp G₁ G₂ hG) ho₀ =
        (internalHomLevel A B n).comp
          ((internalHomLevel A B m).comp F₁ G₁ h₁)
          ((internalHomLevel A B m).comp F₂ G₂ h₂) ho₁ := by
  have ho₀ : internalHomSrc m (internalHomComp n F₁ F₂ hF) =
      internalHomTgt m (internalHomComp n G₁ G₂ hG) := by
    refine InternalHomCarrier.ext_eval fun a z ↦ ?_
    rw [internalHomSrc_eval, internalHomTgt_eval, internalHomComp_eval, internalHomComp_eval]
    cases z with
    | top =>
      rw [twoOmegaCofaceSrcMap_top, twoOmegaCofaceTgtMap_top,
        pastingMap_cell_lt_eq_G n _ _ _ _ _ a false hmn,
        pastingMap_cell_lt_eq_G n _ _ _ _ _ a true hmn]
      exact (isPastingComposable_of_src_eq_tgt h₂).at_n a
    | cell ε k =>
      rcases lt_or_ge k m with hkm | hmk
      · rw [twoOmegaCofaceSrcMap_cell_lt ε hkm, twoOmegaCofaceTgtMap_cell_lt ε hkm,
          pastingMap_cell_lt_eq_G n _ _ _ _ _ a ε (lt_trans hkm hmn),
          pastingMap_cell_lt_eq_G n _ _ _ _ _ a ε (lt_trans hkm hmn)]
        exact (isPastingComposable_of_src_eq_tgt h₂).below a ε hkm
      · rw [twoOmegaCofaceSrcMap_cell_ge ε hmk, twoOmegaCofaceTgtMap_cell_ge ε hmk,
          pastingMap_cell_lt_eq_G n _ _ _ _ _ a false hmn,
          pastingMap_cell_lt_eq_G n _ _ _ _ _ a true hmn]
        exact (isPastingComposable_of_src_eq_tgt h₂).at_n a
  obtain ⟨_, hs_comp₁⟩ := internalHomSrc_high_comp_low hmn F₁ G₁ h₁
  obtain ⟨_, ht_comp₂⟩ := internalHomTgt_high_comp_low hmn F₂ G₂ h₂
  have ho₁ : internalHomSrc n (internalHomComp m F₁ G₁ h₁) =
      internalHomTgt n (internalHomComp m F₂ G₂ h₂) := by
    rw [hs_comp₁, ht_comp₂]
    refine InternalHomCarrier.ext_eval fun a z ↦ ?_
    rw [internalHomComp_eval, internalHomComp_eval]
    cases hz : z.above m
    · rcases TwoOmega.cases_of_above_eq_false hz with ⟨ε, k, hlt, rfl⟩ | rfl | rfl
      · rw [pastingMap_cell_lt_eq_G m _ _ _ _ _ a ε hlt,
          pastingMap_cell_lt_eq_G m _ _ _ _ _ a ε hlt]
        exact congrArg (fun H ↦ H.eval (a, .cell ε k)) hG
      · rw [pastingMap_cell_false_n m _ _ _ _ _ a, pastingMap_cell_false_n m _ _ _ _ _ a]
        exact congrArg (fun H ↦ H.eval (a, .cell false m)) hG
      · rw [pastingMap_cell_true_n m _ _ _ _ _ a, pastingMap_cell_true_n m _ _ _ _ _ a]
        exact congrArg (fun H ↦ H.eval (a, .cell true m)) hF
    · rw [pastingMap_of_above_true m _ _ _ _ _ a hz,
        pastingMap_of_above_true m _ _ _ _ _ a hz]
      exact StreetOmegaPlusCat.comp_congr_cells
        (congrArg (fun H ↦ H.eval (a, z)) hF)
        (congrArg (fun H ↦ H.eval (A.str.src m a, z)) hG) _ _
  refine ⟨ho₀, ho₁, InternalHomCarrier.ext_eval fun a z ↦ ?_⟩
  change (internalHomComp m (internalHomComp n F₁ F₂ hF) (internalHomComp n G₁ G₂ hG) ho₀).eval
      (a, z) =
    (internalHomComp n (internalHomComp m F₁ G₁ h₁) (internalHomComp m F₂ G₂ h₂) ho₁).eval (a, z)
  rw [internalHomComp_eval, internalHomComp_eval]
  cases hzm : z.above m
  · rcases TwoOmega.cases_of_above_eq_false hzm with ⟨ε, k, hlt, rfl⟩ | rfl | rfl
    · have hkn : k < n := lt_trans hlt hmn
      rw [pastingMap_cell_lt_eq_G n _ _ _ _ _ a ε hkn,
        pastingMap_cell_lt_eq_G m _ _ _ _ _ a ε hlt,
        internalHomComp_eval, pastingMap_cell_lt_eq_G n _ _ _ _ _ a ε hkn,
        internalHomComp_eval, pastingMap_cell_lt_eq_G m _ _ _ _ _ a ε hlt]
    · rw [pastingMap_cell_lt_eq_G n _ _ _ _ _ a false hmn,
        pastingMap_cell_false_n m _ _ _ _ _ a,
        internalHomComp_eval, pastingMap_cell_lt_eq_G n _ _ _ _ _ a false hmn,
        internalHomComp_eval, pastingMap_cell_false_n m _ _ _ _ _ a]
    · rw [pastingMap_cell_lt_eq_G n _ _ _ _ _ a true hmn,
        pastingMap_cell_true_n m _ _ _ _ _ a,
        internalHomComp_eval, pastingMap_cell_lt_eq_G n _ _ _ _ _ a true hmn,
        internalHomComp_eval, pastingMap_cell_true_n m _ _ _ _ _ a]
  · rw [pastingMap_of_above_true m _ _ _ _ _ a hzm]
    cases hzn : z.above n
    · rcases TwoOmega.cases_of_above_eq_false hzn with ⟨ε, k, hlt, rfl⟩ | rfl | rfl
      · rw [pastingMap_cell_lt_eq_G n _ _ _ _ _ a ε hlt,
          internalHomComp_eval m F₂ G₂ h₂, pastingMap_of_above_true m _ _ _ _ _ a hzm]
        exact StreetOmegaPlusCat.comp_congr_cells
          ((internalHomComp_eval n F₁ F₂ hF _).trans
            (pastingMap_cell_lt_eq_G n _ _ F₁.isFunctor_eval F₂.isFunctor_eval
              (isPastingComposable_of_src_eq_tgt hF) a ε hlt))
          ((internalHomComp_eval n G₁ G₂ hG _).trans
            (pastingMap_cell_lt_eq_G n _ _ G₁.isFunctor_eval G₂.isFunctor_eval
              (isPastingComposable_of_src_eq_tgt hG) (A.str.src m a) ε hlt)) _ _
      · rw [pastingMap_cell_false_n n _ _ _ _ _ a,
          internalHomComp_eval m F₂ G₂ h₂, pastingMap_of_above_true m _ _ _ _ _ a hzm]
        exact StreetOmegaPlusCat.comp_congr_cells
          ((internalHomComp_eval n F₁ F₂ hF _).trans
            (pastingMap_cell_false_n n _ _ F₁.isFunctor_eval F₂.isFunctor_eval
              (isPastingComposable_of_src_eq_tgt hF) a))
          ((internalHomComp_eval n G₁ G₂ hG _).trans
            (pastingMap_cell_false_n n _ _ G₁.isFunctor_eval G₂.isFunctor_eval
              (isPastingComposable_of_src_eq_tgt hG) (A.str.src m a))) _ _
      · rw [pastingMap_cell_true_n n _ _ _ _ _ a,
          internalHomComp_eval m F₁ G₁ h₁, pastingMap_of_above_true m _ _ _ _ _ a hzm]
        exact StreetOmegaPlusCat.comp_congr_cells
          ((internalHomComp_eval n F₁ F₂ hF _).trans
            (pastingMap_cell_true_n n _ _ F₁.isFunctor_eval F₂.isFunctor_eval
              (isPastingComposable_of_src_eq_tgt hF) a))
          ((internalHomComp_eval n G₁ G₂ hG _).trans
            (pastingMap_cell_true_n n _ _ G₁.isFunctor_eval G₂.isFunctor_eval
              (isPastingComposable_of_src_eq_tgt hG) (A.str.src m a))) _ _
    · rw [pastingMap_of_above_true n _ _ _ _ _ a hzn]
      exact internalHom_interchange_above_high hmn hF hG h₁ h₂ ho₀ ho₁ a hzm hzn

/-- For every pair of dimensions $m < n$, `(internalHomLevel A B m, internalHomLevel A B n)` forms
a single-sorted strict $2$-category on `InternalHomCarrier A B`. -/
lemma isStreetTwoCat_internalHomLevel {A B : OmegaPlusCat.{u}} {m n : ℕ} (hmn : m < n) :
    IsStreetTwoCat (internalHomLevel A B m) (internalHomLevel A B n) := by
  have hco := twoOmegaCoface_comm_of_lt hmn
  rw [isStreetTwoCat_iff]
  refine ⟨fun F hF ↦ InternalHomCarrier.ext_eval fun a z ↦ by
      rw [StreetOneCat.isZeroCell_iff, internalHomLevel_src] at hF
      have hFm : ∀ w, F.eval (a, twoOmegaCofaceSrcMap m w) = F.eval (a, w) :=
        fun w ↦ by
          simpa only [internalHomSrc_eval] using congrArg (fun H ↦ H.eval (a, w)) hF
      rw [internalHomLevel_src, internalHomSrc_eval, ← hFm (twoOmegaCofaceSrcMap n z),
        hco.1 z, hFm z],
    fun F ↦ InternalHomCarrier.ext_eval fun a z ↦ by
      simp only [internalHomLevel_src, internalHomSrc_eval, hco.2.1 z],
    fun F ↦ InternalHomCarrier.ext_eval fun a z ↦ by
      simp only [internalHomLevel_src, internalHomSrc_eval, hco.1 z],
    fun F ↦ InternalHomCarrier.ext_eval fun a z ↦ by
      simp only [internalHomLevel_tgt, internalHomTgt_eval, hco.2.2.2.1 z],
    fun F ↦ InternalHomCarrier.ext_eval fun a z ↦ by
      simp only [internalHomLevel_tgt, internalHomTgt_eval, hco.2.2.1 z],
    fun F ↦ InternalHomCarrier.ext_eval fun a z ↦ by
      simp only [internalHomLevel_src, internalHomLevel_tgt, internalHomSrc_eval,
        internalHomTgt_eval, hco.2.2.2.2.2.1 z],
    fun F ↦ InternalHomCarrier.ext_eval fun a z ↦ by
      simp only [internalHomLevel_src, internalHomLevel_tgt, internalHomSrc_eval,
        internalHomTgt_eval, hco.2.2.2.2.1 z],
    fun F ↦ InternalHomCarrier.ext_eval fun a z ↦ by
      simp only [internalHomLevel_src, internalHomLevel_tgt, internalHomSrc_eval,
        internalHomTgt_eval, hco.2.2.2.2.2.2.2 z],
    fun F ↦ InternalHomCarrier.ext_eval fun a z ↦ by
      simp only [internalHomLevel_src, internalHomLevel_tgt, internalHomSrc_eval,
        internalHomTgt_eval, hco.2.2.2.2.2.2.1 z],
    internalHomSrc_high_comp_low hmn,
    internalHomTgt_high_comp_low hmn,
    fun F₁ F₂ G₁ G₂ hF hG h₁ h₂ ↦ internalHom_interchange hmn F₁ F₂ G₁ G₂ hF hG h₁ h₂⟩

/-- Single-sorted $\omega^+$-category structure on `InternalHomCarrier A B` induced by coface
boundaries and functorial pasting over $2_\omega$. -/
def internalHom (A B : OmegaPlusCat.{u}) : StreetOmegaPlusCat (InternalHomCarrier A B) where
  level := internalHomLevel A B
  twoCat {_ _} hmn := isStreetTwoCat_internalHomLevel hmn

/-- Unfolding equation for `OmegaPlusCat.internalHom`. -/
lemma internalHom_def (A B : OmegaPlusCat.{u}) :
    internalHom A B =
      { level := internalHomLevel A B
        twoCat := fun {_ _} hmn ↦ isStreetTwoCat_internalHomLevel hmn } := rfl

/-- Level-$n$ $1$-category structure of `OmegaPlusCat.internalHom A B`. -/
@[simp, grind =]
lemma internalHom_level (A B : OmegaPlusCat.{u}) (n : ℕ) :
    (internalHom A B).level n = internalHomLevel A B n := rfl

/-- Level-$n$ source map of `OmegaPlusCat.internalHom A B`. -/
@[simp, grind =]
lemma internalHom_src (A B : OmegaPlusCat.{u}) (n : ℕ) (F : InternalHomCarrier A B) :
    (internalHom A B).src n F = internalHomSrc n F := rfl

/-- Level-$n$ target map of `OmegaPlusCat.internalHom A B`. -/
@[simp, grind =]
lemma internalHom_tgt (A B : OmegaPlusCat.{u}) (n : ℕ) (F : InternalHomCarrier A B) :
    (internalHom A B).tgt n F = internalHomTgt n F := rfl

/-- Level-$n$ partial composition in `OmegaPlusCat.internalHom A B`. -/
@[simp, grind =]
lemma internalHom_comp (A B : OmegaPlusCat.{u}) (n : ℕ) (F G : InternalHomCarrier A B)
    (h : (internalHom A B).src n F = (internalHom A B).tgt n G) :
    (internalHom A B).comp n F G h = internalHomComp n F G h := rfl

/-- Bundled internal hom $\omega^+$-category $[A, B]$ in `OmegaPlusCat.{u}`. -/
def internalHomObj (A B : OmegaPlusCat.{u}) : OmegaPlusCat.{u} :=
  OmegaPlusCat.of (InternalHomCarrier A B) (internalHom A B)

/-- Unfolding equation for `OmegaPlusCat.internalHomObj`. -/
lemma internalHomObj_def (A B : OmegaPlusCat.{u}) :
    internalHomObj A B = OmegaPlusCat.of (InternalHomCarrier A B) (internalHom A B) := rfl

/-- Underlying carrier type of `OmegaPlusCat.internalHomObj A B`. -/
@[simp, grind =]
lemma internalHomObj_carrier (A B : OmegaPlusCat.{u}) :
    (internalHomObj A B).Carrier = InternalHomCarrier A B := rfl

/-- Underlying $\omega^+$-category structure of `OmegaPlusCat.internalHomObj A B`. -/
@[simp, grind =]
lemma internalHomObj_str (A B : OmegaPlusCat.{u}) :
    (internalHomObj A B).str = internalHom A B := rfl

/-- Postcomposition `F ↦ F ≫ Φ` with an $\omega^+$-functor `Φ : B ⟶ B'` is an $\omega^+$-functor
from `internalHom A B` to `internalHom A B'`. -/
lemma isOmegaPlusFunctor_postcomp (A : OmegaPlusCat.{u}) {B B' : OmegaPlusCat.{u}}
    (Φ : B ⟶ B') :
    IsOmegaPlusFunctor (internalHom A B) (internalHom A B') (fun F ↦ F ≫ Φ) := by
  rw [isOmegaPlusFunctor_iff]
  intro n
  rw [internalHom_level, internalHom_level, isStreetOneFunctor_iff]
  refine ⟨fun F ↦ by rw [internalHomLevel_src, internalHomLevel_src, internalHomSrc_def,
      internalHomSrc_def, Category.assoc],
    fun F ↦ by rw [internalHomLevel_tgt, internalHomLevel_tgt, internalHomTgt_def,
      internalHomTgt_def, Category.assoc],
    fun F G h ↦ ?_⟩
  have h₀ : internalHomSrc n F = internalHomTgt n G := h
  have h' : internalHomSrc n (F ≫ Φ) = internalHomTgt n (G ≫ Φ) := by
    rw [internalHomSrc_def, internalHomTgt_def, ← Category.assoc, ← Category.assoc,
      ← internalHomSrc_def, ← internalHomTgt_def, h₀]
  refine ⟨h', InternalHomCarrier.ext_eval fun a z ↦ ?_⟩
  change Φ.fn ((internalHomComp n F G h₀).eval (a, z)) =
    (internalHomComp n (F ≫ Φ) (G ≫ Φ) h').eval (a, z)
  rw [internalHomComp_eval, internalHomComp_eval]
  cases hz : z.above n
  · rcases TwoOmega.cases_of_above_eq_false hz with ⟨ε, k, hlt, rfl⟩ | rfl | rfl
    · rw [pastingMap_cell_lt_eq_G n _ _ _ _ _ a ε hlt,
        pastingMap_cell_lt_eq_G n _ _ _ _ _ a ε hlt]
      rfl
    · rw [pastingMap_cell_false_n n _ _ _ _ _ a, pastingMap_cell_false_n n _ _ _ _ _ a]
      rfl
    · rw [pastingMap_cell_true_n n _ _ _ _ _ a, pastingMap_cell_true_n n _ _ _ _ _ a]
      rfl
  · rw [pastingMap_of_above_true n _ _ _ _ _ a hz,
      pastingMap_of_above_true n _ _ _ _ _ a hz]
    exact Φ.isFunctor.map_comp n
      (pasting_comp_cond n _ _ F.isFunctor_eval G.isFunctor_eval
        (isPastingComposable_of_src_eq_tgt h₀) a hz)
      (pasting_comp_cond n _ _ (InternalHomCarrier.isFunctor_eval (F ≫ Φ))
        (InternalHomCarrier.isFunctor_eval (G ≫ Φ))
        (isPastingComposable_of_src_eq_tgt h') a hz)

/-- Covariant internal hom functor `[A, -] : OmegaPlusCat.{u} ⥤ OmegaPlusCat.{u}` acting on
morphisms by postcomposition. -/
def expFunctor (A : OmegaPlusCat.{u}) : OmegaPlusCat.{u} ⥤ OmegaPlusCat.{u} where
  obj B := internalHomObj A B
  map Φ := Hom.mk' (fun F ↦ F ≫ Φ) (isOmegaPlusFunctor_postcomp A Φ)
  map_id _ := Hom.ext_fn (funext fun _ ↦ Category.comp_id _)
  map_comp f g := Hom.ext_fn (funext fun F ↦ Category.assoc F f g)

/-- Unfolding equation for `OmegaPlusCat.expFunctor`. -/
lemma expFunctor_def (A : OmegaPlusCat.{u}) :
    expFunctor A =
      { obj := fun B ↦ internalHomObj A B
        map := fun Φ ↦ Hom.mk' (fun F ↦ F ≫ Φ) (isOmegaPlusFunctor_postcomp A Φ)
        map_id := (expFunctor A).map_id
        map_comp := (expFunctor A).map_comp } := rfl

/-- Object action of `OmegaPlusCat.expFunctor A`. -/
@[simp, grind =]
lemma expFunctor_obj (A B : OmegaPlusCat.{u}) :
    (expFunctor A).obj B = internalHomObj A B := rfl

/-- Underlying cell map of `(OmegaPlusCat.expFunctor A).map Φ`. -/
@[simp, grind =]
lemma expFunctor_map_fn (A : OmegaPlusCat.{u}) {B B' : OmegaPlusCat.{u}}
    (Φ : B ⟶ B') (F : InternalHomCarrier A B) :
    ((expFunctor A).map Φ).fn F = F ≫ Φ := rfl

/-- Whenever `A` is nonempty and `B` has a nontrivial underlying cell type,
`InternalHomCarrier A B` is nontrivial, witnessed by distinct evaluation morphisms factored through
`prodSnd A twoOmegaObj`. -/
instance instNontrivialInternalHomCarrier (A B : OmegaPlusCat.{u}) [Nonempty A] [Nontrivial B] :
    Nontrivial (InternalHomCarrier A B) := by
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨b₁, b₂, hb⟩ := exists_pair_ne B
  refine ⟨⟨prodSnd A twoOmegaObj.{u} ≫ (twoOmegaHomEquiv B).symm b₁,
    prodSnd A twoOmegaObj.{u} ≫ (twoOmegaHomEquiv B).symm b₂, fun h ↦ hb ?_⟩⟩
  have htop : twoOmegaHomEquiv B ((twoOmegaHomEquiv B).symm b₁) =
      twoOmegaHomEquiv B ((twoOmegaHomEquiv B).symm b₂) :=
    congrArg (fun F : InternalHomCarrier A B ↦ F.fn (a, ULift.up .top)) h
  exact ((twoOmegaHomEquiv B).apply_symm_apply b₁).symm.trans
    (htop.trans ((twoOmegaHomEquiv B).apply_symm_apply b₂))

/-- Non-vacuity witness on `InternalHomCarrier twoOmegaObj twoOmegaObj`: for every dimension `n`,
there exist composable elements `F` and `G` in `internalHom twoOmegaObj twoOmegaObj` such that `F`
is not an $n$-cell, `G` is an $n$-cell, and their level-`n` composite equals `F`. -/
lemma exists_nontrivial_internalHom (n : ℕ) :
    ∃ (F G : InternalHomCarrier twoOmegaObj.{u} twoOmegaObj.{u})
      (h : (internalHom twoOmegaObj.{u} twoOmegaObj.{u}).src n F =
        (internalHom twoOmegaObj.{u} twoOmegaObj.{u}).tgt n G),
      ¬ (internalHom twoOmegaObj.{u} twoOmegaObj.{u}).IsNCell n F ∧
      (internalHom twoOmegaObj.{u} twoOmegaObj.{u}).IsNCell n G ∧
      (internalHom twoOmegaObj.{u} twoOmegaObj.{u}).comp n F G h = F := by
  let F : InternalHomCarrier twoOmegaObj.{u} twoOmegaObj.{u} :=
    prodSnd twoOmegaObj.{u} twoOmegaObj.{u}
  let G : InternalHomCarrier twoOmegaObj.{u} twoOmegaObj.{u} :=
    prodSnd twoOmegaObj.{u} twoOmegaObj.{u} ≫ twoOmegaCofaceSrc.{u} n
  have hFG : (internalHom twoOmegaObj.{u} twoOmegaObj.{u}).src n F =
      (internalHom twoOmegaObj.{u} twoOmegaObj.{u}).tgt n G := by
    refine InternalHomCarrier.ext_eval fun a z ↦ ?_
    rw [internalHom_src, internalHom_tgt, internalHomSrc_eval, internalHomTgt_eval]
    change ULift.up (twoOmegaCofaceSrcMap n z) =
      ULift.up (twoOmegaCofaceSrcMap n (twoOmegaCofaceTgtMap n z))
    rw [twoOmegaCofaceTgtMap_src]
  refine ⟨F, G, hFG, ?_, ?_, ?_⟩
  · rw [StreetOmegaPlusCat.isNCell_iff, internalHom_src]
    intro hF
    have htop := congrArg (fun H : InternalHomCarrier twoOmegaObj.{u} twoOmegaObj.{u} ↦
      (InternalHomCarrier.eval H (ULift.up .top, .top)).down) hF
    change twoOmegaCofaceSrcMap n .top = .top at htop
    rw [twoOmegaCofaceSrcMap_top] at htop
    cases htop
  · rw [StreetOmegaPlusCat.isNCell_iff, internalHom_src]
    refine InternalHomCarrier.ext_eval fun _ z ↦ ?_
    rw [internalHomSrc_eval]
    change ULift.up (twoOmegaCofaceSrcMap n (twoOmegaCofaceSrcMap n z)) =
      ULift.up (twoOmegaCofaceSrcMap n z)
    rw [twoOmegaCofaceSrcMap_idem]
  · have hGt : (internalHom twoOmegaObj.{u} twoOmegaObj.{u}).tgt n G = G := by
      refine InternalHomCarrier.ext_eval fun _ z ↦ ?_
      rw [internalHom_tgt, internalHomTgt_eval]
      change ULift.up (twoOmegaCofaceSrcMap n (twoOmegaCofaceTgtMap n z)) =
        ULift.up (twoOmegaCofaceSrcMap n z)
      rw [twoOmegaCofaceTgtMap_src]
    exact (internalHom twoOmegaObj.{u} twoOmegaObj.{u}).comp_right_id n hGt hFG

end OmegaPlusCatStructure

end OmegaPlusCat

end CategoryTheory
