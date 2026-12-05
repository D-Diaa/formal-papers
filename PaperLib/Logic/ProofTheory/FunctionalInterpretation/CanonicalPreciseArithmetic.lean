/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.ProofTheory.FunctionalInterpretation.PreciseArithmetic
public import PaperLib.Logic.ProofTheory.FunctionalInterpretation.CanonicalFunctionTypes
import PaperLib.Logic.ProofTheory.FunctionalInterpretation.MainSoundness

/-!
# Canonical-upon-Precise Functional Interpretation $\mathcal{I}^{\mathrm{cp}}$ and $\mathcal{C}^=$

This module constructs and analyzes the canonical-upon-precise functional interpretation
$\mathcal{I}^{\mathrm{cp}}$ of Heyting arithmetic in all finite types $\mathbf{HA}^\omega$,
together with its realizable type-structure $\mathcal{C}^=$ of pointwise continuous type-2
functionals. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `FunctionalInterpretation.icpGroundPos`, `FunctionalInterpretation.icpGroundNeg`,
  `FunctionalInterpretation.icpGroundRel`, `FunctionalInterpretation.icpBaseInterp`:
  ground precise witnessing specification at $\mathbb{N}$ and $\mathbb{B}$ and its canonical
  extension $\mathcal{I}^{\mathrm{cp}}$ to all finite function types.
- `FunctionalInterpretation.arithBoolSortSpec`: Boolean sort specification for `arithLang`.
- `FunctionalInterpretation.natPredSrcTerm`, `FunctionalInterpretation.natSubSrcTerm`:
  combinatory source terms for predecessor and truncated subtraction in `arithLang`.
- `FunctionalInterpretation.contType2Formula`, `FunctionalInterpretation.extType2Formula`:
  sentences expressing pointwise continuity and extensionality of type-2 functionals in
  $\mathbf{HA}^\omega$.
- `FunctionalInterpretation.cEqCarrier`: continuous realizable type-structure $\mathcal{C}^=$
  over pure arithmetical finite types.
- `FunctionalInterpretation.existsNonzeroFunctional`: discontinuous existential test functional
  witnessing the strict inclusion $\mathcal{C}^=_2 \subsetneq \mathcal{S}_2$.

## Main results

- `FunctionalInterpretation.icp_type0_rel_iff`, `FunctionalInterpretation.icp_type1_rel_iff`,
  `FunctionalInterpretation.icp_type2_rel_iff`: explicit $\mathcal{U}^{\mathrm{cp}}$-
  interpretations of the type-informative predicates at types 0, 1, and 2.
- `FunctionalInterpretation.icp_zero_interp`, `FunctionalInterpretation.icp_succ_interp`,
  `FunctionalInterpretation.icp_boolZero_interp`, `FunctionalInterpretation.icp_boolOne_interp`,
  `FunctionalInterpretation.icp_cond_interp`, `FunctionalInterpretation.icp_rec_interp`:
  $\mathcal{U}^{\mathrm{cp}}$-interpretability of the arithmetical and Boolean constants of
  $\mathbf{HA}^\omega$.
- `FunctionalInterpretation.icp_isTypeInformativeBaseInterp`,
  `FunctionalInterpretation.icp_isISoundBaseInterp`: type-informativeness and $\mathcal{I}$-
  soundness of $\mathcal{I}^{\mathrm{cp}}$ for $\mathbf{HA}^\omega$.
- `FunctionalInterpretation.icp_contType2_isIInterpretable`,
  `FunctionalInterpretation.seqDeriv_contType2_imp_extType2`,
  `FunctionalInterpretation.icp_extType2_isIInterpretable`: $\mathcal{I}^{\mathrm{cp}}$-
  interpretability of type-2 pointwise continuity and extensionality.
- `FunctionalInterpretation.cEq_isModelOfGodelT`, `FunctionalInterpretation.cEq_type0_eq_univ`,
  `FunctionalInterpretation.cEq_type1_eq_univ`, `FunctionalInterpretation.mem_cEq_type2_iff`,
  `FunctionalInterpretation.evalAtZero_mem_cEq_type2`,
  `FunctionalInterpretation.existsNonzero_not_mem_cEq_type2`: model of Gödel's $\mathbf{T}$,
  low-type characterizations, and positive/negative continuity witnesses for $\mathcal{C}^=$.

## Implementation notes

- All combinatory and recursor witnesses are constructed in the cast-free reverse-context
  star-calculus over `ArithTargetConst` and verified unconditionally under standard Lean axioms.

## References

- F. Ferreira and P. Oliva, *The Uniform Functional Interpretation with Informative Types*,
  arXiv:2508.12781 (2025), doi:10.48550/arxiv.2508.12781.
- U. Kohlenbach, *Applied Proof Theory: Proof Interpretations and Their Use in Mathematics*,
  Springer Monographs in Mathematics, Springer, Berlin, 2008, doi:10.1007/978-3-540-77533-1,
  ISBN `978-3-540-77532-4`.

## Tags

functional interpretation, type-informative, Heyting arithmetic, Godel T, continuous functionals
-/

public section

namespace FunctionalInterpretation

/-! ### Ground precise data and the $\mathcal{I}^{\mathrm{cp}}$ base interpretation -/

/-- Positive witnessing star-type tuple for ground sorts under $\mathcal{I}^{\mathrm{cp}}$:
each ground sort $X \in \{\mathbb{N}, \mathbb{B}\}$ carries a single precise witness of type $X$. -/
@[expose]
def icpGroundPos : ArithGround → List (StarType ArithGround) :=
  fun X ↦ [.ground X]

/-- Negative witnessing star-type tuple for ground sorts under $\mathcal{I}^{\mathrm{cp}}$:
ground sorts carry no negative witnesses. -/
@[expose]
def icpGroundNeg : ArithGround → List (StarType ArithGround) :=
  fun _ ↦ []

/-- Ground precise information relation for $\mathcal{I}^{\mathrm{cp}}$:
$\langle \mathcal{I}_X(x) \rangle^{p} \iff x = p$. -/
@[expose]
def icpGroundRel : ∀ X : ArithGround, arithGroundCarrier X →
    TupleVal arithGroundCarrier (icpGroundPos X) →
    TupleVal arithGroundCarrier (icpGroundNeg X) → Prop :=
  fun _ x p _ ↦ x = p.1

/-- The canonical-upon-precise base interpretation $\mathcal{I}^{\mathrm{cp}}$ of
$\mathbf{HA}^\omega$: precise at the ground sorts $\mathbb{N}$ and $\mathbb{B}$, and extended
canonically to all finite function types. -/
@[expose]
def icpBaseInterp : BaseInterp arithLang.withTypePreds fullArithStructure.toWithTypePreds
    ArithGround arithGroundCarrier :=
  BaseInterp.canonicalTypeBase emptyArithBaseInterp icpGroundPos icpGroundNeg icpGroundRel

lemma icpGroundPos_def : icpGroundPos = fun X ↦ [.ground X] := rfl

lemma icpGroundNeg_def : icpGroundNeg = fun _ ↦ [] := rfl

lemma icpGroundRel_def : icpGroundRel = fun _ x p _ ↦ x = p.1 := rfl

lemma icpBaseInterp_def : icpBaseInterp =
    BaseInterp.canonicalTypeBase emptyArithBaseInterp icpGroundPos icpGroundNeg icpGroundRel := rfl

@[simp] lemma icpGroundPos_apply (X : ArithGround) : icpGroundPos X = [.ground X] := rfl

@[simp] lemma icpGroundNeg_apply (X : ArithGround) : icpGroundNeg X = [] := rfl

@[simp] lemma icpGroundRel_apply (X : ArithGround) (x : arithGroundCarrier X)
    (p : TupleVal arithGroundCarrier [.ground X]) (q : TupleVal arithGroundCarrier []) :
    icpGroundRel X x p q ↔ x = p.1 := Iff.rfl

lemma icpBaseInterp_typePosTypes_ground (X : ArithGround) :
    icpBaseInterp.typePosTypes (.ground X) = [.ground X] := rfl

lemma icpBaseInterp_typeNegTypes_ground (X : ArithGround) :
    icpBaseInterp.typeNegTypes (.ground X) = [] := rfl

@[simp] lemma icpBaseInterp_typeRel_ground (X : ArithGround) (x : arithGroundCarrier X)
    (p : TupleVal arithGroundCarrier [.ground X]) (q : TupleVal arithGroundCarrier []) :
    icpBaseInterp.typeRel (.ground X) x p q ↔ x = p.1 := Iff.rfl

lemma icpBaseInterp_typePosTypes_arrow (ρ σ : ArithType) :
    icpBaseInterp.typePosTypes (.arrow ρ σ) =
      funTuple (icpBaseInterp.typePosTypes ρ) (icpBaseInterp.typePosTypes σ) ++
        funTuple (icpBaseInterp.typePosTypes ρ ++ icpBaseInterp.typeNegTypes σ)
          (starTuple (icpBaseInterp.typeNegTypes ρ)) := rfl

lemma icpBaseInterp_typeNegTypes_arrow (ρ σ : ArithType) :
    icpBaseInterp.typeNegTypes (.arrow ρ σ) =
      icpBaseInterp.typePosTypes ρ ++ icpBaseInterp.typeNegTypes σ := rfl

lemma icpBaseInterp_typeRel_arrow (ρ σ : ArithType)
    (h : fullArithStructure.carrier (.arrow ρ σ))
    (fg : TupleVal arithGroundCarrier (icpBaseInterp.typePosTypes (.arrow ρ σ)))
    (ad : TupleVal arithGroundCarrier (icpBaseInterp.typeNegTypes (.arrow ρ σ))) :
    icpBaseInterp.typeRel (.arrow ρ σ) h fg ad ↔
      ∀ x : fullArithStructure.carrier ρ,
        (∀ pb : TupleVal arithGroundCarrier (icpBaseInterp.typeNegTypes ρ),
          TupleVal.mem pb (TupleVal.applyTuple (TupleVal.splitRight fg) ad) →
            icpBaseInterp.typeRel ρ x (TupleVal.splitLeft ad) pb) →
        icpBaseInterp.typeRel σ (h x)
          (TupleVal.applyTuple (TupleVal.splitLeft fg) (TupleVal.splitLeft ad))
          (TupleVal.splitRight ad) := Iff.rfl

lemma icpBaseInterp_typePosTypes_nat :
    icpBaseInterp.typePosTypes (.ground .nat) = [.ground .nat] := rfl

lemma icpBaseInterp_typePosTypes_bool :
    icpBaseInterp.typePosTypes (.ground .bool) = [.ground .bool] := rfl

lemma icpBaseInterp_typeNegTypes_nat :
    icpBaseInterp.typeNegTypes (.ground .nat) = [] := rfl

lemma icpBaseInterp_typeNegTypes_bool :
    icpBaseInterp.typeNegTypes (.ground .bool) = [] := rfl

lemma icpBaseInterp_typeRel_nat (x : ℕ) (p : TupleVal arithGroundCarrier [.ground .nat])
    (q : TupleVal arithGroundCarrier []) :
    icpBaseInterp.typeRel (.ground .nat) x p q ↔ x = p.1 := Iff.rfl

lemma icpBaseInterp_typeRel_bool (b : Bool) (p : TupleVal arithGroundCarrier [.ground .bool])
    (q : TupleVal arithGroundCarrier []) :
    icpBaseInterp.typeRel (.ground .bool) b p q ↔ b = p.1 := Iff.rfl

/-! ### Explicit $\mathcal{U}^{\mathrm{cp}}$-interpretations at types 0, 1, and 2 -/

/-- Positive witnessing star types at type 0 ($\mathbb{N}$). -/
lemma icp_type0_pos :
    icpBaseInterp.typePosTypes (.ground .nat) = [.ground .nat] := rfl

/-- Negative witnessing star types at type 0 ($\mathbb{N}$). -/
lemma icp_type0_neg :
    icpBaseInterp.typeNegTypes (.ground .nat) = [] := rfl

/-- Explicit $\mathcal{U}^{\mathrm{cp}}$-interpretation at type 0:
$\langle \mathcal{I}_{\mathbb{N}}(x) \rangle^{n} \iff x = n$. -/
theorem icp_type0_rel_iff (x : ℕ) (p : TupleVal arithGroundCarrier [.ground .nat])
    (q : TupleVal arithGroundCarrier []) :
    icpBaseInterp.typeRel (.ground .nat) x p q ↔ x = p.1 :=
  Iff.rfl

/-- Positive witnessing star types at type 1 ($\mathbb{N} \to \mathbb{N}$). -/
lemma icp_type1_pos :
    icpBaseInterp.typePosTypes (.arrow (.ground .nat) (.ground .nat)) =
      [.arrow (.ground .nat) (.ground .nat)] := rfl

/-- Negative witnessing star types at type 1 ($\mathbb{N} \to \mathbb{N}$). -/
lemma icp_type1_neg :
    icpBaseInterp.typeNegTypes (.arrow (.ground .nat) (.ground .nat)) =
      [.ground .nat] := rfl

/-- Explicit $\mathcal{U}^{\mathrm{cp}}$-interpretation at type 1:
$\langle \mathcal{I}_{\mathbb{N} \to \mathbb{N}}(f) \rangle^{g}_{k} \iff f k = g k$. -/
theorem icp_type1_rel_iff (f : ℕ → ℕ)
    (p : TupleVal arithGroundCarrier [.arrow (.ground .nat) (.ground .nat)])
    (q : TupleVal arithGroundCarrier [.ground .nat]) :
    icpBaseInterp.typeRel (.arrow (.ground .nat) (.ground .nat)) f p q ↔ f q.1 = p.1 q.1 := by
  rcases p with ⟨g, ⟨⟩⟩
  rcases q with ⟨k, ⟨⟩⟩
  erw [icpBaseInterp_typeRel_arrow]
  constructor
  · intro h
    exact h k (fun _ _ ↦ rfl)
  · intro h x hx
    have hxk : x = k := hx PUnit.unit trivial
    subst hxk
    exact h

/-- Positive witnessing star types at type 2 ($(\mathbb{N} \to \mathbb{N}) \to \mathbb{N}$):
a pair $(\Psi, \mu)$ of a functional $\Psi : (\mathbb{N} \to \mathbb{N}) \to \mathbb{N}$ and
a finite-set modulus $\mu : (\mathbb{N} \to \mathbb{N}) \to \mathbb{N}^*$. -/
lemma icp_type2_pos :
    icpBaseInterp.typePosTypes
        (.arrow (.arrow (.ground .nat) (.ground .nat)) (.ground .nat)) =
      [.arrow (.arrow (.ground .nat) (.ground .nat)) (.ground .nat),
       .arrow (.arrow (.ground .nat) (.ground .nat)) (.star (.ground .nat))] := rfl

/-- Negative witnessing star types at type 2 ($(\mathbb{N} \to \mathbb{N}) \to \mathbb{N}$):
a function $h : \mathbb{N} \to \mathbb{N}$. -/
lemma icp_type2_neg :
    icpBaseInterp.typeNegTypes
        (.arrow (.arrow (.ground .nat) (.ground .nat)) (.ground .nat)) =
      [.arrow (.ground .nat) (.ground .nat)] := rfl

/-- Explicit $\mathcal{U}^{\mathrm{cp}}$-interpretation at type 2:
$\langle \mathcal{I}_{(\mathbb{N}\to\mathbb{N})\to\mathbb{N}}(\Phi) \rangle^{\Psi, \mu}_{h}
\iff \forall f, (\forall k \in \mu h, f k = h k) \to \Phi f = \Psi h$. -/
theorem icp_type2_rel_iff (Φ : (ℕ → ℕ) → ℕ)
    (Ψ : (ℕ → ℕ) → ℕ) (μ : (ℕ → ℕ) → NonemptyFinSet ℕ) (h : ℕ → ℕ) :
    icpBaseInterp.typeRel
        (.arrow (.arrow (.ground .nat) (.ground .nat)) (.ground .nat)) Φ
        (Ψ, μ, PUnit.unit) (h, PUnit.unit) ↔
      ∀ f : ℕ → ℕ, (∀ k ∈ μ h, f k = h k) → Φ f = Ψ h := by
  erw [icpBaseInterp_typeRel_arrow]
  refine forall_congr' fun f ↦ imp_congr ?_ Iff.rfl
  constructor
  · intro hf k hk
    exact (icp_type1_rel_iff f (h, PUnit.unit) (k, PUnit.unit)).mp (hf (k, PUnit.unit) ⟨hk,
      trivial⟩)
  · intro hf pb hpb
    rcases pb with ⟨k, ⟨⟩⟩
    exact (icp_type1_rel_iff f (h, PUnit.unit) (k, PUnit.unit)).mpr (hf k hpb.1)

/-! ### $\mathcal{U}^{\mathrm{cp}}$-interpretability of arithmetical and Boolean constants -/

/-- Boolean sort specification for `arithLang`. -/
@[expose]
def arithBoolSortSpec : BoolSortSpec arithLang where
  boolSort := .bool
  boolZero := .boolZero
  boolOne := .boolOne
  condConst := .condConst

/-- $\mathcal{U}^{\mathrm{cp}}$-interpretability of the zero constant $0 : \mathbb{N}$. -/
theorem icp_zero_interp :
    icpBaseInterp.IsUInterpretable arithTargetInterp arithWitDomain
      (SrcFormula.typePred (.ground .nat)
        (SrcTerm.const (L := arithLang.withTypePreds) (Γ := []) .zero)) :=
  ⟨.cons (.const .zero) .nil, fun _ _ _ ↦ rfl⟩

/-- $\mathcal{U}^{\mathrm{cp}}$-interpretability of the successor constant
$\mathrm{Succ} : \mathbb{N} \to \mathbb{N}$. -/
theorem icp_succ_interp :
    icpBaseInterp.IsUInterpretable arithTargetInterp arithWitDomain
      (SrcFormula.typePred (.arrow (.ground .nat) (.ground .nat))
        (SrcTerm.const (L := arithLang.withTypePreds) (Γ := []) .succ)) := by
  refine ⟨.cons (.const .succ) .nil, fun _ q _ ↦ ?_⟩
  exact (icp_type1_rel_iff Nat.succ (Nat.succ, PUnit.unit) q).mpr rfl

/-- $\mathcal{U}^{\mathrm{cp}}$-interpretability of the Boolean truth constant
$0_{\mathbb{B}} : \mathbb{B}$. -/
theorem icp_boolZero_interp :
    icpBaseInterp.IsUInterpretable arithTargetInterp arithWitDomain
      (SrcFormula.typePred (.ground .bool)
        (SrcTerm.const (L := arithLang.withTypePreds) (Γ := []) .boolZero)) :=
  ⟨.cons (.const .boolZero) .nil, fun _ _ _ ↦ rfl⟩

/-- $\mathcal{U}^{\mathrm{cp}}$-interpretability of the Boolean falsity constant
$1_{\mathbb{B}} : \mathbb{B}$. -/
theorem icp_boolOne_interp :
    icpBaseInterp.IsUInterpretable arithTargetInterp arithWitDomain
      (SrcFormula.typePred (.ground .bool)
        (SrcTerm.const (L := arithLang.withTypePreds) (Γ := []) .boolOne)) :=
  ⟨.cons (.const .boolOne) .nil, fun _ _ _ ↦ rfl⟩

/-- $\mathcal{U}^{\mathrm{cp}}$-interpretability of the conditional constant
$\mathrm{Cond}_\sigma : \mathbb{B} \to \sigma \to \sigma \to \sigma$ at every type $\sigma$. -/
theorem icp_cond_interp (σ : ArithType) :
    icpBaseInterp.IsUInterpretable arithTargetInterp arithWitDomain
      (SrcFormula.typePred (.arrow (.ground .bool) (.arrow σ (.arrow σ σ)))
        (SrcTerm.const (L := arithLang.withTypePreds) (Γ := []) (.condConst σ))) :=
  BaseInterp.canonicalTypeBase_cond_interp_of_targetCond emptyArithBaseInterp icpGroundPos
    icpGroundNeg icpGroundRel arithTargetInterp arithWitDomain arithBoolSortSpec
    (fun b ↦ by cases b <;> [exact Or.inr rfl; exact Or.inl rfl]) σ
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (.ground .bool) rfl rfl (fun τ ↦ .const (.condConst τ))
    (fun a _ h _ u v ↦ by
      let b : Bool := a.1
      have hb : true = b := h
      change (if b then u else v) = u
      rw [← hb]; rfl)
    (fun a _ h _ u v ↦ by
      let b : Bool := a.1
      have hb : false = b := h
      change (if b then u else v) = v
      rw [← hb]; rfl)

private def extractPhiTerm {Γ : List (StarType ArithGround)}
    (αs βs : List (StarType ArithGround))
    (pStep : StarTermTuple ArithTargetConst Γ
      (funTuple [StarType.ground ArithGround.nat]
        (funTuple αs αs ++ funTuple (αs ++ βs) (starTuple βs)) ++ [])) :
    StarTermTuple ArithTargetConst Γ (funTuple (.ground .nat :: αs) αs) :=
  let v := StarTermTuple.varsRevPrefix (C := ArithTargetConst) (.ground .nat :: αs) Γ
  let pStep' := pStep.weakenRev (.ground .nat :: αs)
  let appK := StarTermTuple.applyTermTuple pStep'.splitLeft (.cons v.head .nil)
  StarTermTuple.lamsTuple (StarTermTuple.applyTermTuple appK.splitLeft v.tail)

private def extractBTerm {Γ : List (StarType ArithGround)}
    (αs βs : List (StarType ArithGround))
    (pStep : StarTermTuple ArithTargetConst Γ
      (funTuple [StarType.ground ArithGround.nat]
        (funTuple αs αs ++ funTuple (αs ++ βs) (starTuple βs)) ++ [])) :
    StarTermTuple ArithTargetConst Γ (funTuple (.ground .nat :: (αs ++ βs)) (starTuple βs)) :=
  let v := StarTermTuple.varsRevPrefix (C := ArithTargetConst) (.ground .nat :: (αs ++ βs)) Γ
  let pStep' := pStep.weakenRev (.ground .nat :: (αs ++ βs))
  let appK := StarTermTuple.applyTermTuple pStep'.splitLeft (.cons v.head .nil)
  StarTermTuple.lamsTuple (StarTermTuple.applyTermTuple appK.splitRight v.tail)

private lemma eval_extractPhiTerm {Γ : List (StarType ArithGround)}
    (αs βs : List (StarType ArithGround))
    (pStep : StarTermTuple ArithTargetConst Γ
      (funTuple [StarType.ground ArithGround.nat]
        (funTuple αs αs ++ funTuple (αs ++ βs) (starTuple βs)) ++ []))
    (γ : TupleVal arithGroundCarrier Γ) (k : ℕ) (u : TupleVal arithGroundCarrier αs) :
    TupleVal.applyTuple ((extractPhiTerm αs βs pStep).eval arithTargetInterp γ) (k, u) =
      TupleVal.applyTuple
        (TupleVal.applyTuple (pStep.eval arithTargetInterp γ).splitLeft (k, PUnit.unit)).splitLeft
        u := by
  dsimp only [extractPhiTerm]
  erw [StarTermTuple.eval_lamsTuple]
  simp only [StarTermTuple.eval_applyTermTuple, StarTermTuple.eval_splitLeft,
    StarTermTuple.eval_cons, StarTermTuple.eval_head, StarTermTuple.eval_tail,
    StarTermTuple.eval_nil]
  erw [StarTermTuple.eval_weakenRev, StarTermTuple.eval_varsRevPrefix]

private lemma eval_extractBTerm {Γ : List (StarType ArithGround)}
    (αs βs : List (StarType ArithGround))
    (pStep : StarTermTuple ArithTargetConst Γ
      (funTuple [StarType.ground ArithGround.nat]
        (funTuple αs αs ++ funTuple (αs ++ βs) (starTuple βs)) ++ []))
    (γ : TupleVal arithGroundCarrier Γ) (k : ℕ) (ub : TupleVal arithGroundCarrier (αs ++ βs)) :
    TupleVal.applyTuple ((extractBTerm αs βs pStep).eval arithTargetInterp γ) (k, ub) =
      TupleVal.applyTuple
        (TupleVal.applyTuple (pStep.eval arithTargetInterp γ).splitLeft (k, PUnit.unit)).splitRight
        ub := by
  dsimp only [extractBTerm]
  erw [StarTermTuple.eval_lamsTuple]
  simp only [StarTermTuple.eval_applyTermTuple, StarTermTuple.eval_splitLeft,
    StarTermTuple.eval_splitRight, StarTermTuple.eval_cons, StarTermTuple.eval_head,
    StarTermTuple.eval_tail, StarTermTuple.eval_nil]
  erw [StarTermTuple.eval_weakenRev, StarTermTuple.eval_varsRevPrefix]

private def nilArithTuple : TupleVal arithGroundCarrier [] := PUnit.unit

private abbrev recStepPos (αs βs : List (StarType ArithGround)) : List (StarType ArithGround) :=
  funTuple [.ground .nat] (funTuple αs αs ++ funTuple (αs ++ βs) (starTuple βs)) ++ []

private def recG2Term (αs βs : List (StarType ArithGround)) :
    StarTermTuple ArithTargetConst [.ground .nat]
      (funTuple (αs ++ (recStepPos αs βs ++ βs)) (starTuple βs)) :=
  let Γ₁ : List (StarType ArithGround) := [.ground .nat]
  let n₁ : StarTerm ArithTargetConst Γ₁ (.ground .nat) := .var .here
  let v₂ := StarTermTuple.varsRevPrefix (C := ArithTargetConst) (αs ++ (recStepPos αs βs ++ βs)) Γ₁
  let n₂ := n₁.weakenRev (αs ++ (recStepPos αs βs ++ βs))
  StarTermTuple.lamsTuple
    (backwardSeqTermTuple αs βs n₂ v₂.splitLeft (extractPhiTerm αs βs v₂.splitRight.splitLeft)
      (extractBTerm αs βs v₂.splitRight.splitLeft) v₂.splitRight.splitRight n₂)

private def recF3Term (αs βs : List (StarType ArithGround)) :
    StarTermTuple ArithTargetConst (αs.reverseAux [.ground .nat])
      (funTuple (recStepPos αs βs) αs) :=
  let Γa : List (StarType ArithGround) := αs.reverseAux [.ground .nat]
  let n_a : StarTerm ArithTargetConst Γa (.ground .nat) :=
    (StarTerm.var (C := ArithTargetConst) (Γ := [.ground .nat]) .here).weakenRev αs
  let a_a := StarTermTuple.varsRevPrefix (C := ArithTargetConst) αs [.ground .nat]
  let pStep₃ := StarTermTuple.varsRevPrefix (C := ArithTargetConst) (recStepPos αs βs) Γa
  StarTermTuple.lamsTuple
    (iterTermTuple (n_a.weakenRev (recStepPos αs βs)) (a_a.weakenRev (recStepPos αs βs))
      (extractPhiTerm αs βs pStep₃))

private def recG3Term (αs βs : List (StarType ArithGround)) :
    StarTermTuple ArithTargetConst (αs.reverseAux [.ground .nat])
      (funTuple (recStepPos αs βs ++ βs) (starTuple (.ground .nat :: (αs ++ βs)))) :=
  let Γa : List (StarType ArithGround) := αs.reverseAux [.ground .nat]
  let Γ₄ : List (StarType ArithGround) := (recStepPos αs βs ++ βs).reverseAux Γa
  let n₄ : StarTerm ArithTargetConst Γ₄ (.ground .nat) :=
    ((StarTerm.var (C := ArithTargetConst) (Γ := [.ground .nat]) .here).weakenRev αs).weakenRev
      (recStepPos αs βs ++ βs)
  let a₄ := (StarTermTuple.varsRevPrefix (C := ArithTargetConst) αs [.ground .nat]).weakenRev
    (recStepPos αs βs ++ βs)
  let v₄ := StarTermTuple.varsRevPrefix (C := ArithTargetConst) (recStepPos αs βs ++ βs) Γa
  let φ₄ := extractPhiTerm αs βs v₄.splitLeft
  let B₄ := extractBTerm αs βs v₄.splitLeft
  let posSet₄ : StarTermTuple ArithTargetConst Γ₄ (starTuple αs) :=
    prefixImageTermTuple n₄
      (StarTermTuple.lamsTuple (σs := [StarType.ground ArithGround.nat])
        (iterTermTuple (Γ := .ground .nat :: Γ₄) (.var .here) a₄.weaken φ₄.weaken))
  let negSet₄ : StarTermTuple ArithTargetConst Γ₄ (starTuple βs) :=
    prefixUnionTermTuple n₄
      (StarTermTuple.lamsTuple (σs := [StarType.ground ArithGround.nat])
        (backwardSeqTermTuple αs βs (Γ := .ground .nat :: Γ₄)
          n₄.weaken a₄.weaken φ₄.weaken B₄.weaken v₄.splitRight.weaken (.var .here)))
  let abSet₄ : StarTermTuple ArithTargetConst Γ₄ (starTuple (αs ++ βs)) :=
    cast (congrArg (StarTermTuple ArithTargetConst Γ₄) (starTuple_append αs βs).symm)
      (StarTermTuple.append posSet₄ negSet₄)
  StarTermTuple.lamsTuple (.cons (prefixNatTerm n₄) abSet₄)

private def recF1Term (αs βs : List (StarType ArithGround)) :
    ClosedStarTermTuple ArithTargetConst
      (funTuple [.ground .nat]
        (funTuple αs
          (funTuple (recStepPos αs βs) αs ++
            funTuple (recStepPos αs βs ++ βs) (starTuple (.ground .nat :: (αs ++ βs)))) ++
          funTuple (αs ++ (recStepPos αs βs ++ βs)) (starTuple βs))) :=
  StarTermTuple.lamsTuple (σs := [StarType.ground ArithGround.nat])
    (StarTermTuple.append
      (StarTermTuple.lamsTuple (StarTermTuple.append (recF3Term αs βs) (recG3Term αs βs)))
      (recG2Term αs βs))

private def recWitnessTerm (σ : ArithType) :
    ClosedStarTermTuple ArithTargetConst
      (icpBaseInterp.typePosTypes
        (.arrow (.ground .nat) (.arrow σ (.arrow (.arrow (.ground .nat) (.arrow σ σ)) σ)))) :=
  StarTermTuple.append
    (recF1Term (icpBaseInterp.typePosTypes σ) (icpBaseInterp.typeNegTypes σ)) .nil

private lemma eval_cast_starTermTuple {Γ : List (StarType ArithGround)}
    {σs τs : List (StarType ArithGround)} (h : σs = τs)
    (ts : StarTermTuple ArithTargetConst Γ σs) (γ : TupleVal arithGroundCarrier Γ) :
    (cast (congrArg (StarTermTuple ArithTargetConst Γ) h) ts).eval arithTargetInterp γ =
      cast (congrArg (TupleVal arithGroundCarrier) h) (ts.eval arithTargetInterp γ) := by
  subst h; rfl

private lemma tupleVal_fun_ext {σs τs : List (StarType ArithGround)}
    {u v : TupleVal arithGroundCarrier (funTuple σs τs)}
    (h : ∀ x, TupleVal.applyTuple u x = TupleVal.applyTuple v x) : u = v := by
  induction τs with
  | nil => cases u; cases v; rfl
  | cons τ _ ih =>
    rcases u with ⟨u₀, us⟩; rcases v with ⟨v₀, vs⟩
    refine Prod.ext ?_ (ih fun x ↦ congrArg Prod.snd (h x))
    have hcur : ∀ {l : List (StarType ArithGround)} {ρ : StarType ArithGround}
        (f g : (arrowList l ρ).eval arithGroundCarrier),
        (∀ x, TupleVal.applyArrowList f x = TupleVal.applyArrowList g x) → f = g := by
      intro l; induction l with
      | nil => intro _ f g hfg; exact hfg PUnit.unit
      | cons _ _ ih' => intro _ f g hfg; funext y; exact ih' (f y) (g y) fun z ↦ hfg (y, z)
    exact hcur u₀ v₀ fun x ↦ congrArg Prod.fst (h x)

private def semPhi {αs βs : List (StarType ArithGround)}
    (pStep : TupleVal arithGroundCarrier (recStepPos αs βs)) :
    TupleVal arithGroundCarrier (funTuple (.ground .nat :: αs) αs) :=
  curryFunTuple fun ku ↦
    TupleVal.applyTuple
      (TupleVal.applyTuple pStep.splitLeft ((ku.1, PUnit.unit) :
        TupleVal arithGroundCarrier [.ground .nat])).splitLeft ku.2

private def semB {αs βs : List (StarType ArithGround)}
    (pStep : TupleVal arithGroundCarrier (recStepPos αs βs)) :
    TupleVal arithGroundCarrier (funTuple (.ground .nat :: (αs ++ βs)) (starTuple βs)) :=
  curryFunTuple fun kub ↦
    TupleVal.applyTuple
      (TupleVal.applyTuple pStep.splitLeft ((kub.1, PUnit.unit) :
        TupleVal arithGroundCarrier [.ground .nat])).splitRight kub.2

private lemma eval_extractPhiTerm_eq {Γ : List (StarType ArithGround)}
    {αs βs : List (StarType ArithGround)}
    (t : StarTermTuple ArithTargetConst Γ (recStepPos αs βs)) (γ : TupleVal arithGroundCarrier Γ)
    (pStep : TupleVal arithGroundCarrier (recStepPos αs βs))
    (ht : t.eval arithTargetInterp γ = pStep) :
    (extractPhiTerm αs βs t).eval arithTargetInterp γ = semPhi pStep := by
  refine tupleVal_fun_ext fun ⟨k, u⟩ ↦ ?_
  erw [eval_extractPhiTerm, ht, semPhi, applyTuple_curryFunTuple]

private lemma eval_extractBTerm_eq {Γ : List (StarType ArithGround)}
    {αs βs : List (StarType ArithGround)}
    (t : StarTermTuple ArithTargetConst Γ (recStepPos αs βs)) (γ : TupleVal arithGroundCarrier Γ)
    (pStep : TupleVal arithGroundCarrier (recStepPos αs βs))
    (ht : t.eval arithTargetInterp γ = pStep) :
    (extractBTerm αs βs t).eval arithTargetInterp γ = semB pStep := by
  refine tupleVal_fun_ext fun ⟨k, ub⟩ ↦ ?_
  erw [eval_extractBTerm, ht, semB, applyTuple_curryFunTuple]

private lemma eval_recG2Term {αs βs : List (StarType ArithGround)} (n : ℕ)
    (q2 : TupleVal arithGroundCarrier (αs ++ (recStepPos αs βs ++ βs))) :
    let nT : TupleVal arithGroundCarrier [.ground .nat] := (n, PUnit.unit)
    TupleVal.applyTuple ((recG2Term αs βs).eval arithTargetInterp nT) q2 =
      backwardSeq n q2.splitLeft (semPhi q2.splitRight.splitLeft)
        (semB q2.splitRight.splitLeft) q2.splitRight.splitRight n := by
  intro nT
  dsimp only [recG2Term]
  rw [StarTermTuple.eval_lamsTuple, eval_backwardSeqTermTuple]
  have hvar : (StarTermTuple.varsRevPrefix (C := ArithTargetConst)
      (αs ++ (recStepPos αs βs ++ βs)) [.ground .nat]).eval arithTargetInterp
      (TupleVal.appendRev q2 nT) = q2 :=
    StarTermTuple.eval_varsRevPrefix arithTargetInterp _ _ _ _
  have hpS : ((StarTermTuple.varsRevPrefix (C := ArithTargetConst)
      (αs ++ (recStepPos αs βs ++ βs)) [.ground .nat]).splitRight.splitLeft).eval
      arithTargetInterp (TupleVal.appendRev q2 nT) = q2.splitRight.splitLeft := by
    rw [StarTermTuple.eval_splitLeft, StarTermTuple.eval_splitRight, hvar]
  rw [eval_extractPhiTerm_eq _ _ _ hpS, eval_extractBTerm_eq _ _ _ hpS]
  simp only [StarTerm.eval_weakenRev, StarTermTuple.eval_splitLeft,
    StarTermTuple.eval_splitRight, hvar]
  rfl

private lemma eval_recF3Term {αs βs : List (StarType ArithGround)} (n : ℕ)
    (a : TupleVal arithGroundCarrier αs)
    (pStep : TupleVal arithGroundCarrier (recStepPos αs βs)) :
    let nT : TupleVal arithGroundCarrier [.ground .nat] := (n, PUnit.unit)
    TupleVal.applyTuple ((recF3Term αs βs).eval arithTargetInterp (TupleVal.appendRev a nT)) pStep =
      iterTuple a (semPhi pStep) n := by
  intro nT
  dsimp only [recF3Term]
  rw [StarTermTuple.eval_lamsTuple, eval_iterTermTuple]
  have hpS : (StarTermTuple.varsRevPrefix (C := ArithTargetConst) (recStepPos αs βs)
      (αs.reverseAux [.ground .nat])).eval arithTargetInterp
      (TupleVal.appendRev pStep (TupleVal.appendRev a nT)) = pStep :=
    StarTermTuple.eval_varsRevPrefix arithTargetInterp _ _ _ _
  rw [eval_extractPhiTerm_eq _ _ _ hpS]
  simp only [StarTerm.eval_weakenRev, StarTermTuple.eval_weakenRev,
    StarTermTuple.eval_varsRevPrefix]
  rfl

private lemma mem_eval_recG3Term {αs βs : List (StarType ArithGround)} (n : ℕ)
    (a : TupleVal arithGroundCarrier αs)
    (q3 : TupleVal arithGroundCarrier (recStepPos αs βs ++ βs))
    (k m : ℕ) (hk : k ≤ n) (hm : m ≤ n) (b'' : TupleVal arithGroundCarrier βs)
    (hb'' : TupleVal.mem b'' (backwardSeq n a (semPhi q3.splitLeft) (semB q3.splitLeft)
      q3.splitRight m)) :
    let nT : TupleVal arithGroundCarrier [.ground .nat] := (n, PUnit.unit)
    let elem : TupleVal arithGroundCarrier (.ground .nat :: (αs ++ βs)) :=
      ((k : (StarType.ground ArithGround.nat).eval arithGroundCarrier),
        TupleVal.append (iterTuple a (semPhi q3.splitLeft) k) b'')
    TupleVal.mem elem
      (TupleVal.applyTuple ((recG3Term αs βs).eval arithTargetInterp (TupleVal.appendRev a nT))
        q3) := by
  intro nT elem
  let Γa : List (StarType ArithGround) := αs.reverseAux [.ground .nat]
  let Γ₄ : List (StarType ArithGround) := (recStepPos αs βs ++ βs).reverseAux Γa
  let γ₄ := TupleVal.appendRev q3 (TupleVal.appendRev a nT)
  let n₄ : StarTerm ArithTargetConst Γ₄ (.ground .nat) :=
    ((StarTerm.var (C := ArithTargetConst) (Γ := [.ground .nat]) .here).weakenRev αs).weakenRev
      (recStepPos αs βs ++ βs)
  let a₄ := (StarTermTuple.varsRevPrefix (C := ArithTargetConst) αs [.ground .nat]).weakenRev
    (recStepPos αs βs ++ βs)
  let v₄ := StarTermTuple.varsRevPrefix (C := ArithTargetConst) (recStepPos αs βs ++ βs) Γa
  let φ₄ := extractPhiTerm αs βs v₄.splitLeft
  let B₄ := extractBTerm αs βs v₄.splitLeft
  dsimp only [recG3Term]
  erw [StarTermTuple.eval_lamsTuple, StarTermTuple.eval_cons,
    eval_cast_starTermTuple (starTuple_append αs βs).symm, StarTermTuple.eval_append]
  have hvar₄ : v₄.eval arithTargetInterp γ₄ = q3 :=
    StarTermTuple.eval_varsRevPrefix arithTargetInterp _ _ _ _
  have hn₄ : (n₄.eval arithTargetInterp γ₄ : ℕ) = n := by
    dsimp only [n₄]
    rw [StarTerm.eval_weakenRev]
    erw [StarTerm.eval_weakenRev]
    rfl
  have ha₄ : a₄.eval arithTargetInterp γ₄ = a := by
    dsimp only [a₄]
    rw [StarTermTuple.eval_weakenRev]
    erw [StarTermTuple.eval_varsRevPrefix]
  have hpS₄ : v₄.splitLeft.eval arithTargetInterp γ₄ = q3.splitLeft := by
    rw [StarTermTuple.eval_splitLeft, hvar₄]
  have hb₄ : v₄.splitRight.eval arithTargetInterp γ₄ = q3.splitRight := by
    rw [StarTermTuple.eval_splitRight, hvar₄]
  have hφ₄ := eval_extractPhiTerm_eq _ γ₄ _ hpS₄
  have hB₄ := eval_extractBTerm_eq _ γ₄ _ hpS₄
  refine ⟨(mem_eval_prefixNatTerm n₄ γ₄ k).mpr (hn₄ ▸ hk), ?_⟩
  refine (TupleVal.mem_append (iterTuple a (semPhi q3.splitLeft) k) b'' _ _).mpr ⟨?_, ?_⟩
  · let gTerm := StarTermTuple.lamsTuple (σs := [StarType.ground ArithGround.nat])
      (iterTermTuple (Γ := .ground .nat :: Γ₄) (.var .here) a₄.weaken φ₄.weaken)
    have hpos := mem_eval_prefixImageTermTuple n₄ gTerm γ₄ k (hn₄ ▸ hk)
    refine (show TupleVal.applyTuple (gTerm.eval arithTargetInterp γ₄)
        ((k, PUnit.unit) : TupleVal arithGroundCarrier [.ground .nat]) =
        iterTuple a (semPhi q3.splitLeft) k from ?_) ▸ hpos
    dsimp only [gTerm]
    erw [StarTermTuple.eval_lamsTuple, eval_iterTermTuple, StarTermTuple.eval_weaken,
      StarTermTuple.eval_weaken, ha₄, hφ₄]
    rfl
  · let hTerm := StarTermTuple.lamsTuple (σs := [StarType.ground ArithGround.nat])
      (backwardSeqTermTuple αs βs (Γ := .ground .nat :: Γ₄)
        n₄.weaken a₄.weaken φ₄.weaken B₄.weaken v₄.splitRight.weaken (.var .here))
    refine mem_eval_prefixUnionTermTuple n₄ hTerm γ₄ m (hn₄ ▸ hm) ?_
    rwa [show TupleVal.applyTuple (hTerm.eval arithTargetInterp γ₄)
        ((m, PUnit.unit) : TupleVal arithGroundCarrier [.ground .nat]) =
        backwardSeq n a (semPhi q3.splitLeft) (semB q3.splitLeft) q3.splitRight m from by
      dsimp only [hTerm]
      erw [StarTermTuple.eval_lamsTuple, eval_backwardSeqTermTuple, StarTerm.eval_weaken,
        StarTermTuple.eval_weaken, StarTermTuple.eval_weaken, StarTermTuple.eval_weaken,
        StarTermTuple.eval_weaken, hn₄, ha₄, hφ₄, hB₄, hb₄]
      rfl]

/-- $\mathcal{U}^{\mathrm{cp}}$-interpretability of the primitive recursor $\mathrm{Rec}_\sigma$
at every finite type $\sigma$. -/
theorem icp_rec_interp (σ : ArithType) :
    icpBaseInterp.IsUInterpretable arithTargetInterp arithWitDomain
      (SrcFormula.typePred
        (.arrow (.ground .nat) (.arrow σ (.arrow (.arrow (.ground .nat) (.arrow σ σ)) σ)))
        (SrcTerm.const (L := arithLang.withTypePreds) (Γ := []) (.recConst σ))) := by
  let αs := icpBaseInterp.typePosTypes σ
  let βs := icpBaseInterp.typeNegTypes σ
  let τStep : ArithType := .arrow (.ground .nat) (.arrow σ σ)
  refine ⟨recWitnessTerm σ, fun _ q _ ↦ ?_⟩
  let n : ℕ := q.1
  let nT : TupleVal arithGroundCarrier [.ground .nat] := (n, PUnit.unit)
  let q' : TupleVal arithGroundCarrier
      (icpBaseInterp.typeNegTypes (.arrow (.ground .nat) (.arrow σ (.arrow τStep σ)))) := q
  let q2 : TupleVal arithGroundCarrier (αs ++ (recStepPos αs βs ++ βs)) := q'.2
  let a : TupleVal arithGroundCarrier αs := q2.splitLeft
  let q3 : TupleVal arithGroundCarrier (recStepPos αs βs ++ βs) := q2.splitRight
  let pStep : TupleVal arithGroundCarrier (recStepPos αs βs) := q3.splitLeft
  let b : TupleVal arithGroundCarrier βs := q3.splitRight
  let φ := semPhi pStep
  let B := semB pStep
  let witVal := (recWitnessTerm σ).eval arithTargetInterp
  -- Step 1: Evaluate the hierarchical witness projections on `n`, `a`, `pStep`, and `q3`.
  have hwitL : TupleVal.splitLeft witVal = (recF1Term αs βs).eval arithTargetInterp := by
    change TupleVal.splitLeft
      ((StarTermTuple.append (recF1Term αs βs) .nil).eval arithTargetInterp nilArithTuple) = _
    rw [StarTermTuple.eval_append, TupleVal.splitLeft_append]
    rfl
  have h1 : TupleVal.applyTuple (TupleVal.splitLeft witVal) nT =
      TupleVal.append
        ((StarTermTuple.lamsTuple (StarTermTuple.append (recF3Term αs βs) (recG3Term αs βs))).eval
          arithTargetInterp nT)
        ((recG2Term αs βs).eval arithTargetInterp nT) := by
    rw [hwitL]
    dsimp only [recF1Term]
    erw [ClosedStarTermTuple.eval_lamsTuple, StarTermTuple.eval_append]
    rfl
  have h_g2 : TupleVal.applyTuple (TupleVal.splitRight (TupleVal.applyTuple
      (TupleVal.splitLeft witVal) nT)) q2 = backwardSeq n a φ B b n := by
    erw [h1, TupleVal.splitRight_append]
    exact eval_recG2Term n q2
  have h2 : TupleVal.applyTuple (TupleVal.splitLeft (TupleVal.applyTuple
      (TupleVal.splitLeft witVal) nT)) a =
      TupleVal.append
        ((recF3Term αs βs).eval arithTargetInterp (TupleVal.appendRev a nT))
        ((recG3Term αs βs).eval arithTargetInterp (TupleVal.appendRev a nT)) := by
    erw [h1, TupleVal.splitLeft_append, StarTermTuple.eval_lamsTuple, StarTermTuple.eval_append]
    rfl
  have h_f3 : TupleVal.applyTuple (TupleVal.splitLeft (TupleVal.applyTuple (TupleVal.splitLeft
      (TupleVal.applyTuple (TupleVal.splitLeft witVal) nT)) a)) pStep = iterTuple a φ n := by
    erw [h2, TupleVal.splitLeft_append]
    exact eval_recF3Term n a pStep
  have h_g3 : ∀ k m : ℕ, k ≤ n → m ≤ n → ∀ b'' : TupleVal arithGroundCarrier βs,
      TupleVal.mem b'' (backwardSeq n a φ B b m) →
      TupleVal.mem (G := arithGroundCarrier) (τs := .ground .nat :: (αs ++ βs))
        ((k : (StarType.ground ArithGround.nat).eval arithGroundCarrier),
          TupleVal.append (iterTuple a φ k) b'')
        (TupleVal.applyTuple (TupleVal.splitRight (TupleVal.applyTuple (TupleVal.splitLeft
          (TupleVal.applyTuple (TupleVal.splitLeft witVal) nT)) a)) q3) := by
    intro k m hk hm b'' hb''
    erw [h2, TupleVal.splitRight_append]
    exact mem_eval_recG3Term n a q3 k m hk hm b'' hb''
  -- Step 2: Unwind the three canonical arrow clauses of `icpBaseInterp` for `Rec_σ`.
  change icpBaseInterp.typeRel
    (.arrow (.ground .nat) (.arrow σ (.arrow τStep σ)))
    (fullArithStructure.constVal (.recConst σ)) witVal q'
  rw [icpBaseInterp_typeRel_arrow]
  intro m hm
  have hmn : m = n := hm PUnit.unit trivial
  subst hmn
  erw [icpBaseInterp_typeRel_arrow]
  intro x hx
  have hx' : ∀ b', TupleVal.mem b' (backwardSeq n a φ B b n) → icpBaseInterp.typeRel σ x a b' :=
    fun b' hb' ↦ hx b' (h_g2.symm ▸ hb')
  erw [icpBaseInterp_typeRel_arrow]
  intro f hf
  -- Step 3: Prove the backward-indexed recursion invariant for `k ≤ n` and instantiate `k = n`.
  have hind : ∀ k : ℕ, k ≤ n →
      ∀ b' : TupleVal arithGroundCarrier βs,
        TupleVal.mem b' (backwardSeq n a φ B b (n - k)) →
        icpBaseInterp.typeRel σ
          (Nat.rec (motive := fun _ ↦ fullArithStructure.carrier σ) x f k)
          (iterTuple a φ k) b' := by
    intro k
    induction k with
    | zero =>
      intro _ b' hb'
      exact hx' b' (by simpa using hb')
    | succ k ih =>
      intro hk b' hb'
      let elem : TupleVal arithGroundCarrier (.ground .nat :: (αs ++ βs)) :=
        ((k : (StarType.ground ArithGround.nat).eval arithGroundCarrier),
          TupleVal.append (iterTuple a φ k) b')
      have hStep := hf elem (h_g3 k (n - (k + 1)) (Nat.le_of_lt hk) (Nat.sub_le n _) b' hb')
      dsimp only [τStep] at hStep
      erw [icpBaseInterp_typeRel_arrow] at hStep
      have hStepk := hStep k (fun _ _ ↦ rfl)
      erw [icpBaseInterp_typeRel_arrow] at hStepk
      have hφk : TupleVal.applyTuple
          (TupleVal.applyTuple pStep.splitLeft ((k, PUnit.unit) :
            TupleVal arithGroundCarrier [.ground .nat])).splitLeft (iterTuple a φ k) =
          iterTuple a φ (k + 1) := by
        rw [iterTuple_succ]
        dsimp only [φ, semPhi]
        erw [applyTuple_curryFunTuple]
      rw [← hφk]
      have hstep_res : icpBaseInterp.typeRel σ
          (Nat.rec (motive := fun _ ↦ fullArithStructure.carrier σ) x f (k + 1))
          (TupleVal.applyTuple
            (TupleVal.applyTuple pStep.splitLeft ((k, PUnit.unit) :
              TupleVal arithGroundCarrier [.ground .nat])).splitLeft
            (TupleVal.splitLeft (TupleVal.append (iterTuple a φ k) b')))
          (TupleVal.splitRight (TupleVal.append (iterTuple a φ k) b')) :=
        hStepk (Nat.rec (motive := fun _ ↦ fullArithStructure.carrier σ) x f k) fun b₂ hb₂ ↦ by
          change icpBaseInterp.typeRel σ
            (Nat.rec (motive := fun _ ↦ fullArithStructure.carrier σ) x f k)
            (TupleVal.splitLeft (TupleVal.append (iterTuple a φ k) b')) b₂
          rw [TupleVal.splitLeft_append]
          refine ih (Nat.le_of_lt hk) b₂ ?_
          rw [show n - k = n - (k + 1) + 1 by omega]
          have hbw :
              backwardSeq n a φ B b (n - (k + 1) + 1) =
                TupleVal.biUnionTuple (backwardSeq n a φ B b (n - (k + 1)))
                  (curryFunTuple fun b'' ↦
                    TupleVal.applyTuple B ((n - 1) - (n - (k + 1)),
                      TupleVal.append (iterTuple a φ ((n - 1) - (n - (k + 1)))) b'')) := rfl
          rw [hbw, show (n - 1) - (n - (k + 1)) = k by omega]
          refine TupleVal.mem_biUnionTuple_of_mem hb' ?_
          erw [applyTuple_curryFunTuple]
          dsimp only [B, semB]
          erw [applyTuple_curryFunTuple]
          exact hb₂
      rwa [TupleVal.splitLeft_append, TupleVal.splitRight_append] at hstep_res
  have hfinal := hind n (le_refl n) b
    (by rw [Nat.sub_self]; exact (TupleVal.mem_singletonTuple b b).mpr rfl)
  exact h_f3.symm ▸ hfinal

/-! ### Type-informativeness and soundness of $\mathcal{I}^{\mathrm{cp}}$ -/

/-- The base interpretation $\mathcal{I}^{\mathrm{cp}}$ is type-informative in
`(arithTargetInterp, arithWitDomain)`. -/
theorem icp_isTypeInformativeBaseInterp :
    icpBaseInterp.IsTypeInformativeBaseInterp arithTargetInterp arithWitDomain :=
  BaseInterp.canonicalTypeBase_isTypeInformative_of_consts emptyArithBaseInterp icpGroundPos
    icpGroundNeg icpGroundRel arithTargetInterp arithWitDomain
    (fun {_} k ↦ by
      cases k with
      | zero => exact icp_zero_interp
      | succ => exact icp_succ_interp
      | recConst σ => exact icp_rec_interp σ
      | boolZero => exact icp_boolZero_interp
      | boolOne => exact icp_boolOne_interp
      | condConst σ => exact icp_cond_interp σ)
    (fun X ↦ by
      cases X with
      | nat => exact ⟨.cons (.const .zero) .nil, fun _ _ _ ↦ rfl⟩
      | bool => exact ⟨.cons (.const .boolZero) .nil, fun _ _ _ ↦ rfl⟩)

/-- The base interpretation $\mathcal{I}^{\mathrm{cp}}$ is sound for $\mathbf{HA}^\omega$ in
`(arithTargetInterp, arithWitDomain)`. -/
theorem icp_isISoundBaseInterp :
    icpBaseInterp.IsISoundBaseInterp arithTargetInterp arithWitDomain HAOmegaAxioms :=
  ⟨icp_isTypeInformativeBaseInterp, fun hφ ↦
    haOmegaAxioms_isIInterpretable_of_preciseGround icpBaseInterp
      rfl rfl (fun _ _ _ ↦ Iff.rfl) rfl rfl (fun _ _ _ ↦ Iff.rfl) hφ⟩

/-! ### Pointwise continuity and extensionality of type-2 functionals -/

/-- Source combinatory term for arithmetical predecessor $\mathrm{pred} : \mathbb{N} \to \mathbb{N}$
in `arithLang`, defined as $\Sigma (\Sigma\, \mathrm{Rec}_{\mathbb{N}} (\Pi\, 0)) (\Pi\, \Pi)$. -/
@[expose]
def natPredSrcTerm {Γ : List ArithType} :
    SrcTerm arithLang Γ (.arrow (.ground .nat) (.ground .nat)) :=
  .app
    (.app .combS
      (.app (.app .combS (.const (.recConst (.ground .nat)))) (.app .combK (.const .zero))))
    (.app .combK (.combK (L := arithLang) (Γ := Γ)
      (ρ := FiniteType.ground ArithGround.nat) (σ := FiniteType.ground ArithGround.nat)))

@[simp]
theorem eval_natPredSrcTerm {Γ : List ArithType} (env : SrcEnv fullArithStructure Γ) (n : ℕ) :
    (natPredSrcTerm (Γ := Γ)).eval fullArithStructure env n = Nat.pred n := by
  simp only [natPredSrcTerm, SrcTerm.eval_app, SrcTerm.eval_combS, SrcTerm.eval_combK,
    SrcTerm.eval_const, fullArithStructure_constVal_recConst, fullArithStructure_constVal_zero]
  cases n <;> rfl

/-- Source combinatory term for truncated subtraction $n \dot{-} m$ in `arithLang`, defined by
$\mathrm{Rec}_{\mathbb{N}}(m, n, \Pi\,\mathrm{pred})$. -/
@[expose]
def natSubSrcTerm {Γ : List ArithType} (n m : SrcTerm arithLang Γ (.ground .nat)) :
    SrcTerm arithLang Γ (.ground .nat) :=
  ArithTerm.recApp (.ground .nat) m n (.app .combK natPredSrcTerm)

@[simp]
theorem eval_natSubSrcTerm {Γ : List ArithType} (n m : SrcTerm arithLang Γ (.ground .nat))
    (env : SrcEnv fullArithStructure Γ) :
    (natSubSrcTerm n m).eval fullArithStructure env =
      Nat.sub (n.eval fullArithStructure env) (m.eval fullArithStructure env) := by
  let a : ℕ := n.eval fullArithStructure env
  let b : ℕ := m.eval fullArithStructure env
  have hgen : ∀ k : ℕ,
      Nat.rec (motive := fun _ ↦ ℕ) a
        (fun _ acc ↦ (natPredSrcTerm (Γ := Γ)).eval fullArithStructure env acc) k =
        Nat.sub a k := by
    intro k
    induction k with
    | zero => rfl
    | succ j ih =>
      change (natPredSrcTerm (Γ := Γ)).eval fullArithStructure env _ = Nat.sub a (j + 1)
      rw [eval_natPredSrcTerm, ih]
      exact (Nat.sub_succ a j).symm
  exact hgen b

/-- The $\mathbf{HA}^\omega$ sentence expressing pointwise continuity of type-2 functionals:
$\forall \Phi^{(\mathbb{N}\to\mathbb{N})\to\mathbb{N}}\,
\forall f^{\mathbb{N}\to\mathbb{N}}\,
\exists N^{\mathbb{N}}\,
\forall g^{\mathbb{N}\to\mathbb{N}}\,
(\forall n^{\mathbb{N}} (n \dot{-} N =_{\mathbb{N}} 0 \to f n =_{\mathbb{N}} g n) \to
\Phi f =_{\mathbb{N}} \Phi g)$. -/
@[expose]
def contType2Formula : SrcFormula arithLang [] :=
  let τ0 : ArithType := .ground .nat
  let τ1 : ArithType := .arrow τ0 τ0
  let τ2 : ArithType := .arrow τ1 τ0
  .all τ2 (.all τ1 (.ex τ0 (.all τ1
    (.imp
      (.all τ0
        (.imp
          (.eq (natSubSrcTerm (.var .here) (.var (.there (.there .here)))) ArithTerm.zero)
          (.eq (.app (.var (.there (.there (.there .here)))) (.var .here))
               (.app (.var (.there .here)) (.var .here)))))
      (.eq (.app (.var (.there (.there (.there .here)))) (.var (.there (.there .here))))
           (.app (.var (.there (.there (.there .here)))) (.var .here)))))))

/-- The $\mathbf{HA}^\omega$ sentence expressing extensionality of type-2 functionals:
$\forall \Phi^{(\mathbb{N}\to\mathbb{N})\to\mathbb{N}}\,
\forall f^{\mathbb{N}\to\mathbb{N}}\,
\forall g^{\mathbb{N}\to\mathbb{N}}\,
(\forall n^{\mathbb{N}} (f n =_{\mathbb{N}} g n) \to \Phi f =_{\mathbb{N}} \Phi g)$. -/
@[expose]
def extType2Formula : SrcFormula arithLang [] :=
  let τ0 : ArithType := .ground .nat
  let τ1 : ArithType := .arrow τ0 τ0
  let τ2 : ArithType := .arrow τ1 τ0
  .all τ2 (.all τ1 (.all τ1
    (.imp
      (.all τ0
        (.eq (.app (.var (.there (.there .here))) (.var .here))
             (.app (.var (.there .here)) (.var .here))))
      (.eq (.app (.var (.there (.there .here))) (.var (.there .here)))
           (.app (.var (.there (.there .here))) (.var .here))))))

/-- Pointwise continuity of type-2 functionals (`contType2Formula`) is
$\mathcal{I}^{\mathrm{cp}}$-interpretable in `(arithTargetInterp, arithWitDomain)`. -/
theorem icp_contType2_isIInterpretable :
    icpBaseInterp.IsIInterpretable arithTargetInterp arithWitDomain contType2Formula := by
  let s0 : StarType ArithGround := .ground .nat
  let s1 : StarType ArithGround := .arrow s0 s0
  let s0star : StarType ArithGround := .star s0
  let s2val : StarType ArithGround := .arrow s1 s0
  let s2mod : StarType ArithGround := .arrow s1 s0star
  let t1 : ClosedStarTerm ArithTargetConst (.arrow s2val (.arrow s2mod (.arrow s1 s0))) :=
    .lam (.lam (.lam (.app (.const .natMax) (.app (.var (.there .here)) (.var .here)))))
  let t2 : ClosedStarTerm ArithTargetConst
      (.arrow s2val (.arrow s2mod (.arrow s1 (.arrow s1 s0star)))) :=
    .lam (.lam (.lam (.lam (.app (.var (.there (.there .here))) (.var (.there .here))))))
  let t3 : ClosedStarTerm ArithTargetConst
      (.arrow s2val (.arrow s2mod (.arrow s1 (.arrow s1 s0star)))) := t2
  let t4 : ClosedStarTerm ArithTargetConst
      (.arrow s2val (.arrow s2mod (.arrow s1 (.arrow (.star s1) s0star)))) :=
    .lam (.lam (.lam (.lam (.app (.var (.there (.there .here))) (.var (.there .here))))))
  let t5 : ClosedStarTerm ArithTargetConst
      (.arrow s2val (.arrow s2mod (.arrow s1 (.arrow (.star s1) (.star s1))))) :=
    .lam (.lam (.lam (.lam (.singleton (.var (.there .here))))))
  let wit : ClosedStarTermTuple ArithTargetConst (icpBaseInterp.iPosTypes contType2Formula) :=
    .cons t1 (.cons t2 (.cons t3 (.cons t4 (.cons t5 .nil))))
  refine isUInterpretable_iClosure_of_uInterp icpBaseInterp contType2Formula .nil wit ?_
  intro env c b _
  let Ψ : (ℕ → ℕ) → ℕ := b.1
  let μ : (ℕ → ℕ) → NonemptyFinSet ℕ := b.2.1
  let α : ℕ → ℕ := b.2.2.1
  intro Φ hΦ f hf
  have hΦ_α : ∀ f' : ℕ → ℕ, (∀ k ∈ μ α, f' k = α k) → Φ f' = Ψ α := by
    have hmem : TupleVal.mem (G := arithGroundCarrier) (τs := [s1]) (α, PUnit.unit)
        (NonemptyFinSet.singleton α, PUnit.unit) :=
      ⟨NonemptyFinSet.mem_singleton.mpr rfl, trivial⟩
    exact (icp_type2_rel_iff Φ Ψ μ α).mp (hΦ (α, PUnit.unit) hmem)
  have hf_α : ∀ k ∈ μ α, f k = α k := by
    intro k hk
    exact (icp_type1_rel_iff f (α, PUnit.unit) (k, PUnit.unit)).mp
      (hf (k, PUnit.unit) ⟨hk, trivial⟩)
  refine ⟨NonemptyFinSet.natMax (μ α), fun β _ ↦ ⟨rfl, fun g _ hAnt ↦ ?_⟩⟩
  have hfg : ∀ k ∈ μ α, f k = g k := by
    intro k hk
    have hstep := hAnt (k, PUnit.unit) ⟨hk, trivial⟩ k (fun _ _ ↦ rfl)
    apply hstep
    intro _ _
    let env5 : SrcEnv fullArithStructure
        [.ground .nat, .arrow (.ground .nat) (.ground .nat), .ground .nat,
         .arrow (.ground .nat) (.ground .nat),
         .arrow (.arrow (.ground .nat) (.ground .nat)) (.ground .nat)] :=
      (k, g, NonemptyFinSet.natMax (μ α), f, Φ, env)
    exact (SrcTerm.eval_toWithTypePreds fullArithStructure
        (natSubSrcTerm (.var .here) (.var (.there (.there .here)))) env5).trans
      ((eval_natSubSrcTerm (.var .here) (.var (.there (.there .here))) env5).trans
        (Nat.sub_eq_zero_of_le (NonemptyFinSet.le_natMax hk)))
  have hg_α : ∀ k ∈ μ α, g k = α k := fun k hk ↦ (hfg k hk).symm.trans (hf_α k hk)
  exact (hΦ_α f hf_α).trans (hΦ_α g hg_α).symm

/-- Intuitionistic sequent derivation showing that pointwise continuity of type-2 functionals
(`contType2Formula`) implies extensionality of type-2 functionals (`extType2Formula`). -/
theorem seqDeriv_contType2_imp_extType2
    {Ax : ∀ {Δ : List ArithType}, SrcFormula arithLang Δ → Prop} :
    SeqDeriv Ax [contType2Formula] extType2Formula := by
  let τ0 : ArithType := .ground .nat
  let τ1 : ArithType := .arrow τ0 τ0
  let τ2 : ArithType := .arrow τ1 τ0
  -- Introduce Φ, f, g, and the hypothesis ∀ n, f n = g n
  refine .allR (.allR (.allR (.impR ?_)))
  -- Exchange so that contType2Formula (weakened 3 times) is at the head
  refine SeqDeriv.exchL (Γ₁ := []) ?_
  -- Instantiate Φ and f in contType2Formula
  refine .allL (.var (.there (.there .here))) ?_
  refine .allL (.var (.there .here)) ?_
  -- Eliminate ∃ N
  refine .exL ?_
  -- Instantiate g in ∀ g', ...
  refine .allL (.var (.there .here)) ?_
  let A₄ : SrcFormula arithLang [τ0, τ1, τ1, τ2] :=
    .all τ0
      (.imp
        (.eq (natSubSrcTerm (.var .here) (.var (.there .here))) ArithTerm.zero)
        (.eq (.app (.var (.there (.there (.there .here)))) (.var .here))
             (.app (.var (.there (.there .here))) (.var .here))))
  let B₄ : SrcFormula arithLang [τ0, τ1, τ1, τ2] :=
    .eq (.app (.var (.there (.there (.there .here)))) (.var (.there (.there .here))))
        (.app (.var (.there (.there (.there .here)))) (.var (.there .here)))
  let H₄ : SrcFormula arithLang [τ0, τ1, τ1, τ2] :=
    .all τ0
      (.eq (.app (.var (.there (.there (.there .here)))) (.var .here))
           (.app (.var (.there (.there .here))) (.var .here)))
  change SeqDeriv Ax [.imp A₄ B₄, H₄] B₄
  -- Split the implication A₄ → B₄
  refine SeqDeriv.impL (Γ := [H₄]) (Γ' := []) ?_ (.id B₄)
  -- Prove A₄ from H₄
  refine .allR (.impR (.weakL ?_))
  refine .allL (.var .here) ?_
  let E₅ : SrcFormula arithLang [τ0, τ0, τ1, τ1, τ2] :=
    .eq (.app (.var (.there (.there (.there .here)))) (.var .here))
        (.app (.var (.there (.there .here))) (.var .here))
  change SeqDeriv Ax [E₅] E₅
  exact .id E₅

/-- Extensionality of type-2 functionals (`extType2Formula`) is
$\mathcal{I}^{\mathrm{cp}}$-interpretable in `(arithTargetInterp, arithWitDomain)`. -/
theorem icp_extType2_isIInterpretable :
    icpBaseInterp.IsIInterpretable arithTargetInterp arithWitDomain extType2Formula := by
  let Ax' : ∀ {Δ : List ArithType}, SrcFormula arithLang Δ → Prop :=
    fun {Δ} ψ ↦ HAOmegaAxioms ψ ∨ ∃ h : Δ = [], h ▸ ψ = contType2Formula
  have hSound : icpBaseInterp.IsISoundBaseInterp arithTargetInterp arithWitDomain Ax' := by
    refine ⟨icp_isTypeInformativeBaseInterp, fun hψ ↦ ?_⟩
    rcases hψ with hHA | ⟨rfl, rfl⟩
    · exact icp_isISoundBaseInterp.2 hHA
    · exact icp_contType2_isIInterpretable
  have hDeriv : SeqDeriv Ax' [] extType2Formula :=
    SeqDeriv.cut (Γ := []) (Γ' := [])
      (.ax (Or.inr ⟨rfl, rfl⟩))
      (seqDeriv_contType2_imp_extType2 (Ax := Ax'))
  exact icpBaseInterp.isIInterpretable_of_seqDeriv hSound hDeriv

/-! ### The continuous type-structure $\mathcal{C}^=$ -/

/-- The type-theoretic structure $\mathcal{C}^= = (\mathcal{C}^=_\sigma)_\sigma$ of
$\mathcal{U}^{\mathrm{cp}}$-realizable elements of the full set-theoretic structure
$\mathcal{S}^\omega$. -/
@[expose]
noncomputable def cEqCarrier (σ : PureArithType) : Set (fullArithStructure.carrier σ.toArith) :=
  realizableSubstructure icpBaseInterp arithTargetInterp arithWitDomain σ

lemma cEqCarrier_def (σ : PureArithType) :
    cEqCarrier σ = realizableSubstructure icpBaseInterp arithTargetInterp arithWitDomain σ := rfl

@[simp]
lemma mem_cEqCarrier_iff {σ : PureArithType} {x : fullArithStructure.carrier σ.toArith} :
    x ∈ cEqCarrier σ ↔
      ∃ a : TupleVal arithGroundCarrier (icpBaseInterp.typePosTypes σ.toArith),
        ∀ b : TupleVal arithGroundCarrier (icpBaseInterp.typeNegTypes σ.toArith),
          icpBaseInterp.typeRel σ.toArith x a b := by
  simp only [cEqCarrier, mem_realizableSubstructure_iff, arithWitDomain_tupleMem, true_and,
    true_implies]

/-- The type-structure $\mathcal{C}^=$ is a model of Gödel's theory $\mathbf{T}$. -/
theorem cEq_isModelOfGodelT : IsModelOfGodelT cEqCarrier :=
  realizableSubstructure_modelOfGodelT icp_isTypeInformativeBaseInterp

/-- At type 0, $\mathcal{C}^=_{\mathbb{N}} = \mathbb{N}$. -/
theorem cEq_type0_eq_univ : cEqCarrier (.ground ()) = Set.univ :=
  realizableSubstructure_nat_eq_univ icp_isTypeInformativeBaseInterp

/-- At type 1, $\mathcal{C}^=_{\mathbb{N} \to \mathbb{N}}$ consists of all functions
$\mathbb{N} \to \mathbb{N}$. -/
theorem cEq_type1_eq_univ : cEqCarrier (.arrow (.ground ()) (.ground ())) = Set.univ := by
  ext f
  simp only [Set.mem_univ, iff_true]
  exact (mem_cEqCarrier_iff (σ := .arrow (.ground ()) (.ground ())) (x := f)).mpr
    ⟨(f, PUnit.unit), fun q ↦ (icp_type1_rel_iff f (f, PUnit.unit) q).mpr rfl⟩

/-- Characterization of $\mathcal{C}^=$ at type 2: a functional $\Phi : (\mathbb{N} \to \mathbb{N})
\to \mathbb{N}$ belongs to $\mathcal{C}^=_{(\mathbb{N} \to \mathbb{N}) \to \mathbb{N}}$ if and only
if it is pointwise continuous with a finite-set modulus of continuity $\mu$. -/
theorem mem_cEq_type2_iff (Φ : (ℕ → ℕ) → ℕ) :
    Φ ∈ cEqCarrier (.arrow (.arrow (.ground ()) (.ground ())) (.ground ())) ↔
      ∃ μ : (ℕ → ℕ) → NonemptyFinSet ℕ,
        ∀ h f : ℕ → ℕ, (∀ k ∈ μ h, f k = h k) → Φ f = Φ h := by
  refine (mem_cEqCarrier_iff
    (σ := .arrow (.arrow (.ground ()) (.ground ())) (.ground ())) (x := Φ)).trans ?_
  constructor
  · rintro ⟨⟨Ψ, μ, ⟨⟩⟩, hrel⟩
    refine ⟨μ, fun h f hfh ↦ ?_⟩
    have hh := (icp_type2_rel_iff Φ Ψ μ h).mp (hrel (h, PUnit.unit))
    exact (hh f hfh).trans (hh h fun _ _ ↦ rfl).symm
  · rintro ⟨μ, hμ⟩
    refine ⟨(Φ, μ, PUnit.unit), fun ⟨h, ⟨⟩⟩ ↦ ?_⟩
    exact (icp_type2_rel_iff Φ Φ μ h).mpr (hμ h)

/-- Concrete positive witness in $\mathcal{C}^=_2$: evaluation at $0$, $\Phi(f) = f(0)$, is
pointwise continuous and belongs to $\mathcal{C}^=_{(\mathbb{N}\to\mathbb{N})\to\mathbb{N}}$. -/
theorem evalAtZero_mem_cEq_type2 :
    (fun f : ℕ → ℕ ↦ f 0) ∈
      cEqCarrier (.arrow (.arrow (.ground ()) (.ground ())) (.ground ())) := by
  rw [mem_cEq_type2_iff]
  refine ⟨fun _ ↦ NonemptyFinSet.singleton 0, fun h f hfh ↦ ?_⟩
  exact hfh 0 (NonemptyFinSet.mem_singleton.mpr rfl)

/-- Discontinuous test functional returning $1$ if $\exists n,\, f(n) \neq 0$ and $0$ otherwise. -/
noncomputable def existsNonzeroFunctional (f : ℕ → ℕ) : ℕ := by
  classical exact if ∃ n : ℕ, f n ≠ 0 then 1 else 0

/-- Concrete negative sharpness witness: the discontinuous functional `existsNonzeroFunctional`
does not belong to $\mathcal{C}^=_{(\mathbb{N}\to\mathbb{N})\to\mathbb{N}}$. -/
theorem existsNonzero_not_mem_cEq_type2 :
    existsNonzeroFunctional ∉
      cEqCarrier (.arrow (.arrow (.ground ()) (.ground ())) (.ground ())) := by
  rw [mem_cEq_type2_iff]
  rintro ⟨μ, hμ⟩
  let h : ℕ → ℕ := fun _ ↦ 0
  let N : ℕ := NonemptyFinSet.natMax (μ h) + 1
  let f : ℕ → ℕ := fun k ↦ if k = N then 1 else 0
  have hagree : ∀ k ∈ μ h, f k = h k := by
    intro k hk
    have hle : k ≤ NonemptyFinSet.natMax (μ h) := NonemptyFinSet.le_natMax hk
    have hne : k ≠ N := by omega
    simp [f, h, hne]
  have heq := hμ h f hagree
  have hf : existsNonzeroFunctional f = 1 := by
    have hex : ∃ n : ℕ, f n ≠ 0 := ⟨N, by simp [f]⟩
    simp [existsNonzeroFunctional, hex]
  have hh : existsNonzeroFunctional h = 0 := by
    have hnex : ¬ ∃ n : ℕ, h n ≠ 0 := by simp [h]
    simp [existsNonzeroFunctional, hnex]
  omega

end FunctionalInterpretation
