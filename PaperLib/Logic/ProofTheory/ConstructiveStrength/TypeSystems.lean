module

public import PaperLib.Logic.ProofTheory.ConstructiveStrength.Defs
public import PaperLib.Logic.ProofTheory.ConstructiveStrength.TypeSyntax

/-!
# Syntactic Martin-Löf Type Theories with Inductive Covers, Positivity, and Superuniverses

This module formalizes natural-deduction typing and definitional equality rules for the family of
intensional Martin-Löf type theories parameterized by
`PaperLib.ConstructiveStrength.MLFeatureFlags`, over the pure De Bruijn syntax from
`PaperLib.Logic.ProofTheory.ConstructiveStrength.TypeSyntax`:

- feature flags `PaperLib.ConstructiveStrength.MLFeatureFlags` selecting $\mathbf{MLtt}_0$,
  $\mathbf{MLtt}_{\mathrm{ind}}$, $\mathbf{MLtt}_{\mathrm{cind}}$,
  $\mathbf{MLtt}_{\mathrm{cind}} + \mathbf{CT}$, $\mathbf{MLS}$, $\mathbf{MLS} + \mathbf{CT}$,
  $\mathbf{MLS}_{\mathrm{ind}}$, $\mathbf{MLS}_{\mathrm{ind}} + \mathbf{CT}$, $\mathbf{MLS}^*$,
  $\mathbf{MLS}^* + \mathbf{CT}$, and the combined system `superIndVCt`;
- definitional conversion `PaperLib.ConstructiveStrength.MLDefEqType` and
  `PaperLib.ConstructiveStrength.MLDefEqTerm` omitting the $\xi$-rule on $\lambda$-abstractions
  (following Maietti, Maschio, and Rathjen's replacement-only equality discipline for compatibility
  with formal Church's Thesis $\mathbf{CT}$), with full Tarski universe and superuniverse decoding
  equalities (including `el_subInj_uDom` and `el_subInj_uW`), Cantor natural-number pairing and
  primitive-recursion $\beta$/$\eta$-equations, $\beta$-rules for $W$-types, iterative sets $V$,
  and inductive basic covers, and non-binding congruence rules;
- context well-formedness, type well-formedness (including domain-guarded $\Pi$-introduction),
  proof-dependent inductive basic cover elimination (`indCovElim`), coinductive positivity axioms
  (`coindAx1`, `coindAx2`, `coindAx3`), superuniverse reflection (`codeSuperUniv`, `subInj`,
  `uDom`, `uW`), Aczel's iterative sets type $V$ (`iterSet`) with both `supV` introduction and
  `elimV` elimination, and purely syntactic formal Church's Thesis (`ctWitness`);
- canonical `Pi01Theory` packaging `PaperLib.ConstructiveStrength.MLFeatureFlags.toPi01Theory`,
  internal derivations of third and fourth Peano axioms (`mlDerivable_nat_zero_ne_succ`,
  `mlDerivable_nat_succ_inj`), primitive-recursive $\Pi^0_1$ witnesses
  (`mlProves_pi01_fst_pair_zero`, `mlProves_pi01_prec_zero`, `mlProves_pi01_prec_zero_id`), and
  syntactic $\Pi^0_1$ subtheory reducibilities.

## Main definitions

- `PaperLib.ConstructiveStrength.MLFeatureFlags`,
  `PaperLib.ConstructiveStrength.MLFeatureFlags.toPi01Theory`.
- `PaperLib.ConstructiveStrength.MLCtxWellFormed`,
  `PaperLib.ConstructiveStrength.MLTypeWellFormed`,
  `PaperLib.ConstructiveStrength.MLDefEqType`, `PaperLib.ConstructiveStrength.MLDefEqTerm`,
  `PaperLib.ConstructiveStrength.MLDerivable`.

## Main results

- `PaperLib.ConstructiveStrength.mlDerivable_nat_zero_ne_succ`,
  `PaperLib.ConstructiveStrength.mlDerivable_nat_succ_inj`,
  `PaperLib.ConstructiveStrength.mlProves_pi01_fst_pair_zero`,
  `PaperLib.ConstructiveStrength.mlProves_pi01_prec_zero`,
  `PaperLib.ConstructiveStrength.mlProves_pi01_prec_zero_id`,
  `PaperLib.ConstructiveStrength.mlDerivable_numeral`,
  `PaperLib.ConstructiveStrength.mlDefEqTerm_primrecApp_numeral`,
  `PaperLib.ConstructiveStrength.mlDefEqTerm_kleeneTBool_numeral`,
  `PaperLib.ConstructiveStrength.mlDerivable_not_kleeneT_zero`.
- `PaperLib.ConstructiveStrength.MLFeatureFlags.toPi01Theory_provesBot`,
  `PaperLib.ConstructiveStrength.MLDerivable.mono`,
  `PaperLib.ConstructiveStrength.pi01Reducible_of_le`,
  `PaperLib.ConstructiveStrength.mltt0_pi01Reducible_mlttInd`,
  `PaperLib.ConstructiveStrength.not_iterSetWellFormed_mls`.

## References

- E. Griffor and M. Rathjen, *The strength of some Martin-Löf type theories*, Archive for
  Mathematical Logic (1994), `doi:10.1007/bf01278464`.
- E. Palmgren, *On universes in type theory*, in *Twenty-Five Years of Constructive Type Theory*,
  Oxford University Press (1998), `doi:10.1093/oso/9780198501275.003.0012`.
- M. E. Maietti, S. Maschio, and M. Rathjen, *A realizability semantics for inductive formal
  topologies, Church's Thesis and Axiom of Choice*, Logical Methods in Computer Science (2021),
  `doi:10.23638/lmcs-17(2:21)2021`.

## Tags

proof theory, Martin-Löf type theory, superuniverse, inductive basic cover, Church's Thesis
-/

public section

namespace PaperLib.ConstructiveStrength

/-! ### 1. Feature Flags and Pure Syntactic Martin-Löf Calculus -/

/-- Feature flags selecting subsystems of Martin-Löf type theory. -/
structure MLFeatureFlags where
  /-- Includes inductive basic covers $a \triangleleft_{s,i,c} v$ in $\mathcal{U}$. -/
  hasIndCov : Bool := false
  /-- Includes coinductive positivity relations $a \ltimes_{s,i,c} v$ in $\mathcal{U}$. -/
  hasCoindPos : Bool := false
  /-- Includes Palmgren's superuniverse operator $\mathbf{u}(a, b)$ and $\widehat{W}$-codes. -/
  hasSuperUniv : Bool := false
  /-- Includes Aczel's iterative sets type $V$ (`MLType.iterSet`). -/
  hasIterSet : Bool := false
  /-- Includes formal Church's Thesis `MLTerm.ctWitness`. -/
  hasCT : Bool := false
  deriving DecidableEq

namespace MLFeatureFlags

/-- Default `MLFeatureFlags` witness (`MLFeatureFlags.mltt0`). -/
instance instInhabited : Inhabited MLFeatureFlags := ⟨{}⟩

/-- Base Martin-Löf type theory $\mathbf{MLtt}_0$ with one Tarski universe $\mathcal{U}_0$. -/
@[expose] def mltt0 : MLFeatureFlags := {}
/-- $\mathbf{MLtt}_{\mathrm{ind}}$: Martin-Löf type theory with inductive basic covers. -/
@[expose] def mlttInd : MLFeatureFlags := { hasIndCov := true }
/-- $\mathbf{MLtt}_{\mathrm{cind}}$: $\mathbf{MLtt}_{\mathrm{ind}}$ extended with coinductive
positivity relations. -/
@[expose] def mlttCind : MLFeatureFlags := { hasIndCov := true, hasCoindPos := true }
/-- $\mathbf{MLtt}_{\mathrm{cind}} + \mathbf{CT}$. -/
@[expose] def mlttCindCt : MLFeatureFlags :=
  { hasIndCov := true, hasCoindPos := true, hasCT := true }
/-- $\mathbf{MLS}$: Martin-Löf's superuniverse theory with $W$-types and $\mathbf{u}(a, b)$. -/
@[expose] def mls : MLFeatureFlags := { hasSuperUniv := true }
/-- $\mathbf{MLS} + \mathbf{CT}$. -/
@[expose] def mlsCt : MLFeatureFlags := { hasSuperUniv := true, hasCT := true }
/-- $\mathbf{MLS}_{\mathrm{ind}}$: superuniverse theory closed under inductive basic covers. -/
@[expose] def mlsInd : MLFeatureFlags := { hasIndCov := true, hasSuperUniv := true }
/-- $\mathbf{MLS}_{\mathrm{ind}} + \mathbf{CT}$. -/
@[expose] def mlsIndCt : MLFeatureFlags :=
  { hasIndCov := true, hasSuperUniv := true, hasCT := true }
/-- $\mathbf{MLS}^*$: $\mathbf{MLS}$ extended with Aczel's iterative sets type $V$. -/
@[expose] def mlsStar : MLFeatureFlags := { hasSuperUniv := true, hasIterSet := true }
/-- $\mathbf{MLS}^* + \mathbf{CT}$. -/
@[expose] def mlsStarCt : MLFeatureFlags :=
  { hasSuperUniv := true, hasIterSet := true, hasCT := true }
/-- Combined system $\mathbf{MLS}_{\mathrm{ind}} + \mathbf{MLS}^* + \mathbf{CT}$. -/
@[expose] def superIndVCt : MLFeatureFlags :=
  { hasIndCov := true, hasSuperUniv := true, hasIterSet := true, hasCT := true }

/-- Flagwise subsystem order on `MLFeatureFlags`. -/
instance instLE : LE MLFeatureFlags where
  le F₁ F₂ :=
    (F₁.hasIndCov → F₂.hasIndCov) ∧
    (F₁.hasCoindPos → F₂.hasCoindPos) ∧
    (F₁.hasSuperUniv → F₂.hasSuperUniv) ∧
    (F₁.hasIterSet → F₂.hasIterSet) ∧
    (F₁.hasCT → F₂.hasCT)

end MLFeatureFlags

mutual
/-- Context well-formedness `MLCtxWellFormed F Γ`. -/
inductive MLCtxWellFormed (F : MLFeatureFlags) : List MLType → Prop
  | nil : MLCtxWellFormed F []
  | cons {Γ : List MLType} {A : MLType} :
      MLCtxWellFormed F Γ → MLTypeWellFormed F Γ A → MLCtxWellFormed F (A :: Γ)

/-- Type well-formedness `MLTypeWellFormed F Γ A` ($\Gamma \vdash_F A\;\mathrm{type}$). -/
inductive MLTypeWellFormed (F : MLFeatureFlags) : List MLType → MLType → Prop
  | empty {Γ : List MLType} : MLCtxWellFormed F Γ → MLTypeWellFormed F Γ .empty
  | unit {Γ : List MLType} : MLCtxWellFormed F Γ → MLTypeWellFormed F Γ .unit
  | nat {Γ : List MLType} : MLCtxWellFormed F Γ → MLTypeWellFormed F Γ .nat
  | univ {Γ : List MLType} : MLCtxWellFormed F Γ → MLTypeWellFormed F Γ .univ
  | iterSet {Γ : List MLType} :
      F.hasIterSet = true → MLCtxWellFormed F Γ → MLTypeWellFormed F Γ .iterSet
  | pi {Γ : List MLType} {A B : MLType} :
      MLTypeWellFormed F Γ A → MLTypeWellFormed F (A :: Γ) B → MLTypeWellFormed F Γ (.pi A B)
  | sigma {Γ : List MLType} {A B : MLType} :
      MLTypeWellFormed F Γ A → MLTypeWellFormed F (A :: Γ) B → MLTypeWellFormed F Γ (.sigma A B)
  | sum {Γ : List MLType} {A B : MLType} :
      MLTypeWellFormed F Γ A → MLTypeWellFormed F Γ B → MLTypeWellFormed F Γ (.sum A B)
  | idType {Γ : List MLType} {A : MLType} {a b : MLTerm} :
      MLTypeWellFormed F Γ A → MLDerivable F Γ a A → MLDerivable F Γ b A →
      MLTypeWellFormed F Γ (.idType A a b)
  | el {Γ : List MLType} {c : MLTerm} :
      MLDerivable F Γ c .univ → MLTypeWellFormed F Γ (.el c)

/-- Definitional type equality `MLDefEqType F Γ A B`
($\Gamma \vdash_F A \equiv B\;\mathrm{type}$). -/
inductive MLDefEqType (F : MLFeatureFlags) : List MLType → MLType → MLType → Prop
  | refl {Γ : List MLType} {A : MLType} :
      MLTypeWellFormed F Γ A → MLDefEqType F Γ A A
  | symm {Γ : List MLType} {A B : MLType} :
      MLDefEqType F Γ A B → MLDefEqType F Γ B A
  | trans {Γ : List MLType} {A B C : MLType} :
      MLDefEqType F Γ A B → MLDefEqType F Γ B C → MLDefEqType F Γ A C
  | pi_congr {Γ : List MLType} {A₁ A₂ B₁ B₂ : MLType} :
      MLDefEqType F Γ A₁ A₂ → MLDefEqType F (A₁ :: Γ) B₁ B₂ →
      MLDefEqType F Γ (.pi A₁ B₁) (.pi A₂ B₂)
  | sigma_congr {Γ : List MLType} {A₁ A₂ B₁ B₂ : MLType} :
      MLDefEqType F Γ A₁ A₂ → MLDefEqType F (A₁ :: Γ) B₁ B₂ →
      MLDefEqType F Γ (.sigma A₁ B₁) (.sigma A₂ B₂)
  | sum_congr {Γ : List MLType} {A₁ A₂ B₁ B₂ : MLType} :
      MLDefEqType F Γ A₁ A₂ → MLDefEqType F Γ B₁ B₂ →
      MLDefEqType F Γ (.sum A₁ B₁) (.sum A₂ B₂)
  | id_congr {Γ : List MLType} {A₁ A₂ : MLType} {a₁ a₂ b₁ b₂ : MLTerm} :
      MLDefEqType F Γ A₁ A₂ → MLDefEqTerm F Γ a₁ a₂ A₁ → MLDefEqTerm F Γ b₁ b₂ A₁ →
      MLDefEqType F Γ (.idType A₁ a₁ b₁) (.idType A₂ a₂ b₂)
  | el_congr {Γ : List MLType} {c₁ c₂ : MLTerm} :
      MLDefEqTerm F Γ c₁ c₂ .univ → MLDefEqType F Γ (.el c₁) (.el c₂)
  | el_codeEmpty {Γ : List MLType} :
      MLCtxWellFormed F Γ → MLDefEqType F Γ (.el .codeEmpty) .empty
  | el_codeUnit {Γ : List MLType} :
      MLCtxWellFormed F Γ → MLDefEqType F Γ (.el .codeUnit) .unit
  | el_codeNat {Γ : List MLType} :
      MLCtxWellFormed F Γ → MLDefEqType F Γ (.el .codeNat) .nat
  | el_codePi {Γ : List MLType} {a f : MLTerm} :
      MLDerivable F Γ a .univ → MLDerivable F Γ f (nonDepPi (.el a) .univ) →
      MLDefEqType F Γ (.el (.codePi a f)) (.pi (.el a) (.el (.app (f.shift 1 0) (.var 0))))
  | el_codeSigma {Γ : List MLType} {a f : MLTerm} :
      MLDerivable F Γ a .univ → MLDerivable F Γ f (nonDepPi (.el a) .univ) →
      MLDefEqType F Γ (.el (.codeSigma a f)) (.sigma (.el a) (.el (.app (f.shift 1 0) (.var 0))))
  | el_codeSum {Γ : List MLType} {a b : MLTerm} :
      MLDerivable F Γ a .univ → MLDerivable F Γ b .univ →
      MLDefEqType F Γ (.el (.codeSum a b)) (.sum (.el a) (.el b))
  | el_codeId {Γ : List MLType} {a x y : MLTerm} :
      MLDerivable F Γ a .univ → MLDerivable F Γ x (.el a) → MLDerivable F Γ y (.el a) →
      MLDefEqType F Γ (.el (.codeId a x y)) (.idType (.el a) x y)
  | el_subInj_uDom {Γ : List MLType} {a b : MLTerm} :
      F.hasSuperUniv = true → MLDerivable F Γ a .univ →
      MLDerivable F Γ b (nonDepPi (.el a) .univ) →
      MLDefEqType F Γ (.el (.subInj (.uDom a))) (.el a)
  | el_subInj_uBase {Γ : List MLType} {a b z : MLTerm} :
      F.hasSuperUniv = true → MLDerivable F Γ a .univ →
      MLDerivable F Γ b (nonDepPi (.el a) .univ) → MLDerivable F Γ z (.el a) →
      MLDefEqType F Γ (.el (.subInj (.uBase b z))) (.el (.app b z))
  | el_subInj_uEmpty {Γ : List MLType} :
      F.hasSuperUniv = true → MLCtxWellFormed F Γ →
      MLDefEqType F Γ (.el (.subInj .uEmpty)) .empty
  | el_subInj_uUnit {Γ : List MLType} :
      F.hasSuperUniv = true → MLCtxWellFormed F Γ →
      MLDefEqType F Γ (.el (.subInj .uUnit)) .unit
  | el_subInj_uNat {Γ : List MLType} :
      F.hasSuperUniv = true → MLCtxWellFormed F Γ →
      MLDefEqType F Γ (.el (.subInj .uNat)) .nat
  | el_subInj_uPi {Γ : List MLType} {a b c g : MLTerm} :
      F.hasSuperUniv = true → MLDerivable F Γ a .univ →
      MLDerivable F Γ b (nonDepPi (.el a) .univ) →
      MLDerivable F Γ c (.el (.codeSuperUniv a b)) →
      MLDerivable F Γ g (nonDepPi (.el (.subInj c)) (.el (.codeSuperUniv a b))) →
      MLDefEqType F Γ (.el (.subInj (.uPi c g)))
        (.pi (.el (.subInj c)) (.el (.subInj (.app (g.shift 1 0) (.var 0)))))
  | el_subInj_uSigma {Γ : List MLType} {a b c g : MLTerm} :
      F.hasSuperUniv = true → MLDerivable F Γ a .univ →
      MLDerivable F Γ b (nonDepPi (.el a) .univ) →
      MLDerivable F Γ c (.el (.codeSuperUniv a b)) →
      MLDerivable F Γ g (nonDepPi (.el (.subInj c)) (.el (.codeSuperUniv a b))) →
      MLDefEqType F Γ (.el (.subInj (.uSigma c g)))
        (.sigma (.el (.subInj c)) (.el (.subInj (.app (g.shift 1 0) (.var 0)))))
  | el_subInj_uSum {Γ : List MLType} {a b c₁ c₂ : MLTerm} :
      F.hasSuperUniv = true → MLDerivable F Γ a .univ →
      MLDerivable F Γ b (nonDepPi (.el a) .univ) →
      MLDerivable F Γ c₁ (.el (.codeSuperUniv a b)) →
      MLDerivable F Γ c₂ (.el (.codeSuperUniv a b)) →
      MLDefEqType F Γ (.el (.subInj (.uSum c₁ c₂)))
        (.sum (.el (.subInj c₁)) (.el (.subInj c₂)))
  | el_subInj_uId {Γ : List MLType} {a b c x y : MLTerm} :
      F.hasSuperUniv = true → MLDerivable F Γ a .univ →
      MLDerivable F Γ b (nonDepPi (.el a) .univ) →
      MLDerivable F Γ c (.el (.codeSuperUniv a b)) →
      MLDerivable F Γ x (.el (.subInj c)) →
      MLDerivable F Γ y (.el (.subInj c)) →
      MLDefEqType F Γ (.el (.subInj (.uId c x y))) (.idType (.el (.subInj c)) x y)
  | el_subInj_uW {Γ : List MLType} {a b c g : MLTerm} :
      F.hasSuperUniv = true → MLDerivable F Γ a .univ →
      MLDerivable F Γ b (nonDepPi (.el a) .univ) →
      MLDerivable F Γ c (.el (.codeSuperUniv a b)) →
      MLDerivable F Γ g (nonDepPi (.el (.subInj c)) (.el (.codeSuperUniv a b))) →
      MLDefEqType F Γ (.el (.subInj (.uW c g)))
        (.el (.codeW (.subInj c) (.lam (.subInj (.app (g.shift 1 0) (.var 0))))))

/-- Definitional term equality `MLDefEqTerm F Γ t₁ t₂ A` ($\Gamma \vdash_F t_1 \equiv t_2 : A$),
following the $\xi$-free replacement discipline. -/
inductive MLDefEqTerm (F : MLFeatureFlags) : List MLType → MLTerm → MLTerm → MLType → Prop
  | refl {Γ : List MLType} {t : MLTerm} {A : MLType} :
      MLDerivable F Γ t A → MLDefEqTerm F Γ t t A
  | symm {Γ : List MLType} {t₁ t₂ : MLTerm} {A : MLType} :
      MLDefEqTerm F Γ t₁ t₂ A → MLDefEqTerm F Γ t₂ t₁ A
  | trans {Γ : List MLType} {t₁ t₂ t₃ : MLTerm} {A : MLType} :
      MLDefEqTerm F Γ t₁ t₂ A → MLDefEqTerm F Γ t₂ t₃ A → MLDefEqTerm F Γ t₁ t₃ A
  | conv {Γ : List MLType} {t₁ t₂ : MLTerm} {A B : MLType} :
      MLDefEqTerm F Γ t₁ t₂ A → MLDefEqType F Γ A B → MLDefEqTerm F Γ t₁ t₂ B
  | app_congr {Γ : List MLType} {A B : MLType} {f₁ f₂ a₁ a₂ : MLTerm} :
      (a₁.IsAtom = true ∨ B.NoVarUnderLam 0 = true) →
      MLDefEqTerm F Γ f₁ f₂ (.pi A B) → MLDefEqTerm F Γ a₁ a₂ A →
      MLDefEqTerm F Γ (.app f₁ a₁) (.app f₂ a₂) (B.subst0 a₁)
  | succ_congr {Γ : List MLType} {t₁ t₂ : MLTerm} :
      MLDefEqTerm F Γ t₁ t₂ .nat → MLDefEqTerm F Γ (.succ t₁) (.succ t₂) .nat
  | natElim_congr {Γ : List MLType} {C : MLType} {z s n₁ n₂ : MLTerm} :
      C.NoVarUnderLam 0 = true →
      MLTypeWellFormed F (.nat :: Γ) C → MLDerivable F Γ z (C.subst0 .zero) →
      MLDerivable F Γ s (.pi .nat (nonDepPi C ((C.shift 1 1).subst0 (.succ (.var 0))))) →
      MLDefEqTerm F Γ n₁ n₂ .nat →
      MLDefEqTerm F Γ (.natElim z s n₁) (.natElim z s n₂) (C.subst0 n₁)
  | natPair_congr {Γ : List MLType} {a₁ a₂ b₁ b₂ : MLTerm} :
      MLDefEqTerm F Γ a₁ a₂ .nat → MLDefEqTerm F Γ b₁ b₂ .nat →
      MLDefEqTerm F Γ (.natPair a₁ b₁) (.natPair a₂ b₂) .nat
  | pair_congr {Γ : List MLType} {A B : MLType} {a₁ a₂ b₁ b₂ : MLTerm} :
      (a₁.IsAtom = true ∨ B.NoVarUnderLam 0 = true) →
      MLTypeWellFormed F (A :: Γ) B →
      MLDefEqTerm F Γ a₁ a₂ A → MLDefEqTerm F Γ b₁ b₂ (B.subst0 a₁) →
      MLDefEqTerm F Γ (.pair a₁ b₁) (.pair a₂ b₂) (.sigma A B)
  | fst_congr {Γ : List MLType} {A B : MLType} {p₁ p₂ : MLTerm} :
      MLDefEqTerm F Γ p₁ p₂ (.sigma A B) → MLDefEqTerm F Γ (.fst p₁) (.fst p₂) A
  | snd_congr {Γ : List MLType} {A B : MLType} {p₁ p₂ : MLTerm} :
      B.NoVarUnderLam 0 = true →
      MLDefEqTerm F Γ p₁ p₂ (.sigma A B) →
      MLDefEqTerm F Γ (.snd p₁) (.snd p₂) (B.subst0 (.fst p₁))
  | inl_congr {Γ : List MLType} {A B : MLType} {a₁ a₂ : MLTerm} :
      MLTypeWellFormed F Γ B → MLDefEqTerm F Γ a₁ a₂ A →
      MLDefEqTerm F Γ (.inl a₁) (.inl a₂) (.sum A B)
  | inr_congr {Γ : List MLType} {A B : MLType} {b₁ b₂ : MLTerm} :
      MLTypeWellFormed F Γ A → MLDefEqTerm F Γ b₁ b₂ B →
      MLDefEqTerm F Γ (.inr b₁) (.inr b₂) (.sum A B)
  | codePi_congr {Γ : List MLType} {a₁ a₂ f₁ f₂ : MLTerm} :
      MLDefEqTerm F Γ a₁ a₂ .univ → MLDefEqTerm F Γ f₁ f₂ (nonDepPi (.el a₁) .univ) →
      MLDefEqTerm F Γ (.codePi a₁ f₁) (.codePi a₂ f₂) .univ
  | codeSigma_congr {Γ : List MLType} {a₁ a₂ f₁ f₂ : MLTerm} :
      MLDefEqTerm F Γ a₁ a₂ .univ → MLDefEqTerm F Γ f₁ f₂ (nonDepPi (.el a₁) .univ) →
      MLDefEqTerm F Γ (.codeSigma a₁ f₁) (.codeSigma a₂ f₂) .univ
  | codeSum_congr {Γ : List MLType} {a₁ a₂ b₁ b₂ : MLTerm} :
      MLDefEqTerm F Γ a₁ a₂ .univ → MLDefEqTerm F Γ b₁ b₂ .univ →
      MLDefEqTerm F Γ (.codeSum a₁ b₁) (.codeSum a₂ b₂) .univ
  | codeId_congr {Γ : List MLType} {a₁ a₂ x₁ x₂ y₁ y₂ : MLTerm} :
      MLDefEqTerm F Γ a₁ a₂ .univ → MLDefEqTerm F Γ x₁ x₂ (.el a₁) →
      MLDefEqTerm F Γ y₁ y₂ (.el a₁) →
      MLDefEqTerm F Γ (.codeId a₁ x₁ y₁) (.codeId a₂ x₂ y₂) .univ
  | codeW_congr {Γ : List MLType} {a₁ a₂ b₁ b₂ : MLTerm} :
      F.hasSuperUniv = true → MLDefEqTerm F Γ a₁ a₂ .univ →
      MLDefEqTerm F Γ b₁ b₂ (nonDepPi (.el a₁) .univ) →
      MLDefEqTerm F Γ (.codeW a₁ b₁) (.codeW a₂ b₂) .univ
  | codeSuperUniv_congr {Γ : List MLType} {a₁ a₂ b₁ b₂ : MLTerm} :
      F.hasSuperUniv = true → MLDefEqTerm F Γ a₁ a₂ .univ →
      MLDefEqTerm F Γ b₁ b₂ (nonDepPi (.el a₁) .univ) →
      MLDefEqTerm F Γ (.codeSuperUniv a₁ b₁) (.codeSuperUniv a₂ b₂) .univ
  | subInj_congr {Γ : List MLType} {a b c₁ c₂ : MLTerm} :
      F.hasSuperUniv = true →
      MLDerivable F Γ a .univ → MLDerivable F Γ b (nonDepPi (.el a) .univ) →
      MLDefEqTerm F Γ c₁ c₂ (.el (.codeSuperUniv a b)) →
      MLDefEqTerm F Γ (.subInj c₁) (.subInj c₂) .univ
  | uDom_congr {Γ : List MLType} {a₁ a₂ b : MLTerm} :
      F.hasSuperUniv = true → MLDefEqTerm F Γ a₁ a₂ .univ →
      MLDerivable F Γ b (nonDepPi (.el a₁) .univ) →
      MLDefEqTerm F Γ (.uDom a₁) (.uDom a₂) (.el (.codeSuperUniv a₁ b))
  | uBase_congr {Γ : List MLType} {a b₁ b₂ z₁ z₂ : MLTerm} :
      F.hasSuperUniv = true → MLDerivable F Γ a .univ →
      MLDefEqTerm F Γ b₁ b₂ (nonDepPi (.el a) .univ) → MLDefEqTerm F Γ z₁ z₂ (.el a) →
      MLDefEqTerm F Γ (.uBase b₁ z₁) (.uBase b₂ z₂) (.el (.codeSuperUniv a b₁))
  | uPi_congr {Γ : List MLType} {a b c₁ c₂ g₁ g₂ : MLTerm} :
      F.hasSuperUniv = true → MLDerivable F Γ a .univ →
      MLDerivable F Γ b (nonDepPi (.el a) .univ) →
      MLDefEqTerm F Γ c₁ c₂ (.el (.codeSuperUniv a b)) →
      MLDefEqTerm F Γ g₁ g₂ (nonDepPi (.el (.subInj c₁)) (.el (.codeSuperUniv a b))) →
      MLDefEqTerm F Γ (.uPi c₁ g₁) (.uPi c₂ g₂) (.el (.codeSuperUniv a b))
  | uSigma_congr {Γ : List MLType} {a b c₁ c₂ g₁ g₂ : MLTerm} :
      F.hasSuperUniv = true → MLDerivable F Γ a .univ →
      MLDerivable F Γ b (nonDepPi (.el a) .univ) →
      MLDefEqTerm F Γ c₁ c₂ (.el (.codeSuperUniv a b)) →
      MLDefEqTerm F Γ g₁ g₂ (nonDepPi (.el (.subInj c₁)) (.el (.codeSuperUniv a b))) →
      MLDefEqTerm F Γ (.uSigma c₁ g₁) (.uSigma c₂ g₂) (.el (.codeSuperUniv a b))
  | uSum_congr {Γ : List MLType} {a b c₁ c₂ d₁ d₂ : MLTerm} :
      F.hasSuperUniv = true → MLDerivable F Γ a .univ →
      MLDerivable F Γ b (nonDepPi (.el a) .univ) →
      MLDefEqTerm F Γ c₁ c₂ (.el (.codeSuperUniv a b)) →
      MLDefEqTerm F Γ d₁ d₂ (.el (.codeSuperUniv a b)) →
      MLDefEqTerm F Γ (.uSum c₁ d₁) (.uSum c₂ d₂) (.el (.codeSuperUniv a b))
  | uId_congr {Γ : List MLType} {a b c₁ c₂ x₁ x₂ y₁ y₂ : MLTerm} :
      F.hasSuperUniv = true → MLDerivable F Γ a .univ →
      MLDerivable F Γ b (nonDepPi (.el a) .univ) →
      MLDefEqTerm F Γ c₁ c₂ (.el (.codeSuperUniv a b)) →
      MLDefEqTerm F Γ x₁ x₂ (.el (.subInj c₁)) →
      MLDefEqTerm F Γ y₁ y₂ (.el (.subInj c₁)) →
      MLDefEqTerm F Γ (.uId c₁ x₁ y₁) (.uId c₂ x₂ y₂) (.el (.codeSuperUniv a b))
  | uW_congr {Γ : List MLType} {a b c₁ c₂ g₁ g₂ : MLTerm} :
      F.hasSuperUniv = true → MLDerivable F Γ a .univ →
      MLDerivable F Γ b (nonDepPi (.el a) .univ) →
      MLDefEqTerm F Γ c₁ c₂ (.el (.codeSuperUniv a b)) →
      MLDefEqTerm F Γ g₁ g₂ (nonDepPi (.el (.subInj c₁)) (.el (.codeSuperUniv a b))) →
      MLDefEqTerm F Γ (.uW c₁ g₁) (.uW c₂ g₂) (.el (.codeSuperUniv a b))
  | beta_pi {Γ : List MLType} {A B : MLType} {body a : MLTerm} :
      (a.IsAtom = true ∨ (body.NoVarUnderLam 0 = true ∧ B.NoVarUnderLam 0 = true)) →
      MLTypeWellFormed F Γ A → MLDerivable F (A :: Γ) body B → MLDerivable F Γ a A →
      MLDefEqTerm F Γ (.app (.lam body) a) (body.subst0 a) (B.subst0 a)
  | beta_pi2 {Γ : List MLType} {A B C : MLType} {body a₁ a₂ : MLTerm} :
      (B.NoVarUnderLam 0 = true ∧ body.NoVarUnderLam 0 = true ∧ body.NoVarUnderLam 1 = true ∧
        C.NoVarUnderLam 0 = true ∧ C.NoVarUnderLam 1 = true) →
      MLTypeWellFormed F Γ A → MLTypeWellFormed F (A :: Γ) B →
      MLDerivable F (B :: A :: Γ) body C →
      MLDerivable F Γ a₁ A → MLDerivable F Γ a₂ (B.subst0 a₁) →
      MLDefEqTerm F Γ (.app (.app (.lam (.lam body)) a₁) a₂)
        (body.subst2 a₁ a₂) (C.subst2 a₁ a₂)
  | beta_pi3 {Γ : List MLType} {A B C D : MLType} {body a₁ a₂ a₃ : MLTerm} :
      (B.NoVarUnderLam 0 = true ∧ C.NoVarUnderLam 0 = true ∧ C.NoVarUnderLam 1 = true ∧
        body.NoVarUnderLam 0 = true ∧ body.NoVarUnderLam 1 = true ∧ body.NoVarUnderLam 2 = true ∧
        D.NoVarUnderLam 0 = true ∧ D.NoVarUnderLam 1 = true ∧ D.NoVarUnderLam 2 = true) →
      MLTypeWellFormed F Γ A → MLTypeWellFormed F (A :: Γ) B →
      MLTypeWellFormed F (B :: A :: Γ) C →
      MLDerivable F (C :: B :: A :: Γ) body D →
      MLDerivable F Γ a₁ A → MLDerivable F Γ a₂ (B.subst0 a₁) →
      MLDerivable F Γ a₃ (C.subst2 a₁ a₂) →
      MLDefEqTerm F Γ (.app (.app (.app (.lam (.lam (.lam body))) a₁) a₂) a₃)
        (((body.substAt 2 a₁).substAt 1 a₂).subst0 a₃)
        (((D.substAt 2 a₁).substAt 1 a₂).subst0 a₃)
  | beta_iComb {Γ : List MLType} {A : MLType} {a : MLTerm} :
      MLTypeWellFormed F Γ A → MLDerivable F Γ a A → MLDefEqTerm F Γ (.app .iComb a) a A
  | beta_kComb {Γ : List MLType} {A B : MLType} {b a : MLTerm} :
      MLTypeWellFormed F Γ A → MLDerivable F Γ b B → MLDerivable F Γ a A →
      MLDefEqTerm F Γ (.app (.app .kComb b) a) b B
  | beta_sComb {Γ : List MLType} {A B C : MLType} {f g a : MLTerm} :
      (C.NoVarUnderLam 0 = true ∧ C.NoVarUnderLam 1 = true) →
      MLTypeWellFormed F Γ A → MLTypeWellFormed F (A :: Γ) B →
      MLTypeWellFormed F (B :: A :: Γ) C →
      MLDerivable F Γ f (.pi A (.pi B C)) → MLDerivable F Γ g (.pi A B) →
      MLDerivable F Γ a A →
      MLDefEqTerm F Γ (.app (.app (.app .sComb f) g) a) (.app (.app f a) (.app g a))
        ((C.substAt 1 a).subst0 (.app g a))
  | beta_unit {Γ : List MLType} {C : MLType} {c : MLTerm} :
      MLTypeWellFormed F (.unit :: Γ) C → MLDerivable F Γ c (C.subst0 .star) →
      MLDefEqTerm F Γ (.unitElim c .star) c (C.subst0 .star)
  | beta_nat_zero {Γ : List MLType} {C : MLType} {z s : MLTerm} :
      MLTypeWellFormed F (.nat :: Γ) C → MLDerivable F Γ z (C.subst0 .zero) →
      MLDerivable F Γ s (.pi .nat (nonDepPi C ((C.shift 1 1).subst0 (.succ (.var 0))))) →
      MLDefEqTerm F Γ (.natElim z s .zero) z (C.subst0 .zero)
  | beta_nat_succ {Γ : List MLType} {C : MLType} {z s n : MLTerm} :
      C.NoVarUnderLam 0 = true →
      MLTypeWellFormed F (.nat :: Γ) C → MLDerivable F Γ z (C.subst0 .zero) →
      MLDerivable F Γ s (.pi .nat (nonDepPi C ((C.shift 1 1).subst0 (.succ (.var 0))))) →
      MLDerivable F Γ n .nat →
      MLDefEqTerm F Γ (.natElim z s (.succ n))
        (.app (.app s n) (.natElim z s n)) (C.subst0 (.succ n))
  | beta_nat_fst_pair {Γ : List MLType} {a b : MLTerm} :
      MLDerivable F Γ a .nat → MLDerivable F Γ b .nat →
      MLDefEqTerm F Γ (.primrecApp .fst (.natPair a b)) a .nat
  | beta_nat_snd_pair {Γ : List MLType} {a b : MLTerm} :
      MLDerivable F Γ a .nat → MLDerivable F Γ b .nat →
      MLDefEqTerm F Γ (.primrecApp .snd (.natPair a b)) b .nat
  | beta_nat_pair_eta {Γ : List MLType} {t : MLTerm} :
      MLDerivable F Γ t .nat →
      MLDefEqTerm F Γ (.natPair (.primrecApp .fst t) (.primrecApp .snd t)) t .nat
  | beta_nat_pair_numeral {Γ : List MLType} (m n : ℕ) :
      MLCtxWellFormed F Γ →
      MLDefEqTerm F Γ (.natPair (.numeral m) (.numeral n)) (.numeral (Nat.pair m n)) .nat
  | beta_nat_pair_szudzik {Γ : List MLType} {a b : MLTerm} :
      MLDerivable F Γ a .nat → MLDerivable F Γ b .nat →
      MLDefEqTerm F Γ (.natPair a b) (.primrecApp szudzikPairPrimrec (.natPair a b)) .nat
  | beta_primrec_zero {Γ : List MLType} {t : MLTerm} :
      MLDerivable F Γ t .nat → MLDefEqTerm F Γ (.primrecApp .zero t) .zero .nat
  | beta_primrec_succ {Γ : List MLType} {t : MLTerm} :
      MLDerivable F Γ t .nat → MLDefEqTerm F Γ (.primrecApp .succ t) (.succ t) .nat
  | beta_primrec_id {Γ : List MLType} {t : MLTerm} :
      MLDerivable F Γ t .nat → MLDefEqTerm F Γ (.primrecApp .id t) t .nat
  | beta_primrec_pair {Γ : List MLType} {f g : PrimrecTerm} {t : MLTerm} :
      MLDerivable F Γ t .nat →
      MLDefEqTerm F Γ (.primrecApp (.pair f g) t)
        (.natPair (.primrecApp f t) (.primrecApp g t)) .nat
  | beta_primrec_comp {Γ : List MLType} {f g : PrimrecTerm} {t : MLTerm} :
      MLDerivable F Γ t .nat →
      MLDefEqTerm F Γ (.primrecApp (.comp f g) t) (.primrecApp f (.primrecApp g t)) .nat
  | beta_primrec_prec_zero {Γ : List MLType} {g h : PrimrecTerm} {x : MLTerm} :
      MLDerivable F Γ x .nat →
      MLDefEqTerm F Γ (.primrecApp (.prec g h) (.natPair x .zero)) (.primrecApp g x) .nat
  | beta_primrec_prec_succ {Γ : List MLType} {g h : PrimrecTerm} {x y : MLTerm} :
      MLDerivable F Γ x .nat → MLDerivable F Γ y .nat →
      MLDefEqTerm F Γ (.primrecApp (.prec g h) (.natPair x (.succ y)))
        (.primrecApp h (.natPair x (.natPair y (.primrecApp (.prec g h) (.natPair x y))))) .nat
  | primrec_congr {Γ : List MLType} {p : PrimrecTerm} {t₁ t₂ : MLTerm} :
      MLDefEqTerm F Γ t₁ t₂ .nat →
      MLDefEqTerm F Γ (.primrecApp p t₁) (.primrecApp p t₂) .nat
  | beta_kleeneTBool {Γ : List MLType} {e x z : MLTerm} :
      MLDerivable F Γ e .nat → MLDerivable F Γ x .nat → MLDerivable F Γ z .nat →
      MLDefEqTerm F Γ (.kleeneTBool e x z)
        (.primrecApp kleeneTPrimrec (.natPair (.natPair e x) z)) .nat
  | kleeneTBool_congr {Γ : List MLType} {e₁ e₂ x₁ x₂ z₁ z₂ : MLTerm} :
      MLDefEqTerm F Γ e₁ e₂ .nat → MLDefEqTerm F Γ x₁ x₂ .nat → MLDefEqTerm F Γ z₁ z₂ .nat →
      MLDefEqTerm F Γ (.kleeneTBool e₁ x₁ z₁) (.kleeneTBool e₂ x₂ z₂) .nat
  | beta_sigma_fst {Γ : List MLType} {A B : MLType} {a b : MLTerm} :
      MLTypeWellFormed F (A :: Γ) B → MLDerivable F Γ a A → MLDerivable F Γ b (B.subst0 a) →
      MLDefEqTerm F Γ (.fst (.pair a b)) a A
  | beta_sigma_snd {Γ : List MLType} {A B : MLType} {a b : MLTerm} :
      (a.IsAtom = true ∨ B.NoVarUnderLam 0 = true) →
      MLTypeWellFormed F (A :: Γ) B → MLDerivable F Γ a A → MLDerivable F Γ b (B.subst0 a) →
      MLDefEqTerm F Γ (.snd (.pair a b)) b (B.subst0 a)
  | beta_sum_inl {Γ : List MLType} {A B C : MLType} {f g a : MLTerm} :
      C.NoVarUnderLam 0 = true →
      MLTypeWellFormed F (.sum A B :: Γ) C →
      MLDerivable F Γ f (.pi A ((C.shift 1 1).subst0 (.inl (.var 0)))) →
      MLDerivable F Γ g (.pi B ((C.shift 1 1).subst0 (.inr (.var 0)))) →
      MLDerivable F Γ a A →
      MLDefEqTerm F Γ (.sumElim f g (.inl a)) (.app f a) (C.subst0 (.inl a))
  | beta_sum_inr {Γ : List MLType} {A B C : MLType} {f g b : MLTerm} :
      C.NoVarUnderLam 0 = true →
      MLTypeWellFormed F (.sum A B :: Γ) C →
      MLDerivable F Γ f (.pi A ((C.shift 1 1).subst0 (.inl (.var 0)))) →
      MLDerivable F Γ g (.pi B ((C.shift 1 1).subst0 (.inr (.var 0)))) →
      MLDerivable F Γ b B →
      MLDefEqTerm F Γ (.sumElim f g (.inr b)) (.app g b) (C.subst0 (.inr b))
  | beta_id {Γ : List MLType} {A C : MLType} {d a : MLTerm} :
      (a.IsAtom = true ∨
        (C.NoVarUnderLam 0 = true ∧ C.NoVarUnderLam 1 = true ∧ C.NoVarUnderLam 2 = true)) →
      MLTypeWellFormed F Γ A →
      MLTypeWellFormed F (.idType (A.shift 2 0) (.var 1) (.var 0) :: A.shift 1 0 :: A :: Γ) C →
      MLDerivable F Γ d (.pi A ((((C.shift 1 3).substAt 2 (.var 0)).substAt 1 (.var 0)).subst0
        (.refl (.var 0)))) →
      MLDerivable F Γ a A →
      MLDefEqTerm F Γ (.idElim d a a (.refl a)) (.app d a)
        (((C.substAt 2 a).substAt 1 a).subst0 (.refl a))
  | beta_W {Γ : List MLType} {a b h x f : MLTerm} {C : MLType} :
      F.hasSuperUniv = true → C.NoVarUnderLam 0 = true →
      MLDerivable F Γ a .univ → MLDerivable F Γ b (nonDepPi (.el a) .univ) →
      MLTypeWellFormed F (.el (.codeW a b) :: Γ) C →
      MLDerivable F Γ h (wElimStepType a b C) → MLDerivable F Γ x (.el a) →
      MLDerivable F Γ f (nonDepPi (.el (.app b x)) (.el (.codeW a b))) →
      MLDefEqTerm F Γ (.wElim h (.wSup x f))
        (.app (.app (.app h x) f) (wElimChild h f)) (C.subst0 (.wSup x f))
  | beta_V {Γ : List MLType} {h a f : MLTerm} {C : MLType} :
      F.hasIterSet = true → C.NoVarUnderLam 0 = true →
      MLTypeWellFormed F (.iterSet :: Γ) C → MLDerivable F Γ h (elimVStepType C) →
      MLDerivable F Γ a .univ → MLDerivable F Γ f (nonDepPi (.el a) .iterSet) →
      MLDefEqTerm F Γ (.elimV h (.supV a f))
        (.app (.app (.app h a) f) (elimVChild h f)) (C.subst0 (.supV a f))
  | beta_indCovRf {Γ : List MLType} {s i c v q₁ q₂ a r : MLTerm} {P : MLType} :
      F.hasIndCov = true → (P.NoVarUnderLam 0 = true ∧ P.NoVarUnderLam 1 = true) →
      MLDerivable F Γ s .univ → MLDerivable F Γ i (nonDepPi (.el s) .univ) →
      MLDerivable F Γ c (axCovCType s i) → MLDerivable F Γ v (nonDepPi (.el s) .univ) →
      MLTypeWellFormed F
        (.el (.codeIndCov (s.shift 1 0) (i.shift 1 0) (c.shift 1 0) (v.shift 1 0) (.var 0)) ::
          .el s :: Γ) P →
      MLDerivable F Γ q₁ (indCovQ1Type s v P) →
      MLDerivable F Γ q₂ (indCovQ2Type s i c v P) →
      MLDerivable F Γ a (.el s) → MLDerivable F Γ r (.el (.app v a)) →
      MLDefEqTerm F Γ (.indCovElim q₁ q₂ a (.indCovRf a r))
        (.app (.app q₁ a) r) (P.subst2 a (.indCovRf a r))
  | beta_indCovTr {Γ : List MLType} {s i c v q₁ q₂ a j k : MLTerm} {P : MLType} :
      F.hasIndCov = true → (P.NoVarUnderLam 0 = true ∧ P.NoVarUnderLam 1 = true) →
      MLDerivable F Γ s .univ → MLDerivable F Γ i (nonDepPi (.el s) .univ) →
      MLDerivable F Γ c (axCovCType s i) → MLDerivable F Γ v (nonDepPi (.el s) .univ) →
      MLTypeWellFormed F
        (.el (.codeIndCov (s.shift 1 0) (i.shift 1 0) (c.shift 1 0) (v.shift 1 0) (.var 0)) ::
          .el s :: Γ) P →
      MLDerivable F Γ q₁ (indCovQ1Type s v P) →
      MLDerivable F Γ q₂ (indCovQ2Type s i c v P) →
      MLDerivable F Γ a (.el s) → MLDerivable F Γ j (.el (.app i a)) →
      MLDerivable F Γ k (.pi (.el s)
        (nonDepPi (.el (.app (.app (.app (c.shift 1 0) (a.shift 1 0)) (j.shift 1 0)) (.var 0)))
          (.el (.codeIndCov (s.shift 1 0) (i.shift 1 0) (c.shift 1 0) (v.shift 1 0) (.var 0))))) →
      MLDefEqTerm F Γ (.indCovElim q₁ q₂ a (.indCovTr a j k))
        (.app (.app (.app (.app q₂ a) j) k) (indCovChild q₁ q₂ k))
        (P.subst2 a (.indCovTr a j k))
  | beta_indCovChild {Γ : List MLType} {s i c v q₁ q₂ a j k z u : MLTerm} {P : MLType} :
      F.hasIndCov = true → (P.NoVarUnderLam 0 = true ∧ P.NoVarUnderLam 1 = true) →
      MLDerivable F Γ s .univ → MLDerivable F Γ i (nonDepPi (.el s) .univ) →
      MLDerivable F Γ c (axCovCType s i) → MLDerivable F Γ v (nonDepPi (.el s) .univ) →
      MLTypeWellFormed F
        (.el (.codeIndCov (s.shift 1 0) (i.shift 1 0) (c.shift 1 0) (v.shift 1 0) (.var 0)) ::
          .el s :: Γ) P →
      MLDerivable F Γ q₁ (indCovQ1Type s v P) →
      MLDerivable F Γ q₂ (indCovQ2Type s i c v P) →
      MLDerivable F Γ a (.el s) → MLDerivable F Γ j (.el (.app i a)) →
      MLDerivable F Γ k (.pi (.el s)
        (nonDepPi (.el (.app (.app (.app (c.shift 1 0) (a.shift 1 0)) (j.shift 1 0)) (.var 0)))
          (.el (.codeIndCov (s.shift 1 0) (i.shift 1 0) (c.shift 1 0) (v.shift 1 0) (.var 0))))) →
      MLDerivable F Γ z (.el s) → MLDerivable F Γ u (.el (.app (.app (.app c a) j) z)) →
      MLDefEqTerm F Γ (.app (.app (indCovChild q₁ q₂ k) z) u)
        (.indCovElim q₁ q₂ z (.app (.app k z) u)) (P.subst2 z (.app (.app k z) u))

/-- Term typing derivability `MLDerivable F Γ t A` ($\Gamma \vdash_F t : A$). -/
inductive MLDerivable (F : MLFeatureFlags) : List MLType → MLTerm → MLType → Prop
  | var {Γ : List MLType} {i : ℕ} {A : MLType} :
      MLCtxWellFormed F Γ → Γ[i]? = some A → MLDerivable F Γ (.var i) (A.shift (i + 1) 0)
  | conv {Γ : List MLType} {t : MLTerm} {A B : MLType} :
      MLDerivable F Γ t A → MLDefEqType F Γ A B → MLDerivable F Γ t B
  | elim_empty {Γ : List MLType} {e : MLTerm} {C : MLType} :
      MLDerivable F Γ e .empty → MLTypeWellFormed F Γ C → MLDerivable F Γ (.abort e) C
  | intro_unit {Γ : List MLType} :
      MLCtxWellFormed F Γ → MLDerivable F Γ .star .unit
  | elim_unit {Γ : List MLType} {C : MLType} {c u : MLTerm} :
      (u.IsAtom = true ∨ C.NoVarUnderLam 0 = true) →
      MLTypeWellFormed F (.unit :: Γ) C → MLDerivable F Γ c (C.subst0 .star) →
      MLDerivable F Γ u .unit → MLDerivable F Γ (.unitElim c u) (C.subst0 u)
  | intro_zero {Γ : List MLType} :
      MLCtxWellFormed F Γ → MLDerivable F Γ .zero .nat
  | intro_succ {Γ : List MLType} {t : MLTerm} :
      MLDerivable F Γ t .nat → MLDerivable F Γ (.succ t) .nat
  | elim_nat {Γ : List MLType} {C : MLType} {z s n : MLTerm} :
      C.NoVarUnderLam 0 = true →
      MLTypeWellFormed F (.nat :: Γ) C → MLDerivable F Γ z (C.subst0 .zero) →
      MLDerivable F Γ s (.pi .nat (nonDepPi C ((C.shift 1 1).subst0 (.succ (.var 0))))) →
      MLDerivable F Γ n .nat → MLDerivable F Γ (.natElim z s n) (C.subst0 n)
  | intro_natPair {Γ : List MLType} {a b : MLTerm} :
      MLDerivable F Γ a .nat → MLDerivable F Γ b .nat → MLDerivable F Γ (.natPair a b) .nat
  | app_primrec {Γ : List MLType} {p : PrimrecTerm} {t : MLTerm} :
      MLDerivable F Γ t .nat → MLDerivable F Γ (.primrecApp p t) .nat
  | intro_kleeneTBool {Γ : List MLType} {e x z : MLTerm} :
      MLDerivable F Γ e .nat → MLDerivable F Γ x .nat → MLDerivable F Γ z .nat →
      MLDerivable F Γ (.kleeneTBool e x z) .nat
  | intro_pi {Γ : List MLType} {A B : MLType} {body : MLTerm} :
      MLTypeWellFormed F Γ A → MLDerivable F (A :: Γ) body B →
      MLDerivable F Γ (.lam body) (.pi A B)
  | intro_iComb {Γ : List MLType} {A : MLType} :
      MLTypeWellFormed F Γ A → MLDerivable F Γ .iComb (nonDepPi A A)
  | intro_kComb {Γ : List MLType} {A B : MLType} :
      MLTypeWellFormed F Γ A → MLTypeWellFormed F Γ B →
      MLDerivable F Γ .kComb (nonDepPi B (nonDepPi A B))
  | intro_sComb {Γ : List MLType} {A B C : MLType} :
      C.NoVarUnderLam 0 = true → MLTypeWellFormed F Γ A →
      MLTypeWellFormed F (A :: Γ) B → MLTypeWellFormed F (B :: A :: Γ) C →
      MLDerivable F Γ .sComb (sCombType A B C)
  | elim_pi {Γ : List MLType} {A B : MLType} {f a : MLTerm} :
      (a.IsAtom = true ∨ B.NoVarUnderLam 0 = true) →
      MLDerivable F Γ f (.pi A B) → MLDerivable F Γ a A →
      MLDerivable F Γ (.app f a) (B.subst0 a)
  | intro_sigma {Γ : List MLType} {A B : MLType} {a b : MLTerm} :
      (a.IsAtom = true ∨ B.NoVarUnderLam 0 = true) →
      MLTypeWellFormed F (A :: Γ) B → MLDerivable F Γ a A → MLDerivable F Γ b (B.subst0 a) →
      MLDerivable F Γ (.pair a b) (.sigma A B)
  | elim_sigma_fst {Γ : List MLType} {A B : MLType} {p : MLTerm} :
      MLDerivable F Γ p (.sigma A B) → MLDerivable F Γ (.fst p) A
  | elim_sigma_snd {Γ : List MLType} {A B : MLType} {p : MLTerm} :
      B.NoVarUnderLam 0 = true →
      MLDerivable F Γ p (.sigma A B) → MLDerivable F Γ (.snd p) (B.subst0 (.fst p))
  | intro_inl {Γ : List MLType} {A B : MLType} {a : MLTerm} :
      MLTypeWellFormed F Γ B → MLDerivable F Γ a A → MLDerivable F Γ (.inl a) (.sum A B)
  | intro_inr {Γ : List MLType} {A B : MLType} {b : MLTerm} :
      MLTypeWellFormed F Γ A → MLDerivable F Γ b B → MLDerivable F Γ (.inr b) (.sum A B)
  | elim_sum {Γ : List MLType} {A B C : MLType} {f g s : MLTerm} :
      C.NoVarUnderLam 0 = true →
      MLTypeWellFormed F (.sum A B :: Γ) C →
      MLDerivable F Γ f (.pi A ((C.shift 1 1).subst0 (.inl (.var 0)))) →
      MLDerivable F Γ g (.pi B ((C.shift 1 1).subst0 (.inr (.var 0)))) →
      MLDerivable F Γ s (.sum A B) → MLDerivable F Γ (.sumElim f g s) (C.subst0 s)
  | intro_id {Γ : List MLType} {A : MLType} {a : MLTerm} :
      MLDerivable F Γ a A → MLDerivable F Γ (.refl a) (.idType A a a)
  | elim_id {Γ : List MLType} {A C : MLType} {d a b p : MLTerm} :
      (C.NoVarUnderLam 0 = true ∧ C.NoVarUnderLam 1 = true ∧ C.NoVarUnderLam 2 = true) →
      MLTypeWellFormed F Γ A →
      MLTypeWellFormed F (.idType (A.shift 2 0) (.var 1) (.var 0) :: A.shift 1 0 :: A :: Γ) C →
      MLDerivable F Γ d (.pi A ((((C.shift 1 3).substAt 2 (.var 0)).substAt 1 (.var 0)).subst0
        (.refl (.var 0)))) →
      MLDerivable F Γ a A → MLDerivable F Γ b A → MLDerivable F Γ p (.idType A a b) →
      MLDerivable F Γ (.idElim d a b p) (((C.substAt 2 a).substAt 1 b).subst0 p)
  | form_codeEmpty {Γ : List MLType} :
      MLCtxWellFormed F Γ → MLDerivable F Γ .codeEmpty .univ
  | form_codeUnit {Γ : List MLType} :
      MLCtxWellFormed F Γ → MLDerivable F Γ .codeUnit .univ
  | form_codeNat {Γ : List MLType} :
      MLCtxWellFormed F Γ → MLDerivable F Γ .codeNat .univ
  | form_codePi {Γ : List MLType} {a f : MLTerm} :
      MLDerivable F Γ a .univ → MLDerivable F Γ f (nonDepPi (.el a) .univ) →
      MLDerivable F Γ (.codePi a f) .univ
  | form_codeSigma {Γ : List MLType} {a f : MLTerm} :
      MLDerivable F Γ a .univ → MLDerivable F Γ f (nonDepPi (.el a) .univ) →
      MLDerivable F Γ (.codeSigma a f) .univ
  | form_codeSum {Γ : List MLType} {a b : MLTerm} :
      MLDerivable F Γ a .univ → MLDerivable F Γ b .univ →
      MLDerivable F Γ (.codeSum a b) .univ
  | form_codeId {Γ : List MLType} {a x y : MLTerm} :
      MLDerivable F Γ a .univ → MLDerivable F Γ x (.el a) → MLDerivable F Γ y (.el a) →
      MLDerivable F Γ (.codeId a x y) .univ
  | form_codeW {Γ : List MLType} {a b : MLTerm} :
      F.hasSuperUniv = true → MLDerivable F Γ a .univ →
      MLDerivable F Γ b (nonDepPi (.el a) .univ) → MLDerivable F Γ (.codeW a b) .univ
  | intro_W {Γ : List MLType} {a b x f : MLTerm} :
      F.hasSuperUniv = true → MLDerivable F Γ a .univ →
      MLDerivable F Γ b (nonDepPi (.el a) .univ) → MLDerivable F Γ x (.el a) →
      MLDerivable F Γ f (nonDepPi (.el (.app b x)) (.el (.codeW a b))) →
      MLDerivable F Γ (.wSup x f) (.el (.codeW a b))
  | elim_W {Γ : List MLType} {a b h w : MLTerm} {C : MLType} :
      F.hasSuperUniv = true → C.NoVarUnderLam 0 = true →
      MLDerivable F Γ a .univ →
      MLDerivable F Γ b (nonDepPi (.el a) .univ) →
      MLTypeWellFormed F (.el (.codeW a b) :: Γ) C →
      MLDerivable F Γ h (wElimStepType a b C) →
      MLDerivable F Γ w (.el (.codeW a b)) →
      MLDerivable F Γ (.wElim h w) (C.subst0 w)
  | form_indCov {Γ : List MLType} {s i c v a : MLTerm} :
      F.hasIndCov = true → MLDerivable F Γ s .univ →
      MLDerivable F Γ i (nonDepPi (.el s) .univ) → MLDerivable F Γ c (axCovCType s i) →
      MLDerivable F Γ v (nonDepPi (.el s) .univ) → MLDerivable F Γ a (.el s) →
      MLDerivable F Γ (.codeIndCov s i c v a) .univ
  | intro_indCovRf {Γ : List MLType} {s i c v a r : MLTerm} :
      F.hasIndCov = true → MLDerivable F Γ s .univ →
      MLDerivable F Γ i (nonDepPi (.el s) .univ) → MLDerivable F Γ c (axCovCType s i) →
      MLDerivable F Γ v (nonDepPi (.el s) .univ) → MLDerivable F Γ a (.el s) →
      MLDerivable F Γ r (.el (.app v a)) →
      MLDerivable F Γ (.indCovRf a r) (.el (.codeIndCov s i c v a))
  | intro_indCovTr {Γ : List MLType} {s i c v a j r : MLTerm} :
      F.hasIndCov = true → MLDerivable F Γ s .univ →
      MLDerivable F Γ i (nonDepPi (.el s) .univ) → MLDerivable F Γ c (axCovCType s i) →
      MLDerivable F Γ v (nonDepPi (.el s) .univ) → MLDerivable F Γ a (.el s) →
      MLDerivable F Γ j (.el (.app i a)) →
      MLDerivable F Γ r (.pi (.el s)
        (nonDepPi (.el (.app (.app (.app (c.shift 1 0) (a.shift 1 0)) (j.shift 1 0)) (.var 0)))
          (.el (.codeIndCov (s.shift 1 0) (i.shift 1 0) (c.shift 1 0) (v.shift 1 0) (.var 0))))) →
      MLDerivable F Γ (.indCovTr a j r) (.el (.codeIndCov s i c v a))
  | elim_indCov {Γ : List MLType} {s i c v q₁ q₂ a p : MLTerm} {P : MLType} :
      F.hasIndCov = true → (P.NoVarUnderLam 0 = true ∧ P.NoVarUnderLam 1 = true) →
      MLDerivable F Γ s .univ →
      MLDerivable F Γ i (nonDepPi (.el s) .univ) → MLDerivable F Γ c (axCovCType s i) →
      MLDerivable F Γ v (nonDepPi (.el s) .univ) →
      MLTypeWellFormed F
        (.el (.codeIndCov (s.shift 1 0) (i.shift 1 0) (c.shift 1 0) (v.shift 1 0) (.var 0)) ::
          .el s :: Γ) P →
      MLDerivable F Γ q₁ (indCovQ1Type s v P) →
      MLDerivable F Γ q₂ (indCovQ2Type s i c v P) →
      MLDerivable F Γ a (.el s) → MLDerivable F Γ p (.el (.codeIndCov s i c v a)) →
      MLDerivable F Γ (.indCovElim q₁ q₂ a p) (P.subst2 a p)
  | form_coindPos {Γ : List MLType} {s i c v a : MLTerm} :
      F.hasCoindPos = true → MLDerivable F Γ s .univ →
      MLDerivable F Γ i (nonDepPi (.el s) .univ) → MLDerivable F Γ c (axCovCType s i) →
      MLDerivable F Γ v (nonDepPi (.el s) .univ) → MLDerivable F Γ a (.el s) →
      MLDerivable F Γ (.codeCoindPos s i c v a) .univ
  | elim_coindAx1 {Γ : List MLType} {s i c v a q : MLTerm} :
      F.hasCoindPos = true → MLDerivable F Γ s .univ →
      MLDerivable F Γ i (nonDepPi (.el s) .univ) → MLDerivable F Γ c (axCovCType s i) →
      MLDerivable F Γ v (nonDepPi (.el s) .univ) → MLDerivable F Γ a (.el s) →
      MLDerivable F Γ q (.el (.codeCoindPos s i c v a)) →
      MLDerivable F Γ (.coindAx1 a q) (.el (.app v a))
  | elim_coindAx2 {Γ : List MLType} {s i c v a j q : MLTerm} :
      F.hasCoindPos = true → MLDerivable F Γ s .univ →
      MLDerivable F Γ i (nonDepPi (.el s) .univ) → MLDerivable F Γ c (axCovCType s i) →
      MLDerivable F Γ v (nonDepPi (.el s) .univ) → MLDerivable F Γ a (.el s) →
      MLDerivable F Γ j (.el (.app i a)) → MLDerivable F Γ q (.el (.codeCoindPos s i c v a)) →
      MLDerivable F Γ (.coindAx2 a j q) (coindAx2Type s i c v a j)
  | intro_coindAx3 {Γ : List MLType} {s i c v a m q₁ q₂ : MLTerm} {P : MLType} :
      F.hasCoindPos = true → P.NoVarUnderLam 0 = true →
      MLDerivable F Γ s .univ →
      MLDerivable F Γ i (nonDepPi (.el s) .univ) → MLDerivable F Γ c (axCovCType s i) →
      MLDerivable F Γ v (nonDepPi (.el s) .univ) → MLTypeWellFormed F (.el s :: Γ) P →
      MLDerivable F Γ a (.el s) → MLDerivable F Γ m (P.subst0 a) →
      MLDerivable F Γ q₁ (.pi (.el s) (nonDepPi P (.el (.app (v.shift 1 0) (.var 0))))) →
      MLDerivable F Γ q₂ (coindQ2Type s i c P) →
      MLDerivable F Γ (.coindAx3 s i c a m q₁ q₂) (.el (.codeCoindPos s i c v a))
  | form_superUniv {Γ : List MLType} {a b : MLTerm} :
      F.hasSuperUniv = true → MLDerivable F Γ a .univ →
      MLDerivable F Γ b (nonDepPi (.el a) .univ) →
      MLDerivable F Γ (.codeSuperUniv a b) .univ
  | elim_subInj {Γ : List MLType} {a b c : MLTerm} :
      F.hasSuperUniv = true → MLDerivable F Γ a .univ →
      MLDerivable F Γ b (nonDepPi (.el a) .univ) →
      MLDerivable F Γ c (.el (.codeSuperUniv a b)) →
      MLDerivable F Γ (.subInj c) .univ
  | intro_uDom {Γ : List MLType} {a b : MLTerm} :
      F.hasSuperUniv = true → MLDerivable F Γ a .univ →
      MLDerivable F Γ b (nonDepPi (.el a) .univ) →
      MLDerivable F Γ (.uDom a) (.el (.codeSuperUniv a b))
  | intro_uBase {Γ : List MLType} {a b z : MLTerm} :
      F.hasSuperUniv = true → MLDerivable F Γ a .univ →
      MLDerivable F Γ b (nonDepPi (.el a) .univ) → MLDerivable F Γ z (.el a) →
      MLDerivable F Γ (.uBase b z) (.el (.codeSuperUniv a b))
  | intro_uEmpty {Γ : List MLType} {a b : MLTerm} :
      F.hasSuperUniv = true → MLDerivable F Γ a .univ →
      MLDerivable F Γ b (nonDepPi (.el a) .univ) →
      MLDerivable F Γ .uEmpty (.el (.codeSuperUniv a b))
  | intro_uUnit {Γ : List MLType} {a b : MLTerm} :
      F.hasSuperUniv = true → MLDerivable F Γ a .univ →
      MLDerivable F Γ b (nonDepPi (.el a) .univ) →
      MLDerivable F Γ .uUnit (.el (.codeSuperUniv a b))
  | intro_uNat {Γ : List MLType} {a b : MLTerm} :
      F.hasSuperUniv = true → MLDerivable F Γ a .univ →
      MLDerivable F Γ b (nonDepPi (.el a) .univ) →
      MLDerivable F Γ .uNat (.el (.codeSuperUniv a b))
  | intro_uPi {Γ : List MLType} {a b c g : MLTerm} :
      F.hasSuperUniv = true → MLDerivable F Γ a .univ →
      MLDerivable F Γ b (nonDepPi (.el a) .univ) →
      MLDerivable F Γ c (.el (.codeSuperUniv a b)) →
      MLDerivable F Γ g (nonDepPi (.el (.subInj c)) (.el (.codeSuperUniv a b))) →
      MLDerivable F Γ (.uPi c g) (.el (.codeSuperUniv a b))
  | intro_uSigma {Γ : List MLType} {a b c g : MLTerm} :
      F.hasSuperUniv = true → MLDerivable F Γ a .univ →
      MLDerivable F Γ b (nonDepPi (.el a) .univ) →
      MLDerivable F Γ c (.el (.codeSuperUniv a b)) →
      MLDerivable F Γ g (nonDepPi (.el (.subInj c)) (.el (.codeSuperUniv a b))) →
      MLDerivable F Γ (.uSigma c g) (.el (.codeSuperUniv a b))
  | intro_uSum {Γ : List MLType} {a b c₁ c₂ : MLTerm} :
      F.hasSuperUniv = true → MLDerivable F Γ a .univ →
      MLDerivable F Γ b (nonDepPi (.el a) .univ) →
      MLDerivable F Γ c₁ (.el (.codeSuperUniv a b)) →
      MLDerivable F Γ c₂ (.el (.codeSuperUniv a b)) →
      MLDerivable F Γ (.uSum c₁ c₂) (.el (.codeSuperUniv a b))
  | intro_uId {Γ : List MLType} {a b c x y : MLTerm} :
      F.hasSuperUniv = true → MLDerivable F Γ a .univ →
      MLDerivable F Γ b (nonDepPi (.el a) .univ) →
      MLDerivable F Γ c (.el (.codeSuperUniv a b)) →
      MLDerivable F Γ x (.el (.subInj c)) →
      MLDerivable F Γ y (.el (.subInj c)) →
      MLDerivable F Γ (.uId c x y) (.el (.codeSuperUniv a b))
  | intro_uW {Γ : List MLType} {a b c g : MLTerm} :
      F.hasSuperUniv = true → MLDerivable F Γ a .univ →
      MLDerivable F Γ b (nonDepPi (.el a) .univ) →
      MLDerivable F Γ c (.el (.codeSuperUniv a b)) →
      MLDerivable F Γ g (nonDepPi (.el (.subInj c)) (.el (.codeSuperUniv a b))) →
      MLDerivable F Γ (.uW c g) (.el (.codeSuperUniv a b))
  | intro_V {Γ : List MLType} {a f : MLTerm} :
      F.hasIterSet = true → MLDerivable F Γ a .univ →
      MLDerivable F Γ f (nonDepPi (.el a) .iterSet) →
      MLDerivable F Γ (.supV a f) .iterSet
  | elim_V {Γ : List MLType} {h v : MLTerm} {C : MLType} :
      F.hasIterSet = true → C.NoVarUnderLam 0 = true →
      MLTypeWellFormed F (.iterSet :: Γ) C →
      MLDerivable F Γ h (elimVStepType C) → MLDerivable F Γ v .iterSet →
      MLDerivable F Γ (.elimV h v) (C.subst0 v)
  | intro_ct {Γ : List MLType} {f : MLTerm} :
      F.hasCT = true → MLDerivable F Γ f (nonDepPi .nat .nat) →
      MLDerivable F Γ (.ctWitness f) (ctTypeFor f)
end

/-! ### 2. Internal Peano Axioms, $\Pi^0_1$ Theory Packaging, and Monotonicity -/

private theorem mlPi01Type_wf (F : MLFeatureFlags) (p : PrimrecTerm) :
    MLTypeWellFormed F [] (mlPi01Type p) := by
  have hctx : MLCtxWellFormed F [.nat] := .cons .nil (.nat .nil)
  have hv0 : MLDerivable F [.nat] (.var 0) .nat := .var (i := 0) (A := .nat) hctx rfl
  exact .pi (.nat .nil) (.idType (.nat hctx) (.app_primrec hv0) (.intro_zero hctx))

private theorem mlDiscStep_derivable {F : MLFeatureFlags} {Γ : List MLType}
    (hΓ : MLCtxWellFormed F Γ) :
    MLDerivable F Γ (.lam (.lam .codeUnit)) (.pi .nat (nonDepPi .univ .univ)) := by
  have hc1 := MLCtxWellFormed.cons hΓ (.nat hΓ)
  have hc2 := MLCtxWellFormed.cons hc1 (.univ hc1)
  exact .intro_pi (.nat hΓ) (.intro_pi (.univ hc1) (.form_codeUnit hc2))

private theorem mlDiscBody_derivable {F : MLFeatureFlags} {Γ : List MLType}
    (hΓ : MLCtxWellFormed F Γ) :
    MLDerivable F (.nat :: Γ) (.natElim .codeEmpty (.lam (.lam .codeUnit)) (.var 0)) .univ := by
  have hc1 := MLCtxWellFormed.cons hΓ (.nat hΓ)
  have hc2 := MLCtxWellFormed.cons hc1 (.nat hc1)
  exact .elim_nat rfl (.univ hc2) (.form_codeEmpty hc1) (mlDiscStep_derivable hc1)
    (.var (i := 0) (A := .nat) hc1 rfl)

private theorem mlDisc_derivable {F : MLFeatureFlags} {Γ : List MLType}
    (hΓ : MLCtxWellFormed F Γ) :
    MLDerivable F Γ (.lam (.natElim .codeEmpty (.lam (.lam .codeUnit)) (.var 0)))
      (nonDepPi .nat .univ) :=
  .intro_pi (.nat hΓ) (mlDiscBody_derivable hΓ)

private theorem mlPredStep_derivable {F : MLFeatureFlags} {Γ : List MLType}
    (hΓ : MLCtxWellFormed F Γ) :
    MLDerivable F Γ (.lam (.lam (.var 1))) (.pi .nat (nonDepPi .nat .nat)) := by
  have hc1 := MLCtxWellFormed.cons hΓ (.nat hΓ)
  have hc2 := MLCtxWellFormed.cons hc1 (.nat hc1)
  exact .intro_pi (.nat hΓ) (.intro_pi (.nat hc1) (.var (i := 1) (A := .nat) hc2 rfl))

private theorem mlPredBody_derivable {F : MLFeatureFlags} {Γ : List MLType}
    (hΓ : MLCtxWellFormed F Γ) :
    MLDerivable F (.nat :: Γ) (.natElim .zero (.lam (.lam (.var 1))) (.var 0)) .nat := by
  have hc1 := MLCtxWellFormed.cons hΓ (.nat hΓ)
  have hc2 := MLCtxWellFormed.cons hc1 (.nat hc1)
  exact .elim_nat rfl (.nat hc2) (.intro_zero hc1) (mlPredStep_derivable hc1)
    (.var (i := 0) (A := .nat) hc1 rfl)

private theorem mlPred_derivable {F : MLFeatureFlags} {Γ : List MLType}
    (hΓ : MLCtxWellFormed F Γ) :
    MLDerivable F Γ (.lam (.natElim .zero (.lam (.lam (.var 1))) (.var 0)))
      (nonDepPi .nat .nat) :=
  .intro_pi (.nat hΓ) (mlPredBody_derivable hΓ)

/-- Internal derivation of Peano's fourth axiom $\Pi_{n : \mathsf{N}}\;
(\mathsf{Id}(\mathsf{N}, \mathsf{succ}(n), 0) \to \mathsf{N}_0)$ via large Tarski universe
elimination. -/
theorem mlDerivable_nat_zero_ne_succ (F : MLFeatureFlags) :
    ∃ t : MLTerm, MLDerivable F [] t
      (.pi .nat (nonDepPi (.idType .nat (.succ (.var 0)) .zero) .empty)) := by
  let step : MLTerm := .lam (.lam .codeUnit)
  let disc : MLTerm := .lam (.natElim .codeEmpty step (.var 0))
  have hc1 : MLCtxWellFormed F [.nat] := .cons .nil (.nat .nil)
  have hv0_1 : MLDerivable F [.nat] (.var 0) .nat := .var (i := 0) (A := .nat) hc1 rfl
  have hid_wf : MLTypeWellFormed F [.nat] (.idType .nat (.succ (.var 0)) .zero) :=
    .idType (.nat hc1) (.intro_succ hv0_1) (.intro_zero hc1)
  let Γ₂ : List MLType := [.idType .nat (.succ (.var 0)) .zero, .nat]
  have hc2 : MLCtxWellFormed F Γ₂ := .cons hc1 hid_wf
  have hn : MLDerivable F Γ₂ (.var 1) .nat := .var (i := 1) (A := .nat) hc2 rfl
  have hz : MLDerivable F Γ₂ .zero .nat := .intro_zero hc2
  have hp : MLDerivable F Γ₂ (.var 0) (.idType .nat (.succ (.var 1)) .zero) :=
    .var (i := 0) (A := .idType .nat (.succ (.var 0)) .zero) hc2 rfl
  have hcn1 : MLCtxWellFormed F (.nat :: Γ₂) := .cons hc2 (.nat hc2)
  have hcn2 : MLCtxWellFormed F (.nat :: .nat :: Γ₂) := .cons hcn1 (.nat hcn1)
  let ΓJ : List MLType := .idType .nat (.var 1) (.var 0) :: .nat :: .nat :: Γ₂
  have hcJ : MLCtxWellFormed F ΓJ :=
    .cons hcn2 (.idType (.nat hcn2)
      (.var (i := 1) (A := .nat) hcn2 rfl) (.var (i := 0) (A := .nat) hcn2 rfl))
  let motiveJ : MLType := nonDepPi (.el (.app disc (.var 2))) (.el (.app disc (.var 1)))
  have hmotiveJ_wf : MLTypeWellFormed F ΓJ motiveJ := by
    have hv2 : MLDerivable F ΓJ (.var 2) .nat := .var (i := 2) (A := .nat) hcJ rfl
    have hdom : MLTypeWellFormed F ΓJ (.el (.app disc (.var 2))) :=
      .el (.elim_pi (Or.inl rfl) (mlDisc_derivable hcJ) hv2)
    have hc4 := MLCtxWellFormed.cons hcJ hdom
    have hv2_4 : MLDerivable F (.el (.app disc (.var 2)) :: ΓJ) (.var 2) .nat :=
      .var (i := 2) (A := .nat) hc4 rfl
    exact .pi hdom (.el (.elim_pi (Or.inl rfl) (mlDisc_derivable hc4) hv2_4))
  have hd_diag : MLDerivable F Γ₂ (.lam (.lam (.var 0)))
      (.pi .nat (nonDepPi (.el (.app disc (.var 0))) (.el (.app disc (.var 0))))) := by
    have hv0 : MLDerivable F (.nat :: Γ₂) (.var 0) .nat := .var (i := 0) (A := .nat) hcn1 rfl
    have hdom1 : MLTypeWellFormed F (.nat :: Γ₂) (.el (.app disc (.var 0))) :=
      .el (.elim_pi (Or.inl rfl) (mlDisc_derivable hcn1) hv0)
    exact .intro_pi (.nat hc2) (.intro_pi hdom1
      (.var (i := 0) (A := .el (.app disc (.var 0))) (.cons hcn1 hdom1) rfl))
  have hj : MLDerivable F Γ₂ (.idElim (.lam (.lam (.var 0))) (.succ (.var 1)) .zero (.var 0))
      (nonDepPi (.el (.app disc (.succ (.var 1)))) (.el (.app disc .zero))) :=
    .elim_id ⟨rfl, rfl, rfl⟩ (.nat hc2) hmotiveJ_wf hd_diag (.intro_succ hn) hz hp
  have hstep2 := mlDiscStep_derivable (F := F) hc2
  have hrec : MLDerivable F Γ₂ (.natElim .codeEmpty step (.var 1)) .univ :=
    .elim_nat rfl (.univ hcn1) (.form_codeEmpty hc2) hstep2 hn
  have hbeta_s : MLDefEqTerm F Γ₂ (.app disc (.succ (.var 1))) .codeUnit .univ :=
    .trans (.beta_pi (Or.inr ⟨rfl, rfl⟩) (.nat hc2) (mlDiscBody_derivable hc2) (.intro_succ hn))
      (.trans (.beta_nat_succ rfl (.univ hcn1) (.form_codeEmpty hc2) hstep2 hn)
        (.trans (.app_congr (Or.inr rfl)
          (.beta_pi (Or.inl rfl) (.nat hc2)
            (.intro_pi (.univ hcn1) (.form_codeUnit (.cons hcn1 (.univ hcn1)))) hn) (.refl hrec))
          (.beta_pi (Or.inr ⟨rfl, rfl⟩) (.univ hc2)
            (.form_codeUnit (.cons hc2 (.univ hc2))) hrec)))
  have hcU : MLCtxWellFormed F (.el (.app disc (.succ (.var 1))) :: Γ₂) :=
    .cons hc2 (.el (.elim_pi (Or.inr rfl) (mlDisc_derivable hc2) (.intro_succ hn)))
  have hbeta_0U : MLDefEqTerm F (.el (.app disc (.succ (.var 1))) :: Γ₂)
      (.app disc .zero) .codeEmpty .univ :=
    .trans
      (.beta_pi (Or.inl rfl) (.nat hcU) (mlDiscBody_derivable hcU) (.intro_zero hcU))
      (.beta_nat_zero (.univ (.cons hcU (.nat hcU))) (.form_codeEmpty hcU)
        (mlDiscStep_derivable hcU))
  have hconv_fn : MLDerivable F Γ₂
      (.idElim (.lam (.lam (.var 0))) (.succ (.var 1)) .zero (.var 0))
      (nonDepPi .unit .empty) :=
    .conv hj (.pi_congr
      (.trans (.el_congr hbeta_s) (.el_codeUnit hc2))
      (.trans (.el_congr hbeta_0U) (.el_codeEmpty hcU)))
  exact ⟨.lam (.lam (.app (.idElim (.lam (.lam (.var 0))) (.succ (.var 1)) .zero (.var 0)) .star)),
    .intro_pi (.nat .nil) (.intro_pi hid_wf
      (.elim_pi (Or.inl rfl) hconv_fn (.intro_unit hc2)))⟩

private theorem mlPred_succ {F : MLFeatureFlags} {Γ : List MLType} (hΓ : MLCtxWellFormed F Γ)
    {i : ℕ} (hi : Γ[i]? = some .nat) :
    MLDefEqTerm F Γ
      (.app (.lam (.natElim .zero (.lam (.lam (.var 1))) (.var 0))) (.succ (.var i)))
      (.var i) .nat := by
  let predStep : MLTerm := .lam (.lam (.var 1))
  have ht : MLDerivable F Γ (.var i) .nat := .var (i := i) (A := .nat) hΓ hi
  have hc1 := MLCtxWellFormed.cons hΓ (.nat hΓ)
  have hc2 := MLCtxWellFormed.cons hc1 (.nat hc1)
  have hstep := mlPredStep_derivable hΓ
  have hb1 : MLDefEqTerm F Γ (.app (.lam (.natElim .zero predStep (.var 0))) (.succ (.var i)))
      (.natElim .zero predStep (.succ (.var i))) .nat :=
    .beta_pi (Or.inr ⟨rfl, rfl⟩) (.nat hΓ) (mlPredBody_derivable hΓ) (.intro_succ ht)
  have hb2 : MLDefEqTerm F Γ (.natElim .zero predStep (.succ (.var i)))
      (.app (.app predStep (.var i)) (.natElim .zero predStep (.var i))) .nat :=
    .beta_nat_succ rfl (.nat hc1) (.intro_zero hΓ) hstep ht
  have hrec : MLDerivable F Γ (.natElim .zero predStep (.var i)) .nat :=
    .elim_nat rfl (.nat hc1) (.intro_zero hΓ) hstep ht
  have hb3 : MLDefEqTerm F Γ
      (.app (.app predStep (.var i)) (.natElim .zero predStep (.var i))) (.var i) .nat :=
    .beta_pi2 ⟨rfl, rfl, rfl, rfl, rfl⟩ (.nat hΓ) (.nat hc1)
      (.var (i := 1) (A := .nat) hc2 rfl) ht hrec
  exact .trans hb1 (.trans hb2 hb3)

/-- Internal derivation of Peano's third axiom (injectivity of successor)
$\Pi_{m, n : \mathsf{N}}\; (\mathsf{Id}(\mathsf{N}, \mathsf{succ}(m), \mathsf{succ}(n)) \to
\mathsf{Id}(\mathsf{N}, m, n))$ via primitive-recursive predecessor and identity elimination. -/
theorem mlDerivable_nat_succ_inj (F : MLFeatureFlags) :
    ∃ t : MLTerm, MLDerivable F [] t
      (.pi .nat (.pi .nat
        (nonDepPi (.idType .nat (.succ (.var 1)) (.succ (.var 0)))
          (.idType .nat (.var 1) (.var 0))))) := by
  let pred : MLTerm := .lam (.natElim .zero (.lam (.lam (.var 1))) (.var 0))
  have hc1 : MLCtxWellFormed F [.nat] := .cons .nil (.nat .nil)
  have hc2 : MLCtxWellFormed F [.nat, .nat] := .cons hc1 (.nat hc1)
  have hid_wf : MLTypeWellFormed F [.nat, .nat] (.idType .nat (.succ (.var 1)) (.succ (.var 0))) :=
    .idType (.nat hc2) (.intro_succ (.var (i := 1) (A := .nat) hc2 rfl))
      (.intro_succ (.var (i := 0) (A := .nat) hc2 rfl))
  let Γ₃ : List MLType := [.idType .nat (.succ (.var 1)) (.succ (.var 0)), .nat, .nat]
  have hc3 : MLCtxWellFormed F Γ₃ := .cons hc2 hid_wf
  have hm : MLDerivable F Γ₃ (.var 2) .nat := .var (i := 2) (A := .nat) hc3 rfl
  have hn : MLDerivable F Γ₃ (.var 1) .nat := .var (i := 1) (A := .nat) hc3 rfl
  have hp : MLDerivable F Γ₃ (.var 0) (.idType .nat (.succ (.var 2)) (.succ (.var 1))) :=
    .var (i := 0) (A := .idType .nat (.succ (.var 1)) (.succ (.var 0))) hc3 rfl
  have hcn1 : MLCtxWellFormed F (.nat :: Γ₃) := .cons hc3 (.nat hc3)
  have hcn2 : MLCtxWellFormed F (.nat :: .nat :: Γ₃) := .cons hcn1 (.nat hcn1)
  let ΓJ : List MLType := .idType .nat (.var 1) (.var 0) :: .nat :: .nat :: Γ₃
  have hcJ : MLCtxWellFormed F ΓJ :=
    .cons hcn2 (.idType (.nat hcn2)
      (.var (i := 1) (A := .nat) hcn2 rfl) (.var (i := 0) (A := .nat) hcn2 rfl))
  let motiveP : MLType := .idType .nat (.app pred (.var 2)) (.app pred (.var 1))
  have hmotiveP_wf : MLTypeWellFormed F ΓJ motiveP :=
    .idType (.nat hcJ)
      (.elim_pi (Or.inl rfl) (mlPred_derivable hcJ) (.var (i := 2) (A := .nat) hcJ rfl))
      (.elim_pi (Or.inl rfl) (mlPred_derivable hcJ) (.var (i := 1) (A := .nat) hcJ rfl))
  have hd_diag : MLDerivable F Γ₃ (.lam (.refl (.app pred (.var 0))))
      (.pi .nat (.idType .nat (.app pred (.var 0)) (.app pred (.var 0)))) :=
    .intro_pi (.nat hc3) (.intro_id
      (.elim_pi (Or.inl rfl) (mlPred_derivable hcn1) (.var (i := 0) (A := .nat) hcn1 rfl)))
  have hj : MLDerivable F Γ₃
      (.idElim (.lam (.refl (.app pred (.var 0)))) (.succ (.var 2)) (.succ (.var 1)) (.var 0))
      (.idType .nat (.app pred (.succ (.var 2))) (.app pred (.succ (.var 1)))) :=
    .elim_id ⟨rfl, rfl, rfl⟩ (.nat hc3) hmotiveP_wf hd_diag (.intro_succ hm) (.intro_succ hn) hp
  have hres : MLDerivable F Γ₃
      (.idElim (.lam (.refl (.app pred (.var 0)))) (.succ (.var 2)) (.succ (.var 1)) (.var 0))
      (.idType .nat (.var 2) (.var 1)) :=
    .conv hj (.id_congr (.refl (.nat hc3))
      (mlPred_succ hc3 (i := 2) rfl) (mlPred_succ hc3 (i := 1) rfl))
  exact ⟨.lam (.lam (.lam
      (.idElim (.lam (.refl (.app pred (.var 0)))) (.succ (.var 2)) (.succ (.var 1)) (.var 0)))),
    .intro_pi (.nat .nil) (.intro_pi (.nat hc1) (.intro_pi hid_wf hres))⟩

/-- Every `MLFeatureFlags` system packages into a `Pi01Theory` via `mlPi01Type`. -/
@[expose] def MLFeatureFlags.toPi01Theory (F : MLFeatureFlags) : Pi01Theory where
  provesPi01Set := {p | ∃ t : MLTerm, MLDerivable F [] t (mlPi01Type p)}
  provesPi01_zero := by
    have hctx1 : MLCtxWellFormed F [.nat] := .cons .nil (.nat .nil)
    have hv0 : MLDerivable F [.nat] (.var 0) .nat := .var (i := 0) (A := .nat) hctx1 rfl
    have hz : MLDerivable F [.nat] .zero .nat := .intro_zero hctx1
    have hrefl0 : MLDerivable F [.nat] (.refl .zero) (.idType .nat .zero .zero) := .intro_id hz
    have hconv0 : MLDerivable F [.nat] (.refl .zero)
        (.idType .nat (.primrecApp .zero (.var 0)) .zero) :=
      .conv hrefl0 (.id_congr (.refl (.nat hctx1)) (.symm (.beta_primrec_zero hv0)) (.refl hz))
    exact ⟨.lam (.refl .zero), .intro_pi (.nat .nil) hconv0⟩

/-- Equivalence of `F.toPi01Theory.ProvesBot` with inhabitance of `.empty`, deriving fourth Peano
($1 \neq 0$) internally by large Tarski universe elimination. -/
@[simp] theorem MLFeatureFlags.toPi01Theory_provesBot (F : MLFeatureFlags) :
    F.toPi01Theory.ProvesBot ↔ ∃ t : MLTerm, MLDerivable F [] t .empty := by
  refine ⟨?_, fun ⟨e, he⟩ ↦ ⟨.abort e, .elim_empty he (mlPi01Type_wf F .constOne)⟩⟩
  rintro ⟨h, hh⟩
  have hz : MLDerivable F [] .zero .nat := .intro_zero .nil
  have h0 : MLDerivable F [] (.app h .zero)
      (.idType .nat (.primrecApp (.comp .succ .zero) .zero) .zero) :=
    .elim_pi (Or.inl rfl) hh hz
  have heq_p : MLDefEqTerm F [] (.primrecApp (.comp .succ .zero) .zero) (.succ .zero) .nat :=
    .trans (.beta_primrec_comp hz)
      (.trans (.beta_primrec_succ (.app_primrec hz)) (.succ_congr (.beta_primrec_zero hz)))
  have h10 : MLDerivable F [] (.app h .zero) (.idType .nat (.succ .zero) .zero) :=
    .conv h0 (.id_congr (.refl (.nat .nil)) heq_p (.refl hz))
  rcases mlDerivable_nat_zero_ne_succ F with ⟨t, ht⟩
  exact ⟨.app (.app t .zero) (.app h .zero),
    .elim_pi (Or.inr rfl) (.elim_pi (Or.inl rfl) ht hz) h10⟩

/-- Unfolding of `ProvesPi01` on `MLFeatureFlags.toPi01Theory`. -/
@[simp] theorem MLFeatureFlags.toPi01Theory_provesPi01 (F : MLFeatureFlags) (p : PrimrecTerm) :
    F.toPi01Theory.ProvesPi01 p ↔ ∃ t : MLTerm, MLDerivable F [] t (mlPi01Type p) := Iff.rfl

/-- Every `MLFeatureFlags` system proves the $\Pi^0_1$ sentence
$\forall n,\; \pi_1(\langle 0, n \rangle) = 0$. -/
theorem mlProves_pi01_fst_pair_zero (F : MLFeatureFlags) :
    F.toPi01Theory.ProvesPi01 (.comp .fst (.pair .zero .id)) := by
  have hc1 : MLCtxWellFormed F [.nat] := .cons .nil (.nat .nil)
  have hv0 : MLDerivable F [.nat] (.var 0) .nat := .var (i := 0) (A := .nat) hc1 rfl
  have hz : MLDerivable F [.nat] .zero .nat := .intro_zero hc1
  have hchain : MLDefEqTerm F [.nat]
      (.primrecApp (.comp .fst (.pair .zero .id)) (.var 0)) .zero .nat :=
    .trans (.beta_primrec_comp hv0) (.trans (.primrec_congr (.beta_primrec_pair hv0))
      (.trans (.beta_nat_fst_pair (.app_primrec hv0) (.app_primrec hv0)) (.beta_primrec_zero hv0)))
  exact ⟨.lam (.refl .zero), .intro_pi (.nat .nil)
    (.conv (.intro_id hz) (.id_congr (.refl (.nat hc1)) (.symm hchain) (.refl hz)))⟩

/-- Every `MLFeatureFlags` system proves the $\Pi^0_1$ sentence
$\forall n,\; \mathrm{prec}(0, 0)(n) = 0$ by natural-number induction and pairing
$\eta$-conversion. -/
theorem mlProves_pi01_prec_zero (F : MLFeatureFlags) :
    F.toPi01Theory.ProvesPi01 (.prec .zero .zero) := by
  have hc1 : MLCtxWellFormed F [.nat] := .cons .nil (.nat .nil)
  have hc2 : MLCtxWellFormed F [.nat, .nat] := .cons hc1 (.nat hc1)
  have hv0_1 : MLDerivable F [.nat] (.var 0) .nat := .var (i := 0) (A := .nat) hc1 rfl
  have hz1 : MLDerivable F [.nat] .zero .nat := .intro_zero hc1
  let C : MLType := .idType .nat
    (.primrecApp (.prec .zero .zero) (.natPair (.primrecApp .fst (.var 1)) (.var 0))) .zero
  have hC_wf : MLTypeWellFormed F [.nat, .nat] C :=
    .idType (.nat hc2) (.app_primrec (.intro_natPair
      (.app_primrec (.var (i := 1) (A := .nat) hc2 rfl)) (.var (i := 0) (A := .nat) hc2 rfl)))
      (.intro_zero hc2)
  have hbase_eq : MLDefEqTerm F [.nat]
      (.primrecApp (.prec .zero .zero) (.natPair (.primrecApp .fst (.var 0)) .zero)) .zero .nat :=
    .trans (.beta_primrec_prec_zero (.app_primrec hv0_1)) (.beta_primrec_zero (.app_primrec hv0_1))
  have hbase : MLDerivable F [.nat] (.refl .zero) (C.subst0 .zero) :=
    .conv (.intro_id hz1) (.id_congr (.refl (.nat hc1)) (.symm hbase_eq) (.refl hz1))
  have hc3 : MLCtxWellFormed F [C, .nat, .nat] := .cons hc2 hC_wf
  have hx3 : MLDerivable F [C, .nat, .nat] (.primrecApp .fst (.var 2)) .nat :=
    .app_primrec (.var (i := 2) (A := .nat) hc3 rfl)
  have hy3 : MLDerivable F [C, .nat, .nat] (.var 1) .nat := .var (i := 1) (A := .nat) hc3 rfl
  have hstep_eq : MLDefEqTerm F [C, .nat, .nat]
      (.primrecApp (.prec .zero .zero) (.natPair (.primrecApp .fst (.var 2)) (.succ (.var 1))))
      .zero .nat :=
    .trans (.beta_primrec_prec_succ hx3 hy3) (.beta_primrec_zero
      (.intro_natPair hx3 (.intro_natPair hy3 (.app_primrec (.intro_natPair hx3 hy3)))))
  have hstep : MLDerivable F [.nat] (.lam (.lam (.refl .zero)))
      (.pi .nat (nonDepPi C ((C.shift 1 1).subst0 (.succ (.var 0))))) :=
    .intro_pi (.nat hc1) (.intro_pi hC_wf
      (.conv (.intro_id (.intro_zero hc3))
        (.id_congr (.refl (.nat hc3)) (.symm hstep_eq) (.refl (.intro_zero hc3)))))
  have hind := MLDerivable.elim_nat rfl hC_wf hbase hstep (.app_primrec (p := .snd) hv0_1)
  exact ⟨.lam (.natElim (.refl .zero) (.lam (.lam (.refl .zero))) (.primrecApp .snd (.var 0))),
    .intro_pi (.nat .nil) (.conv hind (.id_congr (.refl (.nat hc1))
      (.primrec_congr (.beta_nat_pair_eta hv0_1)) (.refl hz1)))⟩

/-- Every `MLFeatureFlags` system proves the $\Pi^0_1$ sentence
$\forall n,\; \mathrm{prec}(0, \mathrm{id})(\langle n, 0 \rangle) = 0$. -/
theorem mlProves_pi01_prec_zero_id (F : MLFeatureFlags) :
    F.toPi01Theory.ProvesPi01 (.comp (.prec .zero .id) (.pair .id .zero)) := by
  have hc1 : MLCtxWellFormed F [.nat] := .cons .nil (.nat .nil)
  have hv0 : MLDerivable F [.nat] (.var 0) .nat := .var (i := 0) (A := .nat) hc1 rfl
  have hz : MLDerivable F [.nat] .zero .nat := .intro_zero hc1
  have hchain : MLDefEqTerm F [.nat]
      (.primrecApp (.comp (.prec .zero .id) (.pair .id .zero)) (.var 0)) .zero .nat :=
    .trans (.beta_primrec_comp hv0) (.trans (.primrec_congr (.beta_primrec_pair hv0))
      (.trans (.primrec_congr (.natPair_congr (.refl (.app_primrec hv0)) (.beta_primrec_zero hv0)))
        (.trans (.beta_primrec_prec_zero (.app_primrec hv0))
          (.beta_primrec_zero (.app_primrec hv0)))))
  exact ⟨.lam (.refl .zero), .intro_pi (.nat .nil)
    (.conv (.intro_id hz) (.id_congr (.refl (.nat hc1)) (.symm hchain) (.refl hz)))⟩

/-- Every standard numeral $\overline{n}$ has type `.nat` in any well-formed context. -/
theorem mlDerivable_numeral {F : MLFeatureFlags} {Γ : List MLType}
    (hΓ : MLCtxWellFormed F Γ) : ∀ n : ℕ, MLDerivable F Γ (.numeral n) .nat
  | 0 => .intro_zero hΓ
  | n + 1 => .intro_succ (mlDerivable_numeral hΓ n)

private theorem mlDefEqTerm_natPair_unpair {F : MLFeatureFlags} {Γ : List MLType}
    (hΓ : MLCtxWellFormed F Γ) (n : ℕ) :
    MLDefEqTerm F Γ (.natPair (.numeral n.unpair.1) (.numeral n.unpair.2)) (.numeral n) .nat := by
  simpa [Nat.pair_unpair] using
    MLDefEqTerm.beta_nat_pair_numeral (F := F) n.unpair.1 n.unpair.2 hΓ

/-- Every primitive recursive expression evaluates definitionally on standard numerals. -/
theorem mlDefEqTerm_primrecApp_numeral {F : MLFeatureFlags} {Γ : List MLType}
    (hΓ : MLCtxWellFormed F Γ) : ∀ (p : PrimrecTerm) (n : ℕ),
      MLDefEqTerm F Γ (.primrecApp p (.numeral n)) (.numeral (p.eval n)) .nat
  | .zero, n => .beta_primrec_zero (mlDerivable_numeral hΓ n)
  | .succ, n => .beta_primrec_succ (mlDerivable_numeral hΓ n)
  | .id, n => .beta_primrec_id (mlDerivable_numeral hΓ n)
  | .fst, n => .trans (.primrec_congr (.symm (mlDefEqTerm_natPair_unpair hΓ n)))
      (.beta_nat_fst_pair (mlDerivable_numeral hΓ _) (mlDerivable_numeral hΓ _))
  | .snd, n => .trans (.primrec_congr (.symm (mlDefEqTerm_natPair_unpair hΓ n)))
      (.beta_nat_snd_pair (mlDerivable_numeral hΓ _) (mlDerivable_numeral hΓ _))
  | .pair f g, n =>
    .trans (.beta_primrec_pair (mlDerivable_numeral hΓ n))
      (.trans (.natPair_congr (mlDefEqTerm_primrecApp_numeral hΓ f n)
        (mlDefEqTerm_primrecApp_numeral hΓ g n))
        (.beta_nat_pair_numeral (f.eval n) (g.eval n) hΓ))
  | .comp f g, n =>
    .trans (.beta_primrec_comp (mlDerivable_numeral hΓ n))
      (.trans (.primrec_congr (mlDefEqTerm_primrecApp_numeral hΓ g n))
        (mlDefEqTerm_primrecApp_numeral hΓ f (g.eval n)))
  | .prec g h, n => by
    have hstep : ∀ y : ℕ,
        MLDefEqTerm F Γ (.primrecApp (.prec g h) (.natPair (.numeral n.unpair.1) (.numeral y)))
          (.numeral (Nat.rec (g.eval n.unpair.1)
            (fun k ih ↦ h.eval (Nat.pair n.unpair.1 (Nat.pair k ih))) y)) .nat := by
      intro y
      induction y with
      | zero =>
        exact .trans (.beta_primrec_prec_zero (mlDerivable_numeral hΓ _))
          (mlDefEqTerm_primrecApp_numeral hΓ g _)
      | succ k ih =>
        have h3 := MLDefEqTerm.trans
          (.natPair_congr (.refl (mlDerivable_numeral hΓ k)) ih)
          (.beta_nat_pair_numeral k _ hΓ)
        have h4 := MLDefEqTerm.trans
          (.natPair_congr (.refl (mlDerivable_numeral hΓ n.unpair.1)) h3)
          (.beta_nat_pair_numeral n.unpair.1 _ hΓ)
        exact .trans (.beta_primrec_prec_succ (mlDerivable_numeral hΓ _) (mlDerivable_numeral hΓ k))
          (.trans (.primrec_congr h4) (mlDefEqTerm_primrecApp_numeral hΓ h _))
    exact .trans (.primrec_congr (.symm (mlDefEqTerm_natPair_unpair hΓ n))) (hstep n.unpair.2)

/-- Kleene's $T$-predicate evaluates definitionally on standard numerals: `0` iff
`Nat.KleeneT e x z` holds, and `1` otherwise. -/
theorem mlDefEqTerm_kleeneTBool_numeral {F : MLFeatureFlags} {Γ : List MLType}
    (hΓ : MLCtxWellFormed F Γ) (e x z : ℕ) :
    MLDefEqTerm F Γ (.kleeneTBool (.numeral e) (.numeral x) (.numeral z))
      (.numeral (if Nat.KleeneT e x z then 0 else 1)) .nat := by
  have hp2 := MLDefEqTerm.trans
    (.natPair_congr (.beta_nat_pair_numeral e x hΓ) (.refl (mlDerivable_numeral hΓ z)))
    (.beta_nat_pair_numeral (Nat.pair e x) z hΓ)
  have h2 := MLDefEqTerm.trans (.primrec_congr hp2)
    (mlDefEqTerm_primrecApp_numeral hΓ kleeneTPrimrec (Nat.pair (Nat.pair e x) z))
  rw [eval_kleeneTPrimrec] at h2
  exact .trans (.beta_kleeneTBool (mlDerivable_numeral hΓ e)
    (mlDerivable_numeral hΓ x) (mlDerivable_numeral hΓ z)) h2

/-- Anti-triviality of object-level Kleene's $T$-predicate: every system $F$ refutes
$T_1(0, 0, 0)$, ruling out trivializing models that collapse `kleeneTBool` to $0$. -/
theorem mlDerivable_not_kleeneT_zero (F : MLFeatureFlags) :
    ∃ t : MLTerm, MLDerivable F [] t (nonDepPi (kleeneTType .zero .zero .zero) .empty) := by
  have heq : MLDefEqTerm F [] (.kleeneTBool .zero .zero .zero) (.succ .zero) .nat := by
    simpa [Nat.not_kleeneT_zero, MLTerm.numeral_zero, MLTerm.numeral_succ] using
      mlDefEqTerm_kleeneTBool_numeral (F := F) .nil 0 0 0
  have hwf : MLTypeWellFormed F [] (.idType .nat (.succ .zero) .zero) :=
    .idType (.nat .nil) (.intro_succ (.intro_zero .nil)) (.intro_zero .nil)
  rcases mlDerivable_nat_zero_ne_succ F with ⟨f, hf⟩
  exact ⟨.app f .zero, .conv (.elim_pi (Or.inl rfl) hf (.intro_zero .nil)) (.pi_congr
    (.id_congr (.refl (.nat .nil)) (.symm heq) (.refl (.intro_zero .nil)))
    (.refl (.empty (.cons .nil hwf))))⟩

mutual
/-- Flag monotonicity for `MLCtxWellFormed`. -/
theorem MLCtxWellFormed.mono {F₁ F₂ : MLFeatureFlags} (hF : F₁ ≤ F₂) :
    ∀ {Γ : List MLType}, MLCtxWellFormed F₁ Γ → MLCtxWellFormed F₂ Γ
  | _, .nil => .nil
  | _, .cons hΓ hA => .cons (hΓ.mono hF) (hA.mono hF)

/-- Flag monotonicity for `MLTypeWellFormed`. -/
theorem MLTypeWellFormed.mono {F₁ F₂ : MLFeatureFlags} (hF : F₁ ≤ F₂) :
    ∀ {Γ : List MLType} {A : MLType}, MLTypeWellFormed F₁ Γ A → MLTypeWellFormed F₂ Γ A
  | _, _, .empty hΓ => .empty (hΓ.mono hF)
  | _, _, .unit hΓ => .unit (hΓ.mono hF)
  | _, _, .nat hΓ => .nat (hΓ.mono hF)
  | _, _, .univ hΓ => .univ (hΓ.mono hF)
  | _, _, .iterSet hv hΓ => .iterSet (hF.2.2.2.1 hv) (hΓ.mono hF)
  | _, _, .pi hA hB => .pi (hA.mono hF) (hB.mono hF)
  | _, _, .sigma hA hB => .sigma (hA.mono hF) (hB.mono hF)
  | _, _, .sum hA hB => .sum (hA.mono hF) (hB.mono hF)
  | _, _, .idType hA ha hb => .idType (hA.mono hF) (ha.mono hF) (hb.mono hF)
  | _, _, .el hc => .el (hc.mono hF)

/-- Flag monotonicity for `MLDefEqType`. -/
theorem MLDefEqType.mono {F₁ F₂ : MLFeatureFlags} (hF : F₁ ≤ F₂) :
    ∀ {Γ : List MLType} {A B : MLType}, MLDefEqType F₁ Γ A B → MLDefEqType F₂ Γ A B
  | _, _, _, .refl hA => .refl (hA.mono hF)
  | _, _, _, .symm h => .symm (h.mono hF)
  | _, _, _, .trans h1 h2 => .trans (h1.mono hF) (h2.mono hF)
  | _, _, _, .pi_congr hA hB => .pi_congr (hA.mono hF) (hB.mono hF)
  | _, _, _, .sigma_congr hA hB => .sigma_congr (hA.mono hF) (hB.mono hF)
  | _, _, _, .sum_congr hA hB => .sum_congr (hA.mono hF) (hB.mono hF)
  | _, _, _, .id_congr hA ha hb => .id_congr (hA.mono hF) (ha.mono hF) (hb.mono hF)
  | _, _, _, .el_congr hc => .el_congr (hc.mono hF)
  | _, _, _, .el_codeEmpty hΓ => .el_codeEmpty (hΓ.mono hF)
  | _, _, _, .el_codeUnit hΓ => .el_codeUnit (hΓ.mono hF)
  | _, _, _, .el_codeNat hΓ => .el_codeNat (hΓ.mono hF)
  | _, _, _, .el_codePi ha hf => .el_codePi (ha.mono hF) (hf.mono hF)
  | _, _, _, .el_codeSigma ha hf => .el_codeSigma (ha.mono hF) (hf.mono hF)
  | _, _, _, .el_codeSum ha hb => .el_codeSum (ha.mono hF) (hb.mono hF)
  | _, _, _, .el_codeId ha hx hy => .el_codeId (ha.mono hF) (hx.mono hF) (hy.mono hF)
  | _, _, _, .el_subInj_uDom hs ha hb => .el_subInj_uDom (hF.2.2.1 hs) (ha.mono hF) (hb.mono hF)
  | _, _, _, .el_subInj_uBase hs ha hb hz =>
    .el_subInj_uBase (hF.2.2.1 hs) (ha.mono hF) (hb.mono hF) (hz.mono hF)
  | _, _, _, .el_subInj_uEmpty hs hΓ => .el_subInj_uEmpty (hF.2.2.1 hs) (hΓ.mono hF)
  | _, _, _, .el_subInj_uUnit hs hΓ => .el_subInj_uUnit (hF.2.2.1 hs) (hΓ.mono hF)
  | _, _, _, .el_subInj_uNat hs hΓ => .el_subInj_uNat (hF.2.2.1 hs) (hΓ.mono hF)
  | _, _, _, .el_subInj_uPi hs ha hb hc hg =>
    .el_subInj_uPi (hF.2.2.1 hs) (ha.mono hF) (hb.mono hF) (hc.mono hF) (hg.mono hF)
  | _, _, _, .el_subInj_uSigma hs ha hb hc hg =>
    .el_subInj_uSigma (hF.2.2.1 hs) (ha.mono hF) (hb.mono hF) (hc.mono hF) (hg.mono hF)
  | _, _, _, .el_subInj_uSum hs ha hb hc1 hc2 =>
    .el_subInj_uSum (hF.2.2.1 hs) (ha.mono hF) (hb.mono hF) (hc1.mono hF) (hc2.mono hF)
  | _, _, _, .el_subInj_uId hs ha hb hc hx hy =>
    .el_subInj_uId (hF.2.2.1 hs) (ha.mono hF) (hb.mono hF) (hc.mono hF) (hx.mono hF) (hy.mono hF)
  | _, _, _, .el_subInj_uW hs ha hb hc hg =>
    .el_subInj_uW (hF.2.2.1 hs) (ha.mono hF) (hb.mono hF) (hc.mono hF) (hg.mono hF)

/-- Flag monotonicity for `MLDefEqTerm`. -/
theorem MLDefEqTerm.mono {F₁ F₂ : MLFeatureFlags} (hF : F₁ ≤ F₂) :
    ∀ {Γ : List MLType} {t₁ t₂ : MLTerm} {A : MLType},
      MLDefEqTerm F₁ Γ t₁ t₂ A → MLDefEqTerm F₂ Γ t₁ t₂ A
  | _, _, _, _, .refl ht => .refl (ht.mono hF)
  | _, _, _, _, .symm h => .symm (h.mono hF)
  | _, _, _, _, .trans h1 h2 => .trans (h1.mono hF) (h2.mono hF)
  | _, _, _, _, .conv h hAB => .conv (h.mono hF) (hAB.mono hF)
  | _, _, _, _, .app_congr hv hf ha => .app_congr hv (hf.mono hF) (ha.mono hF)
  | _, _, _, _, .succ_congr ht => .succ_congr (ht.mono hF)
  | _, _, _, _, .natElim_congr hv hC hz hs hn =>
    .natElim_congr hv (hC.mono hF) (hz.mono hF) (hs.mono hF) (hn.mono hF)
  | _, _, _, _, .natPair_congr ha hb => .natPair_congr (ha.mono hF) (hb.mono hF)
  | _, _, _, _, .pair_congr hv hB ha hb => .pair_congr hv (hB.mono hF) (ha.mono hF) (hb.mono hF)
  | _, _, _, _, .fst_congr hp => .fst_congr (hp.mono hF)
  | _, _, _, _, .snd_congr hv hp => .snd_congr hv (hp.mono hF)
  | _, _, _, _, .inl_congr hB ha => .inl_congr (hB.mono hF) (ha.mono hF)
  | _, _, _, _, .inr_congr hA hb => .inr_congr (hA.mono hF) (hb.mono hF)
  | _, _, _, _, .codePi_congr ha hf => .codePi_congr (ha.mono hF) (hf.mono hF)
  | _, _, _, _, .codeSigma_congr ha hf => .codeSigma_congr (ha.mono hF) (hf.mono hF)
  | _, _, _, _, .codeSum_congr ha hb => .codeSum_congr (ha.mono hF) (hb.mono hF)
  | _, _, _, _, .codeId_congr ha hx hy => .codeId_congr (ha.mono hF) (hx.mono hF) (hy.mono hF)
  | _, _, _, _, .codeW_congr hs ha hb => .codeW_congr (hF.2.2.1 hs) (ha.mono hF) (hb.mono hF)
  | _, _, _, _, .codeSuperUniv_congr hs ha hb =>
    .codeSuperUniv_congr (hF.2.2.1 hs) (ha.mono hF) (hb.mono hF)
  | _, _, _, _, .subInj_congr hs ha hb hc =>
    .subInj_congr (hF.2.2.1 hs) (ha.mono hF) (hb.mono hF) (hc.mono hF)
  | _, _, _, _, .uDom_congr hs ha hb => .uDom_congr (hF.2.2.1 hs) (ha.mono hF) (hb.mono hF)
  | _, _, _, _, .uBase_congr hs ha hb hz =>
    .uBase_congr (hF.2.2.1 hs) (ha.mono hF) (hb.mono hF) (hz.mono hF)
  | _, _, _, _, .uPi_congr hs ha hb hc hg =>
    .uPi_congr (hF.2.2.1 hs) (ha.mono hF) (hb.mono hF) (hc.mono hF) (hg.mono hF)
  | _, _, _, _, .uSigma_congr hs ha hb hc hg =>
    .uSigma_congr (hF.2.2.1 hs) (ha.mono hF) (hb.mono hF) (hc.mono hF) (hg.mono hF)
  | _, _, _, _, .uSum_congr hs ha hb hc hd =>
    .uSum_congr (hF.2.2.1 hs) (ha.mono hF) (hb.mono hF) (hc.mono hF) (hd.mono hF)
  | _, _, _, _, .uId_congr hs ha hb hc hx hy =>
    .uId_congr (hF.2.2.1 hs) (ha.mono hF) (hb.mono hF) (hc.mono hF) (hx.mono hF) (hy.mono hF)
  | _, _, _, _, .uW_congr hs ha hb hc hg =>
    .uW_congr (hF.2.2.1 hs) (ha.mono hF) (hb.mono hF) (hc.mono hF) (hg.mono hF)
  | _, _, _, _, .beta_pi hv hA hb ha => .beta_pi hv (hA.mono hF) (hb.mono hF) (ha.mono hF)
  | _, _, _, _, .beta_pi2 hv hA hB hb ha1 ha2 =>
    .beta_pi2 hv (hA.mono hF) (hB.mono hF) (hb.mono hF) (ha1.mono hF) (ha2.mono hF)
  | _, _, _, _, .beta_pi3 hv hA hB hC hb ha1 ha2 ha3 =>
    .beta_pi3 hv (hA.mono hF) (hB.mono hF) (hC.mono hF) (hb.mono hF)
      (ha1.mono hF) (ha2.mono hF) (ha3.mono hF)
  | _, _, _, _, .beta_iComb hA ha => .beta_iComb (hA.mono hF) (ha.mono hF)
  | _, _, _, _, .beta_kComb hA hb ha => .beta_kComb (hA.mono hF) (hb.mono hF) (ha.mono hF)
  | _, _, _, _, .beta_sComb hv hA hB hC hf hg ha =>
    .beta_sComb hv (hA.mono hF) (hB.mono hF) (hC.mono hF) (hf.mono hF) (hg.mono hF) (ha.mono hF)
  | _, _, _, _, .beta_unit hC hc => .beta_unit (hC.mono hF) (hc.mono hF)
  | _, _, _, _, .beta_nat_zero hC hz hs => .beta_nat_zero (hC.mono hF) (hz.mono hF) (hs.mono hF)
  | _, _, _, _, .beta_nat_succ hv hC hz hs hn =>
    .beta_nat_succ hv (hC.mono hF) (hz.mono hF) (hs.mono hF) (hn.mono hF)
  | _, _, _, _, .beta_nat_fst_pair ha hb => .beta_nat_fst_pair (ha.mono hF) (hb.mono hF)
  | _, _, _, _, .beta_nat_snd_pair ha hb => .beta_nat_snd_pair (ha.mono hF) (hb.mono hF)
  | _, _, _, _, .beta_nat_pair_eta ht => .beta_nat_pair_eta (ht.mono hF)
  | _, _, _, _, .beta_nat_pair_numeral m n hΓ => .beta_nat_pair_numeral m n (hΓ.mono hF)
  | _, _, _, _, .beta_nat_pair_szudzik ha hb => .beta_nat_pair_szudzik (ha.mono hF) (hb.mono hF)
  | _, _, _, _, .beta_primrec_zero ht => .beta_primrec_zero (ht.mono hF)
  | _, _, _, _, .beta_primrec_succ ht => .beta_primrec_succ (ht.mono hF)
  | _, _, _, _, .beta_primrec_id ht => .beta_primrec_id (ht.mono hF)
  | _, _, _, _, .beta_primrec_pair ht => .beta_primrec_pair (ht.mono hF)
  | _, _, _, _, .beta_primrec_comp ht => .beta_primrec_comp (ht.mono hF)
  | _, _, _, _, .beta_primrec_prec_zero hx => .beta_primrec_prec_zero (hx.mono hF)
  | _, _, _, _, .beta_primrec_prec_succ hx hy => .beta_primrec_prec_succ (hx.mono hF) (hy.mono hF)
  | _, _, _, _, .primrec_congr ht => .primrec_congr (ht.mono hF)
  | _, _, _, _, .beta_kleeneTBool he hx hz =>
    .beta_kleeneTBool (he.mono hF) (hx.mono hF) (hz.mono hF)
  | _, _, _, _, .kleeneTBool_congr he hx hz =>
    .kleeneTBool_congr (he.mono hF) (hx.mono hF) (hz.mono hF)
  | _, _, _, _, .beta_sigma_fst hB ha hb => .beta_sigma_fst (hB.mono hF) (ha.mono hF) (hb.mono hF)
  | _, _, _, _, .beta_sigma_snd hv hB ha hb =>
    .beta_sigma_snd hv (hB.mono hF) (ha.mono hF) (hb.mono hF)
  | _, _, _, _, .beta_sum_inl hv hC hf hg ha =>
    .beta_sum_inl hv (hC.mono hF) (hf.mono hF) (hg.mono hF) (ha.mono hF)
  | _, _, _, _, .beta_sum_inr hv hC hf hg hb =>
    .beta_sum_inr hv (hC.mono hF) (hf.mono hF) (hg.mono hF) (hb.mono hF)
  | _, _, _, _, .beta_id hv hA hC hd ha =>
    .beta_id hv (hA.mono hF) (hC.mono hF) (hd.mono hF) (ha.mono hF)
  | _, _, _, _, .beta_W hs hv ha hb hC hh hx hf =>
    .beta_W (hF.2.2.1 hs) hv (ha.mono hF) (hb.mono hF) (hC.mono hF)
      (hh.mono hF) (hx.mono hF) (hf.mono hF)
  | _, _, _, _, .beta_V hv hnv hC hh ha hf =>
    .beta_V (hF.2.2.2.1 hv) hnv (hC.mono hF) (hh.mono hF) (ha.mono hF) (hf.mono hF)
  | _, _, _, _, .beta_indCovRf hi hvP hs hi' hc hv hP hq1 hq2 ha hr =>
    .beta_indCovRf (hF.1 hi) hvP (hs.mono hF) (hi'.mono hF) (hc.mono hF) (hv.mono hF)
      (hP.mono hF) (hq1.mono hF) (hq2.mono hF) (ha.mono hF) (hr.mono hF)
  | _, _, _, _, .beta_indCovTr hi hvP hs hi' hc hv hP hq1 hq2 ha hj hk =>
    .beta_indCovTr (hF.1 hi) hvP (hs.mono hF) (hi'.mono hF) (hc.mono hF) (hv.mono hF)
      (hP.mono hF) (hq1.mono hF) (hq2.mono hF) (ha.mono hF) (hj.mono hF) (hk.mono hF)
  | _, _, _, _, .beta_indCovChild hi hvP hs hi' hc hv hP hq1 hq2 ha hj hk hz hu =>
    .beta_indCovChild (hF.1 hi) hvP (hs.mono hF) (hi'.mono hF) (hc.mono hF) (hv.mono hF)
      (hP.mono hF) (hq1.mono hF) (hq2.mono hF) (ha.mono hF) (hj.mono hF) (hk.mono hF)
      (hz.mono hF) (hu.mono hF)

/-- Flag monotonicity for `MLDerivable`. -/
theorem MLDerivable.mono {F₁ F₂ : MLFeatureFlags} (hF : F₁ ≤ F₂) :
    ∀ {Γ : List MLType} {t : MLTerm} {A : MLType},
      MLDerivable F₁ Γ t A → MLDerivable F₂ Γ t A
  | _, _, _, .var hΓ hi => .var (hΓ.mono hF) hi
  | _, _, _, .conv ht hAB => .conv (ht.mono hF) (hAB.mono hF)
  | _, _, _, .elim_empty he hC => .elim_empty (he.mono hF) (hC.mono hF)
  | _, _, _, .intro_unit hΓ => .intro_unit (hΓ.mono hF)
  | _, _, _, .elim_unit hv hC hc hu => .elim_unit hv (hC.mono hF) (hc.mono hF) (hu.mono hF)
  | _, _, _, .intro_zero hΓ => .intro_zero (hΓ.mono hF)
  | _, _, _, .intro_succ ht => .intro_succ (ht.mono hF)
  | _, _, _, .elim_nat hv hC hz hs hn =>
    .elim_nat hv (hC.mono hF) (hz.mono hF) (hs.mono hF) (hn.mono hF)
  | _, _, _, .intro_natPair ha hb => .intro_natPair (ha.mono hF) (hb.mono hF)
  | _, _, _, .app_primrec ht => .app_primrec (ht.mono hF)
  | _, _, _, .intro_kleeneTBool he hx hz =>
    .intro_kleeneTBool (he.mono hF) (hx.mono hF) (hz.mono hF)
  | _, _, _, .intro_pi hA hb => .intro_pi (hA.mono hF) (hb.mono hF)
  | _, _, _, .intro_iComb hA => .intro_iComb (hA.mono hF)
  | _, _, _, .intro_kComb hA hB => .intro_kComb (hA.mono hF) (hB.mono hF)
  | _, _, _, .intro_sComb hv hA hB hC =>
    .intro_sComb hv (hA.mono hF) (hB.mono hF) (hC.mono hF)
  | _, _, _, .elim_pi hv hf ha => .elim_pi hv (hf.mono hF) (ha.mono hF)
  | _, _, _, .intro_sigma hv hB ha hb => .intro_sigma hv (hB.mono hF) (ha.mono hF) (hb.mono hF)
  | _, _, _, .elim_sigma_fst hp => .elim_sigma_fst (hp.mono hF)
  | _, _, _, .elim_sigma_snd hv hp => .elim_sigma_snd hv (hp.mono hF)
  | _, _, _, .intro_inl hB ha => .intro_inl (hB.mono hF) (ha.mono hF)
  | _, _, _, .intro_inr hA hb => .intro_inr (hA.mono hF) (hb.mono hF)
  | _, _, _, .elim_sum hv hC hf hg hs =>
    .elim_sum hv (hC.mono hF) (hf.mono hF) (hg.mono hF) (hs.mono hF)
  | _, _, _, .intro_id ha => .intro_id (ha.mono hF)
  | _, _, _, .elim_id hv hA hC hd ha hb hp =>
    .elim_id hv (hA.mono hF) (hC.mono hF) (hd.mono hF) (ha.mono hF) (hb.mono hF) (hp.mono hF)
  | _, _, _, .form_codeEmpty hΓ => .form_codeEmpty (hΓ.mono hF)
  | _, _, _, .form_codeUnit hΓ => .form_codeUnit (hΓ.mono hF)
  | _, _, _, .form_codeNat hΓ => .form_codeNat (hΓ.mono hF)
  | _, _, _, .form_codePi ha hf => .form_codePi (ha.mono hF) (hf.mono hF)
  | _, _, _, .form_codeSigma ha hf => .form_codeSigma (ha.mono hF) (hf.mono hF)
  | _, _, _, .form_codeSum ha hb => .form_codeSum (ha.mono hF) (hb.mono hF)
  | _, _, _, .form_codeId ha hx hy => .form_codeId (ha.mono hF) (hx.mono hF) (hy.mono hF)
  | _, _, _, .form_codeW hs ha hb => .form_codeW (hF.2.2.1 hs) (ha.mono hF) (hb.mono hF)
  | _, _, _, .intro_W hs ha hb hx hf =>
    .intro_W (hF.2.2.1 hs) (ha.mono hF) (hb.mono hF) (hx.mono hF) (hf.mono hF)
  | _, _, _, .elim_W hs hv ha hb hC hh hw =>
    .elim_W (hF.2.2.1 hs) hv (ha.mono hF) (hb.mono hF) (hC.mono hF) (hh.mono hF) (hw.mono hF)
  | _, _, _, .form_indCov hi hs hi' hc hv ha =>
    .form_indCov (hF.1 hi) (hs.mono hF) (hi'.mono hF) (hc.mono hF) (hv.mono hF) (ha.mono hF)
  | _, _, _, .intro_indCovRf hi hs hi' hc hv ha hr =>
    .intro_indCovRf (hF.1 hi) (hs.mono hF) (hi'.mono hF) (hc.mono hF) (hv.mono hF)
      (ha.mono hF) (hr.mono hF)
  | _, _, _, .intro_indCovTr hi hs hi' hc hv ha hj hr =>
    .intro_indCovTr (hF.1 hi) (hs.mono hF) (hi'.mono hF) (hc.mono hF) (hv.mono hF)
      (ha.mono hF) (hj.mono hF) (hr.mono hF)
  | _, _, _, .elim_indCov hi hvP hs hi' hc hv hP hq1 hq2 ha hp =>
    .elim_indCov (hF.1 hi) hvP (hs.mono hF) (hi'.mono hF) (hc.mono hF) (hv.mono hF)
      (hP.mono hF) (hq1.mono hF) (hq2.mono hF) (ha.mono hF) (hp.mono hF)
  | _, _, _, .form_coindPos hc0 hs hi' hc hv ha =>
    .form_coindPos (hF.2.1 hc0) (hs.mono hF) (hi'.mono hF) (hc.mono hF) (hv.mono hF) (ha.mono hF)
  | _, _, _, .elim_coindAx1 hc0 hs hi' hc hv ha hq =>
    .elim_coindAx1 (hF.2.1 hc0) (hs.mono hF) (hi'.mono hF) (hc.mono hF) (hv.mono hF)
      (ha.mono hF) (hq.mono hF)
  | _, _, _, .elim_coindAx2 hc0 hs hi' hc hv ha hj hq =>
    .elim_coindAx2 (hF.2.1 hc0) (hs.mono hF) (hi'.mono hF) (hc.mono hF) (hv.mono hF)
      (ha.mono hF) (hj.mono hF) (hq.mono hF)
  | _, _, _, .intro_coindAx3 hc0 hvP hs hi' hc hv hP ha hm hq1 hq2 =>
    .intro_coindAx3 (hF.2.1 hc0) hvP (hs.mono hF) (hi'.mono hF) (hc.mono hF) (hv.mono hF)
      (hP.mono hF) (ha.mono hF) (hm.mono hF) (hq1.mono hF) (hq2.mono hF)
  | _, _, _, .form_superUniv hs ha hb => .form_superUniv (hF.2.2.1 hs) (ha.mono hF) (hb.mono hF)
  | _, _, _, .elim_subInj hs ha hb hc =>
    .elim_subInj (hF.2.2.1 hs) (ha.mono hF) (hb.mono hF) (hc.mono hF)
  | _, _, _, .intro_uDom hs ha hb => .intro_uDom (hF.2.2.1 hs) (ha.mono hF) (hb.mono hF)
  | _, _, _, .intro_uBase hs ha hb hz =>
    .intro_uBase (hF.2.2.1 hs) (ha.mono hF) (hb.mono hF) (hz.mono hF)
  | _, _, _, .intro_uEmpty hs ha hb => .intro_uEmpty (hF.2.2.1 hs) (ha.mono hF) (hb.mono hF)
  | _, _, _, .intro_uUnit hs ha hb => .intro_uUnit (hF.2.2.1 hs) (ha.mono hF) (hb.mono hF)
  | _, _, _, .intro_uNat hs ha hb => .intro_uNat (hF.2.2.1 hs) (ha.mono hF) (hb.mono hF)
  | _, _, _, .intro_uPi hs ha hb hc hg =>
    .intro_uPi (hF.2.2.1 hs) (ha.mono hF) (hb.mono hF) (hc.mono hF) (hg.mono hF)
  | _, _, _, .intro_uSigma hs ha hb hc hg =>
    .intro_uSigma (hF.2.2.1 hs) (ha.mono hF) (hb.mono hF) (hc.mono hF) (hg.mono hF)
  | _, _, _, .intro_uSum hs ha hb hc1 hc2 =>
    .intro_uSum (hF.2.2.1 hs) (ha.mono hF) (hb.mono hF) (hc1.mono hF) (hc2.mono hF)
  | _, _, _, .intro_uId hs ha hb hc hx hy =>
    .intro_uId (hF.2.2.1 hs) (ha.mono hF) (hb.mono hF) (hc.mono hF) (hx.mono hF) (hy.mono hF)
  | _, _, _, .intro_uW hs ha hb hc hg =>
    .intro_uW (hF.2.2.1 hs) (ha.mono hF) (hb.mono hF) (hc.mono hF) (hg.mono hF)
  | _, _, _, .intro_V hv ha hf => .intro_V (hF.2.2.2.1 hv) (ha.mono hF) (hf.mono hF)
  | _, _, _, .elim_V hv hvC hC hh hw =>
    .elim_V (hF.2.2.2.1 hv) hvC (hC.mono hF) (hh.mono hF) (hw.mono hF)
  | _, _, _, .intro_ct hct hf => .intro_ct (hF.2.2.2.2 hct) (hf.mono hF)
end

/-- Flag inclusion $F_1 \le F_2$ implies syntactic $\Pi^0_1$ reducibility. -/
theorem pi01Reducible_of_le {F₁ F₂ : MLFeatureFlags} (hF : F₁ ≤ F₂) :
    Pi01Reducible F₁.toPi01Theory F₂.toPi01Theory :=
  fun _ ⟨t, ht⟩ ↦ ⟨t, ht.mono hF⟩

/-- Syntactic $\Pi^0_1$ reducibility $\mathbf{MLtt}_0 \le_{\Pi^0_1}
\mathbf{MLtt}_{\mathrm{ind}}$. -/
theorem mltt0_pi01Reducible_mlttInd :
    Pi01Reducible MLFeatureFlags.mltt0.toPi01Theory MLFeatureFlags.mlttInd.toPi01Theory :=
  pi01Reducible_of_le
    ⟨fun h ↦ absurd h Bool.false_ne_true, fun h ↦ absurd h Bool.false_ne_true,
      fun h ↦ absurd h Bool.false_ne_true, fun h ↦ absurd h Bool.false_ne_true,
      fun h ↦ absurd h Bool.false_ne_true⟩

/-- Syntactic $\Pi^0_1$ reducibility $\mathbf{MLtt}_{\mathrm{ind}} \le_{\Pi^0_1}
\mathbf{MLtt}_{\mathrm{cind}}$. -/
theorem mlttInd_pi01Reducible_mlttCind :
    Pi01Reducible MLFeatureFlags.mlttInd.toPi01Theory MLFeatureFlags.mlttCind.toPi01Theory :=
  pi01Reducible_of_le ⟨by decide, by decide, by decide, by decide, by decide⟩
/-- Syntactic $\Pi^0_1$ reducibility $\mathbf{MLtt}_{\mathrm{cind}} \le_{\Pi^0_1}
\mathbf{MLtt}_{\mathrm{cind}} + \mathbf{CT}$. -/
theorem mlttCind_pi01Reducible_mlttCindCt :
    Pi01Reducible MLFeatureFlags.mlttCind.toPi01Theory MLFeatureFlags.mlttCindCt.toPi01Theory :=
  pi01Reducible_of_le ⟨by decide, by decide, by decide, by decide, by decide⟩
/-- Syntactic $\Pi^0_1$ reducibility $\mathbf{MLtt}_{\mathrm{ind}} \le_{\Pi^0_1}
\mathbf{MLS}_{\mathrm{ind}}$. -/
theorem mlttInd_pi01Reducible_mlsInd :
    Pi01Reducible MLFeatureFlags.mlttInd.toPi01Theory MLFeatureFlags.mlsInd.toPi01Theory :=
  pi01Reducible_of_le ⟨by decide, by decide, by decide, by decide, by decide⟩
/-- Syntactic $\Pi^0_1$ reducibility $\mathbf{MLS}_{\mathrm{ind}} \le_{\Pi^0_1}
\mathbf{MLS}_{\mathrm{ind}} + \mathbf{CT}$. -/
theorem mlsInd_pi01Reducible_mlsIndCt :
    Pi01Reducible MLFeatureFlags.mlsInd.toPi01Theory MLFeatureFlags.mlsIndCt.toPi01Theory :=
  pi01Reducible_of_le ⟨by decide, by decide, by decide, by decide, by decide⟩
/-- Syntactic $\Pi^0_1$ reducibility $\mathbf{MLS}_{\mathrm{ind}} + \mathbf{CT} \le_{\Pi^0_1}
\mathrm{superIndVCt}$. -/
theorem mlsIndCt_pi01Reducible_superIndVCt :
    Pi01Reducible MLFeatureFlags.mlsIndCt.toPi01Theory MLFeatureFlags.superIndVCt.toPi01Theory :=
  pi01Reducible_of_le ⟨by decide, by decide, by decide, by decide, by decide⟩
/-- Syntactic $\Pi^0_1$ reducibility $\mathbf{MLS} \le_{\Pi^0_1} \mathbf{MLS}^*$. -/
theorem mls_pi01Reducible_mlsStar :
    Pi01Reducible MLFeatureFlags.mls.toPi01Theory MLFeatureFlags.mlsStar.toPi01Theory :=
  pi01Reducible_of_le ⟨by decide, by decide, by decide, by decide, by decide⟩
/-- Syntactic $\Pi^0_1$ reducibility $\mathbf{MLS}^* \le_{\Pi^0_1} \mathbf{MLS}^* + \mathbf{CT}$. -/
theorem mlsStar_pi01Reducible_mlsStarCt :
    Pi01Reducible MLFeatureFlags.mlsStar.toPi01Theory MLFeatureFlags.mlsStarCt.toPi01Theory :=
  pi01Reducible_of_le ⟨by decide, by decide, by decide, by decide, by decide⟩
/-- Syntactic $\Pi^0_1$ reducibility $\mathbf{MLS}^* + \mathbf{CT} \le_{\Pi^0_1}
\mathrm{superIndVCt}$. -/
theorem mlsStarCt_pi01Reducible_superIndVCt :
    Pi01Reducible MLFeatureFlags.mlsStarCt.toPi01Theory MLFeatureFlags.superIndVCt.toPi01Theory :=
  pi01Reducible_of_le ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Feature-gate separation witness: `MLType.iterSet` is not well-formed in `MLFeatureFlags.mls`
(`hasIterSet = false`). -/
theorem not_iterSetWellFormed_mls : ¬ MLTypeWellFormed .mls [] .iterSet := by
  intro h
  cases h with
  | iterSet hv _ => exact Bool.false_ne_true hv

end PaperLib.ConstructiveStrength
