module

public import PaperLib.SetTheory.Descriptive.EffectiveDescriptive.FiberPointclass
public import PaperLib.Computability.InfiniteTime.CoanalyticSemiDecidable
public import PaperLib.Computability.InfiniteTime.ComputableClosure
public import PaperLib.Computability.InfiniteTime.DovetailingEval

/-!
# Moschovakis $\Sigma$-Pointclass Structure and $\Pi^1_1$-Recursive Characterization for ITTMs

This module unites the $3$-tape ITTM closure infrastructure (`PartialFunction`, `Composition`,
`ComputableClosure`, `DovetailingEval`, `CoanalyticSemiDecidable`) with Moschovakis's
$\Sigma$-pointclass framework (`PaperLib.SetTheory.Descriptive.EffectiveDescriptive.Pointclass` and
`FiberPointclass`) to establish unconditionally:

1. **Relational composition and $\Sigma$-pointclass structure**: the ITTM-semi-decidable sets and
   relations $(\{A \subseteq \mathbb{N} \mid \mathrm{IsITTMSemiDecidableNat}\, A\},
   \{R \subseteq \mathbb{N} \times \mathbb{N} \mid \mathrm{IsITTMSemiDecidableRel}\, R\})$ are
   closed under relational composition (`IsITTMSemiDecidableRel.comp`,
   `IsITTMSemiDecidableRel.comp_computable`) and satisfy all eleven axioms of
   `PaperLib.Descriptive.IsSigmaPointclass` (`isSigmaPointclass_ittmSemiDecidable`).
2. **Exact graph and $sD$-recursive characterization of `IsITTMComputableUnary`**: a total function
   $g : \mathbb{N} \to \mathbb{N}$ is $3$-tape ITTM-computable on unary tapes if and only if its
   graph is ITTM-semi-decidable (`isITTMComputableUnary_iff_graph_mem_isITTMSemiDecidableRel`), if
   and only if $g$ is $\Gamma$-recursive with respect to the ITTM-semi-decidable $\Sigma$-pointclass
   (`isGammaRecursive_ittmSemiDecidable_iff_isITTMComputableUnary`).
3. **Every $\Pi^1_1$-recursive function is $sD$-recursive and ITTM-computable**: combining
   Hamkins–Lewis's inclusion $\Pi^1_1 \subseteq sD$ (`CoanalyticSemiDecidable`) with pointclass
   monotonicity of `PaperLib.Descriptive.IsGammaRecursive` shows every lightface $\Pi^1_1$
   total
   function $g : \mathbb{N} \to \mathbb{N}$ is $sD$-recursive
   (`isGammaRecursive_ittmSemiDecidable_of_lightfacePi11`) and $3$-tape ITTM-computable on unary
   tapes (`isITTMComputableUnary_of_isGammaRecursive_lightfacePi11`).
4. **Non-vacuity witnesses**: Radó's Busy Beaver function `finitaryBusyBeaverSigma` is
   $sD$-recursive (`isGammaRecursive_ittmSemiDecidable_finitaryBusyBeaverSigma`), while by
   diagonalization there exists a total function $g : \mathbb{N} \to \mathbb{N}$ that is not
   $sD$-recursive (`exists_not_isGammaRecursive_ittmSemiDecidable`).

## Main declarations

- `IsITTMSemiDecidableRel.comp`, `IsITTMSemiDecidableRel.comp_computable`: closure of
  `IsITTMSemiDecidableRel` under existential relational composition with an arbitrary
  ITTM-semi-decidable relation (and in particular with any computable binary relation).
- `isSigmaPointclass_ittmSemiDecidable`: the pair of ITTM-semi-decidable subsets of $\mathbb{N}$
  and binary relations on $\mathbb{N} \times \mathbb{N}$ forms a Moschovakis $\Sigma$-pointclass
  (`PaperLib.Descriptive.IsSigmaPointclass`).
- `isITTMSemiDecidableRel_graph_of_isITTMComputableUnary`,
  `isITTMComputableUnary_iff_graph_mem_isITTMSemiDecidableRel`: exact equivalence between
  `IsITTMComputableUnary g` and `IsITTMSemiDecidableRel (Function.graph g)`.
- `isITTMComputableUnary_of_isGammaRecursive_ittmSemiDecidable`,
  `isGammaRecursive_ittmSemiDecidable_iff_isITTMComputableUnary`: exact equivalence between
  $sD$-recursiveness (`PaperLib.Descriptive.IsGammaRecursive`) and `IsITTMComputableUnary`.
- `isGammaRecursive_ittmSemiDecidable_of_lightfacePi11`,
  `isITTMComputableUnary_of_isGammaRecursive_lightfacePi11`: unconditional inclusion of lightface
  $\Pi^1_1$-recursive functions in $sD$-recursive and $3$-tape ITTM-computable unary functions.
- `isGammaRecursive_ittmSemiDecidable_finitaryBusyBeaverSigma`,
  `exists_not_isGammaRecursive_ittmSemiDecidable`: positive and negative non-vacuity witnesses for
  $sD$-recursiveness.
-/

@[expose] public section

section SigmaPointclass

/-- Closure of `IsITTMSemiDecidableRel` under existential relational composition with any
ITTM-semi-decidable binary relation `S : Set (ℕ × ℕ)`. -/
theorem IsITTMSemiDecidableRel.comp {R S : Set (ℕ × ℕ)} (hR : IsITTMSemiDecidableRel R)
    (hS : IsITTMSemiDecidableRel S) :
    IsITTMSemiDecidableRel {p : ℕ × ℕ | ∃ m : ℕ, (p.1, m) ∈ R ∧ (m, p.2) ∈ S} := by
  have hQ₁ : IsITTMSemiDecidableRel {q : ℕ × ℕ | ((Nat.unpair q.1).1, q.2) ∈ R} :=
    hR.preimage_of_computable
      ((Computable.fst.comp (Computable.unpair.comp Computable.fst)).pair Computable.snd)
  have hQ₂ : IsITTMSemiDecidableRel {q : ℕ × ℕ | (q.2, (Nat.unpair q.1).2) ∈ S} :=
    hS.preimage_of_computable
      (Computable.snd.pair (Computable.snd.comp (Computable.unpair.comp Computable.fst)))
  simpa only [isITTMSemiDecidableRel_iff, Set.mem_inter_iff, Set.mem_ofPred_eq] using
    (hQ₁.inter hQ₂).exists_nat

/-- Closure of `IsITTMSemiDecidableRel` under existential relational composition with any classical
computable binary relation `E : Set (ℕ × ℕ)`
(Axiom 11 of `PaperLib.Descriptive.IsSigmaPointclass`). -/
theorem IsITTMSemiDecidableRel.comp_computable {R E : Set (ℕ × ℕ)} (hR : IsITTMSemiDecidableRel R)
    (hE : ComputablePred (· ∈ E)) :
    IsITTMSemiDecidableRel {p : ℕ × ℕ | ∃ m : ℕ, (p.1, m) ∈ R ∧ (m, p.2) ∈ E} :=
  hR.comp (isITTMSemiDecidableRel_of_computablePred hE)

/-- The ITTM-semi-decidable subsets of $\mathbb{N}$ and binary relations on
$\mathbb{N} \times \mathbb{N}$ form a Moschovakis $\Sigma$-pointclass
(`PaperLib.Descriptive.IsSigmaPointclass`). -/
theorem isSigmaPointclass_ittmSemiDecidable :
    PaperLib.Descriptive.IsSigmaPointclass
      {A : Set ℕ | IsITTMSemiDecidableNat A}
      {R : Set (ℕ × ℕ) | IsITTMSemiDecidableRel R} :=
  PaperLib.Descriptive.isSigmaPointclass_iff.mpr
    ⟨isITTMSemiDecidableNat_empty,
      isITTMSemiDecidableNat_univ,
      isITTMSemiDecidableRel_computable_snd,
      fun _ hR k ↦ hR.slice k,
      fun _ hA ↦ hA.fst_preimage,
      fun _ hA _ hB ↦ hA.inter hB,
      fun _ hA _ hB ↦ hA.union hB,
      fun _ hR _ hS ↦ hR.inter hS,
      fun _ hR _ hS ↦ hR.union hS,
      fun _ hR ↦ hR.exists_nat,
      fun _ hR _ hE ↦ hR.comp_computable hE⟩

/-- Closure of `IsITTMSemiDecidableNat` under bounded existential number projection
`{x : ℕ | ∃ m < k, (x, m) ∈ R}` for any constant bound `k : ℕ`. -/
theorem IsITTMSemiDecidableRel.exists_lt {R : Set (ℕ × ℕ)} (hR : IsITTMSemiDecidableRel R)
    (k : ℕ) :
    IsITTMSemiDecidableNat {x : ℕ | ∃ m < k, (x, m) ∈ R} :=
  isSigmaPointclass_ittmSemiDecidable.exists_lt_mem_one hR k

/-- Closure of `IsITTMSemiDecidableNat` under bounded universal number projection
`{x : ℕ | ∀ m < k, (x, m) ∈ R}` for any constant bound `k : ℕ`. -/
theorem IsITTMSemiDecidableRel.forall_lt {R : Set (ℕ × ℕ)} (hR : IsITTMSemiDecidableRel R)
    (k : ℕ) :
    IsITTMSemiDecidableNat {x : ℕ | ∀ m < k, (x, m) ∈ R} :=
  isSigmaPointclass_ittmSemiDecidable.forall_lt_mem_one hR k

/-- Closure of `IsITTMSemiDecidableNat` under diagonal bounded existential projection
`{x : ℕ | ∃ m < x, (x, m) ∈ R}`. -/
theorem IsITTMSemiDecidableRel.exists_lt_self {R : Set (ℕ × ℕ)} (hR : IsITTMSemiDecidableRel R) :
    IsITTMSemiDecidableNat {x : ℕ | ∃ m < x, (x, m) ∈ R} := by
  have hlt : IsITTMSemiDecidableRel {p : ℕ × ℕ | p.2 < p.1} :=
    isITTMSemiDecidableRel_of_computablePred
      (Primrec.nat_lt.comp Primrec.snd Primrec.fst :
        PrimrecPred (fun p : ℕ × ℕ ↦ p.2 < p.1)).computablePred
  simpa only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_comm] using (hlt.inter hR).exists_nat

end SigmaPointclass

section GraphAndGammaRecursiveCharacterization

/-- If $g : \mathbb{N} \to \mathbb{N}$ is $3$-tape ITTM-computable on unary tapes, then its graph
`Function.graph g` is an ITTM-semi-decidable binary relation. -/
theorem isITTMSemiDecidableRel_graph_of_isITTMComputableUnary {g : ℕ → ℕ}
    (hg : IsITTMComputableUnary g) :
    IsITTMSemiDecidableRel (Function.graph g) := by
  have hdiag : IsITTMSemiDecidableRel {p : ℕ × ℕ | p.1 = p.2} :=
    isITTMSemiDecidableRel_of_computablePred
      (Primrec.eq.comp Primrec.fst Primrec.snd :
        PrimrecPred (fun p : ℕ × ℕ ↦ p.1 = p.2)).computablePred
  have hcode : IsITTMComputableUnary
      (fun k : ℕ ↦ Nat.pair (g (Nat.unpair k).1) (Nat.unpair k).2) :=
    (hg.comp_primrec (Primrec.fst.comp Primrec.unpair)).natPair
      (isITTMComputableUnary_of_primrec (Primrec.snd.comp Primrec.unpair))
  have hpre : IsITTMSemiDecidableRel ((fun p : ℕ × ℕ ↦ (g p.1, p.2)) ⁻¹' {q : ℕ × ℕ | q.1 = q.2}) :=
    hdiag.preimage_of_computableCode hcode
  have heq :
      (fun p : ℕ × ℕ ↦ (g p.1, p.2)) ⁻¹' {q : ℕ × ℕ | q.1 = q.2} = Function.graph g := by
    ext ⟨x, y⟩; simp [Function.mem_graph]
  rwa [heq] at hpre

/-- A total function $g : \mathbb{N} \to \mathbb{N}$ is $3$-tape ITTM-computable on unary tapes if
and only if `Function.graph g` is ITTM-semi-decidable. -/
theorem isITTMComputableUnary_iff_graph_mem_isITTMSemiDecidableRel {g : ℕ → ℕ} :
    IsITTMComputableUnary g ↔ IsITTMSemiDecidableRel (Function.graph g) :=
  ⟨isITTMSemiDecidableRel_graph_of_isITTMComputableUnary,
    isITTMComputableUnary_of_graph_mem_isITTMSemiDecidableRel⟩

/-- Every $sD$-recursive total function $g : \mathbb{N} \to \mathbb{N}$ is $3$-tape
ITTM-computable on unary tapes. -/
theorem isITTMComputableUnary_of_isGammaRecursive_ittmSemiDecidable {g : ℕ → ℕ}
    (hg : PaperLib.Descriptive.IsGammaRecursive
      {A : Set ℕ | IsITTMSemiDecidableNat A}
      {R : Set (ℕ × ℕ) | IsITTMSemiDecidableRel R} g) :
    IsITTMComputableUnary g :=
  isITTMComputableUnary_of_graph_mem_isITTMSemiDecidableRel
    (hg.graph_mem isSigmaPointclass_ittmSemiDecidable)

/-- Exact characterization of $sD$-recursive functions on $\mathbb{N}$: a total function
$g : \mathbb{N} \to \mathbb{N}$ is $\Gamma$-recursive with respect to the ITTM-semi-decidable
$\Sigma$-pointclass if and only if $g$ is $3$-tape ITTM-computable on unary tapes. -/
theorem isGammaRecursive_ittmSemiDecidable_iff_isITTMComputableUnary {g : ℕ → ℕ} :
    PaperLib.Descriptive.IsGammaRecursive
      {A : Set ℕ | IsITTMSemiDecidableNat A}
      {R : Set (ℕ × ℕ) | IsITTMSemiDecidableRel R} g ↔ IsITTMComputableUnary g :=
  (PaperLib.Descriptive.isGammaRecursive_iff_graph_mem isSigmaPointclass_ittmSemiDecidable).trans
    isITTMComputableUnary_iff_graph_mem_isITTMSemiDecidableRel.symm

end GraphAndGammaRecursiveCharacterization

section Pi11InclusionAndWitnesses

/-- Every lightface $\Pi^1_1$-recursive total function $g : \mathbb{N} \to \mathbb{N}$ is
$sD$-recursive with respect to the ITTM-semi-decidable $\Sigma$-pointclass. -/
theorem isGammaRecursive_ittmSemiDecidable_of_lightfacePi11 {g : ℕ → ℕ}
    (hg : PaperLib.Descriptive.IsGammaRecursive
      {A : Set ℕ | PaperLib.Descriptive.IsLightfacePi11 A}
      {R : Set (ℕ × ℕ) | PaperLib.Descriptive.IsLightfacePi11 R} g) :
    PaperLib.Descriptive.IsGammaRecursive
      {A : Set ℕ | IsITTMSemiDecidableNat A}
      {R : Set (ℕ × ℕ) | IsITTMSemiDecidableRel R} g :=
  hg.of_subset (PaperLib.Descriptive.isSigmaPointclass_lightfacePi11 ℕ)
    isSigmaPointclass_ittmSemiDecidable
    setOf_isLightfacePi11_subset_setOf_isITTMSemiDecidableRel

/-- Every lightface $\Pi^1_1$-recursive total function $g : \mathbb{N} \to \mathbb{N}$ is $3$-tape
ITTM-computable on unary tapes. -/
theorem isITTMComputableUnary_of_isGammaRecursive_lightfacePi11 {g : ℕ → ℕ}
    (hg : PaperLib.Descriptive.IsGammaRecursive
      {A : Set ℕ | PaperLib.Descriptive.IsLightfacePi11 A}
      {R : Set (ℕ × ℕ) | PaperLib.Descriptive.IsLightfacePi11 R} g) :
    IsITTMComputableUnary g :=
  isITTMComputableUnary_of_isGammaRecursive_ittmSemiDecidable
    (isGammaRecursive_ittmSemiDecidable_of_lightfacePi11 hg)

/-- Positive non-vacuity witness: Radó's classical Busy Beaver function `finitaryBusyBeaverSigma`
is $sD$-recursive with respect to the ITTM-semi-decidable $\Sigma$-pointclass. -/
theorem isGammaRecursive_ittmSemiDecidable_finitaryBusyBeaverSigma :
    PaperLib.Descriptive.IsGammaRecursive
      {A : Set ℕ | IsITTMSemiDecidableNat A}
      {R : Set (ℕ × ℕ) | IsITTMSemiDecidableRel R} finitaryBusyBeaverSigma :=
  isGammaRecursive_ittmSemiDecidable_iff_isITTMComputableUnary.mpr
    isITTMComputableUnary_finitaryBusyBeaverSigma

/-- Negative non-vacuity witness: there exists a total function $g : \mathbb{N} \to \mathbb{N}$
that is not $sD$-recursive with respect to the ITTM-semi-decidable $\Sigma$-pointclass. -/
theorem exists_not_isGammaRecursive_ittmSemiDecidable :
    ∃ g : ℕ → ℕ, ¬ PaperLib.Descriptive.IsGammaRecursive
      {A : Set ℕ | IsITTMSemiDecidableNat A}
      {R : Set (ℕ × ℕ) | IsITTMSemiDecidableRel R} g := by
  obtain ⟨g, hg⟩ := exists_not_isITTMComputableUnary
  exact ⟨g, fun h ↦ hg (isGammaRecursive_ittmSemiDecidable_iff_isITTMComputableUnary.mp h)⟩

end Pi11InclusionAndWitnesses

end
