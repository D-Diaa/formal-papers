module

public import PaperLib.GroupTheory.FiniteSimpleGroup.JordanHolder
public import PaperLib.GroupTheory.FiniteSimpleGroup.QuasisimpleCover.OutAutSeries
public import PaperLib.GroupTheory.FiniteSimpleGroup.QuasisimpleCover.UniversalCover

import PaperLib.GroupTheory.FiniteSimpleGroup.Classification
import PaperLib.GroupTheory.FiniteSimpleGroup.OuterAutomorphismStructure
import PaperLib.Meta.Megatheorem
import TauCeti.GroupTheory.Solvable

/-!
# Universal Quasisimple Schur Covers and Schreier's Outer Automorphism Theorem

This module establishes Schreier's Outer Automorphism Theorem `Group.derivedSeries_outAut_three`
($\mathrm{Out}(T)^{(3)} = \bot$) as a `@[megatheorem_corollary]` deduced from the
Steinberg–Gorenstein–Lyons–Solomon outer-automorphism structure theorem
(`PaperLib.GroupTheory.FiniteSimpleGroup.OuterAutomorphismStructure`) and the Classification of
Finite Simple Groups (`PaperLib.GroupTheory.FiniteSimpleGroup.Classification`), develops almost
simple derived-series stabilization and unique nonabelian composition factor theory, and re-exports
the universal cover and outer-automorphism series foundations (proved under standard Lean axioms)
from its submodules:

- `PaperLib.GroupTheory.FiniteSimpleGroup.QuasisimpleCover.UniversalCover`: canonical
  universal quasisimple Schur covers `Group.UniversalQuasisimpleCover`, center/Hopf
  identifications, presentation independence, cover classification, and finiteness.
- `PaperLib.GroupTheory.FiniteSimpleGroup.QuasisimpleCover.OutAutSeries`: diagonal–field–graph
  outer automorphism series `MulAut.OutAut.IsDiagonalFieldGraphSeries`, derived-length bounds,
  universe invariance, and cyclic base cases and sharpness counterexamples under standard Lean
  axioms.
- **This module**: `@[megatheorem_corollary]` `Group.derivedSeries_outAut_three`
  ($\mathrm{Out}(T)^{(3)} = \bot$) with its solvability and finite-simple corollaries, plus
  almost simple derived stabilization ($A^{(k)} = \mathrm{Soc}(A)$ for $k \ge 3$), unique
  nonabelian composition factor theorems, and $\mathrm{Sym}(5)$ witnesses under standard Lean
  axioms.

## Main results

- Re-exported from `QuasisimpleCover.UniversalCover`: `Group.UniversalQuasisimpleCover`,
  `Group.universalQuasisimpleCoverProj`, `Group.instIsQuasisimpleUniversalQuasisimpleCover`,
  `Group.schurMultiplierMulEquivCenterUniversalCover`, `Group.universalQuasisimpleCoverLift`,
  `Group.existsUnique_central_ker_quotientEquiv_of_isQuasisimple`,
  `Group.natCard_universalQuasisimpleCover`.
- Re-exported from `QuasisimpleCover.OutAutSeries`: `MulAut.OutAut.IsDiagonalFieldGraphSeries`,
  `Group.HasDiagonalFieldGraphOutAutSeries`, `Group.SchreierOuterSolvableStatement`,
  `Group.BoundedDerivedLengthThreeOutAutStatement`,
  `Group.derivedSeries_outAut_three_of_isCyclic`,
  `Group.derivedSeries_outAut_three_ne_bot_fin_five_pi_zmod_two`,
  `Group.not_isSolvable_outAut_fin_five_pi_int`.
- Schreier outer automorphism pillar and corollaries: `Group.derivedSeries_outAut_three`,
  `Group.isSolvable_outAut`, `Group.boundedDerivedLengthThreeOutAutStatement`,
  `Group.schreierOuterSolvableStatement`, `Group.derivedSeries_outAut_three_of_isSimpleGroup`,
  `Group.isSolvable_outAut_of_isSimpleGroup`.
- Composition multiplicity and unconditional almost simple theory:
  `Group.compositionMultiplicity_self_of_isSimpleGroup`,
  `Group.nonempty_mulEquiv_of_compositionMultiplicity_ne_zero`,
  `Group.compositionMultiplicity_eq_zero_of_isSolvable`,
  `Group.IsAlmostSimple.instIsNonabelianSimpleSocle`,
  `Group.IsAlmostSimple.socle_le_derivedSeries`,
  `Group.IsAlmostSimple.isSolvable_quotient_socle_of_isSolvable_outAut`,
  `Group.IsAlmostSimple.derivedSeries_eq_socle_of_quotient_eq_bot`,
  `Group.IsAlmostSimple.derivedSeries_eq_socle_of_outAut_eq_bot`,
  `Group.IsAlmostSimple.exists_derivedSeries_eq_socle_of_isSolvable_quotient`,
  `Group.IsAlmostSimple.iInf_derivedSeries_eq_socle_of_isSolvable_quotient`,
  `Group.IsAlmostSimple.compositionMultiplicity_socle_of_isSolvable_quotient`,
  `Group.IsAlmostSimple.not_isMulCommutative_stepFactor_iff_of_isSolvable_quotient`,
  `Group.IsAlmostSimple.existsUnique_nonabelian_stepFactor_of_isSolvable_quotient`,
  `Group.IsAlmostSimple.stepFactor_mulEquiv_socle_of_isSolvable_quotient`.
- Almost simple Schreier corollaries: `Group.IsAlmostSimple.isSolvable_quotient_socle`,
  `Group.IsAlmostSimple.derivedSeries_quotient_socle_three`,
  `Group.IsAlmostSimple.exists_derivedSeries_eq_socle`,
  `Group.IsAlmostSimple.derivedSeries_eq_socle_of_three_le`,
  `Group.IsAlmostSimple.iInf_derivedSeries_eq_socle`,
  `Group.IsAlmostSimple.compositionMultiplicity_socle`,
  `Group.IsAlmostSimple.existsUnique_not_isMulCommutative_stepFactor`,
  `Group.IsAlmostSimple.nonempty_stepFactor_mulEquiv_socle`.
- Unconditional $\mathrm{Sym}(5)$ witnesses: `Equiv.Perm.isSolvable_quotient_socle_fin_five`,
  `Equiv.Perm.derivedSeries_eq_alternatingGroup_fin_five`,
  `Equiv.Perm.iInf_derivedSeries_eq_alternatingGroup_fin_five`,
  `Equiv.Perm.compositionMultiplicity_alternatingGroup_fin_five`,
  `Equiv.Perm.existsUnique_not_isMulCommutative_stepFactor_fin_five`,
  `Equiv.Perm.nonempty_stepFactor_mulEquiv_alternatingGroup_fin_five`.

## References

- D. Gorenstein, R. Lyons, and R. Solomon, *The Classification of the Finite Simple Groups*,
  Mathematical Surveys and Monographs **40**, Number 1, American Mathematical Society,
  Providence, RI, 1994, `doi:10.1090/surv/040.1`.
- D. Gorenstein, R. Lyons, and R. Solomon, *The Classification of the Finite Simple Groups,
  Number 3* (Part I, Chapter A: Almost Simple $K$-Groups), Mathematical Surveys and Monographs
  **40**, Number 3, American Mathematical Society, Providence, RI, 1998, Theorem 2.5.12 and
  Sections 5.2–5.3, `doi:10.1090/surv/040.3`.
- R. Steinberg, *Automorphisms of Finite Linear Groups*, *Canad. J. Math.* **12** (1960),
  606–615, `doi:10.4153/cjm-1960-054-6`.
- R. Steinberg, *Lectures on Chevalley Groups*, Yale University Lecture Notes (1967–1968),
  reprinted in University Lecture Series **66**, American Mathematical Society, Providence, RI,
  2016, Section 10 (Theorem 30) and Section 11, `doi:10.1090/ulect/066`.
- J. H. Conway, R. T. Curtis, S. P. Norton, R. A. Parker, and R. A. Wilson, *ATLAS of Finite
  Groups*, Oxford University Press, Oxford, 1985, ISBN `0-19-853199-0`.
- R. A. Wilson, *The Finite Simple Groups*, Graduate Texts in Mathematics **251**,
  Springer-Verlag, London, 2009, `doi:10.1007/978-1-84800-988-2`.
- M. Aschbacher, *Finite Group Theory*, 2nd ed., Cambridge Studies in Advanced Mathematics **10**,
  Cambridge University Press, Cambridge, 2000, `doi:10.1017/cbo9781139175319`.
-/

public section

open scoped commutatorElement

universe u

section SchreierMegatheorem

/-- **Schreier's Outer Automorphism Theorem (bounded derived length $3$)** (proved consequence of
the Classification of Finite Simple Groups: D. Gorenstein, R. Lyons, and R. Solomon,
*The Classification of the Finite Simple Groups*, Math. Surveys Monogr. **40**, Number 1, AMS,
1994, `doi:10.1090/surv/040.1`, and *Number 3*, Math. Surveys Monogr. **40**, Number 3, AMS,
1998, Theorem 2.5.12 and Sections 5.2–5.3, `doi:10.1090/surv/040.3`; R. Steinberg, *Automorphisms
of Finite Linear Groups*, *Canad. J. Math.* **12** (1960), 606–615,
`doi:10.4153/cjm-1960-054-6`, and *Lectures on Chevalley Groups*, Yale University Lecture Notes
(1967–1968), reprinted in Univ. Lecture Ser. **66**, AMS, 2016, Section 10 (Theorem 30) and
Section 11, `doi:10.1090/ulect/066`; J. H. Conway, R. T. Curtis, S. P. Norton, R. A. Parker, and
R. A. Wilson, *ATLAS of Finite Groups*, Oxford University Press, 1985, ISBN `0-19-853199-0`;
see also R. A. Wilson, *The Finite Simple Groups*, GTM **251**, Springer, 2009,
`doi:10.1007/978-1-84800-988-2`): for every finite nonabelian simple group $T$,
$\mathrm{Out}(T)^{(3)} = \bot$, and in particular $\mathrm{Out}(T)$ is solvable. -/
@[megatheorem_corollary]
theorem Group.derivedSeries_outAut_three (T : Type u) [Group T] [Finite T]
    [Group.IsNonabelianSimple T] :
    Subgroup.derivedSeries (MulAut.OutAut T) 3 = ⊥ := by
  obtain ⟨i, ⟨e⟩⟩ := TauCeti.exists_mulEquiv_cfsgIndex T
  have hbot : Subgroup.derivedSeries (MulAut.OutAut i.Group) 3 = ⊥ :=
    PaperLib.GroupTheory.FiniteSimpleGroup.derivedSeries_outAut_three_cfsgIndex i
  have he : MulAut.OutAut i.Group ≃* MulAut.OutAut T := MulAut.OutAut.congr e.symm
  rw [← Subgroup.map_derivedSeries_eq (f := he.toMonoidHom) he.surjective 3, hbot,
    Subgroup.map_bot]

/-- **Schreier's Outer Automorphism Theorem**: for every finite nonabelian simple group $T$,
$\mathrm{Out}(T)$ is solvable. -/
@[megatheorem_corollary]
theorem Group.isSolvable_outAut (T : Type u) [Group T] [Finite T] [Group.IsNonabelianSimple T] :
    Group.IsSolvable (MulAut.OutAut T) :=
  ⟨⟨3, Group.derivedSeries_outAut_three T⟩⟩

/-- Unconditional verification of `Group.BoundedDerivedLengthThreeOutAutStatement` from
`Group.derivedSeries_outAut_three`. -/
@[megatheorem_corollary]
theorem Group.boundedDerivedLengthThreeOutAutStatement :
    Group.BoundedDerivedLengthThreeOutAutStatement.{u} :=
  fun T _ _ _ ↦ Group.derivedSeries_outAut_three T

/-- Unconditional verification of `Group.SchreierOuterSolvableStatement` from
`Group.derivedSeries_outAut_three`. -/
@[megatheorem_corollary]
theorem Group.schreierOuterSolvableStatement :
    Group.SchreierOuterSolvableStatement.{u} :=
  Group.boundedDerivedLengthThreeOutAutStatement.schreierOuterSolvableStatement

/-- For every finite simple group $T$ (prime-order cyclic or nonabelian),
$\mathrm{Out}(T)^{(3)} = \bot$. -/
@[megatheorem_corollary]
theorem Group.derivedSeries_outAut_three_of_isSimpleGroup (T : Type u) [Group T] [Finite T]
    [IsSimpleGroup T] : Subgroup.derivedSeries (MulAut.OutAut T) 3 = ⊥ := by
  rcases IsSimpleGroup.isPrimeCyclicSimple_or_isNonabelianSimple T with hcyc | hna
  · have := hcyc.isCyclic; exact Group.derivedSeries_outAut_three_of_isCyclic T
  · exact Group.derivedSeries_outAut_three T

/-- For every finite simple group $T$ (prime-order cyclic or nonabelian),
$\mathrm{Out}(T)$ is solvable. -/
@[megatheorem_corollary]
theorem Group.isSolvable_outAut_of_isSimpleGroup (T : Type u) [Group T] [Finite T]
    [IsSimpleGroup T] : Group.IsSolvable (MulAut.OutAut T) :=
  ⟨⟨3, Group.derivedSeries_outAut_three_of_isSimpleGroup T⟩⟩

end SchreierMegatheorem

private theorem derivedSeries_quotient_eq_bot_iff {G : Type*} [Group G]
    {N : Subgroup G} [N.Normal] (k : ℕ) :
    Subgroup.derivedSeries (G ⧸ N) k = ⊥ ↔ Subgroup.derivedSeries G k ≤ N := by
  rw [← Subgroup.map_derivedSeries_eq (QuotientGroup.mk'_surjective N) k,
    Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']

/-! ### 3. Almost Simple Derived Stabilization and Unique Nonabelian Composition Factor -/

section AlmostSimpleDerivedAndFactors

section SimpleAndSolvableMultiplicity

private noncomputable def lengthOneStepFactorEquiv {T : Type*} [Group T]
    {s : CompositionSeries (Subgroup T)} (hs : Subgroup.IsCompositionSeries s)
    (hlen : s.length = 1) :
    s.StepFactor ⟨0, hlen ▸ Nat.zero_lt_one⟩ ≃* T := by
  let i₀ : Fin s.length := ⟨0, hlen ▸ Nat.zero_lt_one⟩
  have h0 : s i₀.castSucc = ⊥ := (congrArg s (Fin.ext rfl)).trans hs.head_eq_bot
  have h1 : s i₀.succ = ⊤ :=
    (congrArg s (Fin.ext (by simp [i₀, Fin.last, hlen]))).trans hs.last_eq_top
  exact (QuotientGroup.equivQuotientSubgroupOfOfEq h0 h1).trans
    ((QuotientGroup.quotientMulEquivOfEq (Subgroup.bot_subgroupOf ⊤)).trans
      (QuotientGroup.quotientBot.trans Subgroup.topEquiv))

/-- Every simple group $T$ occurs with composition multiplicity $1$ in itself. -/
@[simp]
theorem Group.compositionMultiplicity_self_of_isSimpleGroup (T : Type*) [Group T]
    [IsSimpleGroup T] : Group.compositionMultiplicity T T = 1 := by
  obtain ⟨s, hs, hlen⟩ := (Subgroup.exists_isCompositionSeries_length_eq_one_iff (G := T)).mpr ‹_›
  rw [← s.factorMultiplicity_eq_compositionMultiplicity T hs,
    CompositionSeries.factorMultiplicity_def]
  let i₀ : Fin s.length := ⟨0, hlen ▸ Nat.zero_lt_one⟩
  refine Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun ⟨i, _⟩ ⟨j, _⟩ ↦ Subtype.ext (Fin.ext (by omega))⟩,
      ⟨⟨i₀, ⟨lengthOneStepFactorEquiv hs hlen⟩⟩⟩⟩

/-- If $Q$ has nonzero composition multiplicity in a simple group $T$, then $T \simeq^* Q$. -/
theorem Group.nonempty_mulEquiv_of_compositionMultiplicity_ne_zero {Q T : Type*} [Group Q]
    [Group T] [IsSimpleGroup T] (hne : Group.compositionMultiplicity Q T ≠ 0) :
    Nonempty (T ≃* Q) := by
  obtain ⟨s, hs, hlen⟩ := (Subgroup.exists_isCompositionSeries_length_eq_one_iff (G := T)).mpr ‹_›
  rw [← s.factorMultiplicity_eq_compositionMultiplicity Q hs,
    CompositionSeries.factorMultiplicity_def] at hne
  have hne_sub : Nonempty { i : Fin s.length // Nonempty (s.StepFactor i ≃* Q) } := by
    by_contra hemp; rw [not_nonempty_iff] at hemp; exact hne (@Nat.card_of_isEmpty _ hemp)
  obtain ⟨⟨i, ⟨e⟩⟩⟩ := hne_sub
  have hi : i = ⟨0, hlen ▸ Nat.zero_lt_one⟩ := Fin.ext (by omega)
  subst hi
  exact ⟨(lengthOneStepFactorEquiv hs hlen).symm.trans e⟩

/-- Every non-commutative group $Q$ has composition multiplicity $0$ in every solvable group $G$. -/
theorem Group.compositionMultiplicity_eq_zero_of_isSolvable {Q G : Type*} [Group Q] [Group G]
    [Group.IsSolvable G] (hQ : ¬ IsMulCommutative Q) :
    Group.compositionMultiplicity Q G = 0 := by
  by_cases hG : Group.HasCompositionSeries G
  · obtain ⟨s, hs⟩ := hG
    rw [← s.factorMultiplicity_eq_compositionMultiplicity Q hs,
      CompositionSeries.factorMultiplicity_def]
    have : IsEmpty { i : Fin s.length // Nonempty (s.StepFactor i ≃* Q) } :=
      ⟨fun ⟨i, ⟨e⟩⟩ ↦ hQ <|
        have := s.isMulCommutative_stepFactor_of_isSolvable i
        ⟨⟨fun a b ↦ e.symm.injective (by rw [map_mul, map_mul, mul_comm'])⟩⟩⟩
    exact Nat.card_of_isEmpty
  · exact Group.compositionMultiplicity_eq_zero_of_not_hasCompositionSeries Q hG

end SimpleAndSolvableMultiplicity

namespace Group.IsAlmostSimple
section UnconditionalAlmostSimple
variable {A : Type u} [Group A] [Group.IsAlmostSimple A]

/-- The socle $\mathrm{Soc}(A)$ of an almost simple group $A$ is a nonabelian simple group. -/
instance instIsNonabelianSimpleSocle : Group.IsNonabelianSimple ↥(Subgroup.socle A) :=
  (Group.isAlmostSimple_iff_isAlmostSimpleSocle_socle.mp ‹_›).isNonabelianSimple

/-- Every term $A^{(n)}$ of the derived series of an almost simple group $A$ contains
$\mathrm{Soc}(A)$. -/
theorem socle_le_derivedSeries (n : ℕ) : Subgroup.socle A ≤ Subgroup.derivedSeries A n := by
  have htop := Group.IsNonabelianSimple.derivedSeries_eq_top (T := ↥(Subgroup.socle A)) n
  have hle := Subgroup.map_derivedSeries_le_derivedSeries (Subgroup.socle A).subtype n
  rwa [htop, Subgroup.map_top, Subgroup.range_subtype] at hle

/-- If $\mathrm{Out}(\mathrm{Soc}(A))$ is solvable, then the outer quotient $A / \mathrm{Soc}(A)$
is solvable. -/
theorem isSolvable_quotient_socle_of_isSolvable_outAut
    (hout : Group.IsSolvable (MulAut.OutAut ↥(Subgroup.socle A))) :
    Group.IsSolvable (A ⧸ Subgroup.socle A) :=
  have := hout
  let hS := Group.isAlmostSimple_iff_isAlmostSimpleSocle_socle (G := A).mp ‹_›
  Group.isSolvable_of_isSolvable_injective hS.quotientToOutAut_injective

/-- If $(A / \mathrm{Soc}(A))^{(k_0)} = \bot$, then $A^{(k)} = \mathrm{Soc}(A)$ for all
$k \ge k_0$. -/
theorem derivedSeries_eq_socle_of_quotient_eq_bot {k₀ : ℕ}
    (hk₀ : Subgroup.derivedSeries (A ⧸ Subgroup.socle A) k₀ = ⊥) {k : ℕ} (hk : k₀ ≤ k) :
    Subgroup.derivedSeries A k = Subgroup.socle A := by
  have hqk : Subgroup.derivedSeries (A ⧸ Subgroup.socle A) k = ⊥ :=
    le_bot_iff.mp ((Subgroup.derivedSeries_antitone _ hk).trans hk₀.le)
  exact le_antisymm ((derivedSeries_quotient_eq_bot_iff k).mp hqk) (socle_le_derivedSeries k)

/-- If $\mathrm{Out}(\mathrm{Soc}(A))^{(k_0)} = \bot$, then $A^{(k)} = \mathrm{Soc}(A)$ for all
$k \ge k_0$. -/
theorem derivedSeries_eq_socle_of_outAut_eq_bot {k₀ : ℕ}
    (hout : Subgroup.derivedSeries (MulAut.OutAut ↥(Subgroup.socle A)) k₀ = ⊥)
    {k : ℕ} (hk : k₀ ≤ k) :
    Subgroup.derivedSeries A k = Subgroup.socle A := by
  let hS := Group.isAlmostSimple_iff_isAlmostSimpleSocle_socle (G := A).mp ‹_›
  have hmap : (Subgroup.derivedSeries (A ⧸ Subgroup.socle A) k₀).map hS.quotientToOutAut = ⊥ :=
    le_bot_iff.mp ((Subgroup.map_derivedSeries_le_derivedSeries hS.quotientToOutAut k₀).trans
      hout.le)
  exact derivedSeries_eq_socle_of_quotient_eq_bot
    ((Subgroup.map_eq_bot_iff_of_injective _ hS.quotientToOutAut_injective).mp hmap) hk

/-- If $A / \mathrm{Soc}(A)$ is solvable, the derived series of $A$ stabilizes at
$\mathrm{Soc}(A)$. -/
theorem exists_derivedSeries_eq_socle_of_isSolvable_quotient
    (hsolv : Group.IsSolvable (A ⧸ Subgroup.socle A)) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, Subgroup.derivedSeries A k = Subgroup.socle A :=
  let ⟨k₀, hk₀⟩ := hsolv.solvable
  ⟨k₀, fun _ hk ↦ derivedSeries_eq_socle_of_quotient_eq_bot hk₀ hk⟩

/-- If $A / \mathrm{Soc}(A)$ is solvable, then $\bigcap_{n \ge 0} A^{(n)} = \mathrm{Soc}(A)$. -/
theorem iInf_derivedSeries_eq_socle_of_isSolvable_quotient
    (hsolv : Group.IsSolvable (A ⧸ Subgroup.socle A)) :
    ⨅ n : ℕ, Subgroup.derivedSeries A n = Subgroup.socle A := by
  obtain ⟨k₀, hk₀⟩ := exists_derivedSeries_eq_socle_of_isSolvable_quotient (A := A) hsolv
  exact le_antisymm (iInf_le_of_le k₀ (hk₀ k₀ le_rfl).le) (le_iInf socle_le_derivedSeries)

/-- In a finite almost simple group $A$ with solvable outer quotient $A / \mathrm{Soc}(A)$,
$\mathrm{Soc}(A)$ occurs with composition multiplicity $1$ in $A$. -/
theorem compositionMultiplicity_socle_of_isSolvable_quotient [Finite A]
    (hsolv : Group.IsSolvable (A ⧸ Subgroup.socle A)) :
    Group.compositionMultiplicity ↥(Subgroup.socle A) A = 1 := by
  rw [Group.compositionMultiplicity_eq_add_of_normal_of_finite ↥(Subgroup.socle A)
      (Subgroup.socle A),
    Group.compositionMultiplicity_self_of_isSimpleGroup,
    @Group.compositionMultiplicity_eq_zero_of_isSolvable _ _ _ _ hsolv
      Group.IsNonabelianSimple.not_isMulCommutative,
    add_zero]

/-- In any composition series $s$ of a finite almost simple group $A$ with solvable outer quotient,
a step factor $s.\mathrm{StepFactor}(i)$ is nonabelian iff it is isomorphic to $\mathrm{Soc}(A)$. -/
theorem not_isMulCommutative_stepFactor_iff_of_isSolvable_quotient [Finite A]
    (hsolv : Group.IsSolvable (A ⧸ Subgroup.socle A)) {s : CompositionSeries (Subgroup A)}
    (hs : Subgroup.IsCompositionSeries s) (i : Fin s.length) :
    ¬ IsMulCommutative (s.StepFactor i) ↔
      Nonempty (s.StepFactor i ≃* ↥(Subgroup.socle A)) := by
  refine ⟨fun hnc ↦ ?_, fun ⟨e⟩ hc ↦ Group.IsNonabelianSimple.not_isMulCommutative
    (G := ↥(Subgroup.socle A)) ⟨⟨fun a b ↦ e.symm.injective (by rw [map_mul, map_mul, mul_comm'])⟩⟩⟩
  let Q := s.StepFactor i
  have hpos : Group.compositionMultiplicity Q A ≠ 0 := by
    rw [← s.factorMultiplicity_eq_compositionMultiplicity Q hs,
      CompositionSeries.factorMultiplicity_def]
    have : Nonempty { j : Fin s.length // Nonempty (s.StepFactor j ≃* Q) } :=
      ⟨⟨i, ⟨MulEquiv.refl Q⟩⟩⟩
    exact Nat.card_pos.ne'
  rw [Group.compositionMultiplicity_eq_add_of_normal_of_finite Q (Subgroup.socle A),
    @Group.compositionMultiplicity_eq_zero_of_isSolvable Q _ _ _ hsolv hnc, add_zero] at hpos
  obtain ⟨e⟩ := Group.nonempty_mulEquiv_of_compositionMultiplicity_ne_zero hpos
  exact ⟨e.symm⟩

/-- In any composition series $s$ of a finite almost simple group $A$ with solvable outer quotient,
there is a unique index $i$ whose step factor $s.\mathrm{StepFactor}(i)$ is nonabelian. -/
theorem existsUnique_nonabelian_stepFactor_of_isSolvable_quotient [Finite A]
    (hsolv : Group.IsSolvable (A ⧸ Subgroup.socle A)) {s : CompositionSeries (Subgroup A)}
    (hs : Subgroup.IsCompositionSeries s) :
    ∃! i : Fin s.length, ¬ IsMulCommutative (s.StepFactor i) := by
  have hcard : s.factorMultiplicity ↥(Subgroup.socle A) = 1 :=
    (s.factorMultiplicity_eq_compositionMultiplicity ↥(Subgroup.socle A) hs).trans
      (compositionMultiplicity_socle_of_isSolvable_quotient hsolv)
  rw [CompositionSeries.factorMultiplicity_def] at hcard
  obtain ⟨hsub, ⟨⟨i₀, hi₀⟩⟩⟩ := Nat.card_eq_one_iff_unique.mp hcard
  refine ⟨i₀, (not_isMulCommutative_stepFactor_iff_of_isSolvable_quotient hsolv hs i₀).mpr hi₀,
    fun j hj ↦ ?_⟩
  have hj' := (not_isMulCommutative_stepFactor_iff_of_isSolvable_quotient hsolv hs j).mp hj
  exact congrArg Subtype.val (hsub.elim ⟨j, hj'⟩ ⟨i₀, hi₀⟩)

/-- In any composition series $s$ of a finite almost simple group $A$ with solvable outer quotient,
every nonabelian step factor is isomorphic to $\mathrm{Soc}(A)$. -/
theorem stepFactor_mulEquiv_socle_of_isSolvable_quotient [Finite A]
    (hsolv : Group.IsSolvable (A ⧸ Subgroup.socle A)) {s : CompositionSeries (Subgroup A)}
    (hs : Subgroup.IsCompositionSeries s) {i : Fin s.length}
    (hi : ¬ IsMulCommutative (s.StepFactor i)) :
    Nonempty (s.StepFactor i ≃* ↥(Subgroup.socle A)) :=
  (not_isMulCommutative_stepFactor_iff_of_isSolvable_quotient hsolv hs i).mp hi

end UnconditionalAlmostSimple

section SchreierCorollaries
variable {A : Type u} [Group A] [Finite A] [Group.IsAlmostSimple A]

/-- The outer quotient $A / \mathrm{Soc}(A)$ of any finite almost simple group $A$ is solvable. -/
@[megatheorem_corollary]
theorem isSolvable_quotient_socle :
    Group.IsSolvable (A ⧸ Subgroup.socle A) :=
  isSolvable_quotient_socle_of_isSolvable_outAut (Group.isSolvable_outAut ↥(Subgroup.socle A))

/-- The derived series of any finite almost simple group $A$ stabilizes at
$A^{(k)} = \mathrm{Soc}(A)$ for all sufficiently large $k \in \mathbb{N}$. -/
@[megatheorem_corollary]
theorem exists_derivedSeries_eq_socle :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, Subgroup.derivedSeries A k = Subgroup.socle A :=
  exists_derivedSeries_eq_socle_of_isSolvable_quotient isSolvable_quotient_socle

/-- For every finite almost simple group $A$ and every $k \ge 3$, $A^{(k)} = \mathrm{Soc}(A)$. -/
@[megatheorem_corollary]
theorem derivedSeries_eq_socle_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    Subgroup.derivedSeries A k = Subgroup.socle A :=
  derivedSeries_eq_socle_of_outAut_eq_bot
    (Group.derivedSeries_outAut_three ↥(Subgroup.socle A)) hk

/-- For every finite almost simple group $A$, the outer quotient satisfies
$(A / \mathrm{Soc}(A))^{(3)} = \bot$. -/
@[megatheorem_corollary]
theorem derivedSeries_quotient_socle_three :
    Subgroup.derivedSeries (A ⧸ Subgroup.socle A) 3 = ⊥ :=
  (derivedSeries_quotient_eq_bot_iff 3).mpr (derivedSeries_eq_socle_of_three_le le_rfl).le

/-- For every finite almost simple group $A$, $\bigcap_{n \ge 0} A^{(n)} = \mathrm{Soc}(A)$. -/
@[megatheorem_corollary]
theorem iInf_derivedSeries_eq_socle :
    ⨅ n : ℕ, Subgroup.derivedSeries A n = Subgroup.socle A :=
  iInf_derivedSeries_eq_socle_of_isSolvable_quotient isSolvable_quotient_socle

/-- In any finite almost simple group $A$, $\mathrm{Soc}(A)$ has composition multiplicity $1$. -/
@[megatheorem_corollary]
theorem compositionMultiplicity_socle :
    Group.compositionMultiplicity ↥(Subgroup.socle A) A = 1 :=
  compositionMultiplicity_socle_of_isSolvable_quotient isSolvable_quotient_socle

/-- Every composition series of a finite almost simple group $A$ contains a unique index with
nonabelian step factor. -/
@[megatheorem_corollary]
theorem existsUnique_not_isMulCommutative_stepFactor {s : CompositionSeries (Subgroup A)}
    (hs : Subgroup.IsCompositionSeries s) :
    ∃! i : Fin s.length, ¬ IsMulCommutative (s.StepFactor i) :=
  existsUnique_nonabelian_stepFactor_of_isSolvable_quotient isSolvable_quotient_socle hs

/-- Every nonabelian step factor in any composition series of a finite almost simple group $A$
is isomorphic to $\mathrm{Soc}(A)$. -/
@[megatheorem_corollary]
theorem nonempty_stepFactor_mulEquiv_socle {s : CompositionSeries (Subgroup A)}
    (hs : Subgroup.IsCompositionSeries s) {i : Fin s.length}
    (hi : ¬ IsMulCommutative (s.StepFactor i)) :
    Nonempty (s.StepFactor i ≃* ↥(Subgroup.socle A)) :=
  stepFactor_mulEquiv_socle_of_isSolvable_quotient isSolvable_quotient_socle hs hi

end SchreierCorollaries
end Group.IsAlmostSimple

section PermFinFiveWitness

private theorem isMulCommutative_quotient_socle_perm_fin_five :
    IsMulCommutative (Equiv.Perm (Fin 5) ⧸ Subgroup.socle (Equiv.Perm (Fin 5))) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard : Nat.card (Equiv.Perm (Fin 5) ⧸ Subgroup.socle (Equiv.Perm (Fin 5))) = 2 := by
    rw [Nat.card_congr
      (QuotientGroup.quotientMulEquivOfEq Subgroup.socle_perm_fin_five).toEquiv,
      ← Subgroup.index_eq_card, alternatingGroup.index_eq_two]
  have := isCyclic_of_prime_card hcard
  exact IsCyclic.isMulCommutative

/-- Unconditional `[Nontrivial]` almost-simple witness:
$\mathrm{Sym}(5) / \mathrm{Soc}(\mathrm{Sym}(5))$ is solvable (in fact cyclic of order $2$). -/
theorem Equiv.Perm.isSolvable_quotient_socle_fin_five :
    Group.IsSolvable (Equiv.Perm (Fin 5) ⧸ Subgroup.socle (Equiv.Perm (Fin 5))) := by
  have := isMulCommutative_quotient_socle_perm_fin_five; infer_instance

/-- Unconditional derived-series stabilization on $\mathrm{Sym}(5)$: for all $k \ge 1$,
$\mathrm{Sym}(5)^{(k)} = A_5$. -/
theorem Equiv.Perm.derivedSeries_eq_alternatingGroup_fin_five {k : ℕ} (hk : 1 ≤ k) :
    Subgroup.derivedSeries (Equiv.Perm (Fin 5)) k = alternatingGroup (Fin 5) := by
  have := isMulCommutative_quotient_socle_perm_fin_five
  have hq1 : Subgroup.derivedSeries
      (Equiv.Perm (Fin 5) ⧸ Subgroup.socle (Equiv.Perm (Fin 5))) 1 = ⊥ :=
    (Subgroup.derivedSeries_one _).trans ((commutator_eq_bot_iff _).mpr inferInstance)
  rw [← Subgroup.socle_perm_fin_five]
  exact Group.IsAlmostSimple.derivedSeries_eq_socle_of_quotient_eq_bot hq1 hk

/-- Unconditional derived-series intersection on $\mathrm{Sym}(5)$:
$\bigcap_{n \ge 0} \mathrm{Sym}(5)^{(n)} = A_5$. -/
@[simp]
theorem Equiv.Perm.iInf_derivedSeries_eq_alternatingGroup_fin_five :
    (⨅ n : ℕ, Subgroup.derivedSeries (Equiv.Perm (Fin 5)) n) = alternatingGroup (Fin 5) := by
  rw [← Subgroup.socle_perm_fin_five]
  exact Group.IsAlmostSimple.iInf_derivedSeries_eq_socle_of_isSolvable_quotient
    Equiv.Perm.isSolvable_quotient_socle_fin_five

/-- Unconditional composition multiplicity of $A_5$ in $\mathrm{Sym}(5)$:
$\mu_{A_5}(\mathrm{Sym}(5)) = 1$. -/
@[simp]
theorem Equiv.Perm.compositionMultiplicity_alternatingGroup_fin_five :
    Group.compositionMultiplicity ↥(alternatingGroup (Fin 5)) (Equiv.Perm (Fin 5)) = 1 := by
  rw [Group.compositionMultiplicity_congr_left (Equiv.Perm (Fin 5))
    (MulEquiv.subgroupCongr Subgroup.socle_perm_fin_five).symm]
  exact Group.IsAlmostSimple.compositionMultiplicity_socle_of_isSolvable_quotient
    Equiv.Perm.isSolvable_quotient_socle_fin_five

/-- Unconditional unique nonabelian composition factor on $\mathrm{Sym}(5)$: every composition
series of $\mathrm{Sym}(5)$ has a unique index with nonabelian step factor. -/
theorem Equiv.Perm.existsUnique_not_isMulCommutative_stepFactor_fin_five
    {s : CompositionSeries (Subgroup (Equiv.Perm (Fin 5)))}
    (hs : Subgroup.IsCompositionSeries s) :
    ∃! i : Fin s.length, ¬ IsMulCommutative (s.StepFactor i) :=
  Group.IsAlmostSimple.existsUnique_nonabelian_stepFactor_of_isSolvable_quotient
    Equiv.Perm.isSolvable_quotient_socle_fin_five hs

/-- Unconditionally on $\mathrm{Sym}(5)$, every nonabelian step factor in any composition series is
isomorphic to $A_5$. -/
theorem Equiv.Perm.nonempty_stepFactor_mulEquiv_alternatingGroup_fin_five
    {s : CompositionSeries (Subgroup (Equiv.Perm (Fin 5)))}
    (hs : Subgroup.IsCompositionSeries s) {i : Fin s.length}
    (hi : ¬ IsMulCommutative (s.StepFactor i)) :
    Nonempty (s.StepFactor i ≃* ↥(alternatingGroup (Fin 5))) := by
  obtain ⟨e⟩ := Group.IsAlmostSimple.stepFactor_mulEquiv_socle_of_isSolvable_quotient
    Equiv.Perm.isSolvable_quotient_socle_fin_five hs hi
  exact ⟨e.trans (MulEquiv.subgroupCongr Subgroup.socle_perm_fin_five)⟩

end PermFinFiveWitness
end AlmostSimpleDerivedAndFactors
