module

public import PaperLib.ModelTheory.Scott.IsolatingSentence
public import PaperLib.ModelTheory.Scott.SentenceRank

import TauCeti.ModelTheory.Scott.DenseLinearOrder

/-!
# Exact Scott Complexity Classifications of Finite and $\aleph_0$-Categorical Structures

This module combines the general parameterless Scott-rank bounds of
`PaperLib.ModelTheory.Scott.SentenceRank` with the explicit $\Pi^{\mathrm{inf}}_2$ isolating
sentences of `PaperLib.ModelTheory.Scott.IsolatingSentence` to compute the exact parameterless
$\Pi$- and $\Sigma$-Scott ranks ($\mathrm{SR}_\Pi$ and $\mathrm{SR}_\Sigma$) of finite relational
structures over finite relational languages, countably infinite pure sets, countable nonempty dense
linear orders without endpoints, and countable simple graphs with the random-graph extension
property (including the Rado graph).

## Main declarations

- `TauCeti.isScottSentence_characteristicSentence_toOmega`,
  `TauCeti.isScottSentence_finitePiTwoSentence`, `TauCeti.sigmaScottRank_eq_two_of_finite`,
  `TauCeti.piScottRank_eq_two_of_finite_of_nonempty`: over a finite relational language, every
  finite structure $M$ satisfies $\mathrm{SR}_\Sigma(M) = 2$, with $\mathrm{SR}_\Pi(M) = 1$ when
  $M$ is empty and $\mathrm{SR}_\Pi(M) = 2$ when $M$ is nonempty.
- `TauCeti.isScottSentence_infiniteSentence_empty`,
  `TauCeti.piScottRank_empty_of_infinite`, `TauCeti.sigmaScottRank_empty_of_infinite`: every
  countably infinite pure set has $\mathrm{SR}_\Pi(M) = 2$ and $\mathrm{SR}_\Sigma(M) = 3$.
- `TauCeti.isScottSentence_nonemptyDloSentence`, `TauCeti.piScottRank_of_dlo`,
  `TauCeti.sigmaScottRank_of_dlo`: every countable nonempty dense linear order without endpoints
  has $\mathrm{SR}_\Pi(M) = 2$ and $\mathrm{SR}_\Sigma(M) = 3$.
- `SimpleGraph.HasExtensionProperty.isScottSentence_randomGraphSentence`,
  `SimpleGraph.HasExtensionProperty.piScottRank_eq_two`,
  `SimpleGraph.HasExtensionProperty.sigmaScottRank_eq_three`,
  `TauCeti.piScottRank_radoGraph`, `TauCeti.sigmaScottRank_radoGraph`: every countable simple
  graph with the extension property (in particular `TauCeti.radoGraph`) has
  $\mathrm{SR}_\Pi(G) = 2$ and $\mathrm{SR}_\Sigma(G) = 3$.
-/

@[expose] public section

universe u v w

namespace TauCeti

open FirstOrder FirstOrder.Language

section FiniteRelational

variable {L : Language.{u, v}} [L.IsRelational] [Finite (Σ k, L.Relations k)]
variable (M : Type w) [L.Structure M] [Finite M]

/-- Over a finite relational language, the infinitary embedding of the first-order characteristic
sentence `characteristicSentence M` of a finite structure `M` is a Scott sentence of `M`. -/
theorem isScottSentence_characteristicSentence_toOmega :
    IsScottSentence (L := L) M (characteristicSentence (L := L) M).toOmega := by
  intro N _ _
  rw [Sentence.realize_toInf, realize_characteristicSentence_iff]

/-- Over a finite relational language, `finitePiTwoSentence M` is a Scott sentence of a finite
structure `M`. -/
theorem isScottSentence_finitePiTwoSentence :
    IsScottSentence (L := L) M (finitePiTwoSentence (L := L) M) :=
  fun _ _ _ ↦ realize_finitePiTwoSentence_iff M

/-- Over a finite relational language, every finite structure `M` (including when `M` is empty)
has parameterless $\Sigma$-Scott rank equal to `2`. -/
@[simp, grind =]
theorem sigmaScottRank_eq_two_of_finite :
    sigmaScottRank (L := L) M = 2 := by
  have : Countable (Σ k, L.Relations k) := Finite.to_countable
  have : Countable M := Finite.to_countable
  refine le_antisymm ?_ two_le_sigmaScottRank
  exact sigmaScottRank_le
    ⟨(characteristicSentence (L := L) M).toOmega,
      isScottSentence_characteristicSentence_toOmega M,
      isInfSigma_characteristicSentence_toInf M⟩

/-- Over a finite relational language, every nonempty finite structure `M` has parameterless
$\Pi$-Scott rank equal to `2`. -/
@[simp, grind =]
theorem piScottRank_eq_two_of_finite_of_nonempty [Nonempty M] :
    piScottRank (L := L) M = 2 := by
  have : Countable (Σ k, L.Relations k) := Finite.to_countable
  have : Countable M := Finite.to_countable
  refine le_antisymm ?_ two_le_piScottRank_of_nonempty
  exact piScottRank_le
    ⟨finitePiTwoSentence (L := L) M,
      isScottSentence_finitePiTwoSentence M,
      isInfPi_finitePiTwoSentence M⟩

end FiniteRelational

section InfinitePureSet

variable (M : Type w) [Language.empty.Structure M] [Countable M] [Infinite M]

/-- Over the empty language, `Language.empty.infiniteSentence` is a Scott sentence of any countably
infinite structure `M`. -/
theorem isScottSentence_infiniteSentence_empty :
    IsScottSentence (L := Language.empty) M Language.empty.infiniteSentence :=
  fun _ _ _ ↦ realize_infiniteSentence_empty_iff_nonempty_equiv

/-- Every countably infinite structure in `Language.empty` has parameterless $\Pi$-Scott rank
equal to `2`. -/
@[simp, grind =]
theorem piScottRank_empty_of_infinite :
    piScottRank (L := Language.empty) M = 2 :=
  (piScottRank_eq_two_and_sigmaScottRank_eq_three_of_infinite
    ⟨Language.empty.infiniteSentence,
      isScottSentence_infiniteSentence_empty M,
      Language.isInfPi_infiniteSentence Language.empty⟩).1

/-- Every countably infinite structure in `Language.empty` has parameterless $\Sigma$-Scott rank
equal to `3`. -/
@[simp, grind =]
theorem sigmaScottRank_empty_of_infinite :
    sigmaScottRank (L := Language.empty) M = 3 :=
  (piScottRank_eq_two_and_sigmaScottRank_eq_three_of_infinite
    ⟨Language.empty.infiniteSentence,
      isScottSentence_infiniteSentence_empty M,
      Language.isInfPi_infiniteSentence Language.empty⟩).2

end InfinitePureSet

section CountableDLO

variable (M : Type w) [Language.order.Structure M] [M ⊨ Language.order.dlo]
  [Nonempty M] [Countable M]

/-- For any countable nonempty dense linear order without endpoints `M`, `nonemptyDloSentence` is
a Scott sentence of `M`. -/
theorem isScottSentence_nonemptyDloSentence :
    IsScottSentence (L := Language.order) M nonemptyDloSentence :=
  fun _ _ _ ↦ realize_nonemptyDloSentence_iff_nonempty_equiv

private theorem infinite_of_countable_dlo : Infinite M := by
  let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
  have hQ : SentenceInf.Realize nonemptyDloSentence ℚ :=
    realize_nonemptyDloSentence_iff.mpr ⟨inferInstance, inferInstance⟩
  obtain ⟨e⟩ := (isScottSentence_nonemptyDloSentence M ℚ).mp hQ
  exact Infinite.of_injective e.symm e.symm.injective

/-- Every countable nonempty dense linear order without endpoints has parameterless $\Pi$-Scott
rank equal to `2`. -/
@[simp, grind =]
theorem piScottRank_of_dlo :
    piScottRank (L := Language.order) M = 2 := by
  have : Infinite M := infinite_of_countable_dlo M
  exact (piScottRank_eq_two_and_sigmaScottRank_eq_three_of_infinite
    ⟨nonemptyDloSentence, isScottSentence_nonemptyDloSentence M,
      isInfPi_nonemptyDloSentence⟩).1

/-- Every countable nonempty dense linear order without endpoints has parameterless $\Sigma$-Scott
rank equal to `3`. -/
@[simp, grind =]
theorem sigmaScottRank_of_dlo :
    sigmaScottRank (L := Language.order) M = 3 := by
  have : Infinite M := infinite_of_countable_dlo M
  exact (piScottRank_eq_two_and_sigmaScottRank_eq_three_of_infinite
    ⟨nonemptyDloSentence, isScottSentence_nonemptyDloSentence M,
      isInfPi_nonemptyDloSentence⟩).2

end CountableDLO

end TauCeti

namespace SimpleGraph.HasExtensionProperty

open FirstOrder FirstOrder.Language TauCeti

/-- Every simple graph with the extension property has an infinite vertex carrier: for any finite
vertex set `t`, the extension property produces a vertex outside `t`. -/
private theorem infinite_of_hasExtensionProperty {V : Type w} {G : SimpleGraph V}
    (hG : G.HasExtensionProperty) : Infinite V := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  let _ := Fintype.ofFinite V
  obtain ⟨z, hzt, -⟩ :=
    SimpleGraph.hasExtensionProperty_def.mp hG ∅ Finset.univ (Finset.disjoint_empty_left _)
  exact hzt (Finset.mem_univ z)

variable {V : Type w} [Countable V] {G : SimpleGraph V}

/-- For any countable simple graph `G` with the extension property, `randomGraphSentence` is a
Scott sentence of `G.structure`. -/
theorem isScottSentence_randomGraphSentence (hG : G.HasExtensionProperty) :
    let := G.structure
    IsScottSentence (L := Language.graph) V randomGraphSentence := by
  let := G.structure
  exact fun _ _ _ ↦ hG.realize_randomGraphSentence_iff_nonempty_equiv

/-- Every countable simple graph `G` with the extension property has parameterless $\Pi$-Scott
rank equal to `2`. -/
theorem piScottRank_eq_two (hG : G.HasExtensionProperty) :
    let := G.structure
    piScottRank (L := Language.graph) V = 2 := by
  let := G.structure
  have : Infinite V := infinite_of_hasExtensionProperty hG
  exact (piScottRank_eq_two_and_sigmaScottRank_eq_three_of_infinite
    ⟨randomGraphSentence, hG.isScottSentence_randomGraphSentence,
      isInfPi_randomGraphSentence⟩).1

/-- Every countable simple graph `G` with the extension property has parameterless $\Sigma$-Scott
rank equal to `3`. -/
theorem sigmaScottRank_eq_three (hG : G.HasExtensionProperty) :
    let := G.structure
    sigmaScottRank (L := Language.graph) V = 3 := by
  let := G.structure
  have : Infinite V := infinite_of_hasExtensionProperty hG
  exact (piScottRank_eq_two_and_sigmaScottRank_eq_three_of_infinite
    ⟨randomGraphSentence, hG.isScottSentence_randomGraphSentence,
      isInfPi_randomGraphSentence⟩).2

end SimpleGraph.HasExtensionProperty

namespace TauCeti

open FirstOrder FirstOrder.Language

/-- The Rado graph on `ℕ` has parameterless $\Pi$-Scott rank equal to `2`. -/
@[simp, grind =]
theorem piScottRank_radoGraph :
    (let := radoGraph.structure; piScottRank (L := Language.graph) ℕ) = 2 :=
  hasExtensionProperty_radoGraph.piScottRank_eq_two

/-- The Rado graph on `ℕ` has parameterless $\Sigma$-Scott rank equal to `3`. -/
@[simp, grind =]
theorem sigmaScottRank_radoGraph :
    (let := radoGraph.structure; sigmaScottRank (L := Language.graph) ℕ) = 3 :=
  hasExtensionProperty_radoGraph.sigmaScottRank_eq_three

end TauCeti
