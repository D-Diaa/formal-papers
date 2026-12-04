module

public import PaperLib.GroupTheory.GroupAction.BaseControlling.Basic
public import PaperLib.RepresentationTheory.CharacterTable.Constituents
public import Mathlib.Combinatorics.SimpleGraph.Diam
import TauCeti.RepresentationTheory.CharacterTable.VirtualCharacter
import TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity

/-!
# The Külshammer Graph, Character Pairings, and Group Invariance

This module defines the **Külshammer graph** `kulshammerGraph k H`
(`PaperLib.Subgroup.kulshammerGraph`) on the set `TauCeti.irreducibleCharacters k H` of
irreducible `k`-characters of a subgroup `H ≤ G` of a finite group `G`, together with canonical
degree-one
character vertices, character-pairing and Hermitian inner-product characterizations of adjacency,
functoriality under group isomorphisms, conjugation invariance, basepoint independence for
transitive point stabilizers, and boundary and disconnectedness benchmarks.

## Main declarations

* `PaperLib.KulshammerGraph.trivialIrreducibleCharacter`: the trivial irreducible character `1_G` in
  `TauCeti.irreducibleCharacters k G`.
* `PaperLib.KulshammerGraph.linearIrreducibleCharacter`: the degree-one irreducible character in
  `TauCeti.irreducibleCharacters k G` attached to `χ : G →* kˣ`.
* `PaperLib.MulAction.pmOneIrreducibleCharacter`: the sign-type irreducible character in
  `TauCeti.irreducibleCharacters k G` attached to `ϕ : G →* ℤˣ`.
* `PaperLib.IrreducibleCharacters.toClassFunction`,
  `PaperLib.IrreducibleCharacters.exists_simple_fdRep`: class-function bundling and simple `FDRep`
  realization of an irreducible character.
* `PaperLib.Subgroup.indIrreducibleCharacter`,
  `PaperLib.Subgroup.indClassFun_eq_character_indFDRep`,
  `PaperLib.Subgroup.exists_simple_fdRep_indIrreducibleCharacter`: induced class function of an
  irreducible subgroup character and its identification with `(TauCeti.indFDRep V).character`.
* `PaperLib.Subgroup.kulshammerGraph`: the simple graph on `TauCeti.irreducibleCharacters k H` in
  which
  distinct `α ≠ β` are adjacent iff `H.indClassFun α.1` and `H.indClassFun β.1` share an
  irreducible constituent in `TauCeti.irreducibleCharacters k G`.
* `PaperLib.Subgroup.kulshammerGraph_adj_iff_fintype`,
  `PaperLib.Subgroup.kulshammerGraph_adj_iff_characterPairing`,
  `PaperLib.Subgroup.kulshammerGraph_adj_iff_hermitianPairing`: constituent, bilinear
  `characterPairing`,
  and complex `hermitianPairing` characterizations of adjacency.
* `PaperLib.MulEquiv.irreducibleCharactersEquiv`, `PaperLib.Subgroup.kulshammerGraphIsoOfMulEquiv`,
  `PaperLib.Subgroup.kulshammerGraphIsoConj`,
  `PaperLib.MulAction.kulshammerGraphIsoStabilizer`: transport of
  irreducible characters and Külshammer graph isomorphisms across group equivalences, inner
  conjugation, and transitive point stabilizers, preserving `diam` and canonical distances.
* `PaperLib.KulshammerGraph.uniqueIrreducibleCharactersOfSubsingleton`,
  `PaperLib.KulshammerGraph.subsingleton_irreducibleCharacters`,
  `PaperLib.Subgroup.bot_kulshammerGraph_connected`,
  `PaperLib.Subgroup.diam_bot_kulshammerGraph`, `PaperLib.Subgroup.top_kulshammerGraph_eq_bot`,
  `PaperLib.Subgroup.not_connected_top_kulshammerGraph`,
  `PaperLib.Subgroup.kulshammerGraph_eq_bot_of_le_center`,
  `PaperLib.Subgroup.not_connected_kulshammerGraph_of_le_center`,
  `PaperLib.Subgroup.dihedralTwo_zpowers_sr_kulshammerGraph_disconnected`: boundary cases `H = ⊥`
  and
  `H = ⊤`, central subgroup disconnectedness, and the `(DihedralGroup 2, C₂)` disconnected witness.
-/

public section

universe u v w

namespace PaperLib

/-! ### Section 1: Canonical Irreducible Character Vertices and `FDRep` Realization -/

namespace KulshammerGraph

section CanonicalVertices

/-- The trivial irreducible character `1_G` (`g ↦ 1`) of a group `G` over a field `k`, bundled as
an element of `TauCeti.irreducibleCharacters k G`. -/
def trivialIrreducibleCharacter (k : Type u) (G : Type v) [Field k] [Group G] :
    TauCeti.irreducibleCharacters k G :=
  ⟨1, by
    have hchar : (Representation.ofLinearCharacter (1 : G →* kˣ)).character = (1 : G → k) :=
      funext fun g ↦ by simp
    exact hchar ▸ TauCeti.character_mem_irreducibleCharacters
      (Representation.ofLinearCharacter (1 : G →* kˣ))⟩

theorem trivialIrreducibleCharacter_def (k : Type u) (G : Type v) [Field k] [Group G] :
    (trivialIrreducibleCharacter k G).1 = 1 := by
  rfl

@[simp, grind =]
theorem coe_trivialIrreducibleCharacter (k : Type u) (G : Type v) [Field k] [Group G] :
    (trivialIrreducibleCharacter k G : G → k) = 1 := by
  rfl

@[simp, grind =]
theorem trivialIrreducibleCharacter_apply (k : Type u) (G : Type v) [Field k] [Group G] (g : G) :
    (trivialIrreducibleCharacter k G).1 g = 1 := by
  rfl

/-- The degree-one irreducible character `g ↦ (χ g : k)` attached to a multiplicative character
`χ : G →* kˣ`, bundled in `TauCeti.irreducibleCharacters k G`. -/
def linearIrreducibleCharacter {k : Type u} {G : Type v} [Field k] [Group G] (χ : G →* kˣ) :
    TauCeti.irreducibleCharacters k G :=
  ⟨fun g ↦ (χ g : k), by
    have hchar : (Representation.ofLinearCharacter χ).character = fun g ↦ (χ g : k) :=
      funext (Representation.char_ofLinearCharacter χ)
    exact hchar ▸ TauCeti.character_mem_irreducibleCharacters (Representation.ofLinearCharacter χ)⟩

theorem linearIrreducibleCharacter_def {k : Type u} {G : Type v} [Field k] [Group G]
    (χ : G →* kˣ) :
    (linearIrreducibleCharacter χ).1 = fun g ↦ (χ g : k) := by
  rfl

@[simp, grind =]
theorem linearIrreducibleCharacter_apply {k : Type u} {G : Type v} [Field k] [Group G]
    (χ : G →* kˣ) (g : G) :
    (linearIrreducibleCharacter χ).1 g = (χ g : k) := by
  rfl

@[simp]
theorem linearIrreducibleCharacter_one {k : Type u} {G : Type v} [Field k] [Group G] :
    linearIrreducibleCharacter (1 : G →* kˣ) = trivialIrreducibleCharacter k G := by
  exact Subtype.ext (funext fun _ ↦ Units.val_one)

end CanonicalVertices

end KulshammerGraph

namespace IrreducibleCharacters

section ClassFunctionAndFDRep

/-- Every `α : TauCeti.irreducibleCharacters k G` is conjugation-invariant and therefore defines an
element of `TauCeti.ClassFunction k G`. -/
def toClassFunction {k : Type u} {G : Type v} [Field k] [Group G]
    (α : TauCeti.irreducibleCharacters k G) : TauCeti.ClassFunction k G :=
  ⟨α.1, TauCeti.mem_classFunction_of_mem_irreducibleCharacters α.2⟩

theorem toClassFunction_def {k : Type u} {G : Type v} [Field k] [Group G]
    (α : TauCeti.irreducibleCharacters k G) :
    (toClassFunction α).1 = α.1 := by
  rfl

@[simp, grind =]
theorem toClassFunction_apply {k : Type u} {G : Type v} [Field k] [Group G]
    (α : TauCeti.irreducibleCharacters k G) (g : G) :
    (toClassFunction α).1 g = α.1 g := by
  rfl

/-- Every `α : TauCeti.irreducibleCharacters k G` is afforded by a simple object of `FDRep k G`. -/
theorem exists_simple_fdRep {k : Type u} {G : Type v} [Field k] [Group G]
    (α : TauCeti.irreducibleCharacters k G) :
    ∃ V : FDRep k G, CategoryTheory.Simple V ∧ V.character = α.1 := by
  obtain ⟨n, ρ, hρ, hchar⟩ := TauCeti.mem_irreducibleCharacters_iff.mp α.2
  refine ⟨FDRep.of ρ, (FDRep.simple_iff_isIrreducible (FDRep.of ρ)).mpr ?_, hchar⟩
  rw [FDRep.of_ρ']
  exact hρ

end ClassFunctionAndFDRep

end IrreducibleCharacters

namespace MulAction

open _root_.MulAction

section PmOneVertex

/-- The sign-type degree-one irreducible character `g ↦ ((ϕ g : ℤ) : k)` attached to a homomorphism
`ϕ : G →* ℤˣ`, bundled as a vertex in `TauCeti.irreducibleCharacters k G`. -/
def pmOneIrreducibleCharacter (k : Type u) {G : Type v} [Field k] [Group G] (ϕ : G →* ℤˣ) :
    TauCeti.irreducibleCharacters k G :=
  ⟨(pmOneClassFunction k ϕ).1, by
    have _ : (pmOneRepresentation k ϕ).IsIrreducible :=
      isIrreducible_pmOneRepresentation k ϕ
    have hchar : (pmOneRepresentation k ϕ).character =
      (pmOneClassFunction k ϕ).1 :=
      funext fun g ↦
        (TauCeti.ClassFunction.ofCharacter_apply
          (pmOneRepresentation k ϕ) g).symm.trans
          (congrArg (fun f : TauCeti.ClassFunction k G ↦ f.1 g)
            (ofCharacter_pmOneRepresentation k ϕ))
    exact hchar ▸ TauCeti.character_mem_irreducibleCharacters
      (pmOneRepresentation k ϕ)⟩

theorem pmOneIrreducibleCharacter_def (k : Type u) {G : Type v} [Field k] [Group G]
    (ϕ : G →* ℤˣ) :
    (pmOneIrreducibleCharacter k ϕ).1 = (pmOneClassFunction k ϕ).1 := by
  rfl

@[simp, grind =]
theorem coe_pmOneIrreducibleCharacter (k : Type u) {G : Type v} [Field k] [Group G]
    (ϕ : G →* ℤˣ) :
    (pmOneIrreducibleCharacter k ϕ : G → k) = (pmOneClassFunction k ϕ).1 := by
  rfl

@[simp, grind =]
theorem pmOneIrreducibleCharacter_apply (k : Type u) {G : Type v} [Field k] [Group G]
    (ϕ : G →* ℤˣ) (g : G) :
    (pmOneIrreducibleCharacter k ϕ).1 g = ((ϕ g : ℤ) : k) := by
  rfl

@[simp]
theorem pmOneIrreducibleCharacter_one (k : Type u) (G : Type v) [Field k] [Group G] :
    pmOneIrreducibleCharacter k (1 : G →* ℤˣ) =
      KulshammerGraph.trivialIrreducibleCharacter k G := by
  exact Subtype.ext (funext fun _ ↦ by simp)

@[simp]
theorem toClassFunction_pmOneIrreducibleCharacter (k : Type u) {G : Type v} [Field k] [Group G]
    (ϕ : G →* ℤˣ) :
    IrreducibleCharacters.toClassFunction (pmOneIrreducibleCharacter k ϕ) =
      pmOneClassFunction k ϕ := by
  exact Subtype.ext rfl

end PmOneVertex

end MulAction

/-! ### Section 2: Induced Irreducible Characters and the Külshammer Graph -/

namespace Subgroup

section IndIrreducibleCharacter

/-- Class function on `G` induced from an irreducible character `α` of a finite-index subgroup
`H ≤ G`. -/
noncomputable def indIrreducibleCharacter {k : Type u} {G : Type v} [Field k] [Group G]
    (H : _root_.Subgroup G) [H.FiniteIndex] (α : TauCeti.irreducibleCharacters k H) :
    TauCeti.ClassFunction k G :=
  H.indClassFunction (IrreducibleCharacters.toClassFunction α)

theorem indIrreducibleCharacter_def {k : Type u} {G : Type v} [Field k] [Group G]
    (H : _root_.Subgroup G) [H.FiniteIndex] (α : TauCeti.irreducibleCharacters k H) :
    indIrreducibleCharacter H α =
      H.indClassFunction (IrreducibleCharacters.toClassFunction α) := by
  rfl

@[simp, grind =]
theorem indIrreducibleCharacter_apply {k : Type u} {G : Type v} [Field k] [Group G]
    (H : _root_.Subgroup G) [H.FiniteIndex] (α : TauCeti.irreducibleCharacters k H) (g : G) :
    (indIrreducibleCharacter H α).1 g = H.indClassFun α.1 g := by
  rw [indIrreducibleCharacter_def, _root_.Subgroup.indClassFunction_apply,
    IrreducibleCharacters.toClassFunction_def]

/-- If `V : FDRep k H` affords `α : TauCeti.irreducibleCharacters k H`, then `H.indClassFun α.1`
coincides with the character of `TauCeti.indFDRep V`. -/
theorem indClassFun_eq_character_indFDRep {k : Type u} {G : Type v} [Field k] [Group G]
    (H : _root_.Subgroup G) [H.FiniteIndex] {α : TauCeti.irreducibleCharacters k H} {V : FDRep k H}
    (hV : V.character = α.1) :
    H.indClassFun α.1 = (TauCeti.indFDRep (k := k) (G := G) V).character := by
  rw [← hV, _root_.Subgroup.indClassFun_ofFDRep_character]

/-- Every `α : TauCeti.irreducibleCharacters k H` is afforded by a simple `V : FDRep k H` whose
induced representation `TauCeti.indFDRep V` has class function `indIrreducibleCharacter H α`. -/
theorem exists_simple_fdRep_indIrreducibleCharacter {k : Type u} {G : Type v} [Field k] [Group G]
    (H : _root_.Subgroup G) [H.FiniteIndex] (α : TauCeti.irreducibleCharacters k H) :
    ∃ V : FDRep k H,
      CategoryTheory.Simple V ∧
        V.character = α.1 ∧
        indIrreducibleCharacter H α =
          TauCeti.ClassFunction.ofFDRep (TauCeti.indFDRep (k := k) (G := G) V) := by
  obtain ⟨V, hsimple, hchar⟩ := IrreducibleCharacters.exists_simple_fdRep α
  refine ⟨V, hsimple, hchar, Subtype.ext (funext fun g ↦ ?_)⟩
  rw [indIrreducibleCharacter_apply, indClassFun_eq_character_indFDRep H hchar,
    TauCeti.ClassFunction.ofFDRep_apply]

end IndIrreducibleCharacter

section KulshammerGraphDef

/-- The **Külshammer graph** `kulshammerGraph k H` of a subgroup `H` of a finite group `G` over a
field `k`: vertices are `TauCeti.irreducibleCharacters k H`, and distinct
vertices `α ≠ β` are adjacent iff `H.indClassFun α.1` and `H.indClassFun β.1` share an irreducible
constituent in `TauCeti.irreducibleCharacters k G`. -/
noncomputable def kulshammerGraph (k : Type u) {G : Type v} [Field k] [Group G]
    [Finite G] (H : _root_.Subgroup G) : SimpleGraph (TauCeti.irreducibleCharacters k H) where
  Adj α β :=
    α ≠ β ∧
      let _ : Fintype G := Fintype.ofFinite G
      (TauCeti.irreducibleConstituents k (H.indClassFun α.1) ∩
        TauCeti.irreducibleConstituents k (H.indClassFun β.1)).Nonempty
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by
    dsimp only
    let _ : Fintype G := Fintype.ofFinite G
    exact Set.inter_comm _ _ ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem kulshammerGraph_adj_def (k : Type u) {G : Type v} [Field k] [Group G]
    [Finite G] (H : _root_.Subgroup G) (α β : TauCeti.irreducibleCharacters k H) :
    (kulshammerGraph k H).Adj α β ↔
      α ≠ β ∧
        let _ : Fintype G := Fintype.ofFinite G
        (TauCeti.irreducibleConstituents k (H.indClassFun α.1) ∩
          TauCeti.irreducibleConstituents k (H.indClassFun β.1)).Nonempty := by
  rfl

end KulshammerGraphDef

section AdjacencyCharacterizations

/-- Under an explicit `[Fintype G]` instance over a field `k` of characteristic zero, `α` and `β`
are adjacent in `kulshammerGraph k H` iff `α ≠ β` and `H.indClassFun α.1` and `H.indClassFun β.1`
share a constituent in `TauCeti.irreducibleConstituents` computed with that `Fintype G` instance. -/
@[grind =]
theorem kulshammerGraph_adj_iff_fintype {k : Type u} {G : Type v} [Field k] [Group G]
    [Fintype G] (H : _root_.Subgroup G) (α β : TauCeti.irreducibleCharacters k H) :
    (kulshammerGraph k H).Adj α β ↔
      α ≠ β ∧
        ∃ ψ, ψ ∈ TauCeti.irreducibleConstituents k (H.indClassFun α.1) ∧
          ψ ∈ TauCeti.irreducibleConstituents k (H.indClassFun β.1) := by
  rw [kulshammerGraph_adj_def]
  have hfin : Fintype.ofFinite G = ‹Fintype G› := Subsingleton.elim _ _
  dsimp only
  rw [hfin]
  rfl

private lemma characterPairing_ofFDRep_ne_zero_iff_constituents {k : Type u} {G : Type v}
    [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G] (V₁ V₂ : FDRep k G) :
    TauCeti.ClassFunction.characterPairing
        (TauCeti.ClassFunction.ofFDRep V₁) (TauCeti.ClassFunction.ofFDRep V₂) ≠ 0 ↔
      ∃ ψ, ψ ∈ TauCeti.irreducibleConstituents k V₁.character ∧
        ψ ∈ TauCeti.irreducibleConstituents k V₂.character := by
  let _ : Invertible (Nat.card G : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let m₁ : Fin (Nat.card (ConjClasses G)) → ℕ := fun i ↦
    Module.finrank k (Representation.IntertwiningMap V₁.ρ (TauCeti.irreducibleRepresentation k i))
  let m₂ : Fin (Nat.card (ConjClasses G)) → ℕ := fun i ↦
    Module.finrank k (Representation.IntertwiningMap V₂.ρ (TauCeti.irreducibleRepresentation k i))
  have hexp₁ : ((TauCeti.ClassFunction.ofFDRep V₁ : TauCeti.ClassFunction k G) : G → k) =
      ∑ i, ((m₁ i : ℤ) : k) • TauCeti.irreducibleCharacter k i := by
    have h := TauCeti.character_eq_sum_nsmul_irreducibleCharacter V₁
    have hcoe : ((TauCeti.ClassFunction.ofFDRep V₁ : TauCeti.ClassFunction k G) : G → k) =
        V₁.character := funext (TauCeti.ClassFunction.ofFDRep_apply V₁)
    rw [hcoe, h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Int.cast_natCast, Nat.cast_smul_eq_nsmul]
  have hexp₂ : ((TauCeti.ClassFunction.ofFDRep V₂ : TauCeti.ClassFunction k G) : G → k) =
      ∑ i, ((m₂ i : ℤ) : k) • TauCeti.irreducibleCharacter k i := by
    have h := TauCeti.character_eq_sum_nsmul_irreducibleCharacter V₂
    have hcoe : ((TauCeti.ClassFunction.ofFDRep V₂ : TauCeti.ClassFunction k G) : G → k) =
        V₂.character := funext (TauCeti.ClassFunction.ofFDRep_apply V₂)
    rw [hcoe, h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Int.cast_natCast, Nat.cast_smul_eq_nsmul]
  have hpair := TauCeti.characterPairing_eq_intCast_sum hexp₁ hexp₂
  have hpair_nat : TauCeti.ClassFunction.characterPairing
      (TauCeti.ClassFunction.ofFDRep V₁) (TauCeti.ClassFunction.ofFDRep V₂) =
      ((∑ i, m₁ i * m₂ i : ℕ) : k) := by
    rw [hpair]
    norm_cast
  have hmem_iff (V : FDRep k G) (i : Fin (Nat.card (ConjClasses G))) :
      TauCeti.irreducibleCharacter k i ∈ TauCeti.irreducibleConstituents k V.character ↔
        Module.finrank k
          (Representation.IntertwiningMap V.ρ (TauCeti.irreducibleRepresentation k i)) ≠ 0 := by
    rw [TauCeti.mem_irreducibleConstituents_character_iff V (TauCeti.irreducibleCharacter_mem k i)]
    have hcf : (⟨TauCeti.irreducibleCharacter k i,
        TauCeti.mem_classFunction_of_mem_irreducibleCharacters
          (TauCeti.irreducibleCharacter_mem k i)⟩ : TauCeti.ClassFunction k G) =
        TauCeti.ClassFunction.ofCharacter (TauCeti.irreducibleRepresentation k i) := by
      ext g
      simp
    have hV : TauCeti.ClassFunction.ofFDRep V = TauCeti.ClassFunction.ofCharacter V.ρ := by
      ext g
      simp
    rw [hcf, hV, TauCeti.ClassFunction.characterPairing_symm,
      TauCeti.ClassFunction.characterPairing_ofCharacter_eq_finrank, ne_eq, Nat.cast_eq_zero]
  rw [hpair_nat, ne_eq, Nat.cast_eq_zero, Finset.sum_eq_zero_iff]
  push Not
  constructor
  · rintro ⟨i, _, hi⟩
    rw [mul_ne_zero_iff] at hi
    exact ⟨TauCeti.irreducibleCharacter k i, (hmem_iff V₁ i).mpr hi.1, (hmem_iff V₂ i).mpr hi.2⟩
  · rintro ⟨ψ, hψ₁, hψ₂⟩
    obtain ⟨i, rfl⟩ := TauCeti.exists_irreducibleCharacter_eq k
      (TauCeti.irreducibleConstituents_subset_irreducibleCharacters _ hψ₁)
    exact ⟨i, Finset.mem_univ i, mul_ne_zero ((hmem_iff V₁ i).mp hψ₁) ((hmem_iff V₂ i).mp hψ₂)⟩

/-- Over an algebraically closed field `k` of characteristic zero, two vertices `α, β` of
`kulshammerGraph k H` are adjacent if and only if `α ≠ β` and the normalized bilinear character
pairing of `indIrreducibleCharacter H α` and `indIrreducibleCharacter H β` is nonzero. -/
theorem kulshammerGraph_adj_iff_characterPairing {k : Type u} {G : Type v} [Field k]
    [IsAlgClosed k] [CharZero k] [Group G] [Fintype G] (H : _root_.Subgroup G)
    (α β : TauCeti.irreducibleCharacters k H) :
    (kulshammerGraph k H).Adj α β ↔
      α ≠ β ∧
        TauCeti.ClassFunction.characterPairing
          (indIrreducibleCharacter H α) (indIrreducibleCharacter H β) ≠ 0 := by
  obtain ⟨V₁, -, hchar₁, hcf₁⟩ := exists_simple_fdRep_indIrreducibleCharacter H α
  obtain ⟨V₂, -, hchar₂, hcf₂⟩ := exists_simple_fdRep_indIrreducibleCharacter H β
  rw [kulshammerGraph_adj_iff_fintype, hcf₁, hcf₂,
    indClassFun_eq_character_indFDRep H hchar₁, indClassFun_eq_character_indFDRep H hchar₂,
    characterPairing_ofFDRep_ne_zero_iff_constituents]

/-- Over `ℂ`, the normalized Hermitian inner product of two induced irreducible characters equals
their bilinear `characterPairing`. -/
theorem hermitianPairing_indIrreducibleCharacter_eq_characterPairing {G : Type v} [Group G]
    [Fintype G] (H : _root_.Subgroup G) (α β : TauCeti.irreducibleCharacters ℂ H) :
    ClassFunction.hermitianPairing
      (indIrreducibleCharacter H α) (indIrreducibleCharacter H β) =
    TauCeti.ClassFunction.characterPairing
      (indIrreducibleCharacter H α) (indIrreducibleCharacter H β) := by
  obtain ⟨V₂, -, hchar₂, -⟩ := exists_simple_fdRep_indIrreducibleCharacter H β
  rw [ClassFunction.hermitianPairing_apply, TauCeti.ClassFunction.characterPairing_apply]
  congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  congr 1
  rw [indIrreducibleCharacter_apply, indIrreducibleCharacter_apply,
    indClassFun_eq_character_indFDRep H hchar₂]
  exact FDRep.conj_char (TauCeti.indFDRep V₂) g

/-- Over `ℂ`, two vertices `α, β` of `kulshammerGraph ℂ H` are adjacent if and only if `α ≠ β` and
the normalized Hermitian inner product `hermitianPairing (indIrreducibleCharacter H α)
(indIrreducibleCharacter H β)` is nonzero. -/
theorem kulshammerGraph_adj_iff_hermitianPairing {G : Type v} [Group G] [Fintype G]
    (H : _root_.Subgroup G) (α β : TauCeti.irreducibleCharacters ℂ H) :
    (kulshammerGraph ℂ H).Adj α β ↔
      α ≠ β ∧
        ClassFunction.hermitianPairing
          (indIrreducibleCharacter H α) (indIrreducibleCharacter H β) ≠ 0 := by
  rw [hermitianPairing_indIrreducibleCharacter_eq_characterPairing,
    kulshammerGraph_adj_iff_characterPairing]

end AdjacencyCharacterizations

end Subgroup

/-! ### Section 3: Group Isomorphism, Conjugation, and Transitive Stabilizer Invariance -/

namespace MulEquiv

section IrreducibleCharactersEquiv

private lemma mem_irreducibleCharacters_comp_symm {k : Type u} {H₁ : Type v} {H₂ : Type w}
    [Field k] [Group H₁] [Group H₂] (e : H₁ ≃* H₂) {f : H₁ → k}
    (hf : f ∈ TauCeti.irreducibleCharacters k H₁) :
    f ∘ e.symm ∈ TauCeti.irreducibleCharacters k H₂ := by
  obtain ⟨n, ρ, hρ, rfl⟩ := TauCeti.mem_irreducibleCharacters_iff.mp hf
  exact TauCeti.mem_irreducibleCharacters_iff.mpr
    ⟨n, ρ.comp e.symm.toMonoidHom, (e.symm.isIrreducible_comp_equiv_iff ρ).mpr hρ, rfl⟩

/-- Canonical bijection between `TauCeti.irreducibleCharacters k H₁` and
`TauCeti.irreducibleCharacters k H₂` induced by a group isomorphism `e : H₁ ≃* H₂`, sending
`α ↦ α ∘ e.symm`. -/
def irreducibleCharactersEquiv (k : Type u) {H₁ : Type v} {H₂ : Type w} [Field k]
    [Group H₁] [Group H₂] (e : H₁ ≃* H₂) :
    TauCeti.irreducibleCharacters k H₁ ≃ TauCeti.irreducibleCharacters k H₂ where
  toFun α := ⟨α.1 ∘ e.symm, mem_irreducibleCharacters_comp_symm e α.2⟩
  invFun β := ⟨β.1 ∘ e, mem_irreducibleCharacters_comp_symm e.symm β.2⟩
  left_inv α := Subtype.ext (funext fun x ↦ by simp)
  right_inv β := Subtype.ext (funext fun y ↦ by simp)

theorem irreducibleCharactersEquiv_def (k : Type u) {H₁ : Type v} {H₂ : Type w} [Field k]
    [Group H₁] [Group H₂] (e : H₁ ≃* H₂) (α : TauCeti.irreducibleCharacters k H₁) :
    (MulEquiv.irreducibleCharactersEquiv k e α).1 = α.1 ∘ e.symm := by
  rfl

@[simp, grind =]
theorem irreducibleCharactersEquiv_apply (k : Type u) {H₁ : Type v} {H₂ : Type w} [Field k]
    [Group H₁] [Group H₂] (e : H₁ ≃* H₂) (α : TauCeti.irreducibleCharacters k H₁) (x : H₂) :
    (MulEquiv.irreducibleCharactersEquiv k e α).1 x = α.1 (e.symm x) := by
  rfl

@[simp, grind =]
theorem irreducibleCharactersEquiv_symm (k : Type u) {H₁ : Type v} {H₂ : Type w} [Field k]
    [Group H₁] [Group H₂] (e : H₁ ≃* H₂) :
    (MulEquiv.irreducibleCharactersEquiv k e).symm = irreducibleCharactersEquiv k e.symm := by
  rfl

theorem irreducibleCharactersEquiv_symm_apply (k : Type u) {H₁ : Type v} {H₂ : Type w} [Field k]
    [Group H₁] [Group H₂] (e : H₁ ≃* H₂) (β : TauCeti.irreducibleCharacters k H₂) (x : H₁) :
    ((MulEquiv.irreducibleCharactersEquiv k e).symm β).1 x = β.1 (e x) := by
  rfl

@[simp]
theorem irreducibleCharactersEquiv_refl (k : Type u) (H : Type v) [Field k] [Group H] :
    irreducibleCharactersEquiv k (_root_.MulEquiv.refl H) = Equiv.refl _ := by
  exact Equiv.ext fun _ ↦ Subtype.ext rfl

theorem irreducibleCharactersEquiv_trans (k : Type u) {H₁ : Type v} {H₂ : Type w} {H₃ : Type*}
    [Field k] [Group H₁] [Group H₂] [Group H₃] (e₁ : H₁ ≃* H₂) (e₂ : H₂ ≃* H₃) :
    irreducibleCharactersEquiv k (e₁.trans e₂) =
      (MulEquiv.irreducibleCharactersEquiv k e₁).trans (MulEquiv.irreducibleCharactersEquiv k e₂)
        := by
  exact Equiv.ext fun _ ↦ Subtype.ext rfl

@[simp]
theorem irreducibleCharactersEquiv_trivialIrreducibleCharacter (k : Type u) {H₁ : Type v}
    {H₂ : Type w} [Field k] [Group H₁] [Group H₂] (e : H₁ ≃* H₂) :
    irreducibleCharactersEquiv k e (KulshammerGraph.trivialIrreducibleCharacter k H₁) =
      KulshammerGraph.trivialIrreducibleCharacter k H₂ := by
  exact Subtype.ext (funext fun _ ↦ rfl)

@[simp]
theorem irreducibleCharactersEquiv_linearIrreducibleCharacter (k : Type u) {H₁ : Type v}
    {H₂ : Type w} [Field k] [Group H₁] [Group H₂] (e : H₁ ≃* H₂) (χ : H₂ →* kˣ) :
    irreducibleCharactersEquiv k e
        (KulshammerGraph.linearIrreducibleCharacter (χ.comp (e : H₁ →* H₂))) =
      KulshammerGraph.linearIrreducibleCharacter χ := by
  exact Subtype.ext (funext fun x ↦ by simp)

@[simp]
theorem irreducibleCharactersEquiv_pmOneIrreducibleCharacter (k : Type u) {H₁ : Type v}
    {H₂ : Type w} [Field k] [Group H₁] [Group H₂] (e : H₁ ≃* H₂) (ϕ : H₂ →* ℤˣ) :
    irreducibleCharactersEquiv k e (MulAction.pmOneIrreducibleCharacter k (ϕ.comp (e : H₁ →* H₂))) =
      MulAction.pmOneIrreducibleCharacter k ϕ := by
  exact Subtype.ext (funext fun x ↦ by simp)

end IrreducibleCharactersEquiv

end MulEquiv

namespace Subgroup

section Invariance

private lemma simpleGraph_iso_ediam_eq {V₁ V₂ : Type*} {Γ₁ : SimpleGraph V₁} {Γ₂ : SimpleGraph V₂}
    (φ : Γ₁ ≃g Γ₂) :
    Γ₂.ediam = Γ₁.ediam := by
  apply le_antisymm
  · refine SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_
    rw [← φ.apply_symm_apply u, ← φ.apply_symm_apply v, φ.edist_eq]
    exact SimpleGraph.edist_le_ediam
  · refine SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_
    rw [← φ.edist_eq]
    exact SimpleGraph.edist_le_ediam

private lemma simpleGraph_iso_diam_eq {V₁ V₂ : Type*} {Γ₁ : SimpleGraph V₁} {Γ₂ : SimpleGraph V₂}
    (φ : Γ₁ ≃g Γ₂) :
    Γ₂.diam = Γ₁.diam :=
  congrArg ENat.toNat (simpleGraph_iso_ediam_eq φ)

/-- Canonical multiplicative equivalence `H ≃* H.map (e : G₁ →* G₂)` induced by
`e : G₁ ≃* G₂`. -/
def equivMapOfMulEquiv {G₁ : Type v} {G₂ : Type w} [Group G₁] [Group G₂] (e : G₁ ≃* G₂)
    (H : _root_.Subgroup G₁) : H ≃* H.map (e : G₁ →* G₂) where
  toFun x := ⟨e x.1, x.1, x.2, rfl⟩
  invFun y := ⟨e.symm y.1, by
    obtain ⟨u, hu, heu⟩ := y.2
    have heq : e.symm y.1 = u := e.injective (by simpa using heu.symm)
    rwa [heq]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_mul' x₁ x₂ := Subtype.ext (map_mul e x₁.1 x₂.1)

@[simp]
theorem coe_equivMapOfMulEquiv_apply {G₁ : Type v} {G₂ : Type w} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (H : _root_.Subgroup G₁) (x : H) :
    (equivMapOfMulEquiv e H x : G₂) = e x.1 := by
  rfl

@[simp]
theorem coe_equivMapOfMulEquiv_symm_apply {G₁ : Type v} {G₂ : Type w} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (H : _root_.Subgroup G₁) (y : H.map (e : G₁ →* G₂)) :
    ((equivMapOfMulEquiv e H).symm y : G₁) = e.symm y.1 := by
  rfl

private lemma indClassFun_map_mulEquiv_apply {k : Type u} {G₁ : Type v} {G₂ : Type w}
    [Field k] [Group G₁] [Finite G₁] [Group G₂] [Finite G₂] (e : G₁ ≃* G₂) (H : _root_.Subgroup G₁)
    (α : TauCeti.irreducibleCharacters k H) (x : G₂) :
    (H.map (e : G₁ →* G₂)).indClassFun
        (MulEquiv.irreducibleCharactersEquiv k (equivMapOfMulEquiv e H) α).1 x =
      H.indClassFun α.1 (e.symm x) := by
  classical
  let H' : _root_.Subgroup G₂ := H.map (e : G₁ →* G₂)
  let _ : Fintype (G₁ ⧸ H) := Fintype.ofFinite (G₁ ⧸ H)
  let _ : Fintype (G₂ ⧸ H') := Fintype.ofFinite (G₂ ⧸ H')
  let qEquiv : G₁ ⧸ H ≃ G₂ ⧸ H' :=
    { toFun := Quotient.map' e fun a b hab ↦ by
        rw [QuotientGroup.leftRel_apply] at hab ⊢
        refine ⟨a⁻¹ * b, hab, ?_⟩
        simp
      invFun := Quotient.map' e.symm fun a b hab ↦ by
        rw [QuotientGroup.leftRel_apply] at hab ⊢
        obtain ⟨u, huH, hue⟩ := hab
        have heq : (e.symm a)⁻¹ * e.symm b = u := by
          apply e.injective
          simpa using hue.symm
        rwa [heq]
      left_inv := fun q ↦ by
        induction q using Quotient.inductionOn' with
        | h g => exact Quotient.sound' (by simp)
      right_inv := fun q ↦ by
        induction q using Quotient.inductionOn' with
        | h g => exact Quotient.sound' (by simp) }
  have hconj' : ∀ y s : H',
      (MulEquiv.irreducibleCharactersEquiv k (equivMapOfMulEquiv e H) α).1 (s * y * s⁻¹) =
        (MulEquiv.irreducibleCharactersEquiv k (equivMapOfMulEquiv e H) α).1 y :=
    TauCeti.ClassFunction.mem_iff.mp
      (TauCeti.mem_classFunction_of_mem_irreducibleCharacters
        (MulEquiv.irreducibleCharactersEquiv k (equivMapOfMulEquiv e H) α).2)
  rw [Subgroup.indClassFun_apply, Subgroup.indClassFun_apply]
  have hfin₁ : Fintype.ofFinite (G₁ ⧸ H) = ‹Fintype (G₁ ⧸ H)› := Subsingleton.elim _ _
  have hfin₂ : Fintype.ofFinite (G₂ ⧸ H') = ‹Fintype (G₂ ⧸ H')› := Subsingleton.elim _ _
  simp_rw [← Function.indTerm_apply]
  rw [hfin₁, hfin₂, ← qEquiv.sum_comp]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hmk : (QuotientGroup.mk (qEquiv t).out : G₂ ⧸ H') = QuotientGroup.mk (e t.out) := by
    rw [QuotientGroup.out_eq']
    have ht : t = QuotientGroup.mk t.out := (QuotientGroup.out_eq' t).symm
    conv_lhs => rw [ht]
    rfl
  rw [Function.indTerm_eq_of_mk_eq_of_conj _ hconj' x _ (e t.out) hmk]
  have hmem_iff : (e t.out)⁻¹ * x * e t.out ∈ H' ↔ t.out⁻¹ * e.symm x * t.out ∈ H := by
    have hval : (e t.out)⁻¹ * x * e t.out = e (t.out⁻¹ * e.symm x * t.out) := by simp
    rw [hval]
    exact ⟨fun ⟨u, hu, heu⟩ ↦ e.injective heu ▸ hu, fun h ↦ ⟨_, h, rfl⟩⟩
  by_cases hm : t.out⁻¹ * e.symm x * t.out ∈ H
  · have hm' : (e t.out)⁻¹ * x * e t.out ∈ H' := hmem_iff.mpr hm
    rw [Function.indTerm_apply, Function.indTerm_apply, dite_eq_left hm', dite_eq_left hm,
      MulEquiv.irreducibleCharactersEquiv_apply]
    refine congrArg α.1 (Subtype.ext ?_)
    rw [coe_equivMapOfMulEquiv_symm_apply]
    simp
  · have hm' : (e t.out)⁻¹ * x * e t.out ∉ H' := mt hmem_iff.mp hm
    rw [Function.indTerm_apply, Function.indTerm_apply, dite_eq_right hm', dite_eq_right hm]

/-- Equality of subgroups `H₁ = H₂` induces a canonical isomorphism of Külshammer graphs
`kulshammerGraph k H₁ ≃g kulshammerGraph k H₂` acting via `MulEquiv.subgroupCongr`. -/
noncomputable def kulshammerGraphIsoOfEq (k : Type u) {G : Type v} [Field k]
    [Group G] [Finite G] {H₁ H₂ : _root_.Subgroup G} (h : H₁ = H₂) :
    kulshammerGraph k H₁ ≃g kulshammerGraph k H₂ where
  toEquiv := MulEquiv.irreducibleCharactersEquiv k (_root_.MulEquiv.subgroupCongr h)
  map_rel_iff' {α β} := by
    subst h
    have hrefl : _root_.MulEquiv.subgroupCongr (rfl : H₁ = H₁) = _root_.MulEquiv.refl H₁ := by
      ext x
      rfl
    simp [hrefl]

@[simp]
theorem kulshammerGraphIsoOfEq_apply (k : Type u) {G : Type v} [Field k] [Group G]
    [Finite G] {H₁ H₂ : _root_.Subgroup G} (h : H₁ = H₂) (α : TauCeti.irreducibleCharacters k H₁) :
    kulshammerGraphIsoOfEq k h α =
      MulEquiv.irreducibleCharactersEquiv k (_root_.MulEquiv.subgroupCongr h) α := by
  rfl

/-- A group isomorphism `e : G₁ ≃* G₂` between finite groups induces an isomorphism of Külshammer
graphs `kulshammerGraph k H ≃g kulshammerGraph k (H.map (e : G₁ →* G₂))`. -/
noncomputable def kulshammerGraphIsoOfMulEquiv (k : Type u) {G₁ : Type v} {G₂ : Type w}
    [Field k] [Group G₁] [Finite G₁] [Group G₂] [Finite G₂] (e : G₁ ≃* G₂)
    (H : _root_.Subgroup G₁) :
    kulshammerGraph k H ≃g kulshammerGraph k (H.map (e : G₁ →* G₂)) where
  toEquiv := MulEquiv.irreducibleCharactersEquiv k (equivMapOfMulEquiv e H)
  map_rel_iff' {α β} := by
    let _ : Fintype G₁ := Fintype.ofFinite G₁
    let _ : Fintype G₂ := Fintype.ofFinite G₂
    rw [kulshammerGraph_adj_iff_fintype, kulshammerGraph_adj_iff_fintype]
    refine and_congr
      (MulEquiv.irreducibleCharactersEquiv k (equivMapOfMulEquiv e H)).injective.ne_iff ?_
    have hcard : Nat.card G₂ = Nat.card G₁ := Nat.card_congr e.symm.toEquiv
    have hmem : ∀ (γ : TauCeti.irreducibleCharacters k H)
        (ψ : TauCeti.irreducibleCharacters k G₁),
        (MulEquiv.irreducibleCharactersEquiv k e ψ).1 ∈
          TauCeti.irreducibleConstituents k
            ((H.map (e : G₁ →* G₂)).indClassFun
              (MulEquiv.irreducibleCharactersEquiv k (equivMapOfMulEquiv e H) γ).1) ↔
        ψ.1 ∈ TauCeti.irreducibleConstituents k (H.indClassFun γ.1) := by
      intro γ ψ
      rw [TauCeti.mem_irreducibleConstituents_iff, TauCeti.mem_irreducibleConstituents_iff]
      simp only [(MulEquiv.irreducibleCharactersEquiv k e ψ).2, ψ.2, true_and, hcard]
      have hsum : (∑ g₂ : G₂,
          (H.map (e : G₁ →* G₂)).indClassFun
            (MulEquiv.irreducibleCharactersEquiv k (equivMapOfMulEquiv e H) γ).1 g₂ *
            (MulEquiv.irreducibleCharactersEquiv k e ψ).1 g₂⁻¹) =
          ∑ g₁ : G₁, H.indClassFun γ.1 g₁ * ψ.1 g₁⁻¹ := by
        refine Fintype.sum_equiv e.symm.toEquiv _ _ fun g₂ ↦ ?_
        rw [indClassFun_map_mulEquiv_apply, MulEquiv.irreducibleCharactersEquiv_apply, map_inv]
        rfl
      rw [hsum]
    constructor
    · rintro ⟨ψ₂, h₂α, h₂β⟩
      have hψ₂_irr : ψ₂ ∈ TauCeti.irreducibleCharacters k G₂ :=
        TauCeti.irreducibleConstituents_subset_irreducibleCharacters _ h₂α
      let ψ₁ : TauCeti.irreducibleCharacters k G₁ :=
        (MulEquiv.irreducibleCharactersEquiv k e).symm ⟨ψ₂, hψ₂_irr⟩
      have hψ₂_eq : (MulEquiv.irreducibleCharactersEquiv k e ψ₁).1 = ψ₂ :=
        congrArg Subtype.val
          ((MulEquiv.irreducibleCharactersEquiv k e).apply_symm_apply ⟨ψ₂, hψ₂_irr⟩)
      rw [← hψ₂_eq] at h₂α h₂β
      exact ⟨ψ₁.1, (hmem α ψ₁).mp h₂α, (hmem β ψ₁).mp h₂β⟩
    · rintro ⟨ψ₁, h₁α, h₁β⟩
      have hψ₁_irr : ψ₁ ∈ TauCeti.irreducibleCharacters k G₁ :=
        TauCeti.irreducibleConstituents_subset_irreducibleCharacters _ h₁α
      let ψ₁' : TauCeti.irreducibleCharacters k G₁ := ⟨ψ₁, hψ₁_irr⟩
      exact ⟨(MulEquiv.irreducibleCharactersEquiv k e ψ₁').1,
        (hmem α ψ₁').mpr h₁α, (hmem β ψ₁').mpr h₁β⟩

@[simp]
theorem kulshammerGraphIsoOfMulEquiv_apply (k : Type u) {G₁ : Type v} {G₂ : Type w}
    [Field k] [Group G₁] [Finite G₁] [Group G₂] [Finite G₂] (e : G₁ ≃* G₂)
    (H : _root_.Subgroup G₁) (α : TauCeti.irreducibleCharacters k H) :
    kulshammerGraphIsoOfMulEquiv k e H α =
      MulEquiv.irreducibleCharactersEquiv k (equivMapOfMulEquiv e H) α := by
  rfl

@[simp]
theorem kulshammerGraphIsoOfMulEquiv_symm_apply (k : Type u) {G₁ : Type v} {G₂ : Type w}
    [Field k] [Group G₁] [Finite G₁] [Group G₂] [Finite G₂] (e : G₁ ≃* G₂)
    (H : _root_.Subgroup G₁) (β : TauCeti.irreducibleCharacters k (H.map (e : G₁ →* G₂))) :
    (kulshammerGraphIsoOfMulEquiv k e H).symm β =
      MulEquiv.irreducibleCharactersEquiv k (equivMapOfMulEquiv e H).symm β := by
  rfl

/-- Transporting `H` along a group isomorphism `e : G₁ ≃* G₂` preserves connectedness of the
Külshammer graph. -/
theorem connected_kulshammerGraph_map_mulEquiv_iff (k : Type u) {G₁ : Type v} {G₂ : Type w}
    [Field k] [Group G₁] [Finite G₁] [Group G₂] [Finite G₂] (e : G₁ ≃* G₂)
    (H : _root_.Subgroup G₁) :
    (kulshammerGraph k (H.map (e : G₁ →* G₂))).Connected ↔ (kulshammerGraph k H).Connected :=
  (kulshammerGraphIsoOfMulEquiv k e H).connected_iff.symm

/-- Transporting `H` along a group isomorphism `e : G₁ ≃* G₂` preserves the diameter of the
Külshammer graph. -/
theorem diam_kulshammerGraph_map_mulEquiv (k : Type u) {G₁ : Type v} {G₂ : Type w}
    [Field k] [Group G₁] [Finite G₁] [Group G₂] [Finite G₂] (e : G₁ ≃* G₂)
    (H : _root_.Subgroup G₁) :
    (kulshammerGraph k (H.map (e : G₁ →* G₂))).diam = (kulshammerGraph k H).diam :=
  simpleGraph_iso_diam_eq (kulshammerGraphIsoOfMulEquiv k e H)

/-- Inner conjugation by `g : G` induces a graph isomorphism between `kulshammerGraph k H` and
`kulshammerGraph k (H.map (MulAut.conj g : G →* G))`. -/
noncomputable def kulshammerGraphIsoConj (k : Type u) {G : Type v} [Field k]
    [Group G] [Finite G] (H : _root_.Subgroup G) (g : G) :
    kulshammerGraph k H ≃g kulshammerGraph k (H.map (MulAut.conj g : G →* G)) :=
  kulshammerGraphIsoOfMulEquiv k (MulAut.conj g) H

theorem kulshammerGraphIsoConj_def (k : Type u) {G : Type v} [Field k] [Group G]
    [Finite G] (H : _root_.Subgroup G) (g : G) :
    kulshammerGraphIsoConj k H g = kulshammerGraphIsoOfMulEquiv k (MulAut.conj g) H := by
  rfl

@[simp]
theorem kulshammerGraphIsoConj_apply (k : Type u) {G : Type v} [Field k] [Group G]
    [Finite G] (H : _root_.Subgroup G) (g : G) (α : TauCeti.irreducibleCharacters k H) :
    kulshammerGraphIsoConj k H g α =
      MulEquiv.irreducibleCharactersEquiv k (equivMapOfMulEquiv (MulAut.conj g) H) α := by
  rfl

/-- Connectedness of `kulshammerGraph k H` is invariant under conjugation of `H` in `G`. -/
@[simp]
theorem connected_kulshammerGraph_conj_iff (k : Type u) {G : Type v} [Field k]
    [Group G] [Finite G] (H : _root_.Subgroup G) (g : G) :
    (kulshammerGraph k (H.map (MulAut.conj g : G →* G))).Connected ↔
      (kulshammerGraph k H).Connected :=
  connected_kulshammerGraph_map_mulEquiv_iff k (MulAut.conj g) H

/-- Diameter of `kulshammerGraph k H` is invariant under conjugation of `H` in `G`. -/
@[simp]
theorem diam_kulshammerGraph_conj (k : Type u) {G : Type v} [Field k] [Group G]
    [Finite G] (H : _root_.Subgroup G) (g : G) :
    (kulshammerGraph k (H.map (MulAut.conj g : G →* G))).diam = (kulshammerGraph k H).diam :=
  diam_kulshammerGraph_map_mulEquiv k (MulAut.conj g) H

/-- For any homomorphism `ϕ : G →* ℤˣ`, conjugation of `H` by `g : G` preserves the Külshammer
graph distance between the trivial character vertex and the restriction of `ϕ`. -/
theorem dist_trivial_pmOne_kulshammerGraph_conj (k : Type u) {G : Type v} [Field k]
    [Group G] [Finite G] (H : _root_.Subgroup G) (g : G) (ϕ : G →* ℤˣ) :
    (kulshammerGraph k (H.map (MulAut.conj g : G →* G))).dist
        (KulshammerGraph.trivialIrreducibleCharacter k _)
        (MulAction.pmOneIrreducibleCharacter k
          (ϕ.comp (H.map (MulAut.conj g : G →* G)).subtype)) =
      (kulshammerGraph k H).dist
        (KulshammerGraph.trivialIrreducibleCharacter k H)
        (MulAction.pmOneIrreducibleCharacter k (ϕ.comp H.subtype)) := by
  have hϕ : (ϕ.comp (H.map (MulAut.conj g : G →* G)).subtype).comp
      (equivMapOfMulEquiv (MulAut.conj g) H : H →* H.map (MulAut.conj g : G →* G)) =
      ϕ.comp H.subtype := by
    ext h
    simp only [MonoidHom.comp_apply, _root_.Subgroup.coe_subtype, MonoidHom.coe_ofClass,
      coe_equivMapOfMulEquiv_apply, MulAut.conj_apply, map_mul, map_inv]
    exact congrArg Units.val (mul_inv_cancel_comm (ϕ g) (ϕ (h : G)))
  have himg₁ : kulshammerGraphIsoConj k H g (KulshammerGraph.trivialIrreducibleCharacter k H) =
      KulshammerGraph.trivialIrreducibleCharacter k _ := by
    rw [kulshammerGraphIsoConj_apply,
      MulEquiv.irreducibleCharactersEquiv_trivialIrreducibleCharacter]
  have himg₂ : kulshammerGraphIsoConj k H g
      (MulAction.pmOneIrreducibleCharacter k (ϕ.comp H.subtype)) =
      MulAction.pmOneIrreducibleCharacter k
        (ϕ.comp (H.map (MulAut.conj g : G →* G)).subtype) := by
    rw [← hϕ, kulshammerGraphIsoConj_apply,
      MulEquiv.irreducibleCharactersEquiv_pmOneIrreducibleCharacter]
  rw [← himg₁, ← himg₂, (kulshammerGraphIsoConj k H g).dist_eq]

end Invariance

end Subgroup

namespace MulAction

open _root_.MulAction

section TransitiveStabilizer

/-- For a transitive action of a finite group `G` on `Ω`, the Külshammer graphs of any two point
stabilizers `stabilizer G ω₁` and `stabilizer G ω₂` are isomorphic. -/
noncomputable def kulshammerGraphIsoStabilizer (k : Type u) (G : Type v) {Ω : Type w} [Field k]
    [Group G] [Finite G] [_root_.MulAction G Ω] [_root_.MulAction.IsPretransitive G Ω]
    (ω₁ ω₂ : Ω) :
    Subgroup.kulshammerGraph k (stabilizer G ω₁) ≃g Subgroup.kulshammerGraph k (stabilizer G ω₂)
      := by
  let g : G := (exists_smul_eq G ω₁ ω₂).choose
  have hg : g • ω₁ = ω₂ := (exists_smul_eq G ω₁ ω₂).choose_spec
  have hstab : (stabilizer G ω₁).map (MulAut.conj g : G →* G) = stabilizer G ω₂ :=
    (stabilizer_smul_eq_stabilizer_map_conj g ω₁).symm.trans (congrArg (stabilizer G) hg)
  exact (Subgroup.kulshammerGraphIsoConj k (stabilizer G ω₁) g).trans
    (Subgroup.kulshammerGraphIsoOfEq k hstab)

/-- For a transitive action of a finite group `G` on `Ω`, connectedness of
`(stabilizer G ω).kulshammerGraph k` is independent of the chosen point `ω : Ω`. -/
theorem connected_kulshammerGraph_stabilizer_iff (k : Type u) (G : Type v) {Ω : Type w} [Field k]
    [Group G] [Finite G] [_root_.MulAction G Ω] [_root_.MulAction.IsPretransitive G Ω]
    (ω₁ ω₂ : Ω) :
    (Subgroup.kulshammerGraph k (stabilizer G ω₁)).Connected ↔
      (Subgroup.kulshammerGraph k (stabilizer G ω₂)).Connected :=
  (kulshammerGraphIsoStabilizer k G ω₁ ω₂).connected_iff

/-- For a transitive action of a finite group `G` on `Ω`, the diameter of
`(stabilizer G ω).kulshammerGraph k` is independent of the chosen point `ω : Ω`. -/
theorem diam_kulshammerGraph_stabilizer (k : Type u) (G : Type v) {Ω : Type w} [Field k]
    [Group G] [Finite G] [_root_.MulAction G Ω] [_root_.MulAction.IsPretransitive G Ω]
    (ω₁ ω₂ : Ω) :
    (Subgroup.kulshammerGraph k (stabilizer G ω₁)).diam =
      (Subgroup.kulshammerGraph k (stabilizer G ω₂)).diam := by
  let g : G := (exists_smul_eq G ω₁ ω₂).choose
  have hg : g • ω₁ = ω₂ := (exists_smul_eq G ω₁ ω₂).choose_spec
  have hstab : (stabilizer G ω₁).map (MulAut.conj g : G →* G) = stabilizer G ω₂ :=
    (stabilizer_smul_eq_stabilizer_map_conj g ω₁).symm.trans (congrArg (stabilizer G) hg)
  rw [← hstab, Subgroup.diam_kulshammerGraph_conj]

/-- For a transitive action of a finite group `G` on `Ω` and any `ϕ : G →* ℤˣ`, the Külshammer
graph distance between the trivial character vertex and `ϕ` restricted to `stabilizer G ω` is
independent of the chosen point `ω : Ω`. -/
theorem dist_trivial_pmOne_kulshammerGraph_stabilizer (k : Type u) {G : Type v} {Ω : Type w}
    [Field k] [Group G] [Finite G] [_root_.MulAction G Ω]
      [_root_.MulAction.IsPretransitive G Ω]
    (ϕ : G →* ℤˣ) (ω₁ ω₂ : Ω) :
    (Subgroup.kulshammerGraph k (stabilizer G ω₁)).dist
        (KulshammerGraph.trivialIrreducibleCharacter k _)
        (pmOneIrreducibleCharacter k (ϕ.comp (stabilizer G ω₁).subtype)) =
      (Subgroup.kulshammerGraph k (stabilizer G ω₂)).dist
        (KulshammerGraph.trivialIrreducibleCharacter k _)
        (pmOneIrreducibleCharacter k (ϕ.comp (stabilizer G ω₂).subtype)) := by
  let g : G := (exists_smul_eq G ω₁ ω₂).choose
  have hg : g • ω₁ = ω₂ := (exists_smul_eq G ω₁ ω₂).choose_spec
  have hstab : (stabilizer G ω₁).map (MulAut.conj g : G →* G) = stabilizer G ω₂ :=
    (stabilizer_smul_eq_stabilizer_map_conj g ω₁).symm.trans (congrArg (stabilizer G) hg)
  let isoEq := Subgroup.kulshammerGraphIsoOfEq k hstab
  have heq_dist :
      (Subgroup.kulshammerGraph k (stabilizer G ω₂)).dist
          (KulshammerGraph.trivialIrreducibleCharacter k _)
          (pmOneIrreducibleCharacter k (ϕ.comp (stabilizer G ω₂).subtype)) =
        (Subgroup.kulshammerGraph k ((stabilizer G ω₁).map (MulAut.conj g : G →* G))).dist
          (KulshammerGraph.trivialIrreducibleCharacter k _)
          (pmOneIrreducibleCharacter k
            (ϕ.comp ((stabilizer G ω₁).map (MulAut.conj g : G →* G)).subtype)) := by
    have hcomp : (ϕ.comp (stabilizer G ω₂).subtype).comp
        ((_root_.MulEquiv.subgroupCongr hstab : _ ≃* _) : _ →* _) =
        ϕ.comp ((stabilizer G ω₁).map (MulAut.conj g : G →* G)).subtype := by
      ext x
      rfl
    have h₁ : isoEq (KulshammerGraph.trivialIrreducibleCharacter k _) =
        KulshammerGraph.trivialIrreducibleCharacter k _ := by
      rw [Subgroup.kulshammerGraphIsoOfEq_apply,
        MulEquiv.irreducibleCharactersEquiv_trivialIrreducibleCharacter]
    have h₂ : isoEq (pmOneIrreducibleCharacter k
          (ϕ.comp ((stabilizer G ω₁).map (MulAut.conj g : G →* G)).subtype)) =
        pmOneIrreducibleCharacter k (ϕ.comp (stabilizer G ω₂).subtype) := by
      rw [← hcomp, Subgroup.kulshammerGraphIsoOfEq_apply,
        MulEquiv.irreducibleCharactersEquiv_pmOneIrreducibleCharacter]
    rw [← h₁, ← h₂, isoEq.dist_eq]
  rw [heq_dist, Subgroup.dist_trivial_pmOne_kulshammerGraph_conj]

end TransitiveStabilizer

end MulAction

/-! ### Section 4: Boundary Cases (`⊥`, `⊤`), Central Subgroups, and `(D₄, C₂)` Benchmark -/

namespace KulshammerGraph

/-- Over any field `k`, a subsingleton group `H` has a unique irreducible character, namely
`PaperLib.KulshammerGraph.trivialIrreducibleCharacter k H`. -/
@[instance_reducible]
def uniqueIrreducibleCharactersOfSubsingleton (k : Type u) (H : Type v) [Field k]
    [Group H] [Subsingleton H] : Unique (TauCeti.irreducibleCharacters k H) where
  default := trivialIrreducibleCharacter k H
  uniq α := by
    obtain ⟨n, ρ, hρ, hchar⟩ := TauCeti.mem_irreducibleCharacters_iff.mp α.2
    have _ : Nontrivial (Fin n → k) := hρ.nontrivial
    obtain ⟨v, hv⟩ := exists_ne (0 : Fin n → k)
    let W : Subrepresentation ρ :=
      ⟨Submodule.span k {v}, fun x w hw ↦ by
        rw [Subsingleton.elim x 1, map_one]
        exact hw⟩
    have hW_ne : W ≠ ⊥ := fun hbot ↦ hv <| by
      have hv_mem : v ∈ W.toSubmodule := Submodule.mem_span_singleton_self v
      rwa [hbot] at hv_mem
    have hW_top : W = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top W).resolve_left hW_ne
    have hfin : Module.finrank k (Fin n → k) = 1 :=
      (finrank_eq_one_iff_of_ne_zero v hv).mpr (congrArg Subrepresentation.toSubmodule hW_top)
    apply Subtype.ext
    funext x
    rw [← hchar, Subsingleton.elim x 1, Representation.char_one, hfin, Nat.cast_one,
      coe_trivialIrreducibleCharacter, Pi.one_apply]

/-- Over any field `k`, `TauCeti.irreducibleCharacters k H` is a subsingleton whenever `H` is a
subsingleton group. -/
theorem subsingleton_irreducibleCharacters (k : Type u) (H : Type v) [Field k] [Group H]
    [Subsingleton H] : Subsingleton (TauCeti.irreducibleCharacters k H) :=
  (uniqueIrreducibleCharactersOfSubsingleton k H).instSubsingleton

/-- Scoped `Unique` instance on `TauCeti.irreducibleCharacters k H` for subsingleton groups `H`.
-/
scoped instance instUniqueIrreducibleCharactersOfSubsingleton {k : Type u} {H : Type v} [Field k]
    [Group H] [Subsingleton H] : Unique (TauCeti.irreducibleCharacters k H) :=
  uniqueIrreducibleCharactersOfSubsingleton k H

end KulshammerGraph

namespace Subgroup

section BoundaryAndBenchmarks

/-- For the trivial subgroup `⊥ : _root_.Subgroup G` of any finite group `G` over any field `k` of
characteristic zero, `kulshammerGraph k (⊥ : _root_.Subgroup G)` is connected. -/
theorem bot_kulshammerGraph_connected (k : Type u) {G : Type v} [Field k] [Group G]
    [Finite G] :
    (kulshammerGraph k (⊥ : _root_.Subgroup G)).Connected :=
  let _ := KulshammerGraph.uniqueIrreducibleCharactersOfSubsingleton k (⊥ : _root_.Subgroup G)
  ⟨fun u v ↦ Subsingleton.elim u v ▸ SimpleGraph.Reachable.refl u⟩

/-- For the trivial subgroup `⊥ : _root_.Subgroup G` of any finite group `G` over any field `k` of
characteristic zero, `kulshammerGraph k (⊥ : _root_.Subgroup G)` has diameter `0`. -/
@[simp]
theorem diam_bot_kulshammerGraph (k : Type u) {G : Type v} [Field k] [Group G]
    [Finite G] :
    (kulshammerGraph k (⊥ : _root_.Subgroup G)).diam = 0 :=
  let _ := KulshammerGraph.subsingleton_irreducibleCharacters k (⊥ : _root_.Subgroup G)
  SimpleGraph.diam_eq_zero.mpr (Or.inr inferInstance)

/-- Over an algebraically closed field `k` of characteristic zero, the Külshammer graph of the
improper subgroup `⊤ : _root_.Subgroup G` is the edgeless graph `⊥`. -/
@[simp]
theorem top_kulshammerGraph_eq_bot (k : Type u) {G : Type v} [Field k] [IsAlgClosed k]
    [CharZero k] [Group G] [Finite G] :
    kulshammerGraph k (⊤ : _root_.Subgroup G) = ⊥ := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Invertible (Nat.card G : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  ext α β
  simp only [kulshammerGraph_adj_iff_fintype, SimpleGraph.bot_adj, iff_false, not_and]
  rintro hne ⟨ψ, hψα, hψβ⟩
  have hind (γ : TauCeti.irreducibleCharacters k (⊤ : _root_.Subgroup G)) :
      (⊤ : _root_.Subgroup G).indClassFun γ.1 =
        (MulEquiv.irreducibleCharactersEquiv k _root_.Subgroup.topEquiv γ).1 :=
    funext fun g ↦ _root_.Subgroup.indClassFun_top
      (TauCeti.ClassFunction.mem_iff.mp
        (TauCeti.mem_classFunction_of_mem_irreducibleCharacters γ.2)) g
  rw [hind α, TauCeti.irreducibleConstituents_eq_singleton_of_mem
    (MulEquiv.irreducibleCharactersEquiv k _root_.Subgroup.topEquiv α).2,
      Set.mem_singleton_iff] at hψα
  rw [hind β, TauCeti.irreducibleConstituents_eq_singleton_of_mem
    (MulEquiv.irreducibleCharactersEquiv k _root_.Subgroup.topEquiv β).2,
      Set.mem_singleton_iff] at hψβ
  exact hne ((MulEquiv.irreducibleCharactersEquiv k _root_.Subgroup.topEquiv).injective
    (Subtype.ext (hψα.symm.trans hψβ)))

private lemma nontrivial_irreducibleCharacters_of_nontrivial (k : Type u) (H : Type v) [Field k]
    [IsAlgClosed k] [CharZero k] [Group H] [Finite H] [Nontrivial H] :
    Nontrivial (TauCeti.irreducibleCharacters k H) := by
  let _ : Invertible (Nat.card H : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  obtain ⟨h, hh⟩ := exists_ne (1 : H)
  have hconj : ConjClasses.mk h ≠ ConjClasses.mk (1 : H) := by
    intro heq
    obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp heq)
    have hh1 : h = 1 := by
      calc h = c⁻¹ * (c * h * c⁻¹) * c := by group
        _ = 1 := by rw [hc]; group
    exact hh hh1
  have _ : Nontrivial (ConjClasses H) := ⟨⟨ConjClasses.mk h, ConjClasses.mk 1, hconj⟩⟩
  exact Finite.one_lt_card_iff_nontrivial.mp
    (by rw [TauCeti.card_irreducibleCharacters k H]; exact Finite.one_lt_card)

/-- Over an algebraically closed field `k` of characteristic zero, the Külshammer graph of
`⊤ : _root_.Subgroup G` is disconnected whenever `G` is nontrivial. -/
theorem not_connected_top_kulshammerGraph (k : Type u) {G : Type v} [Field k] [IsAlgClosed k]
    [CharZero k] [Group G] [Finite G] [Nontrivial G] :
    ¬ (kulshammerGraph k (⊤ : _root_.Subgroup G)).Connected := by
  have _ : Nontrivial (⊤ : _root_.Subgroup G) := _root_.Subgroup.topEquiv.symm.toEquiv.nontrivial
  have _ : Nontrivial (TauCeti.irreducibleCharacters k (⊤ : _root_.Subgroup G)) :=
    nontrivial_irreducibleCharacters_of_nontrivial k (⊤ : _root_.Subgroup G)
  rw [top_kulshammerGraph_eq_bot]
  exact SimpleGraph.not_connected_bot

/-- Over an algebraically closed field `k` of characteristic zero, if `H ≤ Subgroup.center G`,
then
every induced irreducible character of `H` restricts to `[G : H] • α`, so `kulshammerGraph k H` is
edgeless (`⊥`). -/
theorem kulshammerGraph_eq_bot_of_le_center (k : Type u) {G : Type v} [Field k] [IsAlgClosed k]
    [CharZero k] [Group G] [Finite G] {H : _root_.Subgroup G} (hH : H ≤ _root_.Subgroup.center G) :
    kulshammerGraph k H = ⊥ := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hG : IsUnit (Nat.card G : k) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let _ : Invertible (Nat.card H : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  ext α β
  simp only [kulshammerGraph_adj_iff_characterPairing, SimpleGraph.bot_adj, iff_false, not_and]
  intro hne hpair
  apply hpair
  rw [indIrreducibleCharacter_def, indIrreducibleCharacter_def,
    TauCeti.characterPairing_ind hG]
  have hres : TauCeti.ClassFunction.comap H.subtype
      (H.indClassFunction (IrreducibleCharacters.toClassFunction β)) =
      (H.index : k) • IrreducibleCharacters.toClassFunction β := by
    apply Subtype.ext
    funext s
    rw [TauCeti.ClassFunction.comap_apply, _root_.Subgroup.indClassFunction_apply, SetLike.val_smul,
      Pi.smul_apply, smul_eq_mul, IrreducibleCharacters.toClassFunction_apply]
    have hnsmul := _root_.Subgroup.natCard_nsmul_indClassFun H
      (TauCeti.ClassFunction.mem_iff.mp
        (TauCeti.mem_classFunction_of_mem_irreducibleCharacters β.2)) (s : G)
    have hconj_s : ∀ x : G, x⁻¹ * (s : G) * x = (s : G) := fun x ↦ by
      have hsZ : (s : G) ∈ _root_.Subgroup.center G := hH s.2
      rw [_root_.Subgroup.mem_center_iff.mp hsZ x⁻¹, inv_mul_cancel_right]
    simp only [hconj_s, s.2, ↓reduceDIte, Subtype.coe_eta, Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card] at hnsmul
    have hcast : (Nat.card H : k) * H.indClassFun β.1 (s : G) =
        (Nat.card H : k) * ((H.index : k) * β.1 s) := by
      have hcardG : (Nat.card G : k) = (Nat.card H : k) * (H.index : k) := by
        exact_mod_cast (_root_.Subgroup.card_mul_index H).symm
      calc (Nat.card H : k) * H.indClassFun β.1 (s : G)
          = (Nat.card H • H.indClassFun β.1 (s : G)) := (nsmul_eq_mul _ _).symm
        _ = (Nat.card G • β.1 s) := hnsmul
        _ = (Nat.card G : k) * β.1 s := nsmul_eq_mul _ _
        _ = (Nat.card H : k) * ((H.index : k) * β.1 s) := by rw [hcardG, mul_assoc]
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne') hcast
  rw [hres, map_smul, smul_eq_mul]
  obtain ⟨i, hi⟩ := TauCeti.exists_irreducibleCharacter_eq k α.2
  obtain ⟨j, hj⟩ := TauCeti.exists_irreducibleCharacter_eq k β.2
  have hij : i ≠ j := fun h ↦ hne (Subtype.ext (hi.symm.trans (h ▸ hj)))
  have hcf_eq (γ : TauCeti.irreducibleCharacters k H) (l : Fin (Nat.card (ConjClasses H)))
      (hl : TauCeti.irreducibleCharacter k l = γ.1) :
      IrreducibleCharacters.toClassFunction γ =
        TauCeti.ClassFunction.ofCharacter (TauCeti.irreducibleRepresentation k l) := by
    ext x
    simp [hl]
  rw [hcf_eq α i hi, hcf_eq β j hj,
    TauCeti.characterPairing_ofCharacter_irreducibleRepresentation_orthonormal,
    ite_eq_right hij, mul_zero]

/-- Any nontrivial central subgroup `H ≤ _root_.Subgroup.center G` of a finite group `G` has a
disconnected Külshammer graph over an algebraically closed field of characteristic zero. -/
theorem not_connected_kulshammerGraph_of_le_center (k : Type u) {G : Type v} [Field k]
    [IsAlgClosed k] [CharZero k] [Group G] [Finite G] {H : _root_.Subgroup G} [Nontrivial H]
    (hH : H ≤ _root_.Subgroup.center G) :
    ¬ (kulshammerGraph k H).Connected := by
  have _ : Nontrivial (TauCeti.irreducibleCharacters k H) :=
    nontrivial_irreducibleCharacters_of_nontrivial k H
  rw [kulshammerGraph_eq_bot_of_le_center k hH]
  exact SimpleGraph.not_connected_bot

/-- Non-trivial proper-subgroup disconnected benchmark: for `G = DihedralGroup 2` (order `4`) and
its reflection subgroup `H = Subgroup.zpowers (DihedralGroup.sr 0)` (order `2`), `H` is a proper
nontrivial subgroup (`|G| = 4`, `|H| = 2`) whose complex Külshammer graph `kulshammerGraph ℂ H` is
disconnected. -/
theorem dihedralTwo_zpowers_sr_kulshammerGraph_disconnected :
    let H : _root_.Subgroup (DihedralGroup 2) := _root_.Subgroup.zpowers (DihedralGroup.sr 0)
    Nat.card (DihedralGroup 2) = 4 ∧
      Nat.card H = 2 ∧
      ¬ (kulshammerGraph ℂ H).Connected := by
  dsimp only
  have hcardG : Nat.card (DihedralGroup 2) = 4 := by
    rw [Nat.card_eq_fintype_card, DihedralGroup.card]
  have hcardH : Nat.card (_root_.Subgroup.zpowers (DihedralGroup.sr (0 : ZMod 2))) = 2 := by
    rw [Nat.card_zpowers, DihedralGroup.orderOf_sr]
  have _ : Nontrivial (_root_.Subgroup.zpowers (DihedralGroup.sr (0 : ZMod 2))) :=
    Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hcomm : ∀ x g : DihedralGroup 2, g * x = x * g := by decide
  have hcenter : _root_.Subgroup.zpowers (DihedralGroup.sr (0 : ZMod 2)) ≤
      _root_.Subgroup.center (DihedralGroup 2) :=
        fun x _ ↦ _root_.Subgroup.mem_center_iff.mpr (hcomm x)
  exact ⟨hcardG, hcardH, not_connected_kulshammerGraph_of_le_center ℂ hcenter⟩

end BoundaryAndBenchmarks

end Subgroup

end PaperLib
