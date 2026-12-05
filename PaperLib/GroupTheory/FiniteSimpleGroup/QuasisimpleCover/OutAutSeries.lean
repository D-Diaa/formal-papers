module

public import PaperLib.GroupTheory.FiniteSimpleGroup.Basic

import PaperLib.GroupTheory.Nilpotent.Supersolvable
import Mathlib.Algebra.Group.Shrink
import Mathlib.Data.Fintype.Shrink
import TauCeti.GroupTheory.Solvable

/-!
# Diagonal–Field–Graph Outer Automorphism Series and Schreier Foundations

Under standard Lean axioms, outer-automorphism series predicates, derived-length bounds, universe
invariance,
cyclic base cases, and hypothesis-sharpness counterexamples supporting Schreier's Outer
Automorphism Theorem in `PaperLib.GroupTheory.FiniteSimpleGroup.QuasisimpleCover`:

- `MulAut.OutAut.IsDiagonalFieldGraphSeries` and `Group.HasDiagonalFieldGraphOutAutSeries`.
- `Group.SchreierOuterSolvableStatement` and `Group.BoundedDerivedLengthThreeOutAutStatement`.
- Derived-length bounds $\mathrm{Out}(T)^{(4)} = \bot$ (and $\mathrm{Out}(T)^{(3)} = \bot$
  under metabelian $\mathrm{Out}(T)/D$ or abelian $\mathrm{Out}(T)/DF$) and universe transfer.
- Under standard Lean axioms, cyclic base cases and sharpness counterexamples on
  $(\mathbb{Z}/2\mathbb{Z})^5$ and
  $\mathbb{Z}^5$.

## Main declarations

- `MulAut.OutAut.IsDiagonalFieldGraphSeries`, `Group.HasDiagonalFieldGraphOutAutSeries`,
  `Group.SchreierOuterSolvableStatement`, `Group.BoundedDerivedLengthThreeOutAutStatement`,
  `MulAut.OutAut.IsDiagonalFieldGraphSeries.derivedSeries_four`,
  `MulAut.OutAut.IsDiagonalFieldGraphSeries.derivedSeries_three_of_comm_quotient`,
  `Group.schreierOuterSolvableStatement_iff_of_universe`,
  `Group.boundedDerivedLengthThreeOutAutStatement_iff_of_universe`.
- `Group.derivedSeries_outAut_one_of_isCyclic`, `Group.isSolvable_outAut_of_isCyclic`,
  `Group.derivedSeries_outAut_three_of_isCyclic`,
  `Group.derivedSeries_outAut_three_multiplicative_zmod_five`,
  `Group.derivedSeries_outAut_three_ne_bot_fin_five_pi_zmod_two`,
  `Group.not_isSolvable_outAut_fin_five_pi_int`.
-/

@[expose] public section

open scoped commutatorElement

universe u v

/-! ### 2. Diagonal–Field–Graph Outer Automorphism Series and Schreier's Conjecture -/

section SchreierConjecture

/-- Normal subgroups $D, DF \le \mathrm{Out}(T)$ form a *diagonal–field–graph outer automorphism
series* $\{1\} \trianglelefteq D \trianglelefteq DF \trianglelefteq \mathrm{Out}(T)$ on a group $T$
if $D \le DF$, $D$ is commutative, $DF / D$ is cyclic, and $(\mathrm{Out}(T) / DF)^{(2)} = \bot$. -/
def MulAut.OutAut.IsDiagonalFieldGraphSeries {T : Type*} [Group T]
    (D DF : Subgroup (MulAut.OutAut T)) : Prop :=
  ∃ (hD : D.Normal) (hDF : DF.Normal),
    have := hD; have := hDF
    D ≤ DF ∧ IsMulCommutative D ∧ IsCyclic (↥DF ⧸ D.subgroupOf DF) ∧
      Subgroup.derivedSeries (MulAut.OutAut T ⧸ DF) 2 = ⊥

/-- Definitional equality unfolding `MulAut.OutAut.IsDiagonalFieldGraphSeries`. -/
theorem MulAut.OutAut.isDiagonalFieldGraphSeries_def {T : Type*} [Group T]
    (D DF : Subgroup (MulAut.OutAut T)) :
    MulAut.OutAut.IsDiagonalFieldGraphSeries D DF =
      ∃ (hD : D.Normal) (hDF : DF.Normal),
        have := hD; have := hDF
        D ≤ DF ∧ IsMulCommutative D ∧ IsCyclic (↥DF ⧸ D.subgroupOf DF) ∧
          Subgroup.derivedSeries (MulAut.OutAut T ⧸ DF) 2 = ⊥ := rfl

/-- Characterization of `MulAut.OutAut.IsDiagonalFieldGraphSeries D DF` in terms of normality,
inclusion, commutativity of $D$, cyclicity of $DF / D$, and metabelianness of
$\mathrm{Out}(T) / DF$. -/
@[grind =]
theorem MulAut.OutAut.isDiagonalFieldGraphSeries_iff {T : Type*} [Group T]
    {D DF : Subgroup (MulAut.OutAut T)} :
    MulAut.OutAut.IsDiagonalFieldGraphSeries D DF ↔
      ∃ (hD : D.Normal) (hDF : DF.Normal),
        have := hD; have := hDF
        D ≤ DF ∧ IsMulCommutative D ∧ IsCyclic (↥DF ⧸ D.subgroupOf DF) ∧
          Subgroup.derivedSeries (MulAut.OutAut T ⧸ DF) 2 = ⊥ := Iff.rfl

/-- Characterization of `MulAut.OutAut.IsDiagonalFieldGraphSeries` when `D.Normal` and `DF.Normal`
are already present in context. -/
theorem MulAut.OutAut.isDiagonalFieldGraphSeries_iff_of_normal {T : Type*} [Group T]
    {D DF : Subgroup (MulAut.OutAut T)} [hD : D.Normal] [hDF : DF.Normal] :
    MulAut.OutAut.IsDiagonalFieldGraphSeries D DF ↔
      D ≤ DF ∧ IsMulCommutative D ∧ IsCyclic (↥DF ⧸ D.subgroupOf DF) ∧
        Subgroup.derivedSeries (MulAut.OutAut T ⧸ DF) 2 = ⊥ :=
  ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hD, hDF, h⟩⟩

namespace MulAut.OutAut.IsDiagonalFieldGraphSeries
section Extractors
variable {T : Type*} [Group T] {D DF : Subgroup (MulAut.OutAut T)}
/-- Normality of the diagonal subgroup $D \trianglelefteq \mathrm{Out}(T)$. -/
theorem normal_left (h : MulAut.OutAut.IsDiagonalFieldGraphSeries D DF) : D.Normal := h.1

/-- Normality of the diagonal-by-field subgroup $DF \trianglelefteq \mathrm{Out}(T)$. -/
theorem normal_right (h : MulAut.OutAut.IsDiagonalFieldGraphSeries D DF) : DF.Normal := h.2.1

/-- Inclusion $D \le DF$ in a diagonal–field–graph series. -/
theorem le (h : MulAut.OutAut.IsDiagonalFieldGraphSeries D DF) : D ≤ DF := h.2.2.1

/-- Commutativity of $D$ in a diagonal–field–graph series. -/
theorem isMulCommutative (h : MulAut.OutAut.IsDiagonalFieldGraphSeries D DF) :
    IsMulCommutative D := h.2.2.2.1

/-- Cyclicity of $DF / D$ in a diagonal–field–graph series. -/
theorem isCyclic_quotient (h : MulAut.OutAut.IsDiagonalFieldGraphSeries D DF) :
    have := h.normal_left; IsCyclic (↥DF ⧸ D.subgroupOf DF) := h.2.2.2.2.1

/-- Metabelianness $(\mathrm{Out}(T) / DF)^{(2)} = \bot$ of the graph outer quotient. -/
theorem derivedSeries_quotient_two (h : MulAut.OutAut.IsDiagonalFieldGraphSeries D DF) :
    have := h.normal_right; Subgroup.derivedSeries (MulAut.OutAut T ⧸ DF) 2 = ⊥ := h.2.2.2.2.2
end Extractors
end MulAut.OutAut.IsDiagonalFieldGraphSeries

/-- A group $T$ *admits a diagonal–field–graph outer automorphism series* if there exist subgroups
$D, DF \le \mathrm{Out}(T)$ satisfying `MulAut.OutAut.IsDiagonalFieldGraphSeries D DF`. -/
def Group.HasDiagonalFieldGraphOutAutSeries (T : Type*) [Group T] : Prop :=
  ∃ D DF : Subgroup (MulAut.OutAut T), MulAut.OutAut.IsDiagonalFieldGraphSeries D DF

/-- Definitional equality unfolding `Group.HasDiagonalFieldGraphOutAutSeries`. -/
theorem Group.hasDiagonalFieldGraphOutAutSeries_def (T : Type*) [Group T] :
    Group.HasDiagonalFieldGraphOutAutSeries T =
      ∃ D DF : Subgroup (MulAut.OutAut T), MulAut.OutAut.IsDiagonalFieldGraphSeries D DF := rfl

/-- Characterization of `Group.HasDiagonalFieldGraphOutAutSeries T` as existence of a
diagonal–field–graph series on $\mathrm{Out}(T)$. -/
@[grind =]
theorem Group.hasDiagonalFieldGraphOutAutSeries_iff {T : Type*} [Group T] :
    Group.HasDiagonalFieldGraphOutAutSeries T ↔
      ∃ D DF : Subgroup (MulAut.OutAut T), MulAut.OutAut.IsDiagonalFieldGraphSeries D DF := Iff.rfl

/-- *Schreier's outer automorphism solvability statement* in group universe `u`: for every finite
nonabelian simple group $T : \mathrm{Type}\ u$, $\mathrm{Out}(T)$ is solvable. -/
def Group.SchreierOuterSolvableStatement : Prop :=
  ∀ (T : Type u) [Group T] [Finite T] [Group.IsNonabelianSimple T],
    Group.IsSolvable (MulAut.OutAut T)

/-- Definitional equality unfolding `Group.SchreierOuterSolvableStatement`. -/
theorem Group.schreierOuterSolvableStatement_def :
    Group.SchreierOuterSolvableStatement.{u} =
      ∀ (T : Type u) [Group T] [Finite T] [Group.IsNonabelianSimple T],
        Group.IsSolvable (MulAut.OutAut T) := rfl

/-- Characterization of `Group.SchreierOuterSolvableStatement` as solvability of $\mathrm{Out}(T)$
for all finite nonabelian simple groups in `Type u`. -/
@[grind =]
theorem Group.schreierOuterSolvableStatement_iff :
    Group.SchreierOuterSolvableStatement.{u} ↔
      ∀ (T : Type u) [Group T] [Finite T] [Group.IsNonabelianSimple T],
        Group.IsSolvable (MulAut.OutAut T) := Iff.rfl

/-- The *bounded derived-length-$3$ outer automorphism statement* in group universe `u`: for every
finite nonabelian simple group $T : \mathrm{Type}\ u$, $\mathrm{Out}(T)^{(3)} = \bot$. -/
def Group.BoundedDerivedLengthThreeOutAutStatement : Prop :=
  ∀ (T : Type u) [Group T] [Finite T] [Group.IsNonabelianSimple T],
    Subgroup.derivedSeries (MulAut.OutAut T) 3 = ⊥

/-- Definitional equality unfolding `Group.BoundedDerivedLengthThreeOutAutStatement`. -/
theorem Group.boundedDerivedLengthThreeOutAutStatement_def :
    Group.BoundedDerivedLengthThreeOutAutStatement.{u} =
      ∀ (T : Type u) [Group T] [Finite T] [Group.IsNonabelianSimple T],
        Subgroup.derivedSeries (MulAut.OutAut T) 3 = ⊥ := rfl

/-- Characterization of `Group.BoundedDerivedLengthThreeOutAutStatement` as
$\mathrm{Out}(T)^{(3)} = \bot$ for all finite nonabelian simple groups in `Type u`. -/
@[grind =]
theorem Group.boundedDerivedLengthThreeOutAutStatement_iff :
    Group.BoundedDerivedLengthThreeOutAutStatement.{u} ↔
      ∀ (T : Type u) [Group T] [Finite T] [Group.IsNonabelianSimple T],
        Subgroup.derivedSeries (MulAut.OutAut T) 3 = ⊥ := Iff.rfl

section DerivedLengthHelpers
variable {G G' : Type*} [Group G] [Group G']

private theorem derivedSeries_quotient_eq_bot_iff {N : Subgroup G} [N.Normal] (k : ℕ) :
    Subgroup.derivedSeries (G ⧸ N) k = ⊥ ↔ Subgroup.derivedSeries G k ≤ N := by
  rw [← Subgroup.map_derivedSeries_eq (QuotientGroup.mk'_surjective N) k,
    Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']

private theorem derivedSeries_eq_bot_congr (e : G ≃* G') (k : ℕ) :
    Subgroup.derivedSeries G k = ⊥ ↔ Subgroup.derivedSeries G' k = ⊥ := by
  rw [← Subgroup.map_derivedSeries_eq (f := e.toMonoidHom) e.surjective k,
    Subgroup.map_eq_bot_iff_of_injective _ e.injective]

private theorem commutator_self_le_of_quotient_commutative {H K : Subgroup G}
    [(H.subgroupOf K).Normal] (hHK : H ≤ K) [IsMulCommutative (↥K ⧸ H.subgroupOf K)] :
    ⁅K, K⁆ ≤ H := by
  have hle : commutator ↥K ≤ H.subgroupOf K :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mp inferInstance
  have hmap := Subgroup.map_mono (f := K.subtype) hle
  rwa [Subgroup.map_subgroupOf_eq_of_le hHK, commutator_def, Subgroup.map_commutator,
    Subgroup.map_top, Subgroup.range_subtype] at hmap

private theorem commutator_self_eq_bot_of_isMulCommutative (H : Subgroup G) [IsMulCommutative H] :
    ⁅H, H⁆ = ⊥ := by
  have hbot : commutator ↥H = ⊥ := (commutator_eq_bot_iff ↥H).mpr inferInstance
  rw [← H.range_subtype, ← Subgroup.map_top, ← Subgroup.map_commutator, ← commutator_def, hbot,
    Subgroup.map_bot]

end DerivedLengthHelpers

section SeriesCongrAndSolvability
variable {T T' : Type*} [Group T] [Group T']

/-- Group isomorphisms $e \colon T \simeq^* T'$ transport diagonal–field–graph series via
`MulAut.OutAut.congr e`. -/
theorem MulAut.OutAut.IsDiagonalFieldGraphSeries.map_congr
    {D DF : Subgroup (MulAut.OutAut T)} (h : MulAut.OutAut.IsDiagonalFieldGraphSeries D DF)
    (e : T ≃* T') :
    MulAut.OutAut.IsDiagonalFieldGraphSeries
      (D.map (MulAut.OutAut.congr e).toMonoidHom)
      (DF.map (MulAut.OutAut.congr e).toMonoidHom) := by
  obtain ⟨hD, hDF, hle, hcomm, hcyc, hder⟩ := h
  let φ := MulAut.OutAut.congr e
  have hD' : (D.map φ.toMonoidHom).Normal := φ.normal_map_iff.mpr hD
  have hDF' : (DF.map φ.toMonoidHom).Normal := φ.normal_map_iff.mpr hDF
  refine ⟨hD', hDF', Subgroup.map_mono hle, Subgroup.map_isMulCommutative D φ.toMonoidHom, ?_, ?_⟩
  · let eDF : ↥DF ≃* ↥(DF.map φ.toMonoidHom) := φ.subgroupMap DF
    have hsub : (D.subgroupOf DF).map eDF.toMonoidHom =
        (D.map φ.toMonoidHom).subgroupOf (DF.map φ.toMonoidHom) := by
      ext ⟨y, hy⟩
      obtain ⟨x, hxDF, rfl⟩ := Subgroup.mem_map.mp hy
      refine ⟨fun hmem ↦ ?_, fun hmem ↦ ?_⟩
      · obtain ⟨⟨z, _⟩, hzD, hzx⟩ := Subgroup.mem_map.mp hmem
        exact Subgroup.mem_subgroupOf.mpr ⟨z, hzD, congrArg Subtype.val hzx⟩
      · obtain ⟨z, hzD, hzx⟩ := Subgroup.mem_subgroupOf.mp hmem
        exact Subgroup.mem_map.mpr ⟨⟨x, hxDF⟩, φ.injective hzx ▸ hzD, rfl⟩
    let eQ := QuotientGroup.congr (D.subgroupOf DF) _ eDF hsub
    exact isCyclic_of_surjective eQ.toMonoidHom eQ.surjective
  · let eOut := QuotientGroup.congr DF (DF.map φ.toMonoidHom) φ rfl
    exact (derivedSeries_eq_bot_congr eOut 2).mp hder

/-- Equivalence of `MulAut.OutAut.IsDiagonalFieldGraphSeries` under `MulAut.OutAut.congr e`. -/
@[grind =]
theorem MulEquiv.isDiagonalFieldGraphSeries_map_congr_iff (e : T ≃* T')
    {D DF : Subgroup (MulAut.OutAut T)} :
    MulAut.OutAut.IsDiagonalFieldGraphSeries
      (D.map (MulAut.OutAut.congr e).toMonoidHom)
      (DF.map (MulAut.OutAut.congr e).toMonoidHom) ↔
      MulAut.OutAut.IsDiagonalFieldGraphSeries D DF :=
  ⟨fun h ↦ by
    have hsymm := h.map_congr e.symm
    have hD : (D.map (MulAut.OutAut.congr e).toMonoidHom).map
        (MulAut.OutAut.congr e.symm).toMonoidHom = D := by
      ext x; simp [← MulAut.OutAut.congr_symm]
    have hDF : (DF.map (MulAut.OutAut.congr e).toMonoidHom).map
        (MulAut.OutAut.congr e.symm).toMonoidHom = DF := by
      ext x; simp [← MulAut.OutAut.congr_symm]
    rwa [hD, hDF] at hsymm, fun h ↦ h.map_congr e⟩

/-- Isomorphic groups simultaneously admit diagonal–field–graph outer automorphism series. -/
theorem MulEquiv.hasDiagonalFieldGraphOutAutSeries_iff (e : T ≃* T') :
    Group.HasDiagonalFieldGraphOutAutSeries T ↔ Group.HasDiagonalFieldGraphOutAutSeries T' :=
  ⟨fun ⟨_, _, h⟩ ↦ ⟨_, _, h.map_congr e⟩, fun ⟨_, _, h'⟩ ↦ ⟨_, _, h'.map_congr e.symm⟩⟩

namespace MulAut.OutAut.IsDiagonalFieldGraphSeries
variable {D DF : Subgroup (MulAut.OutAut T)}

/-- Every group $T$ admitting a diagonal–field–graph series on $\mathrm{Out}(T)$ satisfies
$\mathrm{Out}(T)^{(4)} = \bot$. -/
theorem derivedSeries_four (h : MulAut.OutAut.IsDiagonalFieldGraphSeries D DF) :
    Subgroup.derivedSeries (MulAut.OutAut T) 4 = ⊥ := by
  have := h.normal_left; have := h.normal_right; have := h.isMulCommutative
  have : IsMulCommutative (↥DF ⧸ D.subgroupOf DF) :=
    have := h.isCyclic_quotient; IsCyclic.isMulCommutative
  have h2 : Subgroup.derivedSeries (MulAut.OutAut T) 2 ≤ DF :=
    (derivedSeries_quotient_eq_bot_iff 2).mp h.derivedSeries_quotient_two
  have h3 : Subgroup.derivedSeries (MulAut.OutAut T) 3 ≤ D :=
    (Subgroup.commutator_mono h2 h2).trans (commutator_self_le_of_quotient_commutative h.le)
  exact le_bot_iff.mp ((Subgroup.commutator_mono h3 h3).trans
    (commutator_self_eq_bot_of_isMulCommutative D).le)

/-- Every group $T$ admitting a diagonal–field–graph series on $\mathrm{Out}(T)$ has solvable outer
automorphism group $\mathrm{Out}(T)$. -/
theorem isSolvable_outAut (h : MulAut.OutAut.IsDiagonalFieldGraphSeries D DF) :
    Group.IsSolvable (MulAut.OutAut T) :=
  ⟨⟨4, h.derivedSeries_four⟩⟩

/-- Whenever $\mathrm{Out}(T) / D$ is metabelian ($(\mathrm{Out}(T) / D)^{(2)} = \bot$) along a
diagonal–field–graph series, $\mathrm{Out}(T)^{(3)} = \bot$. -/
theorem derivedSeries_three_of_quotient_left (h : MulAut.OutAut.IsDiagonalFieldGraphSeries D DF)
    (hmet : have := h.normal_left; Subgroup.derivedSeries (MulAut.OutAut T ⧸ D) 2 = ⊥) :
    Subgroup.derivedSeries (MulAut.OutAut T) 3 = ⊥ := by
  have := h.normal_left; have := h.isMulCommutative
  have h2 : Subgroup.derivedSeries (MulAut.OutAut T) 2 ≤ D :=
    (derivedSeries_quotient_eq_bot_iff 2).mp hmet
  exact le_bot_iff.mp ((Subgroup.commutator_mono h2 h2).trans
    (commutator_self_eq_bot_of_isMulCommutative D).le)

/-- Whenever the graph outer quotient $\mathrm{Out}(T) / DF$ is commutative along a
diagonal–field–graph series, $\mathrm{Out}(T)^{(3)} = \bot$. -/
theorem derivedSeries_three_of_comm_quotient (h : MulAut.OutAut.IsDiagonalFieldGraphSeries D DF)
    (hcomm : have := h.normal_right; IsMulCommutative (MulAut.OutAut T ⧸ DF)) :
    Subgroup.derivedSeries (MulAut.OutAut T) 3 = ⊥ := by
  have := h.normal_left; have := h.normal_right; have := hcomm
  have : IsMulCommutative (↥DF ⧸ D.subgroupOf DF) :=
    have := h.isCyclic_quotient; IsCyclic.isMulCommutative
  have hq1 : Subgroup.derivedSeries (MulAut.OutAut T ⧸ DF) 1 = ⊥ :=
    (Subgroup.derivedSeries_one _).trans ((commutator_eq_bot_iff _).mpr inferInstance)
  have h1 : Subgroup.derivedSeries (MulAut.OutAut T) 1 ≤ DF :=
    (derivedSeries_quotient_eq_bot_iff 1).mp hq1
  have h2 : Subgroup.derivedSeries (MulAut.OutAut T) 2 ≤ D :=
    (Subgroup.commutator_mono h1 h1).trans (commutator_self_le_of_quotient_commutative h.le)
  exact h.derivedSeries_three_of_quotient_left ((derivedSeries_quotient_eq_bot_iff 2).mpr h2)

end MulAut.OutAut.IsDiagonalFieldGraphSeries

/-- If $T$ admits a diagonal–field–graph outer automorphism series, then
$\mathrm{Out}(T)^{(4)} = \bot$. -/
theorem Group.HasDiagonalFieldGraphOutAutSeries.derivedSeries_outAut_four
    (h : Group.HasDiagonalFieldGraphOutAutSeries T) :
    Subgroup.derivedSeries (MulAut.OutAut T) 4 = ⊥ :=
  let ⟨_, _, hDFG⟩ := h; hDFG.derivedSeries_four

/-- If $T$ admits a diagonal–field–graph outer automorphism series, then $\mathrm{Out}(T)$ is
solvable. -/
theorem Group.HasDiagonalFieldGraphOutAutSeries.isSolvable_outAut
    (h : Group.HasDiagonalFieldGraphOutAutSeries T) :
    Group.IsSolvable (MulAut.OutAut T) :=
  let ⟨_, _, hDFG⟩ := h; hDFG.isSolvable_outAut

end SeriesCongrAndSolvability

section UniverseTransfer

/-- The bounded derived-length-$3$ outer automorphism property implies Schreier's outer automorphism
solvability property in the same universe. -/
theorem Group.BoundedDerivedLengthThreeOutAutStatement.schreierOuterSolvableStatement
    (h : Group.BoundedDerivedLengthThreeOutAutStatement.{u}) :
    Group.SchreierOuterSolvableStatement.{u} :=
  fun T _ _ _ ↦ ⟨⟨3, h T⟩⟩

/-- **Universe transfer for Schreier's conjecture**: if `Group.SchreierOuterSolvableStatement` holds
in universe `v`, then it holds in any universe `u`. -/
theorem Group.SchreierOuterSolvableStatement.of_universe
    (h : Group.SchreierOuterSolvableStatement.{v}) :
    Group.SchreierOuterSolvableStatement.{u} := by
  intro T _ _ _
  let e : Shrink.{v} T ≃* T := Shrink.mulEquiv
  have : Group.IsNonabelianSimple (Shrink.{v} T) := Group.IsNonabelianSimple.of_mulEquiv e.symm
  exact (MulAut.OutAut.congr e).isSolvable_congr.mp (h (Shrink.{v} T))

/-- **Universe invariance of Schreier's conjecture** across group universes `u` and `v`. -/
theorem Group.schreierOuterSolvableStatement_iff_of_universe :
    Group.SchreierOuterSolvableStatement.{u} ↔ Group.SchreierOuterSolvableStatement.{v} :=
  ⟨fun h ↦ h.of_universe, fun h ↦ h.of_universe⟩

/-- **Universe transfer for bounded derived length $3$**: if
`Group.BoundedDerivedLengthThreeOutAutStatement` holds in universe `v`, then it holds in `u`. -/
theorem Group.BoundedDerivedLengthThreeOutAutStatement.of_universe
    (h : Group.BoundedDerivedLengthThreeOutAutStatement.{v}) :
    Group.BoundedDerivedLengthThreeOutAutStatement.{u} := by
  intro T _ _ _
  let e : Shrink.{v} T ≃* T := Shrink.mulEquiv
  have : Group.IsNonabelianSimple (Shrink.{v} T) := Group.IsNonabelianSimple.of_mulEquiv e.symm
  exact (derivedSeries_eq_bot_congr (MulAut.OutAut.congr e) 3).mp (h (Shrink.{v} T))

/-- **Universe invariance of the bounded derived-length-$3$ outer automorphism property**. -/
theorem Group.boundedDerivedLengthThreeOutAutStatement_iff_of_universe :
    Group.BoundedDerivedLengthThreeOutAutStatement.{u} ↔
      Group.BoundedDerivedLengthThreeOutAutStatement.{v} :=
  ⟨fun h ↦ h.of_universe, fun h ↦ h.of_universe⟩

end UniverseTransfer

section OutAutSeriesWitnesses

/-- Whenever $\mathrm{Out}(T)$ is commutative, the pair $(\top, \top)$ forms a diagonal–field–graph
outer automorphism series on $T$. -/
@[simp]
theorem MulAut.OutAut.isDiagonalFieldGraphSeries_top_of_isMulCommutative (T : Type*) [Group T]
    [IsMulCommutative (MulAut.OutAut T)] :
    MulAut.OutAut.IsDiagonalFieldGraphSeries
      (⊤ : Subgroup (MulAut.OutAut T)) (⊤ : Subgroup (MulAut.OutAut T)) := by
  refine ⟨Subgroup.normal_top, Subgroup.normal_top, le_rfl, inferInstance, ?_, ?_⟩
  · have : Subsingleton (↥(⊤ : Subgroup (MulAut.OutAut T)) ⧸
        (⊤ : Subgroup (MulAut.OutAut T)).subgroupOf ⊤) :=
      QuotientGroup.subsingleton_iff.mpr (Subgroup.subgroupOf_self ⊤)
    exact isCyclic_of_subsingleton
  · have := QuotientGroup.subsingleton_quotient_top (G := MulAut.OutAut T)
    exact eq_bot_iff.mpr fun x _ ↦ Subgroup.mem_bot.mpr (Subsingleton.elim x 1)

/-- Every cyclic group $G$ has commutative outer automorphism group, so
$\mathrm{Out}(G)^{(1)} = \bot$. -/
theorem Group.derivedSeries_outAut_one_of_isCyclic (G : Type*) [Group G] [IsCyclic G] :
    Subgroup.derivedSeries (MulAut.OutAut G) 1 = ⊥ := by
  have : IsMulCommutative (MulAut.OutAut G) := ⟨⟨fun a b ↦ by
    obtain ⟨φ, rfl⟩ := MulAut.outAutMk_surjective G a
    obtain ⟨ψ, rfl⟩ := MulAut.outAutMk_surjective G b
    rw [← map_mul, ← map_mul, mul_comm']⟩⟩
  exact (Subgroup.derivedSeries_one _).trans ((commutator_eq_bot_iff _).mpr inferInstance)

/-- Every cyclic group $G$ has solvable outer automorphism group $\mathrm{Out}(G)$. -/
theorem Group.isSolvable_outAut_of_isCyclic (G : Type*) [Group G] [IsCyclic G] :
    Group.IsSolvable (MulAut.OutAut G) :=
  ⟨⟨1, Group.derivedSeries_outAut_one_of_isCyclic G⟩⟩

/-- Every cyclic group $G$ satisfies $\mathrm{Out}(G)^{(3)} = \bot$. -/
theorem Group.derivedSeries_outAut_three_of_isCyclic (G : Type*) [Group G] [IsCyclic G] :
    Subgroup.derivedSeries (MulAut.OutAut G) 3 = ⊥ :=
  le_bot_iff.mp ((Subgroup.derivedSeries_antitone _ (by omega : 1 ≤ 3)).trans
    (Group.derivedSeries_outAut_one_of_isCyclic G).le)

private theorem nontrivial_outAut_of_inv_ne_one {G : Type*} [CommGroup G] (x : G)
    (hx : x⁻¹ ≠ x) : Nontrivial (MulAut.OutAut G) :=
  ⟨(MulAut.outAutMulEquivOfCommGroup G).symm (MulEquiv.inv G), 1, fun h ↦ hx <| by
    have h1 : MulEquiv.inv G = 1 := by
      simpa using congrArg (MulAut.outAutMulEquivOfCommGroup G) h
    exact MulEquiv.congr_fun h1 x⟩

/-- Positive `[Nontrivial]` witness: $\mathrm{Multiplicative}(\mathbb{Z}/3\mathbb{Z})$ is
nontrivial, has nontrivial outer automorphism group, and admits a diagonal–field–graph series. -/
theorem Group.hasDiagonalFieldGraphOutAutSeries_multiplicative_zmod_three :
    Nontrivial (Multiplicative (ZMod 3)) ∧
      Nontrivial (MulAut.OutAut (Multiplicative (ZMod 3))) ∧
      Group.HasDiagonalFieldGraphOutAutSeries (Multiplicative (ZMod 3)) := by
  have : IsMulCommutative (MulAut.OutAut (Multiplicative (ZMod 3))) :=
    let e := MulAut.outAutMulEquivOfCommGroup (Multiplicative (ZMod 3))
    ⟨⟨fun a b ↦ e.injective (by rw [map_mul, map_mul, mul_comm'])⟩⟩
  exact ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩,
    nontrivial_outAut_of_inv_ne_one (Multiplicative.ofAdd (1 : ZMod 3)) (by decide),
    ⊤, ⊤, MulAut.OutAut.isDiagonalFieldGraphSeries_top_of_isMulCommutative _⟩

/-- Base-case (under standard Lean axioms) witness: the prime-order cyclic simple group
$\mathrm{Multiplicative}(\mathbb{Z}/5\mathbb{Z})$ has nontrivial $\mathrm{Out}$, satisfies
$\mathrm{Out}^{(3)} = \bot$, and has solvable $\mathrm{Out}$. -/
theorem Group.derivedSeries_outAut_three_multiplicative_zmod_five :
    Nontrivial (MulAut.OutAut (Multiplicative (ZMod 5))) ∧
      Subgroup.derivedSeries (MulAut.OutAut (Multiplicative (ZMod 5))) 3 = ⊥ ∧
      Group.IsSolvable (MulAut.OutAut (Multiplicative (ZMod 5))) :=
  ⟨nontrivial_outAut_of_inv_ne_one (Multiplicative.ofAdd (1 : ZMod 5)) (by decide),
    Group.derivedSeries_outAut_three_of_isCyclic _, Group.isSolvable_outAut_of_isCyclic _⟩

private def permPiHom (M : Type*) [Monoid M] : Equiv.Perm (Fin 5) →* MulAut (Fin 5 → M) where
  toFun σ :=
    { toFun f i := f (σ⁻¹ i)
      invFun f i := f (σ i)
      left_inv f := by ext i; simp
      right_inv f := by ext i; simp
      map_mul' _ _ := rfl }
  map_one' := by ext; simp
  map_mul' σ τ := by ext f i; change f ((σ * τ)⁻¹ i) = f (τ⁻¹ (σ⁻¹ i)); simp [mul_inv_rev]

private theorem permPiHom_injective {M : Type*} [Monoid M] [Nontrivial M] :
    Function.Injective (permPiHom M) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro σ hσ
  rw [Subgroup.mem_bot]
  refine Equiv.ext fun i ↦ ?_
  change σ i = i
  by_contra hne
  obtain ⟨a, ha⟩ := exists_ne (1 : M)
  let f : Fin 5 → M := Function.update 1 i a
  have hf := congrFun (MulEquiv.congr_fun (MonoidHom.mem_ker.mp hσ) f) (σ i)
  change f (σ.symm (σ i)) = f (σ i) at hf
  rw [σ.symm_apply_apply] at hf
  dsimp only [f] at hf
  rw [Function.update_self, Function.update_of_ne hne, Pi.one_apply] at hf
  exact ha hf

private theorem not_isSolvable_outAut_fin_five_pi {M : Type*} [CommGroup M] [Nontrivial M] :
    ¬ Group.IsSolvable (MulAut.OutAut (Fin 5 → M)) := fun hsolv ↦ by
  have : Group.IsSolvable (MulAut (Fin 5 → M)) :=
    (MulAut.outAutMulEquivOfCommGroup (Fin 5 → M)).isSolvable_congr.mp hsolv
  exact Equiv.Perm.not_isSolvable_fin_5
    (Group.isSolvable_of_isSolvable_injective (permPiHom_injective (M := M)))

/-- The elementary abelian group $(\mathbb{Z}/2\mathbb{Z})^5$ has non-solvable outer automorphism
group (showing nonabelian simplicity in Schreier's theorem cannot be relaxed even to finite
characteristically simple groups). -/
theorem Group.not_isSolvable_outAut_fin_five_pi_zmod_two :
    ¬ Group.IsSolvable (MulAut.OutAut (Fin 5 → Multiplicative (ZMod 2))) :=
  not_isSolvable_outAut_fin_five_pi

/-- Hypothesis-sharpness counterexample (dropping simplicity): the finite characteristically
simple group $(\mathbb{Z}/2\mathbb{Z})^5$ fails $\mathrm{Out}^{(3)} = \bot$. -/
theorem Group.derivedSeries_outAut_three_ne_bot_fin_five_pi_zmod_two :
    Subgroup.derivedSeries (MulAut.OutAut (Fin 5 → Multiplicative (ZMod 2))) 3 ≠ ⊥ :=
  fun h ↦ Group.not_isSolvable_outAut_fin_five_pi_zmod_two ⟨⟨3, h⟩⟩

/-- Negative `[Nontrivial]` witness: $(\mathbb{Z}/2\mathbb{Z})^5$ is finite and nontrivial, yet does
*not* admit any diagonal–field–graph outer automorphism series. -/
theorem Group.not_hasDiagonalFieldGraphOutAutSeries_fin_five_pi_zmod_two :
    Nontrivial (Fin 5 → Multiplicative (ZMod 2)) ∧
      ¬ Group.HasDiagonalFieldGraphOutAutSeries (Fin 5 → Multiplicative (ZMod 2)) :=
  ⟨⟨1, Function.const _ (Multiplicative.ofAdd 1), fun h ↦ by
      have h0 := congrFun h 0; revert h0; decide⟩,
    fun h ↦ Group.not_isSolvable_outAut_fin_five_pi_zmod_two h.isSolvable_outAut⟩

/-- Hypothesis-sharpness counterexample (dropping finiteness and simplicity): the infinite
torsion-free group $\mathbb{Z}^5$ has non-solvable $\mathrm{Out}$ and fails
$\mathrm{Out}^{(3)} = \bot$. -/
theorem Group.not_isSolvable_outAut_fin_five_pi_int :
    Infinite (Fin 5 → Multiplicative ℤ) ∧
      ¬ Group.IsSolvable (MulAut.OutAut (Fin 5 → Multiplicative ℤ)) ∧
      Subgroup.derivedSeries (MulAut.OutAut (Fin 5 → Multiplicative ℤ)) 3 ≠ ⊥ :=
  ⟨inferInstance, not_isSolvable_outAut_fin_five_pi,
    fun h ↦ not_isSolvable_outAut_fin_five_pi (M := Multiplicative ℤ) ⟨⟨3, h⟩⟩⟩

end OutAutSeriesWitnesses

end SchreierConjecture
