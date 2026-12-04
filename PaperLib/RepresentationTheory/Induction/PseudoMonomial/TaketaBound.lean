module

public import PaperLib.GroupTheory.PGroup.Extraspecial
public import PaperLib.GroupTheory.Solvable.DerivedLength
public import PaperLib.RepresentationTheory.Induction.Monomial
public import TauCeti.RepresentationTheory.CharacterTable.Table

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card
import PaperLib.GroupTheory.PGroup.ExtraspecialStructure
import PaperLib.RepresentationTheory.Character.Center
import PaperLib.RepresentationTheory.CharacterTable.LinearDegree
import PaperLib.RepresentationTheory.Induction.Gallagher
import PaperLib.RepresentationTheory.Induction.MGroup
import PaperLib.RepresentationTheory.Induction.PseudoMonomial.Basic
import TauCeti.RepresentationTheory.CharacterTable.Degree
import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.Induction.Clifford.Basic
import TauCeti.RepresentationTheory.Quotient
import TauCeti.RepresentationTheory.Tensor.External

/-!
# Character Degree Sets, Taketa's Derived-Length Bound, and Extraspecial Extensions

This module defines the set `PaperLib.RepresentationTheory.characterDegrees k G` of dimensions of
finite-dimensional irreducible `k`-linear representations of a group `G`, establishes its basic
functorial and character-theoretic properties, proves Taketa's derived-length bound
`Group.derivedLength G ≤ (PaperLib.RepresentationTheory.characterDegrees K G).ncard` for finite
$M$-groups (and hence finite nilpotent groups) over algebraically closed fields of characteristic
zero, determines the character degree sets of groups of order $p^6$ and of extraspecial $p$-groups
of order $p^{2n+1}$, and classifies the character degrees of finite central-fixing cyclic
extensions of extraspecial $p$-groups via Itô's theorem, Clifford inertia invariance, vanishing
cyclic Schur multipliers, and Gallagher's theorem.

## Main declarations

- `PaperLib.RepresentationTheory.characterDegrees`,
  `PaperLib.RepresentationTheory.characterDegrees_def`,
  `PaperLib.RepresentationTheory.mem_characterDegrees_iff`,
  `PaperLib.RepresentationTheory.mem_characterDegrees_iff_exists_simple_fdRep`,
  `PaperLib.RepresentationTheory.mem_characterDegrees_iff_exists_irreducibleCharacters`,
  `PaperLib.RepresentationTheory.range_characterDegree_eq_characterDegrees`: the character degree
  set $\mathrm{cd}_k(G)$ and its equivalences with simple `FDRep` dimensions, ordinary irreducible
  characters, and character-table degrees.
- `PaperLib.RepresentationTheory.one_mem_characterDegrees`,
  `PaperLib.RepresentationTheory.nonempty_characterDegrees`,
  `PaperLib.RepresentationTheory.pos_of_mem_characterDegrees`,
  `PaperLib.RepresentationTheory.dvd_card_of_mem_characterDegrees`,
  `PaperLib.RepresentationTheory.finite_characterDegrees`,
  `PaperLib.RepresentationTheory.characterDegrees_congr`,
  `PaperLib.RepresentationTheory.characterDegrees_quotient_subset`,
  `PaperLib.RepresentationTheory.characterDegrees_eq_singleton_one_iff_isMulCommutative`:
  positivity, divisibility, finiteness, isomorphism invariance, quotient inclusion, and abelian
  characterization of $\mathrm{cd}_k(G)$.
- `PaperLib.FDRep.IsMGroup.derivedLength_le_ncard_characterDegrees`,
  `PaperLib.Group.derivedLength_le_ncard_characterDegrees_of_isNilpotent`: Taketa's derived-length
  bound for finite $M$-groups and finite nilpotent groups.
- `PaperLib.RepresentationTheory.characterDegrees_subset_of_card_eq_prime_pow_six`, and
PaperLib.RepresentationTheory.characterDegrees_eq_of_card_eq_prime_pow_six_of_derivedLength_eq_three
  giving character degree bounds and exact evaluation for groups of order $p^6$.
- `PaperLib.IsExtraspecialPGroup.character_apply_eq_zero_of_notMem_center`,
  `PaperLib.IsExtraspecialPGroup.finrank_eq_prime_pow_of_not_center_le_ker`,
  `PaperLib.IsExtraspecialPGroup.characterDegrees_eq`: character vanishing off the center, degree
  $p^n$ of nonlinear simple representations, and $\mathrm{cd}_K(G) = \{1, p^n\}$ for extraspecial
  $p$-groups of order $p^{2n+1}$.
- `PaperLib.IsExtraspecialPGroup.characterDegrees_subset_of_normal_isCyclic_quotient`,
  `PaperLib.IsExtraspecialPGroup.characterDegrees_eq_of_index_eq_prime_of_derivedLength_eq_three`,
  `PaperLib.IsExtraspecialPGroup.characterDegrees_eq_of_index_eq_nine_of_derivedLength_eq_three`:
  character degrees of central-fixing cyclic extensions of extraspecial $p$-groups and
  derived-length-$3$ specializations.
- `PaperLib.RepresentationTheory.derivedLength_dihedralGroup_four_eq_ncard_characterDegrees`, and
`PaperLib.RepresentationTheory.derivedLength_heisenberg_prod_dihedralFour_lt_ncard_characterDegrees`
  giving domain-authentic equality and strict-inequality witnesses for Taketa's bound on
  `DihedralGroup 4` and `TauCeti.HeisenbergGroup (ZMod 3) × DihedralGroup 4`.

## References

- Everett C. Dade, *Normal subgroups of M-groups need not be M-groups*, Mathematische Zeitschrift
  **133** (1973), 313--317, DOI `10.1007/bf01177871`.
- Larry Dornhoff, *M-groups and 2-groups*, Mathematische Zeitschrift **100** (1967), 226--256,
  DOI `10.1007/bf01109806`.
- Bertram Huppert, *Endliche Gruppen I*, Grundlehren der mathematischen Wissenschaften, Springer
  Berlin Heidelberg, 1967, DOI `10.1007/978-3-642-64981-3`, ISBN `9783642649820`.
- I. Martin Isaacs, *Character Theory of Finite Groups*, Pure and Applied Mathematics, Elsevier,
  1976, DOI `10.1016/s0079-8169(08)x6037-4`, ISBN `9780123745507`.
- I. Martin Isaacs, *Primitive characters, normal subgroups, and M-groups*, Mathematische
  Zeitschrift **177** (1981), 267--284, DOI `10.1007/bf01214205`.
-/

public section

open CategoryTheory Module TauCeti
open scoped commutatorElement

universe u v w

namespace PaperLib

/-! ### 1. Ordinary and Field Character Degree Sets -/

namespace RepresentationTheory

/-- The **character degree set** (or irreducible representation degree set) $\mathrm{cd}_k(G)$ of a
group $G$ over a field $k$: the set of natural numbers $n \in \mathbb{N}$ admitting an irreducible
$k$-linear representation of $G$ on the coordinate space `Fin n → k`. -/
def characterDegrees (k : Type u) (G : Type v) [Field k] [Group G] : Set ℕ :=
  {n : ℕ | ∃ ρ : Representation k G (Fin n → k), ρ.IsIrreducible}

/-- Definitional expansion of `PaperLib.RepresentationTheory.characterDegrees`. -/
theorem characterDegrees_def (k : Type u) (G : Type v) [Field k] [Group G] :
    characterDegrees k G = {n : ℕ | ∃ ρ : Representation k G (Fin n → k), ρ.IsIrreducible} := by
  rfl

/-- Membership characterization for `PaperLib.RepresentationTheory.characterDegrees`. -/
@[grind =]
theorem mem_characterDegrees_iff {k : Type u} {G : Type v} [Field k] [Group G] {n : ℕ} :
    n ∈ characterDegrees k G ↔ ∃ ρ : Representation k G (Fin n → k), ρ.IsIrreducible := by
  exact Iff.rfl

/-- A natural number `n` belongs to `PaperLib.RepresentationTheory.characterDegrees k G` if and
only if `n` is the vector-space dimension of some simple object `W : FDRep k G`. -/
theorem mem_characterDegrees_iff_exists_simple_fdRep {k : Type u} {G : Type v} [Field k]
    [Group G] {n : ℕ} :
    n ∈ characterDegrees k G ↔
      ∃ (W : FDRep k G) (_ : CategoryTheory.Simple W), Module.finrank k W = n := by
  rw [mem_characterDegrees_iff]
  constructor
  · rintro ⟨ρ, hρ⟩
    let W : FDRep k G := _root_.FDRep.of ρ
    have : _root_.Representation.IsIrreducible W.ρ := hρ
    exact ⟨W, _root_.FDRep.simple_of_isIrreducible W, Module.finrank_fin_fun k⟩
  · rintro ⟨W, _, rfl⟩
    have := _root_.FDRep.isIrreducible_of_simple W
    let e : W ≃ₗ[k] (Fin (Module.finrank k W) → k) := (Module.finBasis k W).equivFun
    let ρ₀ : Representation k G (Fin (Module.finrank k W) → k) :=
      { toFun g := e.conj (W.ρ g)
        map_one' := by simp [Module.End.one_eq_id, LinearEquiv.conj_id]
        map_mul' g h := by simp [Module.End.mul_eq_comp, LinearEquiv.conj_comp] }
    have he : ∀ (g : G) (v : W), e (W.ρ g v) = ρ₀ g (e v) := fun g v ↦ by
      simp [ρ₀, LinearEquiv.conj_apply_apply]
    exact ⟨ρ₀, _root_.Representation.isIrreducible_of_linearEquiv (ρ := W.ρ) (σ := ρ₀) e he ‹_›⟩

/-- Over a field of characteristic zero, `n ∈ PaperLib.RepresentationTheory.characterDegrees k G`
holds if and only if some irreducible character `χ ∈ TauCeti.irreducibleCharacters k G` takes value
`(n : k)` at `1`. -/
theorem mem_characterDegrees_iff_exists_irreducibleCharacters {k : Type u} {G : Type v} [Field k]
    [CharZero k] [Group G] {n : ℕ} :
    n ∈ characterDegrees k G ↔ ∃ χ ∈ irreducibleCharacters k G, χ 1 = (n : k) := by
  rw [mem_characterDegrees_iff]
  constructor
  · rintro ⟨ρ, hρ⟩
    refine ⟨ρ.character, mem_irreducibleCharacters_iff.mpr ⟨n, ρ, hρ, rfl⟩, ?_⟩
    rw [_root_.Representation.char_one, Module.finrank_fin_fun]
  · rintro ⟨χ, hχ, hdeg⟩
    rcases mem_irreducibleCharacters_iff.mp hχ with ⟨m, ρ, hρ, rfl⟩
    rw [_root_.Representation.char_one, Module.finrank_fin_fun, Nat.cast_inj] at hdeg
    exact hdeg ▸ ⟨ρ, hρ⟩

/-- For a group `G` with `[Invertible (Nat.card G : k)]` over an algebraically closed field `k`
of characteristic zero, the range of `TauCeti.characterDegree k` equals
`PaperLib.RepresentationTheory.characterDegrees k G`. -/
theorem range_characterDegree_eq_characterDegrees (k : Type u) (G : Type v) [Field k]
    [IsAlgClosed k] [CharZero k] [Group G] [Invertible (Nat.card G : k)] :
    Set.range (characterDegree k (G := G)) = characterDegrees k G := by
  ext n
  rw [Set.mem_range, mem_characterDegrees_iff_exists_irreducibleCharacters]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨irreducibleCharacter k i, irreducibleCharacter_mem k i, irreducibleCharacter_one k i⟩
  · rintro ⟨χ, hχ, hdeg⟩
    obtain ⟨i, rfl⟩ := exists_irreducibleCharacter_eq k hχ
    exact ⟨i, Nat.cast_injective (R := k) ((irreducibleCharacter_one k i).symm.trans hdeg)⟩

/-- Degree `1` always belongs to `PaperLib.RepresentationTheory.characterDegrees k G`, witnessed by
the trivial representation. -/
@[simp]
theorem one_mem_characterDegrees (k : Type u) (G : Type v) [Field k] [Group G] :
    1 ∈ characterDegrees k G := by
  rw [mem_characterDegrees_iff_exists_simple_fdRep]
  exact ⟨_root_.FDRep.ofLinearCharacter (1 : G →* kˣ), inferInstance,
    _root_.FDRep.finrank_ofLinearCharacter _⟩

/-- `PaperLib.RepresentationTheory.characterDegrees k G` is always nonempty. -/
theorem nonempty_characterDegrees (k : Type u) (G : Type v) [Field k] [Group G] :
    (characterDegrees k G).Nonempty :=
  ⟨1, one_mem_characterDegrees k G⟩

/-- Every degree in `PaperLib.RepresentationTheory.characterDegrees k G` is strictly positive. -/
theorem pos_of_mem_characterDegrees {k : Type u} {G : Type v} [Field k] [Group G] {n : ℕ}
    (hn : n ∈ characterDegrees k G) : 0 < n := by
  obtain ⟨ρ, hρ⟩ := mem_characterDegrees_iff.mp hn
  have := hρ.nontrivial
  simpa using Module.finrank_pos (R := k) (M := Fin n → k)

/-- Over an algebraically closed field of characteristic zero, every member of
`PaperLib.RepresentationTheory.characterDegrees k G` divides `Nat.card G`. -/
theorem dvd_card_of_mem_characterDegrees {k : Type u} {G : Type v} [Field k] [IsAlgClosed k]
    [CharZero k] [Group G] {n : ℕ} (hn : n ∈ characterDegrees k G) :
    n ∣ Nat.card G := by
  obtain ⟨ρ, hρ⟩ := mem_characterDegrees_iff.mp hn
  have := hρ
  simpa using _root_.Representation.finrank_dvd_card ρ

/-- Over an algebraically closed field of characteristic zero,
`PaperLib.RepresentationTheory.characterDegrees k G` is finite for every finite group `G`. -/
theorem finite_characterDegrees (k : Type u) (G : Type v) [Field k] [IsAlgClosed k] [CharZero k]
    [Group G] [Finite G] : (characterDegrees k G).Finite := by
  let _ : Invertible (Nat.card G : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [← range_characterDegree_eq_characterDegrees k G]
  exact Set.finite_range _

/-- Isomorphic groups (possibly in distinct universes) have identical character degree sets. -/
theorem characterDegrees_congr {k : Type u} {G : Type v} {G' : Type w} [Field k] [Group G]
    [Group G'] (e : G ≃* G') : characterDegrees k G = characterDegrees k G' := by
  refine Set.Subset.antisymm (fun n hn ↦ ?_) (fun n hn ↦ ?_)
  · obtain ⟨ρ, hρ⟩ := mem_characterDegrees_iff.mp hn
    exact ⟨ρ.comp e.symm.toMonoidHom,
      (MonoidHom.isIrreducible_comp_surjective_iff e.symm.toMonoidHom e.symm.surjective ρ).mpr hρ⟩
  · obtain ⟨ρ, hρ⟩ := mem_characterDegrees_iff.mp hn
    exact ⟨ρ.comp e.toMonoidHom,
      (MonoidHom.isIrreducible_comp_surjective_iff e.toMonoidHom e.surjective ρ).mpr hρ⟩

/-- Inflation along `G →* G ⧸ N` embeds
`PaperLib.RepresentationTheory.characterDegrees k (G ⧸ N)` into
`PaperLib.RepresentationTheory.characterDegrees k G`. -/
theorem characterDegrees_quotient_subset (k : Type u) {G : Type v} [Field k] [Group G]
    (N : Subgroup G) [N.Normal] :
    characterDegrees k (G ⧸ N) ⊆ characterDegrees k G := by
  intro n hn
  obtain ⟨U, _, rfl⟩ := mem_characterDegrees_iff_exists_simple_fdRep.mp hn
  exact mem_characterDegrees_iff_exists_simple_fdRep.mpr
    ⟨inflFDRep N U, (simple_inflFDRep_iff N U).mpr ‹_›, finrank_inflFDRep N U⟩

/-- For a finite group `G` over an algebraically closed field `k` of characteristic zero,
`PaperLib.RepresentationTheory.characterDegrees k G = {1}` holds if and only if `G` is
commutative. -/
theorem characterDegrees_eq_singleton_one_iff_isMulCommutative (k : Type u) (G : Type v) [Field k]
    [IsAlgClosed k] [CharZero k] [Group G] [Finite G] :
    characterDegrees k G = {1} ↔ IsMulCommutative G := by
  let _ : Invertible (Nat.card G : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [← range_characterDegree_eq_characterDegrees k G,
    isMulCommutative_iff_forall_characterDegree_eq_one (k := k)]
  constructor
  · intro h i
    exact Set.mem_singleton_iff.mp (h ▸ Set.mem_range_self i)
  · intro hall
    refine Set.Subset.antisymm ?_
      (Set.singleton_subset_iff.mpr (range_characterDegree_eq_characterDegrees k G ▸
        one_mem_characterDegrees k G))
    rintro _ ⟨i, rfl⟩
    exact Set.mem_singleton_iff.mpr (hall i)

end RepresentationTheory

/-! ### 2. Taketa's Derived-Length Bound -/

namespace FDRep

/-- **Taketa's Derived-Length Bound**: over an algebraically closed field `K` of characteristic
zero, every finite $M$-group `G` over `K` has derived length at most the cardinality of
`PaperLib.RepresentationTheory.characterDegrees K G`. -/
theorem IsMGroup.derivedLength_le_ncard_characterDegrees {K : Type u} {G : Type v}
    [Field K] [IsAlgClosed K] [CharZero K] [Group G] [Finite G]
    (hG : _root_.FDRep.IsMGroup K G) :
    _root_.Group.derivedLength G ≤ (RepresentationTheory.characterDegrees K G).ncard := by
  have : _root_.Group.IsSolvable G := PaperLib.FDRep.IsMGroup.isSolvable hG
  set hfin := RepresentationTheory.finite_characterDegrees K G
  set s : Finset ℕ := hfin.toFinset
  have hncard : (RepresentationTheory.characterDegrees K G).ncard = s.card :=
    Set.ncard_eq_toFinset_card _ hfin
  have h1s : 1 ∈ s := hfin.mem_toFinset.mpr (RepresentationTheory.one_mem_characterDegrees K G)
  have hs_pos : 0 < s.card := Finset.card_pos.mpr ⟨1, h1s⟩
  have : NeZero s.card := ⟨hs_pos.ne'⟩
  let e : Fin s.card ≃o s := s.orderIsoOfFin rfl
  have he0 : (e ⟨0, hs_pos⟩ : ℕ) = 1 := by
    apply le_antisymm
    · have hle : e ⟨0, hs_pos⟩ ≤ ⟨1, h1s⟩ :=
        e.symm.le_iff_le.mp (by rw [OrderIso.symm_apply_apply]; exact Fin.zero_le _)
      exact Subtype.coe_le_coe.mpr hle
    · exact RepresentationTheory.pos_of_mem_characterDegrees
        (hfin.mem_toFinset.mp (e ⟨0, hs_pos⟩).2)
  have hstep : ∀ (j : ℕ) (hj : j < s.card) (W : FDRep K G) [Simple W],
      Module.finrank K W ≤ (e ⟨j, hj⟩ : ℕ) →
        _root_.Subgroup.derivedSeries G (j + 1) ≤ W.ρ.ker := by
    intro j
    induction j with
    | zero =>
      intro hj W _ hle
      rw [he0] at hle
      have := (_root_.FDRep.isIrreducible_of_simple W).nontrivial
      have hpos : 0 < Module.finrank K W := Module.finrank_pos
      have hdim1 : Module.finrank K W = 1 := by omega
      rw [_root_.Subgroup.derivedSeries_one]
      exact _root_.Representation.commutator_le_ker_of_finrank_eq_one W.ρ hdim1
    | succ j ih =>
      intro hj W _ hle
      have hj' : j < s.card := Nat.lt_of_succ_lt hj
      have hmemW : Module.finrank K W ∈ s := hfin.mem_toFinset.mpr
        (RepresentationTheory.mem_characterDegrees_iff_exists_simple_fdRep.mpr ⟨W, ‹_›, rfl⟩)
      by_cases hlt : Module.finrank K W < (e ⟨j + 1, hj⟩ : ℕ)
      · have hle_prev : Module.finrank K W ≤ (e ⟨j, hj'⟩ : ℕ) := by
          let idx := e.symm ⟨Module.finrank K W, hmemW⟩
          have hidx_lt : idx < ⟨j + 1, hj⟩ := by
            rw [← e.lt_iff_lt, OrderIso.apply_symm_apply]
            exact Subtype.mk_lt_mk.mpr hlt
          have hidx_val_lt : idx.1 < j + 1 := Fin.lt_def.mp hidx_lt
          have hidx_le : idx ≤ ⟨j, hj'⟩ :=
            Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp hidx_val_lt)
          have hval : ⟨Module.finrank K W, hmemW⟩ ≤ e ⟨j, hj'⟩ := by
            simpa only [idx, OrderIso.apply_symm_apply] using e.monotone hidx_le
          exact Subtype.coe_le_coe.mpr hval
        exact (_root_.Subgroup.derivedSeries_antitone G (Nat.le_succ (j + 1))).trans
          (ih hj' W hle_prev)
      · have hdim_eq : Module.finrank K W = (e ⟨j + 1, hj⟩ : ℕ) := by omega
        obtain ⟨H, hH, χ, ⟨iso⟩⟩ := hG.isMonomial (W := W)
        have hidx_eq : H.index = (e ⟨j + 1, hj⟩ : ℕ) := by
          have hdim_ind : Module.finrank K W = H.index := by
            rw [(_root_.FDRep.isoToLinearEquiv iso).finrank_eq]
            exact @TauCeti.finrank_indFDRep_ofLinearCharacter K G _ _ H hH χ
          exact hdim_ind.symm.trans hdim_eq
        have hmin : ∀ (W' : FDRep K G) [Simple W'], Module.finrank K W' < H.index →
            _root_.Subgroup.derivedSeries G (j + 1) ≤ W'.ρ.ker := by
          intro W' _ hlt'
          have hmemW' : Module.finrank K W' ∈ s := hfin.mem_toFinset.mpr
            (RepresentationTheory.mem_characterDegrees_iff_exists_simple_fdRep.mpr ⟨W', ‹_›, rfl⟩)
          let idx' := e.symm ⟨Module.finrank K W', hmemW'⟩
          have hidx'_lt : idx' < ⟨j + 1, hj⟩ := by
            rw [← e.lt_iff_lt, OrderIso.apply_symm_apply]
            exact Subtype.mk_lt_mk.mpr (hidx_eq ▸ hlt')
          have hidx'_val_lt : idx'.1 < j + 1 := Fin.lt_def.mp hidx'_lt
          have hidx'_le : idx' ≤ ⟨j, hj'⟩ :=
            Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp hidx'_val_lt)
          have hval : ⟨Module.finrank K W', hmemW'⟩ ≤ e ⟨j, hj'⟩ := by
            simpa only [idx', OrderIso.apply_symm_apply] using e.monotone hidx'_le
          exact ih hj' W' (Subtype.coe_le_coe.mpr hval)
        have hGH : _root_.Subgroup.derivedSeries G (j + 1) ≤ H :=
          PaperLib.FDRep.le_subgroup_of_forall_lt_index_le_ker hmin
        have hcomm_H : _root_.commutator H ≤ χ.ker :=
          _root_.Group.Abelianization.commutator_le_ker χ
        have hG_succ_le_map : _root_.Subgroup.derivedSeries G (j + 2) ≤ χ.ker.map H.subtype := by
          rw [show j + 2 = (j + 1) + 1 from rfl, _root_.Subgroup.derivedSeries_succ]
          refine (_root_.Subgroup.commutator_mono hGH hGH).trans ?_
          have hmap_comm : (_root_.commutator H).map H.subtype = ⁅H, H⁆ := by
            rw [_root_.commutator_def, _root_.Subgroup.map_commutator, _root_.Subgroup.map_top,
              _root_.Subgroup.range_subtype]
          rw [← hmap_comm]
          exact _root_.Subgroup.map_mono hcomm_H
        have : (_root_.Subgroup.derivedSeries G (j + 2)).Normal :=
          _root_.Subgroup.derivedSeries_normal G (j + 2)
        have hcore : _root_.Subgroup.derivedSeries G (j + 2) ≤ (χ.ker.map H.subtype).normalCore :=
          _root_.Subgroup.normal_le_normalCore.mpr hG_succ_le_map
        rw [PaperLib.FDRep.ker_eq_of_iso iso, _root_.FDRep.ker_indFDRep_ofLinearCharacter]
        exact hcore
  rw [hncard, _root_.Group.derivedLength_le_iff]
  have hlast_lt : s.card - 1 < s.card := Nat.sub_lt hs_pos Nat.one_pos
  have hall_ker : _root_.Subgroup.derivedSeries G s.card ≤
      ⨅ (W : FDRep K G) (_ : Simple W), W.ρ.ker := by
    refine le_iInf₂ fun W _ ↦ ?_
    have hmemW : Module.finrank K W ∈ s := hfin.mem_toFinset.mpr
      (RepresentationTheory.mem_characterDegrees_iff_exists_simple_fdRep.mpr ⟨W, ‹_›, rfl⟩)
    let idx := e.symm ⟨Module.finrank K W, hmemW⟩
    have hidx_le : idx ≤ ⟨s.card - 1, hlast_lt⟩ :=
      Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt idx.2)
    have hval : ⟨Module.finrank K W, hmemW⟩ ≤ e ⟨s.card - 1, hlast_lt⟩ := by
      simpa only [idx, OrderIso.apply_symm_apply] using e.monotone hidx_le
    have hker := hstep (s.card - 1) hlast_lt W (Subtype.coe_le_coe.mpr hval)
    rwa [Nat.sub_add_cancel hs_pos] at hker
  rwa [PaperLib.FDRep.iInf_ker_simple_eq_bot_of_charZero K G, le_bot_iff] at hall_ker

end FDRep

namespace Group

/-- Over an algebraically closed field `K` of characteristic zero, every finite nilpotent group `G`
satisfies
`Group.derivedLength G ≤ (PaperLib.RepresentationTheory.characterDegrees K G).ncard`. -/
theorem derivedLength_le_ncard_characterDegrees_of_isNilpotent (K : Type u) (G : Type v)
    [Field K] [IsAlgClosed K] [CharZero K] [Group G] [Finite G] [_root_.Group.IsNilpotent G] :
    _root_.Group.derivedLength G ≤ (RepresentationTheory.characterDegrees K G).ncard :=
  PaperLib.FDRep.IsMGroup.derivedLength_le_ncard_characterDegrees
    (_root_.FDRep.isMGroup_of_isNilpotent (k := K) (G := G))

end Group

/-! ### 3. Groups of Order $p^6$ -/

namespace RepresentationTheory

/-- Over an algebraically closed field `K` of characteristic zero, the character degree set of any
group `P` of order `p ^ 6` (`p` prime) is contained in `{1, p, p ^ 2}`. -/
theorem characterDegrees_subset_of_card_eq_prime_pow_six (K : Type u) {P : Type v} [Field K]
    [IsAlgClosed K] [CharZero K] [Group P] {p : ℕ} (hp : p.Prime) (hcard : Nat.card P = p ^ 6) :
    characterDegrees K P ⊆ {1, p, p ^ 2} := by
  have hne0 : Nat.card P ≠ 0 := by rw [hcard]; exact pow_ne_zero 6 hp.ne_zero
  have : Finite P := Nat.finite_of_card_ne_zero hne0
  let _ : Invertible (Nat.card P : K) := invertibleOfNonzero (Nat.cast_ne_zero.mpr hne0)
  intro d hd
  have hdvd : d ∣ p ^ 6 := hcard ▸ dvd_card_of_mem_characterDegrees hd
  obtain ⟨k, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  by_cases hk : k ≤ 2
  · interval_cases k <;> simp [pow_zero, pow_one]
  · exfalso
    have hk3 : 3 ≤ k := by omega
    obtain ⟨i₀, hi₀⟩ := exists_irreducibleCharacter_eq_one K P
    have hd0 : characterDegree K i₀ = 1 := by
      have h1 := congrFun hi₀ 1
      rw [irreducibleCharacter_one] at h1
      exact_mod_cast h1
    rw [← range_characterDegree_eq_characterDegrees K P] at hd
    obtain ⟨i, hi⟩ := hd
    have hp2 : 2 ≤ p := hp.two_le
    have hpow_ge : p ^ 3 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk3
    have hgt1_p3 : 1 < p ^ 3 := one_lt_pow₀ hp.one_lt (by decide)
    have hgt1 : 1 < p ^ k := lt_of_lt_of_le hgt1_p3 hpow_ge
    have hne_i : i ≠ i₀ := fun heq ↦ by rw [heq, hd0] at hi; omega
    have hsum := sum_characterDegree_sq_eq_card (k := K) (G := P)
    have hsub : ({i₀, i} : Finset (Fin (Nat.card (ConjClasses P)))) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset (f := fun j ↦ characterDegree K j ^ 2) hsub
    rw [Finset.sum_pair hne_i.symm, hd0, hi, hsum, hcard] at hle
    have hsq : p ^ 6 ≤ (p ^ k) ^ 2 := by
      calc p ^ 6 = (p ^ 3) ^ 2 := by ring
        _ ≤ (p ^ k) ^ 2 := Nat.pow_le_pow_left hpow_ge 2
    omega

/-- Over an algebraically closed field `K` of characteristic zero, any group `P` of order `p ^ 6`
(`p` prime) and derived length `3` has exact character degree set `{1, p, p ^ 2}` of cardinality
`3`. -/
theorem characterDegrees_eq_of_card_eq_prime_pow_six_of_derivedLength_eq_three (K : Type u)
    {P : Type v} [Field K] [IsAlgClosed K] [CharZero K] [Group P] {p : ℕ} (hp : p.Prime)
    (hcard : Nat.card P = p ^ 6) (hdl : _root_.Group.derivedLength P = 3) :
    characterDegrees K P = {1, p, p ^ 2} ∧ (characterDegrees K P).ncard = 3 := by
  have hne0 : Nat.card P ≠ 0 := by rw [hcard]; exact pow_ne_zero 6 hp.ne_zero
  have : Finite P := Nat.finite_of_card_ne_zero hne0
  have : Fact p.Prime := ⟨hp⟩
  have : _root_.Group.IsNilpotent P := (IsPGroup.of_card hcard).isNilpotent
  let t : Finset ℕ := {1, p, p ^ 2}
  have ht_coe : (t : Set ℕ) = {1, p, p ^ 2} := by simp [t]
  have hp2 : 2 ≤ p := hp.two_le
  have ht_card : t.card = 3 := by
    have h1p : (1 : ℕ) ≠ p := by omega
    have h1p2 : (1 : ℕ) ≠ p ^ 2 := by nlinarith
    have hpp2 : p ≠ p ^ 2 := by nlinarith
    simp [t, h1p, h1p2, hpp2]
  have hsub : characterDegrees K P ⊆ (t : Set ℕ) :=
    ht_coe ▸ characterDegrees_subset_of_card_eq_prime_pow_six K hp hcard
  have hge3 : 3 ≤ (characterDegrees K P).ncard :=
    hdl ▸ PaperLib.Group.derivedLength_le_ncard_characterDegrees_of_isNilpotent K P
  have hle3 : (characterDegrees K P).ncard ≤ 3 :=
    (Set.ncard_le_ncard hsub t.finite_toSet).trans_eq ((Set.ncard_coe_finset t).trans ht_card)
  have hncard3 : (characterDegrees K P).ncard = 3 := le_antisymm hle3 hge3
  have heq : characterDegrees K P = (t : Set ℕ) :=
    Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_coe_finset, ht_card, hncard3])
      t.finite_toSet
  exact ⟨heq.trans ht_coe, hncard3⟩

end RepresentationTheory

/-! ### 4. Extraspecial $p$-Groups and Central-Fixing Cyclic Extensions -/

namespace IsExtraspecialPGroup

/-- For an extraspecial $p$-group `G` (not assumed finite) and any simple representation
`W : FDRep K G` over an algebraically closed field `K` whose kernel does not contain
`Subgroup.center G`, the character `W.character` vanishes at every element outside
`Subgroup.center G`. -/
theorem character_apply_eq_zero_of_notMem_center {K : Type u} {G : Type v} [Field K]
    [IsAlgClosed K] [Group G] {p : ℕ} [Fact p.Prime] (hG : _root_.IsExtraspecialPGroup p G)
    (W : FDRep K G) [Simple W] (hker : ¬ _root_.Subgroup.center G ≤ W.ρ.ker) {g : G}
    (hg : g ∉ _root_.Subgroup.center G) :
    W.character g = 0 := by
  have hW : _root_.Representation.IsIrreducible W.ρ := _root_.FDRep.isIrreducible_of_simple W
  have : Nontrivial W := hW.nontrivial
  have hker_bot : W.ρ.ker = ⊥ := by
    by_contra hne
    exact hker (hG.center_le_of_normal_ne_bot hne)
  have hex_h : ∃ h : G, ⁅h, g⁆ ≠ 1 := by
    by_contra! hall
    refine hg (_root_.Subgroup.mem_center_iff.mpr fun h ↦ ?_)
    exact commutatorElement_eq_one_iff_mul_comm.mp (hall h)
  obtain ⟨h, hcomm_ne⟩ := hex_h
  set z : G := ⁅h, g⁆
  have hz_center : z ∈ _root_.Subgroup.center G :=
    (isExtraspecialPGroup_iff.mp hG).2.2.1.le (_root_.commutator_def G ▸
      _root_.Subgroup.commutator_mem_commutator (_root_.Subgroup.mem_top h)
        (_root_.Subgroup.mem_top g))
  have hz_sc : z ∈ _root_.Representation.scalarCenter W.ρ :=
    (_root_.Representation.center_le_scalarCenter W.ρ) hz_center
  set u : Kˣ := _root_.Representation.scalarCenterHom W.ρ ⟨z, hz_sc⟩
  have hu_act : W.ρ z = (u : K) • (1 : Module.End K W) :=
    _root_.Representation.apply_coe_eq_scalarCenterHom_smul W.ρ ⟨z, hz_sc⟩
  have hu_ne1 : (u : K) ≠ 1 := by
    intro hu1
    have hz_ker : z ∈ W.ρ.ker := by
      rw [MonoidHom.mem_ker, hu_act, hu1, one_smul]
    rw [hker_bot, _root_.Subgroup.mem_bot] at hz_ker
    exact hcomm_ne hz_ker
  have hconj_eq : h * g * h⁻¹ = z * g := by
    simp only [z, commutatorElement_def]
    group
  have hchar_conj : W.character (h * g * h⁻¹) = W.character g := W.char_conj g h
  have hchar_zg : W.character (z * g) = (u : K) * W.character g := by
    rw [_root_.FDRep.character, map_mul, hu_act, smul_mul_assoc, one_mul, map_smul, smul_eq_mul]
    rfl
  rw [hconj_eq, hchar_zg] at hchar_conj
  have hsub0 : ((u : K) - 1) * W.character g = 0 := by linear_combination hchar_conj
  exact (mul_eq_zero.mp hsub0).resolve_left (sub_ne_zero.mpr hu_ne1)

/-- For an extraspecial $p$-group `G` of order `p ^ (2 * n + 1)` (`1 ≤ n`) over an algebraically
closed field `K` of characteristic zero, every simple `W : FDRep K G` with
`¬ Subgroup.center G ≤ W.ρ.ker` has dimension `Module.finrank K W = p ^ n`. -/
theorem finrank_eq_prime_pow_of_not_center_le_ker {K : Type u} {G : Type v} [Field K]
    [IsAlgClosed K] [CharZero K] [Group G] {p n : ℕ} [Fact p.Prime]
    (hG : _root_.IsExtraspecialPGroup p G) (hcard : Nat.card G = p ^ (2 * n + 1))
    (W : FDRep K G) [Simple W] (hker : ¬ _root_.Subgroup.center G ≤ W.ρ.ker) :
    Module.finrank K W = p ^ n := by
  have hp : p.Prime := Fact.out
  have hne0 : Nat.card G ≠ 0 := by rw [hcard]; exact pow_ne_zero _ hp.ne_zero
  have : Finite G := Nat.finite_of_card_ne_zero hne0
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Invertible (Nat.card G : K) := invertibleOfNonzero (Nat.cast_ne_zero.mpr hne0)
  have hW : _root_.Representation.IsIrreducible W.ρ := _root_.FDRep.isIrreducible_of_simple W
  have : Nontrivial W := hW.nontrivial
  have horth : ∑ g : G, W.character g * W.character g⁻¹ = (Nat.card G : K) := by
    have h := _root_.Representation.char_orthonormal W.ρ W.ρ
    have hself : Nonempty (_root_.Representation.Equiv W.ρ W.ρ) := ⟨.refl W.ρ⟩
    rw [ite_eq_left hself, inv_mul_eq_iff_eq_mul₀ (Nat.cast_ne_zero.mpr hne0), mul_one] at h
    exact h
  let Z : Finset G := (_root_.Subgroup.center G : Set G).toFinset
  have hZ_card : Z.card = p := by
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
    exact (isExtraspecialPGroup_iff.mp hG).2.2.2
  have hsum_Z : ∑ g : G, W.character g * W.character g⁻¹ =
      ∑ g ∈ Z, W.character g * W.character g⁻¹ := by
    refine (Finset.sum_subset (Finset.subset_univ Z) fun g _ hgZ ↦ ?_).symm
    have hg_notZ : g ∉ _root_.Subgroup.center G := fun hg ↦ hgZ (Set.mem_toFinset.mpr hg)
    rw [character_apply_eq_zero_of_notMem_center hG W hker hg_notZ, zero_mul]
  have hterm_Z : ∀ g ∈ Z, W.character g * W.character g⁻¹ = ((Module.finrank K W : K) ^ 2) := by
    intro g hgZ
    have hg_cent : g ∈ _root_.Subgroup.center G := Set.mem_toFinset.mp hgZ
    have hg_sc : g ∈ _root_.Representation.scalarCenter W.ρ :=
      (_root_.Representation.center_le_scalarCenter W.ρ) hg_cent
    have hginv_sc : g⁻¹ ∈ _root_.Representation.scalarCenter W.ρ :=
      (_root_.Representation.scalarCenter W.ρ).inv_mem hg_sc
    have hc1 := _root_.Representation.char_apply_of_mem_scalarCenter W.ρ ⟨g, hg_sc⟩
    have hc2 := _root_.Representation.char_apply_of_mem_scalarCenter W.ρ ⟨g⁻¹, hginv_sc⟩
    have hinv_sub : (⟨g⁻¹, hginv_sc⟩ : _root_.Representation.scalarCenter W.ρ) =
        (⟨g, hg_sc⟩ : _root_.Representation.scalarCenter W.ρ)⁻¹ := rfl
    rw [← _root_.FDRep.character_ρ, ← _root_.FDRep.character_ρ, hc1, hc2, hinv_sub, map_inv,
      Units.val_inv_eq_inv_val]
    set u : Kˣ := _root_.Representation.scalarCenterHom W.ρ ⟨g, hg_sc⟩
    calc ((Module.finrank K W : K) * (u : K)) * ((Module.finrank K W : K) * (u : K)⁻¹)
        = (Module.finrank K W : K) ^ 2 * ((u : K) * (u : K)⁻¹) := by ring
      _ = (Module.finrank K W : K) ^ 2 := by rw [mul_inv_cancel₀ u.ne_zero, mul_one]
  rw [hsum_Z, Finset.sum_congr rfl hterm_Z, Finset.sum_const, nsmul_eq_mul, hZ_card, hcard] at horth
  have hnat : p * Module.finrank K W ^ 2 = p ^ (2 * n + 1) := by exact_mod_cast horth
  have hrhs : p ^ (2 * n + 1) = p * (p ^ n) ^ 2 := by ring
  have hsq : Module.finrank K W ^ 2 = (p ^ n) ^ 2 :=
    Nat.mul_left_cancel hp.pos (hnat.trans hrhs)
  exact (sq_eq_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp hsq

/-- Over an algebraically closed field `K` of characteristic zero, the character degree set of an
extraspecial $p$-group `G` of order `p ^ (2 * n + 1)` is `{1, p ^ n}` (automatically forcing
`1 ≤ n` since `G` is nonabelian). -/
theorem characterDegrees_eq {K : Type u} {G : Type v} [Field K] [IsAlgClosed K] [CharZero K]
    [Group G] {p n : ℕ} [Fact p.Prime] (hG : _root_.IsExtraspecialPGroup p G)
    (hcard : Nat.card G = p ^ (2 * n + 1)) :
    RepresentationTheory.characterDegrees K G = {1, p ^ n} := by
  have hp : p.Prime := Fact.out
  have hne0 : Nat.card G ≠ 0 := by rw [hcard]; exact pow_ne_zero _ hp.ne_zero
  have : Finite G := Nat.finite_of_card_ne_zero hne0
  let _ : Invertible (Nat.card G : K) := invertibleOfNonzero (Nat.cast_ne_zero.mpr hne0)
  obtain ⟨_, _, hcommZ, _⟩ := isExtraspecialPGroup_iff.mp hG
  have hdim1_of_ker : ∀ (W : FDRep K G) [Simple W], _root_.Subgroup.center G ≤ W.ρ.ker →
      Module.finrank K W = 1 := by
    intro W _ hker
    have hcomm_ker : _root_.commutator G ≤ W.ρ.ker := hcommZ.trans_le hker
    have : _root_.Representation.IsTrivial (W.ρ.comp (_root_.commutator G).subtype) :=
      ⟨fun x ↦ MonoidHom.mem_ker.mp (hcomm_ker x.2)⟩
    let ρbar := _root_.Representation.ofQuotient W.ρ (_root_.commutator G)
    have hW : _root_.Representation.IsIrreducible W.ρ := _root_.FDRep.isIrreducible_of_simple W
    have hIrr : ρbar.IsIrreducible := by
      have hcomp := _root_.Representation.ofQuotient_comp_mk' W.ρ (_root_.commutator G)
      rwa [← hcomp, MonoidHom.isIrreducible_comp_surjective_iff _
        (QuotientGroup.mk'_surjective _)] at hW
    let Wbar : FDRep K (_root_.Group.Abelianization G) := _root_.FDRep.of ρbar
    have : _root_.Representation.IsIrreducible Wbar.ρ := hIrr
    have : Simple Wbar := _root_.FDRep.simple_of_isIrreducible Wbar
    have hmem_ab : Module.finrank K W ∈
        RepresentationTheory.characterDegrees K (_root_.Group.Abelianization G) :=
      RepresentationTheory.mem_characterDegrees_iff_exists_simple_fdRep.mpr ⟨Wbar, ‹_›, rfl⟩
    have hab_eq : RepresentationTheory.characterDegrees K (_root_.Group.Abelianization G) = {1} :=
      (RepresentationTheory.characterDegrees_eq_singleton_one_iff_isMulCommutative
        K (_root_.Group.Abelianization G)).mpr inferInstance
    exact Set.mem_singleton_iff.mp (hab_eq ▸ hmem_ab)
  refine Set.Subset.antisymm ?_ ?_
  · intro d hd
    obtain ⟨W, _, rfl⟩ := RepresentationTheory.mem_characterDegrees_iff_exists_simple_fdRep.mp hd
    by_cases hker : _root_.Subgroup.center G ≤ W.ρ.ker
    · exact Or.inl (hdim1_of_ker W hker)
    · exact Or.inr (finrank_eq_prime_pow_of_not_center_le_ker hG hcard W hker)
  · rintro d (rfl | rfl)
    · exact RepresentationTheory.one_mem_characterDegrees K G
    · by_contra hnot
      have hall1 : ∀ m ∈ RepresentationTheory.characterDegrees K G, m = 1 := by
        intro m hm
        obtain ⟨W, _, rfl⟩ :=
          RepresentationTheory.mem_characterDegrees_iff_exists_simple_fdRep.mp hm
        by_cases hker : _root_.Subgroup.center G ≤ W.ρ.ker
        · exact hdim1_of_ker W hker
        · have heq := finrank_eq_prime_pow_of_not_center_le_ker hG hcard W hker
          exact absurd (heq ▸ hm) hnot
      have hcomm : IsMulCommutative G :=
        (RepresentationTheory.characterDegrees_eq_singleton_one_iff_isMulCommutative K G).mp <|
          Set.Subset.antisymm (fun m hm ↦ Set.mem_singleton_iff.mpr (hall1 m hm))
            (Set.singleton_subset_iff.mpr (RepresentationTheory.one_mem_characterDegrees K G))
      exact hG.not_isMulCommutative hcomm

/-- **Character Degrees of Central-Fixing Cyclic Extensions of Extraspecial $p$-Groups**: let `P`
be a finite group and let `N ⊴ P` be a normal subgroup that is an extraspecial $p$-group of order
`p ^ (2 * n + 1)` with cyclic quotient `P ⧸ N` and central center
`(Subgroup.center N).map N.subtype ≤ Subgroup.center P`. Over an algebraically closed field `K` of
characteristic zero, every `d ∈ PaperLib.RepresentationTheory.characterDegrees K P` satisfies
`d ∣ N.index ∨ d = p ^ n`. -/
theorem characterDegrees_subset_of_normal_isCyclic_quotient {K : Type u} {P : Type v} [Field K]
    [IsAlgClosed K] [CharZero K] [Group P] [Finite P] {p n : ℕ} [Fact p.Prime]
    {N : Subgroup P} [N.Normal] (hN : _root_.IsExtraspecialPGroup p N)
    (hcardN : Nat.card N = p ^ (2 * n + 1)) [IsCyclic (P ⧸ N)]
    (hcent : (_root_.Subgroup.center N).map N.subtype ≤ _root_.Subgroup.center P) :
    ∀ d ∈ RepresentationTheory.characterDegrees K P, d ∣ N.index ∨ d = p ^ n := by
  intro d hd
  obtain ⟨W, _, rfl⟩ := RepresentationTheory.mem_characterDegrees_iff_exists_simple_fdRep.mp hd
  set Z : Subgroup P := (_root_.Subgroup.center N).map N.subtype
  have hZ_norm : Z.Normal := _root_.Subgroup.normal_of_le_center hcent
  have hZ_le_N : Z ≤ N := _root_.Subgroup.map_subtype_le (_root_.Subgroup.center N)
  by_cases hZW : Z ≤ W.ρ.ker
  · left
    have : _root_.Representation.IsTrivial (W.ρ.comp Z.subtype) :=
      ⟨fun x ↦ MonoidHom.mem_ker.mp (hZW x.2)⟩
    let ρbar := _root_.Representation.ofQuotient W.ρ Z
    have hW : _root_.Representation.IsIrreducible W.ρ := _root_.FDRep.isIrreducible_of_simple W
    have hIrr : ρbar.IsIrreducible := by
      have hcomp := _root_.Representation.ofQuotient_comp_mk' W.ρ Z
      rwa [← hcomp, MonoidHom.isIrreducible_comp_surjective_iff _
        (QuotientGroup.mk'_surjective Z)] at hW
    let Wbar : FDRep K (P ⧸ Z) := _root_.FDRep.of ρbar
    have : _root_.Representation.IsIrreducible Wbar.ρ := hIrr
    have : Simple Wbar := _root_.FDRep.simple_of_isIrreducible Wbar
    let Nbar : Subgroup (P ⧸ Z) := N.map (QuotientGroup.mk' Z)
    have : Nbar.Normal := _root_.Subgroup.Normal.map ‹N.Normal› (QuotientGroup.mk' Z)
      (QuotientGroup.mk'_surjective Z)
    have hcommN_eq_Z : (_root_.commutator N).map N.subtype = Z := by
      rw [(isExtraspecialPGroup_iff.mp hN).2.2.1]
    have : IsMulCommutative Nbar := by
      refine ⟨⟨fun a b ↦ ?_⟩⟩
      rcases a with ⟨_, x, hxN, rfl⟩
      rcases b with ⟨_, y, hyN, rfl⟩
      apply Subtype.ext
      change QuotientGroup.mk' Z x * QuotientGroup.mk' Z y =
        QuotientGroup.mk' Z y * QuotientGroup.mk' Z x
      refine commutatorElement_eq_one_iff_mul_comm.mp ?_
      rw [← map_commutatorElement, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      have hmem_c : ⁅(⟨x, hxN⟩ : N), ⟨y, hyN⟩⁆ ∈ _root_.commutator N :=
        _root_.commutator_def N ▸
          _root_.Subgroup.commutator_mem_commutator (_root_.Subgroup.mem_top _)
            (_root_.Subgroup.mem_top _)
      exact hcommN_eq_Z ▸ ⟨⁅(⟨x, hxN⟩ : N), ⟨y, hyN⟩⁆, hmem_c, rfl⟩
    have hdvd_bar : Module.finrank K Wbar ∣ Nbar.index :=
      Wbar.finrank_dvd_index_of_normal_of_isMulCommutative Nbar
    have hidx_eq : Nbar.index = N.index := by
      refine _root_.Subgroup.index_map_eq N (QuotientGroup.mk'_surjective Z) ?_
      rw [QuotientGroup.ker_mk']
      exact hZ_le_N
    have hdim_eq : Module.finrank K Wbar = Module.finrank K W := rfl
    rwa [hdim_eq, hidx_eq] at hdvd_bar
  · right
    have hW : _root_.Representation.IsIrreducible W.ρ := _root_.FDRep.isIrreducible_of_simple W
    have : Nontrivial W := hW.nontrivial
    obtain ⟨σ, hσ⟩ := _root_.Representation.exists_isAtom (W.ρ.comp N.subtype)
    let A : FDRep K N := _root_.FDRep.of σ.toRepresentation
    have : _root_.Representation.IsIrreducible A.ρ :=
      _root_.Representation.isIrreducible_toRepresentation_of_isAtom hσ
    have : Simple A := _root_.FDRep.simple_of_isIrreducible A
    have hWA : W.LiesOver N.subtype A := _root_.FDRep.liesOver_of_ne_bot W N.subtype hσ.1
    have hnot_ZA : ¬ _root_.Subgroup.center N ≤ A.ρ.ker := by
      intro hZA
      refine hZW ?_
      rintro _ ⟨z, hz, rfl⟩
      let fixSub : Submodule K W := LinearMap.eqLocus (W.ρ z.1) LinearMap.id
      have hle : (⨆ g : P, (_root_.Representation.conjSubrep W.ρ g σ).toSubmodule) ≤ fixSub := by
        refine iSup_le fun g ↦ ?_
        rw [_root_.Representation.toSubmodule_conjSubrep]
        rintro _ ⟨u, hu, rfl⟩
        change W.ρ z.1 (W.ρ g u) = W.ρ g u
        have hz_comm : z.1 * g = g * z.1 :=
          (_root_.Subgroup.mem_center_iff.mp (hcent ⟨z, hz, rfl⟩) g).symm
        rw [← mul_apply_eq_comp, ← map_mul, hz_comm, map_mul, mul_apply_eq_comp]
        have hu0 : A.ρ z ⟨u, hu⟩ = ⟨u, hu⟩ :=
          LinearMap.congr_fun (MonoidHom.mem_ker.mp (hZA hz)) ⟨u, hu⟩
        exact congrArg (W.ρ g) (congrArg Subtype.val hu0)
      rw [_root_.Representation.iSup_conjSubrep_eq_top W.ρ hσ.1, top_le_iff] at hle
      rw [MonoidHom.mem_ker]; ext w
      exact show w ∈ fixSub from hle ▸ Submodule.mem_top
    have hdimA : Module.finrank K A = p ^ n :=
      finrank_eq_prime_pow_of_not_center_le_ker hN hcardN A hnot_ZA
    have hinertia : TauCeti.inertia A = ⊤ := by
      rw [_root_.Subgroup.eq_top_iff']
      intro x
      rw [TauCeti.mem_inertia_iff]
      refine _root_.FDRep.nonempty_iso_of_character_eq _ _ (funext fun y ↦ ?_)
      have hconj_char : (TauCeti.conjNormalFDRep x A).character y =
          A.character (MulAut.conjNormal x⁻¹ y) := by
        rw [_root_.FDRep.character, _root_.FDRep.character]; rfl
      rw [hconj_char]
      by_cases hy : y ∈ _root_.Subgroup.center N
      · have hy_comm : x⁻¹ * (y : P) * x⁻¹⁻¹ = (y : P) := by
          rw [inv_inv]
          have hc : x * (y : P) = (y : P) * x :=
            _root_.Subgroup.mem_center_iff.mp (hcent ⟨y, hy, rfl⟩) x
          calc x⁻¹ * (y : P) * x = x⁻¹ * ((y : P) * x) := by rw [mul_assoc]
            _ = x⁻¹ * (x * (y : P)) := by rw [← hc]
            _ = (y : P) := inv_mul_cancel_left x (y : P)
        have hconj_eq : MulAut.conjNormal x⁻¹ y = y :=
          Subtype.ext ((MulAut.conjNormal_apply x⁻¹ y).trans hy_comm)
        rw [hconj_eq]
      · have hy'_not : MulAut.conjNormal x⁻¹ y ∉ _root_.Subgroup.center N := by
          intro hy'
          set y' : N := MulAut.conjNormal x⁻¹ y
          have hy'_comm : x * (y' : P) * x⁻¹ = (y' : P) := by
            have hc : x⁻¹ * (y' : P) = (y' : P) * x⁻¹ :=
              _root_.Subgroup.mem_center_iff.mp (hcent ⟨y', hy', rfl⟩) x⁻¹
            calc x * (y' : P) * x⁻¹ = x * ((y' : P) * x⁻¹) := by rw [mul_assoc]
              _ = x * (x⁻¹ * (y' : P)) := by rw [← hc]
              _ = (y' : P) := mul_inv_cancel_left x (y' : P)
          have hy_eq : y = y' := Subtype.ext <| by
            have hdef : (y' : P) = x⁻¹ * (y : P) * x := by
              simpa only [inv_inv] using MulAut.conjNormal_apply x⁻¹ y
            have h1 : x * (x⁻¹ * (y : P) * x) * x⁻¹ = (y : P) := by group
            exact h1.symm.trans (hdef ▸ hy'_comm)
          exact hy (hy_eq ▸ hy')
        rw [character_apply_eq_zero_of_notMem_center hN A hnot_ZA hy,
          character_apply_eq_zero_of_notMem_center hN A hnot_ZA hy'_not]
    obtain ⟨B, _, hExt⟩ := TauCeti.exists_extension_to_top_of_isCyclic_quotient A hinertia
    obtain ⟨U, _, ⟨isoW⟩⟩ := TauCeti.gallagher_exists_simple_iso_tensor_infl hExt W hWA
    have hmemU : Module.finrank K U ∈ RepresentationTheory.characterDegrees K (P ⧸ N) :=
      RepresentationTheory.mem_characterDegrees_iff_exists_simple_fdRep.mpr ⟨U, ‹_›, rfl⟩
    have hQ_comm : IsMulCommutative (P ⧸ N) :=
      let _ : CommGroup (P ⧸ N) := IsCyclic.commGroup
      inferInstance
    have hQ_deg : RepresentationTheory.characterDegrees K (P ⧸ N) = {1} :=
      (RepresentationTheory.characterDegrees_eq_singleton_one_iff_isMulCommutative
        K (P ⧸ N)).mpr hQ_comm
    have hdimU : Module.finrank K U = 1 := Set.mem_singleton_iff.mp (hQ_deg ▸ hmemU)
    obtain ⟨eBA⟩ := hExt
    have hdimB : Module.finrank K B = p ^ n := by
      have hres : Module.finrank K (N.resFDRep B) = Module.finrank K B := rfl
      rw [← hres, (_root_.FDRep.isoToLinearEquiv eBA).finrank_eq, hdimA]
    have hdimW : Module.finrank K W =
        Module.finrank K B * Module.finrank K (TauCeti.inflFDRep N U) := by
      rw [← (_root_.FDRep.isoToLinearEquiv isoW).finrank_eq]
      exact Module.finrank_tensorProduct
    rw [hdimW, TauCeti.finrank_inflFDRep, hdimB, hdimU, mul_one]

/-- **Derived-Length-$3$ Specialization ($[P : N] = p$, $n \ge 2$)**: if a finite $p$-group `P` of
derived length `3` has an extraspecial normal subgroup `N` of order `p ^ (2 * n + 1)` (`2 ≤ n`) and
index `p` with `(Subgroup.center N).map N.subtype ≤ Subgroup.center P`, then
`PaperLib.RepresentationTheory.characterDegrees K P = {1, p, p ^ n}` and
`(PaperLib.RepresentationTheory.characterDegrees K P).ncard = 3`. -/
theorem characterDegrees_eq_of_index_eq_prime_of_derivedLength_eq_three {K : Type u} {P : Type v}
    [Field K] [IsAlgClosed K] [CharZero K] [Group P] [Finite P] {p n : ℕ} [Fact p.Prime]
    (hn : 2 ≤ n) (hP : IsPGroup p P) (hdl : _root_.Group.derivedLength P = 3)
    {N : Subgroup P} [N.Normal] (hN : _root_.IsExtraspecialPGroup p N)
    (hcardN : Nat.card N = p ^ (2 * n + 1)) (hidx : N.index = p)
    (hcent : (_root_.Subgroup.center N).map N.subtype ≤ _root_.Subgroup.center P) :
    RepresentationTheory.characterDegrees K P = {1, p, p ^ n} ∧
      (RepresentationTheory.characterDegrees K P).ncard = 3 := by
  have hp : p.Prime := Fact.out
  have : IsCyclic (P ⧸ N) := isCyclic_of_prime_card (_root_.Subgroup.index_eq_card N ▸ hidx)
  have : _root_.Group.IsNilpotent P := hP.isNilpotent
  let t : Finset ℕ := {1, p, p ^ n}
  have ht_coe : (t : Set ℕ) = {1, p, p ^ n} := by simp [t]
  have hp2 : 2 ≤ p := hp.two_le
  have hp_pow : p ^ 2 ≤ p ^ n := Nat.pow_le_pow_right hp.pos hn
  have ht_card : t.card = 3 := by
    have h1p : (1 : ℕ) ≠ p := by omega
    have h1pn : (1 : ℕ) ≠ p ^ n := by nlinarith
    have hppn : p ≠ p ^ n := by nlinarith
    simp [t, h1p, h1pn, hppn]
  have hsub : RepresentationTheory.characterDegrees K P ⊆ (t : Set ℕ) := by
    intro d hd
    rw [ht_coe]
    rcases characterDegrees_subset_of_normal_isCyclic_quotient hN hcardN hcent d hd with
      hdvd | rfl
    · rw [hidx] at hdvd
      rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> simp
    · simp
  have hge3 : 3 ≤ (RepresentationTheory.characterDegrees K P).ncard :=
    hdl ▸ PaperLib.Group.derivedLength_le_ncard_characterDegrees_of_isNilpotent K P
  have hle3 : (RepresentationTheory.characterDegrees K P).ncard ≤ 3 :=
    (Set.ncard_le_ncard hsub t.finite_toSet).trans_eq ((Set.ncard_coe_finset t).trans ht_card)
  have hncard3 : (RepresentationTheory.characterDegrees K P).ncard = 3 := le_antisymm hle3 hge3
  have heq : RepresentationTheory.characterDegrees K P = (t : Set ℕ) :=
    Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_coe_finset, ht_card, hncard3])
      t.finite_toSet
  exact ⟨heq.trans ht_coe, hncard3⟩

/-- **Derived-Length-$3$ Specialization ($p = 3$, $n = 2$, $[P : N] = 9$)**: if a finite $3$-group
`P` of derived length `3` has an extraspecial normal subgroup `N` of order `3 ^ 5` and cyclic
quotient `P ⧸ N` of order `9` with `(Subgroup.center N).map N.subtype ≤ Subgroup.center P`, then
`PaperLib.RepresentationTheory.characterDegrees K P = {1, 3, 9}` and
`(PaperLib.RepresentationTheory.characterDegrees K P).ncard = 3`. -/
theorem characterDegrees_eq_of_index_eq_nine_of_derivedLength_eq_three {K : Type u} {P : Type v}
    [Field K] [IsAlgClosed K] [CharZero K] [Group P] [Finite P] (hP : IsPGroup 3 P)
    (hdl : _root_.Group.derivedLength P = 3) {N : Subgroup P} [N.Normal]
    (hN : _root_.IsExtraspecialPGroup 3 N)
    (hcardN : Nat.card N = 3 ^ 5) [IsCyclic (P ⧸ N)] (hidx : N.index = 9)
    (hcent : (_root_.Subgroup.center N).map N.subtype ≤ _root_.Subgroup.center P) :
    RepresentationTheory.characterDegrees K P = {1, 3, 9} ∧
      (RepresentationTheory.characterDegrees K P).ncard = 3 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : _root_.Group.IsNilpotent P := hP.isNilpotent
  let t : Finset ℕ := {1, 3, 9}
  have ht_coe : (t : Set ℕ) = {1, 3, 9} := by simp [t]
  have ht_card : t.card = 3 := by decide
  have hsub : RepresentationTheory.characterDegrees K P ⊆ (t : Set ℕ) := by
    intro d hd
    rw [ht_coe]
    have hcardN' : Nat.card N = 3 ^ (2 * 2 + 1) := hcardN
    rcases characterDegrees_subset_of_normal_isCyclic_quotient hN (n := 2) hcardN'
      hcent d hd with hdvd | rfl
    · rw [hidx, show (9 : ℕ) = 3 ^ 2 by norm_num] at hdvd
      obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hdvd
      interval_cases k <;> simp
    · simp
  have hge3 : 3 ≤ (RepresentationTheory.characterDegrees K P).ncard :=
    hdl ▸ PaperLib.Group.derivedLength_le_ncard_characterDegrees_of_isNilpotent K P
  have hle3 : (RepresentationTheory.characterDegrees K P).ncard ≤ 3 :=
    (Set.ncard_le_ncard hsub t.finite_toSet).trans_eq ((Set.ncard_coe_finset t).trans ht_card)
  have hncard3 : (RepresentationTheory.characterDegrees K P).ncard = 3 := le_antisymm hle3 hge3
  have heq : RepresentationTheory.characterDegrees K P = (t : Set ℕ) :=
    Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_coe_finset, ht_card, hncard3])
      t.finite_toSet
  exact ⟨heq.trans ht_coe, hncard3⟩

end IsExtraspecialPGroup

/-! ### 5. Equality and Strict-Inequality Witnesses for Taketa's Bound -/

namespace RepresentationTheory

private lemma mul_mem_characterDegrees_prod {k : Type u} {G₁ G₂ : Type*} [Field k] [IsAlgClosed k]
    [Group G₁] [Group G₂] {d₁ d₂ : ℕ} (h₁ : d₁ ∈ characterDegrees k G₁)
    (h₂ : d₂ ∈ characterDegrees k G₂) :
    d₁ * d₂ ∈ characterDegrees k (G₁ × G₂) := by
  obtain ⟨W₁, _, rfl⟩ := mem_characterDegrees_iff_exists_simple_fdRep.mp h₁
  obtain ⟨W₂, _, rfl⟩ := mem_characterDegrees_iff_exists_simple_fdRep.mp h₂
  let W : FDRep k (G₁ × G₂) := _root_.FDRep.of (_root_.Representation.externalTensor W₁.ρ W₂.ρ)
  have : _root_.Representation.IsIrreducible W.ρ :=
    _root_.Representation.isIrreducible_externalTensor W₁.ρ W₂.ρ
      (_root_.FDRep.isIrreducible_of_simple W₁) (_root_.FDRep.isIrreducible_of_simple W₂)
  exact mem_characterDegrees_iff_exists_simple_fdRep.mpr
    ⟨W, _root_.FDRep.simple_of_isIrreducible W, Module.finrank_tensorProduct⟩

private lemma derivedSeries_prod_eq_bot {G₁ G₂ : Type*} [Group G₁] [Group G₂] {k : ℕ}
    (h₁ : _root_.Subgroup.derivedSeries G₁ k = ⊥)
    (h₂ : _root_.Subgroup.derivedSeries G₂ k = ⊥) :
    _root_.Subgroup.derivedSeries (G₁ × G₂) k = ⊥ := by
  have hfst : (_root_.Subgroup.derivedSeries (G₁ × G₂) k).map (MonoidHom.fst G₁ G₂) =
      _root_.Subgroup.derivedSeries G₁ k :=
    _root_.Subgroup.map_derivedSeries_eq Prod.fst_surjective k
  have hsnd : (_root_.Subgroup.derivedSeries (G₁ × G₂) k).map (MonoidHom.snd G₁ G₂) =
      _root_.Subgroup.derivedSeries G₂ k :=
    _root_.Subgroup.map_derivedSeries_eq Prod.snd_surjective k
  rw [_root_.Subgroup.eq_bot_iff_forall]
  rintro ⟨a, b⟩ hab
  have ha : a ∈ _root_.Subgroup.derivedSeries G₁ k := hfst ▸ ⟨(a, b), hab, rfl⟩
  have hb : b ∈ _root_.Subgroup.derivedSeries G₂ k := hsnd ▸ ⟨(a, b), hab, rfl⟩
  rw [h₁, _root_.Subgroup.mem_bot] at ha
  rw [h₂, _root_.Subgroup.mem_bot] at hb
  exact Prod.ext ha hb

/-- **Sharpness Witness for Taketa's Bound on `DihedralGroup 4`**: `DihedralGroup 4` is a
nonabelian $M$-group over `ℂ` attaining exact equality
`Group.derivedLength (DihedralGroup 4) = 2 =
(PaperLib.RepresentationTheory.characterDegrees ℂ (DihedralGroup 4)).ncard`. -/
theorem derivedLength_dihedralGroup_four_eq_ncard_characterDegrees :
    Nontrivial (DihedralGroup 4) ∧
      _root_.FDRep.IsMGroup ℂ (DihedralGroup 4) ∧
      characterDegrees ℂ (DihedralGroup 4) = {1, 2} ∧
      _root_.Group.derivedLength (DihedralGroup 4) = 2 ∧
      _root_.Group.derivedLength (DihedralGroup 4) =
        (characterDegrees ℂ (DihedralGroup 4)).ncard := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcd : characterDegrees ℂ (DihedralGroup 4) = {1, 2} := by
    have h := PaperLib.IsExtraspecialPGroup.characterDegrees_eq
      isExtraspecialPGroup_two_dihedralGroup_four (K := ℂ) (n := 1)
      (by rw [DihedralGroup.nat_card]; norm_num)
    simpa using h
  have hncard : (characterDegrees ℂ (DihedralGroup 4)).ncard = 2 := by
    rw [hcd, Set.ncard_pair (by decide)]
  have : _root_.Group.IsMetabelian (DihedralGroup 4) := DihedralGroup.isMetabelian 4
  have hdl_le : _root_.Group.derivedLength (DihedralGroup 4) ≤ 2 :=
    _root_.Group.derivedLength_le_two_iff_isMetabelian.mpr inferInstance
  have hnot_comm : ¬ IsMulCommutative (DihedralGroup 4) := fun _ ↦ by
    obtain ⟨g, h, hne⟩ := _root_.FDRep.exists_mul_ne_comm_dihedralGroupFour
    exact hne (mul_comm' g h)
  have hdl_gt : 1 < _root_.Group.derivedLength (DihedralGroup 4) := by
    by_contra h1; push Not at h1
    exact hnot_comm (_root_.Group.derivedLength_le_one_iff_isMulCommutative.mp h1)
  have hdl : _root_.Group.derivedLength (DihedralGroup 4) = 2 := by omega
  exact ⟨inferInstance, _root_.FDRep.isMGroup_complex_dihedralGroupFour, hcd, hdl,
    hdl.trans hncard.symm⟩

/-- **Strict-Inequality Witness for Taketa's Bound on Finite Nilpotent Groups**: on the direct
product `TauCeti.HeisenbergGroup (ZMod 3) × DihedralGroup 4` (the extraspecial Heisenberg $3$-group
of order `27` times `DihedralGroup 4` of order `8`), derived length is `2` while
`4 ≤ (PaperLib.RepresentationTheory.characterDegrees ℂ
  (TauCeti.HeisenbergGroup (ZMod 3) × DihedralGroup 4)).ncard`,
witnessing strict inequality
`Group.derivedLength G < (PaperLib.RepresentationTheory.characterDegrees ℂ G).ncard`. -/
theorem derivedLength_heisenberg_prod_dihedralFour_lt_ncard_characterDegrees :
    Nontrivial (HeisenbergGroup (ZMod 3) × DihedralGroup 4) ∧
      _root_.Group.IsNilpotent (HeisenbergGroup (ZMod 3) × DihedralGroup 4) ∧
      _root_.Group.derivedLength (HeisenbergGroup (ZMod 3) × DihedralGroup 4) = 2 ∧
      4 ≤ (characterDegrees ℂ (HeisenbergGroup (ZMod 3) × DihedralGroup 4)).ncard ∧
      _root_.Group.derivedLength (HeisenbergGroup (ZMod 3) × DihedralGroup 4) <
        (characterDegrees ℂ (HeisenbergGroup (ZMod 3) × DihedralGroup 4)).ncard := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hE_es : _root_.IsExtraspecialPGroup 3 (HeisenbergGroup (ZMod 3)) :=
    isExtraspecialPGroup_heisenbergGroup_zmod
  have : _root_.Group.IsNilpotent (HeisenbergGroup (ZMod 3)) := hE_es.isNilpotent
  have : _root_.Group.IsNilpotent (DihedralGroup 4) :=
    isExtraspecialPGroup_two_dihedralGroup_four.isNilpotent
  have hE_meta : _root_.Group.IsMetabelian (HeisenbergGroup (ZMod 3)) := by
    rw [_root_.Group.isMetabelian_iff_isMulCommutative_commutator]
    have hZ : _root_.commutator (HeisenbergGroup (ZMod 3)) =
        _root_.Subgroup.center (HeisenbergGroup (ZMod 3)) :=
      (isExtraspecialPGroup_iff.mp hE_es).2.2.1
    exact ⟨⟨fun a b ↦ Subtype.ext (_root_.Subgroup.mem_center_iff.mp (hZ ▸ a.2) b.1).symm⟩⟩
  have hD_meta : _root_.Group.IsMetabelian (DihedralGroup 4) := DihedralGroup.isMetabelian 4
  have hprod_ds2 :
      _root_.Subgroup.derivedSeries (HeisenbergGroup (ZMod 3) × DihedralGroup 4) 2 = ⊥ :=
    derivedSeries_prod_eq_bot hE_meta.derivedSeries_two_eq_bot hD_meta.derivedSeries_two_eq_bot
  have : _root_.Group.IsSolvable (HeisenbergGroup (ZMod 3) × DihedralGroup 4) := ⟨⟨2, hprod_ds2⟩⟩
  have hdl_le2 : _root_.Group.derivedLength (HeisenbergGroup (ZMod 3) × DihedralGroup 4) ≤ 2 :=
    _root_.Group.derivedLength_le_iff.mpr hprod_ds2
  have hnot_comm : ¬ IsMulCommutative (HeisenbergGroup (ZMod 3) × DihedralGroup 4) := fun _ ↦ by
    obtain ⟨g, h, hne⟩ := _root_.FDRep.exists_mul_ne_comm_dihedralGroupFour
    have heq := mul_comm' ((1 : HeisenbergGroup (ZMod 3)), g)
      ((1 : HeisenbergGroup (ZMod 3)), h)
    exact hne (congrArg Prod.snd heq)
  have hdl_gt1 : 1 < _root_.Group.derivedLength (HeisenbergGroup (ZMod 3) × DihedralGroup 4) := by
    by_contra h1; push Not at h1
    exact hnot_comm (_root_.Group.derivedLength_le_one_iff_isMulCommutative.mp h1)
  have hdl_eq2 : _root_.Group.derivedLength (HeisenbergGroup (ZMod 3) × DihedralGroup 4) = 2 := by
    omega
  have hcdE : characterDegrees ℂ (HeisenbergGroup (ZMod 3)) = {1, 3} := by
    have hcardE : Nat.card (HeisenbergGroup (ZMod 3)) = 3 ^ (2 * 1 + 1) := by
      rw [HeisenbergGroup.card_eq, Nat.card_zmod]
    simpa using PaperLib.IsExtraspecialPGroup.characterDegrees_eq hE_es (K := ℂ) (n := 1) hcardE
  have hcdD : characterDegrees ℂ (DihedralGroup 4) = {1, 2} :=
    derivedLength_dihedralGroup_four_eq_ncard_characterDegrees.2.2.1
  have h1E : 1 ∈ characterDegrees ℂ (HeisenbergGroup (ZMod 3)) := hcdE ▸ by simp
  have h3E : 3 ∈ characterDegrees ℂ (HeisenbergGroup (ZMod 3)) := hcdE ▸ by simp
  have h1D : 1 ∈ characterDegrees ℂ (DihedralGroup 4) := hcdD ▸ by simp
  have h2D : 2 ∈ characterDegrees ℂ (DihedralGroup 4) := hcdD ▸ by simp
  let fourSet : Finset ℕ := {1, 2, 3, 6}
  have hfour_sub :
      (fourSet : Set ℕ) ⊆ characterDegrees ℂ (HeisenbergGroup (ZMod 3) × DihedralGroup 4) := by
    intro m hm
    simp only [fourSet, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · simp
    · simpa using mul_mem_characterDegrees_prod h1E h2D
    · simpa using mul_mem_characterDegrees_prod h3E h1D
    · simpa using mul_mem_characterDegrees_prod h3E h2D
  have hfour_card : fourSet.card = 4 := by decide
  have hge4 : 4 ≤ (characterDegrees ℂ (HeisenbergGroup (ZMod 3) × DihedralGroup 4)).ncard := by
    have hle := Set.ncard_le_ncard hfour_sub
      (finite_characterDegrees ℂ (HeisenbergGroup (ZMod 3) × DihedralGroup 4))
    rwa [Set.ncard_coe_finset, hfour_card] at hle
  exact ⟨inferInstance, inferInstance, hdl_eq2, hge4, by omega⟩

end RepresentationTheory

end PaperLib

end
