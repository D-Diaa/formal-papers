module

public import PaperLib.RepresentationTheory.Character.KulshammerGraph.Connectivity
import PaperLib.RepresentationTheory.Character.KulshammerGraph.MultiCoset

/-!
# The Fritzsche--Külshammer--Reiche Diameter Bound for Külshammer Graphs

This module combines the character-power walk theory of
`PaperLib.RepresentationTheory.Character.KulshammerGraph.Connectivity` with the multi-coset
trivial-intersection character positivity and subgroup base-size machinery of
`PaperLib.RepresentationTheory.Character.KulshammerGraph.MultiCoset` to prove the
**Fritzsche--Külshammer--Reiche diameter bound** for Külshammer graphs over an algebraically closed
field `k` of characteristic zero:

* For every nontrivial finite group `G` and every core-free subgroup `H ≤ G` (`H.normalCore = ⊥`),
  the Külshammer graph `kulshammerGraph k H` is connected and satisfies
  `(kulshammerGraph k H).diam + 1 ≤ H.baseSize`.
* In particular, for every faithful and transitive action of a nontrivial finite group `G` on a set
  `Ω` and every point `ω : Ω`, the point-stabilizer Külshammer graph
  `Subgroup.kulshammerGraph k (stabilizer G ω)` is connected and satisfies
  `(Subgroup.kulshammerGraph k (stabilizer G ω)).diam + 1 ≤ MulAction.baseSize G Ω`.

Together with the `Equiv.Perm (Fin 3)` sharpness theorem
`PaperLib.MulAction.diam_kulshammerGraph_stabilizer_perm_fin_three`
(`diam + 1 = baseSize = 2`) and the subsingleton (`|G| = 1`) counterexample
`PaperLib.Subgroup.subsingleton_diam_kulshammerGraph_succ_gt_baseSize`
(`diam + 1 = 1 > 0 = H.baseSize`),
this completes the formalization of the base-size diameter theory for Külshammer graphs.

## Main declarations

* `PaperLib.KulshammerGraph.finite_irreducibleCharacters_of_charZero`,
  `PaperLib.KulshammerGraph.instFiniteIrreducibleCharactersOfCharZero`: finiteness of
  `TauCeti.irreducibleCharacters k G` for any finite group `G` over an algebraically closed field
  `k` of characteristic zero.
* `PaperLib.Subgroup.ediam_kulshammerGraph_ne_top_iff_connected`,
  `PaperLib.Subgroup.ediam_kulshammerGraph_ne_top_iff_normalCore_eq_bot`,
  `PaperLib.Subgroup.dist_le_diam_of_connected`,
  `PaperLib.Subgroup.dist_le_diam_of_normalCore_eq_bot`,
  `PaperLib.MulAction.dist_kulshammerGraph_stabilizer_le_diam`: finiteness of extended diameter and
  `dist ≤ diam` bounds for connected and core-free Külshammer graphs and faithful transitive point
  stabilizers.
* `PaperLib.Subgroup.exists_nat_characterPairing_mul_pow_indFDRep`,
  `PaperLib.Subgroup.characterPairing_mul_pow_indFDRep_ne_zero_of_iInf_conj_eq_bot`,
  `PaperLib.Subgroup.exists_pos_nat_characterPairing_mul_pow_indIrreducible`,
  `PaperLib.Subgroup.characterPairing_mul_pow_indIrreducible_ne_zero_of_iInf_conj_eq_bot`:
  multi-coset
  trivial-intersection character positivity phrased directly via `PaperLib.ClassFunction.mul` and
  `PaperLib.ClassFunction.pow` over any characteristic-zero field `k`.
* `PaperLib.Subgroup.dist_kulshammerGraph_le_of_iInf_conj_eq_bot`,
  `PaperLib.Subgroup.edist_kulshammerGraph_le_of_iInf_conj_eq_bot`,
  `PaperLib.Subgroup.edist_kulshammerGraph_add_one_le_baseSize`,
  `PaperLib.Subgroup.dist_kulshammerGraph_succ_le_baseSize`: pairwise vertex reachability and
  distance upper bounds in `kulshammerGraph k H` from trivial intersections of conjugates and from
  `H.baseSize`.
* `PaperLib.Subgroup.ediam_kulshammerGraph_add_one_le_baseSize`,
  `PaperLib.Subgroup.diam_kulshammerGraph_succ_le_baseSize`,
  `PaperLib.Subgroup.connected_and_diam_kulshammerGraph_succ_le_baseSize`: the
  Fritzsche--Külshammer--Reiche diameter bound `diam + 1 ≤ H.baseSize` for core-free subgroups of
  nontrivial finite groups.
* `PaperLib.MulAction.dist_kulshammerGraph_stabilizer_succ_le_baseSize`,
  `PaperLib.MulAction.ediam_kulshammerGraph_stabilizer_add_one_le_baseSize`,
  `PaperLib.MulAction.diam_kulshammerGraph_stabilizer_succ_le_baseSize`,
  `PaperLib.MulAction.connected_and_diam_kulshammerGraph_stabilizer_succ_le_baseSize`: the
  Fritzsche--Külshammer--Reiche diameter bound `diam + 1 ≤ baseSize G Ω` for point stabilizers of
  faithful transitive actions of nontrivial finite groups.
* Sharpness and boundary benchmarks in
  `PaperLib.RepresentationTheory.Character.KulshammerGraph.MultiCoset`:
  `PaperLib.MulAction.kulshammerGraph_stabilizer_perm_fin_three_eq_top`,
  `PaperLib.MulAction.diam_kulshammerGraph_stabilizer_perm_fin_three`, and
  `PaperLib.Subgroup.subsingleton_diam_kulshammerGraph_succ_gt_baseSize`.
-/

public section

universe u v w

namespace PaperLib

/-! ### Section 1: Finiteness of `irreducibleCharacters` and `dist ≤ diam` Bounds -/

namespace KulshammerGraph

/-- Over an algebraically closed field `k` of characteristic zero, any finite group `G` has
finitely many irreducible `k`-characters. -/
theorem finite_irreducibleCharacters_of_charZero (k : Type u) (G : Type v) [Field k]
    [IsAlgClosed k] [CharZero k] [Group G] [Finite G] :
    Finite (TauCeti.irreducibleCharacters k G) := by
  let _ : Invertible (Nat.card G : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  infer_instance

/-- Scoped finiteness instance for `TauCeti.irreducibleCharacters k G` over an algebraically closed
field `k` of characteristic zero. -/
scoped instance instFiniteIrreducibleCharactersOfCharZero (k : Type u) (G : Type v) [Field k]
    [IsAlgClosed k] [CharZero k] [Group G] [Finite G] :
    Finite (TauCeti.irreducibleCharacters k G) :=
  finite_irreducibleCharacters_of_charZero k G

end KulshammerGraph

open scoped KulshammerGraph

namespace Subgroup

section DistLeDiam

/-- Over an algebraically closed field `k` of characteristic zero, the extended diameter of
`kulshammerGraph k H` is finite (`≠ ⊤`) if and only if `kulshammerGraph k H` is connected. -/
theorem ediam_kulshammerGraph_ne_top_iff_connected {k : Type u} {G : Type v}
    [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G] (H : _root_.Subgroup G) :
    (kulshammerGraph k H).ediam ≠ ⊤ ↔ (kulshammerGraph k H).Connected :=
  SimpleGraph.connected_iff_ediam_ne_top.symm

/-- Over an algebraically closed field `k` of characteristic zero, the extended diameter of
`kulshammerGraph k H` is finite (`≠ ⊤`) if and only if `H.normalCore = ⊥`. -/
theorem ediam_kulshammerGraph_ne_top_iff_normalCore_eq_bot {k : Type u} {G : Type v}
    [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G] (H : _root_.Subgroup G) :
    (kulshammerGraph k H).ediam ≠ ⊤ ↔ H.normalCore = ⊥ :=
  (ediam_kulshammerGraph_ne_top_iff_connected H).trans
    (connected_kulshammerGraph_iff_normalCore_eq_bot H)

/-- Over an algebraically closed field `k` of characteristic zero, if `kulshammerGraph k H` is
connected, then the graph distance between any two vertices `α, β` is bounded above by the graph
diameter `(kulshammerGraph k H).diam`. -/
theorem dist_le_diam_of_connected {k : Type u} {G : Type v}
    [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G] (H : _root_.Subgroup G)
    (hconn : (kulshammerGraph k H).Connected) (α β : TauCeti.irreducibleCharacters k H) :
    (kulshammerGraph k H).dist α β ≤ (kulshammerGraph k H).diam :=
  SimpleGraph.dist_le_diam ((ediam_kulshammerGraph_ne_top_iff_connected H).mpr hconn)

/-- Over an algebraically closed field `k` of characteristic zero, if `H ≤ G` is core-free
(`H.normalCore = ⊥`), then the graph distance between any two vertices `α, β` of
`kulshammerGraph k H` is at most `(kulshammerGraph k H).diam`. -/
theorem dist_le_diam_of_normalCore_eq_bot {k : Type u} {G : Type v}
    [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G] (H : _root_.Subgroup G)
    (hcore : H.normalCore = ⊥) (α β : TauCeti.irreducibleCharacters k H) :
    (kulshammerGraph k H).dist α β ≤ (kulshammerGraph k H).diam :=
  dist_le_diam_of_connected H
    ((connected_kulshammerGraph_iff_normalCore_eq_bot H).mpr hcore) α β

end DistLeDiam

end Subgroup

namespace MulAction

open _root_.MulAction

/-- Over an algebraically closed field `k` of characteristic zero, for any faithful and transitive
action of a finite group `G` on `Ω` and any point `ω : Ω`, the distance between any two irreducible
characters `α, β` in `Subgroup.kulshammerGraph k (stabilizer G ω)` is at most its diameter. -/
theorem dist_kulshammerGraph_stabilizer_le_diam {k : Type u} {G : Type v} {Ω : Type w}
    [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G]
    [_root_.MulAction G Ω] [FaithfulSMul G Ω] [IsPretransitive G Ω] (ω : Ω)
    (α β : TauCeti.irreducibleCharacters k (stabilizer G ω)) :
    (Subgroup.kulshammerGraph k (stabilizer G ω)).dist α β ≤
      (Subgroup.kulshammerGraph k (stabilizer G ω)).diam :=
  Subgroup.dist_le_diam_of_connected (stabilizer G ω) (connected_kulshammerGraph_stabilizer ω) α β

end MulAction

/-! ### Section 2: `PaperLib.ClassFunction.mul` Multi-Coset Character Positivity -/

namespace Subgroup

section MultiCosetMulBridge

/-- Over any field `k` of characteristic zero, if `m + 2` conjugates of `H` in a finite group `G`
intersect trivially, then for any finite-dimensional representations `V₁, V₂ : FDRep k H`, the
character pairing of `PaperLib.ClassFunction.mul (Ind_H^G χ_{V₁}) (ClassFunction.pow χ_H m)` with
`Ind_H^G χ_{V₂}` equals `(n : k)` for a natural number `n ≥ finrank k V₁ * finrank k V₂`. -/
theorem exists_nat_characterPairing_mul_pow_indFDRep {k : Type u} {G : Type v}
    [Field k] [CharZero k] [Group G] [Fintype G] (H : _root_.Subgroup G) (V₁ V₂ : FDRep k H)
    {m : ℕ} {g : Fin (m + 2) → G}
    (hg : ⨅ j : Fin (m + 2), H.map (MulAut.conj (g j) : G →* G) = ⊥) :
    ∃ n : ℕ,
      Module.finrank k V₁ * Module.finrank k V₂ ≤ n ∧
        TauCeti.ClassFunction.characterPairing
            (ClassFunction.mul
              (H.indClassFunction (TauCeti.ClassFunction.ofFDRep V₁))
              (ClassFunction.pow
                (indIrreducibleCharacter H (KulshammerGraph.trivialIrreducibleCharacter k H)) m))
            (H.indClassFunction (TauCeti.ClassFunction.ofFDRep V₂)) =
          (n : k) := by
  obtain ⟨n, hn_le, hn_eq⟩ := exists_nat_characterPairing_indFDRep_mul_pow H V₁ V₂ hg
  refine ⟨n, hn_le, ?_⟩
  rw [← hn_eq]
  exact congrArg
    (fun φ ↦ TauCeti.ClassFunction.characterPairing φ
      (H.indClassFunction (TauCeti.ClassFunction.ofFDRep V₂)))
    (Subtype.ext (funext fun x ↦ ClassFunction.mul_apply _ _ x))

/-- Over any field `k` of characteristic zero, if `m + 2` conjugates of `H` in a finite group `G`
intersect trivially, then for any `V₁, V₂ : FDRep k H` of positive dimension, the character pairing
of `PaperLib.ClassFunction.mul (Ind_H^G χ_{V₁}) (ClassFunction.pow χ_H m)` with `Ind_H^G χ_{V₂}` is
nonzero. -/
theorem characterPairing_mul_pow_indFDRep_ne_zero_of_iInf_conj_eq_bot {k : Type u} {G : Type v}
    [Field k] [CharZero k] [Group G] [Fintype G] (H : _root_.Subgroup G) {V₁ V₂ : FDRep k H}
    (hd₁ : 0 < Module.finrank k V₁) (hd₂ : 0 < Module.finrank k V₂)
    {m : ℕ} {g : Fin (m + 2) → G}
    (hg : ⨅ j : Fin (m + 2), H.map (MulAut.conj (g j) : G →* G) = ⊥) :
    TauCeti.ClassFunction.characterPairing
        (ClassFunction.mul
          (H.indClassFunction (TauCeti.ClassFunction.ofFDRep V₁))
          (ClassFunction.pow
            (indIrreducibleCharacter H (KulshammerGraph.trivialIrreducibleCharacter k H)) m))
        (H.indClassFunction (TauCeti.ClassFunction.ofFDRep V₂)) ≠
      0 := by
  obtain ⟨n, hn_le, hn_eq⟩ := exists_nat_characterPairing_mul_pow_indFDRep H V₁ V₂ hg
  rw [hn_eq, Nat.cast_ne_zero]
  exact (lt_of_lt_of_le (Nat.mul_pos hd₁ hd₂) hn_le).ne'

/-- Quantitative `PaperLib.ClassFunction.mul` multi-coset positivity for irreducible characters:
over any
field `k` of characteristic zero, if `m + 2` conjugates of `H` in a finite group `G` intersect
trivially, then for all `α, β : TauCeti.irreducibleCharacters k H`, the character pairing of
`PaperLib.ClassFunction.mul (indIrreducibleCharacter H α) (PaperLib.ClassFunction.pow χ_H m)` with
`indIrreducibleCharacter H β` equals `(n : k)` for some positive natural number `0 < n`. -/
theorem exists_pos_nat_characterPairing_mul_pow_indIrreducible {k : Type u} {G : Type v}
    [Field k] [CharZero k] [Group G] [Fintype G] (H : _root_.Subgroup G)
    (α β : TauCeti.irreducibleCharacters k H) {m : ℕ} {g : Fin (m + 2) → G}
    (hg : ⨅ j : Fin (m + 2), H.map (MulAut.conj (g j) : G →* G) = ⊥) :
    ∃ n : ℕ,
      0 < n ∧
        TauCeti.ClassFunction.characterPairing
            (ClassFunction.mul
              (indIrreducibleCharacter H α)
              (ClassFunction.pow
                (indIrreducibleCharacter H (KulshammerGraph.trivialIrreducibleCharacter k H)) m))
            (indIrreducibleCharacter H β) =
          (n : k) := by
  obtain ⟨n, hn_pos, hn_eq⟩ := exists_pos_nat_characterPairing_indIrreducible_mul_pow H α β hg
  refine ⟨n, hn_pos, ?_⟩
  rw [← hn_eq]
  exact congrArg
    (fun φ ↦ TauCeti.ClassFunction.characterPairing φ (indIrreducibleCharacter H β))
    (Subtype.ext (funext fun x ↦ ClassFunction.mul_apply _ _ x))

/-- Over any field `k` of characteristic zero, if `m + 2` conjugates of `H` in a finite group `G`
intersect trivially, then for all `α, β : TauCeti.irreducibleCharacters k H`, the character pairing
of `PaperLib.ClassFunction.mul (indIrreducibleCharacter H α) (PaperLib.ClassFunction.pow χ_H m)`
with `indIrreducibleCharacter H β` is nonzero. -/
theorem characterPairing_mul_pow_indIrreducible_ne_zero_of_iInf_conj_eq_bot
    {k : Type u} {G : Type v} [Field k] [CharZero k] [Group G] [Fintype G]
    (H : _root_.Subgroup G) (α β : TauCeti.irreducibleCharacters k H) {m : ℕ} {g : Fin (m + 2) → G}
    (hg : ⨅ j : Fin (m + 2), H.map (MulAut.conj (g j) : G →* G) = ⊥) :
    TauCeti.ClassFunction.characterPairing
        (ClassFunction.mul
          (indIrreducibleCharacter H α)
          (ClassFunction.pow
            (indIrreducibleCharacter H (KulshammerGraph.trivialIrreducibleCharacter k H)) m))
        (indIrreducibleCharacter H β) ≠
      0 := by
  obtain ⟨n, hn_pos, hn_eq⟩ := exists_pos_nat_characterPairing_mul_pow_indIrreducible H α β hg
  rw [hn_eq, Nat.cast_ne_zero]
  exact hn_pos.ne'

end MultiCosetMulBridge

/-! ### Section 3: Distance Bounds and the Fritzsche--Külshammer--Reiche Subgroup Theorem -/

section CoreFreeDiameterBound

/-- Over an algebraically closed field `k` of characteristic zero, if `m + 2` conjugates of `H` in
a finite group `G` intersect trivially, then every pair of irreducible characters `α, β` of `H` is
reachable in `kulshammerGraph k H` with distance `(kulshammerGraph k H).dist α β ≤ m + 1`. -/
theorem dist_kulshammerGraph_le_of_iInf_conj_eq_bot {k : Type u} {G : Type v}
    [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G] (H : _root_.Subgroup G)
    (α β : TauCeti.irreducibleCharacters k H) {m : ℕ} {g : Fin (m + 2) → G}
    (hg : ⨅ j : Fin (m + 2), H.map (MulAut.conj (g j) : G →* G) = ⊥) :
    (kulshammerGraph k H).Reachable α β ∧ (kulshammerGraph k H).dist α β ≤ m + 1 := by
  let _ : Fintype G := Fintype.ofFinite G
  exact reachable_and_dist_le_of_characterPairing_mul_pow_ne_zero H
    (characterPairing_mul_pow_indIrreducible_ne_zero_of_iInf_conj_eq_bot H α β hg)

/-- Extended-distance bound from trivial conjugate intersection: over an algebraically closed field
`k` of characteristic zero, if `m + 2` conjugates of `H` in a finite group `G` intersect trivially,
then `(kulshammerGraph k H).edist α β ≤ m + 1` for all `α, β : TauCeti.irreducibleCharacters k H`.
-/
theorem edist_kulshammerGraph_le_of_iInf_conj_eq_bot {k : Type u} {G : Type v}
    [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G] (H : _root_.Subgroup G)
    (α β : TauCeti.irreducibleCharacters k H) {m : ℕ} {g : Fin (m + 2) → G}
    (hg : ⨅ j : Fin (m + 2), H.map (MulAut.conj (g j) : G →* G) = ⊥) :
    (kulshammerGraph k H).edist α β ≤ (m + 1 : ℕ∞) := by
  let _ : Fintype G := Fintype.ofFinite G
  exact edist_le_of_characterPairing_mul_pow_ne_zero H
    (characterPairing_mul_pow_indIrreducible_ne_zero_of_iInf_conj_eq_bot H α β hg)

private lemma edist_kulshammerGraph_le_baseSize_pred {k : Type u} {G : Type v}
    [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G]
    (H : _root_.Subgroup G) (hcore : H.normalCore = ⊥) (α β : TauCeti.irreducibleCharacters k H) :
    (kulshammerGraph k H).edist α β ≤ ((baseSize H - 1 : ℕ) : ℕ∞) := by
  by_cases hb1 : baseSize H ≤ 1
  · have hbot : H = ⊥ := eq_bot_of_baseSize_le_one_of_normalCore_eq_bot hb1 hcore
    subst hbot
    rw [Subsingleton.elim α β, SimpleGraph.edist_self]
    exact zero_le
  · have hb2 : 2 ≤ baseSize H := by omega
    obtain ⟨g, hg⟩ := exists_iInf_conj_eq_bot_of_two_le_baseSize hb2 hcore
    have hed := edist_kulshammerGraph_le_of_iInf_conj_eq_bot H α β hg
    have hsub : (baseSize H - 2) + 1 = baseSize H - 1 := by omega
    exact hed.trans (by exact_mod_cast hsub.le)

/-- Over an algebraically closed field `k` of characteristic zero, for any core-free subgroup `H`
(`H.normalCore = ⊥`) of a nontrivial finite group `G` and any `α, β`, the extended distance in
`kulshammerGraph k H` satisfies `(kulshammerGraph k H).edist α β + 1 ≤ baseSize H`. -/
theorem edist_kulshammerGraph_add_one_le_baseSize {k : Type u} {G : Type v}
    [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G] [Nontrivial G]
    (H : _root_.Subgroup G) (hcore : H.normalCore = ⊥) (α β : TauCeti.irreducibleCharacters k H) :
    (kulshammerGraph k H).edist α β + 1 ≤ (baseSize H : ℕ∞) := by
  have hb_pos : 0 < baseSize H := baseSize_pos_of_normalCore_eq_bot hcore
  calc (kulshammerGraph k H).edist α β + 1
      ≤ ((baseSize H - 1 : ℕ) : ℕ∞) + 1 :=
        add_le_add (edist_kulshammerGraph_le_baseSize_pred H hcore α β) le_rfl
    _ = (((baseSize H - 1) + 1 : ℕ) : ℕ∞) := by norm_cast
    _ = (baseSize H : ℕ∞) := congrArg Nat.cast (Nat.sub_add_cancel hb_pos)

/-- Over an algebraically closed field `k` of characteristic zero, for any core-free subgroup `H`
(`H.normalCore = ⊥`) of a nontrivial finite group `G` and any `α, β`, the graph distance in
`kulshammerGraph k H` satisfies `(kulshammerGraph k H).dist α β + 1 ≤ baseSize H`. -/
theorem dist_kulshammerGraph_succ_le_baseSize {k : Type u} {G : Type v}
    [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G] [Nontrivial G]
    (H : _root_.Subgroup G) (hcore : H.normalCore = ⊥) (α β : TauCeti.irreducibleCharacters k H) :
    (kulshammerGraph k H).dist α β + 1 ≤ baseSize H := by
  have hreach : (kulshammerGraph k H).Reachable α β :=
    ((connected_kulshammerGraph_iff_normalCore_eq_bot H).mpr hcore) α β
  have hed := edist_kulshammerGraph_add_one_le_baseSize H hcore α β
  rw [← hreach.coe_dist_eq_edist] at hed
  exact_mod_cast hed

/-- **Fritzsche--Külshammer--Reiche extended-diameter bound for core-free subgroups**: over an
algebraically closed field `k` of characteristic zero, for every nontrivial finite group `G` and
every subgroup `H ≤ G` with `H.normalCore = ⊥`,
`(kulshammerGraph k H).ediam + 1 ≤ (baseSize H : ℕ∞)`. -/
theorem ediam_kulshammerGraph_add_one_le_baseSize (k : Type u) {G : Type v}
    [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G] [Nontrivial G]
    (H : _root_.Subgroup G) (hcore : H.normalCore = ⊥) :
    (kulshammerGraph k H).ediam + 1 ≤ (baseSize H : ℕ∞) := by
  have hb_pos : 0 < baseSize H := baseSize_pos_of_normalCore_eq_bot hcore
  have hediam : (kulshammerGraph k H).ediam ≤ ((baseSize H - 1 : ℕ) : ℕ∞) :=
    SimpleGraph.ediam_le_of_edist_le (edist_kulshammerGraph_le_baseSize_pred H hcore)
  calc (kulshammerGraph k H).ediam + 1
      ≤ ((baseSize H - 1 : ℕ) : ℕ∞) + 1 := add_le_add hediam le_rfl
    _ = (((baseSize H - 1) + 1 : ℕ) : ℕ∞) := by norm_cast
    _ = (baseSize H : ℕ∞) := congrArg Nat.cast (Nat.sub_add_cancel hb_pos)

/-- **Fritzsche--Külshammer--Reiche diameter bound for core-free subgroups**: over an algebraically
closed field `k` of characteristic zero, for every nontrivial finite group `G` and every subgroup
`H ≤ G` with `H.normalCore = ⊥`, `(kulshammerGraph k H).diam + 1 ≤ baseSize H`. -/
theorem diam_kulshammerGraph_succ_le_baseSize (k : Type u) {G : Type v}
    [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G] [Nontrivial G]
    (H : _root_.Subgroup G) (hcore : H.normalCore = ⊥) :
    (kulshammerGraph k H).diam + 1 ≤ baseSize H := by
  have hediam := ediam_kulshammerGraph_add_one_le_baseSize k H hcore
  have hne_top : (kulshammerGraph k H).ediam ≠ ⊤ :=
    (ediam_kulshammerGraph_ne_top_iff_normalCore_eq_bot H).mpr hcore
  rw [← SimpleGraph.natCast_diam_eq_ediam_iff.mpr hne_top] at hediam
  exact_mod_cast hediam

/-- Combined connectedness and diameter formulation of the Fritzsche--Külshammer--Reiche theorem
for core-free subgroups of nontrivial finite groups. -/
theorem connected_and_diam_kulshammerGraph_succ_le_baseSize (k : Type u) {G : Type v}
    [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G] [Nontrivial G]
    (H : _root_.Subgroup G) (hcore : H.normalCore = ⊥) :
    (kulshammerGraph k H).Connected ∧ (kulshammerGraph k H).diam + 1 ≤ baseSize H :=
  ⟨(connected_kulshammerGraph_iff_normalCore_eq_bot H).mpr hcore,
    diam_kulshammerGraph_succ_le_baseSize k H hcore⟩

end CoreFreeDiameterBound

end Subgroup

/-! ### Section 4: Faithful Transitive Permutation Group Bound -/

namespace MulAction

open _root_.MulAction

section FaithfulTransitiveDiameterBound

/-- Over an algebraically closed field `k` of characteristic zero, for any faithful and transitive
action of a nontrivial finite group `G` on `Ω`, any point `ω : Ω`, and any irreducible characters
`α, β` of `stabilizer G ω`, `(Subgroup.kulshammerGraph k (stabilizer G ω)).dist α β + 1 ≤
  baseSize G Ω`. -/
theorem dist_kulshammerGraph_stabilizer_succ_le_baseSize {k : Type u} {G : Type v} {Ω : Type w}
    [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G] [Nontrivial G]
    [_root_.MulAction G Ω] [FaithfulSMul G Ω] [IsPretransitive G Ω] (ω : Ω)
    (α β : TauCeti.irreducibleCharacters k (stabilizer G ω)) :
    (Subgroup.kulshammerGraph k (stabilizer G ω)).dist α β + 1 ≤ baseSize G Ω := by
  rw [← stabilizer_baseSize_eq G ω]
  exact Subgroup.dist_kulshammerGraph_succ_le_baseSize (stabilizer G ω)
    (normalCore_stabilizer_eq_bot ω) α β

/-- **Fritzsche--Külshammer--Reiche extended-diameter bound for faithful transitive actions**: over
an algebraically closed field `k` of characteristic zero, for every nontrivial finite group `G`
acting faithfully and transitively on `Ω` and every point `ω : Ω`,
`(Subgroup.kulshammerGraph k (stabilizer G ω)).ediam + 1 ≤ (baseSize G Ω : ℕ∞)`. -/
theorem ediam_kulshammerGraph_stabilizer_add_one_le_baseSize (k : Type u) {G : Type v}
    {Ω : Type w} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G] [Nontrivial G]
    [_root_.MulAction G Ω] [FaithfulSMul G Ω] [IsPretransitive G Ω] (ω : Ω) :
    (Subgroup.kulshammerGraph k (stabilizer G ω)).ediam + 1 ≤ (baseSize G Ω : ℕ∞) := by
  rw [← stabilizer_baseSize_eq G ω]
  exact Subgroup.ediam_kulshammerGraph_add_one_le_baseSize k (stabilizer G ω)
    (normalCore_stabilizer_eq_bot ω)

/-- **Fritzsche--Külshammer--Reiche diameter bound for faithful transitive actions**: over an
algebraically closed field `k` of characteristic zero, for every nontrivial finite group `G` acting
faithfully and transitively on `Ω` and every point `ω : Ω`,
`(Subgroup.kulshammerGraph k (stabilizer G ω)).diam + 1 ≤ baseSize G Ω`. -/
theorem diam_kulshammerGraph_stabilizer_succ_le_baseSize (k : Type u) {G : Type v} {Ω : Type w}
    [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G] [Nontrivial G]
    [_root_.MulAction G Ω] [FaithfulSMul G Ω] [IsPretransitive G Ω] (ω : Ω) :
    (Subgroup.kulshammerGraph k (stabilizer G ω)).diam + 1 ≤ baseSize G Ω := by
  rw [← stabilizer_baseSize_eq G ω]
  exact Subgroup.diam_kulshammerGraph_succ_le_baseSize k (stabilizer G ω)
    (normalCore_stabilizer_eq_bot ω)

/-- Combined connectedness and diameter bound for point stabilizers of faithful transitive actions
of nontrivial finite groups. -/
theorem connected_and_diam_kulshammerGraph_stabilizer_succ_le_baseSize (k : Type u) {G : Type v}
    {Ω : Type w} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G] [Nontrivial G]
    [_root_.MulAction G Ω] [FaithfulSMul G Ω] [IsPretransitive G Ω] (ω : Ω) :
    (Subgroup.kulshammerGraph k (stabilizer G ω)).Connected ∧
      (Subgroup.kulshammerGraph k (stabilizer G ω)).diam + 1 ≤ baseSize G Ω :=
  ⟨connected_kulshammerGraph_stabilizer ω,
    diam_kulshammerGraph_stabilizer_succ_le_baseSize k ω⟩

end FaithfulTransitiveDiameterBound

end MulAction

end PaperLib
