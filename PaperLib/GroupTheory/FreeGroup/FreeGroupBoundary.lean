module

public import PaperLib.GroupTheory.FreeGroup.BoundedCancellation
public import PaperLib.GroupTheory.FreeGroup.ReducedRay
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Homeomorph.Defs

import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.Discrete

/-!
# Basis-Free Gromov Boundary of Finitely Generated Free Groups

Constructs the basis-free boundary `FreeGroup.FreeGroupBoundary F` of a finitely generated free
group `F` as the quotient of intrinsic boundary-convergent sequences `FreeGroup.IsBoundarySeq F`
modulo `FreeGroup.BoundaryEquivRel F`, independent of any choice of basis:

- Basis-local characterizations `FreeGroup.isBoundarySeq_iff_of_basis` and
  `FreeGroup.boundaryEquivRel_iff_of_basis` via Cooper's bounded cancellation lemma.
- Canonical basis-induced bijection `FreeGroup.boundaryEquiv` and homeomorphism
  `FreeGroup.boundaryHomeomorph` onto `FreeGroup.ReducedRay A`, yielding compact Hausdorff
  instances `instT2SpaceFreeGroupBoundary` and `instCompactSpaceFreeGroupBoundary`.
- Continuous left `F`-action `instMulActionFreeGroupBoundary` and
  `instContinuousConstSMulFreeGroupBoundary`, intertwined with `FreeGroup.boundaryEquiv` via
  `FreeGroup.boundaryEquiv_smul`.

## Main declarations

- `FreeGroup.IsBoundarySeq`, `FreeGroup.BoundaryEquivRel`, `FreeGroup.FreeGroupBoundary`,
  `FreeGroup.isBoundarySeq_iff_of_basis`, `FreeGroup.boundaryEquivRel_iff_of_basis`,
  `FreeGroup.equivalence_boundaryEquivRel`.
- `FreeGroup.rayOfBoundarySeq`, `FreeGroup.boundarySeqOfRay`, `FreeGroup.boundaryEquiv`,
  `FreeGroup.boundaryEquiv_transition_prefix`, `FreeGroup.boundaryHomeomorph`,
  `FreeGroup.instTopologicalSpaceFreeGroupBoundary`, `FreeGroup.instT2SpaceFreeGroupBoundary`,
  `FreeGroup.instCompactSpaceFreeGroupBoundary`.
- `FreeGroup.isBoundarySeq_mul_left`, `FreeGroup.instSMulFreeGroupBoundary`,
  `FreeGroup.instMulActionFreeGroupBoundary`, `FreeGroup.boundaryEquiv_smul`,
  `FreeGroup.instContinuousConstSMulFreeGroupBoundary`.
-/

@[expose] public section

open Filter Set Function TopologicalSpace
open scoped Topology

namespace FreeGroup

universe u v w

private lemma lcp_freeGroupMap_equiv {A B : Type*} [DecidableEq A] [DecidableEq B] (e : A ≃ B)
    (x y : FreeGroup A) : lcp (FreeGroup.map e x) (FreeGroup.map e y) = lcp x y := by
  have hword : ∀ z : FreeGroup A,
      (FreeGroup.map e z).toWord = z.toWord.map fun p ↦ (e p.1, p.2) := fun z ↦ by
    have hz : FreeGroup.map e z = mk (z.toWord.map fun p ↦ (e p.1, p.2)) := by
      conv_lhs => rw [← mk_toWord (x := z)]; simp [FreeGroup.map.mk]
    have hred : IsReduced (z.toWord.map fun p ↦ (e p.1, p.2)) := by
      rw [IsReduced, List.isChain_iff_getElem]; intro i hi
      simp only [List.length_map, List.getElem_map] at hi ⊢
      intro heq
      exact ((List.isChain_iff_getElem.mp (isReduced_toWord (x := z))) i hi) (e.injective heq)
    rw [hz, toWord_mk, hred.reduce_eq]
  apply le_antisymm
  · have hl₁ : (FreeGroup.map e x).toWord.length = x.toWord.length := by rw [hword, List.length_map]
    have hl₂ : (FreeGroup.map e y).toWord.length = y.toWord.length := by rw [hword, List.length_map]
    rw [le_lcp_iff]; refine ⟨?_, ?_, ?_⟩
    · simpa [hl₁] using lcp_le_length_left (FreeGroup.map e x) (FreeGroup.map e y)
    · simpa [hl₂] using lcp_le_length_right (FreeGroup.map e x) (FreeGroup.map e y)
    · have ht := take_lcp_eq (FreeGroup.map e x) (FreeGroup.map e y)
      simp only [hword, ← List.map_take] at ht
      exact List.map_injective_iff.mpr (fun p q h ↦ by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (e.injective h.1) h.2) ht
  · have hl₁ : x.toWord.length = (FreeGroup.map e x).toWord.length := by rw [hword, List.length_map]
    have hl₂ : y.toWord.length = (FreeGroup.map e y).toWord.length := by rw [hword, List.length_map]
    rw [le_lcp_iff]; refine ⟨?_, ?_, ?_⟩
    · simpa [hl₁] using lcp_le_length_left x y
    · simpa [hl₂] using lcp_le_length_right x y
    · have ht := take_lcp_eq x y; simp only [hword, ← List.map_take, ht]

private lemma basis_nonempty_iff {F : Type*} [Group F] {A B : Type*}
    (bA : FreeGroupBasis A F) (bB : FreeGroupBasis B F) : Nonempty A ↔ Nonempty B := by
  constructor <;> rintro ⟨a⟩ <;> by_contra hne <;> rw [not_nonempty_iff] at hne
  · have h1 : bA.repr.symm (of a) = 1 :=
      bB.repr.injective (Subsingleton.elim _ (bB.repr 1))
    exact of_ne_one a (bA.repr.symm.injective (h1.trans (_root_.map_one bA.repr.symm).symm))
  · have h1 : bB.repr.symm (of a) = 1 :=
      bA.repr.injective (Subsingleton.elim _ (bA.repr 1))
    exact of_ne_one a (bB.repr.symm.injective (h1.trans (_root_.map_one bB.repr.symm).symm))

private lemma lcp_transfer_of_equiv {A B : Type*} [Finite A] [Nonempty A] [DecidableEq A]
    [Finite B] [Nonempty B] [DecidableEq B] (φ : FreeGroup A ≃* FreeGroup B) (K : ℕ) :
    ∃ D : ℕ, ∀ x y : FreeGroup A, D ≤ lcp x y → K ≤ lcp (φ x) (φ y) := by
  have := Fintype.ofFinite A; have := Fintype.ofFinite B
  refine ⟨morphMaxNorm φ.symm.toMonoidHom * (K + cooperBound φ), fun x y hxy ↦ ?_⟩
  set D := morphMaxNorm φ.symm.toMonoidHom * (K + cooperBound φ)
  set p := mk (x.toWord.take D)
  have hp_norm : norm p = D := by
    have hle : D ≤ x.toWord.length := hxy.trans (lcp_le_length_left x y)
    simp only [norm, p, toWord_mk,
      (isReduced_toWord.infix (List.take_prefix D _).isInfix).reduce_eq,
      List.length_take_of_le hle]
  have hlow := hp_norm ▸ norm_le_mul_norm_map φ p
  have h1 := one_le_morphMaxNorm_of_injective φ.symm.toMonoidHom φ.symm.injective
  have hphi_p : K + cooperBound φ ≤ norm (φ p) := Nat.le_of_mul_le_mul_left hlow h1
  exact (by omega : K ≤ norm (φ p) - cooperBound φ).trans
    (norm_map_prefix_sub_cooperBound_le_lcp φ hxy)

/-- Intrinsic predicate characterizing sequences `ℕ → F` converging to the boundary of a finitely
generated free group `F`, defined by quantifying over all finite bases of `F`. -/
def IsBoundarySeq (F : Type u) [Group F] (u : ℕ → F) : Prop :=
  (∃ (A : Type u) (_ : Fintype A) (_ : DecidableEq A), Nonempty (FreeGroupBasis A F)) ∧
    ∀ (A : Type u) [Fintype A] [DecidableEq A] (b : FreeGroupBasis A F) (K : ℕ),
      ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, K ≤ lcp (b.repr (u m)) (b.repr (u n))

/-- Intrinsic equivalence relation on boundary sequences in `F`. -/
def BoundaryEquivRel (F : Type u) [Group F] (u v : {s : ℕ → F // IsBoundarySeq F s}) : Prop :=
  ∀ (A : Type u) [Fintype A] [DecidableEq A] (b : FreeGroupBasis A F) (K : ℕ),
    ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, K ≤ lcp (b.repr (u.1 m)) (b.repr (v.1 n))

/-- Basis-free boundary of a group `F`: quotient of intrinsic boundary sequences modulo
`BoundaryEquivRel F`. -/
def FreeGroupBoundary (F : Type u) [Group F] : Type u := Quot (BoundaryEquivRel F)

private lemma nonempty_of_lcp_one {F : Type*} [Group F] {A : Type*} [DecidableEq A]
    (b : FreeGroupBasis A F)
    {u : ℕ → F} (hu : ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, 1 ≤ lcp (b.repr (u m)) (b.repr (u n))) :
    Nonempty A := by
  by_contra hne; rw [not_nonempty_iff] at hne
  obtain ⟨N, hN⟩ := hu; have h1 := hN N le_rfl N le_rfl
  have hsub : b.repr (u N) = 1 := Subsingleton.elim _ _; rw [hsub, lcp_one_left] at h1; omega

theorem isBoundarySeq_iff_of_basis {F : Type u} [Group F] {A : Type v}
    [Finite A] [DecidableEq A] (b : FreeGroupBasis A F) {u : ℕ → F} :
    IsBoundarySeq F u ↔
      ∀ K : ℕ, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, K ≤ lcp (b.repr (u m)) (b.repr (u n)) := by
  have := Fintype.ofFinite A
  let e : A ≃ ULift.{u} (Fin (Fintype.card A)) := (Fintype.equivFin A).trans Equiv.ulift.symm
  let b' := b.reindex e
  refine ⟨fun hu K ↦ ?_, fun hu ↦ ⟨⟨_, inferInstance, inferInstance, ⟨b'⟩⟩, fun B _ _ bB K ↦ ?_⟩⟩
  · obtain ⟨N, hN⟩ := hu.2 _ b' K
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have h1 := hN m hm n hn
    change K ≤ lcp (FreeGroup.map e (b.repr (u m))) (FreeGroup.map e (b.repr (u n))) at h1
    rwa [lcp_freeGroupMap_equiv] at h1
  · have hA : Nonempty A := nonempty_of_lcp_one b (hu 1)
    have hB : Nonempty B := (basis_nonempty_iff b bB).mp hA
    obtain ⟨D, hD⟩ := lcp_transfer_of_equiv (b.repr.symm.trans bB.repr) K
    obtain ⟨N, hN⟩ := hu D; exact ⟨N, fun m hm n hn ↦ by simpa using hD _ _ (hN m hm n hn)⟩

theorem boundaryEquivRel_iff_of_basis {F : Type u} [Group F] {A : Type v}
    [Finite A] [DecidableEq A] (b : FreeGroupBasis A F)
    {u v : {s : ℕ → F // IsBoundarySeq F s}} :
    BoundaryEquivRel F u v ↔
      ∀ K : ℕ, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, K ≤ lcp (b.repr (u.1 m)) (b.repr (v.1 n)) := by
  have := Fintype.ofFinite A
  let e : A ≃ ULift.{u} (Fin (Fintype.card A)) := (Fintype.equivFin A).trans Equiv.ulift.symm
  let b' := b.reindex e
  refine ⟨fun huv K ↦ ?_, fun huv B _ _ bB K ↦ ?_⟩
  · obtain ⟨N, hN⟩ := huv _ b' K
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have h1 := hN m hm n hn
    change K ≤ lcp (FreeGroup.map e (b.repr (u.1 m))) (FreeGroup.map e (b.repr (v.1 n))) at h1
    rwa [lcp_freeGroupMap_equiv] at h1
  · have hA : Nonempty A := nonempty_of_lcp_one b ((isBoundarySeq_iff_of_basis b).mp u.2 1)
    have hB : Nonempty B := (basis_nonempty_iff b bB).mp hA
    obtain ⟨D, hD⟩ := lcp_transfer_of_equiv (b.repr.symm.trans bB.repr) K
    obtain ⟨N, hN⟩ := huv D; exact ⟨N, fun m hm n hn ↦ by simpa using hD _ _ (hN m hm n hn)⟩

theorem equivalence_boundaryEquivRel (F : Type u) [Group F] :
    Equivalence (BoundaryEquivRel F) where
  refl u A _ _ b K := u.2.2 A b K
  symm huv A _ _ b K := by
    obtain ⟨N, hN⟩ := huv A b K
    exact ⟨N, fun m hm n hn ↦ by rw [lcp_comm]; exact hN n hn m hm⟩
  trans {u v w} huv hvw A _ _ b K := by
    obtain ⟨N₁, hN₁⟩ := huv A b K; obtain ⟨N₂, hN₂⟩ := hvw A b K
    refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
    have h1 := hN₁ m ((le_max_left N₁ N₂).trans hm) (max N₁ N₂) (le_max_left N₁ N₂)
    have h2 := hN₂ (max N₁ N₂) (le_max_right N₁ N₂) n ((le_max_right N₁ N₂).trans hn)
    exact (le_min h1 h2).trans
      (min_lcp_le (b.repr (u.1 m)) (b.repr (v.1 (max N₁ N₂))) (b.repr (w.1 n)))

private lemma boundarySeq_stabilizes {F : Type*} [Group F] {A : Type*} [Finite A] [DecidableEq A]
    (b : FreeGroupBasis A F) (u : {s : ℕ → F // IsBoundarySeq F s}) (k : ℕ) :
    ∃ a : A × Bool, ∃ N : ℕ, ∀ n ≥ N, (b.repr (u.1 n)).toWord[k]? = some a := by
  obtain ⟨N, hN⟩ := (isBoundarySeq_iff_of_basis b).mp u.2 (k + 1)
  have hlenN : k < (b.repr (u.1 N)).toWord.length := by
    have h := hN N le_rfl N le_rfl; exact Nat.lt_of_succ_le (h.trans (lcp_le_length_left _ _))
  refine ⟨(b.repr (u.1 N)).toWord[k], N, fun n hn ↦ ?_⟩
  have hlcp := hN N le_rfl n hn
  have htake : (b.repr (u.1 n)).toWord.take (k + 1) = (b.repr (u.1 N)).toWord.take (k + 1) := by
    have h := congrArg (List.take (k + 1)) (take_lcp_eq (b.repr (u.1 N)) (b.repr (u.1 n)))
    rw [List.take_take, List.take_take, Nat.min_eq_left hlcp] at h; exact h.symm
  have hget := congrArg (·[k]?) htake
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
    List.getElem?_eq_getElem hlenN] at hget
  exact hget

/-- Extract the canonical reduced ray over basis `b` represented by a boundary sequence. -/
noncomputable def rayOfBoundarySeq {F : Type*} [Group F] {A : Type*}
    [Finite A] [DecidableEq A] (b : FreeGroupBasis A F)
    (u : {s : ℕ → F // IsBoundarySeq F s}) : ReducedRay A where
  seq k := Classical.choose (show ∃ a : A × Bool, ∃ N : ℕ,
      ∀ n ≥ N, (b.repr (u.1 n)).toWord[k]? = some a from by
    exact boundarySeq_stabilizes b u k)
  reduced k := by
    obtain ⟨N₁, hN₁⟩ := Classical.choose_spec (show ∃ a : A × Bool, ∃ N : ℕ,
      ∀ n ≥ N, (b.repr (u.1 n)).toWord[k]? = some a from by
        exact boundarySeq_stabilizes b u k)
    obtain ⟨N₂, hN₂⟩ := Classical.choose_spec (show ∃ a : A × Bool, ∃ N : ℕ,
      ∀ n ≥ N, (b.repr (u.1 n)).toWord[k + 1]? = some a from by
        exact boundarySeq_stabilizes b u (k + 1))
    set N := max N₁ N₂
    have h1 := hN₁ N (le_max_left _ _); have h2 := hN₂ N (le_max_right _ _)
    have hlen : k + 1 < (b.repr (u.1 N)).toWord.length := by
      by_contra hle; push Not at hle; rw [List.getElem?_eq_none hle] at h2; cases h2
    have hk1 : (b.repr (u.1 N)).toWord[k] =
        Classical.choose (show ∃ a : A × Bool, ∃ N : ℕ,
          ∀ n ≥ N, (b.repr (u.1 n)).toWord[k]? = some a from by
            exact boundarySeq_stabilizes b u k) := by
      rw [List.getElem?_eq_getElem (Nat.lt_of_succ_lt hlen), Option.some.injEq] at h1
      exact h1
    have hk2 : (b.repr (u.1 N)).toWord[k + 1] =
        Classical.choose (show ∃ a : A × Bool, ∃ N : ℕ,
          ∀ n ≥ N, (b.repr (u.1 n)).toWord[k + 1]? = some a from by
            exact boundarySeq_stabilizes b u (k + 1)) := by
      rw [List.getElem?_eq_getElem hlen, Option.some.injEq] at h2
      exact h2
    have hch := (List.isChain_iff_getElem.mp (isReduced_toWord (x := b.repr (u.1 N)))) k hlen
    have hneq : (b.repr (u.1 N)).toWord[k + 1] ≠ invLetter (b.repr (u.1 N)).toWord[k] := by
      intro heq
      have h2 := hch (by rw [heq]; rfl)
      have hb : (b.repr (u.1 N)).toWord[k + 1].2 = !(b.repr (u.1 N)).toWord[k].2 := by
        rw [heq]; rfl
      rw [hb] at h2
      exact Bool.not_ne_self _ h2.symm
    rw [← hk1, ← hk2]
    exact hneq

private lemma rayOfBoundarySeq_spec {F : Type*} [Group F] {A : Type*} [Finite A] [DecidableEq A]
    (b : FreeGroupBasis A F) (u : {s : ℕ → F // IsBoundarySeq F s}) (k : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, (b.repr (u.1 n)).toWord[k]? = some ((rayOfBoundarySeq b u).seq k) :=
  Classical.choose_spec (show ∃ a : A × Bool, ∃ N : ℕ,
    ∀ n ≥ N, (b.repr (u.1 n)).toWord[k]? = some a from by
      exact boundarySeq_stabilizes b u k)

private lemma rayOfBoundarySeq_prefixWord {F : Type*} [Group F] {A : Type*}
    [Finite A] [DecidableEq A] (b : FreeGroupBasis A F)
    (u : {s : ℕ → F // IsBoundarySeq F s}) (K : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, (rayOfBoundarySeq b u).prefixWord K <+: (b.repr (u.1 n)).toWord := by
  induction K with
  | zero => exact ⟨0, fun _ _ ↦ by simp⟩
  | succ K ih =>
    obtain ⟨N₁, hN₁⟩ := ih; obtain ⟨N₂, hN₂⟩ := rayOfBoundarySeq_spec b u K
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have hp := hN₁ n ((le_max_left _ _).trans hn); have hs := hN₂ n ((le_max_right _ _).trans hn)
    have hlen : K < (b.repr (u.1 n)).toWord.length := by
      by_contra hle; push Not at hle; rw [List.getElem?_eq_none hle] at hs; cases hs
    rw [List.prefix_iff_getElem]; refine ⟨by simp; omega, fun i hi ↦ ?_⟩
    have hget : (b.repr (u.1 n)).toWord[K] = (rayOfBoundarySeq b u).seq K := by
      simpa [List.getElem?_eq_getElem hlen] using hs
    simp only [ReducedRay.getElem_prefixWord]
    by_cases hiK : i < K
    · obtain ⟨_, ht⟩ := hp; have e := congrArg (·[i]?) ht
      rw [List.getElem?_append_left (by simp [hiK]), List.getElem?_eq_getElem (by simp; omega),
        List.getElem?_eq_getElem (by omega)] at e
      simpa using Option.some.inj e
    · have hi_eq : i = K := by simp only [ReducedRay.length_prefixWord] at hi; omega
      subst hi_eq; exact hget.symm

/-- Canonical boundary sequence representing a reduced ray `r` with respect to basis `b`. -/
noncomputable def boundarySeqOfRay {F : Type*} [Group F] {A : Type*}
    [Finite A] [DecidableEq A] (b : FreeGroupBasis A F) (r : ReducedRay A) :
    {s : ℕ → F // IsBoundarySeq F s} :=
  ⟨fun n ↦ b.repr.symm (mk (r.prefixWord n)), (isBoundarySeq_iff_of_basis b).mpr fun K ↦
    ⟨K, fun m hm n hn ↦ by
      simp only [MulEquiv.apply_symm_apply, le_lcp_iff, r.toWord_mk_prefixWord,
        ReducedRay.length_prefixWord, r.take_prefixWord]
      exact ⟨hm, hn, by rw [Nat.min_eq_left hm, Nat.min_eq_left hn]⟩⟩⟩

/-- Canonical bijection between `FreeGroupBoundary F` and `ReducedRay A` for any finite basis
`b : FreeGroupBasis A F`. -/
noncomputable def boundaryEquiv {F : Type u} [Group F] {A : Type v}
    [Finite A] [DecidableEq A] (b : FreeGroupBasis A F) :
    FreeGroupBoundary F ≃ ReducedRay A where
  toFun := Quot.lift (rayOfBoundarySeq b) fun u v huv ↦ by
    apply ReducedRay.ext; funext k
    obtain ⟨N₁, hN₁⟩ := rayOfBoundarySeq_spec b u k; obtain ⟨N₂, hN₂⟩ := rayOfBoundarySeq_spec b v k
    obtain ⟨N₃, hN₃⟩ := (boundaryEquivRel_iff_of_basis b).mp huv (k + 1)
    set N := max N₁ (max N₂ N₃)
    have hlcp := hN₃ N ((le_max_right _ _).trans (le_max_right _ _))
      N ((le_max_right _ _).trans (le_max_right _ _))
    have htake := congrArg (·[k]?) (take_lcp_eq (b.repr (u.1 N)) (b.repr (v.1 N)))
    have hl1 : k < lcp (b.repr (u.1 N)) (b.repr (v.1 N)) := by omega
    rw [List.getElem?_take_of_lt hl1, List.getElem?_take_of_lt hl1,
      hN₁ N (le_max_left _ _), hN₂ N ((le_max_left _ _).trans (le_max_right _ _))] at htake
    exact Option.some.inj htake
  invFun r := Quot.mk (BoundaryEquivRel F) (boundarySeqOfRay b r)
  left_inv p := by
    induction p using Quot.inductionOn with | _ u =>
    apply Quot.sound; rw [boundaryEquivRel_iff_of_basis b]; intro K
    obtain ⟨N₁, hN₁⟩ := rayOfBoundarySeq_prefixWord b u K
    refine ⟨max K N₁, fun m hm n hn ↦ ?_⟩
    have hpm : (rayOfBoundarySeq b u).prefixWord K <+:
        (b.repr ((boundarySeqOfRay b (rayOfBoundarySeq b u)).1 m)).toWord := by
      simp only [boundarySeqOfRay, MulEquiv.apply_symm_apply, ReducedRay.toWord_mk_prefixWord]
      exact ReducedRay.prefixWord_prefix_of_le _ ((le_max_left _ _).trans hm)
    have hpn : (rayOfBoundarySeq b u).prefixWord K <+: (b.repr (u.1 n)).toWord :=
      hN₁ n ((le_max_right _ _).trans hn)
    dsimp only
    have hpm_l := hpm.length_le; have hpn_l := hpn.length_le
    rw [ReducedRay.length_prefixWord] at hpm_l hpn_l
    obtain ⟨_, htm⟩ := hpm; obtain ⟨_, htn⟩ := hpn
    rw [le_lcp_iff]; refine ⟨hpm_l, hpn_l, ?_⟩
    rw [← htm, ← htn, List.take_append_of_le_length (by rw [ReducedRay.length_prefixWord]),
      List.take_append_of_le_length (by rw [ReducedRay.length_prefixWord])]
  right_inv r := by
    apply ReducedRay.ext; funext k
    obtain ⟨N, hN⟩ := rayOfBoundarySeq_spec b (boundarySeqOfRay b r) k
    have h := hN (max N (k + 1)) (le_max_left _ _)
    have hlen : k < (b.repr ((boundarySeqOfRay b r).1 (max N (k + 1)))).toWord.length := by
      rw [boundarySeqOfRay, MulEquiv.apply_symm_apply, ReducedRay.toWord_mk_prefixWord,
        ReducedRay.length_prefixWord]
      omega
    rw [List.getElem?_eq_getElem hlen] at h
    simp only [boundarySeqOfRay, MulEquiv.apply_symm_apply, ReducedRay.toWord_mk_prefixWord,
      ReducedRay.getElem_prefixWord, Option.some.injEq] at h
    exact h.symm

theorem boundaryEquiv_transition_prefix {F : Type u} [Group F]
    {A₁ : Type v} [Finite A₁] [DecidableEq A₁] (b₁ : FreeGroupBasis A₁ F)
    {A₂ : Type w} [Finite A₂] [DecidableEq A₂] (b₂ : FreeGroupBasis A₂ F)
    (r : ReducedRay A₁) (K : ℕ) :
    ∃ M : ℕ, ∀ m ≥ M,
      ((boundaryEquiv b₂) ((boundaryEquiv b₁).symm r)).prefixWord K <+:
        ((b₁.repr.symm.trans b₂.repr) (mk (r.prefixWord m))).toWord :=
  rayOfBoundarySeq_prefixWord b₂ (boundarySeqOfRay b₁ r) K

private lemma continuous_boundaryEquiv_transition {F : Type u} [Group F]
    {A₁ : Type v} [Finite A₁] [DecidableEq A₁] [TopologicalSpace A₁] [DiscreteTopology A₁]
    (b₁ : FreeGroupBasis A₁ F)
    {A₂ : Type w} [Finite A₂] [DecidableEq A₂] [TopologicalSpace A₂]
    (b₂ : FreeGroupBasis A₂ F) :
    Continuous ((boundaryEquiv b₂) ∘ (boundaryEquiv b₁).symm) := by
  by_cases hA₁ : Nonempty A₁
  · have hA₂ : Nonempty A₂ := (basis_nonempty_iff b₁ b₂).mp hA₁
    have := Fintype.ofFinite A₁; have := Fintype.ofFinite A₂
    let φ := b₁.repr.symm.trans b₂.repr
    rw [isInducing_reducedRay_seq.continuous_iff]
    change Continuous (fun (r : ReducedRay A₁) (k : ℕ) ↦
      ((boundaryEquiv b₂) ((boundaryEquiv b₁).symm r)).seq k)
    rw [continuous_pi_iff]; intro k; refine continuous_iff_continuousAt.mpr fun r₀ ↦ ?_
    set N := morphMaxNorm φ.symm.toMonoidHom * (k + 1 + cooperBound φ)
    refine (continuousAt_const
      (y := ((boundaryEquiv b₂) ((boundaryEquiv b₁).symm r₀)).seq k)).congr ?_
    filter_upwards [(isOpen_reducedRay_prefix r₀ N).mem_nhds fun _ _ ↦ rfl] with r hr
    obtain ⟨M₁, hM₁⟩ := boundaryEquiv_transition_prefix b₁ b₂ r (k + 1)
    obtain ⟨M₀, hM₀⟩ := boundaryEquiv_transition_prefix b₁ b₂ r₀ (k + 1)
    set m := max N (max M₁ M₀)
    have hr_pref : r.prefixWord N = r₀.prefixWord N := List.ext_getElem (by simp) fun i hi _ ↦ by
      simp only [ReducedRay.getElem_prefixWord]
      exact hr i (by simp only [ReducedRay.length_prefixWord] at hi; omega)
    have hlcp_in : N ≤ lcp (mk (r.prefixWord m)) (mk (r₀.prefixWord m)) := by
      rw [le_lcp_iff, r.toWord_mk_prefixWord, r₀.toWord_mk_prefixWord,
        r.take_prefixWord, r₀.take_prefixWord, Nat.min_eq_left (le_max_left _ _), hr_pref]
      exact ⟨by simp only [ReducedRay.length_prefixWord]; exact le_max_left _ _,
        by simp only [ReducedRay.length_prefixWord]; exact le_max_left _ _, rfl⟩
    have hlcp_out : k + 1 ≤ lcp (φ (mk (r.prefixWord m))) (φ (mk (r₀.prefixWord m))) := by
      have hp := norm_map_prefix_sub_cooperBound_le_lcp φ hlcp_in
      have hp_norm : norm (mk ((r.prefixWord m).take N)) = N := by
        rw [norm, toWord_mk,
          ((r.isReduced_prefixWord m).infix (List.take_prefix N _).isInfix).reduce_eq,
          List.length_take_of_le
            (by simp only [ReducedRay.length_prefixWord]; exact le_max_left _ _)]
      have h1 := one_le_morphMaxNorm_of_injective φ.symm.toMonoidHom φ.symm.injective
      have hlow := norm_le_mul_norm_map φ (mk ((r.prefixWord m).take N))
      rw [hp_norm] at hlow
      have hphi_p : k + 1 + cooperBound φ ≤ norm (φ (mk ((r.prefixWord m).take N))) :=
        Nat.le_of_mul_le_mul_left hlow h1
      rw [r.toWord_mk_prefixWord] at hp; omega
    have h1 := hM₁ m ((le_max_left _ _).trans (le_max_right _ _))
    have h0 := hM₀ m ((le_max_right _ _).trans (le_max_right _ _))
    have htake := congrArg (·[k]?)
      (take_lcp_eq (φ (mk (r.prefixWord m))) (φ (mk (r₀.prefixWord m))))
    have hk1 : k < lcp (φ (mk (r.prefixWord m))) (φ (mk (r₀.prefixWord m))) := by omega
    rw [List.getElem?_take_of_lt hk1, List.getElem?_take_of_lt hk1] at htake
    obtain ⟨_, ht₁⟩ := h1; obtain ⟨_, ht₀⟩ := h0
    have e1 := congrArg (·[k]?) ht₁; have e0 := congrArg (·[k]?) ht₀
    rw [List.getElem?_append_left (by simp), List.getElem?_eq_getElem (by simp)] at e1 e0
    simp only [ReducedRay.getElem_prefixWord] at e1 e0
    rw [← e1, ← e0] at htake; exact (Option.some.inj htake).symm
  · rw [not_nonempty_iff] at hA₁
    have : IsEmpty (ReducedRay A₁) := ⟨fun r ↦ IsEmpty.false (r.seq 0).1⟩
    exact continuous_of_discreteTopology

private lemma isEmpty_freeGroupBoundary_of_not_exists {F : Type u} [Group F]
    (h : ¬ ∃ n : ℕ, Nonempty (FreeGroupBasis (Fin n) F)) : IsEmpty (FreeGroupBoundary F) :=
  ⟨fun p ↦ by
    obtain ⟨u⟩ := Quot.exists_rep p; obtain ⟨B, _, _, ⟨bB⟩⟩ := u.2.1
    exact h ⟨Fintype.card B, ⟨bB.reindex (Fintype.equivFin B)⟩⟩⟩

/-- Canonical topology on `FreeGroupBoundary F`, induced from any finite `Fin n`-basis. -/
noncomputable instance instTopologicalSpaceFreeGroupBoundary {F : Type u} [Group F] :
    TopologicalSpace (FreeGroupBoundary F) := by
  classical
  exact if h : ∃ n : ℕ, Nonempty (FreeGroupBasis (Fin n) F)
    then TopologicalSpace.induced (boundaryEquiv (Classical.choose_spec h).some) inferInstance
    else ⊥

/-- For every finite basis `b : FreeGroupBasis A F` (`[DiscreteTopology A]`), `boundaryEquiv b`
is a homeomorphism `FreeGroupBoundary F ≃ₜ ReducedRay A`. -/
noncomputable def boundaryHomeomorph {F : Type u} [Group F] {A : Type v}
    [Finite A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
    (b : FreeGroupBasis A F) : FreeGroupBoundary F ≃ₜ ReducedRay A where
  toEquiv := boundaryEquiv b
  continuous_toFun := by
    classical
    by_cases h : ∃ n : ℕ, Nonempty (FreeGroupBasis (Fin n) F)
    · let b₀ := (Classical.choose_spec h).some
      have htop : (instTopologicalSpaceFreeGroupBoundary : TopologicalSpace (FreeGroupBoundary F)) =
          TopologicalSpace.induced (boundaryEquiv b₀) inferInstance := by
        change (if h' : ∃ n : ℕ, Nonempty (FreeGroupBasis (Fin n) F) then _ else ⊥) = _
        split_ifs; rfl
      have hb₀ : Continuous (boundaryEquiv b₀) := by rw [htop, continuous_iff_le_induced]
      change Continuous (⇑(boundaryEquiv b))
      rw [show (boundaryEquiv b : FreeGroupBoundary F → ReducedRay A) =
          ((boundaryEquiv b) ∘ (boundaryEquiv b₀).symm) ∘ (boundaryEquiv b₀) from
        funext fun _ ↦ by simp]
      exact (continuous_boundaryEquiv_transition b₀ b).comp hb₀
    · have := isEmpty_freeGroupBoundary_of_not_exists h; exact continuous_of_discreteTopology
  continuous_invFun := by
    classical
    by_cases h : ∃ n : ℕ, Nonempty (FreeGroupBasis (Fin n) F)
    · let b₀ := (Classical.choose_spec h).some
      have htop : (instTopologicalSpaceFreeGroupBoundary : TopologicalSpace (FreeGroupBoundary F)) =
          TopologicalSpace.induced (boundaryEquiv b₀) inferInstance := by
        change (if h' : ∃ n : ℕ, Nonempty (FreeGroupBasis (Fin n) F) then _ else ⊥) = _
        split_ifs; rfl
      change Continuous (⇑(boundaryEquiv b).symm)
      rw [htop, continuous_induced_rng]
      change Continuous ((boundaryEquiv b₀) ∘ (boundaryEquiv b).symm)
      exact continuous_boundaryEquiv_transition b b₀
    · have := isEmpty_freeGroupBoundary_of_not_exists h
      have := (boundaryEquiv b).symm.isEmpty; exact continuous_of_discreteTopology

@[simp] theorem boundaryHomeomorph_apply {F : Type u} [Group F] {A : Type v}
    [Finite A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
    (b : FreeGroupBasis A F) (p : FreeGroupBoundary F) :
    boundaryHomeomorph b p = boundaryEquiv b p := rfl

@[simp] theorem boundaryHomeomorph_symm_apply {F : Type u} [Group F] {A : Type v}
    [Finite A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
    (b : FreeGroupBasis A F) (r : ReducedRay A) :
    (boundaryHomeomorph b).symm r = (boundaryEquiv b).symm r := rfl

instance instT2SpaceFreeGroupBoundary {F : Type u} [Group F] : T2Space (FreeGroupBoundary F) := by
  classical
  by_cases h : ∃ n : ℕ, Nonempty (FreeGroupBasis (Fin n) F)
  · exact (boundaryHomeomorph (Classical.choose_spec h).some).isHomeomorph.isEmbedding.t2Space
  · have := isEmpty_freeGroupBoundary_of_not_exists h; infer_instance

instance instCompactSpaceFreeGroupBoundary {F : Type u} [Group F] :
    CompactSpace (FreeGroupBoundary F) := by
  classical
  by_cases h : ∃ n : ℕ, Nonempty (FreeGroupBasis (Fin n) F)
  · exact (boundaryHomeomorph (Classical.choose_spec h).some).symm.compactSpace
  · have := isEmpty_freeGroupBoundary_of_not_exists h; infer_instance

private lemma lcp_mul_left_ge {A : Type*} [DecidableEq A] (h x y : FreeGroup A) :
    lcp x y - norm h ≤ lcp (h * x) (h * y) := by
  have h1 := norm_inv_mul_add_two_mul_lcp x y
  have h2 := norm_inv_mul_add_two_mul_lcp (h * x) (h * y)
  have hinv_eq : (h * x)⁻¹ * (h * y) = x⁻¹ * y := by group
  have hx : norm x ≤ norm h + norm (h * x) :=
    calc norm x = norm (h⁻¹ * (h * x)) := by simp
      _ ≤ norm h⁻¹ + norm (h * x) := norm_mul_le _ _
      _ = norm h + norm (h * x) := by rw [norm_inv_eq]
  have hy : norm y ≤ norm h + norm (h * y) :=
    calc norm y = norm (h⁻¹ * (h * y)) := by simp
      _ ≤ norm h⁻¹ + norm (h * y) := norm_mul_le _ _
      _ = norm h + norm (h * y) := by rw [norm_inv_eq]
  rw [hinv_eq] at h2; omega

theorem isBoundarySeq_mul_left {F : Type u} [Group F] (g : F)
    {u : ℕ → F} (hu : IsBoundarySeq F u) : IsBoundarySeq F (fun n ↦ g * u n) := by
  refine ⟨hu.1, fun A _ _ b K ↦ ?_⟩
  obtain ⟨N, hN⟩ := hu.2 A b (K + norm (b.repr g))
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have h1 := hN m hm n hn; have h2 := lcp_mul_left_ge (b.repr g) (b.repr (u m)) (b.repr (u n))
  simp only [b.repr.map_mul]; omega

noncomputable instance instSMulFreeGroupBoundary {F : Type u} [Group F] :
    SMul F (FreeGroupBoundary F) where
  smul g := Quot.lift
    (fun u ↦ Quot.mk (BoundaryEquivRel F) ⟨fun n ↦ g * u.1 n, isBoundarySeq_mul_left g u.2⟩)
    (fun u v huv ↦ Quot.sound fun A _ _ b K ↦ by
      obtain ⟨N, hN⟩ := huv A b (K + norm (b.repr g))
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have h1 := hN m hm n hn
      have h2 := lcp_mul_left_ge (b.repr g) (b.repr (u.1 m)) (b.repr (v.1 n))
      simp only [b.repr.map_mul]; omega)

noncomputable instance instMulActionFreeGroupBoundary {F : Type u} [Group F] :
    MulAction F (FreeGroupBoundary F) where
  one_smul p := by
    induction p using Quot.inductionOn with | _ u =>
    change Quot.mk _ ⟨fun n ↦ 1 * u.1 n, _⟩ = Quot.mk _ u
    simp only [one_mul]
  mul_smul g₁ g₂ p := by
    induction p using Quot.inductionOn with | _ u =>
    refine congrArg (Quot.mk _) (Subtype.ext (funext fun n ↦ mul_assoc g₁ g₂ (u.1 n)))

theorem boundaryEquiv_symm_boundaryEquiv {F : Type u} [Group F] {A : Type v}
    [Finite A] [DecidableEq A] (b : FreeGroupBasis A F) (p : FreeGroupBoundary F) :
    (boundaryEquiv b).symm (boundaryEquiv b p) = p :=
  (boundaryEquiv b).symm_apply_apply p

theorem boundaryEquiv_boundaryEquiv_symm {F : Type u} [Group F] {A : Type v}
    [Finite A] [DecidableEq A] (b : FreeGroupBasis A F) (r : ReducedRay A) :
    boundaryEquiv b ((boundaryEquiv b).symm r) = r :=
  (boundaryEquiv b).apply_symm_apply r

theorem boundaryEquiv_smul {F : Type u} [Group F] {A : Type v} [Finite A] [DecidableEq A]
    (b : FreeGroupBasis A F) (g : F) (p : FreeGroupBoundary F) :
    boundaryEquiv b (g • p) = (b.repr g) • (boundaryEquiv b p) := by
  apply ReducedRay.ext; funext k
  set r := boundaryEquiv b p
  have hp : p = (boundaryEquiv b).symm r := ((boundaryEquiv b).symm_apply_apply p).symm
  conv_lhs => rw [hp]
  have hlhs : (boundaryEquiv b (g • (boundaryEquiv b).symm r)).seq k =
      (rayOfBoundarySeq b ⟨fun n ↦ g * (boundarySeqOfRay b r).1 n,
        isBoundarySeq_mul_left g (boundarySeqOfRay b r).2⟩).seq k := rfl
  rw [hlhs]
  obtain ⟨N, hN⟩ := rayOfBoundarySeq_spec b ⟨fun n ↦ g * (boundarySeqOfRay b r).1 n,
    isBoundarySeq_mul_left g (boundarySeqOfRay b r).2⟩ k
  set m := max N (k + 1 + (b.repr g).toWord.length)
  have h1 := hN m (le_max_left _ _)
  obtain ⟨_, ht⟩ := prefixWord_smul_prefix_toWord_mul (b.repr g) r m
  have hpref_len : k < ((b.repr g • r).prefixWord (m - (b.repr g).toWord.length)).length := by
    simp [m]; omega
  have hrepr : b.repr (g * (boundarySeqOfRay b r).1 m) = b.repr g * mk (r.prefixWord m) := by
    simp [boundarySeqOfRay]
  rw [hrepr] at h1
  have e := congrArg (·[k]?) ht
  rw [List.getElem?_append_left hpref_len, List.getElem?_eq_getElem hpref_len,
    ReducedRay.getElem_prefixWord, h1] at e
  exact (Option.some.inj e).symm

instance instContinuousConstSMulFreeGroupBoundary {F : Type u} [Group F] :
    ContinuousConstSMul F (FreeGroupBoundary F) where
  continuous_const_smul g := by
    classical
    by_cases h : ∃ n : ℕ, Nonempty (FreeGroupBasis (Fin n) F)
    · let b₀ := (Classical.choose_spec h).some
      have h_eq : (fun p : FreeGroupBoundary F ↦ g • p) =
          (boundaryHomeomorph b₀).symm ∘ (fun r ↦ b₀.repr g • r) ∘ (boundaryHomeomorph b₀) := by
        ext p; change g • p = (boundaryEquiv b₀).symm (b₀.repr g • boundaryEquiv b₀ p)
        rw [← boundaryEquiv_smul b₀ g p, (boundaryEquiv b₀).symm_apply_apply]
      rw [h_eq]
      exact (boundaryHomeomorph b₀).symm.continuous.comp
        ((continuous_const_smul (b₀.repr g)).comp (boundaryHomeomorph b₀).continuous)
    · have := isEmpty_freeGroupBoundary_of_not_exists h; exact continuous_of_discreteTopology

end FreeGroup
