module

public import PaperLib.LinearAlgebra.RootSystem.RestrictedRoot.Primitivity

/-!
# Global Coroot Lattice Minimality for `Θ̄^∨`

This module specializes part `(4b)` of `thm:restricted-root-primitivity-minimality` from
`PaperLib.LinearAlgebra.RootSystem.RestrictedRoot.Basic` directly to the restricted root
system `(P.restrictedRootPairing hnorm, b.restrictedSimpleBase hnorm hsplit)` and the highest
restricted coroot `Θ̄^∨ = P.restrictedCoroot σ b.highestRoot`:

* `RootPairing.Base.sub_restrictedCoroot_highestRoot_mem_posRootCone`: every nonzero
  `bInd`-dominant element `p` of `(P.restrictedRootPairing hnorm).corootSpan ℤ` satisfies
  `p - Θ̄^∨ ∈ posRootCone (Q_unm.flip) (b_unm.flip)`.
* `RootPairing.Base.eq_restrictedCoroot_highestRoot_iff_minimal_dominant`: `Θ̄^∨` is the unique
  minimal nonzero `bInd`-dominant element of `(P.restrictedRootPairing hnorm).corootSpan ℤ`.
-/

public section

open Function Module Set Submodule
open scoped IsDomain

noncomputable section

namespace RootPairing

namespace Base

section RestrictedMinimality

variable {ι K M N : Type*} [Field K] [CharZero K] [Finite ι] [Nonempty ι]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {P : RootPairing ι K M N} [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
  [P.IsIrreducible] (b : P.Base)

omit [Nonempty ι] [P.IsRootSystem] [P.IsIrreducible] in
private lemma restricted_unmultipliable_base_rel {σ : P.Aut} (hnorm : P.IsNormalInvolution σ)
    (hsplit : b.IsSplitInvolution σ) :
    let PR := P.restrictedRootPairing hnorm
    let bInd := b.restrictedSimpleBase hnorm hsplit
    let bUnm := b.unmultipliableSimpleBase hnorm hsplit
    ∀ u ∈ bUnm.support, ∃ s ∈ bInd.support,
      PR.root u.1 = PR.root s.1 ∨ PR.root u.1 = (2 : K) • PR.root s.1 := by
  intro PR bInd bUnm u hu
  obtain ⟨v, rfl⟩ :=
    (b.mem_support_unmultipliableSimpleBase hnorm hsplit u).mp hu
  refine ⟨v.1, v.2, ?_⟩
  have hrt := b.unmultipliableSimpleMap_root hnorm hsplit v
  rw [PR.unmultipliablePairing_root] at hrt
  split_ifs at hrt
  · exact Or.inr hrt
  · exact Or.inl hrt

/-- **Global minimality of `Θ̄^∨` in the restricted coroot lattice
(`thm:restricted-root-primitivity-minimality` (4b))**: every nonzero element `p` of
`(P.restrictedRootPairing hnorm).corootSpan ℤ` pairing nonnegatively with `b.restrictedSimpleBase`
satisfies `p - Θ̄^∨ ∈ posRootCone Qunm.flip bUnm.flip`. -/
theorem sub_restrictedCoroot_highestRoot_mem_posRootCone {σ : P.Aut}
    (hnorm : P.IsNormalInvolution σ) (hsplit : b.IsSplitInvolution σ)
    (hne : (b.splitSimpleSet σ).Nonempty)
    {p : P.antiFixedCoweightSubmodule σ}
    (hp_mem : p ∈ (P.restrictedRootPairing hnorm).corootSpan ℤ) (hp_ne : p ≠ 0)
    (hp_dom : ∀ s ∈ (b.restrictedSimpleBase hnorm hsplit).support,
      ∃ n : ℕ, P.toLinearMap s.1.1 p.1 = (n : K)) :
    let PR := P.restrictedRootPairing hnorm
    let bUnm := b.unmultipliableSimpleBase hnorm hsplit
    let Θv : P.restrictedRootSet σ :=
      ⟨P.restrictedRoot σ b.highestRoot,
        mem_restrictedRootSet_iff.mpr
          ⟨b.highestRoot, b.highestRoot_mem_nonFixedRoots hsplit hne, rfl⟩⟩
    let := b.isIrreducible_unmultipliable_restrictedRootPairing hnorm hsplit hne
    p - PR.coroot Θv ∈ TauCeti.posRootCone PR.unmultipliablePairing.flip bUnm.flip := by
  let PR := P.restrictedRootPairing hnorm
  let bInd := b.restrictedSimpleBase hnorm hsplit
  have hΘ_nf := b.highestRoot_mem_nonFixedRoots hsplit hne
  let Θv : P.restrictedRootSet σ :=
    ⟨P.restrictedRoot σ b.highestRoot,
      mem_restrictedRootSet_iff.mpr ⟨b.highestRoot, hΘ_nf, rfl⟩⟩
  have hΘ_unm : PR.IsUnmultipliableRoot Θv :=
    b.isUnmultipliableRoot_restrictedRoot_highestRoot hnorm hsplit hne
  have : Nonempty PR.unmultipliableRoots := ⟨⟨Θv, PR.mem_unmultipliableRoots.mpr hΘ_unm⟩⟩
  have : Nonempty (P.restrictedRootSet σ) := ⟨Θv⟩
  let := b.isIrreducible_unmultipliable_restrictedRootPairing hnorm hsplit hne
  let bUnm := b.unmultipliableSimpleBase hnorm hsplit
  have hΘ_eq_unm : bUnm.highestRoot.1 = Θv :=
    Subtype.ext (b.highestRoot_unmultipliableSimpleBase_eq hnorm hsplit hne)
  have hdom' : ∀ s ∈ bInd.support, ∃ n : ℕ, PR.toLinearMap (PR.root s.1) p = (n : K) := by
    intro s hs
    obtain ⟨n, hn⟩ := hp_dom s hs
    exact ⟨n, by
      rw [P.restrictedRootPairing_toLinearMap_apply hnorm, P.coe_restrictedRootPairing_root hnorm]
      exact hn⟩
  simpa only [hΘ_eq_unm] using
    RootPairing.sub_coroot_highestRoot_unmultipliable_mem_posRootCone PR bInd bUnm
      (b.restricted_unmultipliable_base_rel hnorm hsplit) hp_mem hp_ne hdom'

/-- **Uniqueness characterization of `Θ̄^∨`
(`thm:restricted-root-primitivity-minimality` (4b))**:
`PR.coroot Θ̄` is the unique minimal nonzero `b.restrictedSimpleBase`-dominant element of
`(P.restrictedRootPairing hnorm).corootSpan ℤ`. -/
theorem eq_restrictedCoroot_highestRoot_iff_minimal_dominant {σ : P.Aut}
    (hnorm : P.IsNormalInvolution σ) (hsplit : b.IsSplitInvolution σ)
    (hne : (b.splitSimpleSet σ).Nonempty)
    (p : P.antiFixedCoweightSubmodule σ) :
    let PR := P.restrictedRootPairing hnorm
    let bInd := b.restrictedSimpleBase hnorm hsplit
    let bUnm := b.unmultipliableSimpleBase hnorm hsplit
    let Θv : P.restrictedRootSet σ :=
      ⟨P.restrictedRoot σ b.highestRoot,
        mem_restrictedRootSet_iff.mpr
          ⟨b.highestRoot, b.highestRoot_mem_nonFixedRoots hsplit hne, rfl⟩⟩
    let := b.isIrreducible_unmultipliable_restrictedRootPairing hnorm hsplit hne
    p = PR.coroot Θv ↔
      p ∈ PR.corootSpan ℤ ∧ p ≠ 0 ∧
      (∀ s ∈ bInd.support, ∃ n : ℕ, P.toLinearMap s.1.1 p.1 = (n : K)) ∧
      ∀ q ∈ PR.corootSpan ℤ, q ≠ 0 →
        (∀ s ∈ bInd.support, ∃ n : ℕ, P.toLinearMap s.1.1 q.1 = (n : K)) →
        q - p ∈ TauCeti.posRootCone PR.unmultipliablePairing.flip bUnm.flip := by
  let PR := P.restrictedRootPairing hnorm
  let bInd := b.restrictedSimpleBase hnorm hsplit
  have hΘ_nf := b.highestRoot_mem_nonFixedRoots hsplit hne
  let Θv : P.restrictedRootSet σ :=
    ⟨P.restrictedRoot σ b.highestRoot,
      mem_restrictedRootSet_iff.mpr ⟨b.highestRoot, hΘ_nf, rfl⟩⟩
  have hΘ_unm : PR.IsUnmultipliableRoot Θv :=
    b.isUnmultipliableRoot_restrictedRoot_highestRoot hnorm hsplit hne
  have : Nonempty PR.unmultipliableRoots := ⟨⟨Θv, PR.mem_unmultipliableRoots.mpr hΘ_unm⟩⟩
  have : Nonempty (P.restrictedRootSet σ) := ⟨Θv⟩
  let := b.isIrreducible_unmultipliable_restrictedRootPairing hnorm hsplit hne
  let bUnm := b.unmultipliableSimpleBase hnorm hsplit
  have hΘ_eq_unm : bUnm.highestRoot.1 = Θv :=
    Subtype.ext (b.highestRoot_unmultipliableSimpleBase_eq hnorm hsplit hne)
  have hpair_eq : ∀ q : P.antiFixedCoweightSubmodule σ, ∀ s : PR.indivisibleRoots,
      PR.toLinearMap (PR.root s.1) q = P.toLinearMap s.1.1 q.1 := fun q s ↦ by
    rw [P.restrictedRootPairing_toLinearMap_apply hnorm, P.coe_restrictedRootPairing_root hnorm]
  simpa only [hΘ_eq_unm, hpair_eq] using
    RootPairing.eq_coroot_highestRoot_unmultipliable_iff_minimal_dominant PR bInd bUnm
      (b.restricted_unmultipliable_base_rel hnorm hsplit) p

end RestrictedMinimality

end Base

end RootPairing
