/-
Copyright (c) 2026 PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Subgroup.TopologicalClosure
public import Mathlib.Data.ZMod.Defs

import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Instances.Int

/-!
# Eventually Faithful Homomorphism Sequences and Baire Residuality

This module develops the theory of eventually faithful sequences of group homomorphisms and their
Baire-category residuality bridges:

1. **Eventually faithful sequences (`MonoidHom`)**: definition of `MonoidHom.IsEventuallyFaithful`,
   kernel and `Filter.atTop` characterizations, invariance under injective pre- and
   post-composition, group isomorphisms, conjugation, and index shifts, and non-vacuity /
   sharpness benchmarks including the modular projection tower
   `ℤ → ZMod (n + 1)` whose individual terms fail to be injective while the sequence is eventually
   faithful.
2. **Baire-category residuality (`MonoidHom`)**: for any countable group `G`, `T1Space` group `H`,
   and pointwise-continuous family `F : Ω → (G →* H)`, density of `{ω : F ω g ≠ 1}` for all
   `g ≠ 1` implies comeagreness (`∈ residual Ω`) of the injective locus
   `{ω : Function.Injective (F ω)}`, hence density and nonemptiness on nonempty Baire spaces `Ω`,
   with direct bridges from tail-dense sequences `u : ℕ → Ω` and non-discrete cyclic closures
   `↥(Subgroup.zpowers γ).topologicalClosure`.

## Main declarations

- `MonoidHom.IsEventuallyFaithful`, `MonoidHom.isEventuallyFaithful_def`,
  `MonoidHom.isEventuallyFaithful_iff_notMem_ker`,
  `MonoidHom.isEventuallyFaithful_iff_eventually_atTop`,
  `MonoidHom.IsEventuallyFaithful.comp_injective`,
  `MonoidHom.IsEventuallyFaithful.postcomp_injective`,
  `MonoidHom.IsEventuallyFaithful.comp_mulEquiv`,
  `MonoidHom.isEventuallyFaithful_comp_mulEquiv_iff`,
  `MonoidHom.IsEventuallyFaithful.conj`, `MonoidHom.IsEventuallyFaithful.of_shift`,
  `MonoidHom.isEventuallyFaithful_shift_iff`,
  `MonoidHom.IsEventuallyFaithful.const_of_injective`, `MonoidHom.isEventuallyFaithful_const_id`,
  `MonoidHom.intModHom`, `MonoidHom.intModHom_def`, `MonoidHom.toAdd_intModHom_ofAdd`,
  `MonoidHom.not_injective_intModHom`, `MonoidHom.zmodBlockEmbed`, `MonoidHom.intModPermHom`,
  `MonoidHom.intModPermHom_def`, `MonoidHom.isEventuallyFaithful_intModPermHom`,
  `MonoidHom.not_isEventuallyFaithful_const_one`,
  `MonoidHom.not_isEventuallyFaithful_const_one_multiplicative_int`.
- `MonoidHom.isOpen_setOf_apply_ne_one`, `MonoidHom.mem_residual_setOf_injective`,
  `MonoidHom.dense_setOf_injective`, `MonoidHom.exists_injective_of_dense_ne_one`,
  `MonoidHom.dense_setOf_apply_ne_one_of_isEventuallyFaithful`,
  `MonoidHom.mem_residual_setOf_injective_of_isEventuallyFaithful`,
  `MonoidHom.dense_setOf_injective_of_isEventuallyFaithful`,
  `MonoidHom.exists_injective_of_isEventuallyFaithful`,
  `MonoidHom.mem_residual_setOf_injective_topologicalClosure_zpowers`,
  `MonoidHom.dense_setOf_injective_topologicalClosure_zpowers`,
  `MonoidHom.exists_injective_topologicalClosure_zpowers`.
-/

public section

open Filter Topology

namespace MonoidHom

section EventuallyFaithful

/-- A sequence of group homomorphisms `f : ℕ → (G →* H)` is **eventually faithful** if for every
nontrivial element `g ≠ 1` in `G`, there is a threshold `n₀ : ℕ` such that `f n g ≠ 1` for all
`n₀ ≤ n`. -/
def IsEventuallyFaithful {G H : Type*} [Group G] [Group H] (f : ℕ → (G →* H)) : Prop :=
  ∀ g : G, g ≠ 1 → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → f n g ≠ 1

variable {G H K : Type*} [Group G] [Group H] [Group K]

/-- Definitional unfolding of `MonoidHom.IsEventuallyFaithful`. -/
theorem isEventuallyFaithful_def (f : ℕ → (G →* H)) :
    IsEventuallyFaithful f ↔ ∀ g : G, g ≠ 1 → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → f n g ≠ 1 :=
  Iff.rfl

/-- Kernel characterization of `MonoidHom.IsEventuallyFaithful`: every nontrivial element `g ≠ 1`
eventually lies outside `(f n).ker`. -/
theorem isEventuallyFaithful_iff_notMem_ker {f : ℕ → (G →* H)} :
    IsEventuallyFaithful f ↔ ∀ g : G, g ≠ 1 → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → g ∉ (f n).ker := by
  simp_rw [isEventuallyFaithful_def, mem_ker]

/-- Filter formulation of `MonoidHom.IsEventuallyFaithful` along `Filter.atTop`. -/
theorem isEventuallyFaithful_iff_eventually_atTop {f : ℕ → (G →* H)} :
    IsEventuallyFaithful f ↔ ∀ g : G, g ≠ 1 → ∀ᶠ n in Filter.atTop, f n g ≠ 1 := by
  simp_rw [isEventuallyFaithful_def, Filter.eventually_atTop]

/-- Pre-composing an eventually faithful sequence `f : ℕ → (H →* K)` with an injective group
homomorphism `φ : G →* H` yields an eventually faithful sequence on `G`. -/
theorem IsEventuallyFaithful.comp_injective {f : ℕ → (H →* K)}
    (hf : IsEventuallyFaithful f) {φ : G →* H} (hφ : Function.Injective φ) :
    IsEventuallyFaithful fun n ↦ (f n).comp φ := by
  rw [isEventuallyFaithful_def] at hf ⊢
  intro g hg
  have hφg : φ g ≠ 1 := fun h1 ↦ hg (hφ (h1.trans (map_one φ).symm))
  exact hf (φ g) hφg

/-- Post-composing an eventually faithful sequence `f : ℕ → (G →* H)` pointwise with injective
homomorphisms `ψ n : H →* K` yields an eventually faithful sequence into `K`. -/
theorem IsEventuallyFaithful.postcomp_injective {f : ℕ → (G →* H)}
    (hf : IsEventuallyFaithful f) {ψ : ℕ → (H →* K)}
    (hψ : ∀ n : ℕ, Function.Injective (ψ n)) :
    IsEventuallyFaithful fun n ↦ (ψ n).comp (f n) := by
  rw [isEventuallyFaithful_def] at hf ⊢
  intro g hg
  obtain ⟨n₀, hn₀⟩ := hf g hg
  refine ⟨n₀, fun n hn hEq ↦ hn₀ n hn ?_⟩
  exact hψ n (hEq.trans (map_one (ψ n)).symm)

/-- Pre-composing an eventually faithful sequence with a group isomorphism `e : G ≃* H` preserves
eventual faithfulness. -/
theorem IsEventuallyFaithful.comp_mulEquiv {f : ℕ → (H →* K)}
    (hf : IsEventuallyFaithful f) (e : G ≃* H) :
    IsEventuallyFaithful fun n ↦ (f n).comp e.toMonoidHom :=
  hf.comp_injective e.injective

/-- Eventual faithfulness is invariant under pre-composition with a group isomorphism
`e : G ≃* H`. -/
theorem isEventuallyFaithful_comp_mulEquiv_iff {f : ℕ → (H →* K)} (e : G ≃* H) :
    IsEventuallyFaithful (fun n ↦ (f n).comp e.toMonoidHom) ↔ IsEventuallyFaithful f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_mulEquiv e⟩
  convert h.comp_mulEquiv e.symm with n
  ext x
  simp

/-- Conjugating an eventually faithful sequence `f n` pointwise by elements `u n : H` preserves
eventual faithfulness. -/
theorem IsEventuallyFaithful.conj {f : ℕ → (G →* H)}
    (hf : IsEventuallyFaithful f) (u : ℕ → H) :
    IsEventuallyFaithful fun n ↦ (MulAut.conj (u n)).toMonoidHom.comp (f n) :=
  hf.postcomp_injective fun n ↦ (MulAut.conj (u n)).injective

/-- Shifting the index of an eventually faithful sequence by `k : ℕ` preserves eventual
faithfulness. -/
theorem IsEventuallyFaithful.of_shift {f : ℕ → (G →* H)}
    (hf : IsEventuallyFaithful f) (k : ℕ) :
    IsEventuallyFaithful fun n ↦ f (n + k) := by
  rw [isEventuallyFaithful_def] at hf ⊢
  intro g hg
  obtain ⟨n₀, hn₀⟩ := hf g hg
  exact ⟨n₀, fun n hn ↦ hn₀ (n + k) (by omega)⟩

/-- Shifting a sequence `f` by `k : ℕ` is eventually faithful if and only if `f` is eventually
faithful. -/
theorem isEventuallyFaithful_shift_iff {f : ℕ → (G →* H)} (k : ℕ) :
    IsEventuallyFaithful (fun n ↦ f (n + k)) ↔ IsEventuallyFaithful f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.of_shift k⟩
  rw [isEventuallyFaithful_def] at h ⊢
  intro g hg
  obtain ⟨n₀, hn₀⟩ := h g hg
  refine ⟨n₀ + k, fun m hm ↦ ?_⟩
  have hsub : m - k + k = m := Nat.sub_add_cancel (by omega)
  rw [← hsub]
  exact hn₀ (m - k) (by omega)

/-- Any constant sequence of an injective homomorphism is eventually faithful. -/
theorem IsEventuallyFaithful.const_of_injective {φ : G →* H} (hφ : Function.Injective φ) :
    IsEventuallyFaithful fun _ : ℕ ↦ φ := by
  rw [isEventuallyFaithful_def]
  intro g hg
  refine ⟨0, fun _ _ h1 ↦ hg ?_⟩
  exact hφ (h1.trans (map_one φ).symm)

variable (G) in
/-- The constant sequence of identity homomorphisms `MonoidHom.id G` is eventually faithful. -/
@[simp]
theorem isEventuallyFaithful_const_id :
    IsEventuallyFaithful fun _ : ℕ ↦ MonoidHom.id G :=
  IsEventuallyFaithful.const_of_injective Function.injective_id

/-- The canonical modular reduction homomorphism
`Multiplicative ℤ →* Multiplicative (ZMod (n + 1))` transported from
`Int.castAddHom (ZMod (n + 1))`. -/
def intModHom (n : ℕ) : Multiplicative ℤ →* Multiplicative (ZMod (n + 1)) :=
  AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod (n + 1)))

/-- Definitional formula for `MonoidHom.intModHom`. -/
theorem intModHom_def (n : ℕ) :
    intModHom n = AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod (n + 1))) := by
  rfl

/-- Evaluating `MonoidHom.intModHom n` on `Multiplicative.ofAdd z` reduces `z` modulo `n + 1`. -/
@[simp, grind =]
theorem toAdd_intModHom_ofAdd (n : ℕ) (z : ℤ) :
    Multiplicative.toAdd (intModHom n (Multiplicative.ofAdd z)) = (z : ZMod (n + 1)) := by
  rfl

/-- No individual modular reduction `MonoidHom.intModHom n` is injective on `Multiplicative ℤ`. -/
theorem not_injective_intModHom (n : ℕ) :
    ¬ Function.Injective (intModHom n) := by
  intro hinj
  let g : Multiplicative ℤ := Multiplicative.ofAdd ((n + 1 : ℕ) : ℤ)
  have hg1 : intModHom n g = 1 := by
    apply Multiplicative.toAdd.injective
    change (((n + 1 : ℕ) : ℤ) : ZMod (n + 1)) = 0
    norm_cast
    exact ZMod.natCast_self (n + 1)
  have hEq : g = 1 := hinj (hg1.trans (map_one (intModHom n)).symm)
  have hz : ((n + 1 : ℕ) : ℤ) = 0 := Multiplicative.ofAdd.injective hEq
  omega

/-- Block-translation embedding of `Multiplicative (ZMod (n + 1))` into the fixed ambient
symmetric group `Equiv.Perm (Σ m : ℕ, ZMod (m + 1))`, acting by left addition on block `n` and
trivially on all other blocks. -/
def zmodBlockEmbed (n : ℕ) :
    Multiplicative (ZMod (n + 1)) →* Equiv.Perm (Σ m : ℕ, ZMod (m + 1)) where
  toFun x := Equiv.sigmaCongrRight fun m ↦
    if h : m = n then Equiv.addLeft (h ▸ Multiplicative.toAdd x) else Equiv.refl _
  map_one' := by
    ext ⟨m, k⟩
    · rfl
    · change HEq ((if h : m = n then Equiv.addLeft (h ▸ (0 : ZMod (n + 1)))
        else Equiv.refl _) k) k
      by_cases h : m = n
      · subst h
        simp
      · simp [h]
  map_mul' x y := by
    ext ⟨m, k⟩
    · rfl
    · change HEq ((if h : m = n then Equiv.addLeft (h ▸ Multiplicative.toAdd (x * y))
        else Equiv.refl _) k)
        ((if h : m = n then Equiv.addLeft (h ▸ Multiplicative.toAdd x) else Equiv.refl _)
          ((if h : m = n then Equiv.addLeft (h ▸ Multiplicative.toAdd y) else Equiv.refl _) k))
      by_cases h : m = n
      · subst h
        simp
      · simp [h]

private lemma injective_zmodBlockEmbed (n : ℕ) : Function.Injective (zmodBlockEmbed n) := by
  intro x y hxy
  have h := DFunLike.congr_fun hxy ⟨n, 0⟩
  have hsnd : (Equiv.addLeft (Multiplicative.toAdd x)) 0 =
      (Equiv.addLeft (Multiplicative.toAdd y)) 0 := by
    simpa [zmodBlockEmbed] using h
  change Multiplicative.toAdd x + 0 = Multiplicative.toAdd y + 0 at hsnd
  rw [add_zero, add_zero] at hsnd
  exact Multiplicative.toAdd.injective hsnd

/-- Fixed-codomain modular truncation sequence
`Multiplicative ℤ →* Equiv.Perm (Σ m : ℕ, ZMod (m + 1))` acting by translation mod `n + 1` on
block `n` and trivially off block `n`. -/
def intModPermHom (n : ℕ) : Multiplicative ℤ →* Equiv.Perm (Σ m : ℕ, ZMod (m + 1)) :=
  (zmodBlockEmbed n).comp (intModHom n)

/-- Definitional formula for `MonoidHom.intModPermHom`. -/
theorem intModPermHom_def (n : ℕ) :
    intModPermHom n = (zmodBlockEmbed n).comp (intModHom n) := by
  rfl

/-- Every individual homomorphism `MonoidHom.intModPermHom n` has nontrivial kernel (is not
injective), yet the sequence `MonoidHom.intModPermHom` is eventually faithful. -/
theorem isEventuallyFaithful_intModPermHom :
    (∀ n : ℕ, ¬ Function.Injective (intModPermHom n)) ∧
      IsEventuallyFaithful intModPermHom := by
  refine ⟨fun n hinj ↦ not_injective_intModHom n ?_, ?_⟩
  · intro x y hxy
    exact hinj (congrArg (zmodBlockEmbed n) hxy)
  · rw [isEventuallyFaithful_def]
    intro g hg
    let z : ℤ := Multiplicative.toAdd g
    have hz : z ≠ 0 := fun h0 ↦ hg (Multiplicative.toAdd.injective h0)
    refine ⟨z.natAbs, fun n hn h1 ↦ ?_⟩
    have hmod1 : intModHom n g = 1 :=
      injective_zmodBlockEmbed n (h1.trans (map_one (zmodBlockEmbed n)).symm)
    have hcast0 : (z : ZMod (n + 1)) = 0 := by
      have h0 : Multiplicative.toAdd (intModHom n (Multiplicative.ofAdd z)) = 0 :=
        congrArg Multiplicative.toAdd hmod1
      rwa [toAdd_intModHom_ofAdd] at h0
    have hdvd : ((n + 1 : ℕ) : ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd z (n + 1)).mp hcast0
    have hdvd_nat : n + 1 ∣ z.natAbs := by
      have hdvd' := Int.natAbs_dvd_natAbs.mpr hdvd
      rwa [Int.natAbs_natCast] at hdvd'
    have hle : n + 1 ≤ z.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hz) hdvd_nat
    omega

/-- For any nontrivial group `G`, the constant trivial homomorphism sequence `fun _ ↦ 1` is not
eventually faithful. -/
theorem not_isEventuallyFaithful_const_one [Nontrivial G] :
    ¬ IsEventuallyFaithful fun _ : ℕ ↦ (1 : G →* H) := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  intro hf
  obtain ⟨n₀, hn₀⟩ := (isEventuallyFaithful_def _).mp hf g hg
  exact hn₀ n₀ le_rfl rfl

/-- Explicit negative benchmark: the constant trivial sequence on `Multiplicative ℤ` is not
eventually faithful. -/
theorem not_isEventuallyFaithful_const_one_multiplicative_int :
    ¬ IsEventuallyFaithful fun _ : ℕ ↦ (1 : Multiplicative ℤ →* Multiplicative ℤ) :=
  not_isEventuallyFaithful_const_one

end EventuallyFaithful

section BaireResiduality

section PointwiseOpen

variable {Ω G H : Type*} [TopologicalSpace Ω] [Group G] [Group H] [TopologicalSpace H] [T1Space H]

/-- If evaluation `ω ↦ F ω g` is continuous for every nontrivial `g ≠ 1` and `H` is `T1Space`, then
the non-kernel locus `{ω : Ω | F ω g ≠ 1}` is open for every `g ≠ 1`. -/
theorem isOpen_setOf_apply_ne_one {F : Ω → (G →* H)}
    (hcont : ∀ g : G, g ≠ 1 → Continuous fun ω ↦ F ω g) {g : G} (hg : g ≠ 1) :
    IsOpen {ω : Ω | F ω g ≠ 1} :=
  isClosed_singleton.isOpen_compl.preimage (hcont g hg)

end PointwiseOpen

section ResidualInjective

variable {Ω G H : Type*} [TopologicalSpace Ω] [Group G] [Countable G]
  [Group H] [TopologicalSpace H] [T1Space H]

/-- **Baire-category residuality of faithful homomorphisms**: for a countable group `G`, a
`T1Space` group `H`, and a family `F : Ω → (G →* H)` that is pointwise continuous and dense off the
kernel for each nontrivial `g ≠ 1`, the set of parameters `ω : Ω` for which `F ω` is injective is
residual (comeagre) in `Ω`. -/
theorem mem_residual_setOf_injective {F : Ω → (G →* H)}
    (hcont : ∀ g : G, g ≠ 1 → Continuous fun ω ↦ F ω g)
    (hdense : ∀ g : G, g ≠ 1 → Dense {ω : Ω | F ω g ≠ 1}) :
    {ω : Ω | Function.Injective (F ω)} ∈ residual Ω := by
  have heq : {ω : Ω | Function.Injective (F ω)} =
      ⋂ x : {g : G // g ≠ 1}, {ω : Ω | F ω x.1 ≠ 1} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall, injective_iff_map_eq_one']
    constructor
    · intro hinj g hg h1
      exact hg ((hinj g).mp h1)
    · intro hne g
      refine ⟨fun h1 ↦ by_contra fun hg ↦ hne g hg h1, ?_⟩
      rintro rfl
      exact map_one (F ω)
  rw [heq, countable_iInter_mem]
  intro x
  exact residual_of_dense_open (isOpen_setOf_apply_ne_one hcont x.2) (hdense x.1 x.2)

/-- On a `BaireSpace Ω`, pointwise continuity and pointwise non-kernel density for every `g ≠ 1`
imply that `{ω : Ω | Function.Injective (F ω)}` is dense in `Ω`. -/
theorem dense_setOf_injective [BaireSpace Ω] {F : Ω → (G →* H)}
    (hcont : ∀ g : G, g ≠ 1 → Continuous fun ω ↦ F ω g)
    (hdense : ∀ g : G, g ≠ 1 → Dense {ω : Ω | F ω g ≠ 1}) :
    Dense {ω : Ω | Function.Injective (F ω)} :=
  dense_of_mem_residual (mem_residual_setOf_injective hcont hdense)

/-- On a nonempty `BaireSpace Ω`, pointwise continuity and pointwise non-kernel density for every
`g ≠ 1` guarantee the existence of `ω : Ω` such that `F ω : G →* H` is injective. -/
theorem exists_injective_of_dense_ne_one [BaireSpace Ω] [Nonempty Ω] {F : Ω → (G →* H)}
    (hcont : ∀ g : G, g ≠ 1 → Continuous fun ω ↦ F ω g)
    (hdense : ∀ g : G, g ≠ 1 → Dense {ω : Ω | F ω g ≠ 1}) :
    ∃ ω : Ω, Function.Injective (F ω) :=
  (dense_setOf_injective hcont hdense).nonempty

end ResidualInjective

section EventuallyFaithfulBridge

variable {Ω G H : Type*} [TopologicalSpace Ω] [Group G] [Group H]

/-- If every tail `(fun n : ℕ ↦ u n) '' Set.Ici n₀` of `u : ℕ → Ω` is dense in `Ω` and
`fun n ↦ F (u n)` is eventually faithful, then `{ω : Ω | F ω g ≠ 1}` is dense in `Ω` for every
`g ≠ 1`. -/
theorem dense_setOf_apply_ne_one_of_isEventuallyFaithful {F : Ω → (G →* H)} {u : ℕ → Ω}
    (hu : ∀ n₀ : ℕ, Dense ((fun n : ℕ ↦ u n) '' Set.Ici n₀))
    (hfaith : IsEventuallyFaithful fun n ↦ F (u n)) {g : G} (hg : g ≠ 1) :
    Dense {ω : Ω | F ω g ≠ 1} := by
  obtain ⟨n₀, hn₀⟩ := (isEventuallyFaithful_def _).mp hfaith g hg
  refine (hu n₀).mono ?_
  rintro _ ⟨n, hn, rfl⟩
  exact hn₀ n hn

variable [Countable G] [TopologicalSpace H] [T1Space H]

/-- **Bridge from `MonoidHom.IsEventuallyFaithful` to Baire residuality**: if `u : ℕ → Ω` has
dense tails `(fun n : ℕ ↦ u n) '' Set.Ici n₀` for all `n₀ : ℕ`, `fun n ↦ F (u n)` is eventually
faithful, and `ω ↦ F ω g` is continuous for each `g ≠ 1`, then `{ω : Ω | Function.Injective (F ω)}`
is residual in `Ω`. -/
theorem mem_residual_setOf_injective_of_isEventuallyFaithful {F : Ω → (G →* H)} {u : ℕ → Ω}
    (hcont : ∀ g : G, g ≠ 1 → Continuous fun ω ↦ F ω g)
    (hu : ∀ n₀ : ℕ, Dense ((fun n : ℕ ↦ u n) '' Set.Ici n₀))
    (hfaith : IsEventuallyFaithful fun n ↦ F (u n)) :
    {ω : Ω | Function.Injective (F ω)} ∈ residual Ω :=
  mem_residual_setOf_injective hcont fun _ hg ↦
    dense_setOf_apply_ne_one_of_isEventuallyFaithful hu hfaith hg

/-- Under `[BaireSpace Ω]`, a tail-dense sequence `u : ℕ → Ω` along which `F ∘ u` is eventually
faithful yields density of `{ω : Ω | Function.Injective (F ω)}` in `Ω`. -/
theorem dense_setOf_injective_of_isEventuallyFaithful [BaireSpace Ω] {F : Ω → (G →* H)} {u : ℕ → Ω}
    (hcont : ∀ g : G, g ≠ 1 → Continuous fun ω ↦ F ω g)
    (hu : ∀ n₀ : ℕ, Dense ((fun n : ℕ ↦ u n) '' Set.Ici n₀))
    (hfaith : IsEventuallyFaithful fun n ↦ F (u n)) :
    Dense {ω : Ω | Function.Injective (F ω)} :=
  dense_of_mem_residual (mem_residual_setOf_injective_of_isEventuallyFaithful hcont hu hfaith)

/-- Under `[BaireSpace Ω] [Nonempty Ω]`, a tail-dense sequence `u : ℕ → Ω` along which `F ∘ u` is
eventually faithful guarantees the existence of `ω : Ω` with `F ω` injective. -/
theorem exists_injective_of_isEventuallyFaithful [BaireSpace Ω] [Nonempty Ω]
    {F : Ω → (G →* H)} {u : ℕ → Ω}
    (hcont : ∀ g : G, g ≠ 1 → Continuous fun ω ↦ F ω g)
    (hu : ∀ n₀ : ℕ, Dense ((fun n : ℕ ↦ u n) '' Set.Ici n₀))
    (hfaith : IsEventuallyFaithful fun n ↦ F (u n)) :
    ∃ ω : Ω, Function.Injective (F ω) :=
  (dense_setOf_injective_of_isEventuallyFaithful hcont hu hfaith).nonempty

end EventuallyFaithfulBridge

section CyclicClosureBridge

variable {K G H : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T1Space K]
  [Group G] [Countable G] [Group H] [TopologicalSpace H] [T1Space H]

/-- Combining non-discrete cyclic tail power density with eventual faithfulness: if
`Subgroup.zpowers γ` is non-discrete in a `T1Space` topological group `K`, `F` is a family of
homomorphisms indexed by `(Subgroup.zpowers γ).topologicalClosure` that is pointwise continuous at
every `g ≠ 1`, and `n ↦ F (Subgroup.powTopologicalClosureZpowers γ n)` is eventually faithful, then
`{ω | Function.Injective (F ω)}` is residual in `(Subgroup.zpowers γ).topologicalClosure`. -/
theorem mem_residual_setOf_injective_topologicalClosure_zpowers {γ : K}
    (hγ : ¬ DiscreteTopology ↥(Subgroup.zpowers γ))
    {F : ↥(Subgroup.zpowers γ).topologicalClosure → (G →* H)}
    (hcont : ∀ g : G, g ≠ 1 → Continuous fun ω ↦ F ω g)
    (hfaith : IsEventuallyFaithful fun n ↦ F (Subgroup.powTopologicalClosureZpowers γ n)) :
    {ω : ↥(Subgroup.zpowers γ).topologicalClosure | Function.Injective (F ω)} ∈
      residual ↥(Subgroup.zpowers γ).topologicalClosure :=
  mem_residual_setOf_injective_of_isEventuallyFaithful hcont
    (Subgroup.dense_image_powTopologicalClosureZpowers_Ici hγ) hfaith

/-- When `(Subgroup.zpowers γ).topologicalClosure` is a Baire space,
`{ω | Function.Injective (F ω)}` is dense in `(Subgroup.zpowers γ).topologicalClosure`. -/
theorem dense_setOf_injective_topologicalClosure_zpowers {γ : K}
    [BaireSpace ↥(Subgroup.zpowers γ).topologicalClosure]
    (hγ : ¬ DiscreteTopology ↥(Subgroup.zpowers γ))
    {F : ↥(Subgroup.zpowers γ).topologicalClosure → (G →* H)}
    (hcont : ∀ g : G, g ≠ 1 → Continuous fun ω ↦ F ω g)
    (hfaith : IsEventuallyFaithful fun n ↦ F (Subgroup.powTopologicalClosureZpowers γ n)) :
    Dense {ω : ↥(Subgroup.zpowers γ).topologicalClosure | Function.Injective (F ω)} :=
  dense_of_mem_residual (mem_residual_setOf_injective_topologicalClosure_zpowers hγ hcont hfaith)

/-- When `(Subgroup.zpowers γ).topologicalClosure` is a Baire space, there exists an element
`ω : ↥(Subgroup.zpowers γ).topologicalClosure` such that `F ω` is injective (note that
`↥(Subgroup.zpowers γ).topologicalClosure` is automatically nonempty as a subgroup). -/
theorem exists_injective_topologicalClosure_zpowers {γ : K}
    [BaireSpace ↥(Subgroup.zpowers γ).topologicalClosure]
    (hγ : ¬ DiscreteTopology ↥(Subgroup.zpowers γ))
    {F : ↥(Subgroup.zpowers γ).topologicalClosure → (G →* H)}
    (hcont : ∀ g : G, g ≠ 1 → Continuous fun ω ↦ F ω g)
    (hfaith : IsEventuallyFaithful fun n ↦ F (Subgroup.powTopologicalClosureZpowers γ n)) :
    ∃ ω : ↥(Subgroup.zpowers γ).topologicalClosure, Function.Injective (F ω) :=
  exists_injective_of_isEventuallyFaithful hcont
    (Subgroup.dense_image_powTopologicalClosureZpowers_Ici hγ) hfaith

end CyclicClosureBridge

end BaireResiduality

end MonoidHom
