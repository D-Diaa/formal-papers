/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Hyperbolic.AnosovShadowing
public import PaperLib.Dynamics.HyperbolicMarkovCoding.AxiomADiffeo

/-!
# Open-Domain Hyperbolic Invariant Sets, Partial-Homeomorphism Iterates, and Local Maximality

This module introduces integer iterates `Dynamics.partialHomeomorphZPow` and iterated forward
domains `Dynamics.partialHomeomorphDomain` for a `PartialHomeomorph X X`, defines compact
uniformly hyperbolic invariant sets `Dynamics.IsOpenHyperbolicSetWith` and
`Dynamics.IsOpenHyperbolicSet` for $C^1$ local diffeomorphisms on Banach-modelled Riemannian
manifolds, bridges global uniformly hyperbolic sets (`Dynamics.IsUniformlyHyperbolicSet*` from
`PaperLib.Dynamics.HyperbolicMarkovCoding.AxiomADiffeo`) and Anosov diffeomorphisms to
open-domain hyperbolic sets, and defines local maximality (`Dynamics.IsLocallyMaximalIn` and
`Dynamics.IsLocallyMaximalSet`).

## Main declarations

* `Dynamics.partialHomeomorphZPow`, `Dynamics.partialHomeomorphZPow_zero`,
  `Dynamics.partialHomeomorphZPow_natCast`, `Dynamics.partialHomeomorphZPow_neg_natCast`,
  `Dynamics.partialHomeomorphZPow_toPartialHomeomorph`: integer iterates of a
  `PartialHomeomorph X X` and compatibility with `Homeomorph` integer powers.
* `Dynamics.partialHomeomorphDomain`, `Dynamics.isOpen_partialHomeomorphDomain`,
  `Dynamics.iterate_mem_partialHomeomorphDomain`,
  `Dynamics.symm_iterate_iterate_of_mem_partialHomeomorphDomain`,
  `Dynamics.partialHomeomorphZPow_mem_of_invariant`, `Dynamics.eq_partialHomeomorphZPow_of_step`:
  $n$-step forward domain $\bigcap_{j=0}^n f^{-j}(\mathrm{dom}(f) \cap \mathrm{ran}(f))$ and
  orbit-invariance lemmas.
* `Dynamics.IsOpenHyperbolicSetWith`, `Dynamics.IsOpenHyperbolicSet`,
  `Dynamics.IsUniformlyHyperbolicSetWith.isOpenHyperbolicSetWith`,
  `Dynamics.IsUniformlyHyperbolicSet.isOpenHyperbolicSet`,
  `Dynamics.IsAnosovDiffeoWith.isUniformlyHyperbolicSetWith`,
  `Dynamics.IsAnosovDiffeo.isUniformlyHyperbolicSet`,
  `Dynamics.not_isOpenHyperbolicSetWith_toPartialHomeomorph_refl`,
  `Dynamics.not_isOpenHyperbolicSet_toPartialHomeomorph_refl`: open-domain compact hyperbolic sets,
  bridges from `AxiomADiffeo` and `AnosovDiffeo`, and identity-map sharpness.
* `Dynamics.IsLocallyMaximalIn`, `Dynamics.IsLocallyMaximalSet`,
  `Dynamics.isLocallyMaximalIn_toPartialHomeomorph_iff`, `Dynamics.isLocallyMaximalSet_univ`:
  local maximality predicates for open-domain and global homeomorphism dynamics.
-/

public section

open Bundle Filter Manifold Set Topology
open scoped Bundle ContDiff ENNReal Manifold NNReal Topology

namespace Dynamics

section ImageIterates

/-- Any point in an `f`-invariant set `Λ` (`f '' Λ = Λ`) remains in `Λ` under all natural
iterates `f^[n]`. -/
theorem iterate_mem_of_image_eq {X : Type*} {f : X → X} {Λ : Set X} (hΛ_inv : f '' Λ = Λ)
    {x : X} (hx : x ∈ Λ) : ∀ n : ℕ, f^[n] x ∈ Λ
  | 0 => hx
  | n + 1 => by
      rw [Function.iterate_succ_apply', ← hΛ_inv]
      exact mem_image_of_mem f (iterate_mem_of_image_eq hΛ_inv hx n)

end ImageIterates

section PartialHomeomorphIterates

variable {X : Type*} [TopologicalSpace X]

/-- Integer iterate `partialHomeomorphZPow f k x` of a partial homeomorphism
`f : PartialHomeomorph X X`, applying `f^[k.toNat]` for `0 ≤ k` and `f.symm^[(-k).toNat]` for
`k < 0`. -/
def partialHomeomorphZPow (f : PartialHomeomorph X X) (k : ℤ) (x : X) : X :=
  if 0 ≤ k then f^[k.toNat] x else f.symm^[(-k).toNat] x

/-- Definitional unfolding of `Dynamics.partialHomeomorphZPow`. -/
lemma partialHomeomorphZPow_def (f : PartialHomeomorph X X) :
    partialHomeomorphZPow f = fun k x ↦
      if 0 ≤ k then f^[k.toNat] x else f.symm^[(-k).toNat] x := by rfl

/-- Zero iterate of `Dynamics.partialHomeomorphZPow`. -/
@[simp, grind =] lemma partialHomeomorphZPow_zero (f : PartialHomeomorph X X) (x : X) :
    partialHomeomorphZPow f 0 x = x := by
  change (if (0 : ℤ) ≤ 0 then f^[(0 : ℤ).toNat] x else f.symm^[(-(0 : ℤ)).toNat] x) = x; simp

/-- Nonnegative integer iterate of `Dynamics.partialHomeomorphZPow`. -/
@[simp, grind =] lemma partialHomeomorphZPow_natCast (f : PartialHomeomorph X X) (n : ℕ) (x : X) :
    partialHomeomorphZPow f (n : ℤ) x = f^[n] x := by
  change (if 0 ≤ (n : ℤ) then f^[(n : ℤ).toNat] x else f.symm^[(-(n : ℤ)).toNat] x) = f^[n] x; simp

/-- Nonpositive integer iterate of `Dynamics.partialHomeomorphZPow`. -/
@[simp, grind =] lemma partialHomeomorphZPow_neg_natCast (f : PartialHomeomorph X X) (n : ℕ)
    (x : X) : partialHomeomorphZPow f (-(n : ℤ)) x = f.symm^[n] x := by
  rcases n with _ | m
  · simp
  · change (if 0 ≤ -((m + 1 : ℕ) : ℤ) then f^[(-((m + 1 : ℕ) : ℤ)).toNat] x
      else f.symm^[(- -((m + 1 : ℕ) : ℤ)).toNat] x) = f.symm^[m + 1] x
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), neg_neg, Int.toNat_natCast]

/-- Compatibility of `Dynamics.partialHomeomorphZPow` on `Homeomorph.toPartialHomeomorph` with the
homeomorphism group power `(f ^ k) x`. -/
@[simp, grind =] lemma partialHomeomorphZPow_toPartialHomeomorph (f : X ≃ₜ X) (k : ℤ) (x : X) :
    partialHomeomorphZPow f.toPartialHomeomorph k x = (f ^ k) x := by
  by_cases hk : 0 ≤ k
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rw [partialHomeomorphZPow_natCast, homeomorph_zpow_natCast_eq_iterate]; rfl
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, k = -(n : ℤ) := ⟨(-k).toNat, by omega⟩
    rw [hn, partialHomeomorphZPow_neg_natCast, ← homeomorph_symm_zpow_apply,
      homeomorph_zpow_natCast_eq_iterate]; rfl

/-- Nested $n$-step domain `⋂_{j=0}^n f^{-j}(f.source ∩ f.target)` for `f : PartialHomeomorph X X`,
defined recursively by `f.source ∩ f.target` at `0` and `(f.source ∩ f.target) ∩ f ⁻¹' (...)` at
`n + 1`. -/
def partialHomeomorphDomain (f : PartialHomeomorph X X) : ℕ → Set X
  | 0 => f.source ∩ f.target
  | n + 1 => (f.source ∩ f.target) ∩ f ⁻¹' partialHomeomorphDomain f n

/-- Definitional unfolding of `Dynamics.partialHomeomorphDomain`. -/
lemma partialHomeomorphDomain_def (f : PartialHomeomorph X X) :
    partialHomeomorphDomain f = fun
      | 0 => f.source ∩ f.target
      | n + 1 => (f.source ∩ f.target) ∩ f ⁻¹' partialHomeomorphDomain f n := by
  funext n; cases n <;> rfl

@[simp] lemma partialHomeomorphDomain_zero (f : PartialHomeomorph X X) :
    partialHomeomorphDomain f 0 = f.source ∩ f.target := by rfl

@[simp] lemma partialHomeomorphDomain_succ (f : PartialHomeomorph X X) (n : ℕ) :
    partialHomeomorphDomain f (n + 1) =
      (f.source ∩ f.target) ∩ f ⁻¹' partialHomeomorphDomain f n := by rfl

/-- Every $n$-step domain `partialHomeomorphDomain f n` is contained in `f.source ∩ f.target`. -/
lemma partialHomeomorphDomain_subset_inter {f : PartialHomeomorph X X} {n : ℕ} :
    partialHomeomorphDomain f n ⊆ f.source ∩ f.target := by
  cases n <;> simp

/-- If `f.source` and `f.target` are open, every $n$-step domain `partialHomeomorphDomain f n` is
open. -/
theorem isOpen_partialHomeomorphDomain (f : PartialHomeomorph X X) (hs : IsOpen f.source)
    (ht : IsOpen f.target) : ∀ n : ℕ, IsOpen (partialHomeomorphDomain f n)
  | 0 => hs.inter ht
  | n + 1 => (f.continuousOn.mono inter_subset_left).isOpen_inter_preimage (hs.inter ht)
      (isOpen_partialHomeomorphDomain f hs ht n)

/-- The $n$-step domains `partialHomeomorphDomain f n` form an antitone sequence in `n`. -/
lemma partialHomeomorphDomain_antitone (f : PartialHomeomorph X X) :
    ∀ n : ℕ, partialHomeomorphDomain f (n + 1) ⊆ partialHomeomorphDomain f n
  | 0 => inter_subset_left
  | n + 1 => fun _ hx ↦ ⟨hx.1, partialHomeomorphDomain_antitone f n hx.2⟩

/-- If `x ∈ partialHomeomorphDomain f n` and `j ≤ n`, then
`f^[j] x ∈ partialHomeomorphDomain f (n - j)`. -/
lemma iterate_mem_partialHomeomorphDomain {f : PartialHomeomorph X X} :
    ∀ {n j : ℕ} {x : X}, x ∈ partialHomeomorphDomain f n → j ≤ n →
      f^[j] x ∈ partialHomeomorphDomain f (n - j)
  | 0, j, _, hx, hj => by have hj0 := Nat.eq_zero_of_le_zero hj; subst hj0; simpa using hx
  | _ + 1, 0, _, hx, _ => by simpa using hx
  | _ + 1, _ + 1, _, hx, hj => by
      rw [Nat.succ_sub_succ_eq_sub, Function.iterate_succ_apply]
      exact iterate_mem_partialHomeomorphDomain hx.2 (Nat.le_of_succ_le_succ hj)

/-- If `x ∈ partialHomeomorphDomain f n` and `j ≤ n`, then `f^[j] x ∈ f.source ∩ f.target`. -/
lemma iterate_mem_source_target_of_mem_partialHomeomorphDomain {f : PartialHomeomorph X X}
    {n j : ℕ} {x : X} (hx : x ∈ partialHomeomorphDomain f n) (hj : j ≤ n) :
    f^[j] x ∈ f.source ∩ f.target :=
  partialHomeomorphDomain_subset_inter (iterate_mem_partialHomeomorphDomain hx hj)

/-- If `x ∈ partialHomeomorphDomain f n`, then `f^[n] x ∈ partialHomeomorphDomain f.symm n`. -/
lemma iterate_mem_partialHomeomorphDomain_symm {f : PartialHomeomorph X X} :
    ∀ {n : ℕ} {x : X}, x ∈ partialHomeomorphDomain f n → f^[n] x ∈ partialHomeomorphDomain f.symm n
  | 0, _, hx => hx.symm
  | n + 1, x, hx => by
      refine ⟨(iterate_mem_source_target_of_mem_partialHomeomorphDomain hx le_rfl).symm, ?_⟩
      change f.symm (f^[n + 1] x) ∈ partialHomeomorphDomain f.symm n
      rw [Function.iterate_succ_apply',
        f.left_inv (iterate_mem_source_target_of_mem_partialHomeomorphDomain hx (Nat.le_succ n)).1]
      exact iterate_mem_partialHomeomorphDomain_symm (partialHomeomorphDomain_antitone f n hx)

/-- On `partialHomeomorphDomain f n`, `f.symm^[n]` is a left inverse to `f^[n]`. -/
theorem symm_iterate_iterate_of_mem_partialHomeomorphDomain {f : PartialHomeomorph X X} :
    ∀ {n : ℕ} {x : X}, x ∈ partialHomeomorphDomain f n → f.symm^[n] (f^[n] x) = x
  | 0, _, _ => rfl
  | n + 1, x, hx => by
      rw [Function.iterate_succ_apply f n x, Function.iterate_succ_apply' f.symm n,
        symm_iterate_iterate_of_mem_partialHomeomorphDomain hx.2, f.left_inv hx.1.1]

/-- Any `f`-invariant subset `Λ ⊆ f.source` with `f '' Λ = Λ` satisfies `Λ ⊆ f.target`. -/
lemma subset_target_of_image_eq {f : PartialHomeomorph X X} {Λ : Set X}
    (hΛ_src : Λ ⊆ f.source) (hΛ_inv : f '' Λ = Λ) : Λ ⊆ f.target := fun _ hy ↦ by
  rw [← hΛ_inv] at hy; obtain ⟨x, hx, rfl⟩ := hy; exact f.map_source (hΛ_src hx)

/-- Any `f`-invariant subset `Λ ⊆ f.source` with `f '' Λ = Λ` satisfies `f.symm '' Λ = Λ`. -/
lemma symm_image_eq_of_image_eq {f : PartialHomeomorph X X} {Λ : Set X}
    (hΛ_src : Λ ⊆ f.source) (hΛ_inv : f '' Λ = Λ) : f.symm '' Λ = Λ :=
  Subset.antisymm
    (by rintro _ ⟨y, hy, rfl⟩; rw [← hΛ_inv] at hy; obtain ⟨x, hx, rfl⟩ := hy
        rwa [f.left_inv (hΛ_src hx)])
    (fun x hx ↦ ⟨f x, hΛ_inv ▸ mem_image_of_mem f hx, f.left_inv (hΛ_src hx)⟩)

/-- Any `f`-invariant subset `Λ ⊆ f.source` with `f '' Λ = Λ` lies in `partialHomeomorphDomain f n`
for every `n : ℕ`. -/
lemma subset_partialHomeomorphDomain_of_invariant {f : PartialHomeomorph X X} {Λ : Set X}
    (hΛ_src : Λ ⊆ f.source) (hΛ_inv : f '' Λ = Λ) :
    ∀ n : ℕ, Λ ⊆ partialHomeomorphDomain f n
  | 0 => subset_inter hΛ_src (subset_target_of_image_eq hΛ_src hΛ_inv)
  | n + 1 => fun _ hx ↦ ⟨⟨hΛ_src hx, subset_target_of_image_eq hΛ_src hΛ_inv hx⟩,
      subset_partialHomeomorphDomain_of_invariant hΛ_src hΛ_inv n
        (hΛ_inv ▸ mem_image_of_mem f hx)⟩

/-- Every point of an `f`-invariant subset `Λ ⊆ f.source` stays in `Λ` under all integer
iterates `partialHomeomorphZPow f k`. -/
theorem partialHomeomorphZPow_mem_of_invariant {f : PartialHomeomorph X X} {Λ : Set X}
    (hΛ_src : Λ ⊆ f.source) (hΛ_inv : f '' Λ = Λ) {x : X} (hx : x ∈ Λ) (k : ℤ) :
    partialHomeomorphZPow f k x ∈ Λ := by
  by_cases hk : 0 ≤ k
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rw [partialHomeomorphZPow_natCast]; exact iterate_mem_of_image_eq hΛ_inv hx n
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, k = -(n : ℤ) := ⟨(-k).toNat, by omega⟩
    rw [hn, partialHomeomorphZPow_neg_natCast]
    exact iterate_mem_of_image_eq (symm_image_eq_of_image_eq hΛ_src hΛ_inv) hx n

/-- One-step shift law `f (partialHomeomorphZPow f m x) = partialHomeomorphZPow f (m + 1) x` on an
`f`-invariant subset `Λ ⊆ f.source`. -/
theorem apply_partialHomeomorphZPow_of_invariant {f : PartialHomeomorph X X} {Λ : Set X}
    (hΛ_src : Λ ⊆ f.source) (hΛ_inv : f '' Λ = Λ) {x : X} (hx : x ∈ Λ) (m : ℤ) :
    f (partialHomeomorphZPow f m x) = partialHomeomorphZPow f (m + 1) x := by
  by_cases hm : 0 ≤ m
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [partialHomeomorphZPow_natCast, ← Nat.cast_one, ← Nat.cast_add,
      partialHomeomorphZPow_natCast, Function.iterate_succ_apply']
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, m = -((n + 1 : ℕ) : ℤ) := ⟨(-1 - m).toNat, by omega⟩
    rw [hn, partialHomeomorphZPow_neg_natCast, show (-((n + 1 : ℕ) : ℤ)) + 1 = -(n : ℤ) by omega,
      partialHomeomorphZPow_neg_natCast, Function.iterate_succ_apply',
      f.right_inv (subset_target_of_image_eq hΛ_src hΛ_inv
        (iterate_mem_of_image_eq (symm_image_eq_of_image_eq hΛ_src hΛ_inv) hx n))]

/-- Any bi-infinite sequence `orb : ℤ → X` satisfying `orb k ∈ f.source` and
`orb (k + 1) = f (orb k)` for all `k : ℤ` is given by `partialHomeomorphZPow f k (orb 0)`. -/
theorem eq_partialHomeomorphZPow_of_step {f : PartialHomeomorph X X} {orb : ℤ → X}
    (hsrc : ∀ k : ℤ, orb k ∈ f.source) (hstep : ∀ k : ℤ, orb (k + 1) = f (orb k)) (k : ℤ) :
    orb k = partialHomeomorphZPow f k (orb 0) := by
  have hpos : ∀ n : ℕ, orb (n : ℤ) = f^[n] (orb 0) := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.cast_add, Nat.cast_one, hstep, ih, Function.iterate_succ_apply']
  have hneg : ∀ n : ℕ, orb (-(n : ℤ)) = f.symm^[n] (orb 0) := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hs := hstep (-((n + 1 : ℕ) : ℤ))
      rw [show (-((n + 1 : ℕ) : ℤ)) + 1 = -(n : ℤ) by omega] at hs
      have hinv := f.left_inv (hsrc (-((n + 1 : ℕ) : ℤ)))
      rw [← hs, ih] at hinv; rw [Function.iterate_succ_apply', hinv]
  by_cases hk : 0 ≤ k
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk; rw [partialHomeomorphZPow_natCast, hpos]
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, k = -(n : ℤ) := ⟨(-k).toNat, by omega⟩
    rw [hn, partialHomeomorphZPow_neg_natCast, hneg]

end PartialHomeomorphIterates

section HyperbolicSetDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Explicit-constant compact hyperbolic invariant set predicate for an open-domain $C^1$ local
diffeomorphism `f : PartialHomeomorph M M` on a Riemannian manifold `(M, I)`. -/
def IsOpenHyperbolicSetWith (f : PartialHomeomorph M M) (Λ : Set M) (C lam : ℝ) : Prop :=
  IsOpen f.source ∧ IsOpen f.target ∧ IsCompact Λ ∧ Λ ⊆ f.source ∧ f '' Λ = Λ ∧
    1 ≤ C ∧ 0 < lam ∧ lam < 1 ∧ ContMDiffOn I I 1 f f.source ∧ ContMDiffOn I I 1 f.symm f.target ∧
    ∃ P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x,
      (∀ x ∈ Λ, (P x).comp (P x) = P x) ∧
      (∀ x ∈ Λ, (mfderiv I I f x).comp (P x) = (P (f x)).comp (mfderiv I I f x)) ∧
      ContinuousOn (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E) x (P x)) Λ ∧
      (∀ x ∈ Λ, ∀ (n : ℕ) (v : TangentSpace I x),
        ‖mfderiv I I (f^[n]) x (P x v)‖ ≤ C * lam ^ n * ‖P x v‖) ∧
      (∀ x ∈ Λ, ∀ (n : ℕ) (v : TangentSpace I x),
        ‖mfderiv I I (f.symm^[n]) x (v - P x v)‖ ≤ C * lam ^ n * ‖v - P x v‖)

/-- Definitional unfolding of `Dynamics.IsOpenHyperbolicSetWith`. -/
lemma isOpenHyperbolicSetWith_def (f : PartialHomeomorph M M) (Λ : Set M) (C lam : ℝ) :
    IsOpenHyperbolicSetWith I f Λ C lam =
      (IsOpen f.source ∧ IsOpen f.target ∧ IsCompact Λ ∧ Λ ⊆ f.source ∧ f '' Λ = Λ ∧
        1 ≤ C ∧ 0 < lam ∧ lam < 1 ∧
        ContMDiffOn I I 1 f f.source ∧ ContMDiffOn I I 1 f.symm f.target ∧
        ∃ P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x,
          (∀ x ∈ Λ, (P x).comp (P x) = P x) ∧
          (∀ x ∈ Λ, (mfderiv I I f x).comp (P x) = (P (f x)).comp (mfderiv I I f x)) ∧
          ContinuousOn (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E) x (P x)) Λ ∧
          (∀ x ∈ Λ, ∀ (n : ℕ) (v : TangentSpace I x),
            ‖mfderiv I I (f^[n]) x (P x v)‖ ≤ C * lam ^ n * ‖P x v‖) ∧
          (∀ x ∈ Λ, ∀ (n : ℕ) (v : TangentSpace I x),
            ‖mfderiv I I (f.symm^[n]) x (v - P x v)‖ ≤ C * lam ^ n * ‖v - P x v‖)) := by rfl

/-- Existential compact hyperbolic invariant set predicate for `f : PartialHomeomorph M M`. -/
def IsOpenHyperbolicSet (f : PartialHomeomorph M M) (Λ : Set M) : Prop :=
  ∃ C lam, IsOpenHyperbolicSetWith I f Λ C lam

/-- Definitional unfolding of `Dynamics.IsOpenHyperbolicSet`. -/
lemma isOpenHyperbolicSet_def (f : PartialHomeomorph M M) (Λ : Set M) :
    IsOpenHyperbolicSet I f Λ = ∃ C lam, IsOpenHyperbolicSetWith I f Λ C lam := by rfl

variable {I}

/-- Characterization of `Dynamics.IsOpenHyperbolicSetWith`. -/
@[simp, grind =] lemma isOpenHyperbolicSetWith_iff {f : PartialHomeomorph M M} {Λ : Set M}
    {C lam : ℝ} : IsOpenHyperbolicSetWith I f Λ C lam ↔
      IsOpen f.source ∧ IsOpen f.target ∧ IsCompact Λ ∧ Λ ⊆ f.source ∧ f '' Λ = Λ ∧
        1 ≤ C ∧ 0 < lam ∧ lam < 1 ∧
        ContMDiffOn I I 1 f f.source ∧ ContMDiffOn I I 1 f.symm f.target ∧
        ∃ P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x,
          (∀ x ∈ Λ, (P x).comp (P x) = P x) ∧
          (∀ x ∈ Λ, (mfderiv I I f x).comp (P x) = (P (f x)).comp (mfderiv I I f x)) ∧
          ContinuousOn (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E) x (P x)) Λ ∧
          (∀ x ∈ Λ, ∀ (n : ℕ) (v : TangentSpace I x),
            ‖mfderiv I I (f^[n]) x (P x v)‖ ≤ C * lam ^ n * ‖P x v‖) ∧
          (∀ x ∈ Λ, ∀ (n : ℕ) (v : TangentSpace I x),
            ‖mfderiv I I (f.symm^[n]) x (v - P x v)‖ ≤ C * lam ^ n * ‖v - P x v‖) := by rfl

/-- Characterization of `Dynamics.IsOpenHyperbolicSet`. -/
@[simp, grind =] lemma isOpenHyperbolicSet_iff {f : PartialHomeomorph M M} {Λ : Set M} :
    IsOpenHyperbolicSet I f Λ ↔ ∃ C lam, IsOpenHyperbolicSetWith I f Λ C lam := by rfl

/-- Any `IsOpenHyperbolicSetWith` witness yields `Dynamics.IsOpenHyperbolicSet`. -/
lemma IsOpenHyperbolicSetWith.isOpenHyperbolicSet {f : PartialHomeomorph M M} {Λ : Set M}
    {C lam : ℝ} (h : IsOpenHyperbolicSetWith I f Λ C lam) : IsOpenHyperbolicSet I f Λ :=
  ⟨C, lam, h⟩

/-- Every global uniformly hyperbolic compact invariant set
(`Dynamics.IsUniformlyHyperbolicSetWith`) is an open-domain compact hyperbolic invariant set of
`f.toPartialHomeomorph` with the same constants `(C, lam)`. -/
theorem IsUniformlyHyperbolicSetWith.isOpenHyperbolicSetWith {f : M ≃ₜ M} {Λ : Set M}
    {C lam : ℝ} (h : IsUniformlyHyperbolicSetWith I f Λ C lam) :
    IsOpenHyperbolicSetWith I f.toPartialHomeomorph Λ C lam := by
  obtain ⟨hΛc, hΛinv, hC, hlam0, hlam1, hf, hfs, P, hPidem, hPinv, hPcont, hfwd, hbwd⟩ :=
    (isUniformlyHyperbolicSetWith_iff I).mp h
  exact isOpenHyperbolicSetWith_iff.mpr ⟨isOpen_univ, isOpen_univ, hΛc, subset_univ Λ, hΛinv,
    hC, hlam0, hlam1, hf.contMDiffOn, hfs.contMDiffOn, P, hPidem, hPinv, hPcont, hfwd, hbwd⟩

/-- Existential form of `Dynamics.IsUniformlyHyperbolicSetWith.isOpenHyperbolicSetWith`. -/
theorem IsUniformlyHyperbolicSet.isOpenHyperbolicSet {f : M ≃ₜ M} {Λ : Set M}
    (h : IsUniformlyHyperbolicSet I f Λ) :
    IsOpenHyperbolicSet I f.toPartialHomeomorph Λ := by
  obtain ⟨C, lam, hC⟩ := (isUniformlyHyperbolicSet_iff I).mp h
  exact ⟨C, lam, hC.isOpenHyperbolicSetWith⟩

/-- Every compact $f$-invariant subset of an Anosov diffeomorphism is a uniformly hyperbolic
compact invariant set (`Dynamics.IsUniformlyHyperbolicSetWith`) with the same constants
`(C, lam)`. -/
theorem IsAnosovDiffeoWith.isUniformlyHyperbolicSetWith {f : M ≃ₜ M} {C lam : ℝ}
    (h : IsAnosovDiffeoWith I f C lam) {Λ : Set M} (hΛ_comp : IsCompact Λ)
    (hΛ_inv : f '' Λ = Λ) : IsUniformlyHyperbolicSetWith I f Λ C lam := by
  rcases h with ⟨hC, hlam0, hlam1, hf, hfs, P, hPidem, hPinv, hPcont, hfwd, hbwd⟩
  exact (isUniformlyHyperbolicSetWith_iff I).mpr ⟨hΛ_comp, hΛ_inv, hC, hlam0, hlam1, hf, hfs,
    P, fun x _ ↦ hPidem x, fun x _ ↦ hPinv x, hPcont.continuousOn,
    fun x _ ↦ hfwd x, fun x _ ↦ hbwd x⟩

/-- Existential form of `Dynamics.IsAnosovDiffeoWith.isUniformlyHyperbolicSetWith`. -/
theorem IsAnosovDiffeo.isUniformlyHyperbolicSet {f : M ≃ₜ M} (h : IsAnosovDiffeo I f)
    {Λ : Set M} (hΛ_comp : IsCompact Λ) (hΛ_inv : f '' Λ = Λ) :
    IsUniformlyHyperbolicSet I f Λ := by
  rcases h with ⟨C, lam, hC⟩; exact ⟨C, lam, hC.isUniformlyHyperbolicSetWith hΛ_comp hΛ_inv⟩

/-- Sharpness: on a manifold with nontrivial model space `E`,
`(Homeomorph.refl M).toPartialHomeomorph` has no nonempty `IsOpenHyperbolicSetWith` subset. -/
theorem not_isOpenHyperbolicSetWith_toPartialHomeomorph_refl [Nontrivial E] {Λ : Set M}
    (hΛ : Λ.Nonempty) (C lam : ℝ) :
    ¬ IsOpenHyperbolicSetWith I (Homeomorph.refl M).toPartialHomeomorph Λ C lam := by
  intro h
  obtain ⟨-, -, hΛc, -, hΛinv, hC, hlam0, hlam1, -, -, P, hPidem, hPinv, hPcont, hfwd, hbwd⟩ :=
    isOpenHyperbolicSetWith_iff.mp h
  exact not_isUniformlyHyperbolicSetWith_refl (I := I) hΛ C lam
    ((isUniformlyHyperbolicSetWith_iff I).mpr ⟨hΛc, hΛinv, hC, hlam0, hlam1,
      contMDiff_id, contMDiff_id, P, hPidem, hPinv, hPcont, hfwd, hbwd⟩)

/-- Sharpness: `(Homeomorph.refl M).toPartialHomeomorph` has no nonempty open-domain hyperbolic
set when `E` is nontrivial. -/
theorem not_isOpenHyperbolicSet_toPartialHomeomorph_refl [Nontrivial E] {Λ : Set M}
    (hΛ : Λ.Nonempty) :
    ¬ IsOpenHyperbolicSet I (Homeomorph.refl M).toPartialHomeomorph Λ := by
  rintro ⟨C, lam, h⟩
  exact not_isOpenHyperbolicSetWith_toPartialHomeomorph_refl hΛ C lam h

end HyperbolicSetDefs

section LocalMaximality

variable {X : Type*} [PseudoMetricSpace X]

/-- A subset `Λ : Set X` is locally maximal in `f.source` for `f : PartialHomeomorph X X` if there
exists an isolating radius `η > 0` such that every point `z : X` whose integer iterates remain in
`f.source` and within distance `η` of `Λ` belongs to `Λ`. -/
def IsLocallyMaximalIn (f : PartialHomeomorph X X) (Λ : Set X) : Prop :=
  ∃ η > 0, ∀ z : X,
    (∀ n : ℤ, partialHomeomorphZPow f n z ∈ f.source ∧
      ∃ p ∈ Λ, dist (partialHomeomorphZPow f n z) p < η) → z ∈ Λ

/-- Definitional unfolding of `Dynamics.IsLocallyMaximalIn`. -/
lemma isLocallyMaximalIn_def (f : PartialHomeomorph X X) (Λ : Set X) :
    IsLocallyMaximalIn f Λ = (∃ η > 0, ∀ z : X,
      (∀ n : ℤ, partialHomeomorphZPow f n z ∈ f.source ∧
        ∃ p ∈ Λ, dist (partialHomeomorphZPow f n z) p < η) → z ∈ Λ) := by rfl

/-- Characterization of `Dynamics.IsLocallyMaximalIn`. -/
@[simp, grind =] lemma isLocallyMaximalIn_iff {f : PartialHomeomorph X X} {Λ : Set X} :
    IsLocallyMaximalIn f Λ ↔ ∃ η > 0, ∀ z : X,
      (∀ n : ℤ, partialHomeomorphZPow f n z ∈ f.source ∧
        ∃ p ∈ Λ, dist (partialHomeomorphZPow f n z) p < η) → z ∈ Λ := by rfl

/-- A subset `Λ : Set X` is locally maximal for a homeomorphism `f : X ≃ₜ X` if there exists an
isolating radius `η > 0` such that every point `z : X` whose bi-infinite orbit `(f ^ n) z` stays
within distance `η` of `Λ` belongs to `Λ`. -/
def IsLocallyMaximalSet (f : X ≃ₜ X) (Λ : Set X) : Prop :=
  ∃ η > 0, ∀ z : X, (∀ n : ℤ, ∃ p ∈ Λ, dist ((f ^ n) z) p < η) → z ∈ Λ

/-- Definitional unfolding of `Dynamics.IsLocallyMaximalSet`. -/
lemma isLocallyMaximalSet_def (f : X ≃ₜ X) (Λ : Set X) :
    IsLocallyMaximalSet f Λ =
      (∃ η > 0, ∀ z : X, (∀ n : ℤ, ∃ p ∈ Λ, dist ((f ^ n) z) p < η) → z ∈ Λ) := by rfl

/-- Characterization of `Dynamics.IsLocallyMaximalSet`. -/
@[simp, grind =] lemma isLocallyMaximalSet_iff {f : X ≃ₜ X} {Λ : Set X} :
    IsLocallyMaximalSet f Λ ↔
      ∃ η > 0, ∀ z : X, (∀ n : ℤ, ∃ p ∈ Λ, dist ((f ^ n) z) p < η) → z ∈ Λ := by rfl

/-- For a global homeomorphism `f : X ≃ₜ X`, `IsLocallyMaximalIn f.toPartialHomeomorph Λ` is
equivalent to `IsLocallyMaximalSet f Λ`. -/
@[grind =] theorem isLocallyMaximalIn_toPartialHomeomorph_iff (f : X ≃ₜ X) (Λ : Set X) :
    IsLocallyMaximalIn f.toPartialHomeomorph Λ ↔ IsLocallyMaximalSet f Λ := by
  simp [isLocallyMaximalIn_iff, isLocallyMaximalSet_iff, partialHomeomorphZPow_toPartialHomeomorph]

/-- The ambient space `Set.univ` is locally maximal for every homeomorphism `f : X ≃ₜ X`. -/
theorem isLocallyMaximalSet_univ (f : X ≃ₜ X) : IsLocallyMaximalSet f Set.univ :=
  isLocallyMaximalSet_iff.mpr ⟨1, zero_lt_one, fun _ _ ↦ mem_univ _⟩

end LocalMaximality

end Dynamics
