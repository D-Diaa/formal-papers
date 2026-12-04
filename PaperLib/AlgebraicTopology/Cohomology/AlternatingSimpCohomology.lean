module

public import PaperLib.AlgebraicTopology.Cohomology.AlexanderSpanier
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Data.Finset.Sort

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

/-!
# Alternating Simplicial Cohomology, Relative Long Exact Sequences, and Compactly Supported Cochains

This module develops alternating integral simplicial cohomology on subcomplexes of a vertex type
`V`, its relative long exact sequence for triples `(L, B, A)`, excision for subcomplex unions,
single-simplex and horn calculations, compactly supported alternating simplicial cohomology
`PaperLib.CompactSimpCohomology`, and the algebraic Five Lemma for abelian groups, all under
standard Lean axioms.

## Main declarations

- `PaperLib.IsSubcomplex`: nonempty downward-closed family of finite vertex sets.
- `PaperLib.RelSimpCochain`, `PaperLib.relSimpCoboundary`, `PaperLib.RelSimpCohomology`:
  relative alternating integral simplicial cochains and cohomology on a subcomplex pair `(L, L₀)`.
- `PaperLib.relSimpCohomologyRestrict`, `PaperLib.relSimpCohomologyIncl`,
  `PaperLib.relSimpTripleConnectingHom`, and triple exactness lemmas.
- `PaperLib.relSimpCohomologyRestrict_bijective_of_union`: simplicial excision for subcomplexes.
- `PaperLib.subsingleton_relSimpCohomology_simplex_horn`,
  `PaperLib.subsingleton_relSimpCohomology_simplex_boundary_zero`,
  `PaperLib.relSimpCohomology_point_zero_equiv`.
- `PaperLib.CompactSimpCochain`, `PaperLib.compactSimpCoboundary`,
  `PaperLib.CompactSimpCohomology`: finitely supported alternating simplicial cohomology.
- `PaperLib.five_lemma_bijective`: algebraic Five Lemma for additive group homomorphisms.
-/

public section

open Set Finset

namespace PaperLib

universe u v

/-! ### 1. Subcomplexes and Alternating Cochain Identities -/

section AlternatingBasics

/-- A subcomplex on vertex type `V` is a family of nonempty finite subsets closed under
nonempty subsets. -/
@[expose] def IsSubcomplex {V : Type u} (L : Set (Finset V)) : Prop :=
  (∀ σ ∈ L, σ.Nonempty) ∧ (∀ {σ τ : Finset V}, τ ∈ L → σ ⊆ τ → σ.Nonempty → σ ∈ L)

theorem IsSubcomplex.nonempty {V : Type u} {L : Set (Finset V)} (hL : IsSubcomplex L)
    {σ : Finset V} (hσ : σ ∈ L) : σ.Nonempty :=
  hL.1 σ hσ

theorem IsSubcomplex.subset_mem {V : Type u} {L : Set (Finset V)} (hL : IsSubcomplex L)
    {σ τ : Finset V} (hτ : τ ∈ L) (hστ : σ ⊆ τ) (hne : σ.Nonempty) : σ ∈ L :=
  hL.2 hτ hστ hne

theorem isSubcomplex_empty {V : Type u} : IsSubcomplex (∅ : Set (Finset V)) :=
  ⟨fun _ h ↦ h.elim, fun h _ _ ↦ h.elim⟩

theorem isSubcomplex_union {V : Type u} {L₁ L₂ : Set (Finset V)}
    (h₁ : IsSubcomplex L₁) (h₂ : IsSubcomplex L₂) : IsSubcomplex (L₁ ∪ L₂) :=
  ⟨fun σ h ↦ h.elim (h₁.1 σ) (h₂.1 σ),
   fun hτ hστ hne ↦ hτ.elim (fun h ↦ Or.inl (h₁.2 h hστ hne)) (fun h ↦ Or.inr (h₂.2 h hστ hne))⟩

theorem isSubcomplex_inter {V : Type u} {L₁ L₂ : Set (Finset V)}
    (h₁ : IsSubcomplex L₁) (h₂ : IsSubcomplex L₂) : IsSubcomplex (L₁ ∩ L₂) :=
  ⟨fun σ h ↦ h₁.1 σ h.1, fun hτ hστ hne ↦ ⟨h₁.2 hτ.1 hστ hne, h₂.2 hτ.2 hστ hne⟩⟩

/-- The combinatorial boundary of a subcomplex `L` inside an ambient subcomplex `K`: all faces
of `L` that are contained in some simplex of `K \ L`. -/
@[expose] def combBoundary {V : Type u} (K L : Set (Finset V)) : Set (Finset V) :=
  {σ ∈ L | ∃ τ ∈ K, τ ∉ L ∧ σ ⊆ τ}

theorem combBoundary_subset {V : Type u} (K L : Set (Finset V)) : combBoundary K L ⊆ L :=
  fun _ h ↦ h.1

theorem isSubcomplex_combBoundary {V : Type u} {K L : Set (Finset V)} (hL : IsSubcomplex L) :
    IsSubcomplex (combBoundary K L) :=
  ⟨fun σ h ↦ hL.1 σ h.1,
   fun ⟨hτL, ρ, hρK, hρnL, hτρ⟩ hστ hne ↦ ⟨hL.2 hτL hστ hne, ρ, hρK, hρnL, hστ.trans hτρ⟩⟩

/-- Closed simplex subcomplex `{τ | τ.Nonempty ∧ τ ⊆ σ}`. -/
@[expose] def simplexSubcomplex {V : Type u} (σ : Finset V) : Set (Finset V) :=
  {τ : Finset V | τ.Nonempty ∧ τ ⊆ σ}

theorem isSubcomplex_simplexSubcomplex {V : Type u} (σ : Finset V) :
    IsSubcomplex (simplexSubcomplex σ) :=
  ⟨fun _ h ↦ h.1, fun hτ hρτ hne ↦ ⟨hne, hρτ.trans hτ.2⟩⟩

/-- Boundary of a simplex `{τ | τ.Nonempty ∧ τ ⊂ σ}`. -/
@[expose] def simplexBoundarySubcomplex {V : Type u} (σ : Finset V) : Set (Finset V) :=
  {τ : Finset V | τ.Nonempty ∧ τ ⊂ σ}

/-- Membership characterization for `simplexBoundarySubcomplex`. -/
@[simp]
theorem mem_simplexBoundarySubcomplex_iff {V : Type u} {σ τ : Finset V} :
    τ ∈ simplexBoundarySubcomplex σ ↔ τ.Nonempty ∧ τ ⊂ σ := Iff.rfl

theorem simplexBoundarySubcomplex_subset {V : Type u} (σ : Finset V) :
    simplexBoundarySubcomplex σ ⊆ simplexSubcomplex σ :=
  fun _ h ↦ ⟨h.1, h.2.subset⟩

theorem isSubcomplex_simplexBoundarySubcomplex {V : Type u} (σ : Finset V) :
    IsSubcomplex (simplexBoundarySubcomplex σ) :=
  ⟨fun _ h ↦ h.1, fun hτ hρτ hne ↦ ⟨hne, lt_of_le_of_lt hρτ hτ.2⟩⟩

/-- Horn of a simplex `σ` opposite a vertex `v₀ ∈ σ`: all proper faces of `σ` except `σ \ {v₀}`. -/
@[expose] def simplexHornSubcomplex {V : Type u} [DecidableEq V] (σ : Finset V) (v₀ : V) :
    Set (Finset V) :=
  {τ : Finset V | τ.Nonempty ∧ τ ⊂ σ ∧ τ ≠ σ.erase v₀}

theorem simplexHornSubcomplex_subset_boundary {V : Type u} [DecidableEq V]
    (σ : Finset V) (v₀ : V) :
    simplexHornSubcomplex σ v₀ ⊆ simplexBoundarySubcomplex σ :=
  fun _ h ↦ ⟨h.1, h.2.1⟩

theorem isSubcomplex_simplexHornSubcomplex {V : Type u} [DecidableEq V]
    (σ : Finset V) (v₀ : V) :
    IsSubcomplex (simplexHornSubcomplex σ v₀) := by
  refine ⟨fun _ h ↦ h.1, fun {ρ τ} hτ hρτ hne ↦ ⟨hne, lt_of_le_of_lt hρτ hτ.2.1, fun heq ↦ ?_⟩⟩
  subst heq
  have hsub : σ.erase v₀ ⊆ τ := hρτ
  have hv₀ : v₀ ∈ τ := by
    by_contra hv₀
    have hτsub : τ ⊆ σ.erase v₀ := fun x hx ↦
      Finset.mem_erase.mpr ⟨fun h ↦ hv₀ (h ▸ hx), hτ.2.1.subset hx⟩
    exact hτ.2.2 (Finset.Subset.antisymm hτsub hsub)
  have hσsub : σ ⊆ τ := fun x hx ↦ by
    by_cases hxv : x = v₀
    · exact hxv ▸ hv₀
    · exact hsub (Finset.mem_erase.mpr ⟨hxv, hx⟩)
  exact hτ.2.1.not_ge hσsub

/-- Helper: `rawASCoboundary` preserves the alternating sign law for arbitrary permutations. -/
theorem rawASCoboundary_comp_perm {V : Type u} (k : ℕ) (f : (Fin (k + 1) → V) → ℤ)
    (halt : ∀ (s : Fin (k + 1) → V) (π : Equiv.Perm (Fin (k + 1))),
      f (s ∘ π) = (Equiv.Perm.sign π : ℤ) * f s)
    (s : Fin (k + 2) → V) (π : Equiv.Perm (Fin (k + 2))) :
    AlgebraicTopology.rawASCoboundary k f (s ∘ π) =
      (Equiv.Perm.sign π : ℤ) * AlgebraicTopology.rawASCoboundary k f s := by
  classical
  simp only [AlgebraicTopology.rawASCoboundary_def, Finset.mul_sum]
  rw [← Equiv.sum_comp π.symm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let p := Equiv.Perm.decomposeFin' (π * Equiv.Perm.decomposeFin'Symm (π.symm i) 1)
  have hp : π * Equiv.Perm.decomposeFin'Symm (π.symm i) 1 =
      Equiv.Perm.decomposeFin'Symm p.1 p.2 :=
    (Equiv.Perm.decomposeFin'.symm_apply_apply _).symm
  have hp1 : p.1 = i := by
    have h0 := congrArg (fun e : Equiv.Perm (Fin (k + 2)) ↦ e 0) hp
    simpa using h0.symm
  have hcomp : (s ∘ π) ∘ (π.symm i).succAbove = (s ∘ i.succAbove) ∘ p.2 := by
    funext j
    have hj := congrArg (fun e : Equiv.Perm (Fin (k + 2)) ↦ e j.succ) hp
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.decomposeFin'Symm_succ,
      Equiv.Perm.one_apply, hp1] at hj
    simp only [Function.comp_apply, hj]
  rw [hcomp, halt (s ∘ i.succAbove) p.2]
  have hsign : (Equiv.Perm.sign π : ℤ) * ((-1 : ℤ) ^ (π.symm i : ℕ)) =
      ((-1 : ℤ) ^ (i : ℕ)) * (Equiv.Perm.sign p.2 : ℤ) := by
    have h1 := congrArg (fun e : Equiv.Perm (Fin (k + 2)) ↦ (Equiv.Perm.sign e : ℤ)) hp
    simpa [map_mul, Units.val_mul, Equiv.Perm.sign_decomposeFin'Symm, hp1,
      Units.val_pow_eq_pow_val] using h1
  have hsq : ((-1 : ℤ) ^ (π.symm i : ℕ)) * ((-1 : ℤ) ^ (π.symm i : ℕ)) = 1 := by
    rw [← mul_pow]; norm_num
  have hcoeff : ((-1 : ℤ) ^ (π.symm i : ℕ)) * (Equiv.Perm.sign p.2 : ℤ) =
      (Equiv.Perm.sign π : ℤ) * ((-1 : ℤ) ^ (i : ℕ)) := by
    have hsq_i : ((-1 : ℤ) ^ (i : ℕ)) * ((-1 : ℤ) ^ (i : ℕ)) = 1 := by
      rw [← mul_pow]; norm_num
    have h1 : ((-1 : ℤ) ^ (i : ℕ)) * (((-1 : ℤ) ^ (i : ℕ)) * (Equiv.Perm.sign p.2 : ℤ)) =
        (Equiv.Perm.sign p.2 : ℤ) := by
      rw [← mul_assoc, hsq_i, one_mul]
    calc
      ((-1 : ℤ) ^ (π.symm i : ℕ)) * (Equiv.Perm.sign p.2 : ℤ)
          = ((-1 : ℤ) ^ (π.symm i : ℕ)) *
              (((-1 : ℤ) ^ (i : ℕ)) * (((-1 : ℤ) ^ (i : ℕ)) * (Equiv.Perm.sign p.2 : ℤ))) := by
            rw [h1]
      _ = ((-1 : ℤ) ^ (π.symm i : ℕ)) *
            (((-1 : ℤ) ^ (i : ℕ)) *
              ((Equiv.Perm.sign π : ℤ) * ((-1 : ℤ) ^ (π.symm i : ℕ)))) := by
            rw [← hsign]
      _ = (Equiv.Perm.sign π : ℤ) * ((-1 : ℤ) ^ (i : ℕ)) *
            (((-1 : ℤ) ^ (π.symm i : ℕ)) * ((-1 : ℤ) ^ (π.symm i : ℕ))) := by ring
      _ = (Equiv.Perm.sign π : ℤ) * ((-1 : ℤ) ^ (i : ℕ)) := by rw [hsq, mul_one]
  calc
    ((-1 : ℤ) ^ (π.symm i : ℕ)) * ((Equiv.Perm.sign p.2 : ℤ) * f (s ∘ i.succAbove))
        = (((-1 : ℤ) ^ (π.symm i : ℕ)) * (Equiv.Perm.sign p.2 : ℤ)) * f (s ∘ i.succAbove) := by
          ring
    _ = ((Equiv.Perm.sign π : ℤ) * ((-1 : ℤ) ^ (i : ℕ))) * f (s ∘ i.succAbove) := by
          rw [hcoeff]
    _ = (Equiv.Perm.sign π : ℤ) * (((-1 : ℤ) ^ (i : ℕ)) * f (s ∘ i.succAbove)) := by ring

/-- Any alternating `ℤ`-valued function vanishes on non-injective tuples. -/
theorem eq_zero_of_not_injective_of_alt {V : Type u} {k : ℕ} {f : (Fin (k + 1) → V) → ℤ}
    (halt : ∀ (s : Fin (k + 1) → V) (π : Equiv.Perm (Fin (k + 1))),
      f (s ∘ π) = (Equiv.Perm.sign π : ℤ) * f s)
    {s : Fin (k + 1) → V} (hni : ¬ Function.Injective s) : f s = 0 := by
  classical
  simp only [Function.Injective, not_forall] at hni
  obtain ⟨a, b, hab, hne⟩ := hni
  let τ := Equiv.swap a b
  have hcomp : s ∘ τ = s := by
    funext i
    simp only [Function.comp_apply, τ]
    by_cases hia : i = a
    · subst hia; simp [hab]
    · by_cases hib : i = b
      · subst hib; simp [hab]
      · simp [Equiv.swap_apply_of_ne_of_ne hia hib]
  have h1 := halt s τ
  rw [hcomp, Equiv.Perm.sign_swap hne] at h1
  simp only [Units.val_neg, Units.val_one, neg_mul, one_mul] at h1
  omega

/-- Two injective tuples with the same image differ by a permutation. -/
theorem exists_perm_of_image_eq {V : Type u} [DecidableEq V] {k : ℕ}
    {s t : Fin (k + 1) → V} (_hs : Function.Injective s) (ht : Function.Injective t)
    (heq : Finset.image s Finset.univ = Finset.image t Finset.univ) :
    ∃ π : Equiv.Perm (Fin (k + 1)), s ∘ π = t := by
  have hmem : ∀ i : Fin (k + 1), ∃ j : Fin (k + 1), s j = t i := fun i ↦ by
    have hti : t i ∈ Finset.image s Finset.univ := by
      rw [heq]; exact Finset.mem_image_of_mem t (Finset.mem_univ i)
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hti
    exact ⟨j, hj⟩
  choose g hg using hmem
  have hginj : Function.Injective g := fun i₁ i₂ h ↦ ht (by rw [← hg i₁, ← hg i₂, h])
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj), funext hg⟩

end AlternatingBasics

/-! ### 2. Relative Alternating Simplicial Cochains and Cohomology -/

section RelSimpCohomology

/-- Relative alternating simplicial `k`-cochains on `(L, L₀)`: alternating `ℤ`-valued functions
on `Fin (k + 1) → V` supported on `L \ L₀`. -/
@[expose] def relSimpCochainSubgroup {V : Type u} [DecidableEq V] (L L₀ : Set (Finset V)) (k : ℕ) :
    AddSubgroup ((Fin (k + 1) → V) → ℤ) where
  carrier := {f | (∀ s, Finset.image s Finset.univ ∉ L → f s = 0) ∧
    (∀ s, Finset.image s Finset.univ ∈ L₀ → f s = 0) ∧
    (∀ s (π : Equiv.Perm (Fin (k + 1))), f (s ∘ π) = (Equiv.Perm.sign π : ℤ) * f s)}
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ by simp⟩
  add_mem' := fun {f g} hf hg ↦
    ⟨fun s hs ↦ by simp [hf.1 s hs, hg.1 s hs],
     fun s hs ↦ by simp [hf.2.1 s hs, hg.2.1 s hs],
     fun s π ↦ by simp [hf.2.2 s π, hg.2.2 s π, mul_add]⟩
  neg_mem' := fun {f} hf ↦
    ⟨fun s hs ↦ by simp [hf.1 s hs],
     fun s hs ↦ by simp [hf.2.1 s hs],
     fun s π ↦ by simp [hf.2.2 s π]⟩

/-- The additive group of relative alternating simplicial `k`-cochains on `(L, L₀)`. -/
abbrev RelSimpCochain {V : Type u} [DecidableEq V] (L L₀ : Set (Finset V)) (k : ℕ) : Type u :=
  relSimpCochainSubgroup L L₀ k

theorem RelSimpCochain.eq_zero_of_not_mem {V : Type u} [DecidableEq V]
    {L L₀ : Set (Finset V)} {k : ℕ} (f : RelSimpCochain L L₀ k)
    {s : Fin (k + 1) → V} (hs : Finset.image s Finset.univ ∉ L) : f.1 s = 0 :=
  f.2.1 s hs

theorem RelSimpCochain.eq_zero_of_mem {V : Type u} [DecidableEq V]
    {L L₀ : Set (Finset V)} {k : ℕ} (f : RelSimpCochain L L₀ k)
    {s : Fin (k + 1) → V} (hs : Finset.image s Finset.univ ∈ L₀) : f.1 s = 0 :=
  f.2.2.1 s hs

theorem RelSimpCochain.comp_perm {V : Type u} [DecidableEq V]
    {L L₀ : Set (Finset V)} {k : ℕ} (f : RelSimpCochain L L₀ k)
    (s : Fin (k + 1) → V) (π : Equiv.Perm (Fin (k + 1))) :
    f.1 (s ∘ π) = (Equiv.Perm.sign π : ℤ) * f.1 s :=
  f.2.2.2 s π

theorem RelSimpCochain.eq_zero_of_not_injective {V : Type u} [DecidableEq V]
    {L L₀ : Set (Finset V)} {k : ℕ} (f : RelSimpCochain L L₀ k)
    {s : Fin (k + 1) → V} (hni : ¬ Function.Injective s) : f.1 s = 0 :=
  eq_zero_of_not_injective_of_alt f.comp_perm hni

/-- Raw simplicial coboundary masked to simplices in `L`. -/
noncomputable def rawSimpCoboundary {V : Type u} [DecidableEq V] (L : Set (Finset V)) (k : ℕ)
    (f : (Fin (k + 1) → V) → ℤ) : (Fin (k + 2) → V) → ℤ :=
  fun s ↦ by
    classical
    exact if Finset.image s Finset.univ ∈ L then AlgebraicTopology.rawASCoboundary k f s else 0

theorem rawSimpCoboundary_apply_of_mem {V : Type u} [DecidableEq V] {L : Set (Finset V)} {k : ℕ}
    {f : (Fin (k + 1) → V) → ℤ} {s : Fin (k + 2) → V} (hs : Finset.image s Finset.univ ∈ L) :
    rawSimpCoboundary L k f s = AlgebraicTopology.rawASCoboundary k f s := by
  classical
  simp [rawSimpCoboundary, hs]

theorem rawSimpCoboundary_apply_of_not_mem {V : Type u} [DecidableEq V] {L : Set (Finset V)}
    {k : ℕ} {f : (Fin (k + 1) → V) → ℤ} {s : Fin (k + 2) → V}
    (hs : Finset.image s Finset.univ ∉ L) :
    rawSimpCoboundary L k f s = 0 := by
  classical
  simp [rawSimpCoboundary, hs]

theorem image_succAbove_subset {V : Type u} [DecidableEq V] {k : ℕ}
    (s : Fin (k + 2) → V) (i : Fin (k + 2)) :
    Finset.image (s ∘ i.succAbove) Finset.univ ⊆ Finset.image s Finset.univ := by
  intro v hv
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
  exact Finset.mem_image_of_mem s (Finset.mem_univ _)

/-- Simplicial coboundary homomorphism on relative alternating cochains. -/
@[expose] noncomputable def relSimpCoboundary {V : Type u} [DecidableEq V]
    {L L₀ : Set (Finset V)} (hL₀ : IsSubcomplex L₀) (k : ℕ) :
    RelSimpCochain L L₀ k →+ RelSimpCochain L L₀ (k + 1) where
  toFun f := ⟨rawSimpCoboundary L k f.1, by
    refine ⟨fun s hs ↦ rawSimpCoboundary_apply_of_not_mem hs, fun s hs ↦ ?_, fun s π ↦ ?_⟩
    · by_cases hsL : Finset.image s Finset.univ ∈ L
      · rw [rawSimpCoboundary_apply_of_mem hsL, AlgebraicTopology.rawASCoboundary_def]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hsub := image_succAbove_subset s i
        have hne : (Finset.image (s ∘ i.succAbove) Finset.univ).Nonempty :=
          (Finset.univ_nonempty (α := Fin (k + 1))).image _
        rw [f.eq_zero_of_mem (hL₀.subset_mem hs hsub hne), mul_zero]
      · exact rawSimpCoboundary_apply_of_not_mem hsL
    · have himg : Finset.image (s ∘ π) Finset.univ = Finset.image s Finset.univ := by
        ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
        exact ⟨fun ⟨j, hj⟩ ↦ ⟨π j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨π.symm j, by simpa using hj⟩⟩
      by_cases hsL : Finset.image s Finset.univ ∈ L
      · rw [rawSimpCoboundary_apply_of_mem (himg ▸ hsL), rawSimpCoboundary_apply_of_mem hsL]
        exact rawASCoboundary_comp_perm k f.1 f.comp_perm s π
      · rw [rawSimpCoboundary_apply_of_not_mem (himg ▸ hsL),
          rawSimpCoboundary_apply_of_not_mem hsL, mul_zero]⟩
  map_zero' := by
    ext s
    change rawSimpCoboundary L k 0 s = 0
    by_cases hs : Finset.image s Finset.univ ∈ L
    · rw [rawSimpCoboundary_apply_of_mem hs]; simp [AlgebraicTopology.rawASCoboundary_def]
    · exact rawSimpCoboundary_apply_of_not_mem hs
  map_add' f g := by
    ext s
    change rawSimpCoboundary L k (f.1 + g.1) s =
      rawSimpCoboundary L k f.1 s + rawSimpCoboundary L k g.1 s
    by_cases hs : Finset.image s Finset.univ ∈ L
    · rw [rawSimpCoboundary_apply_of_mem hs, rawSimpCoboundary_apply_of_mem hs,
        rawSimpCoboundary_apply_of_mem hs]
      simp [AlgebraicTopology.rawASCoboundary_def, mul_add, Finset.sum_add_distrib]
    · simp [rawSimpCoboundary_apply_of_not_mem hs]

theorem relSimpCoboundary_comp_coboundary {V : Type u} [DecidableEq V]
    {L L₀ : Set (Finset V)} (hL : IsSubcomplex L) (hL₀ : IsSubcomplex L₀) (k : ℕ)
    (f : RelSimpCochain L L₀ k) :
    relSimpCoboundary hL₀ (k + 1) (relSimpCoboundary hL₀ k f) = 0 := by
  ext s
  by_cases hs : Finset.image s Finset.univ ∈ L
  · change rawSimpCoboundary L (k + 1) (rawSimpCoboundary L k f.1) s = 0
    rw [rawSimpCoboundary_apply_of_mem hs]
    have heq : AlgebraicTopology.rawASCoboundary (k + 1) (rawSimpCoboundary L k f.1) s =
        AlgebraicTopology.rawASCoboundary (k + 1) (AlgebraicTopology.rawASCoboundary k f.1) s := by
      simp only [AlgebraicTopology.rawASCoboundary_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      have hface : Finset.image (s ∘ i.succAbove) Finset.univ ∈ L :=
        hL.subset_mem hs (image_succAbove_subset s i) (Finset.univ_nonempty.image _)
      exact rawSimpCoboundary_apply_of_mem hface
    rw [heq, AlgebraicTopology.rawASCoboundary_comp_rawASCoboundary]
    rfl
  · exact rawSimpCoboundary_apply_of_not_mem hs

/-- Relative simplicial cocycles. -/
@[expose] noncomputable def relSimpCocycleSubgroup {V : Type u} [DecidableEq V]
    {L L₀ : Set (Finset V)} (hL₀ : IsSubcomplex L₀) (k : ℕ) :
    AddSubgroup (RelSimpCochain L L₀ k) :=
  (relSimpCoboundary (L := L) hL₀ k).ker

/-- Relative simplicial coboundaries inside cocycles. -/
@[expose] noncomputable def relSimpCoboundarySubgroup {V : Type u} [DecidableEq V]
    {L L₀ : Set (Finset V)} (_hL : IsSubcomplex L) (hL₀ : IsSubcomplex L₀) :
    (k : ℕ) → AddSubgroup (relSimpCocycleSubgroup (L := L) hL₀ k)
  | 0 => ⊥
  | k + 1 =>
    { carrier := {c | ∃ b : RelSimpCochain L L₀ k, relSimpCoboundary hL₀ k b = c.1}
      zero_mem' := ⟨0, map_zero _⟩
      add_mem' := fun ⟨b₁, h₁⟩ ⟨b₂, h₂⟩ ↦ ⟨b₁ + b₂, by rw [map_add, h₁, h₂]; rfl⟩
      neg_mem' := fun ⟨b, h⟩ ↦ ⟨-b, by rw [map_neg, h]; rfl⟩ }

/-- Relative alternating integral simplicial cohomology `H^k_simp(L, L₀; ℤ)`. -/
abbrev RelSimpCohomology {V : Type u} [DecidableEq V]
    {L L₀ : Set (Finset V)} (hL : IsSubcomplex L) (hL₀ : IsSubcomplex L₀) (k : ℕ) : Type u :=
  relSimpCocycleSubgroup (L := L) hL₀ k ⧸ relSimpCoboundarySubgroup hL hL₀ k

/-- Restriction of a relative simplicial cochain to a subcomplex `B ⊆ L`. -/
@[expose] noncomputable def relSimpCochainRestrict {V : Type u} [DecidableEq V]
    {L B A : Set (Finset V)} (k : ℕ) :
    RelSimpCochain L A k →+ RelSimpCochain B (B ∩ A) k where
  toFun f := ⟨fun s ↦ by
      classical
      exact if Finset.image s Finset.univ ∈ B then f.1 s else 0, by
    classical
    refine ⟨fun s hs ↦ by simp [hs], fun s hs ↦ ?_, fun s π ↦ ?_⟩
    · simp [hs.1, f.eq_zero_of_mem hs.2]
    · have himg : Finset.image (s ∘ π) Finset.univ = Finset.image s Finset.univ := by
        ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
        exact ⟨fun ⟨j, hj⟩ ↦ ⟨π j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨π.symm j, by simpa using hj⟩⟩
      by_cases hsB : Finset.image s Finset.univ ∈ B
      · simp [himg, hsB, f.comp_perm s π]
      · simp [himg, hsB]⟩
  map_zero' := by classical ext s; simp
  map_add' f g := by
    classical ext s
    by_cases hsB : Finset.image s Finset.univ ∈ B <;> simp [hsB]

theorem relSimpCoboundary_restrict {V : Type u} [DecidableEq V]
    {L B A : Set (Finset V)} (hB : IsSubcomplex B) (hA : IsSubcomplex A)
    (hBL : B ⊆ L) (k : ℕ) (f : RelSimpCochain L A k) :
    relSimpCoboundary (isSubcomplex_inter hB hA) k (relSimpCochainRestrict k f) =
      relSimpCochainRestrict (k + 1) (relSimpCoboundary hA k f) := by
  classical
  ext s
  change rawSimpCoboundary B k (relSimpCochainRestrict k f).1 s =
    if Finset.image s Finset.univ ∈ B then rawSimpCoboundary L k f.1 s else 0
  by_cases hsB : Finset.image s Finset.univ ∈ B
  · simp only [hsB, ↓reduceIte]
    rw [rawSimpCoboundary_apply_of_mem hsB, rawSimpCoboundary_apply_of_mem (hBL hsB)]
    simp only [AlgebraicTopology.rawASCoboundary_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    have hface : Finset.image (s ∘ i.succAbove) Finset.univ ∈ B :=
      hB.subset_mem hsB (image_succAbove_subset s i) (Finset.univ_nonempty.image _)
    change (if Finset.image (s ∘ i.succAbove) Finset.univ ∈ B then f.1 _ else 0) = _
    simp only [hface, ↓reduceIte]
  · simp only [hsB, ↓reduceIte]
    exact rawSimpCoboundary_apply_of_not_mem hsB

/-- Inclusion of relative simplicial cochains `(L, B) ↪ (L, A)` when `A ⊆ B`. -/
@[expose] def relSimpCochainIncl {V : Type u} [DecidableEq V]
    {L A B : Set (Finset V)} (hAB : A ⊆ B) (k : ℕ) :
    RelSimpCochain L B k →+ RelSimpCochain L A k where
  toFun f := ⟨f.1, f.2.1, fun _ hs ↦ f.eq_zero_of_mem (hAB hs), f.comp_perm⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem relSimpCoboundary_incl {V : Type u} [DecidableEq V]
    {L A B : Set (Finset V)} (hA : IsSubcomplex A) (hB : IsSubcomplex B)
    (hAB : A ⊆ B) (k : ℕ) (f : RelSimpCochain L B k) :
    relSimpCoboundary hA k (relSimpCochainIncl hAB k f) =
      relSimpCochainIncl hAB (k + 1) (relSimpCoboundary hB k f) := by rfl

/-- Zero-extension of a relative simplicial cochain on `(B, B ∩ A)` to `(L, A)` when `B ⊆ L`. -/
@[expose] def relSimpCochainZeroExtend {V : Type u} [DecidableEq V]
    {L B A : Set (Finset V)} (hBL : B ⊆ L) (k : ℕ) :
    RelSimpCochain B (B ∩ A) k →+ RelSimpCochain L A k where
  toFun f := ⟨f.1, fun s hs ↦ f.eq_zero_of_not_mem (fun hB ↦ hs (hBL hB)),
    fun s hsA ↦ by
      by_cases hsB : Finset.image s Finset.univ ∈ B
      · exact f.eq_zero_of_mem ⟨hsB, hsA⟩
      · exact f.eq_zero_of_not_mem hsB,
    f.comp_perm⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem relSimpCochainRestrict_zeroExtend {V : Type u} [DecidableEq V]
    {L B A : Set (Finset V)} (hBL : B ⊆ L) (k : ℕ) (f : RelSimpCochain B (B ∩ A) k) :
    relSimpCochainRestrict (L := L) (B := B) (A := A) k (relSimpCochainZeroExtend hBL k f) = f := by
  classical
  ext s
  change (if Finset.image s Finset.univ ∈ B then f.1 s else 0) = f.1 s
  by_cases hsB : Finset.image s Finset.univ ∈ B
  · simp only [hsB, ↓reduceIte]
  · simp only [hsB, ↓reduceIte, f.eq_zero_of_not_mem hsB]

/-- Restriction homomorphism on relative simplicial cohomology. -/
@[expose] noncomputable def relSimpCohomologyRestrict {V : Type u} [DecidableEq V]
    {L B A : Set (Finset V)} (hL : IsSubcomplex L) (hB : IsSubcomplex B) (hA : IsSubcomplex A)
    (hBL : B ⊆ L) (k : ℕ) :
    RelSimpCohomology hL hA k →+ RelSimpCohomology hB (isSubcomplex_inter hB hA) k :=
  QuotientAddGroup.lift (relSimpCoboundarySubgroup hL hA k)
    ((QuotientAddGroup.mk' (relSimpCoboundarySubgroup hB (isSubcomplex_inter hB hA) k)).comp
      { toFun := fun c ↦ ⟨relSimpCochainRestrict k c.1, by
          change relSimpCoboundary (isSubcomplex_inter hB hA) k (relSimpCochainRestrict k c.1) = 0
          rw [relSimpCoboundary_restrict hB hA hBL k c.1]
          have hc : relSimpCoboundary hA k c.1 = 0 := c.2
          rw [hc, map_zero]⟩
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) })
    (by
      intro c hc
      cases k with
      | zero =>
        rw [relSimpCoboundarySubgroup, AddSubgroup.mem_bot] at hc
        subst hc; exact map_zero _
      | succ m =>
        obtain ⟨b, hb⟩ := hc
        rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
          QuotientAddGroup.eq_zero_iff]
        refine ⟨relSimpCochainRestrict m b, ?_⟩
        rw [relSimpCoboundary_restrict hB hA hBL m b, hb]
        rfl)

/-- Inclusion homomorphism `H^k_simp(L, B) →+ H^k_simp(L, A)` for `A ⊆ B`. -/
@[expose] noncomputable def relSimpCohomologyIncl {V : Type u} [DecidableEq V]
    {L A B : Set (Finset V)} (hL : IsSubcomplex L) (hA : IsSubcomplex A) (hB : IsSubcomplex B)
    (hAB : A ⊆ B) (k : ℕ) :
    RelSimpCohomology hL hB k →+ RelSimpCohomology hL hA k :=
  QuotientAddGroup.lift (relSimpCoboundarySubgroup hL hB k)
    ((QuotientAddGroup.mk' (relSimpCoboundarySubgroup hL hA k)).comp
      { toFun := fun c ↦ ⟨relSimpCochainIncl hAB k c.1, by
          change relSimpCoboundary hA k (relSimpCochainIncl hAB k c.1) = 0
          rw [relSimpCoboundary_incl hA hB hAB k c.1]
          have hc : relSimpCoboundary hB k c.1 = 0 := c.2
          rw [hc, map_zero]⟩
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl })
    (by
      intro c hc
      cases k with
      | zero =>
        rw [relSimpCoboundarySubgroup, AddSubgroup.mem_bot] at hc
        subst hc; exact map_zero _
      | succ m =>
        obtain ⟨b, hb⟩ := hc
        rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
          QuotientAddGroup.eq_zero_iff]
        refine ⟨relSimpCochainIncl hAB m b, ?_⟩
        rw [relSimpCoboundary_incl hA hB hAB m b, hb]
        rfl)

/-- Triple connecting homomorphism `H^k_simp(B, B ∩ A) →+ H^{k+1}_simp(L, B)` for `A ⊆ B ⊆ L`. -/
@[expose] noncomputable def relSimpTripleConnectingHom {V : Type u} [DecidableEq V]
    {L B A : Set (Finset V)} (hL : IsSubcomplex L) (hB : IsSubcomplex B) (hA : IsSubcomplex A)
    (_hAB : A ⊆ B) (hBL : B ⊆ L) (k : ℕ) :
    RelSimpCohomology hB (isSubcomplex_inter hB hA) k →+ RelSimpCohomology hL hB (k + 1) :=
  QuotientAddGroup.lift (relSimpCoboundarySubgroup hB (isSubcomplex_inter hB hA) k)
    ((QuotientAddGroup.mk' (relSimpCoboundarySubgroup hL hB (k + 1))).comp
      { toFun := fun b ↦
          let d := relSimpCoboundary hA k (relSimpCochainZeroExtend hBL k b.1)
          ⟨⟨d.1, d.2.1, fun s hsB ↦ by
              classical
              have hres := congrArg (fun u : RelSimpCochain B (B ∩ A) (k + 1) ↦ u.1 s)
                ((relSimpCoboundary_restrict hB hA hBL k
                  (relSimpCochainZeroExtend hBL k b.1)).symm)
              rw [relSimpCochainRestrict_zeroExtend] at hres
              have hb0 : relSimpCoboundary (isSubcomplex_inter hB hA) k b.1 = 0 := b.2
              rw [hb0] at hres
              change (if Finset.image s Finset.univ ∈ B then d.1 s else 0) = 0 at hres
              simp only [hsB, ↓reduceIte] at hres
              exact hres,
            d.comp_perm⟩, by
            change relSimpCoboundary hB (k + 1) _ = 0
            ext s
            exact congrArg (fun u : RelSimpCochain L A (k + 2) ↦ u.1 s)
              (relSimpCoboundary_comp_coboundary hL hA k (relSimpCochainZeroExtend hBL k b.1))⟩
        map_zero' := by
          apply Subtype.ext; ext s
          change rawSimpCoboundary L k 0 s = 0
          by_cases hs : Finset.image s Finset.univ ∈ L
          · rw [rawSimpCoboundary_apply_of_mem hs]; simp [AlgebraicTopology.rawASCoboundary_def]
          · exact rawSimpCoboundary_apply_of_not_mem hs
        map_add' := fun x y ↦ by
          apply Subtype.ext; ext s
          change (relSimpCoboundary hA k (relSimpCochainZeroExtend hBL k (x.1 + y.1))).1 s =
            (relSimpCoboundary hA k (relSimpCochainZeroExtend hBL k x.1)).1 s +
              (relSimpCoboundary hA k (relSimpCochainZeroExtend hBL k y.1)).1 s
          rw [map_add, map_add]; rfl })
    (by
      intro b hb
      cases k with
      | zero =>
        rw [relSimpCoboundarySubgroup, AddSubgroup.mem_bot] at hb
        subst hb; exact map_zero _
      | succ m =>
        classical
        obtain ⟨c, hc⟩ := hb
        rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
          QuotientAddGroup.eq_zero_iff]
        let g : RelSimpCochain L A (m + 1) :=
          relSimpCochainZeroExtend hBL (m + 1) b.1 -
            relSimpCoboundary hA m (relSimpCochainZeroExtend hBL m c)
        have hgB : ∀ s, Finset.image s Finset.univ ∈ B → g.1 s = 0 := fun s hsB ↦ by
          have hres : relSimpCochainRestrict (L := L) (B := B) (A := A) (m + 1) g = 0 := by
            simp only [g, map_sub, relSimpCochainRestrict_zeroExtend,
              ← relSimpCoboundary_restrict hB hA hBL m, hc, sub_self]
          have hs := congrArg (fun u : RelSimpCochain B (B ∩ A) (m + 1) ↦ u.1 s) hres
          change (if Finset.image s Finset.univ ∈ B then g.1 s else 0) = 0 at hs
          simpa only [hsB, ↓reduceIte] using hs
        refine ⟨⟨g.1, g.2.1, hgB, g.comp_perm⟩, ?_⟩
        ext s
        have hcomp := congrArg (fun u : RelSimpCochain L A (m + 2) ↦ u.1 s)
          (relSimpCoboundary_comp_coboundary hL hA m (relSimpCochainZeroExtend hBL m c))
        change rawSimpCoboundary L (m + 1) g.1 s =
          rawSimpCoboundary L (m + 1) (relSimpCochainZeroExtend hBL (m + 1) b.1).1 s
        have hsub := congrArg (fun u : RelSimpCochain L A (m + 2) ↦ u.1 s)
          (map_sub (relSimpCoboundary hA (m + 1)) (relSimpCochainZeroExtend hBL (m + 1) b.1)
            (relSimpCoboundary hA m (relSimpCochainZeroExtend hBL m c)))
        change rawSimpCoboundary L (m + 1) g.1 s =
          rawSimpCoboundary L (m + 1) (relSimpCochainZeroExtend hBL (m + 1) b.1).1 s -
          rawSimpCoboundary L (m + 1) (relSimpCoboundary hA m
            (relSimpCochainZeroExtend hBL m c)).1 s at hsub
        change rawSimpCoboundary L (m + 1) (relSimpCoboundary hA m
            (relSimpCochainZeroExtend hBL m c)).1 s = 0 at hcomp
        rw [hsub, hcomp, sub_zero])

/-- Exactness of the simplicial triple `(L, B, A)` at `H^k_simp(L, A)`. -/
theorem relSimpTriple_exact_at_LA {V : Type u} [DecidableEq V]
    {L B A : Set (Finset V)} (hL : IsSubcomplex L) (hB : IsSubcomplex B) (hA : IsSubcomplex A)
    (hAB : A ⊆ B) (hBL : B ⊆ L) (k : ℕ) (α : RelSimpCohomology hL hA k) :
    relSimpCohomologyRestrict hL hB hA hBL k α = 0 ↔
      ∃ β : RelSimpCohomology hL hB k, relSimpCohomologyIncl hL hA hB hAB k β = α := by
  classical
  constructor
  · intro h0
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (relSimpCoboundarySubgroup hL hA k) α
    change QuotientAddGroup.mk' (relSimpCoboundarySubgroup hB (isSubcomplex_inter hB hA) k) _ = 0
      at h0
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at h0
    cases k with
    | zero =>
      rw [relSimpCoboundarySubgroup, AddSubgroup.mem_bot] at h0
      have hcB : ∀ s, Finset.image s Finset.univ ∈ B → c.1.1 s = 0 := fun s hsB ↦ by
        have hs := congrArg
          (fun u : relSimpCocycleSubgroup (L := B) (isSubcomplex_inter hB hA) 0 ↦ u.1.1 s) h0
        change (if Finset.image s Finset.univ ∈ B then c.1.1 s else 0) = 0 at hs
        simpa only [hsB, ↓reduceIte] using hs
      refine ⟨QuotientAddGroup.mk' (relSimpCoboundarySubgroup hL hB 0)
        ⟨⟨c.1.1, c.1.2.1, hcB, c.1.comp_perm⟩, by
          ext s; exact congrArg (fun u : RelSimpCochain L A 1 ↦ u.1 s) c.2⟩, rfl⟩
    | succ m =>
      obtain ⟨dB, hdB⟩ := h0
      change relSimpCoboundary (isSubcomplex_inter hB hA) m dB =
        relSimpCochainRestrict (m + 1) c.1 at hdB
      let dL : RelSimpCochain L A m := relSimpCochainZeroExtend hBL m dB
      let c' : RelSimpCochain L A (m + 1) := c.1 - relSimpCoboundary hA m dL
      have hc'B : ∀ s, Finset.image s Finset.univ ∈ B → c'.1 s = 0 := fun s hsB ↦ by
        have hres : relSimpCochainRestrict (L := L) (B := B) (A := A) (m + 1) c' = 0 := by
          rw [show c' = c.1 - relSimpCoboundary hA m dL from rfl, map_sub,
            ← relSimpCoboundary_restrict hB hA hBL m, relSimpCochainRestrict_zeroExtend,
            hdB, sub_self]
        have hs := congrArg (fun u : RelSimpCochain B (B ∩ A) (m + 1) ↦ u.1 s) hres
        change (if Finset.image s Finset.univ ∈ B then c'.1 s else 0) = 0 at hs
        simpa only [hsB, ↓reduceIte] using hs
      have hc'_coc : (⟨c'.1, c'.2.1, hc'B, c'.comp_perm⟩ : RelSimpCochain L B (m + 1)) ∈
          relSimpCocycleSubgroup (L := L) hB (m + 1) := by
        ext s
        have h1 : relSimpCoboundary hA (m + 1) c' = 0 := by
          simp only [c', map_sub, relSimpCoboundary_comp_coboundary hL hA m dL, sub_zero]
          exact c.2
        exact congrArg (fun u : RelSimpCochain L A (m + 2) ↦ u.1 s) h1
      refine ⟨QuotientAddGroup.mk' (relSimpCoboundarySubgroup hL hB (m + 1)) ⟨_, hc'_coc⟩, ?_⟩
      rw [← sub_eq_zero]
      change QuotientAddGroup.mk' (relSimpCoboundarySubgroup hL hA (m + 1)) _ = 0
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
      refine ⟨-dL, ?_⟩
      ext s
      have hsub := congrArg (fun u : RelSimpCochain L A (m + 1) ↦ u.1 s)
        (map_neg (relSimpCoboundary hA m) dL)
      change (relSimpCoboundary hA m (-dL)).1 s = (c'.1 s - c.1.1 s)
      rw [hsub]; simp [c']
  · rintro ⟨β, rfl⟩
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (relSimpCoboundarySubgroup hL hB k) β
    change QuotientAddGroup.mk' (relSimpCoboundarySubgroup hB (isSubcomplex_inter hB hA) k) _ = 0
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    have hzero : relSimpCochainRestrict (L := L) (B := B) (A := A) k
        (relSimpCochainIncl hAB k c.1) = 0 := by
      ext s
      change (if Finset.image s Finset.univ ∈ B then c.1.1 s else 0) = 0
      by_cases hsB : Finset.image s Finset.univ ∈ B
      · simp only [hsB, ↓reduceIte, c.1.eq_zero_of_mem hsB]
      · simp only [hsB, ↓reduceIte]
    convert (relSimpCoboundarySubgroup hB (isSubcomplex_inter hB hA) k).zero_mem using 1
    exact Subtype.ext hzero

/-- Exactness of the simplicial triple `(L, B, A)` at `H^k_simp(B, B ∩ A)`. -/
theorem relSimpTriple_exact_at_BA {V : Type u} [DecidableEq V]
    {L B A : Set (Finset V)} (hL : IsSubcomplex L) (hB : IsSubcomplex B) (hA : IsSubcomplex A)
    (hAB : A ⊆ B) (hBL : B ⊆ L) (k : ℕ)
    (β : RelSimpCohomology hB (isSubcomplex_inter hB hA) k) :
    relSimpTripleConnectingHom hL hB hA hAB hBL k β = 0 ↔
      ∃ α : RelSimpCohomology hL hA k, relSimpCohomologyRestrict hL hB hA hBL k α = β := by
  classical
  constructor
  · intro h0
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective
      (relSimpCoboundarySubgroup hB (isSubcomplex_inter hB hA) k) β
    change QuotientAddGroup.mk' (relSimpCoboundarySubgroup hL hB (k + 1)) _ = 0 at h0
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at h0
    obtain ⟨d, hd⟩ := h0
    let cL : RelSimpCochain L A k :=
      relSimpCochainZeroExtend hBL k b.1 - relSimpCochainIncl hAB k d
    have hcL_coc : cL ∈ relSimpCocycleSubgroup (L := L) hA k := by
      change relSimpCoboundary hA k cL = 0
      ext s
      have h1 := congrArg (fun u : RelSimpCochain L B (k + 1) ↦ u.1 s) hd
      have h2 := congrArg (fun u : RelSimpCochain L A (k + 1) ↦ u.1 s)
        (map_sub (relSimpCoboundary hA k)
          (relSimpCochainZeroExtend hBL k b.1) (relSimpCochainIncl hAB k d))
      change (relSimpCoboundary hA k cL).1 s = 0
      rw [h2]
      change rawSimpCoboundary L k (relSimpCochainZeroExtend hBL k b.1).1 s -
        rawSimpCoboundary L k d.1 s = 0
      change rawSimpCoboundary L k d.1 s =
        rawSimpCoboundary L k (relSimpCochainZeroExtend hBL k b.1).1 s at h1
      rw [h1, sub_self]
    refine ⟨QuotientAddGroup.mk' (relSimpCoboundarySubgroup hL hA k) ⟨cL, hcL_coc⟩, ?_⟩
    change QuotientAddGroup.mk' (relSimpCoboundarySubgroup hB (isSubcomplex_inter hB hA) k) _ =
      QuotientAddGroup.mk' (relSimpCoboundarySubgroup hB (isSubcomplex_inter hB hA) k) _
    congr 1; apply Subtype.ext; ext s
    change (if Finset.image s Finset.univ ∈ B then (b.1.1 s - d.1 s) else 0) = b.1.1 s
    by_cases hsB : Finset.image s Finset.univ ∈ B
    · simp only [hsB, ↓reduceIte, d.eq_zero_of_mem hsB, sub_zero]
    · simp only [hsB, ↓reduceIte, b.1.eq_zero_of_not_mem hsB]
  · rintro ⟨α, rfl⟩
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (relSimpCoboundarySubgroup hL hA k) α
    change QuotientAddGroup.mk' (relSimpCoboundarySubgroup hL hB (k + 1)) _ = 0
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    let g : RelSimpCochain L A k :=
      relSimpCochainZeroExtend hBL k (relSimpCochainRestrict k c.1) - c.1
    have hgB : ∀ s, Finset.image s Finset.univ ∈ B → g.1 s = 0 := fun s hsB ↦ by
      change (if Finset.image s Finset.univ ∈ B then c.1.1 s else 0) - c.1.1 s = 0
      simp only [hsB, ↓reduceIte, sub_self]
    refine ⟨⟨g.1, g.2.1, hgB, g.comp_perm⟩, ?_⟩
    ext s
    have hsub := congrArg (fun u : RelSimpCochain L A (k + 1) ↦ u.1 s)
      (map_sub (relSimpCoboundary hA k)
        (relSimpCochainZeroExtend hBL k (relSimpCochainRestrict k c.1)) c.1)
    have hc0 := congrArg (fun u : RelSimpCochain L A (k + 1) ↦ u.1 s) c.2
    change rawSimpCoboundary L k g.1 s =
      rawSimpCoboundary L k (relSimpCochainRestrict k c.1).1 s
    change rawSimpCoboundary L k g.1 s =
      rawSimpCoboundary L k (relSimpCochainRestrict k c.1).1 s -
        rawSimpCoboundary L k c.1.1 s at hsub
    change rawSimpCoboundary L k c.1.1 s = 0 at hc0
    rw [hsub, hc0, sub_zero]

/-- Exactness of the simplicial triple `(L, B, A)` at `H^{k+1}_simp(L, B)`. -/
theorem relSimpTriple_exact_at_LB {V : Type u} [DecidableEq V]
    {L B A : Set (Finset V)} (hL : IsSubcomplex L) (hB : IsSubcomplex B) (hA : IsSubcomplex A)
    (hAB : A ⊆ B) (hBL : B ⊆ L) (k : ℕ) (γ : RelSimpCohomology hL hB (k + 1)) :
    relSimpCohomologyIncl hL hA hB hAB (k + 1) γ = 0 ↔
      ∃ β : RelSimpCohomology hB (isSubcomplex_inter hB hA) k,
        relSimpTripleConnectingHom hL hB hA hAB hBL k β = γ := by
  classical
  constructor
  · intro h0
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (relSimpCoboundarySubgroup hL hB (k + 1)) γ
    change QuotientAddGroup.mk' (relSimpCoboundarySubgroup hL hA (k + 1)) _ = 0 at h0
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at h0
    obtain ⟨d, hd⟩ := h0
    have hd_res : relSimpCoboundary (isSubcomplex_inter hB hA) k
        (relSimpCochainRestrict k d) = 0 := by
      rw [relSimpCoboundary_restrict hB hA hBL k d, hd]
      ext s
      change (if Finset.image s Finset.univ ∈ B then c.1.1 s else 0) = 0
      by_cases hsB : Finset.image s Finset.univ ∈ B
      · simp only [hsB, ↓reduceIte, c.1.eq_zero_of_mem hsB]
      · simp only [hsB, ↓reduceIte]
    refine ⟨QuotientAddGroup.mk' (relSimpCoboundarySubgroup hB (isSubcomplex_inter hB hA) k)
      ⟨relSimpCochainRestrict k d, hd_res⟩, ?_⟩
    rw [← sub_eq_zero]
    change QuotientAddGroup.mk' (relSimpCoboundarySubgroup hL hB (k + 1)) _ = 0
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    let e : RelSimpCochain L A k :=
      relSimpCochainZeroExtend hBL k (relSimpCochainRestrict k d) - d
    have heB : ∀ s, Finset.image s Finset.univ ∈ B → e.1 s = 0 := fun s hsB ↦ by
      change (if Finset.image s Finset.univ ∈ B then d.1 s else 0) - d.1 s = 0
      simp only [hsB, ↓reduceIte, sub_self]
    refine ⟨⟨e.1, e.2.1, heB, e.comp_perm⟩, ?_⟩
    ext s
    have hsub := congrArg (fun u : RelSimpCochain L A (k + 1) ↦ u.1 s)
      (map_sub (relSimpCoboundary hA k)
        (relSimpCochainZeroExtend hBL k (relSimpCochainRestrict k d)) d)
    have hd' := congrArg (fun u : RelSimpCochain L A (k + 1) ↦ u.1 s) hd
    change rawSimpCoboundary L k e.1 s =
      rawSimpCoboundary L k (relSimpCochainRestrict k d).1 s - c.1.1 s
    change rawSimpCoboundary L k e.1 s =
      rawSimpCoboundary L k (relSimpCochainRestrict k d).1 s - rawSimpCoboundary L k d.1 s at hsub
    change rawSimpCoboundary L k d.1 s = c.1.1 s at hd'
    rw [hsub, hd']
  · rintro ⟨β, rfl⟩
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective
      (relSimpCoboundarySubgroup hB (isSubcomplex_inter hB hA) k) β
    change QuotientAddGroup.mk' (relSimpCoboundarySubgroup hL hA (k + 1)) _ = 0
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    exact ⟨relSimpCochainZeroExtend hBL k b.1, rfl⟩

/-- **Simplicial Excision**: if `L = B ∪ A` (with `B, A` subcomplexes), then restriction induces
an isomorphism `RelSimpCohomology (B ∪ A) A k ≃+ RelSimpCohomology B (B ∩ A) k`. -/
theorem relSimpCohomologyRestrict_bijective_of_union {V : Type u} [DecidableEq V]
    {B A : Set (Finset V)} (hB : IsSubcomplex B) (hA : IsSubcomplex A) (k : ℕ) :
    Function.Bijective
      (relSimpCohomologyRestrict (isSubcomplex_union hB hA) hB hA subset_union_left k) := by
  classical
  have hcochain_bij : ∀ j, Function.Bijective
      (relSimpCochainRestrict (L := B ∪ A) (B := B) (A := A) j) := fun j ↦ by
    refine ⟨fun f₁ f₂ h ↦ ?_, fun g ↦ ⟨relSimpCochainZeroExtend subset_union_left j g,
      relSimpCochainRestrict_zeroExtend subset_union_left j g⟩⟩
    ext s
    by_cases hsB : Finset.image s Finset.univ ∈ B
    · have hs := congrArg (fun u : RelSimpCochain B (B ∩ A) j ↦ u.1 s) h
      change (if Finset.image s Finset.univ ∈ B then f₁.1 s else 0) =
        (if Finset.image s Finset.univ ∈ B then f₂.1 s else 0) at hs
      simpa only [hsB, ↓reduceIte] using hs
    · by_cases hsA : Finset.image s Finset.univ ∈ A
      · rw [f₁.eq_zero_of_mem hsA, f₂.eq_zero_of_mem hsA]
      · have hsU : Finset.image s Finset.univ ∉ B ∪ A := fun hU ↦ hU.elim hsB hsA
        rw [f₁.eq_zero_of_not_mem hsU, f₂.eq_zero_of_not_mem hsU]
  constructor
  · intro α₁ α₂ h
    rw [← sub_eq_zero, ← map_sub] at h
    rw [← sub_eq_zero]
    obtain ⟨c, hc⟩ := QuotientAddGroup.mk'_surjective
      (relSimpCoboundarySubgroup (isSubcomplex_union hB hA) hA k) (α₁ - α₂)
    rw [← hc] at h ⊢
    change QuotientAddGroup.mk' (relSimpCoboundarySubgroup hB (isSubcomplex_inter hB hA) k) _ = 0
      at h
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at h
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    cases k with
    | zero =>
      rw [relSimpCoboundarySubgroup, AddSubgroup.mem_bot] at h ⊢
      apply Subtype.ext
      apply (hcochain_bij 0).1
      change relSimpCochainRestrict 0 c.1 = relSimpCochainRestrict 0 0
      rw [map_zero]
      exact congrArg Subtype.val h
    | succ m =>
      obtain ⟨bB, hbB⟩ := h
      change relSimpCoboundary (isSubcomplex_inter hB hA) m bB =
        relSimpCochainRestrict (m + 1) c.1 at hbB
      refine ⟨relSimpCochainZeroExtend Set.subset_union_left m bB, ?_⟩
      apply (hcochain_bij (m + 1)).1
      rw [← relSimpCoboundary_restrict hB hA Set.subset_union_left m,
        relSimpCochainRestrict_zeroExtend, hbB]
  · intro β
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective
      (relSimpCoboundarySubgroup hB (isSubcomplex_inter hB hA) k) β
    let c : RelSimpCochain (B ∪ A) A k := relSimpCochainZeroExtend Set.subset_union_left k b.1
    have hc_coc : c ∈ relSimpCocycleSubgroup (L := B ∪ A) hA k := by
      change relSimpCoboundary hA k c = 0
      apply (hcochain_bij (k + 1)).1
      rw [← relSimpCoboundary_restrict hB hA Set.subset_union_left k c, map_zero]
      change relSimpCoboundary (isSubcomplex_inter hB hA) k
        (relSimpCochainRestrict k (relSimpCochainZeroExtend Set.subset_union_left k b.1)) = 0
      rw [relSimpCochainRestrict_zeroExtend]
      exact b.2
    refine ⟨QuotientAddGroup.mk' (relSimpCoboundarySubgroup (isSubcomplex_union hB hA) hA k)
      ⟨c, hc_coc⟩, ?_⟩
    change QuotientAddGroup.mk' (relSimpCoboundarySubgroup hB (isSubcomplex_inter hB hA) k) _ =
      QuotientAddGroup.mk' (relSimpCoboundarySubgroup hB (isSubcomplex_inter hB hA) k) _
    congr 1; apply Subtype.ext
    exact relSimpCochainRestrict_zeroExtend Set.subset_union_left k b.1

end RelSimpCohomology

/-! ### 3. Base Computations on Points, Simplices, and Horns -/

section BaseSimplexComputations

/-- On a 0-simplex `{v}`, `RelSimpCohomology { {v} } ∅ 0` is isomorphic to `ℤ` via evaluation at
`fun _ ↦ v`. -/
@[expose] noncomputable def relSimpCohomologyPointZeroEquiv {V : Type u} [DecidableEq V] (v : V) :
    RelSimpCohomology (isSubcomplex_simplexSubcomplex ({v} : Finset V)) isSubcomplex_empty 0 ≃+
      ℤ := by
  let L := simplexSubcomplex ({v} : Finset V)
  let hL := isSubcomplex_simplexSubcomplex ({v} : Finset V)
  let ev : RelSimpCohomology hL isSubcomplex_empty 0 →+ ℤ :=
    QuotientAddGroup.lift (relSimpCoboundarySubgroup hL isSubcomplex_empty 0)
      { toFun := fun c ↦ c.1.1 (fun _ ↦ v)
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
      (by
        intro c hc
        rw [relSimpCoboundarySubgroup, AddSubgroup.mem_bot] at hc
        subst hc; rfl)
  refine AddEquiv.ofBijective ev ⟨?_, ?_⟩
  · intro x y hxy
    rw [← sub_eq_zero, ← map_sub] at hxy
    rw [← sub_eq_zero]
    obtain ⟨c, hc⟩ := QuotientAddGroup.mk'_surjective
      (relSimpCoboundarySubgroup hL isSubcomplex_empty 0) (x - y)
    rw [← hc] at hxy ⊢
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, relSimpCoboundarySubgroup,
      AddSubgroup.mem_bot]
    apply Subtype.ext; ext s
    by_cases hs : Finset.image s Finset.univ ∈ L
    · have hs0 : s 0 = v := by
        have hmem : s 0 ∈ ({v} : Finset V) :=
          hs.2 (Finset.mem_image_of_mem s (Finset.mem_univ 0))
        exact Finset.mem_singleton.mp hmem
      have hseq : s = fun _ ↦ v := funext fun i ↦ by rw [Fin.eq_zero i, hs0]
      rw [hseq]; exact hxy
    · exact c.1.eq_zero_of_not_mem hs
  · intro m
    let f : RelSimpCochain L ∅ 0 :=
      ⟨fun s ↦ if s 0 = v then m else 0,
       fun s hs ↦ by
         have hne : s 0 ≠ v := fun h ↦ hs ⟨⟨s 0, Finset.mem_image_of_mem s (Finset.mem_univ 0)⟩,
           fun w hw ↦ by
             obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
             rw [Fin.eq_zero i, h]; exact Finset.mem_singleton_self v⟩
         simp [hne],
       fun _ h ↦ h.elim,
       fun s π ↦ by
         have hπ : π = 1 :=
           Equiv.ext fun i ↦ (Fin.eq_zero (π i)).trans (Fin.eq_zero i).symm
         subst hπ; simp; rfl⟩
    have hf_coc : f ∈ relSimpCocycleSubgroup (L := L) isSubcomplex_empty 0 := by
      ext s
      have hnot : ¬ Function.Injective s →
          (relSimpCoboundary isSubcomplex_empty 0 f).1 s = 0 :=
        (relSimpCoboundary isSubcomplex_empty 0 f).eq_zero_of_not_injective
      by_cases hs : Finset.image s Finset.univ ∈ L
      · apply hnot
        intro hinj
        have h0 : s 0 = v := Finset.mem_singleton.mp (hs.2 (Finset.mem_image_of_mem s (by simp)))
        have h1 : s 1 = v := Finset.mem_singleton.mp (hs.2 (Finset.mem_image_of_mem s (by simp)))
        exact absurd (hinj (h0.trans h1.symm)) Fin.zero_ne_one
      · exact (relSimpCoboundary isSubcomplex_empty 0 f).eq_zero_of_not_mem hs
    refine ⟨QuotientAddGroup.mk' (relSimpCoboundarySubgroup hL isSubcomplex_empty 0) ⟨f, hf_coc⟩,
      by simp [ev, f]⟩

/-- On a 0-simplex `{v}`, `RelSimpCohomology { {v} } ∅ (k + 1)` vanishes for all `k`. -/
theorem subsingleton_relSimpCohomology_point_succ {V : Type u} [DecidableEq V] (v : V) (k : ℕ) :
    Subsingleton (RelSimpCohomology (isSubcomplex_simplexSubcomplex ({v} : Finset V))
      isSubcomplex_empty (k + 1)) := by
  refine subsingleton_of_forall_eq 0 fun α ↦ ?_
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective _ α
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  refine ⟨0, ?_⟩
  rw [map_zero]; ext s
  symm
  by_cases hs : Finset.image s Finset.univ ∈ simplexSubcomplex ({v} : Finset V)
  · apply c.1.eq_zero_of_not_injective
    intro hinj
    have h0 : s 0 = v := Finset.mem_singleton.mp (hs.2 (Finset.mem_image_of_mem s (by simp)))
    have h1 : s 1 = v := Finset.mem_singleton.mp (hs.2 (Finset.mem_image_of_mem s (by simp)))
    exact absurd (hinj (h0.trans h1.symm)) Fin.zero_ne_one
  · exact c.1.eq_zero_of_not_mem hs

/-- On a simplex `σ` of cardinality `≥ 2`, `RelSimpCohomology (Δ^d, ∂Δ^d) 0` vanishes. -/
theorem subsingleton_relSimpCohomology_simplex_boundary_zero {V : Type u} [DecidableEq V]
    {σ : Finset V} (hcard : 2 ≤ σ.card) :
    Subsingleton (RelSimpCohomology (isSubcomplex_simplexSubcomplex σ)
      (isSubcomplex_simplexBoundarySubcomplex σ) 0) := by
  refine subsingleton_of_forall_eq 0 fun α ↦ ?_
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective _ α
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, relSimpCoboundarySubgroup,
    AddSubgroup.mem_bot]
  apply Subtype.ext; ext s
  by_cases hs : Finset.image s Finset.univ ∈ simplexSubcomplex σ
  · apply c.1.eq_zero_of_mem
    refine ⟨hs.1, Finset.ssubset_iff_subset_ne.mpr ⟨hs.2, fun heq ↦ ?_⟩⟩
    have hle : (Finset.image s Finset.univ).card ≤ 1 :=
      (Finset.card_image_le).trans (by simp)
    rw [heq] at hle; omega
  · exact c.1.eq_zero_of_not_mem hs

/-- On a simplex `σ` of cardinality `d + 2` (`d ≥ 0`) with horn `Λ = simplexHornSubcomplex σ v₀`,
the relative simplicial cohomology `RelSimpCohomology (Δ^{d+1}, Λ) k` vanishes in ALL degrees! -/
theorem subsingleton_relSimpCohomology_simplex_horn {V : Type u} [DecidableEq V]
    {σ : Finset V} {v₀ : V} (hv₀ : v₀ ∈ σ) (hcard : 2 ≤ σ.card) (k : ℕ) :
    Subsingleton (RelSimpCohomology (isSubcomplex_simplexSubcomplex σ)
      (isSubcomplex_simplexHornSubcomplex σ v₀) k) := by
  classical
  let d := σ.card - 2
  have hσcard : σ.card = d + 2 := by omega
  let τ : Finset V := σ.erase v₀
  have hτcard : τ.card = d + 1 := by rw [Finset.card_erase_of_mem hv₀, hσcard]; omega
  -- Only `σ` and `τ` lie in `simplexSubcomplex σ \ simplexHornSubcomplex σ v₀`!
  have honly : ∀ {ρ : Finset V}, ρ ∈ simplexSubcomplex σ →
      ρ ∉ simplexHornSubcomplex σ v₀ → ρ = σ ∨ ρ = τ := fun {ρ} hρ hnh ↦ by
    by_cases heq : ρ = σ
    · exact Or.inl heq
    · right
      by_contra hne
      exact hnh ⟨hρ.1, Finset.ssubset_iff_subset_ne.mpr ⟨hρ.2, heq⟩, hne⟩
  refine subsingleton_of_forall_eq 0 fun α ↦ ?_
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective _ α
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  by_cases hk_lt : k < d
  · -- Degree `k < d`: every injective `(k + 1)`-tuple has image card `k + 1 < d + 1`, so `c = 0`.
    have hc0 : c.1 = 0 := by
      ext s
      by_cases hs : Finset.image s Finset.univ ∈ simplexSubcomplex σ
      · by_cases hinj : Function.Injective s
        · apply c.1.eq_zero_of_mem
          by_contra hnh
          have hcimg : (Finset.image s Finset.univ).card = k + 1 := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
          rcases honly hs hnh with heq | heq <;> rw [heq] at hcimg <;> omega
        · exact c.1.eq_zero_of_not_injective hinj
      · exact c.1.eq_zero_of_not_mem hs
    have hcz : c = 0 := Subtype.ext hc0
    rw [hcz]; exact (relSimpCoboundarySubgroup _ _ k).zero_mem
  · by_cases hk_d : k = d
    · -- Degree `k = d`: `c` is supported only on `τ`, and `δ c = 0` on `σ` forces `c = 0`!
      subst hk_d
      have hc0 : c.1 = 0 := by
        ext s
        by_cases hs : Finset.image s Finset.univ ∈ simplexSubcomplex σ
        · by_cases hinj : Function.Injective s
          · by_cases hτeq : Finset.image s Finset.univ = τ
            · -- Form `(d + 2)`-tuple `t := Fin.cons v₀ s` whose image is `σ`!
              let t : Fin (d + 2) → V := Fin.cons v₀ s
              have ht_img : Finset.image t Finset.univ = σ := by
                ext x
                simp only [Finset.mem_image, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨i, rfl⟩
                  refine Fin.cases hv₀ (fun j ↦ ?_) i
                  have hj : s j ∈ τ := hτeq ▸ Finset.mem_image_of_mem s (Finset.mem_univ j)
                  exact (Finset.mem_erase.mp hj).2
                · intro hx
                  by_cases hxv : x = v₀
                  · exact ⟨0, hxv.symm⟩
                  · have hxτ : x ∈ Finset.image s Finset.univ := by
                      rw [hτeq]; exact Finset.mem_erase.mpr ⟨hxv, hx⟩
                    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxτ
                    exact ⟨j.succ, rfl⟩
              have hδ0 : (relSimpCoboundary (isSubcomplex_simplexHornSubcomplex σ v₀) d c.1).1 t =
                  0 := congrArg (fun u ↦ u.1 t) c.2
              have ht_mem : Finset.image t Finset.univ ∈ simplexSubcomplex σ :=
                ⟨⟨v₀, ht_img ▸ hv₀⟩, ht_img.subset⟩
              change rawSimpCoboundary (simplexSubcomplex σ) d c.1.1 t = 0 at hδ0
              rw [rawSimpCoboundary_apply_of_mem ht_mem, AlgebraicTopology.rawASCoboundary_def,
                Fin.sum_univ_succ] at hδ0
              have hrest : ∑ i : Fin (d + 1), ((-1 : ℤ) ^ (i.succ : ℕ)) *
                  c.1.1 (t ∘ i.succ.succAbove) = 0 := by
                refine Finset.sum_eq_zero fun i _ ↦ ?_
                have hmem : Finset.image (t ∘ i.succ.succAbove) Finset.univ ∈
                    simplexHornSubcomplex σ v₀ := by
                  refine ⟨Finset.univ_nonempty.image _, ?_, ?_⟩
                  · refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun heq ↦ ?_⟩
                    · exact (image_succAbove_subset t i.succ).trans ht_img.subset
                    · have hle : (Finset.image (t ∘ i.succ.succAbove) Finset.univ).card ≤ d + 1 :=
                        (Finset.card_image_le).trans (by simp)
                      rw [heq] at hle; omega
                  · intro heq
                    have hv_in : v₀ ∈ Finset.image (t ∘ i.succ.succAbove) Finset.univ :=
                      Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩
                    rw [heq] at hv_in
                    exact (Finset.mem_erase.mp hv_in).1 rfl
                rw [c.1.eq_zero_of_mem hmem, mul_zero]
              rw [hrest, add_zero] at hδ0
              have h0 : t ∘ (0 : Fin (d + 2)).succAbove = s := by
                funext j; simp [t]
              rw [h0] at hδ0
              simpa using hδ0
            · apply c.1.eq_zero_of_mem
              by_contra hnh
              have hcimg : (Finset.image s Finset.univ).card = d + 1 := by
                rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
              rcases honly hs hnh with heq | heq
              · rw [heq] at hcimg; omega
              · exact hτeq heq
          · exact c.1.eq_zero_of_not_injective hinj
        · exact c.1.eq_zero_of_not_mem hs
      have hcz : c = 0 := Subtype.ext hc0
      rw [hcz]; exact (relSimpCoboundarySubgroup _ _ d).zero_mem
    · by_cases hk_d1 : k = d + 1
      · -- Degree `k = d + 1`: `c` is supported only on `σ`, explicitly a coboundary on `τ`.
        subst hk_d1
        let eτ := Finset.equivFinOfCardEq hτcard
        let sτ : Fin (d + 1) → V := fun i ↦ (eτ.symm i).1
        have hsτ_inj : Function.Injective sτ := fun i j h ↦
          eτ.symm.injective (Subtype.ext h)
        have hsτ_img : Finset.image sτ Finset.univ = τ := by
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and, sτ]
          exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eτ.symm i).2,
            fun hx ↦ ⟨eτ ⟨x, hx⟩, by simp⟩⟩
        let t₀ : Fin (d + 2) → V := Fin.cons v₀ sτ
        have ht₀_img : Finset.image t₀ Finset.univ = σ := by
          ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, rfl⟩
            refine Fin.cases hv₀ (fun j ↦ ?_) i
            exact (Finset.mem_erase.mp (hsτ_img ▸ Finset.mem_image_of_mem sτ (by simp))).2
          · intro hx
            by_cases hxv : x = v₀
            · exact ⟨0, hxv.symm⟩
            · have hxτ : x ∈ Finset.image sτ Finset.univ := by
                rw [hsτ_img]; exact Finset.mem_erase.mpr ⟨hxv, hx⟩
              obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxτ
              exact ⟨j.succ, rfl⟩
        have ht₀_inj : Function.Injective t₀ := by
          intro i j
          refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
          · intro _; rfl
          · intro hij
            exfalso
            have hj : sτ j' ∈ τ := hsτ_img ▸ Finset.mem_image_of_mem sτ (Finset.mem_univ j')
            exact (Finset.mem_erase.mp hj).1 (by simpa [t₀] using hij.symm)
          · intro hij
            exfalso
            have hi : sτ i' ∈ τ := hsτ_img ▸ Finset.mem_image_of_mem sτ (Finset.mem_univ i')
            exact (Finset.mem_erase.mp hi).1 (by simpa [t₀] using hij)
          · intro hij
            exact congrArg Fin.succ (hsτ_inj (by simpa [t₀] using hij))
        let val : ℤ := c.1.1 t₀
        -- Elementary alternating `d`-cochain on `τ` with value `val` on `sτ`
        let bfun : (Fin (d + 1) → V) → ℤ := fun s ↦
          if h : Function.Injective s ∧ Finset.image s Finset.univ = τ then
            (Equiv.Perm.sign (Classical.choose (exists_perm_of_image_eq hsτ_inj h.1
              (hsτ_img.trans h.2.symm))) : ℤ) * val
          else 0
        have hbfun_alt : ∀ (s : Fin (d + 1) → V) (π : Equiv.Perm (Fin (d + 1))),
            bfun (s ∘ π) = (Equiv.Perm.sign π : ℤ) * bfun s := fun s π ↦ by
          have himg : Finset.image (s ∘ π) Finset.univ = Finset.image s Finset.univ := by
            ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
            exact ⟨fun ⟨j, hj⟩ ↦ ⟨π j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨π.symm j, by simpa using hj⟩⟩
          have hinj_iff : Function.Injective (s ∘ π) ↔ Function.Injective s :=
            ⟨fun h a b hab ↦ by
              have h1 : (s ∘ π) (π.symm a) = (s ∘ π) (π.symm b) := by simpa using hab
              exact π.symm.injective (h h1),
             fun h ↦ h.comp π.injective⟩
          by_cases h : Function.Injective s ∧ Finset.image s Finset.univ = τ
          · have h' : Function.Injective (s ∘ π) ∧ Finset.image (s ∘ π) Finset.univ = τ :=
              ⟨hinj_iff.mpr h.1, himg.trans h.2⟩
            simp only [bfun, h, h']
            let μ₁ := Classical.choose (exists_perm_of_image_eq hsτ_inj h.1
              (hsτ_img.trans h.2.symm))
            let μ₂ := Classical.choose (exists_perm_of_image_eq hsτ_inj h'.1
              (hsτ_img.trans h'.2.symm))
            have hμ₁ : sτ ∘ μ₁ = s :=
              Classical.choose_spec (exists_perm_of_image_eq hsτ_inj h.1 (hsτ_img.trans h.2.symm))
            have hμ₂ : sτ ∘ μ₂ = s ∘ π :=
              Classical.choose_spec (exists_perm_of_image_eq hsτ_inj h'.1
                (hsτ_img.trans h'.2.symm))
            have hμeq : μ₂ = μ₁ * π := by
              refine Equiv.ext fun i ↦ hsτ_inj ?_
              have h1 := congrFun hμ₂ i
              have h2 := congrFun hμ₁ (π i)
              simp only [Function.comp_apply, Equiv.Perm.mul_apply] at h1 h2 ⊢
              exact h1.trans h2.symm
            change (Equiv.Perm.sign μ₂ : ℤ) * val =
              (Equiv.Perm.sign π : ℤ) * ((Equiv.Perm.sign μ₁ : ℤ) * val)
            rw [hμeq, map_mul, Units.val_mul]; ring
          · have h' : ¬ (Function.Injective (s ∘ π) ∧ Finset.image (s ∘ π) Finset.univ = τ) :=
              fun ⟨h1, h2⟩ ↦ h ⟨hinj_iff.mp h1, himg ▸ h2⟩
            simp only [bfun, h, h', ↓reduceDIte, mul_zero]
        have hbfun_sτ : bfun sτ = val := by
          have h : Function.Injective sτ ∧ Finset.image sτ Finset.univ = τ := ⟨hsτ_inj, hsτ_img⟩
          simp only [bfun, h]
          let μ := Classical.choose (exists_perm_of_image_eq hsτ_inj h.1
            (hsτ_img.trans h.2.symm))
          have hμ : sτ ∘ μ = sτ :=
            Classical.choose_spec (exists_perm_of_image_eq hsτ_inj h.1 (hsτ_img.trans h.2.symm))
          have hμ1 : μ = 1 := Equiv.ext fun i ↦ hsτ_inj (congrFun hμ i)
          change (Equiv.Perm.sign μ : ℤ) * val = val
          rw [hμ1, map_one, Units.val_one, one_mul]
        let b : RelSimpCochain (simplexSubcomplex σ) (simplexHornSubcomplex σ v₀) d :=
          ⟨bfun,
           fun s hs ↦ by
             simp only [bfun, dite_eq_right_iff]
             rintro ⟨_, hτ⟩
             exact (hs ⟨⟨s 0, Finset.mem_image_of_mem s (by simp)⟩,
               hτ ▸ Finset.erase_subset v₀ σ⟩).elim,
           fun s hs ↦ by
             simp only [bfun, dite_eq_right_iff]
             rintro ⟨_, hτ⟩
             exact (hs.2.2 hτ).elim,
           hbfun_alt⟩
        refine ⟨b, ?_⟩
        ext s
        by_cases hs : Finset.image s Finset.univ ∈ simplexSubcomplex σ
        · by_cases hinj : Function.Injective s
          · have hcimg : (Finset.image s Finset.univ).card = d + 2 := by
              rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
            have hseq : Finset.image s Finset.univ = σ :=
              Finset.eq_of_subset_of_card_le hs.2 (by omega)
            obtain ⟨π, hπ⟩ := exists_perm_of_image_eq ht₀_inj hinj (ht₀_img.trans hseq.symm)
            rw [← hπ, (relSimpCoboundary _ d b).comp_perm t₀ π, c.1.comp_perm t₀ π]
            congr 1
            change rawSimpCoboundary (simplexSubcomplex σ) d bfun t₀ = val
            have ht₀_mem : Finset.image t₀ Finset.univ ∈ simplexSubcomplex σ :=
              ⟨⟨v₀, ht₀_img ▸ hv₀⟩, ht₀_img.subset⟩
            rw [rawSimpCoboundary_apply_of_mem ht₀_mem,
              AlgebraicTopology.rawASCoboundary_def, Fin.sum_univ_succ]
            have hrest : ∑ i : Fin (d + 1), ((-1 : ℤ) ^ (i.succ : ℕ)) *
                bfun (t₀ ∘ i.succ.succAbove) = 0 := by
              refine Finset.sum_eq_zero fun i _ ↦ ?_
              have hne : Finset.image (t₀ ∘ i.succ.succAbove) Finset.univ ≠ τ := fun heq ↦ by
                have hv_in : v₀ ∈ Finset.image (t₀ ∘ i.succ.succAbove) Finset.univ :=
                  Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩
                rw [heq] at hv_in
                exact (Finset.mem_erase.mp hv_in).1 rfl
              simp [bfun, hne]
            rw [hrest, add_zero]
            have h0 : t₀ ∘ (0 : Fin (d + 2)).succAbove = sτ := by
              funext j; simp [t₀]
            rw [h0, hbfun_sτ]; simp
          · rw [(relSimpCoboundary _ d b).eq_zero_of_not_injective hinj,
              c.1.eq_zero_of_not_injective hinj]
        · rw [(relSimpCoboundary _ d b).eq_zero_of_not_mem hs, c.1.eq_zero_of_not_mem hs]
      · -- Degree `k ≥ d + 2`: every injective `(k + 1)`-tuple exceeds `σ.card`, so `c = 0`.
        have hc0 : c.1 = 0 := by
          ext s
          by_cases hs : Finset.image s Finset.univ ∈ simplexSubcomplex σ
          · apply c.1.eq_zero_of_not_injective
            intro hinj
            have hle := Finset.card_le_card hs.2
            rw [Finset.card_image_of_injective _ hinj, Finset.card_fin] at hle
            omega
          · exact c.1.eq_zero_of_not_mem hs
        have hcz : c = 0 := Subtype.ext hc0
        rw [hcz]; exact (relSimpCoboundarySubgroup _ _ k).zero_mem

end BaseSimplexComputations

/-! ### 4. Compactly Supported Alternating Simplicial Cohomology -/

section CompactSimpCohomology

/-- Finitely supported alternating simplicial `k`-cochains on a subcomplex `K`: alternating
`ℤ`-valued functions on `Fin (k + 1) → V` supported on a finite subset of `K`. -/
@[expose] def compactSimpCochainSubgroup {V : Type u} [DecidableEq V] (K : Set (Finset V)) (k : ℕ) :
    AddSubgroup ((Fin (k + 1) → V) → ℤ) where
  carrier := {f | (∀ s, Finset.image s Finset.univ ∉ K → f s = 0) ∧
    (∀ s (π : Equiv.Perm (Fin (k + 1))), f (s ∘ π) = (Equiv.Perm.sign π : ℤ) * f s) ∧
    ∃ S : Finset (Finset V), ∀ s, Finset.image s Finset.univ ∉ S → f s = 0}
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ _ ↦ by simp, ∅, fun _ _ ↦ rfl⟩
  add_mem' := fun {f g} hf hg ↦ by
    obtain ⟨Sf, hSf⟩ := hf.2.2
    obtain ⟨Sg, hSg⟩ := hg.2.2
    exact ⟨fun s hs ↦ by simp [hf.1 s hs, hg.1 s hs],
      fun s π ↦ by simp [hf.2.1 s π, hg.2.1 s π, mul_add],
      Sf ∪ Sg, fun s hs ↦ by
        simp [hSf s (fun h ↦ hs (Finset.mem_union_left _ h)),
          hSg s (fun h ↦ hs (Finset.mem_union_right _ h))]⟩
  neg_mem' := fun {f} hf ↦ by
    obtain ⟨Sf, hSf⟩ := hf.2.2
    exact ⟨fun s hs ↦ by simp [hf.1 s hs], fun s π ↦ by simp [hf.2.1 s π],
      Sf, fun s hs ↦ by simp [hSf s hs]⟩

/-- The additive group of compactly supported alternating simplicial `k`-cochains on `K`. -/
abbrev CompactSimpCochain {V : Type u} [DecidableEq V] (K : Set (Finset V)) (k : ℕ) : Type u :=
  compactSimpCochainSubgroup K k

/-- Coboundary on `CompactSimpCochain K k`, assuming every vertex lies in only finitely many
simplices of `K` (local finiteness). -/
@[expose] noncomputable def compactSimpCoboundary {V : Type u} [DecidableEq V] {K : Set (Finset V)}
    (hfin : ∀ v : V, {τ ∈ K | v ∈ τ}.Finite) (k : ℕ) :
    CompactSimpCochain K k →+ CompactSimpCochain K (k + 1) where
  toFun f := ⟨rawSimpCoboundary K k f.1, by
    classical
    refine ⟨fun s hs ↦ rawSimpCoboundary_apply_of_not_mem hs, fun s π ↦ ?_, ?_⟩
    · have himg : Finset.image (s ∘ π) Finset.univ = Finset.image s Finset.univ := by
        ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
        exact ⟨fun ⟨j, hj⟩ ↦ ⟨π j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨π.symm j, by simpa using hj⟩⟩
      by_cases hsK : Finset.image s Finset.univ ∈ K
      · rw [rawSimpCoboundary_apply_of_mem (himg ▸ hsK), rawSimpCoboundary_apply_of_mem hsK]
        exact rawASCoboundary_comp_perm k f.1 f.2.2.1 s π
      · rw [rawSimpCoboundary_apply_of_not_mem (himg ▸ hsK),
          rawSimpCoboundary_apply_of_not_mem hsK, mul_zero]
    · obtain ⟨Sf, hSf⟩ := f.2.2.2
      let verts : Finset V := Sf.biUnion id
      let starFin : Finset (Finset V) := verts.biUnion fun v ↦ (hfin v).toFinset
      refine ⟨starFin, fun s hs ↦ ?_⟩
      by_cases hsK : Finset.image s Finset.univ ∈ K
      · rw [rawSimpCoboundary_apply_of_mem hsK, AlgebraicTopology.rawASCoboundary_def]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hnotSf : Finset.image (s ∘ i.succAbove) Finset.univ ∉ Sf := fun hmem ↦ by
          have hv : s (i.succAbove 0) ∈ verts :=
            Finset.mem_biUnion.mpr ⟨_, hmem, Finset.mem_image_of_mem (s ∘ i.succAbove) (by simp)⟩
          have hτ_in : Finset.image s Finset.univ ∈ starFin :=
            Finset.mem_biUnion.mpr ⟨s (i.succAbove 0), hv,
              (hfin _).mem_toFinset.mpr ⟨hsK, Finset.mem_image_of_mem s (Finset.mem_univ _)⟩⟩
          exact hs hτ_in
        rw [hSf _ hnotSf, mul_zero]
      · exact rawSimpCoboundary_apply_of_not_mem hsK⟩
  map_zero' := by
    ext s
    change rawSimpCoboundary K k 0 s = 0
    by_cases hs : Finset.image s Finset.univ ∈ K
    · rw [rawSimpCoboundary_apply_of_mem hs]; simp [AlgebraicTopology.rawASCoboundary_def]
    · exact rawSimpCoboundary_apply_of_not_mem hs
  map_add' f g := by
    ext s
    change rawSimpCoboundary K k (f.1 + g.1) s =
      rawSimpCoboundary K k f.1 s + rawSimpCoboundary K k g.1 s
    by_cases hs : Finset.image s Finset.univ ∈ K
    · rw [rawSimpCoboundary_apply_of_mem hs, rawSimpCoboundary_apply_of_mem hs,
        rawSimpCoboundary_apply_of_mem hs]
      simp [AlgebraicTopology.rawASCoboundary_def, mul_add, Finset.sum_add_distrib]
    · simp [rawSimpCoboundary_apply_of_not_mem hs]

theorem compactSimpCoboundary_comp_coboundary {V : Type u} [DecidableEq V] {K : Set (Finset V)}
    (hK : IsSubcomplex K) (hfin : ∀ v : V, {τ ∈ K | v ∈ τ}.Finite) (k : ℕ)
    (f : CompactSimpCochain K k) :
    compactSimpCoboundary hfin (k + 1) (compactSimpCoboundary hfin k f) = 0 := by
  ext s
  by_cases hs : Finset.image s Finset.univ ∈ K
  · change rawSimpCoboundary K (k + 1) (rawSimpCoboundary K k f.1) s = 0
    rw [rawSimpCoboundary_apply_of_mem hs]
    have heq : AlgebraicTopology.rawASCoboundary (k + 1) (rawSimpCoboundary K k f.1) s =
        AlgebraicTopology.rawASCoboundary (k + 1) (AlgebraicTopology.rawASCoboundary k f.1) s := by
      simp only [AlgebraicTopology.rawASCoboundary_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      have hface : Finset.image (s ∘ i.succAbove) Finset.univ ∈ K :=
        hK.subset_mem hs (image_succAbove_subset s i) (Finset.univ_nonempty.image _)
      exact rawSimpCoboundary_apply_of_mem hface
    rw [heq, AlgebraicTopology.rawASCoboundary_comp_rawASCoboundary]; rfl
  · exact rawSimpCoboundary_apply_of_not_mem hs

/-- Compactly supported simplicial cocycles. -/
@[expose] noncomputable def compactSimpCocycleSubgroup {V : Type u} [DecidableEq V]
    {K : Set (Finset V)} (hfin : ∀ v : V, {τ ∈ K | v ∈ τ}.Finite) (k : ℕ) :
    AddSubgroup (CompactSimpCochain K k) :=
  (compactSimpCoboundary hfin k).ker

/-- Compactly supported simplicial coboundaries. -/
@[expose] noncomputable def compactSimpCoboundarySubgroup {V : Type u} [DecidableEq V]
    {K : Set (Finset V)} (_hK : IsSubcomplex K) (hfin : ∀ v : V, {τ ∈ K | v ∈ τ}.Finite) :
    (k : ℕ) → AddSubgroup (compactSimpCocycleSubgroup hfin k)
  | 0 => ⊥
  | k + 1 =>
    { carrier := {c | ∃ b : CompactSimpCochain K k, compactSimpCoboundary hfin k b = c.1}
      zero_mem' := ⟨0, map_zero _⟩
      add_mem' := fun ⟨b₁, h₁⟩ ⟨b₂, h₂⟩ ↦ ⟨b₁ + b₂, by rw [map_add, h₁, h₂]; rfl⟩
      neg_mem' := fun ⟨b, h⟩ ↦ ⟨-b, by rw [map_neg, h]; rfl⟩ }

/-- Compactly supported alternating integral simplicial cohomology `H^k_c(K; ℤ)`. -/
abbrev CompactSimpCohomology {V : Type u} [DecidableEq V] {K : Set (Finset V)}
    (hK : IsSubcomplex K) (hfin : ∀ v : V, {τ ∈ K | v ∈ τ}.Finite) (k : ℕ) : Type u :=
  compactSimpCocycleSubgroup hfin k ⧸ compactSimpCoboundarySubgroup hK hfin k

/-- Inclusion of `RelSimpCochain L (combBoundary K L) k` into `CompactSimpCochain K k` for a
finite subcomplex `L ⊆ K`, commuting strictly with coboundaries. -/
@[expose] noncomputable def relSimpToCompact {V : Type u} [DecidableEq V]
    {K L : Set (Finset V)} (hLK : L ⊆ K) (hLfin : L.Finite) (k : ℕ) :
    RelSimpCochain L (combBoundary K L) k →+ CompactSimpCochain K k where
  toFun f := ⟨f.1, fun _s hs ↦ f.eq_zero_of_not_mem (fun hL ↦ hs (hLK hL)), f.comp_perm,
    hLfin.toFinset, fun _s hs ↦ f.eq_zero_of_not_mem (fun hL ↦ hs (hLfin.mem_toFinset.mpr hL))⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem compactSimpCoboundary_relSimpToCompact {V : Type u} [DecidableEq V]
    {K L : Set (Finset V)} (hL : IsSubcomplex L) (hLK : L ⊆ K) (hLfin : L.Finite)
    (hfin : ∀ v : V, {τ ∈ K | v ∈ τ}.Finite) (k : ℕ)
    (f : RelSimpCochain L (combBoundary K L) k) :
    compactSimpCoboundary hfin k (relSimpToCompact hLK hLfin k f) =
      relSimpToCompact hLK hLfin (k + 1)
        (relSimpCoboundary (isSubcomplex_combBoundary hL) k f) := by
  ext s
  change rawSimpCoboundary K k f.1 s = rawSimpCoboundary L k f.1 s
  by_cases hsL : Finset.image s Finset.univ ∈ L
  · rw [rawSimpCoboundary_apply_of_mem (hLK hsL), rawSimpCoboundary_apply_of_mem hsL]
  · rw [rawSimpCoboundary_apply_of_not_mem hsL]
    by_cases hsK : Finset.image s Finset.univ ∈ K
    · rw [rawSimpCoboundary_apply_of_mem hsK, AlgebraicTopology.rawASCoboundary_def]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hfL : Finset.image (s ∘ i.succAbove) Finset.univ ∈ L
      · have hbd : Finset.image (s ∘ i.succAbove) Finset.univ ∈ combBoundary K L :=
          ⟨hfL, Finset.image s Finset.univ, hsK, hsL, image_succAbove_subset s i⟩
        rw [f.eq_zero_of_mem hbd, mul_zero]
      · rw [f.eq_zero_of_not_mem hfL, mul_zero]
    · exact rawSimpCoboundary_apply_of_not_mem hsK

end CompactSimpCohomology

/-! ### 5. Algebraic Five Lemma for Additive Commutative Groups -/

section FiveLemma

/-- **Algebraic Five Lemma** for additive groups: if two 5-term exact rows are connected by a
commutative ladder whose 1st, 2nd, 4th, and 5th vertical maps are bijective, then the middle
vertical map `f₃` is bijective. -/
theorem five_lemma_bijective
    {A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ : Type*}
    [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup A₃] [AddCommGroup A₄] [AddCommGroup A₅]
    [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup B₃] [AddCommGroup B₄] [AddCommGroup B₅]
    {a₁ : A₁ →+ A₂} {a₂ : A₂ →+ A₃} {a₃ : A₃ →+ A₄} {a₄ : A₄ →+ A₅}
    {b₁ : B₁ →+ B₂} {b₂ : B₂ →+ B₃} {b₃ : B₃ →+ B₄} {b₄ : B₄ →+ B₅}
    {f₁ : A₁ →+ B₁} {f₂ : A₂ →+ B₂} {f₃ : A₃ →+ B₃} {f₄ : A₄ →+ B₄} {f₅ : A₅ →+ B₅}
    (ha₂ : ∀ x, a₂ x = 0 ↔ ∃ y, a₁ y = x)
    (ha₃ : ∀ x, a₃ x = 0 ↔ ∃ y, a₂ y = x)
    (ha₄ : ∀ x, a₄ x = 0 ↔ ∃ y, a₃ y = x)
    (hb₂ : ∀ x, b₂ x = 0 ↔ ∃ y, b₁ y = x)
    (hb₃ : ∀ x, b₃ x = 0 ↔ ∃ y, b₂ y = x)
    (hb₄ : ∀ x, b₄ x = 0 ↔ ∃ y, b₃ y = x)
    (hc₁ : ∀ x, f₂ (a₁ x) = b₁ (f₁ x))
    (hc₂ : ∀ x, f₃ (a₂ x) = b₂ (f₂ x))
    (hc₃ : ∀ x, f₄ (a₃ x) = b₃ (f₃ x))
    (hc₄ : ∀ x, f₅ (a₄ x) = b₄ (f₄ x))
    (hf₁ : Function.Surjective f₁)
    (hf₂ : Function.Bijective f₂)
    (hf₄ : Function.Bijective f₄)
    (hf₅ : Function.Injective f₅) :
    Function.Bijective f₃ := by
  constructor
  · -- Injectivity (Four Lemma I)
    intro x y hxy
    rw [← sub_eq_zero, ← map_sub] at hxy
    rw [← sub_eq_zero]
    set z := x - y
    have h4 : f₄ (a₃ z) = 0 := by rw [hc₃, hxy, map_zero]
    have ha3z : a₃ z = 0 := hf₄.1 (h4.trans (map_zero f₄).symm)
    obtain ⟨w, hw⟩ := (ha₃ z).mp ha3z
    rw [← hw] at hxy ⊢
    have hb2 : b₂ (f₂ w) = 0 := by rw [← hc₂, hxy]
    obtain ⟨u, hu⟩ := (hb₂ (f₂ w)).mp hb2
    obtain ⟨v, rfl⟩ := hf₁ u
    have hfw : f₂ (a₁ v) = f₂ w := (hc₁ v).trans hu
    have hav : a₁ v = w := hf₂.1 hfw
    exact (ha₂ w).mpr ⟨v, hav⟩
  · -- Surjectivity (Four Lemma II)
    intro y
    obtain ⟨u, hu⟩ := hf₄.2 (b₃ y)
    have h5 : f₅ (a₄ u) = 0 := by
      rw [hc₄, hu]
      exact (hb₄ (b₃ y)).mpr ⟨y, rfl⟩
    have ha4u : a₄ u = 0 := hf₅ (h5.trans (map_zero f₅).symm)
    obtain ⟨x₁, hx₁⟩ := (ha₄ u).mp ha4u
    have hb3 : b₃ (y - f₃ x₁) = 0 := by
      rw [map_sub, ← hc₃, hx₁, hu, sub_self]
    obtain ⟨v, hv⟩ := (hb₃ _).mp hb3
    obtain ⟨w, rfl⟩ := hf₂.2 v
    refine ⟨x₁ + a₂ w, ?_⟩
    rw [map_add, hc₂, hv, add_sub_cancel]

end FiveLemma

end PaperLib
