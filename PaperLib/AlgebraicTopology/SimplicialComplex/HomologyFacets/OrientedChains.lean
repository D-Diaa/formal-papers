/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialComplex.HomologyFacets.ChainNaturality

/-!
# Order-Free Oriented Simplicial Chains

This module defines an order-free model `PreAbstractSimplicialComplex.OrientedSimplicialChain K R n`
of the simplicial `n`-chain module for an arbitrary `PreAbstractSimplicialComplex ι` and coefficient
ring `R`, requiring **no `[LinearOrder ι]`** (and no `[DecidableEq ι]` on the vertex type).

Chains are alternating finitely supported functions on injective `(n + 1)`-tuples of vertices
spanning a face of `K` (`PreAbstractSimplicialComplex.SimplexTuple`). The module provides:

- oriented simplex generators `PreAbstractSimplicialComplex.OrientedSimplicialChain.simplex`,
- functorial pushforwards `PreAbstractSimplicialComplex.OrientedSimplicialChain.map` along arbitrary
  simplicial maps over any coefficient ring `R` (without dividing by `(n + 1)!`),
- the order-free boundary `PreAbstractSimplicialComplex.OrientedSimplicialChain.boundary`
  with `∂ ∘ ∂ = 0` and naturality with respect to `map`,
- face-span submodules `PreAbstractSimplicialComplex.OrientedSimplicialChain.spanFaces` with
  membership characterization,
- the resulting chain complex `PreAbstractSimplicialComplex.orientedSimplicialChainComplex` and its
  natural linear equivalence `PreAbstractSimplicialComplex.orientedSimplicialChainEquivOrdered` with
  `TauCeti.OrderedSimplicialChain` whenever `ι` is linearly ordered.

## Main declarations

- `PreAbstractSimplicialComplex.SimplexTuple`,
  `PreAbstractSimplicialComplex.OrientedSimplicialChain`:
  injective simplex tuples and alternating simplicial `n`-chains without vertex ordering.
- `PreAbstractSimplicialComplex.OrientedSimplicialChain.simplex`:
  oriented generator of a tuple, with `simplex_comp_perm`, `simplex_eq_zero_of_not_injective`,
  `simplex_eq_zero_of_image_notMem`, and `simplex_apply_self`.
- `PreAbstractSimplicialComplex.OrientedSimplicialChain.map`,
  `PreAbstractSimplicialComplex.OrientedSimplicialChain.boundary`,
  `PreAbstractSimplicialComplex.OrientedSimplicialChain.spanFaces`:
  functorial pushforwards, order-free boundary operator, and face-span submodules.
- `PreAbstractSimplicialComplex.orientedSimplicialChainComplex`,
  `PreAbstractSimplicialComplex.orientedSimplicialChainComplexMap`,
  `PreAbstractSimplicialComplex.orientedSimplicialChainEquivOrdered`,
  `PreAbstractSimplicialComplex.orientedSimplicialChainComplexIsoOrdered`:
  the order-free chain complex and its natural equivalence with `TauCeti.OrderedSimplicialChain`.
- `PreAbstractSimplicialComplex.orientedSimplicialChain_finThree_witnesses`,
  `PreAbstractSimplicialComplex.orientedSimplicialChain_finThree_boundary_and_bridge`:
  non-degenerate witnesses on `Fin 3`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Finsupp TauCeti Equiv.Perm

universe u v

namespace PreAbstractSimplicialComplex

section OrientedChains

/-- An injective `(n + 1)`-tuple of vertices whose image is a face of a pre-abstract simplicial
complex `K`. Requires neither a linear order nor decidable equality on `ι`. -/
abbrev SimplexTuple {ι : Type u} (K : PreAbstractSimplicialComplex ι) (n : ℕ) :=
  {v : Fin (n + 1) → ι //
    Function.Injective v ∧ (let _ := Classical.decEq ι; Finset.univ.image v) ∈ K}

namespace SimplexTuple

variable {ι : Type u} {K : PreAbstractSimplicialComplex ι} {n : ℕ}

/-- Construct a `SimplexTuple` using an ambient `[DecidableEq ι]` instance. -/
def mk' [DecidableEq ι] (v : Fin (n + 1) → ι) (hv : Function.Injective v)
    (hmem : Finset.univ.image v ∈ K) : SimplexTuple K n :=
  ⟨v, hv, by convert hmem⟩

/-- The underlying vertex tuple is injective. -/
theorem injective (v : SimplexTuple K n) : Function.Injective v.1 := v.2.1

/-- Under an ambient `[DecidableEq ι]`, the vertex image of a `SimplexTuple` is a face of `K`. -/
@[simp]
theorem image_mem [DecidableEq ι] (v : SimplexTuple K n) : Finset.univ.image v.1 ∈ K := by
  convert v.2.2

/-- The vertex set of a `SimplexTuple` as a `Finset.map` is a face of `K`, requiring no
`DecidableEq ι`. -/
theorem map_mem (v : SimplexTuple K n) : Finset.univ.map ⟨v.1, v.2.1⟩ ∈ K := by
  let _ := Classical.decEq ι
  simp [Finset.map_eq_image]

private lemma image_comp_perm [DecidableEq ι] {m : ℕ} (v : Fin m → ι) (σ : Equiv.Perm (Fin m)) :
    Finset.univ.image (v ∘ σ) = Finset.univ.image v := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨σ k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨σ.symm k, by simpa using hk⟩⟩

/-- Permute the entries of a `SimplexTuple` by `σ : Equiv.Perm (Fin (n + 1))`. -/
def compPerm (v : SimplexTuple K n) (σ : Equiv.Perm (Fin (n + 1))) : SimplexTuple K n :=
  ⟨v.1 ∘ σ, v.2.1.comp σ.injective, by
    let _ := Classical.decEq ι
    rw [image_comp_perm]
    exact v.2.2⟩

/-- Definitional equation for `PreAbstractSimplicialComplex.SimplexTuple.compPerm`. -/
theorem compPerm_def (v : SimplexTuple K n) (σ : Equiv.Perm (Fin (n + 1))) :
    v.compPerm σ = ⟨v.1 ∘ σ, v.2.1.comp σ.injective, (v.compPerm σ).2.2⟩ :=
  rfl

@[simp, grind =]
theorem compPerm_coe (v : SimplexTuple K n) (σ : Equiv.Perm (Fin (n + 1))) :
    (v.compPerm σ).1 = v.1 ∘ σ :=
  rfl

@[simp]
theorem compPerm_one (v : SimplexTuple K n) : v.compPerm 1 = v := by
  apply Subtype.ext
  rfl

@[simp]
theorem compPerm_mul (v : SimplexTuple K n) (σ τ : Equiv.Perm (Fin (n + 1))) :
    (v.compPerm σ).compPerm τ = v.compPerm (σ * τ) := by
  apply Subtype.ext
  rfl

theorem compPerm_injective (σ : Equiv.Perm (Fin (n + 1))) :
    Function.Injective (fun v : SimplexTuple K n ↦ v.compPerm σ) := by
  intro u w h
  apply Subtype.ext
  funext k
  have h' := congrFun (congrArg Subtype.val h) (σ.symm k)
  simpa using h'

/-- Delete the `j`-th vertex from a `SimplexTuple K (n + 1)`. -/
def face (v : SimplexTuple K (n + 1)) (j : Fin (n + 2)) : SimplexTuple K n :=
  ⟨v.1 ∘ j.succAbove, v.2.1.comp Fin.succAbove_right_injective, by
    let _ := Classical.decEq ι
    refine K.isRelLowerSet_faces.mem_of_le v.2.2 ?_
      (Finset.image_nonempty.mpr Finset.univ_nonempty)
    intro x hx
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image_of_mem v.1 (Finset.mem_univ _)⟩

@[simp, grind =]
theorem face_coe (v : SimplexTuple K (n + 1)) (j : Fin (n + 2)) :
    (v.face j).1 = v.1 ∘ j.succAbove :=
  rfl

/-- Two `SimplexTuple`s with the same underlying image finset differ by a permutation. -/
theorem exists_perm_eq_of_image_eq [DecidableEq ι] {u w : SimplexTuple K n}
    (h : Finset.univ.image u.1 = Finset.univ.image w.1) :
    ∃ σ : Equiv.Perm (Fin (n + 1)), w = u.compPerm σ := by
  have hrange : Set.range u.1 = Set.range w.1 := by
    have hs := congrArg (fun s : Finset ι ↦ (s : Set ι)) h
    simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hs
  let eu : Fin (n + 1) ≃ Set.range u.1 :=
    Equiv.ofBijective (fun i ↦ ⟨u.1 i, i, rfl⟩)
      ⟨fun _ _ hij ↦ u.2.1 (congrArg Subtype.val hij), fun ⟨_, i, hi⟩ ↦ ⟨i, Subtype.ext hi⟩⟩
  let f : Fin (n + 1) → Fin (n + 1) := fun i ↦
    eu.symm ⟨w.1 i, hrange ▸ Set.mem_range_self i⟩
  have hf_eq (i : Fin (n + 1)) : u.1 (f i) = w.1 i :=
    congrArg Subtype.val (eu.apply_symm_apply ⟨w.1 i, hrange ▸ Set.mem_range_self i⟩)
  have hf_inj : Function.Injective f := fun i j hij ↦
    w.2.1 ((hf_eq i).symm.trans ((congrArg u.1 hij).trans (hf_eq j)))
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩
  refine ⟨Equiv.ofBijective f hf_bij, Subtype.ext (funext fun i ↦ (hf_eq i).symm)⟩

end SimplexTuple

/-- The module of order-free oriented simplicial `n`-chains on `K` with coefficients in `R`:
alternating finitely supported functions on injective `(n + 1)`-tuples spanning a face of `K`.
Requires no linear order on the vertex type `ι`. -/
def OrientedSimplicialChain {ι : Type u} (K : PreAbstractSimplicialComplex ι)
    (R : Type v) [Ring R] (n : ℕ) : Submodule R (SimplexTuple K n →₀ R) where
  carrier := {f | ∀ (v : SimplexTuple K n) (σ : Equiv.Perm (Fin (n + 1))),
    f (v.compPerm σ) = (Equiv.Perm.sign σ : ℤ) • f v}
  add_mem' ha hb v σ := by
    simp only [Finsupp.add_apply, ha v σ, hb v σ, smul_add]
  zero_mem' v σ := by
    simp only [Finsupp.zero_apply, smul_zero]
  smul_mem' r f hf v σ := by
    simp only [Finsupp.smul_apply, smul_eq_mul, hf v σ]
    exact (AddMonoidHom.mulLeft r).map_zsmul (Equiv.Perm.sign σ : ℤ) (f v)

namespace OrientedSimplicialChain

section Helpers

variable {ι : Type u} {K : PreAbstractSimplicialComplex ι} {R : Type v} [Ring R] {n : ℕ}

/-- Definitional characterization of `PreAbstractSimplicialComplex.OrientedSimplicialChain`. -/
theorem mem_iff {f : SimplexTuple K n →₀ R} :
    f ∈ OrientedSimplicialChain K R n ↔
      ∀ (v : SimplexTuple K n) (σ : Equiv.Perm (Fin (n + 1))),
        f (v.compPerm σ) = (Equiv.Perm.sign σ : ℤ) • f v :=
  Iff.rfl

@[ext]
theorem ext {c d : OrientedSimplicialChain K R n} (h : ∀ v : SimplexTuple K n, c.1 v = d.1 v) :
    c = d :=
  Subtype.ext (Finsupp.ext h)

@[simp]
theorem apply_compPerm (c : OrientedSimplicialChain K R n) (v : SimplexTuple K n)
    (σ : Equiv.Perm (Fin (n + 1))) :
    c.1 (v.compPerm σ) = (Equiv.Perm.sign σ : ℤ) • c.1 v :=
  c.2 v σ

/-- The alternating sum over permutations of a `SimplexTuple` belongs to
`OrientedSimplicialChain K R n`. -/
lemma simplex_mem_oriented (v : SimplexTuple K n) :
    (∑ σ : Equiv.Perm (Fin (n + 1)),
        (Equiv.Perm.sign σ : ℤ) • Finsupp.single (v.compPerm σ) (1 : R)) ∈
      OrientedSimplicialChain K R n := by
  intro w τ
  rw [Finsupp.finsetSum_apply, Finsupp.finsetSum_apply, Finset.smul_sum]
  refine (Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ ↦ ?_).symm
  simp only [Equiv.coe_mulRight, Finsupp.smul_apply, Equiv.Perm.sign_mul, Units.val_mul]
  rw [← SimplexTuple.compPerm_mul, mul_smul, smul_comm (Equiv.Perm.sign τ : ℤ)]
  have hsing :
      Finsupp.single (v.compPerm σ) (1 : R) w =
        Finsupp.single ((v.compPerm σ).compPerm τ) (1 : R) (w.compPerm τ) := by
    classical
    simp only [Finsupp.single_apply, (SimplexTuple.compPerm_injective τ).eq_iff]
  rw [hsing]

end Helpers

section SimplexDef

attribute [local instance] Classical.decEq Classical.propDecidable

variable {ι : Type u} (K : PreAbstractSimplicialComplex ι) (R : Type v) [Ring R] {n : ℕ}

/-- The oriented simplicial `n`-chain determined by a vertex tuple `v : Fin (n + 1) → ι`.
It is `0` if `v` repeats a vertex or does not span a face of `K`; otherwise it is the alternating
generator supported on permutations of `v`, with value `1` at `v`. -/
def simplex (v : Fin (n + 1) → ι) : OrientedSimplicialChain K R n :=
  if hv : Function.Injective v ∧ Finset.univ.image v ∈ K then
    ⟨∑ σ : Equiv.Perm (Fin (n + 1)),
      (Equiv.Perm.sign σ : ℤ) • Finsupp.single (SimplexTuple.compPerm ⟨v, hv⟩ σ) (1 : R),
      simplex_mem_oriented ⟨v, hv⟩⟩
  else 0

variable {K R}

/-- Definitional formula for `PreAbstractSimplicialComplex.OrientedSimplicialChain.simplex`. -/
theorem simplex_def (v : Fin (n + 1) → ι) :
    simplex K R v =
      if hv : Function.Injective v ∧ Finset.univ.image v ∈ K then
        ⟨∑ σ : Equiv.Perm (Fin (n + 1)),
          (Equiv.Perm.sign σ : ℤ) • Finsupp.single (SimplexTuple.compPerm ⟨v, hv⟩ σ) (1 : R),
          simplex_mem_oriented ⟨v, hv⟩⟩
      else 0 :=
  rfl

private theorem simplex_of_mem {v : Fin (n + 1) → ι}
    (hv : Function.Injective v ∧ Finset.univ.image v ∈ K) :
    (simplex K R v).1 =
      ∑ σ : Equiv.Perm (Fin (n + 1)),
        (Equiv.Perm.sign σ : ℤ) • Finsupp.single (SimplexTuple.compPerm ⟨v, hv⟩ σ) (1 : R) := by
  rw [simplex_def, dite_eq_left hv]

/-- The oriented chain of a tuple with a repeated vertex vanishes. -/
@[simp]
theorem simplex_eq_zero_of_not_injective {v : Fin (n + 1) → ι} (hv : ¬ Function.Injective v) :
    simplex K R v = 0 := by
  rw [simplex_def, dite_eq_right fun h ↦ hv h.1]

/-- Evaluating the oriented generator of `v` at `v` itself gives `1`. -/
@[simp]
theorem simplex_apply_self (v : SimplexTuple K n) : (simplex K R v.1).1 v = 1 := by
  rw [simplex_of_mem v.2, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin (n + 1)))]
  · simp
  · intro σ _ hσ
    have hne : SimplexTuple.compPerm v σ ≠ v := by
      intro heq
      apply hσ
      refine Equiv.ext fun k ↦ ?_
      exact v.2.1 (congrFun (congrArg Subtype.val heq) k)
    simp [hne]
  · simp

end SimplexDef

section Simplex

variable {ι : Type u} {K : PreAbstractSimplicialComplex ι} {R : Type v} [Ring R] {n : ℕ}

/-- The oriented chain of a tuple whose vertices do not span a face of `K` vanishes. -/
@[simp]
theorem simplex_eq_zero_of_image_notMem [DecidableEq ι] {v : Fin (n + 1) → ι}
    (hv : Finset.univ.image v ∉ K) :
    simplex K R v = 0 := by
  classical
  rw [simplex_def, dite_eq_right fun h ↦ hv (by convert h.2)]

/-- Evaluating the oriented generator of `v` at a `SimplexTuple` with a different vertex set
gives `0`. -/
theorem simplex_apply_eq_zero_of_image_ne [DecidableEq ι] {v : Fin (n + 1) → ι}
    {w : SimplexTuple K n} (h : Finset.univ.image w.1 ≠ Finset.univ.image v) :
    (simplex K R v).1 w = 0 := by
  classical
  by_cases hv : Function.Injective v ∧ Finset.univ.image v ∈ K
  · have hv' : Function.Injective v ∧
        (let _ := Classical.decEq ι; Finset.univ.image v) ∈ K :=
      ⟨hv.1, by convert hv.2⟩
    rw [simplex_of_mem hv', Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    have hne : SimplexTuple.compPerm ⟨v, hv'⟩ σ ≠ w := by
      intro heq
      apply h
      have himg := congrArg (fun u : SimplexTuple K n ↦ Finset.univ.image u.1) heq
      rw [← himg, SimplexTuple.compPerm_coe, SimplexTuple.image_comp_perm]
    simp [hne]
  · have hv' : ¬ (Function.Injective v ∧
        (let _ := Classical.decEq ι; Finset.univ.image v) ∈ K) :=
      fun h0 ↦ hv ⟨h0.1, by convert h0.2⟩
    rw [simplex_def]
    exact congrArg (fun c : OrientedSimplicialChain K R n ↦ c.1 w) (dite_eq_right hv')

/-- **Permuting a vertex tuple multiplies its oriented chain by the sign of the permutation.** -/
@[simp]
theorem simplex_comp_perm (v : Fin (n + 1) → ι) (σ : Equiv.Perm (Fin (n + 1))) :
    simplex K R (v ∘ σ) = (Equiv.Perm.sign σ : ℤ) • simplex K R v := by
  classical
  have heq : (Function.Injective (v ∘ σ) ∧
        (let _ := Classical.decEq ι; Finset.univ.image (v ∘ σ)) ∈ K) ↔
      (Function.Injective v ∧ (let _ := Classical.decEq ι; Finset.univ.image v) ∈ K) := by
    let _ := Classical.decEq ι
    rw [SimplexTuple.image_comp_perm]
    refine and_congr_left' ⟨fun h a b hab ↦ ?_, fun h ↦ h.comp σ.injective⟩
    have h' := @h (σ.symm a) (σ.symm b) (by simpa using hab)
    simpa using congrArg σ h'
  by_cases hv : Function.Injective v ∧ (let _ := Classical.decEq ι; Finset.univ.image v) ∈ K
  · have hvσ : Function.Injective (v ∘ σ) ∧
        (let _ := Classical.decEq ι; Finset.univ.image (v ∘ σ)) ∈ K := heq.mpr hv
    apply ext
    intro w
    change (simplex K R (v ∘ σ)).1 w = ((Equiv.Perm.sign σ : ℤ) • (simplex K R v).1) w
    rw [simplex_of_mem hvσ, Finsupp.smul_apply, simplex_of_mem hv,
      Finsupp.finsetSum_apply, Finsupp.finsetSum_apply, Finset.smul_sum]
    refine (Fintype.sum_equiv (Equiv.mulLeft σ⁻¹) _ _ fun τ ↦ ?_).symm
    simp only [Equiv.coe_mulLeft, Finsupp.smul_apply, Equiv.Perm.sign_mul,
      Equiv.Perm.sign_inv, Units.val_mul]
    rw [mul_smul]
    congr 2
    have hcomp : SimplexTuple.compPerm ⟨v ∘ σ, hvσ⟩ (σ⁻¹ * τ) =
        SimplexTuple.compPerm ⟨v, hv⟩ τ := by
      apply Subtype.ext
      funext k
      simp
    rw [hcomp]
  · have hvσ : ¬ (Function.Injective (v ∘ σ) ∧
        (let _ := Classical.decEq ι; Finset.univ.image (v ∘ σ)) ∈ K) :=
      fun h ↦ hv (heq.mp h)
    rw [simplex_def, dite_eq_right hvσ, simplex_def, dite_eq_right hv, smul_zero]

end Simplex

/-! #### Canonical face representatives and alternating lifting -/

section LiftAlternating

variable {ι : Type u} {K : PreAbstractSimplicialComplex ι} {R : Type v} [Ring R] {n : ℕ}

private def tupleFace (v : SimplexTuple K n) : {σ : Finset ι // σ ∈ K ∧ σ.card = n + 1} :=
  let _ := Classical.decEq ι
  ⟨Finset.univ.image v.1, v.2.2, by rw [Finset.card_image_of_injective _ v.2.1, Finset.card_fin]⟩

/-- A chosen canonical `SimplexTuple` enumerating a given `(n + 1)`-element face of `K`. -/
def faceRep (σ : {σ : Finset ι // σ ∈ K ∧ σ.card = n + 1}) : SimplexTuple K n :=
  let e : Fin (n + 1) ≃ σ.1 := (Finset.equivFinOfCardEq σ.2.2).symm
  ⟨fun i ↦ (e i).1, Subtype.val_injective.comp e.injective, by
    let _ := Classical.decEq ι
    have himg : Finset.univ.image (fun i ↦ (e i).1) = σ.1 := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact (e i).2
      · intro hx; exact ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩
    rw [himg]
    exact σ.2.1⟩

private lemma tupleFace_faceRep (σ : {σ : Finset ι // σ ∈ K ∧ σ.card = n + 1}) :
    tupleFace (faceRep σ) = σ := by
  let _ := Classical.decEq ι
  apply Subtype.ext
  ext x
  simp only [tupleFace, faceRep, Finset.mem_image, Finset.mem_univ, true_and]
  let e : Fin (n + 1) ≃ σ.1 := (Finset.equivFinOfCardEq σ.2.2).symm
  constructor
  · rintro ⟨i, rfl⟩; exact (e i).2
  · intro hx; exact ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩

private lemma faceCell_support_subset {M : Type*} [AddCommGroup M] [Module R M]
    (c : OrientedSimplicialChain K R n) (F : SimplexTuple K n → M)
    {S : Finset (SimplexTuple K n)} (hcS : c.1.support ⊆ S) :
    Function.support (fun σ : {σ : Finset ι // σ ∈ K ∧ σ.card = n + 1} ↦
        (c.1 (faceRep σ)) • F (faceRep σ)) ⊆
      ((let _ := Classical.decEq {σ : Finset ι // σ ∈ K ∧ σ.card = n + 1};
        S.image tupleFace) : Set {σ : Finset ι // σ ∈ K ∧ σ.card = n + 1}) := by
  intro σ hσ
  rw [Function.mem_support] at hσ
  have hc0 : c.1 (faceRep σ) ≠ 0 := fun h0 ↦ hσ (by rw [h0, zero_smul])
  let _ := Classical.decEq {σ : Finset ι // σ ∈ K ∧ σ.card = n + 1}
  rw [Finset.mem_coe, Finset.mem_image]
  exact ⟨faceRep σ, hcS (Finsupp.mem_support_iff.mpr hc0), tupleFace_faceRep σ⟩

private lemma smul_zsmul_smul {M : Type*} [AddCommGroup M] [Module R M]
    (s : ℤˣ) (a : R) (x : M) :
    ((s : ℤ) • a) • ((s : ℤ) • x) = a • x := by
  have h1 : ((s : ℤ) • a) • ((s : ℤ) • x) = (s : ℤ) • (a • ((s : ℤ) • x)) :=
    ((smulAddHom R M).flip ((s : ℤ) • x)).map_zsmul (s : ℤ) a
  have h2 : a • ((s : ℤ) • x) = (s : ℤ) • (a • x) :=
    (smulAddHom R M a).map_zsmul (s : ℤ) x
  rw [h1, h2, ← mul_zsmul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_zsmul]

private lemma smul_eq_faceRep {M : Type*} [AddCommGroup M] [Module R M]
    (c : OrientedSimplicialChain K R n) (F : SimplexTuple K n → M)
    (hF : ∀ (v : SimplexTuple K n) (σ : Equiv.Perm (Fin (n + 1))),
      F (v.compPerm σ) = (Equiv.Perm.sign σ : ℤ) • F v)
    (w : SimplexTuple K n) :
    (c.1 w) • F w = (c.1 (faceRep (tupleFace w))) • F (faceRep (tupleFace w)) := by
  let _ := Classical.decEq ι
  have himg : Finset.univ.image (faceRep (tupleFace w)).1 = Finset.univ.image w.1 := by
    have h1 : (tupleFace (faceRep (tupleFace w))).1 = (tupleFace w).1 :=
      congrArg Subtype.val (tupleFace_faceRep (tupleFace w))
    simpa [tupleFace] using h1
  obtain ⟨π, hπ⟩ := SimplexTuple.exists_perm_eq_of_image_eq himg
  conv_lhs => rw [hπ]
  rw [apply_compPerm c (faceRep (tupleFace w)) π, hF, smul_zsmul_smul]

/-- Universal property of `PreAbstractSimplicialComplex.OrientedSimplicialChain`: any alternating
map `F : SimplexTuple K n → M` extends uniquely to an `R`-linear map
`OrientedSimplicialChain K R n →ₗ[R] M` without dividing by `(n + 1)!`. -/
def liftAlternating {M : Type*} [AddCommGroup M] [Module R M]
    (F : SimplexTuple K n → M)
    (_hF : ∀ (v : SimplexTuple K n) (σ : Equiv.Perm (Fin (n + 1))),
      F (v.compPerm σ) = (Equiv.Perm.sign σ : ℤ) • F v) :
    OrientedSimplicialChain K R n →ₗ[R] M where
  toFun c := ∑ᶠ σ : {σ : Finset ι // σ ∈ K ∧ σ.card = n + 1}, (c.1 (faceRep σ)) • F (faceRep σ)
  map_add' c₁ c₂ := by
    let _ := Classical.decEq (SimplexTuple K n)
    let _ := Classical.decEq {σ : Finset ι // σ ∈ K ∧ σ.card = n + 1}
    rw [finsum_eq_sum_of_support_subset _ (faceCell_support_subset (c₁ + c₂) F Finsupp.support_add),
      finsum_eq_sum_of_support_subset _ (faceCell_support_subset c₁ F Finset.subset_union_left),
      finsum_eq_sum_of_support_subset _ (faceCell_support_subset c₂ F Finset.subset_union_right),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    change (c₁.1 (faceRep σ) + c₂.1 (faceRep σ)) • F (faceRep σ) = _
    rw [add_smul]
  map_smul' r c := by
    let _ := Classical.decEq {σ : Finset ι // σ ∈ K ∧ σ.card = n + 1}
    rw [RingHom.id_apply,
      finsum_eq_sum_of_support_subset _ (faceCell_support_subset (r • c) F Finsupp.support_smul),
      finsum_eq_sum_of_support_subset _ (faceCell_support_subset c F Finset.Subset.rfl),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    change (r * c.1 (faceRep σ)) • F (faceRep σ) = _
    rw [mul_smul]

/-- Evaluating `liftAlternating F hF` on the generator `simplex K R v.1` recovers `F v`. -/
@[simp]
theorem liftAlternating_simplex {M : Type*} [AddCommGroup M] [Module R M]
    (F : SimplexTuple K n → M)
    (hF : ∀ (v : SimplexTuple K n) (σ : Equiv.Perm (Fin (n + 1))),
      F (v.compPerm σ) = (Equiv.Perm.sign σ : ℤ) • F v)
    (v : SimplexTuple K n) :
    liftAlternating F hF (simplex K R v.1) = F v := by
  let _ := Classical.decEq ι
  change ∑ᶠ σ : {σ : Finset ι // σ ∈ K ∧ σ.card = n + 1},
    ((simplex K R v.1).1 (faceRep σ)) • F (faceRep σ) = F v
  rw [finsum_eq_single _ (tupleFace v)]
  · rw [← smul_eq_faceRep (simplex K R v.1) F hF v, simplex_apply_self, one_smul]
  · intro σ hσ
    have hne : Finset.univ.image (faceRep σ).1 ≠ Finset.univ.image v.1 := by
      intro heq
      apply hσ
      have heq' : tupleFace (faceRep σ) = tupleFace v := Subtype.ext heq
      rwa [tupleFace_faceRep] at heq'
    rw [simplex_apply_eq_zero_of_image_ne hne, zero_smul]

/-- Every oriented chain decomposes as a finite sum over `n`-faces of its face coefficients
times the corresponding oriented simplex generators. -/
theorem eq_finsum_simplex (c : OrientedSimplicialChain K R n) :
    c = ∑ᶠ σ : {σ : Finset ι // σ ∈ K ∧ σ.card = n + 1},
      (c.1 (faceRep σ)) • simplex K R (faceRep σ).1 := by
  apply ext
  intro w
  let _ := Classical.decEq ι
  change c.1 w = (∑ᶠ σ : {σ : Finset ι // σ ∈ K ∧ σ.card = n + 1},
    (c.1 (faceRep σ)) • simplex K R (faceRep σ).1).1 w
  let _ := Classical.decEq {σ : Finset ι // σ ∈ K ∧ σ.card = n + 1}
  let S := c.1.support.image tupleFace
  rw [finsum_eq_sum_of_support_subset _
    (faceCell_support_subset c (fun u ↦ simplex K R u.1) Finset.Subset.rfl)]
  have hcoe : (∑ σ ∈ S, (c.1 (faceRep σ)) • simplex K R (faceRep σ).1).1 w =
      ∑ σ ∈ S, ((c.1 (faceRep σ)) • (simplex K R (faceRep σ).1).1) w := by
    have hev : (∑ σ ∈ S, (c.1 (faceRep σ)) • simplex K R (faceRep σ).1).1 =
        ∑ σ ∈ S, (c.1 (faceRep σ)) • (simplex K R (faceRep σ).1).1 := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [hev, Finsupp.finsetSum_apply]
  rw [hcoe]
  by_cases hw : tupleFace w ∈ S
  · rw [Finset.sum_eq_single (tupleFace w)]
    · rw [Finsupp.smul_apply, smul_eq_mul]
      have hrep := smul_eq_faceRep c (fun u ↦ (simplex K R u.1).1 w)
        (fun u σ ↦ by simp [simplex_comp_perm]) w
      rw [simplex_apply_self] at hrep
      simpa using hrep
    · intro σ _ hσ
      have hne : Finset.univ.image w.1 ≠ Finset.univ.image (faceRep σ).1 := by
        intro heq
        apply hσ
        have heq' : tupleFace w = tupleFace (faceRep σ) := Subtype.ext heq
        rw [tupleFace_faceRep] at heq'
        exact heq'.symm
      rw [Finsupp.smul_apply, smul_eq_mul, simplex_apply_eq_zero_of_image_ne hne, mul_zero]
    · intro hnot
      exact absurd hw hnot
  · have hcw0 : c.1 w = 0 := by
      by_contra hne
      exact hw (Finset.mem_image.mpr ⟨w, Finsupp.mem_support_iff.mpr hne, rfl⟩)
    rw [hcw0]
    symm
    refine Finset.sum_eq_zero fun σ hσ ↦ ?_
    have hne : Finset.univ.image w.1 ≠ Finset.univ.image (faceRep σ).1 := by
      intro heq
      apply hw
      have heq' : tupleFace w = tupleFace (faceRep σ) := Subtype.ext heq
      rw [tupleFace_faceRep] at heq'
      exact heq' ▸ hσ
    rw [Finsupp.smul_apply, smul_eq_mul, simplex_apply_eq_zero_of_image_ne hne, mul_zero]

/-- Two `R`-linear maps out of `OrientedSimplicialChain K R n` agree if they agree on all
`SimplexTuple` generators. -/
theorem linearMap_ext_simplex {M : Type*} [AddCommGroup M] [Module R M]
    {φ ψ : OrientedSimplicialChain K R n →ₗ[R] M}
    (h : ∀ v : SimplexTuple K n, φ (simplex K R v.1) = ψ (simplex K R v.1)) :
    φ = ψ := by
  ext c
  have hc := eq_finsum_simplex c
  let _ := Classical.decEq {σ : Finset ι // σ ∈ K ∧ σ.card = n + 1}
  rw [finsum_eq_sum_of_support_subset _
    (faceCell_support_subset c (fun u ↦ simplex K R u.1) Finset.Subset.rfl)] at hc
  conv_lhs => rw [hc]
  conv_rhs => rw [hc]
  simp only [map_sum, map_smul, h]

end LiftAlternating

/-! #### Functoriality under simplicial maps (`map`) -/

section Map

variable {ι κ μ : Type u} [DecidableEq κ] [DecidableEq μ]
  {K : PreAbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex κ} {P : PreAbstractSimplicialComplex μ}
  {R : Type v} [Ring R] {n : ℕ}

/-- The `R`-linear pushforward on order-free oriented simplicial chains induced by an arbitrary
simplicial map `f : K → L`, sending `simplex K R v` to `simplex L R (f ∘ v)`. Works over any
ring `R` with no `(n + 1)!` division. -/
def map (f : PreAbstractSimplicialComplex.SimplicialMap K L) (n : ℕ) :
    OrientedSimplicialChain K R n →ₗ[R] OrientedSimplicialChain L R n :=
  liftAlternating (fun v : SimplexTuple K n ↦ simplex L R (f ∘ v.1)) fun v σ ↦ by
    simpa only [SimplexTuple.compPerm_coe, Function.comp_assoc] using
      simplex_comp_perm (K := L) (R := R) (f ∘ v.1) σ

/-- Definitional characterization of `PreAbstractSimplicialComplex.OrientedSimplicialChain.map`. -/
theorem map_def (f : PreAbstractSimplicialComplex.SimplicialMap K L) (n : ℕ) :
    map (R := R) f n =
      liftAlternating (fun v : SimplexTuple K n ↦ simplex L R (f ∘ v.1)) fun v σ ↦ by
        simpa only [SimplexTuple.compPerm_coe, Function.comp_assoc] using
          simplex_comp_perm (K := L) (R := R) (f ∘ v.1) σ :=
  rfl

/-- Applying `map f n` to the generator of a `SimplexTuple v` gives `simplex L R (f ∘ v.1)`. -/
@[simp]
theorem map_simplex_tuple (f : PreAbstractSimplicialComplex.SimplicialMap K L)
    (v : SimplexTuple K n) :
    map (R := R) f n (simplex K R v.1) = simplex L R (f ∘ v.1) :=
  liftAlternating_simplex _ _ v

/-- Applying `map f n` to `simplex K R v` for any tuple spanning a face of `K` gives
`simplex L R (f ∘ v)`. -/
theorem map_simplex [DecidableEq ι] (f : PreAbstractSimplicialComplex.SimplicialMap K L)
    {v : Fin (n + 1) → ι} (hv : Finset.univ.image v ∈ K) :
    map (R := R) f n (simplex K R v) = simplex L R (f ∘ v) := by
  by_cases hinj : Function.Injective v
  · exact map_simplex_tuple f (SimplexTuple.mk' v hinj hv)
  · rw [simplex_eq_zero_of_not_injective hinj, map_zero,
      simplex_eq_zero_of_not_injective fun h ↦ hinj h.of_comp]

/-- The identity simplicial map induces the identity on oriented chains. -/
@[simp]
theorem map_id [DecidableEq ι] (K : PreAbstractSimplicialComplex ι) (n : ℕ) :
    map (R := R) (PreAbstractSimplicialComplex.SimplicialMap.id K) n = LinearMap.id := by
  refine linearMap_ext_simplex fun v ↦ ?_
  simp

/-- Composition of simplicial maps induces composition of oriented chain maps. -/
theorem map_comp (f : PreAbstractSimplicialComplex.SimplicialMap K L)
    (g : PreAbstractSimplicialComplex.SimplicialMap L P) (n : ℕ) :
    map (R := R) (g.comp f) n = map (R := R) g n ∘ₗ map (R := R) f n := by
  let _ := Classical.decEq ι
  refine linearMap_ext_simplex fun v ↦ ?_
  simp only [LinearMap.comp_apply, map_simplex_tuple,
    PreAbstractSimplicialComplex.SimplicialMap.coe_comp]
  by_cases hinj : Function.Injective (f ∘ v.1)
  · have hmem : Finset.univ.image (f ∘ v.1) ∈ L := by
      rw [← Finset.image_image]
      exact f.map_face v.image_mem
    have h := map_simplex (R := R) g hmem
    simpa only [Function.comp_assoc] using h.symm
  · rw [simplex_eq_zero_of_not_injective hinj, map_zero,
      simplex_eq_zero_of_not_injective fun h ↦ hinj (fun a b hab ↦
        h (by simpa using congrArg g hab))]

end Map

/-! #### Order-free boundary map (`boundary`) -/

section Boundary

variable {ι : Type u} (K : PreAbstractSimplicialComplex ι) (R : Type v) [Ring R]

/-- Permuting the vertices of a `SimplexTuple` multiplies its alternating boundary sum by the
sign of the permutation. -/
lemma boundary_simplex_comp_perm {n : ℕ} (v : SimplexTuple K (n + 1))
    (σ : Equiv.Perm (Fin (n + 2))) :
    (∑ j : Fin (n + 2), (-1 : R) ^ (j : ℕ) • simplex K R ((v.compPerm σ).1 ∘ j.succAbove)) =
      (Equiv.Perm.sign σ : ℤ) •
        ∑ j : Fin (n + 2), (-1 : R) ^ (j : ℕ) • simplex K R (v.1 ∘ j.succAbove) := by
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv σ _ _ fun j ↦ ?_
  rw [SimplexTuple.compPerm_coe, Function.comp_assoc,
    comp_succAbove_eq_succAbove_comp_permRemoveAt σ j, ← Function.comp_assoc,
    simplex_comp_perm]
  have hsign := neg_one_pow_mul_sign_eq_neg_one_pow_mul_sign_permRemoveAt σ j
  have hsqσ : (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ) = 1 := by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have hsqτ : (Equiv.Perm.sign (permRemoveAt σ j) : ℤ) *
      (Equiv.Perm.sign (permRemoveAt σ j) : ℤ) = 1 := by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have hsign' :
      (-1 : ℤ) ^ (j : ℕ) * (Equiv.Perm.sign (permRemoveAt σ j) : ℤ) =
        (Equiv.Perm.sign σ : ℤ) * (-1 : ℤ) ^ (σ j : ℕ) := by
    calc
      (-1 : ℤ) ^ (j : ℕ) * (Equiv.Perm.sign (permRemoveAt σ j) : ℤ)
          = ((-1 : ℤ) ^ (j : ℕ) * ((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ))) *
              (Equiv.Perm.sign (permRemoveAt σ j) : ℤ) := by rw [hsqσ, mul_one]
      _ = ((-1 : ℤ) ^ (j : ℕ) * (Equiv.Perm.sign σ : ℤ)) *
            ((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign (permRemoveAt σ j) : ℤ)) := by ring
      _ = ((-1 : ℤ) ^ (σ j : ℕ) * (Equiv.Perm.sign (permRemoveAt σ j) : ℤ)) *
            ((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign (permRemoveAt σ j) : ℤ)) := by rw [hsign]
      _ = (Equiv.Perm.sign σ : ℤ) * (-1 : ℤ) ^ (σ j : ℕ) *
            ((Equiv.Perm.sign (permRemoveAt σ j) : ℤ) *
              (Equiv.Perm.sign (permRemoveAt σ j) : ℤ)) := by ring
      _ = (Equiv.Perm.sign σ : ℤ) * (-1 : ℤ) ^ (σ j : ℕ) := by rw [hsqτ, mul_one]
  have hcomm : (-1 : R) ^ (j : ℕ) •
      ((Equiv.Perm.sign (permRemoveAt σ j) : ℤ) • simplex K R (v.1 ∘ (σ j).succAbove)) =
      (Equiv.Perm.sign (permRemoveAt σ j) : ℤ) •
        ((-1 : R) ^ (j : ℕ) • simplex K R (v.1 ∘ (σ j).succAbove)) :=
    (smulAddHom R (OrientedSimplicialChain K R n) ((-1 : R) ^ (j : ℕ))).map_zsmul
      (Equiv.Perm.sign (permRemoveAt σ j) : ℤ) _
  have hcast (k : ℕ) (x : OrientedSimplicialChain K R n) :
      (-1 : R) ^ k • x = (-1 : ℤ) ^ k • x := by
    have hc : (-1 : R) ^ k = (((-1 : ℤ) ^ k : ℤ) : R) := by push_cast; rfl
    rw [hc, Int.cast_smul_eq_zsmul]
  rw [hcomm, hcast j, hcast (σ j), ← mul_zsmul, ← mul_zsmul,
    mul_comm (Equiv.Perm.sign (permRemoveAt σ j) : ℤ), hsign']

/-- The order-free alternating boundary map on oriented simplicial chains, defined without any
vertex order via `∑ j, (-1) ^ j • simplex (v ∘ j.succAbove)`. -/
def boundary (n : ℕ) :
    OrientedSimplicialChain K R (n + 1) →ₗ[R] OrientedSimplicialChain K R n :=
  liftAlternating
    (fun v : SimplexTuple K (n + 1) ↦
      ∑ j : Fin (n + 2), (-1 : R) ^ (j : ℕ) • simplex K R (v.1 ∘ j.succAbove))
    (boundary_simplex_comp_perm K R)

variable {K R}

/-- Definitional equation for `PreAbstractSimplicialComplex.OrientedSimplicialChain.boundary`. -/
theorem boundary_def (n : ℕ) :
    boundary K R n =
      liftAlternating
        (fun v : SimplexTuple K (n + 1) ↦
          ∑ j : Fin (n + 2), (-1 : R) ^ (j : ℕ) • simplex K R (v.1 ∘ j.succAbove))
        (boundary_simplex_comp_perm K R) :=
  rfl

/-- The boundary of the generator of a `SimplexTuple`. -/
@[simp]
theorem boundary_simplex_tuple {n : ℕ} (v : SimplexTuple K (n + 1)) :
    boundary K R n (simplex K R v.1) =
      ∑ j : Fin (n + 2), (-1 : R) ^ (j : ℕ) • simplex K R (v.1 ∘ j.succAbove) :=
  liftAlternating_simplex _ _ v

/-- The boundary of the oriented chain of any tuple spanning a face of `K` is the alternating
sum of its deleted-entry tuples. -/
theorem boundary_simplex [DecidableEq ι] {n : ℕ} {v : Fin (n + 2) → ι}
    (hv : Finset.univ.image v ∈ K) :
    boundary K R n (simplex K R v) =
      ∑ j : Fin (n + 2), (-1 : R) ^ (j : ℕ) • simplex K R (v ∘ j.succAbove) := by
  by_cases hinj : Function.Injective v
  · exact boundary_simplex_tuple (SimplexTuple.mk' v hinj hv)
  · rw [simplex_eq_zero_of_not_injective hinj, map_zero]
    obtain ⟨a, b, hab, hne⟩ : ∃ a b, v a = v b ∧ a ≠ b := by
      simpa [Function.Injective] using hinj
    symm
    let τ : Equiv.Perm (Fin (n + 2)) := Equiv.swap a b
    have hvτ : v ∘ τ = v := by
      funext k
      by_cases hka : k = a <;> by_cases hkb : k = b <;>
        simp [τ, Equiv.swap_apply_def, hka, hkb, hab]
    have hsplit : ∀ j : Fin (n + 2),
        j ≠ a ∧ j ≠ b → simplex K R (v ∘ j.succAbove) = 0 := by
      intro j ⟨hja, hjb⟩
      apply simplex_eq_zero_of_not_injective
      obtain ⟨a', ha'⟩ := Fin.exists_succAbove_eq hja.symm
      obtain ⟨b', hb'⟩ := Fin.exists_succAbove_eq hjb.symm
      intro hinj'
      apply hne
      have hab' : a' = b' := hinj' (by simp [ha', hb', hab])
      rw [← ha', ← hb', hab']
    rw [Finset.sum_eq_add a b hne (fun j _ hj ↦ by rw [hsplit j hj, smul_zero])
      (fun h ↦ absurd (Finset.mem_univ a) h) (fun h ↦ absurd (Finset.mem_univ b) h)]
    have hswap_rel : ⇑τ ∘ a.succAbove = b.succAbove ∘ permRemoveAt τ a := by
      simpa [τ] using comp_succAbove_eq_succAbove_comp_permRemoveAt τ a
    have hsimplex_rel :
        simplex K R (v ∘ a.succAbove) =
          (Equiv.Perm.sign (permRemoveAt τ a) : ℤ) • simplex K R (v ∘ b.succAbove) := by
      calc
        simplex K R (v ∘ a.succAbove)
            = simplex K R ((v ∘ τ) ∘ a.succAbove) := by rw [hvτ]
        _ = simplex K R ((v ∘ b.succAbove) ∘ permRemoveAt τ a) := by
              rw [Function.comp_assoc, hswap_rel]; rfl
        _ = (Equiv.Perm.sign (permRemoveAt τ a) : ℤ) • simplex K R (v ∘ b.succAbove) :=
              simplex_comp_perm _ _
    have hsign_τ : (-1 : ℤ) ^ (a : ℕ) * (-1 : ℤ) =
        (-1 : ℤ) ^ (b : ℕ) * (Equiv.Perm.sign (permRemoveAt τ a) : ℤ) := by
      have h := neg_one_pow_mul_sign_eq_neg_one_pow_mul_sign_permRemoveAt τ a
      simpa [τ, Equiv.Perm.sign_swap hne] using h
    have hcast (k : ℕ) : (-1 : R) ^ k = (((-1 : ℤ) ^ k : ℤ) : R) := by push_cast; rfl
    rw [hsimplex_rel, hcast a, hcast b, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul,
      ← mul_zsmul, ← add_zsmul]
    have hzero : (-1 : ℤ) ^ (a : ℕ) * (Equiv.Perm.sign (permRemoveAt τ a) : ℤ) +
        (-1 : ℤ) ^ (b : ℕ) = 0 := by
      have hsq : (Equiv.Perm.sign (permRemoveAt τ a) : ℤ) *
          (Equiv.Perm.sign (permRemoveAt τ a) : ℤ) = 1 := by
        rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
      calc
        (-1 : ℤ) ^ (a : ℕ) * (Equiv.Perm.sign (permRemoveAt τ a) : ℤ) + (-1 : ℤ) ^ (b : ℕ)
            = -((-1 : ℤ) ^ (a : ℕ) * (-1 : ℤ)) *
                (Equiv.Perm.sign (permRemoveAt τ a) : ℤ) + (-1 : ℤ) ^ (b : ℕ) := by ring
        _ = -((-1 : ℤ) ^ (b : ℕ) * (Equiv.Perm.sign (permRemoveAt τ a) : ℤ)) *
                (Equiv.Perm.sign (permRemoveAt τ a) : ℤ) + (-1 : ℤ) ^ (b : ℕ) := by
              rw [hsign_τ]
        _ = -((-1 : ℤ) ^ (b : ℕ) * ((Equiv.Perm.sign (permRemoveAt τ a) : ℤ) *
                (Equiv.Perm.sign (permRemoveAt τ a) : ℤ))) + (-1 : ℤ) ^ (b : ℕ) := by ring
        _ = 0 := by rw [hsq]; ring
    rw [hzero, zero_zsmul]

/-- The order-free boundary of a boundary vanishes. -/
theorem boundary_boundary (n : ℕ) :
    boundary K R n ∘ₗ boundary K R (n + 1) = 0 := by
  refine linearMap_ext_simplex fun v ↦ ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply,
    boundary_simplex_tuple, map_sum, map_smul]
  have hface_eq (i : Fin (n + 3)) :
      boundary K R n (simplex K R (v.1 ∘ i.succAbove)) =
        ∑ j : Fin (n + 2), (-1 : R) ^ (j : ℕ) • simplex K R ((v.1 ∘ i.succAbove) ∘ j.succAbove) :=
    boundary_simplex_tuple (v.face i)
  simp_rw [hface_eq]
  have hcast (k : ℕ) (x : OrientedSimplicialChain K R n) :
      (-1 : R) ^ k • x = (-1 : ℤ) ^ k • x := by
    have hc : (-1 : R) ^ k = (((-1 : ℤ) ^ k : ℤ) : R) := by push_cast; rfl
    rw [hc, Int.cast_smul_eq_zsmul]
  simp_rw [hcast]
  refine sum_neg_one_pow_smul_sum_neg_one_pow_smul_eq_zero
    (fun i j ↦ simplex K R ((v.1 ∘ i.succAbove) ∘ j.succAbove)) fun i j hij ↦ ?_
  congr 1
  funext k
  simp only [Function.comp_apply]
  apply congrArg v.1
  apply Fin.ext
  have hij' : (i : ℕ) ≤ (j : ℕ) := hij
  by_cases h1 : k.castSucc < i <;> by_cases h2 : k.castSucc < j
  · have h1v : (k : ℕ) < i := h1
    have h2v : (k : ℕ) < j := h2
    have h3 : (i.succAbove k).castSucc < j.succ := by
      rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.lt_def]
      simpa using Nat.lt_succ_of_lt h2v
    have h4 : (j.succAbove k).castSucc < i.castSucc := by
      rw [Fin.succAbove_of_castSucc_lt _ _ h2, Fin.lt_def]
      simpa using h1v
    rw [Fin.succAbove_of_castSucc_lt _ _ h3, Fin.succAbove_of_castSucc_lt _ _ h1,
      Fin.succAbove_of_castSucc_lt _ _ h4, Fin.succAbove_of_castSucc_lt _ _ h2]
  · have h1v : (k : ℕ) < i := h1
    have h2v : (j : ℕ) ≤ k := not_lt.mp h2
    omega
  · have h1v : (i : ℕ) ≤ k := not_lt.mp h1
    have h2v : (k : ℕ) < j := h2
    have h3 : (i.succAbove k).castSucc < j.succ := by
      rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h1), Fin.lt_def]
      simpa using Nat.succ_lt_succ h2v
    have h4 : i.castSucc ≤ (j.succAbove k).castSucc := by
      rw [Fin.succAbove_of_castSucc_lt _ _ h2, Fin.le_def]
      simpa using h1v
    rw [Fin.succAbove_of_castSucc_lt _ _ h3, Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h1),
      Fin.succAbove_of_le_castSucc _ _ h4, Fin.succAbove_of_castSucc_lt _ _ h2]
    rfl
  · have h1v : (i : ℕ) ≤ k := not_lt.mp h1
    have h2v : (j : ℕ) ≤ k := not_lt.mp h2
    have h3 : j.succ ≤ (i.succAbove k).castSucc := by
      rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h1), Fin.le_def]
      simpa using Nat.succ_le_succ h2v
    have h4 : i.castSucc ≤ (j.succAbove k).castSucc := by
      rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h2), Fin.le_def]
      simpa using Nat.le_succ_of_le h1v
    rw [Fin.succAbove_of_le_castSucc _ _ h3, Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h1),
      Fin.succAbove_of_le_castSucc _ _ h4, Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h2)]

/-- Simplicial maps commute with the order-free boundary. -/
theorem boundary_comp_map {κ : Type u} [DecidableEq κ] {L : PreAbstractSimplicialComplex κ}
    (f : PreAbstractSimplicialComplex.SimplicialMap K L) (n : ℕ) :
    boundary L R n ∘ₗ map f (n + 1) = map f n ∘ₗ boundary K R n := by
  let _ := Classical.decEq ι
  refine linearMap_ext_simplex fun v ↦ ?_
  have hmem : Finset.univ.image (f ∘ v.1) ∈ L := by
    rw [← Finset.image_image]
    exact f.map_face v.image_mem
  simp only [LinearMap.comp_apply, map_simplex_tuple, boundary_simplex hmem,
    boundary_simplex_tuple, map_sum, map_smul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  exact (map_simplex_tuple f (v.face j)).symm

end Boundary

/-! #### Face-span submodules (`spanFaces`) -/

section SpanFacesDef

attribute [local instance] Classical.decEq

variable {ι : Type u}

/-- The submodule of `OrientedSimplicialChain K R n` spanned by oriented simplices whose vertex
set lies in `S : Set (Finset ι)`. -/
def spanFaces (K : PreAbstractSimplicialComplex ι) (R : Type v) [Ring R] (n : ℕ)
    (S : Set (Finset ι)) : Submodule R (OrientedSimplicialChain K R n) :=
  Submodule.span R {c | ∃ v : Fin (n + 1) → ι, Finset.univ.image v ∈ S ∧ simplex K R v = c}

/-- Definitional characterization of
`PreAbstractSimplicialComplex.OrientedSimplicialChain.spanFaces`. -/
theorem spanFaces_def (K : PreAbstractSimplicialComplex ι) (R : Type v) [Ring R] (n : ℕ)
    (S : Set (Finset ι)) :
    spanFaces K R n S =
      Submodule.span R
        {c | ∃ v : Fin (n + 1) → ι, Finset.univ.image v ∈ S ∧ simplex K R v = c} :=
  rfl

end SpanFacesDef

section SpanFaces

variable {ι : Type u} {K : PreAbstractSimplicialComplex ι} {R : Type v} [Ring R] {n : ℕ}

/-- Every oriented simplex generator whose vertex image belongs to `S` lies in `spanFaces K R n S`.
-/
theorem simplex_mem_spanFaces [DecidableEq ι] {S : Set (Finset ι)} {v : Fin (n + 1) → ι}
    (hv : Finset.univ.image v ∈ S) :
    simplex K R v ∈ spanFaces K R n S := by
  rw [spanFaces_def]
  exact Submodule.subset_span ⟨v, by convert hv, rfl⟩

/-- Order-free membership criterion for `spanFaces`: a chain lies in `spanFaces K R n S` iff every
`SimplexTuple` on which it is nonzero has its face in `S`. -/
theorem mem_spanFaces_iff_map {S : Set (Finset ι)} {c : OrientedSimplicialChain K R n} :
    c ∈ spanFaces K R n S ↔
      ∀ v : SimplexTuple K n, c.1 v ≠ 0 → Finset.univ.map ⟨v.1, v.2.1⟩ ∈ S := by
  let _ := Classical.decEq ι
  have heq : ∀ v : SimplexTuple K n, Finset.univ.map ⟨v.1, v.2.1⟩ = Finset.univ.image v.1 :=
    fun v ↦ Finset.map_eq_image _ _
  simp_rw [heq]
  constructor
  · intro hc
    rw [spanFaces_def] at hc
    induction hc using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hwS, rfl⟩ := hx
      intro v hne
      by_contra hnot
      have hne_img : Finset.univ.image v.1 ≠ Finset.univ.image w := fun h ↦ hnot (h ▸ hwS)
      exact hne (simplex_apply_eq_zero_of_image_ne hne_img)
    | zero => intro v h; exact absurd rfl h
    | add x y _ _ hx hy =>
      intro v hne
      by_cases hx0 : x.1 v = 0
      · have hy0 : y.1 v ≠ 0 := by
          intro hy0
          apply hne
          change x.1 v + y.1 v = 0
          rw [hx0, hy0, add_zero]
        exact hy v hy0
      · exact hx v hx0
    | smul a x _ hx =>
      intro v hne
      apply hx v
      intro hx0
      apply hne
      change a * x.1 v = 0
      rw [hx0, mul_zero]
  · intro hc
    rw [eq_finsum_simplex c]
    let _ := Classical.decEq {σ : Finset ι // σ ∈ K ∧ σ.card = n + 1}
    rw [finsum_eq_sum_of_support_subset _
      (faceCell_support_subset c (fun u ↦ simplex K R u.1) Finset.Subset.rfl)]
    refine Submodule.sum_mem _ fun σ _ ↦ ?_
    by_cases hc0 : c.1 (faceRep σ) = 0
    · rw [hc0, zero_smul]
      exact Submodule.zero_mem _
    · refine Submodule.smul_mem _ _ ?_
      rw [spanFaces_def]
      exact Submodule.subset_span ⟨(faceRep σ).1, hc (faceRep σ) hc0, rfl⟩

/-- Membership characterization for `spanFaces` using `Finset.univ.image`. -/
theorem mem_spanFaces_iff [DecidableEq ι] {S : Set (Finset ι)}
    {c : OrientedSimplicialChain K R n} :
    c ∈ spanFaces K R n S ↔
      ∀ v : SimplexTuple K n, c.1 v ≠ 0 → Finset.univ.image v.1 ∈ S := by
  rw [mem_spanFaces_iff_map]
  simp only [Finset.map_eq_image, Function.Embedding.coeFn_mk]

end SpanFaces

end OrientedSimplicialChain

/-! #### Order-free chain complex and bridge to `TauCeti.OrderedSimplicialChain` -/

section OrientedChainComplex

variable {ι : Type u} (K : PreAbstractSimplicialComplex ι) (R : Type v) [Ring R]

/-- The order-free oriented simplicial chain complex of `K` with coefficients in `R`. -/
def orientedSimplicialChainComplex : ChainComplex (ModuleCat.{max u v} R) ℕ :=
  ChainComplex.of (fun n ↦ ModuleCat.of R (OrientedSimplicialChain K R n))
    (fun n ↦ ModuleCat.ofHom (OrientedSimplicialChain.boundary K R n)) fun n ↦ by
      rw [← ModuleCat.ofHom_comp, OrientedSimplicialChain.boundary_boundary (K := K) (R := R) n]
      rfl

variable {K}

@[simp]
theorem orientedSimplicialChainComplex_X (n : ℕ) :
    (orientedSimplicialChainComplex K R).X n = ModuleCat.of R (OrientedSimplicialChain K R n) :=
  rfl

@[simp]
theorem orientedSimplicialChainComplex_d (n : ℕ) :
    (orientedSimplicialChainComplex K R).d (n + 1) n =
      eqToHom (orientedSimplicialChainComplex_X R (n + 1)) ≫
        ModuleCat.ofHom (OrientedSimplicialChain.boundary K R n) ≫
          eqToHom (orientedSimplicialChainComplex_X R n).symm := by
  simp only [orientedSimplicialChainComplex, ChainComplex.of_d]
  rfl

/-- The chain map of order-free oriented simplicial chain complexes induced by a simplicial map. -/
def orientedSimplicialChainComplexMap {κ : Type u} [DecidableEq κ]
    {L : PreAbstractSimplicialComplex κ}
    (f : PreAbstractSimplicialComplex.SimplicialMap K L) :
    orientedSimplicialChainComplex K R ⟶ orientedSimplicialChainComplex L R where
  f n := eqToHom (orientedSimplicialChainComplex_X R n) ≫
    ModuleCat.ofHom (OrientedSimplicialChain.map f n) ≫
      eqToHom (orientedSimplicialChainComplex_X R n).symm
  comm' i j h := by
    subst i
    simp only [orientedSimplicialChainComplex_d, Category.assoc, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp]
    congr 1
    simp only [← Category.assoc]
    congr 1
    exact ModuleCat.hom_ext (OrientedSimplicialChain.boundary_comp_map f j)

@[simp]
theorem orientedSimplicialChainComplexMap_f {κ : Type u} [DecidableEq κ]
    {L : PreAbstractSimplicialComplex κ}
    (f : PreAbstractSimplicialComplex.SimplicialMap K L) (n : ℕ) :
    (orientedSimplicialChainComplexMap R f).f n =
      eqToHom (orientedSimplicialChainComplex_X R n) ≫
        ModuleCat.ofHom (OrientedSimplicialChain.map f n) ≫
          eqToHom (orientedSimplicialChainComplex_X R n).symm :=
  rfl

end OrientedChainComplex

section Bridge

open _root_.AbstractSimplicialComplex

variable {ι : Type u} [LinearOrder ι] (K : _root_.AbstractSimplicialComplex ι)
  (R : Type v) [Ring R]

/-- **Equivalence between order-free oriented simplicial chains and ordered simplicial chains**:
for linearly ordered vertices, `OrientedSimplicialChain K.toPreAbstractSimplicialComplex R n` is
canonically linearly isomorphic to `OrderedSimplicialChain K R n`, sending `simplex v` to
`OrderedSimplicialChain.tupleChain R v`. -/
def orientedSimplicialChainEquivOrdered (n : ℕ) :
    OrientedSimplicialChain K.toPreAbstractSimplicialComplex R n ≃ₗ[R]
      OrderedSimplicialChain K R n :=
  LinearEquiv.ofLinearMap
    (OrientedSimplicialChain.liftAlternating
      (fun v : SimplexTuple K.toPreAbstractSimplicialComplex n ↦
        OrderedSimplicialChain.tupleChain R v.1)
      fun v σ ↦ by
        simpa only [SimplexTuple.compPerm_coe, Units.smul_def] using
          OrderedSimplicialChain.tupleChain_comp_perm (K := K) (R := R) v.1 σ)
    (Finsupp.linearCombination R fun c : RealizationCell K n ↦
      OrientedSimplicialChain.simplex K.toPreAbstractSimplicialComplex R c.vertexEmbedding)
    (by
      refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
      simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
        Finsupp.linearCombination_single, one_smul, LinearMap.id_apply]
      have hc : Function.Injective c.vertexEmbedding ∧
          Finset.univ.image c.vertexEmbedding ∈ K.toPreAbstractSimplicialComplex :=
        ⟨c.vertexEmbedding.injective, c.image_vertexEmbedding ▸ c.1.2⟩
      change OrientedSimplicialChain.liftAlternating _ _
          (OrientedSimplicialChain.simplex K.toPreAbstractSimplicialComplex R
            (SimplexTuple.mk' c.vertexEmbedding hc.1 hc.2).1) = Finsupp.single c 1
      rw [OrientedSimplicialChain.liftAlternating_simplex]
      exact OrderedSimplicialChain.tupleChain_vertexEmbedding c)
    (by
      refine OrientedSimplicialChain.linearMap_ext_simplex fun v ↦ ?_
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply]
      rw [OrientedSimplicialChain.liftAlternating_simplex]
      obtain ⟨c, σ, hσ⟩ := RealizationCell.exists_eq_vertexEmbedding_comp v.2.1 v.image_mem
      rw [hσ, OrderedSimplicialChain.tupleChain_vertexEmbedding_comp, Units.smul_def, map_zsmul,
        Finsupp.linearCombination_single, one_smul,
        ← OrientedSimplicialChain.simplex_comp_perm, ← hσ])

/-- Under `PreAbstractSimplicialComplex.orientedSimplicialChainEquivOrdered`, every generator
`simplex v` maps to `OrderedSimplicialChain.tupleChain R v`. -/
@[simp]
theorem orientedSimplicialChainEquivOrdered_simplex {n : ℕ} (v : Fin (n + 1) → ι) :
    orientedSimplicialChainEquivOrdered K R n
        (OrientedSimplicialChain.simplex K.toPreAbstractSimplicialComplex R v) =
      OrderedSimplicialChain.tupleChain R v := by
  by_cases hv : Function.Injective v ∧ Finset.univ.image v ∈ K
  · let t := SimplexTuple.mk' v hv.1 hv.2
    change OrientedSimplicialChain.liftAlternating _ _
        (OrientedSimplicialChain.simplex K.toPreAbstractSimplicialComplex R t.1) = _
    exact OrientedSimplicialChain.liftAlternating_simplex _ _ t
  · rw [not_and_or] at hv
    rcases hv with hinj | hnotmem
    · rw [OrientedSimplicialChain.simplex_eq_zero_of_not_injective hinj, map_zero,
        OrderedSimplicialChain.tupleChain_eq_zero_of_not_injective hinj]
    · rw [OrientedSimplicialChain.simplex_eq_zero_of_image_notMem hnotmem, map_zero,
        OrderedSimplicialChain.tupleChain_eq_zero_of_image_notMem hnotmem]

/-- The inverse of `PreAbstractSimplicialComplex.orientedSimplicialChainEquivOrdered` sends
`Finsupp.single c a` to `a • simplex c.vertexEmbedding`. -/
@[simp]
theorem orientedSimplicialChainEquivOrdered_symm_single {n : ℕ}
    (c : RealizationCell K n) (a : R) :
    (orientedSimplicialChainEquivOrdered K R n).symm (Finsupp.single c a) =
      a • OrientedSimplicialChain.simplex K.toPreAbstractSimplicialComplex R c.vertexEmbedding := by
  change (Finsupp.linearCombination R _) (Finsupp.single c a) = _
  rw [Finsupp.linearCombination_single]

/-- `PreAbstractSimplicialComplex.orientedSimplicialChainEquivOrdered` intertwines
`OrientedSimplicialChain.map` with `OrderedSimplicialChain.map`. -/
theorem orientedSimplicialChainEquivOrdered_comp_map {κ : Type u} [LinearOrder κ]
    {L : _root_.AbstractSimplicialComplex κ}
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex) (n : ℕ) :
    (orientedSimplicialChainEquivOrdered L R n).toLinearMap ∘ₗ
        OrientedSimplicialChain.map f n =
      OrderedSimplicialChain.map R f n ∘ₗ
        (orientedSimplicialChainEquivOrdered K R n).toLinearMap := by
  refine OrientedSimplicialChain.linearMap_ext_simplex fun v ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    OrientedSimplicialChain.map_simplex_tuple, orientedSimplicialChainEquivOrdered_simplex]
  exact (OrderedSimplicialChain.map_tupleChain f v.image_mem).symm

/-- `PreAbstractSimplicialComplex.orientedSimplicialChainEquivOrdered` intertwines
`OrientedSimplicialChain.boundary` with `OrderedSimplicialChain.boundary`. -/
theorem orientedSimplicialChainEquivOrdered_comp_boundary (n : ℕ) :
    (orientedSimplicialChainEquivOrdered K R n).toLinearMap ∘ₗ
        OrientedSimplicialChain.boundary K.toPreAbstractSimplicialComplex R n =
      OrderedSimplicialChain.boundary R n ∘ₗ
        (orientedSimplicialChainEquivOrdered K R (n + 1)).toLinearMap := by
  refine OrientedSimplicialChain.linearMap_ext_simplex fun v ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    OrientedSimplicialChain.boundary_simplex_tuple, map_sum, map_smul,
    orientedSimplicialChainEquivOrdered_simplex]
  exact (OrderedSimplicialChain.boundary_tupleChain v.image_mem).symm

/-- Chain complex isomorphism between the order-free oriented chain complex and the ordered
simplicial chain complex when the vertices are linearly ordered. -/
def orientedSimplicialChainComplexIsoOrdered :
    orientedSimplicialChainComplex K.toPreAbstractSimplicialComplex R ≅
      orderedSimplicialChainComplex K R :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ eqToIso (orientedSimplicialChainComplex_X R n) ≪≫
      (orientedSimplicialChainEquivOrdered K R n).toModuleIso ≪≫
        eqToIso (orderedSimplicialChainComplex_X R n).symm) (by
      rintro _ n rfl
      simp only [orientedSimplicialChainComplex_d, orderedSimplicialChainComplex_d, Iso.trans_hom,
        eqToIso.hom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [cancel_epi, ← Category.assoc, ← Category.assoc, cancel_mono]
      exact ModuleCat.hom_ext (orientedSimplicialChainEquivOrdered_comp_boundary K R n).symm)

/-- Naturality of `PreAbstractSimplicialComplex.orientedSimplicialChainComplexIsoOrdered` with
respect to arbitrary simplicial maps. -/
@[reassoc]
theorem orientedSimplicialChainComplexIsoOrdered_hom_naturality {κ : Type u} [LinearOrder κ]
    {L : _root_.AbstractSimplicialComplex κ}
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex) :
    orientedSimplicialChainComplexMap R f ≫
        (orientedSimplicialChainComplexIsoOrdered L R).hom =
      (orientedSimplicialChainComplexIsoOrdered K R).hom ≫
        orderedSimplicialChainComplexMap R f := by
  ext n : 1
  simp only [HomologicalComplex.comp_f, orientedSimplicialChainComplexMap_f,
    orientedSimplicialChainComplexIsoOrdered, HomologicalComplex.Hom.isoOfComponents_hom_f,
    orderedSimplicialChainComplexMap_f, Iso.trans_hom, eqToIso.hom, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  simp only [← Category.assoc]
  rw [cancel_mono]
  simp only [Category.assoc]
  rw [cancel_epi]
  exact ModuleCat.hom_ext (orientedSimplicialChainEquivOrdered_comp_map K R f n)

end Bridge

end OrientedChains

/-! ### Non-degenerate witnesses on `Fin 3` -/

section Witnesses

open _root_.AbstractSimplicialComplex

private lemma mem_top_finThree_univ :
    Finset.univ.image (![0, 1, 2] : Fin 3 → Fin 3) ∈
      (⊤ : _root_.AbstractSimplicialComplex (Fin 3)).toPreAbstractSimplicialComplex := by
  rw [mem_toPreAbstractSimplicialComplex, TauCeti.AbstractSimplicialComplex.mem_top_iff]
  exact Finset.image_nonempty.mpr Finset.univ_nonempty

/-- Non-vanishing, alternating sign, and functoriality witnesses on `Fin 3` for
`PreAbstractSimplicialComplex.OrientedSimplicialChain`. -/
theorem orientedSimplicialChain_finThree_witnesses :
    let K := (⊤ : _root_.AbstractSimplicialComplex (Fin 3)).toPreAbstractSimplicialComplex
    OrientedSimplicialChain.simplex K ℤ ![0, 1, 2] ≠ 0 ∧
      OrientedSimplicialChain.simplex K ℤ ![1, 0, 2] =
        - OrientedSimplicialChain.simplex K ℤ ![0, 1, 2] ∧
      OrientedSimplicialChain.map finThreeSwapMap 2
        (OrientedSimplicialChain.simplex K ℤ ![0, 1, 2]) =
        - OrientedSimplicialChain.simplex K ℤ ![0, 1, 2] ∧
      OrientedSimplicialChain.map finThreeCollapseMap 2
        (OrientedSimplicialChain.simplex K ℤ ![0, 1, 2]) = 0 := by
  let K := (⊤ : _root_.AbstractSimplicialComplex (Fin 3)).toPreAbstractSimplicialComplex
  have hne : OrientedSimplicialChain.simplex K ℤ ![0, 1, 2] ≠ 0 := by
    intro h0
    let t : SimplexTuple K 2 := SimplexTuple.mk' ![0, 1, 2] (by decide) mem_top_finThree_univ
    have hval := congrArg (fun c : OrientedSimplicialChain K ℤ 2 ↦ c.1 t) h0
    have hself := OrientedSimplicialChain.simplex_apply_self (R := ℤ) t
    change (OrientedSimplicialChain.simplex K ℤ ![0, 1, 2]).1 t = 1 at hself
    rw [hself] at hval
    norm_num at hval
  have hswap : (![1, 0, 2] : Fin 3 → Fin 3) = ![0, 1, 2] ∘ Equiv.swap (0 : Fin 3) 1 := by
    funext i
    fin_cases i <;> rfl
  have h102 : OrientedSimplicialChain.simplex K ℤ ![1, 0, 2] =
      - OrientedSimplicialChain.simplex K ℤ ![0, 1, 2] := by
    rw [hswap, OrientedSimplicialChain.simplex_comp_perm,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)]
    simp
  have hmap_swap : OrientedSimplicialChain.map (R := ℤ) finThreeSwapMap 2
      (OrientedSimplicialChain.simplex K ℤ ![0, 1, 2]) =
      - OrientedSimplicialChain.simplex K ℤ ![0, 1, 2] := by
    rw [OrientedSimplicialChain.map_simplex finThreeSwapMap mem_top_finThree_univ]
    have hcomp : ⇑finThreeSwapMap ∘ ![0, 1, 2] = ![1, 0, 2] := by
      funext i
      fin_cases i <;> rfl
    rw [hcomp, h102]
  have hmap_coll : OrientedSimplicialChain.map (R := ℤ) finThreeCollapseMap 2
      (OrientedSimplicialChain.simplex K ℤ ![0, 1, 2]) = 0 := by
    rw [OrientedSimplicialChain.map_simplex finThreeCollapseMap mem_top_finThree_univ]
    exact OrientedSimplicialChain.simplex_eq_zero_of_not_injective fun h ↦ by
      have h01 : (⇑finThreeCollapseMap ∘ ![0, 1, 2]) (0 : Fin 3) =
          (⇑finThreeCollapseMap ∘ ![0, 1, 2]) (1 : Fin 3) := rfl
      exact absurd (h h01) (by decide)
  exact ⟨hne, h102, hmap_swap, hmap_coll⟩

/-- Boundary, face-span separation, and ordered-equivalence witness on `Fin 3`. -/
theorem orientedSimplicialChain_finThree_boundary_and_bridge :
    let K := (⊤ : _root_.AbstractSimplicialComplex (Fin 3))
    OrientedSimplicialChain.boundary K.toPreAbstractSimplicialComplex ℤ 1
        (OrientedSimplicialChain.simplex K.toPreAbstractSimplicialComplex ℤ ![0, 1, 2]) =
      OrientedSimplicialChain.simplex K.toPreAbstractSimplicialComplex ℤ ![1, 2] -
        OrientedSimplicialChain.simplex K.toPreAbstractSimplicialComplex ℤ ![0, 2] +
        OrientedSimplicialChain.simplex K.toPreAbstractSimplicialComplex ℤ ![0, 1] ∧
      OrientedSimplicialChain.simplex K.toPreAbstractSimplicialComplex ℤ ![0, 1, 2] ∉
        OrientedSimplicialChain.spanFaces K.toPreAbstractSimplicialComplex ℤ 2
          ({{0, 1}, {1, 2}} : Set (Finset (Fin 3))) ∧
      orientedSimplicialChainEquivOrdered K ℤ 2
        (OrientedSimplicialChain.simplex K.toPreAbstractSimplicialComplex ℤ ![1, 0, 2]) =
        - Finsupp.single finThreeTopCell 1 := by
  let K := (⊤ : _root_.AbstractSimplicialComplex (Fin 3))
  have hbdry :
      OrientedSimplicialChain.boundary K.toPreAbstractSimplicialComplex ℤ 1
          (OrientedSimplicialChain.simplex K.toPreAbstractSimplicialComplex ℤ ![0, 1, 2]) =
        OrientedSimplicialChain.simplex K.toPreAbstractSimplicialComplex ℤ ![1, 2] -
          OrientedSimplicialChain.simplex K.toPreAbstractSimplicialComplex ℤ ![0, 2] +
          OrientedSimplicialChain.simplex K.toPreAbstractSimplicialComplex ℤ ![0, 1] := by
    dsimp only [K]
    rw [OrientedSimplicialChain.boundary_simplex mem_top_finThree_univ, Fin.sum_univ_three]
    have h0 : (![0, 1, 2] : Fin 3 → Fin 3) ∘ Fin.succ = ![1, 2] := by
      funext i; fin_cases i <;> rfl
    have h1 : (![0, 1, 2] : Fin 3 → Fin 3) ∘ (1 : Fin 3).succAbove = ![0, 2] := by
      funext i; fin_cases i <;> rfl
    have h2 : (![0, 1, 2] : Fin 3 → Fin 3) ∘ (2 : Fin 3).succAbove = ![0, 1] := by
      funext i; fin_cases i <;> rfl
    simp [h0, h1, h2, sub_eq_add_neg]
  have hnot_span :
      OrientedSimplicialChain.simplex K.toPreAbstractSimplicialComplex ℤ ![0, 1, 2] ∉
        OrientedSimplicialChain.spanFaces K.toPreAbstractSimplicialComplex ℤ 2
          ({{0, 1}, {1, 2}} : Set (Finset (Fin 3))) := by
    rw [OrientedSimplicialChain.mem_spanFaces_iff]
    intro hmem
    let t : SimplexTuple K.toPreAbstractSimplicialComplex 2 :=
      SimplexTuple.mk' ![0, 1, 2] (by decide) mem_top_finThree_univ
    have ht0 : (OrientedSimplicialChain.simplex K.toPreAbstractSimplicialComplex ℤ ![0, 1, 2]).1 t ≠
        0 := by
      have hs := OrientedSimplicialChain.simplex_apply_self (R := ℤ) t
      change (OrientedSimplicialChain.simplex K.toPreAbstractSimplicialComplex ℤ ![0, 1, 2]).1 t =
        1 at hs
      rw [hs]
      decide
    have himg := hmem t ht0
    revert himg
    decide
  have hbridge :
      orientedSimplicialChainEquivOrdered K ℤ 2
          (OrientedSimplicialChain.simplex K.toPreAbstractSimplicialComplex ℤ ![1, 0, 2]) =
        - Finsupp.single finThreeTopCell 1 := by
    have hve : ⇑finThreeTopCell.vertexEmbedding = id := by
      refine (finThreeTopCell.strictMono_vertexEmbedding.range_inj_of_wellFoundedLT
        strictMono_id).mp ?_
      rw [Set.range_id]
      ext x
      simp only [Set.mem_range, Set.mem_univ, iff_true]
      have hx : x ∈ Finset.univ.image finThreeTopCell.vertexEmbedding := by
        rw [finThreeTopCell.image_vertexEmbedding]
        exact Finset.mem_univ x
      simpa only [Finset.mem_image, Finset.mem_univ, true_and] using hx
    have h102 : (![1, 0, 2] : Fin 3 → Fin 3) =
        ⇑finThreeTopCell.vertexEmbedding ∘ Equiv.swap (0 : Fin 3) 1 := by
      rw [hve]
      funext i
      fin_cases i <;> rfl
    rw [orientedSimplicialChainEquivOrdered_simplex, h102,
      OrderedSimplicialChain.tupleChain_vertexEmbedding_comp,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)]
    simp
  exact ⟨hbdry, hnot_span, hbridge⟩

end Witnesses

end PreAbstractSimplicialComplex
