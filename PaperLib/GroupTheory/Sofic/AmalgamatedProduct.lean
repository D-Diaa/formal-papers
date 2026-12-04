module

public import PaperLib.GroupTheory.Pushout.Amalgamated
public import PaperLib.GroupTheory.Sofic.Defs
public import Mathlib.GroupTheory.PushoutI
public import TauCeti.GroupTheory.Amenable.Basic
public import TauCeti.GroupTheory.Amenable.Foelner

import PaperLib.Dynamics.SoficMeanDimension.Quasitiling
import PaperLib.GroupTheory.Sofic.AmenableConjugacy
import PaperLib.GroupTheory.Sofic.Permanence
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.Chain
import TauCeti.GroupTheory.Amenable.DiscreteFoelner

/-!
# Pullback-Square Embeddings and Soficity of Amalgamated Free Products

This module establishes a general normal-form injectivity criterion for morphisms between indexed
amalgamated free products `Monoid.PushoutI` induced by pullback squares, and proves the
Elek–Szabó theorem (2011, Theorem 1) that amalgamated free products of arbitrary families of sofic
groups over a common subgroup admitting Følner sets (in particular, any discrete amenable subgroup)
are sofic.

## Main declarations

- `Monoid.PushoutI.lift_injective_of_pullback`: general pullback-square embedding criterion for
  maps between indexed amalgamated free products `PushoutI φ →* PushoutI ψ`.
- `Monoid.PushoutI.mapIndex`, `Monoid.PushoutI.mapIndex_def`, `Monoid.PushoutI.mapIndex_of`,
  `Monoid.PushoutI.mapIndex_base`, `Monoid.PushoutI.mapIndex_injective`: reindexing homomorphism
  for `Monoid.PushoutI` and its injectivity along injective index maps.
- `Monoid.PushoutI.isSofic_bool_of_hasFoelnerSets`, `Monoid.PushoutI.isSofic_bool_of_amenable`:
  binary Elek–Szabó theorem for amalgamated free products $G_1 *_H G_2$ over a subgroup $H$
  admitting Følner sets or discrete amenable.
- `Monoid.PushoutI.isSofic_of_hasFoelnerSets`, `Monoid.PushoutI.isSofic_of_amenable`:
  Elek–Szabó theorem for arbitrary indexed amalgamated free products $*_{H, i \in \iota} G_i$
  of sofic groups over a subgroup $H$ admitting Følner sets or discrete amenable.
-/

public section

open scoped BigOperators Pointwise

namespace Monoid.PushoutI

/-! ### 1. Pullback-square embedding criterion and reindexing -/

section PullbackEmbedding

private lemma notMem_range_of_mem_normalWord
    {ι H : Type*} [Group H] {G : ι → Type*} [∀ i, Group (G i)]
    {φ : ∀ i, H →* G i} {d : NormalWord.Transversal φ} (w : NormalWord d)
    {s : Σ i, G i} (hs : s ∈ w.toList) : s.2 ∉ (φ s.1).range := by
  intro hmem
  have heq := (d.compl s.1).1
    (a₁ := (⟨s.2, hmem⟩, ⟨1, d.one_mem s.1⟩))
    (a₂ := (⟨1, (φ s.1).range.one_mem⟩, ⟨s.2, w.normalized s.1 s.2 hs⟩)) (by simp)
  exact w.ne_one s hs (congrArg (fun p : (φ s.1).range × d.set s.1 ↦ (p.2 : G s.1)) heq).symm

private lemma lift_ofCoprodI_list_prod
    {ι ι' H K : Type*} [Group H] [Group K]
    {G : ι → Type*} [∀ i, Group (G i)] {L : ι' → Type*} [∀ j, Group (L j)]
    {φ : ∀ i, H →* G i} {ψ : ∀ j, K →* L j}
    {e : ι → ι'} {f : ∀ i, G i →* L (e i)} {k : H →* K}
    (hcomm : ∀ i, (f i).comp (φ i) = (ψ (e i)).comp k) (l : List (Σ i, G i)) :
    lift (φ := φ) (fun i ↦ (of (φ := ψ) (e i)).comp (f i)) ((base ψ).comp k)
      (fun i ↦ by
        rw [MonoidHom.comp_assoc, hcomm i, ← MonoidHom.comp_assoc, of_comp_eq_base])
      (ofCoprodI (l.map fun s ↦ CoprodI.of s.2).prod) =
      ofCoprodI ((l.map fun s : Σ i, G i ↦ (⟨e s.1, f s.1 s.2⟩ : Σ j, L j)).map
        fun s ↦ CoprodI.of s.2).prod := by
  induction l with
  | nil => simp
  | cons s l ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, ofCoprodI_of, lift_of,
      MonoidHom.comp_apply, ih]

/-- **Pullback-square embedding criterion for `Monoid.PushoutI`**: given injective families
`φ : ∀ i, H →* G i` and `ψ : ∀ j, K →* L j`, an injective reindexing `e : ι → ι'`, an injective
base homomorphism `k : H →* K`, and factor homomorphisms `f : ∀ i, G i →* L (e i)` making each
square commute (`(f i).comp (φ i) = (ψ (e i)).comp k`) and satisfy the pullback condition
`f i g ∈ (ψ (e i)).range → g ∈ (φ i).range`, the induced homomorphism
`PushoutI φ →* PushoutI ψ` is injective. -/
theorem lift_injective_of_pullback
    {ι ι' H K : Type*} [Group H] [Group K]
    {G : ι → Type*} [∀ i, Group (G i)] {L : ι' → Type*} [∀ j, Group (L j)]
    {φ : ∀ i, H →* G i} {ψ : ∀ j, K →* L j}
    (hφ : ∀ i, Function.Injective (φ i)) (hψ : ∀ j, Function.Injective (ψ j))
    {e : ι → ι'} (he : Function.Injective e) {f : ∀ i, G i →* L (e i)}
    {k : H →* K} (hk : Function.Injective k)
    (hcomm : ∀ i, (f i).comp (φ i) = (ψ (e i)).comp k)
    (hpull : ∀ i (g : G i), f i g ∈ (ψ (e i)).range → g ∈ (φ i).range) :
    Function.Injective
      (lift (φ := φ)
        (fun i ↦ (of (φ := ψ) (e i)).comp (f i)) ((base ψ).comp k)
        (fun i ↦ by
          rw [MonoidHom.comp_assoc, hcomm i, ← MonoidHom.comp_assoc, of_comp_eq_base])) := by
  classical
  let Φ := lift (φ := φ) (fun i ↦ (of (φ := ψ) (e i)).comp (f i)) ((base ψ).comp k)
    (fun i ↦ by rw [MonoidHom.comp_assoc, hcomm i, ← MonoidHom.comp_assoc, of_comp_eq_base])
  rw [injective_iff_map_eq_one]
  intro x hx
  rcases NormalWord.transversal_nonempty φ hφ with ⟨d⟩
  let w : NormalWord d := NormalWord.equiv x
  have hwx : w.prod = x := NormalWord.equiv.symm_apply_apply x
  cases hlist : w.toList with
  | nil =>
    have hxbase : x = base φ w.head := by
      rw [← hwx, NormalWord.prod, CoprodI.Word.prod, hlist, List.map_nil, List.prod_nil,
        map_one, mul_one]
    rw [hxbase] at hx ⊢
    have hkhead : base ψ (k w.head) = base ψ (k 1) := by simpa [Φ, lift_base] using hx
    simp [hk (base_injective hψ hkhead)]
  | cons a l =>
    let l' : List (Σ j, L j) := w.toList.map fun s ↦ ⟨e s.1, f s.1 s.2⟩
    have hred : ∀ s' ∈ l', s'.2 ∉ (ψ s'.1).range := by
      rintro s' hs'
      rcases List.mem_map.mp hs' with ⟨s, hs, rfl⟩
      exact fun hmem ↦ notMem_range_of_mem_normalWord w hs (hpull s.1 s.2 hmem)
    let w' : CoprodI.Word L :=
      { toList := l'
        ne_one := fun s' hs' h1 ↦ hred s' hs' (h1.symm ▸ (ψ s'.1).range.one_mem)
        chain_ne := by
          rw [List.isChain_map]
          exact w.chain_ne.imp fun _ _ hne ↦ he.ne hne }
    have hprod_eq : base ψ (k w.head) * ofCoprodI w'.prod = 1 := by
      change base ψ (k w.head) *
        ofCoprodI ((w.toList.map fun s ↦ (⟨e s.1, f s.1 s.2⟩ : Σ j, L j)).map
          fun s ↦ CoprodI.of s.2).prod = 1
      rw [← lift_ofCoprodI_list_prod hcomm w.toList]
      have hx' : Φ (base φ w.head * ofCoprodI w.toWord.prod) = 1 := by
        rwa [← NormalWord.prod, hwx]
      simpa [Φ, map_mul, lift_base, CoprodI.Word.prod] using hx'
    have hmem_range : ofCoprodI w'.prod ∈ (base ψ).range :=
      ⟨(k w.head)⁻¹, by rw [map_inv]; exact (eq_inv_of_mul_eq_one_right hprod_eq).symm⟩
    have hw'_red : Reduced ψ w' := hred
    have hnil : l' = [] := congrArg CoprodI.Word.toList
      (Reduced.eq_empty_of_mem_range hψ hw'_red hmem_range)
    simp [l', hlist] at hnil

/-- Reindexing homomorphism `PushoutI (fun i ↦ φ (e i)) →* PushoutI φ` induced by `e : ι → ι'`. -/
def mapIndex {ι ι' H : Type*} [Monoid H] {G : ι' → Type*} [∀ j, Monoid (G j)]
    (φ : ∀ j, H →* G j) (e : ι → ι') : PushoutI (fun i : ι ↦ φ (e i)) →* PushoutI φ :=
  lift (fun i ↦ of (e i)) (base φ) (fun i ↦ of_comp_eq_base (e i))

/-- Definitional unfolding of `Monoid.PushoutI.mapIndex`. -/
theorem mapIndex_def {ι ι' H : Type*} [Monoid H] {G : ι' → Type*} [∀ j, Monoid (G j)]
    (φ : ∀ j, H →* G j) (e : ι → ι') :
    mapIndex φ e = lift (fun i ↦ of (e i)) (base φ) (fun i ↦ of_comp_eq_base (e i)) := by rfl

/-- Action of `Monoid.PushoutI.mapIndex` on factor inclusions. -/
@[simp]
theorem mapIndex_of {ι ι' H : Type*} [Monoid H] {G : ι' → Type*} [∀ j, Monoid (G j)]
    (φ : ∀ j, H →* G j) (e : ι → ι') (i : ι) (g : G (e i)) :
    mapIndex φ e (of i g) = of (e i) g := by rw [mapIndex_def, lift_of]

/-- Action of `Monoid.PushoutI.mapIndex` on the amalgamated base group. -/
@[simp]
theorem mapIndex_base {ι ι' H : Type*} [Monoid H] {G : ι' → Type*} [∀ j, Monoid (G j)]
    (φ : ∀ j, H →* G j) (e : ι → ι') (h : H) :
    mapIndex φ e (base (fun i ↦ φ (e i)) h) = base φ h := by rw [mapIndex_def, lift_base]

/-- Reindexing along an injective index map `e : ι → ι'` yields an injective homomorphism
`PushoutI (fun i ↦ φ (e i)) →* PushoutI φ` whenever every `φ j` is injective. -/
theorem mapIndex_injective {ι ι' H : Type*} [Group H] {G : ι' → Type*} [∀ j, Group (G j)]
    {φ : ∀ j, H →* G j} (hφ : ∀ j, Function.Injective (φ j))
    {e : ι → ι'} (he : Function.Injective e) : Function.Injective (mapIndex φ e) := by
  rw [mapIndex_def]
  exact lift_injective_of_pullback (fun i ↦ hφ (e i)) hφ he
    (f := fun i ↦ MonoidHom.id (G (e i))) (k := MonoidHom.id H)
    Function.injective_id (fun _ ↦ rfl) (fun _ _ h ↦ h)

end PullbackEmbedding

/-! ### 2. Normal-word alternating evaluation and finite-set almost-multiplicativity -/

section BinaryAlmostMult

private def evalWord {G : Bool → Type*} {M : ℕ} (ρ : ∀ b : Bool, G b → Equiv.Perm (Fin M))
    (l : List (Σ b : Bool, G b)) : Equiv.Perm (Fin M) :=
  l.foldr (fun s acc ↦ ρ s.1 s.2 * acc) 1

private lemma evalWord_nil {G : Bool → Type*} {M : ℕ} (ρ : ∀ b : Bool, G b → Equiv.Perm (Fin M)) :
    evalWord ρ [] = 1 := rfl

private lemma evalWord_cons {G : Bool → Type*} {M : ℕ} (ρ : ∀ b : Bool, G b → Equiv.Perm (Fin M))
    (s : Σ b : Bool, G b) (l : List (Σ b : Bool, G b)) :
    evalWord ρ (s :: l) = ρ s.1 s.2 * evalWord ρ l := rfl

variable {H : Type*} [Group H] {G : Bool → Type*} [∀ b, Group (G b)] {φ : ∀ b, H →* G b}

private def evalNW {d : NormalWord.Transversal φ} {M : ℕ}
    (ρ : ∀ b : Bool, G b → Equiv.Perm (Fin M)) (w : NormalWord d) : Equiv.Perm (Fin M) :=
  ρ false (φ false w.head) * evalWord ρ w.toList

private noncomputable def altList {d : NormalWord.Transversal φ} (w : NormalWord d) :
    List (Σ b : Bool, G b) :=
  let := Classical.propDecidable
  match w.toList with
  | [] => if w.head = 1 then [] else [⟨false, φ false w.head⟩]
  | ⟨b, g⟩ :: l => ⟨b, φ b w.head * g⟩ :: l

private noncomputable def evalAlt {d : NormalWord.Transversal φ} {M : ℕ}
    (ρ : ∀ b : Bool, G b → Equiv.Perm (Fin M)) (w : NormalWord d) : Equiv.Perm (Fin M) :=
  evalWord ρ (altList w)

private lemma evalAlt_empty {d : NormalWord.Transversal φ} {M : ℕ}
    (ρ : ∀ b : Bool, G b → Equiv.Perm (Fin M)) :
    evalAlt ρ (NormalWord.empty (d := d)) = 1 := by simp [evalAlt, altList, evalWord]

private lemma altList_chain_ne {d : NormalWord.Transversal φ} (w : NormalWord d) :
    (altList w).IsChain fun a b ↦ a.1 ≠ b.1 := by
  cases h : w.toList with
  | nil => simp only [altList, h]; split_ifs <;> simp
  | cons s l =>
    rcases s with ⟨b, g⟩
    have hc := w.chain_ne; rw [h] at hc; simp only [altList, h]
    cases l with
    | nil => simp
    | cons _ _ => rw [List.isChain_cons_cons] at hc ⊢; exact hc

private lemma altList_notMem_range_of_two_le {d : NormalWord.Transversal φ} (w : NormalWord d)
    (hlen : 2 ≤ (altList w).length) : ∀ s ∈ altList w, s.2 ∉ (φ s.1).range := by
  cases h : w.toList with
  | nil => simp only [altList, h] at hlen; split_ifs at hlen <;> simp at hlen
  | cons s₀ l =>
    rcases s₀ with ⟨b₀, g₀⟩
    simp only [altList, h, List.mem_cons]
    rintro s (rfl | hs)
    · intro hmem
      exact notMem_range_of_mem_normalWord w (h ▸ List.mem_cons_self)
        (by simpa using (φ b₀).range.mul_mem ((φ b₀).range.inv_mem ⟨w.head, rfl⟩) hmem)
    · exact notMem_range_of_mem_normalWord w (h ▸ List.mem_cons_of_mem _ hs)

private lemma altList_singleton_ne_one {d : NormalWord.Transversal φ} (w : NormalWord d)
    {s : Σ b : Bool, G b} (hs : altList w = [s]) : s.2 ≠ 1 := by
  cases h : w.toList with
  | nil =>
    simp only [altList, h] at hs
    by_cases h1 : w.head = 1
    · simp [h1] at hs
    · simp only [h1, ↓reduceIte, List.cons.injEq, and_true] at hs; subst hs
      exact fun heq ↦ h1 (d.injective false (heq.trans (φ false).map_one.symm))
  | cons s₀ l =>
    rcases s₀ with ⟨b₀, g₀⟩
    simp only [altList, h, List.cons.injEq] at hs
    rcases hs with ⟨rfl, rfl⟩; intro heq; dsimp only at heq
    have h0 := (φ b₀).range.mul_mem ((φ b₀).range.inv_mem ⟨w.head, rfl⟩)
      (heq.symm ▸ (φ b₀).range.one_mem)
    rw [inv_mul_cancel_left] at h0
    exact notMem_range_of_mem_normalWord w (h ▸ List.mem_cons_self) h0

private lemma altList_ne_nil_of_ne_empty {d : NormalWord.Transversal φ} {w : NormalWord d}
    (hne : w ≠ NormalWord.empty) : altList w ≠ [] := by
  cases h : w.toList with
  | nil =>
    simp only [altList, h]; split_ifs with h1
    · exact False.elim (hne (NormalWord.ext h1 h))
    · simp
  | cons s _ => rcases s with ⟨_, _⟩; simp [altList, h]

private lemma normHammingDist_rho_agree {M : ℕ} {ρ : ∀ b : Bool, G b → Equiv.Perm (Fin M)}
    {δ : ℝ} (hδ : 0 ≤ δ) {h : H}
    (hagree : (ρ false (φ false h)).normHammingDist (ρ true (φ true h)) ≤ δ) (b : Bool) :
    (ρ false (φ false h)).normHammingDist (ρ b (φ b h)) ≤ δ := by
  cases b <;> [simpa using hδ; exact hagree]

private lemma evalWord_eq_equivPair [∀ b, DecidableEq (G b)] {M : ℕ}
    {ρ : ∀ b : Bool, G b → Equiv.Perm (Fin M)} (h1 : ∀ b, ρ b 1 = 1)
    (b : Bool) (u : CoprodI.Word G) :
    evalWord ρ u.toList =
      ρ b (CoprodI.Word.equivPair b u).head *
        evalWord ρ (CoprodI.Word.equivPair b u).tail.toList := by
  have hr : ∀ q : CoprodI.Word.Pair G b,
      evalWord ρ (CoprodI.Word.rcons q).toList = ρ b q.head * evalWord ρ q.tail.toList := fun q ↦ by
    by_cases hq : q.head = 1 <;> simp [CoprodI.Word.rcons, hq, h1 b, evalWord_cons]
  simpa [← CoprodI.Word.equivPair_symm] using hr (CoprodI.Word.equivPair b u)

private def AlmostPair (φ : ∀ b, H →* G b) (S : ∀ b, Finset (G b)) (K : Finset H) (η δ : ℝ)
    {M : ℕ} (ρ : ∀ b, G b → Equiv.Perm (Fin M)) : Prop :=
  0 ≤ η ∧ 0 ≤ δ ∧ (∀ b, ρ b 1 = 1) ∧
    (∀ b, ∀ g₁ ∈ S b, ∀ g₂ ∈ S b, (ρ b g₁ * ρ b g₂).normHammingDist (ρ b (g₁ * g₂)) ≤ η) ∧
    ∀ h ∈ K, (ρ false (φ false h)).normHammingDist (ρ true (φ true h)) ≤ δ

private lemma AlmostPair.mono {S S' : ∀ b, Finset (G b)} {K K' : Finset H} {η δ : ℝ} {M : ℕ}
    {ρ : ∀ b, G b → Equiv.Perm (Fin M)} (h : AlmostPair φ S' K' η δ ρ)
    (hS : ∀ b, S b ⊆ S' b) (hK : K ⊆ K') : AlmostPair φ S K η δ ρ :=
  ⟨h.1, h.2.1, h.2.2.1, fun b g₁ hg₁ g₂ hg₂ ↦ h.2.2.2.1 b g₁ (hS b hg₁) g₂ (hS b hg₂),
    fun x hx ↦ h.2.2.2.2 x (hK hx)⟩

private lemma normHammingDist_evalAlt_evalNW {d : NormalWord.Transversal φ} {M : ℕ}
    {ρ : ∀ b : Bool, G b → Equiv.Perm (Fin M)} {S : ∀ b, Finset (G b)} {K : Finset H} {η δ : ℝ}
    (hp : AlmostPair φ S K η δ ρ) (w : NormalWord d) (hhead : w.head ∈ K)
    (hS : ∀ b g, w.toList.head? = some ⟨b, g⟩ → φ b w.head ∈ S b ∧ g ∈ S b) :
    (evalAlt ρ w).normHammingDist (evalNW ρ w) ≤ η + δ := by
  rcases hp with ⟨hη, hδ, h1, hmul, hagree⟩
  cases h : w.toList with
  | nil =>
    simp only [evalAlt, altList, evalNW, h, evalWord_nil, mul_one]
    split_ifs with hw1
    · simp [evalWord_nil, hw1, h1 false]; linarith
    · simp [evalWord_cons, evalWord_nil]; linarith
  | cons s l =>
    rcases s with ⟨b, g⟩; have ⟨hφS, hgS⟩ := hS b g (by simp [h])
    simp only [evalAlt, altList, evalNW, h, evalWord_cons, ← mul_assoc]
    rw [Equiv.Perm.normHammingDist_mul_right]
    refine (Equiv.Perm.normHammingDist_triangle _ (ρ b (φ b w.head) * ρ b g) _).trans ?_
    rw [Equiv.Perm.normHammingDist_comm (ρ b (φ b w.head * g)),
      Equiv.Perm.normHammingDist_mul_right, Equiv.Perm.normHammingDist_comm (ρ b (φ b w.head))]
    exact add_le_add (hmul b _ hφS _ hgS) (normHammingDist_rho_agree hδ (hagree w.head hhead) b)

private lemma normHammingDist_evalNW_equivPair [∀ b, DecidableEq (G b)]
    {d : NormalWord.Transversal φ} {M : ℕ} {ρ : ∀ b : Bool, G b → Equiv.Perm (Fin M)}
    {S : ∀ b, Finset (G b)} {K : Finset H} {η δ : ℝ} (hp : AlmostPair φ S K η δ ρ)
    (b : Bool) (w : NormalWord d) (hhead : w.head ∈ K) (hφS : φ b w.head ∈ S b)
    (hqS : (CoprodI.Word.equivPair b w.toWord).head ∈ S b) :
    (evalNW ρ w).normHammingDist
      (ρ b (NormalWord.equivPair b w).head *
        evalWord ρ (NormalWord.equivPair b w).tail.toList) ≤ η + δ := by
  rcases hp with ⟨_, hδ, h1, hmul, hagree⟩
  let q := CoprodI.Word.equivPair b w.toWord
  rw [show (NormalWord.equivPair b w).head = φ b w.head * q.head by
      simp [NormalWord.equivPair, CoprodI.Word.equivPair_smul_same, q],
    show (NormalWord.equivPair b w).tail = q.tail by
      simp [NormalWord.equivPair, CoprodI.Word.equivPair_smul_same, q]]
  dsimp only [evalNW]
  rw [evalWord_eq_equivPair h1 b w.toWord, ← mul_assoc, Equiv.Perm.normHammingDist_mul_right]
  refine (Equiv.Perm.normHammingDist_triangle _ (ρ b (φ b w.head) * ρ b q.head) _).trans ?_
  rw [Equiv.Perm.normHammingDist_mul_right]
  linarith [normHammingDist_rho_agree hδ (hagree w.head hhead) b, hmul b _ hφS _ hqS]

private lemma exists_finsets_evalNW_smul_of [∀ b, DecidableEq (G b)]
    {d : NormalWord.Transversal φ} (b : Bool) (g : G b) (w : NormalWord d) :
    ∃ (S : ∀ b' : Bool, Finset (G b')) (K : Finset H),
      ∀ {M : ℕ} {ρ : ∀ b', G b' → Equiv.Perm (Fin M)} {η δ : ℝ}, AlmostPair φ S K η δ ρ →
        (ρ b g * evalNW ρ w).normHammingDist (evalNW ρ (of (φ := φ) b g • w)) ≤
          3 * (η + δ) := by
  classical
  let w' : NormalWord d := of (φ := φ) b g • w
  let p := NormalWord.equivPair b w
  let q := CoprodI.Word.equivPair b w.toWord
  let q' := CoprodI.Word.equivPair b w'.toWord
  let S : ∀ b' : Bool, Finset (G b') := fun b' ↦
    if hb : b' = b then hb ▸ ({g, p.head, φ b w.head, q.head, φ b w'.head, q'.head} : Finset (G b))
    else ∅
  refine ⟨S, {w.head, w'.head}, fun {M} {ρ} {η} {δ} hp ↦ ?_⟩
  have hSb : S b = {g, p.head, φ b w.head, q.head, φ b w'.head, q'.head} := by simp [S]
  have h1d := normHammingDist_evalNW_equivPair hp b w (by simp) (by simp [hSb]) (by simp [hSb, q])
  have hp'_eq : NormalWord.equivPair b w' = { p with head := g * p.head } := by
    simp [w', NormalWord.summand_smul_def, p]
  have h2d :
      (evalNW ρ w').normHammingDist (ρ b (g * p.head) * evalWord ρ p.tail.toList) ≤ η + δ := by
    simpa [hp'_eq] using normHammingDist_evalNW_equivPair hp b w' (by simp)
      (by simp [hSb]) (by simp [hSb, q'])
  have h3d : (ρ b g * (ρ b p.head * evalWord ρ p.tail.toList)).normHammingDist
      (ρ b (g * p.head) * evalWord ρ p.tail.toList) ≤ η := by
    rw [← mul_assoc, Equiv.Perm.normHammingDist_mul_right]
    exact hp.2.2.2.1 b g (by simp [hSb]) p.head (by simp [hSb])
  have ht1 := Equiv.Perm.normHammingDist_triangle (ρ b g * evalNW ρ w)
    (ρ b g * (ρ b p.head * evalWord ρ p.tail.toList)) (evalNW ρ w')
  have ht2 := Equiv.Perm.normHammingDist_triangle
    (ρ b g * (ρ b p.head * evalWord ρ p.tail.toList))
    (ρ b (g * p.head) * evalWord ρ p.tail.toList) (evalNW ρ w')
  rw [Equiv.Perm.normHammingDist_mul_left] at ht1
  rw [Equiv.Perm.normHammingDist_comm (ρ b (g * p.head) * evalWord ρ p.tail.toList)] at ht2
  have := hp.2.1; linarith

private lemma exists_finsets_evalWord_smul [∀ b, DecidableEq (G b)]
    {d : NormalWord.Transversal φ} (l : List (Σ b : Bool, G b)) (w : NormalWord d) :
    ∃ (S : ∀ b : Bool, Finset (G b)) (K : Finset H),
      ∀ {M : ℕ} {ρ : ∀ b, G b → Equiv.Perm (Fin M)} {η δ : ℝ}, AlmostPair φ S K η δ ρ →
        (evalWord ρ l * evalNW ρ w).normHammingDist
          (evalNW ρ (ofCoprodI (φ := φ) (l.map fun s ↦ CoprodI.of s.2).prod • w)) ≤
          ((3 * l.length : ℕ) : ℝ) * (η + δ) := by
  classical
  induction l with
  | nil => exact ⟨fun _ ↦ ∅, ∅, fun _ ↦ by simp [evalWord]⟩
  | cons s l ih =>
    rcases s with ⟨b, g⟩; obtain ⟨S₁, K₁, h₁⟩ := ih
    let w₁ : NormalWord d := ofCoprodI (φ := φ) (l.map fun s ↦ CoprodI.of s.2).prod • w
    obtain ⟨S₂, K₂, h₂⟩ := exists_finsets_evalNW_smul_of b g w₁
    refine ⟨fun b' ↦ S₁ b' ∪ S₂ b', K₁ ∪ K₂, fun {M} {ρ} {η} {δ} hp ↦ ?_⟩
    have hs1 := h₁ (hp.mono (fun _ ↦ Finset.subset_union_left) Finset.subset_union_left)
    have hs2 := h₂ (hp.mono (fun _ ↦ Finset.subset_union_right) Finset.subset_union_right)
    rw [show ofCoprodI (φ := φ) ((⟨b, g⟩ :: l).map fun s ↦ CoprodI.of s.2).prod • w =
        of (φ := φ) b g • w₁ by simp [w₁, map_mul, ofCoprodI_of, mul_smul],
      evalWord_cons, mul_assoc]
    have ht := Equiv.Perm.normHammingDist_triangle (ρ b g * (evalWord ρ l * evalNW ρ w))
      (ρ b g * evalNW ρ w₁) (evalNW ρ (of (φ := φ) b g • w₁))
    rw [Equiv.Perm.normHammingDist_mul_left] at ht
    change (evalWord ρ l * evalNW ρ w).normHammingDist (evalNW ρ w₁) ≤ _ at hs1
    simp only [List.length_cons, Nat.mul_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      mul_one] at hs1 ⊢
    linarith

private lemma exists_finsets_evalAlt_pair [∀ b, DecidableEq (G b)]
    {d : NormalWord.Transversal φ} (x y : PushoutI φ) :
    ∃ (S : ∀ b : Bool, Finset (G b)) (K : Finset H) (C : ℕ),
      ∀ {M : ℕ} {ρ : ∀ b, G b → Equiv.Perm (Fin M)} {η δ : ℝ}, AlmostPair φ S K η δ ρ →
        (evalAlt ρ (NormalWord.equiv (d := d) x) *
            evalAlt ρ (NormalWord.equiv (d := d) y)).normHammingDist
          (evalAlt ρ (NormalWord.equiv (d := d) (x * y))) ≤ (C : ℝ) * (η + δ) := by
  classical
  let wx := NormalWord.equiv (d := d) x
  let wy := NormalWord.equiv (d := d) y
  let wxy := NormalWord.equiv (d := d) (x * y)
  let w₁ : NormalWord d := ofCoprodI (φ := φ) wx.toWord.prod • wy
  obtain ⟨S₀, K₀, h₀⟩ := exists_finsets_evalWord_smul wx.toList wy
  let headSet (w : NormalWord d) (b : Bool) : Finset (G b) :=
    match w.toList with
    | [] => ∅
    | ⟨b', g⟩ :: _ => if hb : b = b' then hb ▸ ({φ b' w.head, g} : Finset (G b')) else ∅
  let S_base : ∀ b : Bool, Finset (G b) := fun b ↦
    if hb : b = false then hb ▸ ({φ false wx.head, φ false w₁.head} : Finset (G false)) else ∅
  let S : ∀ b : Bool, Finset (G b) := fun b ↦
    S₀ b ∪ headSet wx b ∪ headSet wy b ∪ headSet wxy b ∪ S_base b
  let K : Finset H := K₀ ∪ {wx.head, wy.head, wxy.head}
  refine ⟨S, K, 3 * wx.toList.length + 4, fun {M} {ρ} {η} {δ} hp ↦ ?_⟩
  have hheadS : ∀ (w : NormalWord d), (∀ b, headSet w b ⊆ S b) →
      ∀ b g, w.toList.head? = some ⟨b, g⟩ → φ b w.head ∈ S b ∧ g ∈ S b := fun w hsub b g hg ↦ by
    cases hw : w.toList with
    | nil => simp [hw] at hg
    | cons s l =>
      rw [hw] at hg; simp only [List.head?_cons, Option.some.injEq] at hg; subst hg
      have hhs : headSet w b = {φ b w.head, g} := by simp [headSet, hw]
      exact ⟨hsub b (by simp [hhs]), hsub b (by simp [hhs])⟩
  have hax := normHammingDist_evalAlt_evalNW hp wx (by simp [K])
    (hheadS wx fun b z hz ↦ by simp [S, hz])
  have hay := normHammingDist_evalAlt_evalNW hp wy (by simp [K])
    (hheadS wy fun b z hz ↦ by simp [S, hz])
  have haxy := normHammingDist_evalAlt_evalNW hp wxy (by simp [K])
    (hheadS wxy fun b z hz ↦ by simp [S, hz])
  have hword := h₀ (hp.mono (fun _ _ hz ↦ by simp [S, hz]) Finset.subset_union_left)
  have hwxy_eq : wxy = base φ wx.head • w₁ := by
    have hxw : x = base φ wx.head * ofCoprodI wx.toWord.prod :=
      (NormalWord.equiv.symm_apply_apply x).symm
    change (x * y) • NormalWord.empty (d := d) =
      base φ wx.head • (ofCoprodI (φ := φ) wx.toWord.prod • (y • NormalWord.empty (d := d)))
    rw [mul_smul, hxw, mul_smul]
  have hbase_step :
      (ρ false (φ false wx.head) * evalNW ρ w₁).normHammingDist (evalNW ρ wxy) ≤ η := by
    rw [hwxy_eq]; dsimp only [evalNW]
    change (ρ false (φ false wx.head) *
        (ρ false (φ false w₁.head) * evalWord ρ w₁.toList)).normHammingDist
      (ρ false (φ false (wx.head * w₁.head)) * evalWord ρ w₁.toList) ≤ η
    rw [map_mul, ← mul_assoc, Equiv.Perm.normHammingDist_mul_right]
    exact hp.2.2.2.1 false _ (by simp [S, S_base]) _ (by simp [S, S_base])
  have hnw_mul : (evalNW ρ wx * evalNW ρ wy).normHammingDist (evalNW ρ wxy) ≤
      ((3 * wx.toList.length : ℕ) : ℝ) * (η + δ) + η := by
    have ht := Equiv.Perm.normHammingDist_triangle
      (ρ false (φ false wx.head) * (evalWord ρ wx.toList * evalNW ρ wy))
      (ρ false (φ false wx.head) * evalNW ρ w₁) (evalNW ρ wxy)
    rw [Equiv.Perm.normHammingDist_mul_left] at ht
    simpa [evalNW, mul_assoc] using ht.trans (add_le_add hword hbase_step)
  have h12 := (Equiv.Perm.normHammingDist_mul_le_add
    (evalAlt ρ wx) (evalAlt ρ wy) (evalNW ρ wx) (evalNW ρ wy)).trans (add_le_add hax hay)
  have ht1 := Equiv.Perm.normHammingDist_triangle
    (evalAlt ρ wx * evalAlt ρ wy) (evalNW ρ wx * evalNW ρ wy) (evalAlt ρ wxy)
  have ht2 := Equiv.Perm.normHammingDist_triangle
    (evalNW ρ wx * evalNW ρ wy) (evalNW ρ wxy) (evalAlt ρ wxy)
  rw [Equiv.Perm.normHammingDist_comm (evalNW ρ wxy) (evalAlt ρ wxy)] at ht2
  have := hp.2.1; push_cast at hnw_mul ⊢; linarith

private lemma exists_finsets_evalAlt_mul [∀ b, DecidableEq (G b)]
    {d : NormalWord.Transversal φ} (F : Finset (PushoutI φ)) :
    ∃ (S : ∀ b : Bool, Finset (G b)) (K : Finset H) (C : ℕ), 0 < C ∧
      ∀ {M : ℕ} {ρ : ∀ b, G b → Equiv.Perm (Fin M)} {η δ : ℝ}, AlmostPair φ S K η δ ρ →
        ∀ x ∈ F, ∀ y ∈ F,
          (evalAlt ρ (NormalWord.equiv (d := d) x) *
              evalAlt ρ (NormalWord.equiv (d := d) y)).normHammingDist
            (evalAlt ρ (NormalWord.equiv (d := d) (x * y))) ≤ (C : ℝ) * (η + δ) := by
  classical
  choose Sp Kp Cp hpair using fun p : PushoutI φ × PushoutI φ ↦
    exists_finsets_evalAlt_pair (d := d) p.1 p.2
  refine ⟨fun b ↦ (F ×ˢ F).biUnion fun p ↦ Sp p b, (F ×ˢ F).biUnion Kp, (F ×ˢ F).sup Cp + 1,
    Nat.succ_pos _, fun hp x hx y hy ↦ ?_⟩
  have hxy : (x, y) ∈ F ×ˢ F := Finset.mem_product.mpr ⟨hx, hy⟩
  have hC : (Cp (x, y) : ℝ) ≤ (((F ×ˢ F).sup Cp + 1 : ℕ) : ℝ) := by
    exact_mod_cast (Finset.le_sup (f := Cp) hxy).trans (Nat.le_succ _)
  exact (hpair (x, y) (hp.mono
      (fun b g hg ↦ Finset.mem_biUnion.mpr ⟨(x, y), hxy, hg⟩)
      (fun h hh ↦ Finset.mem_biUnion.mpr ⟨(x, y), hxy, hh⟩))).trans
    (mul_le_mul_of_nonneg_right hC (add_nonneg hp.1 hp.2.1))

end BinaryAlmostMult

/-! ### 3. Fiber-word dynamics and binary Elek–Szabó theorem -/

section BinarySofic

section FiberWord

variable {H : Type*} [Group H] {G : Bool → Type*} [∀ b, Group (G b)]
  {φ : ∀ b, H →* G b} {D N m k : ℕ}
  {E : Fin k → Finset H} {F_Q : Finset H} {δ_Q : ℝ}
  {ρ₀ : ∀ b : Bool, G b → Equiv.Perm (Fin D)}
  {idx : Fin m → Fin k} {c : Fin m → Fin D} {D' : Fin m → Finset H}

private noncomputable def tileOpt
    (_hQ : Dynamics.IsSoficQuasitiling E F_Q δ_Q (fun h ↦ ρ₀ false (φ false h)) idx c D')
    (v : Fin D) : Option (Fin m) :=
  let := Classical.propDecidable
  if hv : ∃ (t : Fin m) (s : H), s ∈ D' t ∧ ρ₀ false (φ false s) (c t) = v then some hv.choose
  else none

private lemma tileOpt_apply_tile
    (hQ : Dynamics.IsSoficQuasitiling E F_Q δ_Q (fun h ↦ ρ₀ false (φ false h)) idx c D')
    {t : Fin m} {s : H} (hs : s ∈ D' t) : tileOpt hQ (ρ₀ false (φ false s) (c t)) = some t := by
  have hv : ∃ (t' : Fin m) (s' : H), s' ∈ D' t' ∧
      ρ₀ false (φ false s') (c t') = ρ₀ false (φ false s) (c t) := ⟨t, s, hs, rfl⟩
  rw [show tileOpt hQ (ρ₀ false (φ false s) (c t)) = some hv.choose from
    dite_eq_left_of_eq_true (eq_true hv)]
  exact congrArg some
    (hQ.eq_and_eq_of_tile_eq hv.choose_spec.choose_spec.1 hs hv.choose_spec.choose_spec.2).1

private lemma tileOpt_eq_some_iff
    (hQ : Dynamics.IsSoficQuasitiling E F_Q δ_Q (fun h ↦ ρ₀ false (φ false h)) idx c D')
    {v : Fin D} {t : Fin m} :
    tileOpt hQ v = some t ↔ ∃ s ∈ D' t, ρ₀ false (φ false s) (c t) = v := by
  refine ⟨fun h ↦ ?_, fun ⟨s, hs, hv⟩ ↦ hv ▸ tileOpt_apply_tile hQ hs⟩
  by_cases hv : ∃ (t' : Fin m) (s : H), s ∈ D' t' ∧ ρ₀ false (φ false s) (c t') = v
  · rcases hv with ⟨t', s, hs, rfl⟩
    rw [tileOpt_apply_tile hQ hs, Option.some.injEq] at h; subst h; exact ⟨s, hs, rfl⟩
  · rw [show tileOpt hQ v = none from dite_eq_right_of_eq_false (eq_false hv)] at h; cases h

private lemma mem_coveredFinset_iff_isSome
    (hQ : Dynamics.IsSoficQuasitiling E F_Q δ_Q (fun h ↦ ρ₀ false (φ false h)) idx c D')
    {v : Fin D} : v ∈ hQ.coveredFinset ↔ ∃ t : Fin m, tileOpt hQ v = some t :=
  ⟨fun hv ↦ by
    rcases Finset.mem_biUnion.mp hv with ⟨t, _, himg⟩
    rcases Finset.mem_image.mp himg with ⟨s, hs, rfl⟩; exact ⟨t, tileOpt_apply_tile hQ hs⟩,
   fun ⟨t, ht⟩ ↦ by
    rcases (tileOpt_eq_some_iff hQ).mp ht with ⟨s, hs, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, Finset.mem_image_of_mem _ hs⟩⟩

private noncomputable def fiberWord
    (hQ : Dynamics.IsSoficQuasitiling E F_Q δ_Q (fun h ↦ ρ₀ false (φ false h)) idx c D')
    (ρ₀ : ∀ b : Bool, G b → Equiv.Perm (Fin D)) :
    List (Σ b : Bool, G b) → Fin D → List (Fin m × Bool)
  | [], _ => []
  | ⟨false, _⟩ :: l, v => fiberWord hQ ρ₀ l v
  | ⟨true, g⟩ :: l, v =>
    match tileOpt hQ (ρ₀ true g (evalWord ρ₀ l v)), tileOpt hQ (evalWord ρ₀ l v) with
    | some t₂, some t₁ => (t₂, true) :: (t₁, false) :: fiberWord hQ ρ₀ l v
    | _, _ => fiberWord hQ ρ₀ l v

private def AllCovered
    (hQ : Dynamics.IsSoficQuasitiling E F_Q δ_Q (fun h ↦ ρ₀ false (φ false h)) idx c D')
    (ρ₀ : ∀ b : Bool, G b → Equiv.Perm (Fin D)) : List (Σ b : Bool, G b) → Fin D → Prop
  | [], v => v ∈ hQ.coveredFinset
  | a :: l, v => AllCovered hQ ρ₀ l v ∧ evalWord ρ₀ (a :: l) v ∈ hQ.coveredFinset

private def DiffTiles
    (hQ : Dynamics.IsSoficQuasitiling E F_Q δ_Q (fun h ↦ ρ₀ false (φ false h)) idx c D')
    (ρ₀ : ∀ b : Bool, G b → Equiv.Perm (Fin D)) : List (Σ b : Bool, G b) → Fin D → Prop
  | [], _ => True
  | a :: l, v =>
    DiffTiles hQ ρ₀ l v ∧ tileOpt hQ (evalWord ρ₀ (a :: l) v) ≠ tileOpt hQ (evalWord ρ₀ l v)

private instance instDecidableAllCovered
    (hQ : Dynamics.IsSoficQuasitiling E F_Q δ_Q (fun h ↦ ρ₀ false (φ false h)) idx c D')
    (ρ₀ : ∀ b : Bool, G b → Equiv.Perm (Fin D)) :
    ∀ (l : List (Σ b : Bool, G b)) (v : Fin D), Decidable (AllCovered hQ ρ₀ l v)
  | [], v => inferInstanceAs (Decidable (v ∈ hQ.coveredFinset))
  | a :: l, v =>
    let _ := instDecidableAllCovered hQ ρ₀ l v
    inferInstanceAs (Decidable (AllCovered hQ ρ₀ l v ∧ evalWord ρ₀ (a :: l) v ∈ hQ.coveredFinset))

private noncomputable instance instDecidableDiffTiles
    (hQ : Dynamics.IsSoficQuasitiling E F_Q δ_Q (fun h ↦ ρ₀ false (φ false h)) idx c D')
    (ρ₀ : ∀ b : Bool, G b → Equiv.Perm (Fin D)) :
    ∀ (l : List (Σ b : Bool, G b)) (v : Fin D), Decidable (DiffTiles hQ ρ₀ l v)
  | [], _ => inferInstanceAs (Decidable True)
  | a :: l, v =>
    let _ := instDecidableDiffTiles hQ ρ₀ l v
    inferInstanceAs (Decidable (DiffTiles hQ ρ₀ l v ∧
      tileOpt hQ (evalWord ρ₀ (a :: l) v) ≠ tileOpt hQ (evalWord ρ₀ l v)))

private lemma allCovered_head
    (hQ : Dynamics.IsSoficQuasitiling E F_Q δ_Q (fun h ↦ ρ₀ false (φ false h)) idx c D')
    {l : List (Σ b : Bool, G b)} {v : Fin D} (hc : AllCovered hQ ρ₀ l v) :
    evalWord ρ₀ l v ∈ hQ.coveredFinset := by
  cases l <;> [simpa [evalWord, AllCovered] using hc; exact hc.2]

private noncomputable def twistedRep
    (hQ : Dynamics.IsSoficQuasitiling E F_Q δ_Q (fun h ↦ ρ₀ false (φ false h)) idx c D')
    (ρ₀ : ∀ b : Bool, G b → Equiv.Perm (Fin D)) (N : ℕ)
    (τ : Fin m → Equiv.Perm (Fin N)) : ∀ b : Bool, G b → Equiv.Perm (Fin (D * N))
  | false, g => (ρ₀ false g).finAmplify N
  | true, g =>
    Equiv.Perm.tileLift hQ τ * (ρ₀ true g).finAmplify N * (Equiv.Perm.tileLift hQ τ)⁻¹

private lemma evalWord_twistedRep_apply
    (hQ : Dynamics.IsSoficQuasitiling E F_Q δ_Q (fun h ↦ ρ₀ false (φ false h)) idx c D')
    (τ : Fin m → Equiv.Perm (Fin N)) (l : List (Σ b : Bool, G b)) {v : Fin D}
    (hc : AllCovered hQ ρ₀ l v) (i : Fin N) :
    evalWord (twistedRep hQ ρ₀ N τ) l (finProdFinEquiv (v, i)) =
      finProdFinEquiv (evalWord ρ₀ l v, Equiv.Perm.evalSignedWord τ (fiberWord hQ ρ₀ l v) i) := by
  induction l with
  | nil => simp [evalWord, fiberWord]
  | cons a l ih =>
    rcases a with ⟨b, g⟩; cases b with
    | false =>
      simp only [evalWord_cons, Equiv.Perm.mul_apply, ih hc.1, twistedRep,
        Equiv.Perm.finAmplify_apply_finProdFinEquiv, fiberWord]
    | true =>
      obtain ⟨t₁, ht₁⟩ := (mem_coveredFinset_iff_isSome hQ).mp (allCovered_head hQ hc.1)
      obtain ⟨t₂, ht₂⟩ := (mem_coveredFinset_iff_isSome hQ).mp hc.2
      rcases (tileOpt_eq_some_iff hQ).mp ht₁ with ⟨s₁, hs₁, hv₁⟩
      rcases (tileOpt_eq_some_iff hQ).mp ht₂ with ⟨s₂, hs₂, hv₂⟩
      have ht₂' : tileOpt hQ (ρ₀ true g (evalWord ρ₀ l v)) = some t₂ := by
        simpa [evalWord_cons, Equiv.Perm.mul_apply] using ht₂
      have hv₂' : ρ₀ true g (evalWord ρ₀ l v) = ρ₀ false (φ false s₂) (c t₂) := by
        simpa [evalWord_cons, Equiv.Perm.mul_apply] using hv₂.symm
      rw [evalWord_cons, Equiv.Perm.mul_apply, ih hc.1]
      change (Equiv.Perm.tileLift hQ τ * (ρ₀ true g).finAmplify N *
          (Equiv.Perm.tileLift hQ τ)⁻¹) (finProdFinEquiv (evalWord ρ₀ l v,
            Equiv.Perm.evalSignedWord τ (fiberWord hQ ρ₀ l v) i)) = _
      rw [Equiv.Perm.tileLift_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← hv₁,
        Equiv.Perm.tileLift_apply_tile hQ _ hs₁, Equiv.Perm.finAmplify_apply_finProdFinEquiv,
        hv₁, hv₂', Equiv.Perm.tileLift_apply_tile hQ _ hs₂, ← hv₂',
        show fiberWord hQ ρ₀ (⟨true, g⟩ :: l) v =
          (t₂, true) :: (t₁, false) :: fiberWord hQ ρ₀ l v by simp [fiberWord, ht₁, ht₂']]
      simp [evalWord_cons, Equiv.Perm.mul_apply]

private lemma fiberWord_length_le
    (hQ : Dynamics.IsSoficQuasitiling E F_Q δ_Q (fun h ↦ ρ₀ false (φ false h)) idx c D')
    (l : List (Σ b : Bool, G b)) (v : Fin D) : (fiberWord hQ ρ₀ l v).length ≤ 2 * l.length := by
  induction l with
  | nil => simp [fiberWord]
  | cons a l ih =>
    rcases a with ⟨b, g⟩; cases b with
    | false => simp only [fiberWord, List.length_cons]; omega
    | true =>
      dsimp only [fiberWord]
      cases tileOpt hQ (ρ₀ true g (evalWord ρ₀ l v)) <;>
        cases tileOpt hQ (evalWord ρ₀ l v) <;> simp only [List.length_cons] <;> omega

private lemma fiberWord_ne_nil
    (hQ : Dynamics.IsSoficQuasitiling E F_Q δ_Q (fun h ↦ ρ₀ false (φ false h)) idx c D')
    {l : List (Σ b : Bool, G b)} {v : Fin D}
    (hc : AllCovered hQ ρ₀ l v) (htrue : ∃ a ∈ l, a.1 = true) :
    fiberWord hQ ρ₀ l v ≠ [] := by
  induction l with
  | nil => rcases htrue with ⟨_, hmem, _⟩; simp at hmem
  | cons a l ih =>
    rcases a with ⟨b, g⟩; cases b with
    | false =>
      rcases htrue with ⟨a', ha', h1⟩
      rcases List.mem_cons.mp ha' with rfl | ha'l
      · simp at h1
      · exact ih hc.1 ⟨a', ha'l, h1⟩
    | true =>
      obtain ⟨t₁, ht₁⟩ := (mem_coveredFinset_iff_isSome hQ).mp (allCovered_head hQ hc.1)
      obtain ⟨t₂, ht₂⟩ := (mem_coveredFinset_iff_isSome hQ).mp hc.2
      have ht₂' : tileOpt hQ (ρ₀ true g (evalWord ρ₀ l v)) = some t₂ := by
        simpa [evalWord_cons, Equiv.Perm.mul_apply] using ht₂
      simp [fiberWord, ht₁, ht₂']

private lemma isReducedSignedWord_fiberWord_aux
    (hQ : Dynamics.IsSoficQuasitiling E F_Q δ_Q (fun h ↦ ρ₀ false (φ false h)) idx c D')
    {l : List (Σ b : Bool, G b)} {v : Fin D}
    (hc : AllCovered hQ ρ₀ l v) (hd : DiffTiles hQ ρ₀ l v)
    (hchain : l.IsChain fun a b ↦ a.1 ≠ b.1) :
    Equiv.Perm.IsReducedSignedWord (fiberWord hQ ρ₀ l v) ∧
      ∀ t s rest, fiberWord hQ ρ₀ l v = (t, s) :: rest → s = true ∧
        (∀ g l', l = ⟨true, g⟩ :: l' → tileOpt hQ (evalWord ρ₀ l v) = some t) ∧
        (∀ g l', l = ⟨false, g⟩ :: l' → tileOpt hQ (evalWord ρ₀ l v) ≠ some t) := by
  induction l with
  | nil => exact ⟨Equiv.Perm.isReducedSignedWord_nil, fun _ _ _ h ↦ by simp [fiberWord] at h⟩
  | cons a l ih =>
    rcases a with ⟨b, g⟩
    obtain ⟨ih_red, ih_head⟩ := ih hc.1 hd.1 (List.IsChain.tail hchain)
    cases b with
    | false =>
      refine ⟨ih_red, fun t s rest hfw ↦ ?_⟩
      simp only [fiberWord] at hfw
      cases hl : l with
      | nil => subst hl; simp [fiberWord] at hfw
      | cons a' l' =>
        rcases a' with ⟨b', g'⟩; subst hl; rw [List.isChain_cons_cons] at hchain
        have hb' : b' = true := by cases b' <;> simp_all
        subst hb'; obtain ⟨hs, htrue, _⟩ := ih_head t s rest hfw
        exact ⟨hs, (fun _ _ h ↦ by cases h), fun _ _ _ ↦ by rw [← htrue g' l' rfl]; exact hd.2⟩
    | true =>
      obtain ⟨t₁, ht₁⟩ := (mem_coveredFinset_iff_isSome hQ).mp (allCovered_head hQ hc.1)
      obtain ⟨t₂, ht₂⟩ := (mem_coveredFinset_iff_isSome hQ).mp hc.2
      have ht₂' : tileOpt hQ (ρ₀ true g (evalWord ρ₀ l v)) = some t₂ := by
        simpa [evalWord_cons, Equiv.Perm.mul_apply] using ht₂
      have hfw_eq : fiberWord hQ ρ₀ (⟨true, g⟩ :: l) v =
          (t₂, true) :: (t₁, false) :: fiberWord hQ ρ₀ l v := by simp [fiberWord, ht₁, ht₂']
      have ht21 : t₂ ≠ t₁ := fun heq ↦ hd.2 (by rw [ht₂, ht₁, heq])
      have hred_tail : Equiv.Perm.IsReducedSignedWord ((t₁, false) :: fiberWord hQ ρ₀ l v) := by
        cases hfw_l : fiberWord hQ ρ₀ l v with
        | nil => exact Equiv.Perm.isReducedSignedWord_singleton _
        | cons p rest =>
          rcases p with ⟨t₀, s₀⟩; rw [Equiv.Perm.isReducedSignedWord_cons_cons]
          refine ⟨?_, hfw_l ▸ ih_red⟩
          cases hl : l with
          | nil => simp [hl, fiberWord] at hfw_l
          | cons a' l' =>
            rcases a' with ⟨b', g'⟩; subst hl; rw [List.isChain_cons_cons] at hchain
            have hb' : b' = false := by cases b' <;> simp_all
            subst hb'; obtain ⟨_, _, hfalse⟩ := ih_head t₀ s₀ rest hfw_l
            rintro ⟨ht_eq, _⟩; dsimp only at ht_eq; exact hfalse g' l' rfl (by rw [ht₁, ht_eq])
      refine ⟨by
        rw [hfw_eq, Equiv.Perm.isReducedSignedWord_cons_cons]
        exact ⟨fun ⟨heq, _⟩ ↦ ht21 heq, hred_tail⟩, fun t s rest hfw ↦ ?_⟩
      rw [hfw_eq, List.cons.injEq] at hfw; rcases Prod.mk.inj hfw.1 with ⟨rfl, rfl⟩
      exact ⟨rfl, (fun _ _ _ ↦ ht₂), fun _ _ h ↦ by cases h⟩

omit [∀ b, Group (G b)] in
private lemma exists_true_of_two_le_chain
    {l : List (Σ b : Bool, G b)} (hlen : 2 ≤ l.length)
    (hchain : l.IsChain fun a b ↦ a.1 ≠ b.1) : ∃ a ∈ l, a.1 = true := by
  match l with
  | [] | [_] => simp at hlen
  | a :: b :: _ =>
    rw [List.isChain_cons_cons] at hchain; cases ha : a.1
    · exact ⟨b, List.mem_cons_of_mem _ List.mem_cons_self, by cases hb : b.1 <;> simp_all⟩
    · exact ⟨a, List.mem_cons_self, ha⟩

private lemma card_filter_comp_perm {α : Type*} [Fintype α] (π : Equiv.Perm α)
    (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter fun v : α ↦ P (π v)).card = (Finset.univ.filter P).card :=
  Finset.card_bij (fun v _ ↦ π v)
    (fun _ hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩)
    (fun _ _ _ _ h ↦ π.injective h)
    (fun w hw ↦ ⟨π⁻¹ w, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hw).2⟩, by simp⟩)

private lemma card_filter_sameTile_le (hD : 0 < D)
    (hQ : Dynamics.IsSoficQuasitiling E F_Q δ_Q (fun h ↦ ρ₀ false (φ false h)) idx c D')
    {E_diff : Finset H}
    (hEdiff : ∀ r : Fin k, ∀ s₁ ∈ E r, ∀ s₂ ∈ E r, s₂ * s₁⁻¹ ∈ E_diff) (hEdiff_FQ : E_diff ⊆ F_Q)
    {F_G : ∀ b, Finset (G b)} {η δ_conj : ℝ} (hρ₀ : ∀ b, Group.IsSoficApprox (F_G b) η (ρ₀ b))
    (hconj : ∀ h ∈ E_diff, (ρ₀ false (φ false h)).normHammingDist (ρ₀ true (φ true h)) < δ_conj)
    {b : Bool} {g : G b} (hg_not : g ∉ (φ b).range)
    (hφ_mem : ∀ h ∈ E_diff, φ b h ∈ F_G b) (hinv_mem : ∀ h ∈ E_diff, (φ b h)⁻¹ * g ∈ F_G b) :
    ((Finset.univ.filter fun v : Fin D ↦
        v ∈ hQ.coveredFinset ∧ tileOpt hQ (ρ₀ b g v) = tileOpt hQ v).card : ℝ) ≤
      (E_diff.card : ℝ) * (δ_conj + 2 * η) * (D : ℝ) := by
  classical
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hsub : (Finset.univ.filter fun v : Fin D ↦
      v ∈ hQ.coveredFinset ∧ tileOpt hQ (ρ₀ b g v) = tileOpt hQ v) ⊆ E_diff.biUnion fun h ↦
        Finset.univ.filter fun v : Fin D ↦ ρ₀ b g v = ρ₀ false (φ false h) v := by
    intro v hv; rcases (Finset.mem_filter.mp hv).2 with ⟨hvcov, hteq⟩
    obtain ⟨t, ht⟩ := (mem_coveredFinset_iff_isSome hQ).mp hvcov
    rcases (tileOpt_eq_some_iff hQ).mp ht with ⟨s₁, hs₁, hv₁⟩
    rcases (tileOpt_eq_some_iff hQ).mp (hteq.trans ht) with ⟨s₂, hs₂, hv₂⟩
    let h : H := s₂ * s₁⁻¹
    have hh_mem : h ∈ E_diff := hEdiff (idx t) s₁ (hQ.2.2.1 t hs₁) s₂ (hQ.2.2.1 t hs₂)
    have hgood := (Dynamics.mem_soficGoodSet_iff.mp (hQ.1 t)).2.2 (idx t) h (hEdiff_FQ hh_mem)
      s₁ (hQ.2.2.1 t hs₁)
    refine Finset.mem_biUnion.mpr ⟨h, hh_mem, Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩⟩
    calc ρ₀ b g v = ρ₀ false (φ false s₂) (c t) := hv₂.symm
      _ = ρ₀ false (φ false (h * s₁)) (c t) := by simp [h]
      _ = ρ₀ false (φ false h) (ρ₀ false (φ false s₁) (c t)) := hgood.symm
      _ = ρ₀ false (φ false h) v := by rw [hv₁]
  have hterm : ∀ h ∈ E_diff, ((Finset.univ.filter fun v : Fin D ↦
        ρ₀ b g v = ρ₀ false (φ false h) v).card : ℝ) ≤ (δ_conj + 2 * η) * (D : ℝ) := fun h hh ↦ by
    have hsub_h : (Finset.univ.filter fun v : Fin D ↦ ρ₀ b g v = ρ₀ false (φ false h) v) ⊆
        (Finset.univ.filter fun v : Fin D ↦ ρ₀ false (φ false h) v ≠ ρ₀ b (φ b h) v) ∪
        ((Finset.univ.filter fun v : Fin D ↦
            (ρ₀ b (φ b h) * ρ₀ b ((φ b h)⁻¹ * g)) v ≠ ρ₀ b (φ b h * ((φ b h)⁻¹ * g)) v) ∪
          (Finset.univ.filter fun v : Fin D ↦ ρ₀ b ((φ b h)⁻¹ * g) v = v)) := by
      intro v hv; have hveq : ρ₀ b g v = ρ₀ false (φ false h) v := (Finset.mem_filter.mp hv).2
      by_cases h1 : ρ₀ false (φ false h) v = ρ₀ b (φ b h) v
      · refine Finset.mem_union_right _ ?_
        by_cases h2 : (ρ₀ b (φ b h) * ρ₀ b ((φ b h)⁻¹ * g)) v = ρ₀ b (φ b h * ((φ b h)⁻¹ * g)) v
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩)
          rw [mul_inv_cancel_left] at h2
          exact (ρ₀ b (φ b h)).injective (by simpa [Equiv.Perm.mul_apply, hveq, h1] using h2)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h1⟩)
    have hcard_real : ((Finset.univ.filter fun v : Fin D ↦
          ρ₀ b g v = ρ₀ false (φ false h) v).card : ℝ) ≤ _ :=
      Nat.cast_le.mpr ((Finset.card_le_card hsub_h).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)))
    simp only [Nat.cast_add] at hcard_real
    have hb1 : (ρ₀ false (φ false h)).normHammingDist (ρ₀ b (φ b h)) ≤ δ_conj := by
      cases b
      · rw [Equiv.Perm.normHammingDist_self]
        exact (Equiv.Perm.normHammingDist_nonneg _ _).trans (hconj h hh).le
      · exact (hconj h hh).le
    rw [Equiv.Perm.normHammingDist_eq_filter_card_div, Fintype.card_fin, div_le_iff₀ hD_pos] at hb1
    have hb2 := ((hρ₀ b).normHammingDist_lt (hφ_mem h hh) (hinv_mem h hh)).le
    rw [Equiv.Perm.normHammingDist_eq_filter_card_div, Fintype.card_fin, div_le_iff₀ hD_pos] at hb2
    have hb3 := ((hρ₀ b).2.2.2 _ (hinv_mem h hh) (fun h0 ↦ hg_not ⟨h, inv_mul_eq_one.mp h0⟩)).le
    rw [Equiv.Perm.permTrace_fin_eq_card_fixed_div hD, div_le_iff₀ hD_pos] at hb3; linarith
  have hbi : ((Finset.univ.filter fun v : Fin D ↦
        v ∈ hQ.coveredFinset ∧ tileOpt hQ (ρ₀ b g v) = tileOpt hQ v).card : ℝ) ≤ ∑ h ∈ E_diff,
        ((Finset.univ.filter fun v : Fin D ↦ ρ₀ b g v = ρ₀ false (φ false h) v).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  exact hbi.trans ((Finset.sum_le_sum hterm).trans_eq
    (by rw [Finset.sum_const, nsmul_eq_mul]; ring))

private lemma card_filter_not_allCovered_and_diffTiles_le
    (hQ : Dynamics.IsSoficQuasitiling E F_Q δ_Q (fun h ↦ ρ₀ false (φ false h)) idx c D')
    {B_cov B_same : ℝ} (hB_cov : ((Finset.univ \ hQ.coveredFinset).card : ℝ) ≤ B_cov)
    (l : List (Σ b : Bool, G b))
    (hB_same : ∀ a ∈ l,
      ((Finset.univ.filter fun v : Fin D ↦
          v ∈ hQ.coveredFinset ∧ tileOpt hQ (ρ₀ a.1 a.2 v) = tileOpt hQ v).card : ℝ) ≤ B_same) :
    ((Finset.univ.filter fun v : Fin D ↦
        ¬ (AllCovered hQ ρ₀ l v ∧ DiffTiles hQ ρ₀ l v)).card : ℝ) ≤
      ((l.length + 1 : ℕ) : ℝ) * B_cov + (l.length : ℝ) * B_same := by
  induction l with
  | nil =>
    rw [show (Finset.univ.filter fun v : Fin D ↦
        ¬ (AllCovered hQ ρ₀ [] v ∧ DiffTiles hQ ρ₀ [] v)) = Finset.univ \ hQ.coveredFinset by
      ext v; simp [AllCovered, DiffTiles]]
    simpa using hB_cov
  | cons a l ih =>
    have hih := ih fun a' ha' ↦ hB_same a' (List.mem_cons_of_mem a ha')
    let π : Equiv.Perm (Fin D) := evalWord ρ₀ l
    have hsub : (Finset.univ.filter fun v : Fin D ↦
        ¬ (AllCovered hQ ρ₀ (a :: l) v ∧ DiffTiles hQ ρ₀ (a :: l) v)) ⊆
        (Finset.univ.filter fun v : Fin D ↦ ¬ (AllCovered hQ ρ₀ l v ∧ DiffTiles hQ ρ₀ l v)) ∪
        ((Finset.univ.filter fun v : Fin D ↦ evalWord ρ₀ (a :: l) v ∉ hQ.coveredFinset) ∪
          (Finset.univ.filter fun v : Fin D ↦
            π v ∈ hQ.coveredFinset ∧ tileOpt hQ (ρ₀ a.1 a.2 (π v)) = tileOpt hQ (π v))) := by
      intro v hv; have hnot := (Finset.mem_filter.mp hv).2
      by_cases hprev : AllCovered hQ ρ₀ l v ∧ DiffTiles hQ ρ₀ l v
      · refine Finset.mem_union_right _ ?_
        by_cases hcov : evalWord ρ₀ (a :: l) v ∈ hQ.coveredFinset
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v,
            allCovered_head hQ hprev.1, ?_⟩)
          by_contra hne; exact hnot ⟨⟨hprev.1, hcov⟩, ⟨hprev.2, hne⟩⟩
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hcov⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hprev⟩)
    have hcard_cov : (Finset.univ.filter fun v : Fin D ↦
        evalWord ρ₀ (a :: l) v ∉ hQ.coveredFinset).card =
        (Finset.univ \ hQ.coveredFinset).card := by
      rw [card_filter_comp_perm (evalWord ρ₀ (a :: l)) (fun w ↦ w ∉ hQ.coveredFinset)]
      congr 1; ext w; simp
    have hnat := (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    rw [hcard_cov, card_filter_comp_perm π
      (fun w ↦ w ∈ hQ.coveredFinset ∧ tileOpt hQ (ρ₀ a.1 a.2 w) = tileOpt hQ w)] at hnat
    have hreal : ((Finset.univ.filter fun v : Fin D ↦
          ¬ (AllCovered hQ ρ₀ (a :: l) v ∧ DiffTiles hQ ρ₀ (a :: l) v)).card : ℝ) ≤ _ :=
      Nat.cast_le.mpr hnat
    simp only [Nat.cast_add, List.length_cons, Nat.cast_one] at hreal hih ⊢
    linarith [hB_same a List.mem_cons_self]

private lemma sum_permTrace_evalWord_twistedRep_le {L : ℕ} (hD : 0 < D) (hLN : 2 * L < N)
    (hQ : Dynamics.IsSoficQuasitiling E F_Q δ_Q (fun h ↦ ρ₀ false (φ false h)) idx c D')
    {l : List (Σ b : Bool, G b)} (hlen2 : 2 ≤ l.length) (hlenL : l.length ≤ L)
    (hchain : l.IsChain fun a b ↦ a.1 ≠ b.1) {α β : ℝ}
    (hbad : ((Finset.univ.filter fun v : Fin D ↦
        ¬ (AllCovered hQ ρ₀ l v ∧ DiffTiles hQ ρ₀ l v)).card : ℝ) ≤ α * (D : ℝ))
    (hN_bound : ((2 * L : ℝ) ^ 2 / ((N - 2 * L : ℕ) : ℝ)) ≤ β) :
    (∑ τ : Fin m → Equiv.Perm (Fin N), (evalWord (twistedRep hQ ρ₀ N τ) l).permTrace) ≤
      (α + β) * ((Nat.factorial N : ℝ) ^ m) := by
  have hN_pos : 0 < N := by omega
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  let f : (Fin m → Equiv.Perm (Fin N)) → Fin D → ℝ := fun τ v ↦
    ((Finset.univ.filter fun i : Fin N ↦
      evalWord (twistedRep hQ ρ₀ N τ) l (finProdFinEquiv (v, i)) =
        finProdFinEquiv (v, i)).card : ℝ) / (N : ℝ)
  have htrace_split : ∀ τ, (evalWord (twistedRep hQ ρ₀ N τ) l).permTrace =
      (∑ v : Fin D, f τ v) / (D : ℝ) := fun τ ↦ by
    rw [Equiv.Perm.permTrace_fin_eq_card_fixed_div (Nat.mul_pos hD hN_pos), Nat.cast_mul,
      mul_comm (D : ℝ), ← div_div]
    congr 1; simp only [f]; rw [← Finset.sum_div]; congr 1
    rw [show (Finset.univ.filter fun x : Fin (D * N) ↦
          evalWord (twistedRep hQ ρ₀ N τ) l x = x).card =
        ∑ v : Fin D, (Finset.univ.filter fun i : Fin N ↦
          evalWord (twistedRep hQ ρ₀ N τ) l (finProdFinEquiv (v, i)) =
            finProdFinEquiv (v, i)).card by
      simp only [Finset.card_filter]
      exact (Fintype.sum_equiv finProdFinEquiv.symm _ (fun p : Fin D × Fin N ↦
          if evalWord (twistedRep hQ ρ₀ N τ) l (finProdFinEquiv p) = finProdFinEquiv p then 1
          else 0) (fun x ↦ by rw [finProdFinEquiv.apply_symm_apply])).trans
        (Fintype.sum_prod_type _), Nat.cast_sum]
  rw [show (∑ τ : Fin m → Equiv.Perm (Fin N), (evalWord (twistedRep hQ ρ₀ N τ) l).permTrace) =
        (∑ v : Fin D, ∑ τ : Fin m → Equiv.Perm (Fin N), f τ v) / (D : ℝ) by
      simp_rw [htrace_split]; rw [← Finset.sum_div, Finset.sum_comm],
    div_le_iff₀ hD_pos, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun v : Fin D ↦ AllCovered hQ ρ₀ l v ∧ DiffTiles hQ ρ₀ l v)]
  have hcard_tau : (Finset.univ : Finset (Fin m → Equiv.Perm (Fin N))).card =
      (Nat.factorial N) ^ m := by simp [Fintype.card_perm]
  have hβ_nn : 0 ≤ β := le_trans (by positivity) hN_bound
  have hbad_sum :
      ∑ v ∈ Finset.univ.filter (fun v : Fin D ↦ ¬ (AllCovered hQ ρ₀ l v ∧ DiffTiles hQ ρ₀ l v)),
          ∑ τ : Fin m → Equiv.Perm (Fin N), f τ v ≤
        (α * (D : ℝ)) * ((Nat.factorial N : ℝ) ^ m) :=
    (Finset.sum_le_sum fun v _ ↦ (Finset.sum_le_sum fun τ _ ↦ by
        dsimp only [f]; rw [div_le_one (Nat.cast_pos.mpr hN_pos)]
        exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)).trans_eq (by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard_tau, Nat.cast_pow])).trans (by
      rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hbad (by positivity))
  have hgood_term : ∀ v ∈ Finset.univ.filter
      (fun v : Fin D ↦ AllCovered hQ ρ₀ l v ∧ DiffTiles hQ ρ₀ l v),
      ∑ τ : Fin m → Equiv.Perm (Fin N), f τ v ≤ β * ((Nat.factorial N : ℝ) ^ m) := fun v hv ↦ by
    rcases (Finset.mem_filter.mp hv).2 with ⟨hcov, hdiff⟩
    by_cases hfix : evalWord ρ₀ l v = v
    · simp_rw [show ∀ τ, f τ v = (Equiv.Perm.evalSignedWord τ (fiberWord hQ ρ₀ l v)).permTrace from
        fun τ ↦ by
          dsimp only [f]; rw [Equiv.Perm.permTrace_fin_eq_card_fixed_div hN_pos]
          congr 3; apply Finset.filter_congr; intro i _
          simp [evalWord_twistedRep_apply hQ τ l hcov i, hfix]]
      have hlen_le : (fiberWord hQ ρ₀ l v).length ≤ 2 * L :=
        (fiberWord_length_le hQ l v).trans (Nat.mul_le_mul_left 2 hlenL)
      refine (Equiv.Perm.sum_permTrace_evalSignedWord_le
        (isReducedSignedWord_fiberWord_aux hQ hcov hdiff hchain).1
        (fiberWord_ne_nil hQ hcov (exists_true_of_two_le_chain hlen2 hchain))
        (lt_of_le_of_lt hlen_le hLN)).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have hnum : ((fiberWord hQ ρ₀ l v).length : ℝ) ^ 2 ≤ (2 * L : ℝ) ^ 2 := by
        have : ((fiberWord hQ ρ₀ l v).length : ℝ) ≤ (2 * L : ℝ) := by exact_mod_cast hlen_le
        nlinarith
      exact (div_le_div₀ (by positivity) hnum (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hLN))
        (by exact_mod_cast Nat.sub_le_sub_left hlen_le N)).trans hN_bound
    · rw [Finset.sum_eq_zero fun τ _ ↦ by
        dsimp only [f]
        rw [show (Finset.univ.filter fun i : Fin N ↦
            evalWord (twistedRep hQ ρ₀ N τ) l (finProdFinEquiv (v, i)) =
              finProdFinEquiv (v, i)) = ∅ from
          Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ hfix (by
            have h := (Finset.mem_filter.mp hi).2
            rw [evalWord_twistedRep_apply hQ τ l hcov i, EmbeddingLike.apply_eq_iff_eq,
              Prod.mk.injEq] at h; exact h.1)]
        simp]
      positivity
  have hgood_sum :
      ∑ v ∈ Finset.univ.filter (fun v : Fin D ↦ AllCovered hQ ρ₀ l v ∧ DiffTiles hQ ρ₀ l v),
          ∑ τ : Fin m → Equiv.Perm (Fin N), f τ v ≤
        (D : ℝ) * (β * ((Nat.factorial N : ℝ) ^ m)) :=
    (Finset.sum_le_sum hgood_term).trans (by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin D)) (by positivity))
  linarith

end FiberWord

private lemma sum_geom_inv_le_two_div {δ : ℝ} (hδ₀ : 0 < δ) (hδ₈ : δ ≤ 1 / 8) (k : ℕ) :
    (∑ s ∈ Finset.range k, 1 / (1 + 3 * δ / 4) ^ s) ≤ 2 / δ := by
  have hr_gt : 1 < 1 + 3 * δ / 4 := by linarith
  have ha_pos : 0 < (1 + 3 * δ / 4)⁻¹ := inv_pos.mpr (zero_lt_one.trans hr_gt)
  have ha_lt : (1 + 3 * δ / 4)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr_gt
  rw [Finset.sum_congr rfl (fun s _ ↦ by rw [one_div, inv_pow] : ∀ s ∈ Finset.range k,
      1 / (1 + 3 * δ / 4) ^ s = ((1 + 3 * δ / 4)⁻¹) ^ s), geom_sum_eq ha_lt.ne]
  have hden_pos : 0 < 1 - (1 + 3 * δ / 4)⁻¹ := sub_pos.mpr ha_lt
  rw [show (((1 + 3 * δ / 4)⁻¹) ^ k - 1) / ((1 + 3 * δ / 4)⁻¹ - 1) =
      (1 - ((1 + 3 * δ / 4)⁻¹) ^ k) / (1 - (1 + 3 * δ / 4)⁻¹) by rw [← neg_div_neg_eq]; ring_nf]
  refine (div_le_div_of_nonneg_right
    (by linarith [pow_nonneg ha_pos.le k] : 1 - ((1 + 3 * δ / 4)⁻¹) ^ k ≤ 1) hden_pos.le).trans ?_
  rw [div_le_div_iff₀ hden_pos hδ₀]
  have hinv_eq : (1 + 3 * δ / 4) * (1 - (1 + 3 * δ / 4)⁻¹) = 3 * δ / 4 := by
    field_simp [(zero_lt_one.trans hr_gt).ne']; ring
  nlinarith

private lemma isSoficApprox_of_comp_injective {H G : Type*} [Group H] [Group G] [DecidableEq G]
    {φ : H →* G} (hφ : Function.Injective φ) {F : Finset H} {F_G : Finset G}
    (hsub : F.image φ ⊆ F_G) {η η' : ℝ} (hη : η ≤ η') {d : ℕ} {σ : G → Equiv.Perm (Fin d)}
    (hσ : Group.IsSoficApprox F_G η σ) : Group.IsSoficApprox F η' (σ ∘ φ) :=
  ⟨hσ.1, by simp [hσ.2.1], fun g hg h hh ↦ by
      simpa only [Function.comp_apply, map_mul] using
        (hσ.2.2.1 _ (hsub (Finset.mem_image_of_mem φ hg))
          _ (hsub (Finset.mem_image_of_mem φ hh))).trans_le hη,
    fun g hg hne ↦ (hσ.2.2.2 _ (hsub (Finset.mem_image_of_mem φ hg))
      fun h0 ↦ hne (hφ (h0.trans φ.map_one.symm))).trans_le hη⟩

private lemma isSoficApprox_finTensor_left {G : Type*} [Group G] {F : Finset G} {η : ℝ}
    {d₁ d₂ : ℕ} (hd₂ : 0 < d₂) {σ₁ : G → Equiv.Perm (Fin d₁)}
    (hσ₁ : Group.IsSoficApprox F η σ₁) :
    Group.IsSoficApprox F η (fun g ↦ Equiv.Perm.finTensor (σ₁ g) (1 : Equiv.Perm (Fin d₂))) := by
  rw [Group.isSoficApprox_iff_normHammingDist] at hσ₁ ⊢
  refine ⟨Nat.mul_pos hσ₁.1 hd₂, by simp [hσ₁.2.1], fun g hg h hh ↦ ?_, fun g hg hne ↦ ?_⟩
  · change ((σ₁ g).finAmplify d₂ * (σ₁ h).finAmplify d₂).normHammingDist
      ((σ₁ (g * h)).finAmplify d₂) < η
    rw [← Equiv.Perm.finAmplify_mul, Equiv.Perm.normHammingDist_finAmplify hd₂]
    exact hσ₁.2.2.1 g hg h hh
  · change ((σ₁ g).finAmplify d₂).permTrace < η
    rw [Equiv.Perm.permTrace_finAmplify hd₂]; exact hσ₁.2.2.2 g hg hne

private lemma isSoficApprox_conj_finTensor_right {G : Type*} [Group G] {F : Finset G} {η : ℝ}
    {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) {σ₂ : G → Equiv.Perm (Fin d₂)} (hσ₂ : Group.IsSoficApprox F η σ₂)
    (u : Equiv.Perm (Fin (d₁ * d₂))) : Group.IsSoficApprox F η
      (fun g ↦ u * Equiv.Perm.finTensor (1 : Equiv.Perm (Fin d₁)) (σ₂ g) * u⁻¹) := by
  rw [Group.isSoficApprox_iff_normHammingDist] at hσ₂ ⊢
  refine ⟨Nat.mul_pos hd₁ hσ₂.1, by simp [hσ₂.2.1], fun g hg h hh ↦ ?_, fun g hg hne ↦ ?_⟩
  · have hm : Equiv.Perm.finTensor (1 : Equiv.Perm (Fin d₁)) (σ₂ g * σ₂ h) =
        Equiv.Perm.finTensor (1 : Equiv.Perm (Fin d₁)) (σ₂ g) *
          Equiv.Perm.finTensor (1 : Equiv.Perm (Fin d₁)) (σ₂ h) := by
      simpa using Equiv.Perm.finTensor_mul (1 : Equiv.Perm (Fin d₁)) 1 (σ₂ g) (σ₂ h)
    rw [show (u * Equiv.Perm.finTensor (1 : Equiv.Perm (Fin d₁)) (σ₂ g) * u⁻¹) *
        (u * Equiv.Perm.finTensor (1 : Equiv.Perm (Fin d₁)) (σ₂ h) * u⁻¹) =
        u * Equiv.Perm.finTensor (1 : Equiv.Perm (Fin d₁)) (σ₂ g * σ₂ h) * u⁻¹ by rw [hm]; group,
      Equiv.Perm.normHammingDist_conj, ← Equiv.Perm.one_sub_permTrace_inv_mul_eq_normHammingDist,
      Equiv.Perm.finTensor_inv, ← Equiv.Perm.finTensor_mul, inv_one, one_mul,
      Equiv.Perm.permTrace_finTensor hd₁ hσ₂.1, Equiv.Perm.permTrace_one, one_mul,
      Equiv.Perm.one_sub_permTrace_inv_mul_eq_normHammingDist]
    exact hσ₂.2.2.1 g hg h hh
  · rw [Equiv.Perm.permTrace_conj, Equiv.Perm.permTrace_finTensor hd₁ hσ₂.1,
      Equiv.Perm.permTrace_one, one_mul]; exact hσ₂.2.2.2 g hg hne

private lemma exists_twisted_soficApprox {H : Type*} [Group H] [DecidableEq H]
    {G : Bool → Type*} [∀ b, Group (G b)] [∀ b, DecidableEq (G b)] {φ : ∀ b, H →* G b}
    {d : NormalWord.Transversal φ} {F : Finset (PushoutI φ)} {ε : ℝ} (hε : 0 < ε)
    {S_mul F_G : ∀ b : Bool, Finset (G b)} {K_mul E_diff K_all : Finset H} {C_mul L : ℕ}
    (hS_sub : ∀ b, S_mul b ⊆ F_G b)
    (hL_ge : ∀ x ∈ F, (altList (NormalWord.equiv (d := d) x)).length ≤ L)
    (hmult_bound : ∀ {M : ℕ} {ρ : ∀ b, G b → Equiv.Perm (Fin M)} {η δ : ℝ},
      AlmostPair φ S_mul K_mul η δ ρ → ∀ x ∈ F, ∀ y ∈ F,
        (evalAlt ρ (NormalWord.equiv (d := d) x) *
            evalAlt ρ (NormalWord.equiv (d := d) y)).normHammingDist
          (evalAlt ρ (NormalWord.equiv (d := d) (x * y))) ≤ (C_mul : ℝ) * (η + δ))
    {D k m : ℕ} (hD : 0 < D) {E : Fin k → Finset H} {δ_Q δ_conj η : ℝ}
    (hδQ_pos : 0 < δ_Q) (hδQ_le2 : δ_Q ≤ 1 / 2) (hη_pos : 0 < η) (hδconj_pos : 0 < δ_conj)
    {ρ₀ : ∀ b : Bool, G b → Equiv.Perm (Fin D)} {idx : Fin m → Fin k} {c : Fin m → Fin D}
    {D' : Fin m → Finset H}
    (hQ : Dynamics.IsSoficQuasitiling E K_all δ_Q (fun h ↦ ρ₀ false (φ false h)) idx c D')
    (huncov : ((Finset.univ \ hQ.coveredFinset).card : ℝ) ≤ 5 * δ_Q * (D : ℝ))
    (hK_sub : K_mul ⊆ K_all) (hEdiff_sub : E_diff ⊆ K_all)
    (hE_K : ∀ r, ∀ f ∈ K_mul, (((f • E r) \ E r).card : ℝ) ≤ δ_Q * ((E r).card : ℝ))
    (hEdiff : ∀ r : Fin k, ∀ s₁ ∈ E r, ∀ s₂ ∈ E r, s₂ * s₁⁻¹ ∈ E_diff)
    (hρ₀ : ∀ b, Group.IsSoficApprox (F_G b) η (ρ₀ b))
    (hρ₀_conj : ∀ h ∈ K_all,
      (ρ₀ false (φ false h)).normHammingDist (ρ₀ true (φ true h)) < δ_conj)
    (hlett : ∀ x ∈ F, ∀ s ∈ altList (NormalWord.equiv (d := d) x), s.2 ∈ F_G s.1)
    (hφ_mem : ∀ b, ∀ h ∈ E_diff, φ b h ∈ F_G b)
    (hinv_mem : ∀ x ∈ F, ∀ s ∈ altList (NormalWord.equiv (d := d) x),
      s.2 ∉ (φ s.1).range → ∀ h ∈ E_diff, (φ s.1 h)⁻¹ * s.2 ∈ F_G s.1)
    (hC_err : (C_mul : ℝ) * (η + (9 * δ_Q + δ_conj)) < ε)
    (hη_free : η < ε / ((F.card + 1 : ℕ) : ℝ))
    (hbad_err : ((L + 1 : ℕ) : ℝ) * (5 * δ_Q) +
        (L : ℝ) * ((E_diff.card : ℝ) * (δ_conj + 2 * η)) ≤ ε / (2 * ((F.card + 1 : ℕ) : ℝ))) :
    ∃ (n : ℕ) (ψ : PushoutI φ → Equiv.Perm (Fin n)), Group.IsSoficApprox F ε ψ := by
  classical
  let M_F : ℕ := F.card + 1
  have hMF_pos : (0 : ℝ) < (M_F : ℝ) := by positivity
  let K_N : ℕ := Nat.ceil ((2 * (L : ℝ)) ^ 2 * (4 * (M_F : ℝ)) / ε)
  let N : ℕ := 2 * L + K_N + 1
  have hLN : 2 * L < N := by dsimp only [N]; omega
  have hN_pos : 0 < N := by omega
  have hN_bound : ((2 * (L : ℝ)) ^ 2 / ((N - 2 * L : ℕ) : ℝ)) ≤ ε / (4 * (M_F : ℝ)) := by
    have hdiff_ge : (2 * (L : ℝ)) ^ 2 * (4 * (M_F : ℝ)) / ε ≤ ((N - 2 * L : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (by dsimp only [N]; omega))
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hLN)) (by positivity)]
    have := mul_le_mul_of_nonneg_right hdiff_ge hε.le
    rw [div_mul_cancel₀ _ hε.ne'] at this; linarith
  let ψ : (Fin m → Equiv.Perm (Fin N)) → PushoutI φ → Equiv.Perm (Fin (D * N)) :=
    fun τ x ↦ evalAlt (twistedRep hQ ρ₀ N τ) (NormalWord.equiv (d := d) x)
  have hcard_tau : (Finset.univ : Finset (Fin m → Equiv.Perm (Fin N))).card =
      (Nat.factorial N) ^ m := by simp [Fintype.card_perm]
  have hfact_pos : (0 : ℝ) < (Nat.factorial N : ℝ) ^ m :=
    pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos N)) m
  have htrace_x : ∀ x ∈ F.erase 1, (∑ τ : Fin m → Equiv.Perm (Fin N), (ψ τ x).permTrace) <
      (ε / (M_F : ℝ)) * ((Nat.factorial N : ℝ) ^ m) := by
    intro x hx; have hxF : x ∈ F := Finset.mem_of_mem_erase hx
    let w := NormalWord.equiv (d := d) x
    have hwne : w ≠ NormalWord.empty := fun h ↦ Finset.ne_of_mem_erase hx (by
      have hp : w.prod = x := NormalWord.equiv.symm_apply_apply x
      rw [← hp, h, NormalWord.prod_empty])
    by_cases hlen2 : 2 ≤ (altList w).length
    · have hbad_frac : ((Finset.univ.filter fun v : Fin D ↦
            ¬ (AllCovered hQ ρ₀ (altList w) v ∧ DiffTiles hQ ρ₀ (altList w) v)).card : ℝ) ≤
          (ε / (2 * (M_F : ℝ))) * (D : ℝ) := by
        have hbc := card_filter_not_allCovered_and_diffTiles_le hQ huncov (altList w)
          fun ⟨b, g⟩ ha ↦ card_filter_sameTile_le hD hQ hEdiff hEdiff_sub hρ₀
            (fun h hh ↦ hρ₀_conj h (hEdiff_sub hh))
            (altList_notMem_range_of_two_le w hlen2 ⟨b, g⟩ ha) (hφ_mem b)
            (hinv_mem x hxF ⟨b, g⟩ ha (altList_notMem_range_of_two_le w hlen2 ⟨b, g⟩ ha))
        have h1 : (((altList w).length + 1 : ℕ) : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.add_le_add_right (hL_ge x hxF) 1
        have h2 : ((altList w).length : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge x hxF
        have := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 5 * δ_Q * (D : ℝ))
        have := mul_le_mul_of_nonneg_right h2
          (by positivity : 0 ≤ (E_diff.card : ℝ) * (δ_conj + 2 * η) * (D : ℝ))
        nlinarith [mul_le_mul_of_nonneg_right hbad_err (Nat.cast_nonneg (α := ℝ) D)]
      have hfrac_lt : ε / (2 * (M_F : ℝ)) + ε / (4 * (M_F : ℝ)) < ε / (M_F : ℝ) := by
        have : 0 < ε / (4 * (M_F : ℝ)) := by positivity
        linarith [show ε / (2 * (M_F : ℝ)) + ε / (4 * (M_F : ℝ)) = 3 * (ε / (4 * (M_F : ℝ))) by
          ring, show ε / (M_F : ℝ) = 4 * (ε / (4 * (M_F : ℝ))) by ring]
      exact (sum_permTrace_evalWord_twistedRep_le hD hLN hQ hlen2 (hL_ge x hxF)
        (altList_chain_ne w) hbad_frac hN_bound).trans_lt
        (mul_lt_mul_of_pos_right hfrac_lt hfact_pos)
    · cases hs : altList w with
      | nil => exact absurd hs (altList_ne_nil_of_ne_empty hwne)
      | cons a l =>
        cases l with
        | cons _ _ => simp [hs] at hlen2
        | nil =>
          rcases a with ⟨b, g⟩
          have htr_lt : ∀ τ, (ψ τ x).permTrace < ε / (M_F : ℝ) := fun τ ↦ by
            rw [show ψ τ x = twistedRep hQ ρ₀ N τ b g by simp [ψ, w, evalAlt, hs, evalWord],
              show (twistedRep hQ ρ₀ N τ b g).permTrace = (ρ₀ b g).permTrace by
                cases b <;> dsimp only [twistedRep]
                · exact Equiv.Perm.permTrace_finAmplify hN_pos _
                · rw [Equiv.Perm.permTrace_conj, Equiv.Perm.permTrace_finAmplify hN_pos]]
            exact ((hρ₀ b).2.2.2 g (hlett x hxF ⟨b, g⟩ (hs ▸ List.mem_cons_self))
              (altList_singleton_ne_one w hs)).trans hη_free
          exact (Finset.sum_lt_sum_of_nonempty ⟨fun _ ↦ 1, Finset.mem_univ _⟩
            fun τ _ ↦ htr_lt τ).trans_eq (by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_tau, Nat.cast_pow, mul_comm])
  have hsum_total :
      (∑ τ : Fin m → Equiv.Perm (Fin N), ∑ x ∈ F.erase 1, (ψ τ x).permTrace) <
        ∑ _τ : Fin m → Equiv.Perm (Fin N), ε := by
    rw [Finset.sum_comm]
    have h1 := (Finset.sum_le_sum fun x hx ↦ (htrace_x x hx).le).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])
    have h2 : ((F.erase 1).card : ℝ) * ((ε / (M_F : ℝ)) * ((Nat.factorial N : ℝ) ^ m)) <
        ε * ((Nat.factorial N : ℝ) ^ m) :=
      (mul_lt_mul_of_pos_right
        (by exact_mod_cast Nat.lt_succ_of_le (Finset.card_erase_le (a := 1) (s := F)) :
          ((F.erase 1).card : ℝ) < (M_F : ℝ))
        (mul_pos (div_pos hε hMF_pos) hfact_pos)).trans_eq (by field_simp [hMF_pos.ne'])
    have h3 : (∑ _τ : Fin m → Equiv.Perm (Fin N), ε) = ε * ((Nat.factorial N : ℝ) ^ m) := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard_tau, Nat.cast_pow, mul_comm]
    linarith
  obtain ⟨τ, _, hτ_sum⟩ := Finset.exists_lt_of_sum_lt hsum_total
  refine ⟨D * N, ψ τ, (Group.isSoficApprox_iff_normHammingDist F ε (ψ τ)).mpr
    ⟨Nat.mul_pos hD hN_pos, ?_, ?_, fun x hx hne ↦
      (Finset.single_le_sum (fun _ _ ↦ Equiv.Perm.permTrace_nonneg _)
        (Finset.mem_erase.mpr ⟨hne, hx⟩)).trans_lt hτ_sum⟩⟩
  · have h1eq : NormalWord.equiv (d := d) (1 : PushoutI φ) = NormalWord.empty :=
      NormalWord.prod_injective
        ((NormalWord.equiv.symm_apply_apply (1 : PushoutI φ)).trans NormalWord.prod_empty.symm)
    simp [ψ, h1eq, evalAlt_empty]
  · intro x hx y hy
    refine (hmult_bound ⟨hη_pos.le, by positivity, fun b ↦ by
        cases b <;> dsimp only [twistedRep]
        · rw [(hρ₀ false).2.1, Equiv.Perm.finAmplify_one]
        · rw [(hρ₀ true).2.1, Equiv.Perm.finAmplify_one, mul_one, mul_inv_cancel],
      fun b g₁ hg₁ g₂ hg₂ ↦ by
        cases b <;> dsimp only [twistedRep]
        · rw [← Equiv.Perm.finAmplify_mul, Equiv.Perm.normHammingDist_finAmplify hN_pos]
          exact ((hρ₀ false).normHammingDist_lt (hS_sub false hg₁) (hS_sub false hg₂)).le
        · rw [show (Equiv.Perm.tileLift hQ τ * (ρ₀ true g₁).finAmplify N *
                (Equiv.Perm.tileLift hQ τ)⁻¹) * (Equiv.Perm.tileLift hQ τ *
                (ρ₀ true g₂).finAmplify N * (Equiv.Perm.tileLift hQ τ)⁻¹) =
              Equiv.Perm.tileLift hQ τ * (ρ₀ true g₁ * ρ₀ true g₂).finAmplify N *
                (Equiv.Perm.tileLift hQ τ)⁻¹ by rw [Equiv.Perm.finAmplify_mul]; group,
            Equiv.Perm.normHammingDist_conj, Equiv.Perm.normHammingDist_finAmplify hN_pos]
          exact ((hρ₀ true).normHammingDist_lt (hS_sub true hg₁) (hS_sub true hg₂)).le,
      fun h hh ↦ by
        dsimp only [twistedRep]
        have hc := Equiv.Perm.normHammingDist_conj_tileLift_le hQ hD hδQ_pos.le hδQ_le2
          hδQ_pos.le huncov (hK_sub hh) (fun r ↦ hE_K r h hh) τ
        rw [Equiv.Perm.normHammingDist_comm] at hc
        have hconj : (Equiv.Perm.tileLift hQ τ * (ρ₀ false (φ false h)).finAmplify N *
              (Equiv.Perm.tileLift hQ τ)⁻¹).normHammingDist
            (Equiv.Perm.tileLift hQ τ * (ρ₀ true (φ true h)).finAmplify N *
              (Equiv.Perm.tileLift hQ τ)⁻¹) ≤ δ_conj := by
          rw [Equiv.Perm.normHammingDist_conj, Equiv.Perm.normHammingDist_finAmplify hN_pos]
          exact (hρ₀_conj h (hK_sub hh)).le
        have htri := Equiv.Perm.normHammingDist_triangle ((ρ₀ false (φ false h)).finAmplify N)
          (Equiv.Perm.tileLift hQ τ * (ρ₀ false (φ false h)).finAmplify N *
            (Equiv.Perm.tileLift hQ τ)⁻¹)
          (Equiv.Perm.tileLift hQ τ * (ρ₀ true (φ true h)).finAmplify N *
            (Equiv.Perm.tileLift hQ τ)⁻¹)
        linarith⟩ x hx y hy).trans_lt hC_err

private lemma isSofic_bool_indexed_of_hasFoelnerSets
    {H : Type*} [Group H] {G : Bool → Type*} [∀ b, Group (G b)]
    {φ : ∀ b, H →* G b} (hφ : ∀ b, Function.Injective (φ b))
    (hG : ∀ b, Group.IsSofic (G b)) (hH : TauCeti.HasFoelnerSets H) :
    Group.IsSofic (Monoid.PushoutI φ) := by
  classical
  rw [Group.isSofic_iff]; intro F ε hε
  rcases NormalWord.transversal_nonempty φ hφ with ⟨d⟩
  obtain ⟨S_mul, K_mul, C_mul, hC_pos, hmult_bound⟩ := exists_finsets_evalAlt_mul (d := d) F
  let L : ℕ := max 1 (F.sup fun x ↦ (altList (NormalWord.equiv (d := d) x)).length)
  have hL_ge : ∀ x ∈ F, (altList (NormalWord.equiv (d := d) x)).length ≤ L := fun x hx ↦
    (Finset.le_sup (f := fun x ↦ (altList (NormalWord.equiv (d := d) x)).length) hx).trans
      (le_max_right _ _)
  let G_letters : ∀ b : Bool, Finset (G b) := fun b ↦
    F.biUnion fun x ↦ ((altList (NormalWord.equiv (d := d) x)).filterMap fun s ↦
      if hb : s.1 = b then some (hb ▸ s.2) else none).toFinset
  have hmem_letters : ∀ x ∈ F, ∀ s ∈ altList (NormalWord.equiv (d := d) x),
      s.2 ∈ G_letters s.1 := fun x hx ⟨b, g⟩ hs ↦
    Finset.mem_biUnion.mpr ⟨x, hx, List.mem_toFinset.mpr (List.mem_filterMap.mpr
      ⟨⟨b, g⟩, hs, by simp⟩)⟩
  let G_nonrange : ∀ b : Bool, Finset (G b) := fun b ↦ (G_letters b).filter fun g ↦ g ∉ (φ b).range
  let M_F : ℕ := F.card + 1
  have hMF_pos : (0 : ℝ) < (M_F : ℝ) := by positivity
  let δ_Q : ℝ := min (1 / 8) (min (ε / (40 * ((C_mul : ℝ) + 1)))
    (ε / (24 * ((L : ℝ) + 1) * (M_F : ℝ))))
  have hδQ_pos : 0 < δ_Q := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hδQ_le8 : δ_Q ≤ 1 / 8 := min_le_left _ _
  obtain ⟨k, hk_pow⟩ := exists_pow_lt_of_lt_one hδQ_pos
    (inv_lt_one_of_one_lt₀ (by linarith : 1 < 1 + 3 * δ_Q / 4))
  have hk : 1 / (1 + 3 * δ_Q / 4) ^ k < δ_Q := by rwa [one_div, ← inv_pow]
  obtain ⟨E, hE_inv, hE_K, hE_nest⟩ :=
    Group.exists_nested_isFolnerInvariant hH K_mul K_mul hδQ_pos (by positivity : 0 < δ_Q ^ 2 / 2) k
  let E_all : Finset H := Finset.univ.biUnion E
  let E_diff : Finset H := E_all.biUnion fun s₂ ↦ E_all.image fun s₁ ↦ s₂ * s₁⁻¹
  let K_all : Finset H := K_mul ∪ E_diff
  let E_size : ℕ := E_diff.card + 1
  let δ_conj : ℝ := min (ε / (4 * ((C_mul : ℝ) + 1)))
    (ε / (8 * ((L : ℝ) + 1) * (E_size : ℝ) * (M_F : ℝ)))
  have hδconj_pos : 0 < δ_conj := lt_min (by positivity) (by positivity)
  obtain ⟨F_conj, η_conj, hη_conj_pos, hconj_ex⟩ :=
    Group.exists_conj_normHammingDist_lt_of_hasFoelnerSets hH K_all hδconj_pos
  obtain ⟨F_good, η_good, hη_good_pos, hgood_ex⟩ :=
    Group.exists_isSoficApprox_card_sdiff_soficGoodSet_le E K_all (δ := δ_Q ^ 2)
      (sq_pos_of_pos hδQ_pos)
  let F_G : ∀ b : Bool, Finset (G b) := fun b ↦
    S_mul b ∪ G_letters b ∪ (F_conj ∪ F_good ∪ E_diff).image (φ b) ∪
      E_diff.biUnion fun h ↦ (G_nonrange b).image fun g ↦ (φ b h)⁻¹ * g
  have hmem_FG : ∀ b {h}, h ∈ F_conj ∪ F_good ∪ E_diff → φ b h ∈ F_G b := fun b {_} hh ↦
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hh))
  let η : ℝ := min (min η_conj η_good) (min (ε / (4 * ((C_mul : ℝ) + 1)))
    (min (ε / (2 * (M_F : ℝ))) (ε / (16 * ((L : ℝ) + 1) * (E_size : ℝ) * (M_F : ℝ)))))
  have hη_pos : 0 < η := lt_min (lt_min hη_conj_pos hη_good_pos)
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  obtain ⟨d₁, σ₁, hσ₁⟩ := (Group.isSofic_iff (G false)).mp (hG false) (F_G false) hη_pos
  obtain ⟨d₂, σ₂, hσ₂⟩ := (Group.isSofic_iff (G true)).mp (hG true) (F_G true) hη_pos
  have hF_conj_sub : ∀ b, F_conj.image (φ b) ⊆ F_G b := fun b g hg ↦ by
    rcases Finset.mem_image.mp hg with ⟨h, hh, rfl⟩; exact hmem_FG b (by simp [hh])
  obtain ⟨u, hu⟩ := hconj_ex
    (isSoficApprox_of_comp_injective (hφ false) (hF_conj_sub false)
      ((min_le_left _ _).trans (min_le_left _ _)) hσ₁)
    (isSoficApprox_of_comp_injective (hφ true) (hF_conj_sub true)
      ((min_le_left _ _).trans (min_le_left _ _)) hσ₂)
  let D : ℕ := d₁ * d₂
  have hD : 0 < D := Nat.mul_pos hσ₁.1 hσ₂.1
  let ρ₀ : ∀ b : Bool, G b → Equiv.Perm (Fin D)
    | false, g => Equiv.Perm.finTensor (σ₁ g) (1 : Equiv.Perm (Fin d₂))
    | true, g => u * Equiv.Perm.finTensor (1 : Equiv.Perm (Fin d₁)) (σ₂ g) * u⁻¹
  have hρ₀ : ∀ b, Group.IsSoficApprox (F_G b) η (ρ₀ b) := fun b ↦ by
    cases b <;> [exact isSoficApprox_finTensor_left hσ₂.1 hσ₁;
      exact isSoficApprox_conj_finTensor_right hσ₁.1 hσ₂ u]
  have hρ₀_good :
      ((Finset.univ \ Dynamics.soficGoodSet E K_all (fun h ↦ ρ₀ false (φ false h))).card : ℝ) ≤
        δ_Q ^ 2 * (D : ℝ) :=
    hgood_ex (isSoficApprox_of_comp_injective (hφ false) (fun g hg ↦ by
        rcases Finset.mem_image.mp hg with ⟨h, hh, rfl⟩; exact hmem_FG false (by simp [hh]))
      ((min_le_left _ _).trans (min_le_right _ _)) (hρ₀ false))
  obtain ⟨W, m, idx, c, D', hQ, hWD, _, hW_bound⟩ :=
    Dynamics.exists_isSoficQuasitiling E K_all hδQ_pos hδQ_le8 (fun r ↦ (hE_inv r).nonempty)
      hE_nest (fun h ↦ ρ₀ false (φ false h))
  have huncov : ((Finset.univ \ hQ.coveredFinset).card : ℝ) ≤ 5 * δ_Q * (D : ℝ) := by
    rw [show hQ.coveredFinset = W from hWD.symm]
    have h1 : (D : ℝ) / (1 + 3 * δ_Q / 4) ^ k ≤ δ_Q * (D : ℝ) := by
      simpa [div_eq_mul_inv, mul_comm] using mul_le_mul_of_nonneg_right hk.le (Nat.cast_nonneg D)
    have h2 : (∑ s ∈ Finset.range k, 1 / (1 + 3 * δ_Q / 4) ^ s) *
        (δ_Q ^ 2 * (D : ℝ) + ((Finset.univ \ Dynamics.soficGoodSet E K_all
          (fun h ↦ ρ₀ false (φ false h))).card : ℝ)) ≤ 4 * δ_Q * (D : ℝ) :=
      (mul_le_mul_of_nonneg_left (by linarith : _ ≤ 2 * δ_Q ^ 2 * (D : ℝ))
        (Finset.sum_nonneg fun _ _ ↦ by positivity)).trans
        ((mul_le_mul_of_nonneg_right (sum_geom_inv_le_two_div hδQ_pos hδQ_le8 k)
          (by positivity)).trans_eq (by field_simp [hδQ_pos.ne']; ring))
    linarith
  have hC_err : (C_mul : ℝ) * (η + (9 * δ_Q + δ_conj)) < ε := by
    have : η ≤ ε / (4 * ((C_mul : ℝ) + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    have : δ_Q ≤ ε / (40 * ((C_mul : ℝ) + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    have : δ_conj ≤ ε / (4 * ((C_mul : ℝ) + 1)) := min_le_left _ _
    have hC1 : ((C_mul : ℝ) + 1) ≠ 0 := by positivity
    have hsum : η + (9 * δ_Q + δ_conj) ≤ (29 / 40) * (ε / ((C_mul : ℝ) + 1)) := by
      linarith [show ε / (4 * ((C_mul : ℝ) + 1)) +
        (9 * (ε / (40 * ((C_mul : ℝ) + 1))) + ε / (4 * ((C_mul : ℝ) + 1))) =
        (29 / 40) * (ε / ((C_mul : ℝ) + 1)) by field_simp [hC1]; ring]
    have hC_lt : (C_mul : ℝ) / ((C_mul : ℝ) + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
    have hmul_le := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg C_mul)
    rw [show (C_mul : ℝ) * ((29 / 40) * (ε / ((C_mul : ℝ) + 1))) =
        (29 / 40) * ((C_mul : ℝ) / ((C_mul : ℝ) + 1)) * ε by ring] at hmul_le
    nlinarith
  have hη_free : η < ε / (M_F : ℝ) := by
    have : η ≤ ε / (2 * (M_F : ℝ)) :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    have : 0 < ε / (2 * (M_F : ℝ)) := by positivity
    linarith [show ε / (M_F : ℝ) = 2 * (ε / (2 * (M_F : ℝ))) by ring]
  have hbad_err : ((L + 1 : ℕ) : ℝ) * (5 * δ_Q) +
      (L : ℝ) * ((E_diff.card : ℝ) * (δ_conj + 2 * η)) ≤ ε / (2 * (M_F : ℝ)) := by
    have h1 : δ_Q ≤ ε / (24 * ((L : ℝ) + 1) * (M_F : ℝ)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have : δ_conj ≤ ε / (8 * ((L : ℝ) + 1) * (E_size : ℝ) * (M_F : ℝ)) := min_le_right _ _
    have : η ≤ ε / (16 * ((L : ℝ) + 1) * (E_size : ℝ) * (M_F : ℝ)) :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    have hL1 : ((L : ℝ) + 1) ≠ 0 := by positivity
    have hE1 : (E_size : ℝ) ≠ 0 := by positivity
    have ha : ((L + 1 : ℕ) : ℝ) * (5 * δ_Q) ≤ (5 / 24) * (ε / (M_F : ℝ)) := by
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by norm_num))
        (by positivity)).trans_eq ?_; push_cast; field_simp [hL1, hMF_pos.ne']
    have hLE : (L : ℝ) * (E_diff.card : ℝ) ≤ ((L : ℝ) + 1) * (E_size : ℝ) := by
      have : (E_diff.card : ℝ) ≤ (E_size : ℝ) := by dsimp [E_size]; push_cast; linarith
      nlinarith [Nat.cast_nonneg (α := ℝ) L, Nat.cast_nonneg (α := ℝ) E_diff.card]
    have hsum2 : δ_conj + 2 * η ≤ ε / (4 * ((L : ℝ) + 1) * (E_size : ℝ) * (M_F : ℝ)) := by
      linarith [show ε / (8 * ((L : ℝ) + 1) * (E_size : ℝ) * (M_F : ℝ)) +
          2 * (ε / (16 * ((L : ℝ) + 1) * (E_size : ℝ) * (M_F : ℝ))) =
          ε / (4 * ((L : ℝ) + 1) * (E_size : ℝ) * (M_F : ℝ)) by
        field_simp [hL1, hE1, hMF_pos.ne']; ring]
    have hb : (L : ℝ) * ((E_diff.card : ℝ) * (δ_conj + 2 * η)) ≤ (1 / 4) * (ε / (M_F : ℝ)) := by
      rw [← mul_assoc]
      exact (mul_le_mul hLE hsum2 (by positivity) (by positivity)).trans_eq
        (by field_simp [hL1, hE1, hMF_pos.ne'])
    have : 0 < ε / (M_F : ℝ) := by positivity
    linarith [show ε / (2 * (M_F : ℝ)) = (1 / 2) * (ε / (M_F : ℝ)) by ring]
  exact exists_twisted_soficApprox hε (fun b g hg ↦ by simp [F_G, hg]) hL_ge hmult_bound hD
    hδQ_pos (by linarith) hη_pos hδconj_pos hQ huncov Finset.subset_union_left
    Finset.subset_union_right hE_K
    (fun r s₁ hs₁ s₂ hs₂ ↦ Finset.mem_biUnion.mpr
      ⟨s₂, Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hs₂⟩,
        Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hs₁⟩)⟩)
    hρ₀ (fun h hh ↦ by rw [Equiv.Perm.normHammingDist_comm]; exact hu h hh)
    (fun x hx s hs ↦ by simp [F_G, hmem_letters x hx s hs])
    (fun b h hh ↦ hmem_FG b (by simp [hh]))
    (fun x hx ⟨b, g⟩ hs hnot h hh ↦ Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨h, hh, Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨hmem_letters x hx ⟨b, g⟩ hs, hnot⟩)⟩))
    hC_err hη_free hbad_err

/-- **Binary Elek–Szabó theorem (2011, Theorem 1)**: the amalgamated free product $G_1 *_H G_2$
of two sofic groups over a common subgroup $H$ admitting Følner sets is sofic. -/
theorem isSofic_bool_of_hasFoelnerSets.{u, v}
    {H : Type u} [Group H] {G₁ G₂ : Type v} [Group G₁] [Group G₂]
    {φ₁ : H →* G₁} {φ₂ : H →* G₂} (hφ₁ : Function.Injective φ₁) (hφ₂ : Function.Injective φ₂)
    (hG₁ : Group.IsSofic G₁) (hG₂ : Group.IsSofic G₂) (hH : TauCeti.HasFoelnerSets H) :
    Group.IsSofic (Monoid.PushoutI (G := Bool.rec G₁ G₂)
      (Bool.rec (motive := fun b ↦ H →* Bool.rec G₁ G₂ b) φ₁ φ₂)) :=
  isSofic_bool_indexed_of_hasFoelnerSets (G := Bool.rec G₁ G₂)
    (φ := Bool.rec (motive := fun b ↦ H →* Bool.rec G₁ G₂ b) φ₁ φ₂)
    (Bool.rec hφ₁ hφ₂) (Bool.rec hG₁ hG₂) hH

/-- **Binary Elek–Szabó theorem for discrete amenable amalgamated subgroups**: the amalgamated
free product $G_1 *_H G_2$ of two sofic groups over a discrete amenable subgroup $H$ is sofic. -/
theorem isSofic_bool_of_amenable.{u, v}
    {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [DiscreteTopology H] [TauCeti.Amenable H] {G₁ G₂ : Type v} [Group G₁] [Group G₂]
    {φ₁ : H →* G₁} {φ₂ : H →* G₂} (hφ₁ : Function.Injective φ₁) (hφ₂ : Function.Injective φ₂)
    (hG₁ : Group.IsSofic G₁) (hG₂ : Group.IsSofic G₂) :
    Group.IsSofic (Monoid.PushoutI (G := Bool.rec G₁ G₂)
      (Bool.rec (motive := fun b ↦ H →* Bool.rec G₁ G₂ b) φ₁ φ₂)) :=
  isSofic_bool_of_hasFoelnerSets hφ₁ hφ₂ hG₁ hG₂ TauCeti.Amenable.hasFoelnerSets

end BinarySofic

/-! ### 4. Finite-index and arbitrary-index Elek–Szabó amalgamated free product theorem -/

section ArbitraryIndexSofic

private def pushoutFinZeroEquiv {H : Type*} [Group H]
    {G : Fin 0 → Type*} [∀ i, Group (G i)] (φ : ∀ i, H →* G i) : PushoutI φ ≃* H where
  toFun := lift (fun i ↦ i.elim0) (MonoidHom.id H) (fun i ↦ i.elim0)
  invFun := base φ
  left_inv x := by
    induction x using PushoutI.induction_on with
    | of i _ => exact i.elim0
    | base h => simp [lift_base]
    | mul _ _ ih1 ih2 => simp [map_mul, ih1, ih2]
  right_inv h := by simp [lift_base]
  map_mul' := map_mul _

private def pushoutFinSuccEquivAux {n : ℕ} {H : Type*} [Group H]
    {G : Fin (n + 1) → Type*} [∀ i, Group (G i)] (φ : ∀ i, H →* G i)
    {B : Bool → Type*} [∀ b, Group (B b)]
    (e₀ : PushoutI (fun i : Fin n ↦ φ i.castSucc) ≃* B false)
    (e₁ : G (Fin.last n) ≃* B true) (ψ : ∀ b : Bool, H →* B b)
    (hψ₀ : ψ false = e₀.toMonoidHom.comp (base fun i : Fin n ↦ φ i.castSucc))
    (hψ₁ : ψ true = e₁.toMonoidHom.comp (φ (Fin.last n))) :
    PushoutI φ ≃* PushoutI ψ := by
  let toHom : PushoutI φ →* PushoutI ψ :=
    lift (Fin.lastCases (motive := fun i ↦ G i →* PushoutI ψ)
        ((of (φ := ψ) true).comp e₁.toMonoidHom)
        (fun i ↦ (of (φ := ψ) false).comp
          (e₀.toMonoidHom.comp (of (φ := fun j : Fin n ↦ φ j.castSucc) i))))
      (base ψ)
      (Fin.lastCases
        (by simp only [Fin.lastCases_last]; rw [MonoidHom.comp_assoc, ← hψ₁, of_comp_eq_base])
        (fun i ↦ by
          simp only [Fin.lastCases_castSucc]
          rw [MonoidHom.comp_assoc, MonoidHom.comp_assoc, of_comp_eq_base, ← hψ₀, of_comp_eq_base]))
  let invHom : PushoutI ψ →* PushoutI φ :=
    lift (Bool.rec (motive := fun b ↦ B b →* PushoutI φ)
        ((mapIndex φ Fin.castSucc).comp e₀.symm.toMonoidHom)
        ((of (φ := φ) (Fin.last n)).comp e₁.symm.toMonoidHom))
      (base φ)
      (Bool.rec (by ext h; simp [hψ₀, mapIndex_base]) (by ext h; simp [hψ₁, of_apply_eq_base]))
  refine ⟨⟨toHom, invHom, fun x ↦ ?_, fun y ↦ ?_⟩, toHom.map_mul⟩
  · induction x using PushoutI.induction_on with
    | of i g =>
      refine Fin.lastCases (fun g ↦ by simp [toHom, invHom, lift_of])
        (fun j g ↦ by simp [toHom, invHom, lift_of, mapIndex_of]) i g
    | base h => simp [toHom, invHom, lift_base]
    | mul _ _ ih1 ih2 => simp [map_mul, ih1, ih2]
  · induction y using PushoutI.induction_on with
    | of b g =>
      refine Bool.rec (fun z ↦ ?_) (fun g ↦ by simp [toHom, invHom, lift_of]) b g
      rw [← e₀.apply_symm_apply z]; generalize e₀.symm z = w
      induction w using PushoutI.induction_on with
      | of i g => simp [toHom, invHom, lift_of, mapIndex_of]
      | base h =>
        suffices base ψ h = of (φ := ψ) false (e₀ (base (fun i : Fin n ↦ φ i.castSucc) h)) by
          simpa [toHom, invHom, lift_of, mapIndex_base, lift_base] using this
        rw [← of_apply_eq_base (φ := ψ) false h, hψ₀]; rfl
      | mul _ _ ih1 ih2 => simp [map_mul, ih1, ih2]
    | base h => simp [toHom, invHom, lift_base]
    | mul _ _ ih1 ih2 => simp [map_mul, ih1, ih2]

private lemma isSofic_fin_of_hasFoelnerSets.{u, v} :
    ∀ {n : ℕ} {H : Type u} [Group H] {G : Fin n → Type v} [∀ i, Group (G i)]
      {φ : ∀ i, H →* G i}, (∀ i, Function.Injective (φ i)) →
      (∀ i, Group.IsSofic (G i)) → TauCeti.HasFoelnerSets H → Group.IsSofic (Monoid.PushoutI φ)
  | 0, _, _, _, _, φ, _, _, hH =>
    (pushoutFinZeroEquiv φ).isSofic (Group.isSofic_of_hasFoelnerSets hH)
  | n + 1, H, _, G, _, φ, hφ, hG, hH => by
    let e_last : G (Fin.last n) ≃* ULift.{u} (G (Fin.last n)) := MulEquiv.ulift.symm
    have hsofic := isSofic_bool_of_hasFoelnerSets
      (φ₁ := base fun i : Fin n ↦ φ i.castSucc) (φ₂ := e_last.toMonoidHom.comp (φ (Fin.last n)))
      (base_injective fun i : Fin n ↦ hφ i.castSucc)
      (e_last.injective.comp (hφ (Fin.last n)))
      (isSofic_fin_of_hasFoelnerSets (fun i ↦ hφ i.castSucc) (fun i ↦ hG i.castSucc) hH)
      (e_last.symm.isSofic (hG (Fin.last n))) hH
    exact (pushoutFinSuccEquivAux φ (MulEquiv.refl _) e_last
      (B := Bool.rec (PushoutI fun i : Fin n ↦ φ i.castSucc) (ULift.{u} (G (Fin.last n))))
      (Bool.rec (motive := fun b ↦ H →*
          Bool.rec (PushoutI fun i : Fin n ↦ φ i.castSucc) (ULift.{u} (G (Fin.last n))) b)
        (base fun i : Fin n ↦ φ i.castSucc) (e_last.toMonoidHom.comp (φ (Fin.last n))))
      (by ext; rfl) rfl).isSofic hsofic

/-- **Elek–Szabó theorem (2011, Theorem 1)**: the amalgamated free product `*_{H, i} G i` of an
arbitrary family of sofic groups over a common subgroup `H` admitting Følner sets is sofic. -/
theorem isSofic_of_hasFoelnerSets
    {ι H : Type*} [Group H] {G : ι → Type*} [∀ i, Group (G i)]
    {φ : ∀ i, H →* G i} (hφ : ∀ i, Function.Injective (φ i))
    (hG : ∀ i, Group.IsSofic (G i)) (hH : TauCeti.HasFoelnerSets H) :
    Group.IsSofic (Monoid.PushoutI φ) := by
  classical
  refine Group.isSofic_of_forall_fg_subgroup fun M hM ↦ ?_
  obtain ⟨S, rfl⟩ := Subgroup.isMulFG_iff.mp hM
  rcases NormalWord.transversal_nonempty φ hφ with ⟨d⟩
  let I : Finset ι :=
    S.biUnion fun g ↦ ((NormalWord.equiv (d := d) g).toList.map Sigma.fst).toFinset
  let e : Fin I.card → ι := fun k ↦ (I.equivFin.symm k).1
  let Φ : PushoutI (fun k : Fin I.card ↦ φ (e k)) →* PushoutI φ := mapIndex φ e
  have hΦ_inj : Function.Injective Φ :=
    mapIndex_injective hφ (Subtype.val_injective.comp I.equivFin.symm.injective)
  have hM_le : Subgroup.closure (S : Set (PushoutI φ)) ≤ Φ.range := by
    rw [Subgroup.closure_le]; intro g hg
    let w := NormalWord.equiv (d := d) g
    rw [(NormalWord.equiv.symm_apply_apply g).symm]
    refine Φ.range.mul_mem ⟨base _ w.head, mapIndex_base φ e w.head⟩ ?_
    have hlist : ∀ (l : List (Σ i, G i)), (∀ s ∈ l, s.1 ∈ I) →
        ofCoprodI (φ := φ) (l.map fun s ↦ CoprodI.of s.2).prod ∈ Φ.range := fun l hl ↦ by
      induction l with
      | nil => simp
      | cons s l ih =>
        rcases s with ⟨i, a⟩; simp only [List.map_cons, List.prod_cons, map_mul, ofCoprodI_of]
        have hi : i ∈ I := hl ⟨i, a⟩ List.mem_cons_self
        have hof : of (φ := φ) i a ∈ Φ.range := by
          generalize hk : I.equivFin ⟨i, hi⟩ = k
          have hek : e k = i := by
            simpa [e] using (congrArg (fun x ↦ (I.equivFin.symm x).1) hk).symm
          subst hek; exact ⟨of k a, mapIndex_of φ e k a⟩
        exact Φ.range.mul_mem hof (ih fun s' hs' ↦ hl s' (List.mem_cons_of_mem _ hs'))
    exact hlist w.toList fun s hs ↦
      Finset.mem_biUnion.mpr ⟨g, hg, List.mem_toFinset.mpr (List.mem_map.mpr ⟨s, hs, rfl⟩)⟩
  exact (isSofic_fin_of_hasFoelnerSets (fun k ↦ hφ (e k)) (fun k ↦ hG (e k)) hH).of_injective
    (ι := (MonoidHom.ofInjective hΦ_inj).symm.toMonoidHom.comp (Subgroup.inclusion hM_le))
    ((MonoidHom.ofInjective hΦ_inj).symm.injective.comp (Subgroup.inclusion_injective hM_le))

/-- **Elek–Szabó theorem for discrete amenable amalgamated subgroups**: the amalgamated free
product `*_{H, i} G i` of an arbitrary family of sofic groups over a discrete amenable subgroup
`H` is sofic. -/
theorem isSofic_of_amenable
    {ι H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [DiscreteTopology H] [TauCeti.Amenable H] {G : ι → Type*} [∀ i, Group (G i)]
    {φ : ∀ i, H →* G i} (hφ : ∀ i, Function.Injective (φ i)) (hG : ∀ i, Group.IsSofic (G i)) :
    Group.IsSofic (Monoid.PushoutI φ) :=
  isSofic_of_hasFoelnerSets hφ hG TauCeti.Amenable.hasFoelnerSets

end ArbitraryIndexSofic

end Monoid.PushoutI
