module

public import PaperLib.Algebra.Hyperstructure.FuzzyKrasner
public import Mathlib.Order.Atoms
public import Mathlib.Order.Zorn
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.Ideal.Span

import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Int

/-!
# Fuzzy Subhypergroups, Subhyperrings, $F$-Hyperideals, and Homomorphisms

This module develops substructures, $F$-hyperideals, ideal-theoretic constructions, and
homomorphisms for Krasner $F^{(m,n)}$-hyperrings on top of
`PaperLib.Algebra.Hyperstructure.FuzzyKrasner`:

1. **Additive $F^m$-subhypergroups (`FAddSubhypergroup`)**: crisp subsets containing `zero`,
   closed under `inv` and `m`-ary hyperaddition `hadd`, constructed via binary `badd` closure
   (`ofBadd`) or subtraction closure (`ofSub`), with `CompleteLattice` and `chainUnion`.
2. **Krasner $F$-subhyperrings (`FSubhyperring`)**: `FAddSubhypergroup`s closed under `fhop`
   (equivalently `mulVal`), inheriting canonical `KrasnerFHyperring` and `CommKrasnerFHyperring`
   structures on their subtype carriers.
3. **$F$-hyperideals (`FHyperideal`)**: `FAddSubhypergroup`s absorbing `n`-ary multiplication in
   every slot (`fhop_mem_subset'`, `mulVal_mem`), equipped with `CompleteLattice`, `mem_sup_iff`,
   `chainUnion`, `eq_top_iff_scalarFId_mem`, `span`/`giSpan`, `IsMaximal`, `jacobsonRadical`,
   `IsPrime`, `radical`, `IsPrimary`, `IsStrongPrimary`, and `IsStrongPrimary.toIsPrimary`.
4. **Krasner $F^{(m,n)}$-hyperring homomorphisms (`FHyperringHom`) and discrete ideals**:
   good homomorphisms preserving `zero`, `supp ∘ hadd`, and `supp ∘ fhop` (hence `inv` and
   `mulVal`), hyperideal pullbacks `FHyperideal.comap`, discrete ring-ideal lifts
   `idealToFHyperideal`, and nontrivial prime $F$-hyperideal witness.

## Main declarations

- `FuzzyHyperstructure.FAddSubhypergroup`, `FuzzyHyperstructure.FAddSubhypergroup.ofBadd`,
  `FuzzyHyperstructure.FAddSubhypergroup.ofSub`,
  `FuzzyHyperstructure.FAddSubhypergroup.instCompleteLattice`: additive $F^m$-subhypergroups.
- `FuzzyHyperstructure.FSubhyperring`, `FuzzyHyperstructure.FSubhyperring.instKrasnerFHyperring`,
  `FuzzyHyperstructure.FSubhyperring.instCommKrasnerFHyperring`: subhyperrings and inherited
  Krasner $F^{(m,n)}$-hyperring instances.
- `FuzzyHyperstructure.FHyperideal`, `FuzzyHyperstructure.FHyperideal.instCompleteLattice`,
  `FuzzyHyperstructure.FHyperideal.mem_sup_iff`, `FuzzyHyperstructure.FHyperideal.chainUnion`,
  `FuzzyHyperstructure.FHyperideal.eq_top_iff_scalarFId_mem`,
  `FuzzyHyperstructure.FHyperideal.span`, `FuzzyHyperstructure.FHyperideal.giSpan`:
  $F$-hyperideals, complete lattice, chain unions, identity criterion, and generated hyperideals.
- `FuzzyHyperstructure.FHyperideal.IsMaximal`,
  `FuzzyHyperstructure.FHyperideal.jacobsonRadical`, `FuzzyHyperstructure.FHyperideal.IsPrime`,
  `FuzzyHyperstructure.FHyperideal.radical`, `FuzzyHyperstructure.FHyperideal.IsPrimary`,
  `FuzzyHyperstructure.FHyperideal.IsStrongPrimary`: special $F$-hyperideal classes and radicals.
- `FuzzyHyperstructure.FHyperringHom`, `FuzzyHyperstructure.FHyperringHom.map_inv`,
  `FuzzyHyperstructure.FHyperringHom.map_mulVal`, `FuzzyHyperstructure.FHyperideal.comap`,
  `FuzzyHyperstructure.idealToFHyperideal`: homomorphisms, pullbacks, and discrete ideal lifts.
-/

public section

namespace FuzzyHyperstructure

open FuzzySet FuzzySet.LFuzzySet PaperLib.FuzzySet.LFuzzySet

section FAddSubhypergroupDefs

/-- An additive $F^m$-subhypergroup of a canonical $F^m$-hypergroup `(G, hadd, zero, inv)`:
a crisp subset containing `zero`, closed under `inv`, and support-closed under `hadd`. -/
@[ext] structure FAddSubhypergroup (m : ℕ) (G : Type*) [CanonicalFHypergroup m G] where
  /-- Underlying subset of elements of `G`. -/
  carrier : Set G
  /-- Membership of the $F$-identity `CanonicalFHypergroup.zero m`. -/
  zero_mem' : CanonicalFHypergroup.zero m ∈ carrier
  /-- Closure under `m`-ary fuzzy hyperaddition supports. -/
  hadd_subset' : ∀ a : Fin m → G,
    (∀ i, a i ∈ carrier) → supp (CanonicalFHypergroup.hadd a) ⊆ carrier
  /-- Closure under additive inversion `CanonicalFHypergroup.inv m`. -/
  inv_mem' : ∀ {a : G}, a ∈ carrier → CanonicalFHypergroup.inv m a ∈ carrier

namespace FAddSubhypergroup

section Basic
variable {m : ℕ} {G : Type*} [CanonicalFHypergroup m G]
variable {S S₁ S₂ : FAddSubhypergroup m G} {x a b : G}

/-- `SetLike` coercion from `FAddSubhypergroup m G` to `Set G`. -/
instance instSetLike : SetLike (FAddSubhypergroup m G) G where
  coe S := S.carrier
  coe_injective S₁ S₂ h := by cases S₁; cases S₂; congr

/-- Partial order on `FAddSubhypergroup m G` by subset inclusion. -/
instance instPartialOrder : PartialOrder (FAddSubhypergroup m G) :=
  PartialOrder.ofSetLike _

@[simp, grind =] theorem mem_carrier : x ∈ S.carrier ↔ x ∈ S := Iff.rfl

@[simp] theorem zero_mem (S : FAddSubhypergroup m G) :
    CanonicalFHypergroup.zero m ∈ S := S.zero_mem'

/-- Closure of an additive $F^m$-subhypergroup under additive inversion. -/
theorem inv_mem (S : FAddSubhypergroup m G) (ha : a ∈ S) :
    CanonicalFHypergroup.inv m a ∈ S := S.inv_mem' ha

@[simp, grind =] theorem inv_mem_iff : CanonicalFHypergroup.inv m a ∈ S ↔ a ∈ S :=
  ⟨fun h ↦ CanonicalFHypergroup.inv_inv (m := m) a ▸ S.inv_mem h, S.inv_mem⟩

/-- Closure of an additive $F^m$-subhypergroup under `m`-ary hyperaddition supports. -/
@[simp] theorem hadd_subset (S : FAddSubhypergroup m G) {a : Fin m → G} (ha : ∀ i, a i ∈ S) :
    supp (CanonicalFHypergroup.hadd a) ⊆ (S : Set G) := S.hadd_subset' a ha

/-- Closure of an additive $F^m$-subhypergroup under binary hyperaddition `badd`. -/
@[simp] theorem badd_subset (S : FAddSubhypergroup m G) (ha : a ∈ S) (hb : b ∈ S) :
    CanonicalFHypergroup.badd m a b ⊆ (S : Set G) := by
  rw [CanonicalFHypergroup.badd_def]
  refine S.hadd_subset fun k ↦ ?_
  simp only [pairVec_def]
  split_ifs
  · exact ha
  · exact hb
  · exact S.zero_mem

private lemma supp_hadd_update_last_zero {u : Fin m → G}
    (hu : u ⟨m - 1, by have := CanonicalFHypergroup.two_le_add (m := m) G; omega⟩ =
      CanonicalFHypergroup.zero m) (v : G) :
    supp (CanonicalFHypergroup.hadd
      (Function.update u ⟨m - 1, by
        have := CanonicalFHypergroup.two_le_add (m := m) G; omega⟩ v)) =
      ⋃ w ∈ supp (CanonicalFHypergroup.hadd u), CanonicalFHypergroup.badd m w v := by
  have hm : 2 ≤ m := CanonicalFHypergroup.two_le_add (m := m) G
  let i₀ : Fin m := ⟨0, by omega⟩
  let im : Fin m := ⟨m - 1, by omega⟩
  let vec : Fin (2 * m - 1) → G := fun p ↦
    if hp : p.val < m - 1 then u ⟨p.val, by omega⟩
    else if p.val = m then v
    else CanonicalFHypergroup.zero m
  have hinner0 : innerSlice i₀ vec = u := by
    ext r
    simp only [innerSlice_def, vec]
    have hr : r.val < m := r.isLt
    by_cases hlt : r.val < m - 1
    · simp [i₀, hlt]
    · have hrim : r = im := Fin.ext (by dsimp [im]; omega)
      have hne1 : ¬ (r.val < m - 1) := hlt
      have hne2 : r.val ≠ m := by omega
      simp only [i₀, zero_add, hne1, ↓reduceDIte, hne2, ↓reduceIte]
      rw [hrim]
      exact hu.symm
  have hL : supp (assocTerm (CanonicalFHypergroup.hadd (m := m)) i₀ vec) =
      ⋃ w ∈ supp (CanonicalFHypergroup.hadd u), CanonicalFHypergroup.badd m w v := by
    have heq : assocTerm (CanonicalFHypergroup.hadd (m := m)) i₀ vec =
        eval (CanonicalFHypergroup.hadd (m := m))
          (pairFuzzyVec (CanonicalFHypergroup.hadd u) (crisp {v})
            (CanonicalFHypergroup.zero m)) := by
      rw [assocTerm_def]
      congr 1
      ext k
      by_cases hk0 : k = i₀
      · subst hk0
        simp [hinner0, pairFuzzyVec_def, i₀]
      · have hk0v : k.val ≠ 0 := fun h ↦ hk0 (Fin.ext h)
        have hlt : ¬ k < i₀ := by change ¬ (k.val < 0); omega
        by_cases hk1 : k.val = 1
        · have hk1' : k.val = 1 := hk1
          have hm1 : m - 1 + 1 = m := by omega
          have hnm : ¬ (m < m - 1) := by omega
          simp [hlt, hk0, pairFuzzyVec_def, hk1', vec, hm1, hnm]
        · have hge : 2 ≤ k.val := by omega
          have hn1 : ¬ (m - 1 + k.val < m - 1) := by omega
          have hn2 : m - 1 + k.val ≠ m := by omega
          simp [hlt, hk0, pairFuzzyVec_of_two_le hge, vec, hn1, hn2]
    rw [heq]
    ext z
    rw [mem_supp_eval_pairFuzzyVec hm]
    simp only [supp_crisp, Set.mem_singleton_iff, CanonicalFHypergroup.badd_def, Set.mem_iUnion,
      exists_prop]
    exact ⟨fun ⟨w, hw, x₂, hx₂, hz⟩ ↦ ⟨w, hw, hx₂ ▸ hz⟩,
      fun ⟨w, hw, hz⟩ ↦ ⟨w, hw, v, rfl, hz⟩⟩
  have hinnerm : innerSlice im vec = singleVec ⟨1, hm⟩ v (CanonicalFHypergroup.zero m) := by
    ext r
    simp only [innerSlice_def, vec]
    by_cases hr0 : r.val = 0
    · have hr : r ≠ ⟨1, hm⟩ := Fin.ne_of_val_ne (by simp [hr0])
      have h1 : ¬ (im.val + r.val < m - 1) := by dsimp [im]; omega
      have h2 : im.val + r.val ≠ m := by dsimp [im]; omega
      simp [singleVec_of_ne hr, h1, h2]
    · by_cases hr1 : r.val = 1
      · have hr : r = ⟨1, hm⟩ := Fin.ext hr1
        have him1 : im.val + 1 = m := by dsimp [im]; omega
        rw [hr, singleVec_self]
        simp [him1]
      · have hr : r ≠ ⟨1, hm⟩ := Fin.ne_of_val_ne (by simp [hr1])
        have h1 : ¬ (im.val + r.val < m - 1) := by dsimp [im]; omega
        have h2 : im.val + r.val ≠ m := by dsimp [im]; omega
        simp [singleVec_of_ne hr, h1, h2]
  have hR : supp (assocTerm (CanonicalFHypergroup.hadd (m := m)) im vec) =
      supp (CanonicalFHypergroup.hadd (Function.update u im v)) := by
    ext z
    rw [assocTerm_def, mem_supp_eval_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨b, hb, hzb⟩
      have hbeq : b = Function.update u im v := by
        ext k
        have hbk := hb k
        by_cases hkm : k < im
        · have hne : k ≠ im := ne_of_lt hkm
          have hkv : k.val < m - 1 := hkm
          simp only [hkm, ↓reduceIte, supp_crisp, Set.mem_singleton_iff, vec, hkv,
            ↓reduceDIte] at hbk
          rw [hbk, Function.update_of_ne hne]
        · have hk : k = im :=
            Fin.ext (by have := k.isLt; change ¬ k.val < m - 1 at hkm; dsimp [im]; omega)
          subst hk
          have hlt : ¬ im < im := lt_irrefl _
          simp only [hlt, ↓reduceIte, hinnerm, CanonicalFHypergroup.supp_hadd_singleVec_zero,
            Set.mem_singleton_iff] at hbk
          rw [hbk, Function.update_self]
      rwa [← hbeq]
    · intro hz
      refine ⟨Function.update u im v, fun k ↦ ?_, hz⟩
      by_cases hkm : k < im
      · have hne : k ≠ im := ne_of_lt hkm
        have hkv : k.val < m - 1 := hkm
        simp [hkm, Function.update_of_ne hne, vec, hkv]
      · have hk : k = im :=
          Fin.ext (by have := k.isLt; change ¬ k.val < m - 1 at hkm; dsimp [im]; omega)
        subst hk
        simp [hinnerm]
  have ha := congrArg supp (CanonicalFHypergroup.hadd_assoc i₀ im vec)
  rw [hL, hR] at ha
  exact ha.symm

private lemma supp_hadd_update_eq_iUnion_badd (a : Fin m → G) (k : Fin m) :
    supp (CanonicalFHypergroup.hadd a) =
      ⋃ w ∈ supp (CanonicalFHypergroup.hadd (Function.update a k (CanonicalFHypergroup.zero m))),
        CanonicalFHypergroup.badd m w (a k) := by
  have hm : 2 ≤ m := CanonicalFHypergroup.two_le_add (m := m) G
  let im : Fin m := ⟨m - 1, by omega⟩
  let σ : Equiv.Perm (Fin m) := Equiv.swap k im
  let a' : Fin m → G := a ∘ σ
  let u : Fin m → G := Function.update a' im (CanonicalFHypergroup.zero m)
  have hu : u im = CanonicalFHypergroup.zero m := Function.update_self _ _ _
  have hua' : Function.update u im (a k) = a' := by
    ext r
    by_cases hr : r = im
    · subst hr; simp [a', σ]
    · simp [u, Function.update_of_ne hr]
  have ha_comm : CanonicalFHypergroup.hadd a' = CanonicalFHypergroup.hadd a :=
    CanonicalFHypergroup.hadd_comm a σ
  have hu_comm : CanonicalFHypergroup.hadd u =
      CanonicalFHypergroup.hadd (Function.update a k (CanonicalFHypergroup.zero m)) := by
    have hvec : Function.update a k (CanonicalFHypergroup.zero m) ∘ σ = u := by
      ext r
      by_cases hr : r = im
      · subst hr; simp [u, σ]
      · have hne : σ r ≠ k := fun h ↦ hr (σ.injective (by simpa [σ] using h))
        simp [u, a', Function.update_of_ne hr, Function.update_of_ne hne]
    rw [← hvec]
    exact CanonicalFHypergroup.hadd_comm _ σ
  have hstep := supp_hadd_update_last_zero hu (a k)
  rw [hua', ha_comm, hu_comm] at hstep
  exact hstep

/-- Induction upgrading binary `badd` closure to full `m`-ary `hadd` support closure. -/
lemma hadd_subset_of_badd_subset (S : Set G)
    (h0 : CanonicalFHypergroup.zero m ∈ S)
    (hbadd : ∀ ⦃a b : G⦄, a ∈ S → b ∈ S → CanonicalFHypergroup.badd m a b ⊆ S) :
    ∀ (a : Fin m → G), (∀ i, a i ∈ S) → supp (CanonicalFHypergroup.hadd a) ⊆ S := by
  have hgen : ∀ (d : ℕ) (a : Fin m → G),
      (∀ i : Fin m, d ≤ i.val → a i = CanonicalFHypergroup.zero m) →
      (∀ i, a i ∈ S) → supp (CanonicalFHypergroup.hadd a) ⊆ S := by
    intro d
    induction d with
    | zero =>
      intro a ha _
      have hm : 2 ≤ m := CanonicalFHypergroup.two_le_add (m := m) G
      have ha_zero : a = singleVec ⟨0, by omega⟩
          (CanonicalFHypergroup.zero m) (CanonicalFHypergroup.zero m) := by
        ext i
        rw [ha i (Nat.zero_le _)]
        by_cases hi : i = ⟨0, by omega⟩
        · subst hi; simp
        · simp [singleVec_of_ne hi]
      rw [ha_zero, CanonicalFHypergroup.supp_hadd_singleVec_zero]
      exact Set.singleton_subset_iff.mpr h0
    | succ d ih =>
      intro a hzero haS
      by_cases hdm : d < m
      · let k : Fin m := ⟨d, hdm⟩
        let a' : Fin m → G := Function.update a k (CanonicalFHypergroup.zero m)
        have ha'zero : ∀ i : Fin m, d ≤ i.val → a' i = CanonicalFHypergroup.zero m := by
          intro i hi
          by_cases hik : i = k
          · subst hik; simp [a']
          · have hgt : d + 1 ≤ i.val := Nat.lt_of_le_of_ne hi (fun h ↦ hik (Fin.ext h.symm))
            dsimp only [a']; rw [Function.update_of_ne hik]; exact hzero i hgt
        have ha'S : ∀ i, a' i ∈ S := fun i ↦ by
          by_cases hik : i = k
          · subst hik; simpa [a'] using h0
          · dsimp only [a']; rw [Function.update_of_ne hik]; exact haS i
        have hih := ih a' ha'zero ha'S
        rw [supp_hadd_update_eq_iUnion_badd a k]
        intro z hz
        rcases Set.mem_iUnion₂.mp hz with ⟨w, hw, hzw⟩
        exact hbadd (hih hw) (haS k) hzw
      · exact ih a (fun i hi ↦ hzero i (by omega)) haS
  exact fun a ha ↦ hgen m a (fun i hi ↦ absurd hi (not_le_of_gt i.isLt)) ha

/-- Construct an `FAddSubhypergroup m G` from membership of `zero`, closure under `badd`, and
closure under `inv`. -/
@[expose] def ofBadd (S : Set G) (h0 : CanonicalFHypergroup.zero m ∈ S)
    (hbadd : ∀ ⦃a b : G⦄, a ∈ S → b ∈ S → CanonicalFHypergroup.badd m a b ⊆ S)
    (hinv : ∀ ⦃a : G⦄, a ∈ S → CanonicalFHypergroup.inv m a ∈ S) :
    FAddSubhypergroup m G where
  carrier := S
  zero_mem' := h0
  hadd_subset' a ha := hadd_subset_of_badd_subset S h0 hbadd a ha
  inv_mem' ha := hinv ha

@[simp, grind =] theorem mem_ofBadd {S : Set G} {h0 hbadd hinv} :
    x ∈ ofBadd (m := m) S h0 hbadd hinv ↔ x ∈ S := Iff.rfl

/-- Subtraction-criterion constructor for `FAddSubhypergroup m G`: a nonempty subset closed under
`(a, b) ↦ badd m a (inv m b)` forms an additive $F^m$-subhypergroup. -/
@[expose] def ofSub (S : Set G) (hne : S.Nonempty)
    (hsub : ∀ ⦃a b : G⦄, a ∈ S → b ∈ S →
      CanonicalFHypergroup.badd m a (CanonicalFHypergroup.inv m b) ⊆ S) :
    FAddSubhypergroup m G :=
  have h0 : CanonicalFHypergroup.zero m ∈ S := by
    rcases hne with ⟨a, ha⟩
    exact hsub ha ha (CanonicalFHypergroup.zero_mem_hadd_inv a)
  have hinv : ∀ ⦃b : G⦄, b ∈ S → CanonicalFHypergroup.inv m b ∈ S := fun b hb ↦ by
    have hmem : CanonicalFHypergroup.inv m b ∈
        CanonicalFHypergroup.badd m (CanonicalFHypergroup.zero m)
          (CanonicalFHypergroup.inv m b) := by
      rw [CanonicalFHypergroup.zero_badd_eq]; rfl
    exact hsub h0 hb hmem
  ofBadd S h0 (fun a b ha hb ↦ by
    simpa only [CanonicalFHypergroup.inv_inv (m := m)] using hsub ha (hinv hb)) hinv

@[simp, grind =] theorem mem_ofSub {S : Set G} {hne hsub} :
    x ∈ ofSub (m := m) S hne hsub ↔ x ∈ S := Iff.rfl

/-- Indexed intersection of additive $F^m$-subhypergroups. -/
@[expose] def iInter₂ {α : Type*} (𝒮 : Set α) (f : α → FAddSubhypergroup m G) :
    FAddSubhypergroup m G where
  carrier := ⋂ I ∈ 𝒮, (f I : Set G)
  zero_mem' := Set.mem_iInter₂.mpr fun I _ ↦ (f I).zero_mem
  hadd_subset' _ ha _ hz := Set.mem_iInter₂.mpr fun I hI ↦
    (f I).hadd_subset (fun i ↦ Set.mem_iInter₂.mp (ha i) I hI) hz
  inv_mem' ha := Set.mem_iInter₂.mpr fun I hI ↦
    (f I).inv_mem (Set.mem_iInter₂.mp ha I hI)

/-- Directed union of a nonempty chain of additive $F^m$-subhypergroups. -/
@[expose] def chainUnion {α : Type*} (c : Set α) (f : α → FAddSubhypergroup m G)
    (hchain : ∀ ⦃i⦄, i ∈ c → ∀ ⦃j⦄, j ∈ c → f i ≤ f j ∨ f j ≤ f i) {i₀ : α} (hi₀ : i₀ ∈ c) :
    FAddSubhypergroup m G :=
  ofBadd (⋃ i ∈ c, (f i : Set G)) (Set.mem_iUnion₂.mpr ⟨i₀, hi₀, (f i₀).zero_mem⟩)
    (fun a b ha hb z hz ↦ by
      rcases Set.mem_iUnion₂.mp ha with ⟨i, hi, hai⟩
      rcases Set.mem_iUnion₂.mp hb with ⟨j, hj, hbj⟩
      exact (hchain hi hj).elim
        (fun hij ↦ Set.mem_iUnion₂.mpr ⟨j, hj, (f j).badd_subset (hij hai) hbj hz⟩)
        (fun hji ↦ Set.mem_iUnion₂.mpr ⟨i, hi, (f i).badd_subset hai (hji hbj) hz⟩))
    (fun a ha ↦ let ⟨i, hi, hai⟩ := Set.mem_iUnion₂.mp ha
      Set.mem_iUnion₂.mpr ⟨i, hi, (f i).inv_mem hai⟩)

private lemma baddSet_baddSet_comm (A B C D : Set G) :
    Hyperop.hopSet (CanonicalFHypergroup.badd m)
      (Hyperop.hopSet (CanonicalFHypergroup.badd m) A B)
      (Hyperop.hopSet (CanonicalFHypergroup.badd m) C D) =
    Hyperop.hopSet (CanonicalFHypergroup.badd m)
      (Hyperop.hopSet (CanonicalFHypergroup.badd m) A C)
      (Hyperop.hopSet (CanonicalFHypergroup.badd m) B D) := by
  let inst := CanonicalFHypergroup.toAddCanonicalHypergroup m G
  let instM := @Polygroup.instMartyHypergroup G inst.toPolygroup
  change @haddSet G inst.toHyperAdd (@haddSet G inst.toHyperAdd A B)
      (@haddSet G inst.toHyperAdd C D) =
    @haddSet G inst.toHyperAdd (@haddSet G inst.toHyperAdd A C)
      (@haddSet G inst.toHyperAdd B D)
  rw [@AddMartyHypergroup.haddSet_assoc G instM,
    ← @AddMartyHypergroup.haddSet_assoc G instM B,
    @AddCanonicalHypergroup.haddSet_comm G inst B C,
    @AddMartyHypergroup.haddSet_assoc G instM,
    ← @AddMartyHypergroup.haddSet_assoc G instM]

private lemma mem_badd_inv_iff {c : G} :
    c ∈ CanonicalFHypergroup.badd m a b ↔
      CanonicalFHypergroup.inv m c ∈
        CanonicalFHypergroup.badd m (CanonicalFHypergroup.inv m a)
          (CanonicalFHypergroup.inv m b) := by
  constructor
  · intro hc
    have h1 := (CanonicalFHypergroup.mem_badd_rev hc).1
    have h2 := (CanonicalFHypergroup.mem_badd_rev h1).2
    have h3 := (CanonicalFHypergroup.mem_badd_rev h2).1
    rwa [CanonicalFHypergroup.badd_comm_set] at h3
  · intro hc
    have h1 := (CanonicalFHypergroup.mem_badd_rev hc).1
    rw [CanonicalFHypergroup.inv_inv] at h1
    have h2 := (CanonicalFHypergroup.mem_badd_rev h1).2
    rw [CanonicalFHypergroup.inv_inv] at h2
    have h3 := (CanonicalFHypergroup.mem_badd_rev h2).1
    rw [CanonicalFHypergroup.inv_inv] at h3
    rwa [CanonicalFHypergroup.badd_comm_set] at h3

/-- Binary `badd` closure on the setwise sum `hopSet (badd m) N₁ N₂` of two additive
$F^m$-subhypergroups. -/
lemma badd_hopSet_subset (N₁ N₂ : FAddSubhypergroup m G) :
    ∀ ⦃a b : G⦄,
      a ∈ Hyperop.hopSet (CanonicalFHypergroup.badd m) (N₁ : Set G) (N₂ : Set G) →
      b ∈ Hyperop.hopSet (CanonicalFHypergroup.badd m) (N₁ : Set G) (N₂ : Set G) →
      CanonicalFHypergroup.badd m a b ⊆
        Hyperop.hopSet (CanonicalFHypergroup.badd m) (N₁ : Set G) (N₂ : Set G) := by
  intro a b ha hb
  have h1 : CanonicalFHypergroup.badd m a b ⊆
      Hyperop.hopSet (CanonicalFHypergroup.badd m)
        (Hyperop.hopSet (CanonicalFHypergroup.badd m) (N₁ : Set G) N₂)
        (Hyperop.hopSet (CanonicalFHypergroup.badd m) (N₁ : Set G) N₂) := by
    rw [← Hyperop.hopSet_singleton_singleton (CanonicalFHypergroup.badd m) a b]
    exact Hyperop.hopSet_mono
      (Set.singleton_subset_iff.mpr ha) (Set.singleton_subset_iff.mpr hb)
  have h2 : Hyperop.hopSet (CanonicalFHypergroup.badd m)
      (Hyperop.hopSet (CanonicalFHypergroup.badd m) (N₁ : Set G) N₂)
      (Hyperop.hopSet (CanonicalFHypergroup.badd m) (N₁ : Set G) N₂) ⊆
      Hyperop.hopSet (CanonicalFHypergroup.badd m) (N₁ : Set G) (N₂ : Set G) := by
    rw [baddSet_baddSet_comm]
    refine Hyperop.hopSet_mono ?_ ?_
    · intro z hz
      rcases Hyperop.mem_hopSet_iff.mp hz with ⟨x, hx, y, hy, hxy⟩
      exact N₁.badd_subset hx hy hxy
    · intro z hz
      rcases Hyperop.mem_hopSet_iff.mp hz with ⟨x, hx, y, hy, hxy⟩
      exact N₂.badd_subset hx hy hxy
  exact h1.trans h2

/-- Complete lattice structure on `FAddSubhypergroup m G`. -/
instance instCompleteLattice : CompleteLattice (FAddSubhypergroup m G) where
  __ := instPartialOrder
  top := ⟨Set.univ, trivial, fun _ _ _ _ ↦ trivial, fun _ ↦ trivial⟩
  le_top _ _ _ := trivial
  bot := ofBadd {CanonicalFHypergroup.zero m} rfl
    (fun a b ha hb z hz ↦ by
      rw [Set.mem_singleton_iff] at ha hb
      subst ha; subst hb
      rwa [CanonicalFHypergroup.zero_badd_eq] at hz)
    (fun a ha ↦ by rw [Set.mem_singleton_iff] at ha; subst ha; simp)
  bot_le N x hx := by
    change x ∈ ({CanonicalFHypergroup.zero m} : Set G) at hx
    exact (Set.mem_singleton_iff.mp hx) ▸ N.zero_mem
  inf N₁ N₂ := ⟨(N₁ : Set G) ∩ N₂, ⟨N₁.zero_mem, N₂.zero_mem⟩,
    fun a ha _ hz ↦ ⟨N₁.hadd_subset (fun i ↦ (ha i).1) hz, N₂.hadd_subset (fun i ↦ (ha i).2) hz⟩,
    fun ha ↦ ⟨N₁.inv_mem ha.1, N₂.inv_mem ha.2⟩⟩
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ h := ⟨h₁ h, h₂ h⟩
  sup N₁ N₂ := ofBadd
    (Hyperop.hopSet (CanonicalFHypergroup.badd m) (N₁ : Set G) (N₂ : Set G))
    (Hyperop.mem_hopSet_iff.mpr ⟨CanonicalFHypergroup.zero m, N₁.zero_mem,
      CanonicalFHypergroup.zero m, N₂.zero_mem, by
        rw [CanonicalFHypergroup.zero_badd_eq]; rfl⟩)
    (badd_hopSet_subset N₁ N₂)
    (fun _ ha ↦ by
      rcases Hyperop.mem_hopSet_iff.mp ha with ⟨x, hx, y, hy, hxy⟩
      exact Hyperop.mem_hopSet_iff.mpr ⟨CanonicalFHypergroup.inv m x, N₁.inv_mem hx,
        CanonicalFHypergroup.inv m y, N₂.inv_mem hy, mem_badd_inv_iff.mp hxy⟩)
  le_sup_left N₁ N₂ x hx := Hyperop.mem_hopSet_iff.mpr ⟨x, hx, CanonicalFHypergroup.zero m,
    N₂.zero_mem, by rw [CanonicalFHypergroup.badd_zero_eq]; rfl⟩
  le_sup_right N₁ N₂ x hx := Hyperop.mem_hopSet_iff.mpr ⟨CanonicalFHypergroup.zero m, N₁.zero_mem,
    x, hx, by rw [CanonicalFHypergroup.zero_badd_eq]; rfl⟩
  sup_le _ _ M h₁ h₂ x hx := by
    change x ∈ Hyperop.hopSet (CanonicalFHypergroup.badd m) _ _ at hx
    rcases Hyperop.mem_hopSet_iff.mp hx with ⟨a, ha, b, hb, hab⟩
    exact M.badd_subset (h₁ ha) (h₂ hb) hab
  sInf 𝒮 := iInter₂ 𝒮 id
  isGLB_sInf _ := ⟨fun N hN _ hx ↦ Set.mem_iInter₂.mp hx N hN,
    fun _ hM _ hx ↦ Set.mem_iInter₂.mpr fun N hN ↦ hM hN hx⟩
  sSup 𝒮 := iInter₂ {M : FAddSubhypergroup m G | ∀ N ∈ 𝒮, N ≤ M} id
  isLUB_sSup _ := ⟨fun _ hN _ hx ↦ Set.mem_iInter₂.mpr fun _ hM ↦ hM _ hN hx,
    fun M hM _ hx ↦ Set.mem_iInter₂.mp hx M hM⟩

/-- Shared complete-lattice constructor lifting `FAddSubhypergroup` lattice operations via a
faithful carrier projection. -/
@[expose, instance_reducible] def mkCompleteLattice {α : Type*} [SetLike α G] [PartialOrder α]
    (toSub : α → FAddSubhypergroup m G) (hcoe : ∀ a : α, (toSub a : Set G) = a)
    (hle : ∀ {a b : α}, a ≤ b ↔ (a : Set G) ⊆ b)
    (top' : α) (htop : toSub top' = ⊤) (bot' : α) (hbot : toSub bot' = ⊥)
    (inf' : α → α → α) (hinf : ∀ a b, toSub (inf' a b) = toSub a ⊓ toSub b)
    (sup' : α → α → α) (hsup : ∀ a b, toSub (sup' a b) = toSub a ⊔ toSub b)
    (sInf' : Set α → α) (hsInf : ∀ 𝒮, toSub (sInf' 𝒮) = iInter₂ 𝒮 toSub)
    (sSup' : Set α → α)
    (hsSup : ∀ 𝒮, toSub (sSup' 𝒮) = iInter₂ {K : α | ∀ I ∈ 𝒮, I ≤ K} toSub) :
    CompleteLattice α where
  top := top'
  le_top a := hle.mpr fun x _ ↦
    hcoe top' ▸ htop ▸ (Set.mem_univ x : x ∈ ((⊤ : FAddSubhypergroup m G) : Set G))
  bot := bot'
  bot_le a := hle.mpr fun x hx ↦ by
    have h1 : x ∈ (toSub bot' : Set G) := (hcoe bot').symm ▸ hx
    rw [hbot] at h1
    exact hcoe a ▸ ((Set.mem_singleton_iff.mp h1) ▸ (toSub a).zero_mem)
  inf := inf'
  inf_le_left a b := hle.mpr fun x hx ↦ by
    have h1 : x ∈ (toSub (inf' a b) : Set G) := (hcoe _).symm ▸ hx
    rw [hinf] at h1; exact hcoe a ▸ h1.1
  inf_le_right a b := hle.mpr fun x hx ↦ by
    have h1 : x ∈ (toSub (inf' a b) : Set G) := (hcoe _).symm ▸ hx
    rw [hinf] at h1; exact hcoe b ▸ h1.2
  le_inf a b c h₁ h₂ := hle.mpr fun x hx ↦ by
    rw [← hcoe, hinf]; exact ⟨(hcoe b).symm ▸ hle.mp h₁ hx, (hcoe c).symm ▸ hle.mp h₂ hx⟩
  sup := sup'
  le_sup_left a b := hle.mpr fun x hx ↦ by
    rw [← hcoe, hsup]
    have h1 : x ∈ (toSub a : Set G) := (hcoe a).symm ▸ hx
    exact (le_sup_left : toSub a ≤ toSub a ⊔ toSub b) h1
  le_sup_right a b := hle.mpr fun x hx ↦ by
    rw [← hcoe, hsup]
    have h1 : x ∈ (toSub b : Set G) := (hcoe b).symm ▸ hx
    exact (le_sup_right : toSub b ≤ toSub a ⊔ toSub b) h1
  sup_le a b c h₁ h₂ := hle.mpr fun x hx ↦ by
    have h1 : x ∈ (toSub (sup' a b) : Set G) := (hcoe _).symm ▸ hx
    rw [hsup] at h1
    have h₁' : toSub a ≤ toSub c := fun y hy ↦ by
      have hy' : y ∈ (c : Set G) := hle.mp h₁ (hcoe a ▸ hy)
      exact SetLike.mem_coe.mp ((hcoe c).symm ▸ hy')
    have h₂' : toSub b ≤ toSub c := fun y hy ↦ by
      have hy' : y ∈ (c : Set G) := hle.mp h₂ (hcoe b ▸ hy)
      exact SetLike.mem_coe.mp ((hcoe c).symm ▸ hy')
    exact hcoe c ▸ (sup_le h₁' h₂' h1)
  sInf := sInf'
  isGLB_sInf 𝒮 := ⟨fun I hI ↦ hle.mpr fun x hx ↦ by
      have h1 : x ∈ (toSub (sInf' 𝒮) : Set G) := (hcoe _).symm ▸ hx; rw [hsInf] at h1
      exact hcoe I ▸ Set.mem_iInter₂.mp h1 I hI,
    fun K hK ↦ hle.mpr fun x hx ↦ by
      rw [← hcoe, hsInf]; exact Set.mem_iInter₂.mpr fun I hI ↦ (hcoe I).symm ▸ hle.mp (hK hI) hx⟩
  sSup := sSup'
  isLUB_sSup 𝒮 := ⟨fun I hI ↦ hle.mpr fun x hx ↦ by
      rw [← hcoe, hsSup]; exact Set.mem_iInter₂.mpr fun K hK ↦ (hcoe K).symm ▸ hle.mp (hK I hI) hx,
    fun K hK ↦ hle.mpr fun x hx ↦ by
      have h1 : x ∈ (toSub (sSup' 𝒮) : Set G) := (hcoe _).symm ▸ hx; rw [hsSup] at h1
      exact hcoe K ▸ Set.mem_iInter₂.mp h1 K hK⟩

@[simp] theorem coe_bot :
    ((⊥ : FAddSubhypergroup m G) : Set G) = {CanonicalFHypergroup.zero m} := rfl

@[simp, grind =] theorem mem_bot :
    x ∈ (⊥ : FAddSubhypergroup m G) ↔ x = CanonicalFHypergroup.zero m := Iff.rfl

@[simp] theorem coe_top : ((⊤ : FAddSubhypergroup m G) : Set G) = Set.univ := rfl

@[simp] theorem mem_top (x : G) : x ∈ (⊤ : FAddSubhypergroup m G) := trivial

@[simp] theorem coe_inf (S₁ S₂ : FAddSubhypergroup m G) :
    ((S₁ ⊓ S₂ : FAddSubhypergroup m G) : Set G) = (S₁ : Set G) ∩ S₂ := rfl

@[simp, grind =] theorem mem_inf : x ∈ S₁ ⊓ S₂ ↔ x ∈ S₁ ∧ x ∈ S₂ := Iff.rfl

@[simp] theorem coe_sInf (𝒮 : Set (FAddSubhypergroup m G)) :
    ((sInf 𝒮 : FAddSubhypergroup m G) : Set G) = ⋂ S ∈ 𝒮, (S : Set G) := rfl

@[simp] theorem coe_iInf {ι : Sort*} (S : ι → FAddSubhypergroup m G) :
    ((⨅ i, S i : FAddSubhypergroup m G) : Set G) = ⋂ i, (S i : Set G) := by ext y; simp [iInf]

@[simp, grind =] theorem mem_iInf {ι : Sort*} {S : ι → FAddSubhypergroup m G} :
    x ∈ ⨅ i, S i ↔ ∀ i, x ∈ S i := by
  rw [← SetLike.mem_coe, coe_iInf, Set.mem_iInter]; rfl

/-- Membership in the binary join `S₁ ⊔ S₂` is given by binary hyperaddition `badd`. -/
theorem mem_sup_iff :
    x ∈ S₁ ⊔ S₂ ↔ ∃ a ∈ S₁, ∃ b ∈ S₂, x ∈ CanonicalFHypergroup.badd m a b :=
  Hyperop.mem_hopSet_iff

end Basic

end FAddSubhypergroup

end FAddSubhypergroupDefs

section FSubhyperringDefs

/-- A Krasner $F$-subhyperring of a Krasner $F^{(m,n)}$-hyperring `R`: an additive
$F^m$-subhypergroup that is also support-closed under the $n$-ary fuzzy product `fhop`. -/
@[ext] structure FSubhyperring (m n : ℕ) (R : Type*) [KrasnerFHyperring m n R]
    extends FAddSubhypergroup m R where
  /-- Support-closure under `n`-ary fuzzy hypermultiplication `fhop`. -/
  fhop_subset' : ∀ x : Fin n → R,
    (∀ i, x i ∈ carrier) → supp (FSemihypergroup.fhop x) ⊆ carrier

namespace FSubhyperring

section Basic
variable {m n : ℕ} {R : Type*} [KrasnerFHyperring m n R] {S : FSubhyperring m n R} {x a : R}

/-- `SetLike` coercion from `FSubhyperring m n R` to `Set R`. -/
instance instSetLike : SetLike (FSubhyperring m n R) R where
  coe S := S.carrier
  coe_injective S₁ S₂ h := by cases S₁; cases S₂; congr; exact SetLike.coe_injective h

/-- Partial order on `FSubhyperring m n R` by subset inclusion. -/
instance instPartialOrder : PartialOrder (FSubhyperring m n R) :=
  PartialOrder.ofSetLike _

@[simp, grind =] theorem mem_toFAddSubhypergroup : x ∈ S.toFAddSubhypergroup ↔ x ∈ S := Iff.rfl

@[simp] theorem zero_mem (S : FSubhyperring m n R) :
    CanonicalFHypergroup.zero m ∈ S := S.toFAddSubhypergroup.zero_mem

/-- Closure of a Krasner $F$-subhyperring under additive inversion. -/
theorem inv_mem (S : FSubhyperring m n R) (ha : a ∈ S) :
    CanonicalFHypergroup.inv m a ∈ S := S.toFAddSubhypergroup.inv_mem ha

@[simp, grind =] theorem inv_mem_iff : CanonicalFHypergroup.inv m a ∈ S ↔ a ∈ S :=
  S.toFAddSubhypergroup.inv_mem_iff

/-- Closure under `m`-ary hyperaddition supports. -/
@[simp] theorem hadd_subset (S : FSubhyperring m n R) {a : Fin m → R} (ha : ∀ i, a i ∈ S) :
    supp (CanonicalFHypergroup.hadd a) ⊆ (S : Set R) := S.toFAddSubhypergroup.hadd_subset ha

/-- Closure under `n`-ary hypermultiplication supports. -/
theorem fhop_subset (S : FSubhyperring m n R) {x : Fin n → R} (hx : ∀ i, x i ∈ S) :
    supp (FSemihypergroup.fhop x) ⊆ (S : Set R) := S.fhop_subset' x hx

/-- Closure under the single-valued `n`-ary product `FSemigroup.mulVal`. -/
@[simp] theorem mulVal_mem (S : FSubhyperring m n R) {x : Fin n → R} (hx : ∀ i, x i ∈ S) :
    FSemigroup.mulVal x ∈ S :=
  S.fhop_subset hx (FSemigroup.mulVal_mem_supp x)

end Basic

section InheritedInstance

private noncomputable def extendSub {R : Type*} (p : R → Prop)
    (μ : LFuzzySet unitInterval (Subtype p)) : LFuzzySet unitInterval R :=
  ⟨by classical exact fun r ↦ if hr : p r then μ.memGrade ⟨r, hr⟩ else 0⟩

private lemma mem_supp_extendSub {R : Type*} {p : R → Prop}
    {μ : LFuzzySet unitInterval (Subtype p)} {r : R} :
    r ∈ supp (extendSub p μ) ↔ ∃ hr : p r, (⟨r, hr⟩ : Subtype p) ∈ supp μ := by
  simp only [mem_supp_iff, extendSub]
  split_ifs with hr
  · exact ⟨fun h ↦ ⟨hr, h⟩, fun ⟨_, h⟩ ↦ h⟩
  · simp [hr]

private lemma extendSub_restrict_of_subset {R : Type*} {p : R → Prop}
    {η : LFuzzySet unitInterval R} (hsub : supp η ⊆ {r | p r}) :
    extendSub p ⟨fun z : Subtype p ↦ η.memGrade z.1⟩ = η := by
  refine LFuzzySet.ext (funext fun r ↦ ?_)
  dsimp only [extendSub]
  split_ifs with hr
  · rfl
  · have h0 : η.memGrade r = 0 := by
      by_contra hne; exact hr (hsub (mem_supp_iff.mpr hne))
    exact h0.symm

private lemma extendSub_crisp_singleton {R : Type*} (p : R → Prop) (z : Subtype p) :
    extendSub p (crisp {z}) = crisp {z.1} := by
  refine LFuzzySet.ext (funext fun r ↦ ?_)
  dsimp only [extendSub]
  by_cases hr : p r
  · by_cases hrz : r = z.1
    · subst hrz; simp [hr, crisp_apply]
    · have hne : (⟨r, hr⟩ : Subtype p) ≠ z := fun h ↦ hrz (congrArg Subtype.val h)
      simp [hr, crisp_apply, hrz, hne]
  · have hrz : r ≠ z.1 := fun h ↦ hr (h ▸ z.2)
    simp [hr, crisp_apply, hrz]

private lemma eval_restrict {k : ℕ} {R : Type*} (p : R → Prop)
    (op : (Fin k → R) → LFuzzySet unitInterval R)
    (μ : Fin k → LFuzzySet unitInterval (Subtype p)) :
    eval (fun a : Fin k → Subtype p ↦ (⟨fun z : Subtype p ↦
        (op (Subtype.val ∘ a)).memGrade z.1⟩ : LFuzzySet unitInterval (Subtype p))) μ =
      ⟨fun z : Subtype p ↦ (eval op (fun i ↦ extendSub p (μ i))).memGrade z.1⟩ := by
  refine LFuzzySet.ext (funext fun z ↦ ?_)
  change (eval (fun a : Fin k → Subtype p ↦ (⟨fun z : Subtype p ↦
      (op (Subtype.val ∘ a)).memGrade z.1⟩ : LFuzzySet unitInterval (Subtype p))) μ).memGrade z =
    (eval op (fun i ↦ extendSub p (μ i))).memGrade z.1
  rw [eval_def, eval_def]
  simp_rw [LFuzzySet.iSup_apply]
  refine le_antisymm (iSup₂_le fun a ha ↦ ?_) (iSup₂_le fun b hb ↦ ?_)
  · exact le_iSup₂_of_le (Subtype.val ∘ a) (fun i ↦ mem_supp_extendSub.mpr ⟨(a i).2, ha i⟩) le_rfl
  · have hbS : ∀ i, p (b i) := fun i ↦ (mem_supp_extendSub.mp (hb i)).1
    exact le_iSup₂_of_le (fun i ↦ ⟨b i, hbS i⟩)
      (fun i ↦ (mem_supp_extendSub.mp (hb i)).2) le_rfl

private lemma assocTerm_restrict {k : ℕ} {R : Type*} (p : R → Prop)
    (op : (Fin k → R) → LFuzzySet unitInterval R)
    (hop : ∀ b : Fin k → Subtype p, supp (op (Subtype.val ∘ b)) ⊆ {r | p r})
    (i : Fin k) (a : Fin (2 * k - 1) → Subtype p) :
    assocTerm (fun b : Fin k → Subtype p ↦ (⟨fun z : Subtype p ↦
        (op (Subtype.val ∘ b)).memGrade z.1⟩ : LFuzzySet unitInterval (Subtype p))) i a =
      ⟨fun z : Subtype p ↦ (assocTerm op i (Subtype.val ∘ a)).memGrade z.1⟩ := by
  rw [assocTerm_def, assocTerm_def, eval_restrict p op]
  refine congrArg (fun ν ↦ (⟨fun z : Subtype p ↦ (eval op ν).memGrade z.1⟩ :
      LFuzzySet unitInterval (Subtype p))) (funext fun r ↦ ?_)
  by_cases hr1 : r < i
  · simp only [hr1, ↓reduceIte]; exact extendSub_crisp_singleton p _
  · by_cases hr2 : r = i
    · subst hr2
      simp only [lt_irrefl, ↓reduceIte]
      have hslice : innerSlice r (Subtype.val ∘ a) = Subtype.val ∘ innerSlice r a := by ext s; rfl
      rw [hslice]
      exact extendSub_restrict_of_subset (hop (innerSlice r a))
    · simp only [hr1, hr2, ↓reduceIte]; exact extendSub_crisp_singleton p _

/-- Subtype restriction of a support-closed operation preserves non-nullness. -/
lemma restrict_ne_bot {R : Type*} {p : R → Prop} {η : LFuzzySet unitInterval R}
    (hsub : supp η ⊆ {r | p r}) (hne : η ≠ ⊥) :
    (⟨fun z : Subtype p ↦ η.memGrade z.1⟩ : LFuzzySet unitInterval (Subtype p)) ≠ ⊥ := by
  obtain ⟨r, hr⟩ := supp_nonempty hne
  exact supp_nonempty_iff.mp ⟨⟨r, hsub hr⟩, hr⟩

/-- Subtype associativity of restricted `hadd` on an `FSubhyperring`. -/
lemma restrict_hadd_assoc {m n : ℕ} {R : Type*} [KrasnerFHyperring m n R]
    (S : FSubhyperring m n R) (i j : Fin m) (a : Fin (2 * m - 1) → S) :
    assocTerm (fun b : Fin m → S ↦ (⟨fun z : S ↦
        (CanonicalFHypergroup.hadd (Subtype.val ∘ b)).memGrade z.1⟩ : LFuzzySet unitInterval S))
      i a =
    assocTerm (fun b : Fin m → S ↦ (⟨fun z : S ↦
        (CanonicalFHypergroup.hadd (Subtype.val ∘ b)).memGrade z.1⟩ : LFuzzySet unitInterval S))
      j a := by
  rw [assocTerm_restrict (· ∈ S) CanonicalFHypergroup.hadd
      (fun b ↦ S.hadd_subset fun k ↦ (b k).2),
    assocTerm_restrict (· ∈ S) CanonicalFHypergroup.hadd
      (fun b ↦ S.hadd_subset fun k ↦ (b k).2),
    CanonicalFHypergroup.hadd_assoc i j (Subtype.val ∘ a)]

/-- Subtype associativity of restricted `fhop` on an `FSubhyperring`. -/
lemma restrict_fhop_assoc {m n : ℕ} {R : Type*} [KrasnerFHyperring m n R]
    (S : FSubhyperring m n R) (i j : Fin n) (a : Fin (2 * n - 1) → S) :
    assocTerm (fun b : Fin n → S ↦ (⟨fun z : S ↦
        (FSemihypergroup.fhop (Subtype.val ∘ b)).memGrade z.1⟩ : LFuzzySet unitInterval S))
      i a =
    assocTerm (fun b : Fin n → S ↦ (⟨fun z : S ↦
        (FSemihypergroup.fhop (Subtype.val ∘ b)).memGrade z.1⟩ : LFuzzySet unitInterval S))
      j a := by
  rw [assocTerm_restrict (· ∈ S) FSemihypergroup.fhop
      (fun b ↦ S.fhop_subset fun k ↦ (b k).2),
    assocTerm_restrict (· ∈ S) FSemihypergroup.fhop
      (fun b ↦ S.fhop_subset fun k ↦ (b k).2),
    FSemihypergroup.fhop_assoc i j (Subtype.val ∘ a)]

/-- Subtype distributivity of restricted `fhop` over restricted `hadd` on an `FSubhyperring`. -/
lemma restrict_hmul_hadd {m n : ℕ} {R : Type*} [KrasnerFHyperring m n R]
    (S : FSubhyperring m n R) (i : Fin n) (x : Fin n → S) (a : Fin m → S) :
    eval (fun b : Fin n → S ↦ (⟨fun z : S ↦
        (FSemihypergroup.fhop (Subtype.val ∘ b)).memGrade z.1⟩ : LFuzzySet unitInterval S))
      (Function.update (fun j ↦ crisp {x j}) i ⟨fun z : S ↦
        (CanonicalFHypergroup.hadd (Subtype.val ∘ a)).memGrade z.1⟩) =
    eval (fun b : Fin m → S ↦ (⟨fun z : S ↦
        (CanonicalFHypergroup.hadd (Subtype.val ∘ b)).memGrade z.1⟩ : LFuzzySet unitInterval S))
      (fun k : Fin m ↦ ⟨fun z : S ↦
        (FSemihypergroup.fhop (Subtype.val ∘ Function.update x i (a k))).memGrade z.1⟩) := by
  rw [eval_restrict (· ∈ S) FSemihypergroup.fhop,
    eval_restrict (· ∈ S) CanonicalFHypergroup.hadd]
  have hL : (fun j ↦ extendSub (· ∈ S)
      (Function.update (fun j ↦ crisp {x j}) i
        (⟨fun z : S ↦ (CanonicalFHypergroup.hadd (Subtype.val ∘ a)).memGrade z.1⟩ :
          LFuzzySet unitInterval S) j)) =
      Function.update (fun j ↦ crisp {(Subtype.val ∘ x) j}) i
        (CanonicalFHypergroup.hadd (Subtype.val ∘ a)) := by
    refine funext fun j ↦ ?_
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, Function.update_self]
      exact extendSub_restrict_of_subset (S.hadd_subset fun k ↦ (a k).2)
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]
      exact extendSub_crisp_singleton (· ∈ S) (x j)
  have hR : (fun k ↦ extendSub (· ∈ S)
      (⟨fun z : S ↦ (FSemihypergroup.fhop
        (Subtype.val ∘ Function.update x i (a k))).memGrade z.1⟩ :
          LFuzzySet unitInterval S)) =
      (fun k ↦ FSemihypergroup.fhop (Function.update (Subtype.val ∘ x) i (a k).1)) := by
    refine funext fun k ↦ ?_
    have hvec : Subtype.val ∘ Function.update x i (a k) =
        Function.update (Subtype.val ∘ x) i (a k).1 := by
      ext j; by_cases hj : j = i <;> simp [hj]
    rw [hvec]
    exact extendSub_restrict_of_subset (S.fhop_subset fun j ↦ by
      by_cases hj : j = i
      · subst hj; rw [Function.update_self]; exact (a k).2
      · simp [Function.update_of_ne hj, (x j).2])
  rw [hL, hR, KrasnerFHyperring.hmul_hadd i (Subtype.val ∘ x) (Subtype.val ∘ a)]
  rfl

/-- Every Krasner $F$-subhyperring `S : FSubhyperring m n R` inherits a `KrasnerFHyperring`
structure on its subtype `↥S`. -/
instance instKrasnerFHyperring {m n : ℕ} {R : Type*} [KrasnerFHyperring m n R]
    (S : FSubhyperring m n R) : KrasnerFHyperring m n S where
  hadd a := ⟨fun z ↦ (CanonicalFHypergroup.hadd (Subtype.val ∘ a)).memGrade z.1⟩
  hadd_ne_bot a := restrict_ne_bot (S.hadd_subset fun i ↦ (a i).2)
    (CanonicalFHypergroup.hadd_ne_bot _)
  two_le_add := CanonicalFHypergroup.two_le_add (m := m) R
  hadd_assoc := restrict_hadd_assoc S
  hadd_comm a σ := LFuzzySet.ext (funext fun z ↦
    congrArg (fun μ ↦ μ.memGrade z.1) (CanonicalFHypergroup.hadd_comm (Subtype.val ∘ a) σ))
  zero := ⟨CanonicalFHypergroup.zero m, S.zero_mem⟩
  inv a := ⟨CanonicalFHypergroup.inv m a.1, S.inv_mem a.2⟩
  supp_hadd_zero a := by
    ext z
    have hm : 2 ≤ m := CanonicalFHypergroup.two_le_add (m := m) R
    let i₀ : Fin m := ⟨0, by omega⟩
    change (Subtype.val z) ∈ supp (CanonicalFHypergroup.hadd _) ↔ z ∈ {a}
    have hvec : Subtype.val ∘ singleVec i₀ a ⟨CanonicalFHypergroup.zero m, S.zero_mem⟩ =
        singleVec i₀ a.1 (CanonicalFHypergroup.zero m) := by
      ext k; by_cases hk : k = i₀ <;> simp [hk, singleVec_def]
    rw [hvec, CanonicalFHypergroup.supp_hadd_zero, Set.mem_singleton_iff,
      Set.mem_singleton_iff, Subtype.ext_iff]
  zero_mem_hadd_inv a := by
    change CanonicalFHypergroup.zero m ∈ supp (CanonicalFHypergroup.hadd
      (Subtype.val ∘ pairVec (m := m) a ⟨CanonicalFHypergroup.inv m a.1, S.inv_mem a.2⟩
        ⟨CanonicalFHypergroup.zero m, S.zero_mem⟩))
    have hvec : Subtype.val ∘ pairVec (m := m) a ⟨CanonicalFHypergroup.inv m a.1, S.inv_mem a.2⟩
        ⟨CanonicalFHypergroup.zero m, S.zero_mem⟩ =
        pairVec a.1 (CanonicalFHypergroup.inv m a.1) (CanonicalFHypergroup.zero m) := by
      ext k; simp only [Function.comp_apply, pairVec_def]; split_ifs <;> rfl
    rw [hvec]
    exact CanonicalFHypergroup.zero_mem_hadd_inv a.1
  hadd_rev a y i hy := by
    have hy' : y.1 ∈ supp (CanonicalFHypergroup.hadd (Subtype.val ∘ a)) := hy
    have hrev := CanonicalFHypergroup.hadd_rev (Subtype.val ∘ a) y.1 i hy'
    have hvec : Subtype.val ∘ Function.update
        (fun j ↦ (⟨CanonicalFHypergroup.inv m (a j).1, S.inv_mem (a j).2⟩ : S)) i y =
        Function.update (fun j ↦ CanonicalFHypergroup.inv m (a j).1) i y.1 := by
      ext j; by_cases hj : j = i <;> simp [hj]
    change (a i).1 ∈ supp (CanonicalFHypergroup.hadd _)
    rwa [hvec]
  fhop x := ⟨fun z ↦ (FSemihypergroup.fhop (Subtype.val ∘ x)).memGrade z.1⟩
  fhop_ne_bot x := restrict_ne_bot (S.fhop_subset fun i ↦ (x i).2)
    (FSemihypergroup.fhop_ne_bot _)
  one_le := FSemihypergroup.one_le (n := n) (G := R)
  fhop_assoc := restrict_fhop_assoc S
  fhop_singleValued x z₁ hz₁ z₂ hz₂ := Subtype.ext
    (FSemigroup.fhop_singleValued (Subtype.val ∘ x) hz₁ hz₂)
  two_le_mul := KrasnerFHyperring.two_le_mul (m := m) (n := n) (R := R)
  hmul_hadd := restrict_hmul_hadd S
  zero_hmul x i hi := by
    ext z
    change z.1 ∈ supp (FSemihypergroup.fhop (Subtype.val ∘ x)) ↔
      z = ⟨CanonicalFHypergroup.zero m, S.zero_mem⟩
    rw [KrasnerFHyperring.zero_hmul (Subtype.val ∘ x) i (congrArg Subtype.val hi),
      Set.mem_singleton_iff, Subtype.ext_iff]

/-- Over a `CommKrasnerFHyperring`, every `FSubhyperring` inherits `CommKrasnerFHyperring`. -/
instance instCommKrasnerFHyperring {m n : ℕ} {R : Type*} [CommKrasnerFHyperring m n R]
    (S : FSubhyperring m n R) : CommKrasnerFHyperring m n S where
  __ := instKrasnerFHyperring S
  hmul_comm x σ := LFuzzySet.ext (funext fun z ↦
    congrArg (fun μ ↦ μ.memGrade z.1)
      (@CommKrasnerFHyperring.hmul_comm m n R _ (Subtype.val ∘ x) σ))

end InheritedInstance

end FSubhyperring

end FSubhyperringDefs

section FHyperidealDefs

/-- An $F$-hyperideal of a Krasner $F^{(m,n)}$-hyperring `(R, f, g, zero, inv)`:
an additive $F^m$-subhypergroup absorbing `n`-ary multiplication in every slot:
`x i ∈ carrier → supp (fhop x) ⊆ carrier`. -/
@[ext] structure FHyperideal (m n : ℕ) (R : Type*) [KrasnerFHyperring m n R]
    extends FAddSubhypergroup m R where
  /-- Bilateral $n$-ary multiplicative absorption across all slots `i : Fin n`. -/
  fhop_mem_subset' : ∀ (x : Fin n → R) (i : Fin n),
    x i ∈ carrier → supp (FSemihypergroup.fhop x) ⊆ carrier

namespace FHyperideal

section Basic
variable {m n : ℕ} {R : Type*} [KrasnerFHyperring m n R]
variable {I J I₁ I₂ : FHyperideal m n R} {x a : R}

/-- `SetLike` coercion from `FHyperideal m n R` to `Set R`. -/
instance instSetLike : SetLike (FHyperideal m n R) R where
  coe I := I.carrier
  coe_injective I₁ I₂ h := by cases I₁; cases I₂; congr; exact SetLike.coe_injective h

/-- Partial order on `FHyperideal m n R` by subset inclusion. -/
instance instPartialOrder : PartialOrder (FHyperideal m n R) :=
  PartialOrder.ofSetLike _

/-- Forgetful conversion from an $F$-hyperideal to a Krasner $F$-subhyperring. -/
@[expose] def toFSubhyperring (I : FHyperideal m n R) : FSubhyperring m n R where
  toFAddSubhypergroup := I.toFAddSubhypergroup
  fhop_subset' x hx :=
    I.fhop_mem_subset' x ⟨0, by
      have := KrasnerFHyperring.two_le_mul (m := m) (n := n) (R := R); omega⟩ (hx _)

@[simp, grind =] theorem mem_toFAddSubhypergroup : x ∈ I.toFAddSubhypergroup ↔ x ∈ I := Iff.rfl

@[simp, grind =] theorem mem_toFSubhyperring : x ∈ I.toFSubhyperring ↔ x ∈ I := Iff.rfl

@[simp] theorem zero_mem (I : FHyperideal m n R) :
    CanonicalFHypergroup.zero m ∈ I := I.toFAddSubhypergroup.zero_mem

/-- Closure of an $F$-hyperideal under additive inversion. -/
theorem inv_mem (I : FHyperideal m n R) (ha : a ∈ I) :
    CanonicalFHypergroup.inv m a ∈ I := I.toFAddSubhypergroup.inv_mem ha

@[simp, grind =] theorem inv_mem_iff : CanonicalFHypergroup.inv m a ∈ I ↔ a ∈ I :=
  I.toFAddSubhypergroup.inv_mem_iff

/-- Closure under `m`-ary hyperaddition supports. -/
@[simp] theorem hadd_subset (I : FHyperideal m n R) {a : Fin m → R} (ha : ∀ i, a i ∈ I) :
    supp (CanonicalFHypergroup.hadd a) ⊆ (I : Set R) := I.toFAddSubhypergroup.hadd_subset ha

/-- Closure under binary hyperaddition `badd`. -/
@[simp] theorem badd_subset (I : FHyperideal m n R) {b : R} (ha : a ∈ I) (hb : b ∈ I) :
    CanonicalFHypergroup.badd m a b ⊆ (I : Set R) := I.toFAddSubhypergroup.badd_subset ha hb

/-- Bilateral absorption for `supp (fhop x)` when any slot `x i ∈ I`. -/
theorem supp_fhop_subset_of_mem (I : FHyperideal m n R) {x : Fin n → R} (i : Fin n)
    (hi : x i ∈ I) : supp (FSemihypergroup.fhop x) ⊆ (I : Set R) :=
  I.fhop_mem_subset' x i hi

/-- Bilateral absorption for `FSemigroup.mulVal x` when any slot `x i ∈ I`. -/
theorem mulVal_mem (I : FHyperideal m n R) {x : Fin n → R} (i : Fin n) (hi : x i ∈ I) :
    FSemigroup.mulVal x ∈ I :=
  I.supp_fhop_subset_of_mem i hi (FSemigroup.mulVal_mem_supp x)

/-- Set-level absorption `supp (fhop (a₁^{i-1}, I, a_{i+1}^n)) ⊆ I`. -/
theorem supp_eval_mem_subset (I : FHyperideal m n R) (i : Fin n) (x : Fin n → R) :
    supp (eval (FSemihypergroup.fhop (n := n))
      (Function.update (fun j ↦ crisp {x j}) i (crisp (I : Set R)))) ⊆ (I : Set R) := by
  intro z hz
  rw [mem_supp_eval_iff] at hz
  rcases hz with ⟨c, hc, hzc⟩
  have hci : c i ∈ I := by
    have := hc i
    simpa [Function.update_self] using this
  exact I.supp_fhop_subset_of_mem i hci hzc

/-- Construct an `FHyperideal m n R` from binary addition closure, inversion closure, and
slotwise `mulVal` absorption. -/
@[expose] def ofBadd (S : Set R) (h0 : CanonicalFHypergroup.zero m ∈ S)
    (hbadd : ∀ ⦃a b : R⦄, a ∈ S → b ∈ S → CanonicalFHypergroup.badd m a b ⊆ S)
    (hinv : ∀ ⦃a : R⦄, a ∈ S → CanonicalFHypergroup.inv m a ∈ S)
    (hmul : ∀ (x : Fin n → R) (i : Fin n), x i ∈ S → FSemigroup.mulVal x ∈ S) :
    FHyperideal m n R where
  toFAddSubhypergroup := FAddSubhypergroup.ofBadd S h0 hbadd hinv
  fhop_mem_subset' x i hi z hz := by
    rw [FSemigroup.mem_supp_fhop_iff] at hz
    have hi' : x i ∈ S := hi
    exact hz ▸ hmul x i hi'

@[simp, grind =] theorem mem_ofBadd {S : Set R} {h0 hbadd hinv hmul} :
    x ∈ ofBadd (m := m) (n := n) S h0 hbadd hinv hmul ↔ x ∈ S := Iff.rfl

/-- Absorption of `fhop` supports on the join `I₁.toFAddSubhypergroup ⊔ I₂.toFAddSubhypergroup`
of two $F$-hyperideals. -/
lemma sup_fhop_mem_subset (I₁ I₂ : FHyperideal m n R) :
    ∀ (y : Fin n → R) (i : Fin n),
      y i ∈ (I₁.toFAddSubhypergroup ⊔ I₂.toFAddSubhypergroup).carrier →
      supp (FSemihypergroup.fhop y) ⊆
        (I₁.toFAddSubhypergroup ⊔ I₂.toFAddSubhypergroup).carrier := by
  intro y i hyi z hz
  rw [FSemigroup.mem_supp_fhop_iff] at hz
  subst hz
  have hyi' : y i ∈ I₁.toFAddSubhypergroup ⊔ I₂.toFAddSubhypergroup := hyi
  rcases FAddSubhypergroup.mem_sup_iff.mp hyi' with ⟨a, ha, b, hb, hyab⟩
  rw [CanonicalFHypergroup.badd_def] at hyab
  have hmem_lhs : FSemigroup.mulVal y ∈ supp (eval (FSemihypergroup.fhop (n := n))
      (Function.update (fun j ↦ crisp {y j}) i
        (CanonicalFHypergroup.hadd (pairVec (m := m) a b (CanonicalFHypergroup.zero m))))) := by
    rw [mem_supp_eval_iff]
    refine ⟨y, fun j ↦ ?_, FSemigroup.mulVal_mem_supp y⟩
    by_cases hj : j = i
    · subst hj; simpa using hyab
    · simp [Function.update_of_ne hj]
  rw [KrasnerFHyperring.supp_hmul_hadd_singleton] at hmem_lhs
  have hm : 2 ≤ m := CanonicalFHypergroup.two_le_add (m := m) R
  have hvec : (fun k : Fin m ↦ FSemigroup.mulVal
      (Function.update y i (pairVec (m := m) a b (CanonicalFHypergroup.zero m) k))) =
      pairVec (m := m)
        (FSemigroup.mulVal (Function.update y i a))
        (FSemigroup.mulVal (Function.update y i b))
        (CanonicalFHypergroup.zero m) := by
    ext k
    by_cases hk0 : k.val = 0
    · have hk : k = ⟨0, by omega⟩ := Fin.ext hk0
      simp [hk, pairVec_def]
    · by_cases hk1 : k.val = 1
      · have hk : k = ⟨1, hm⟩ := Fin.ext hk1
        simp [hk]
      · have hge : 2 ≤ k.val := by omega
        rw [pairVec_of_two_le hge, KrasnerFHyperring.mulVal_update_zero, pairVec_of_two_le hge]
  rw [hvec, ← CanonicalFHypergroup.badd_def] at hmem_lhs
  exact FAddSubhypergroup.mem_sup_iff.mpr
    ⟨FSemigroup.mulVal (Function.update y i a),
      I₁.mulVal_mem i (by simpa using mem_toFAddSubhypergroup.mp ha),
      FSemigroup.mulVal (Function.update y i b),
      I₂.mulVal_mem i (by simpa using mem_toFAddSubhypergroup.mp hb), hmem_lhs⟩

/-- Complete lattice structure on `FHyperideal m n R`. -/
instance instCompleteLattice : CompleteLattice (FHyperideal m n R) :=
  FAddSubhypergroup.mkCompleteLattice FHyperideal.toFAddSubhypergroup (fun _ ↦ rfl) Iff.rfl
    ⟨⊤, fun _ _ _ _ _ ↦ trivial⟩ rfl
    ⟨⊥, fun x i hi z hz ↦ by
      have hi' : x i = CanonicalFHypergroup.zero m := hi
      rw [KrasnerFHyperring.zero_hmul x i hi'] at hz
      exact hz⟩ rfl
    (fun I₁ I₂ ↦ ⟨I₁.toFAddSubhypergroup ⊓ I₂.toFAddSubhypergroup, fun y i hyi z hz ↦
      ⟨I₁.supp_fhop_subset_of_mem i hyi.1 hz, I₂.supp_fhop_subset_of_mem i hyi.2 hz⟩⟩)
    (fun _ _ ↦ rfl)
    (fun I₁ I₂ ↦ ⟨I₁.toFAddSubhypergroup ⊔ I₂.toFAddSubhypergroup, sup_fhop_mem_subset I₁ I₂⟩)
    (fun _ _ ↦ rfl)
    (fun 𝒮 ↦ ⟨FAddSubhypergroup.iInter₂ 𝒮 FHyperideal.toFAddSubhypergroup,
      fun y i hyi z hz ↦ Set.mem_iInter₂.mpr fun K hK ↦
        (K : FHyperideal m n R).supp_fhop_subset_of_mem i (Set.mem_iInter₂.mp hyi K hK) hz⟩)
    (fun _ ↦ rfl)
    (fun 𝒮 ↦ ⟨FAddSubhypergroup.iInter₂ {K : FHyperideal m n R | ∀ I ∈ 𝒮, I ≤ K}
        FHyperideal.toFAddSubhypergroup,
      fun y i hyi z hz ↦ Set.mem_iInter₂.mpr fun K hK ↦
        (K : FHyperideal m n R).supp_fhop_subset_of_mem i (Set.mem_iInter₂.mp hyi K hK) hz⟩)
    (fun _ ↦ rfl)

@[simp] theorem coe_bot :
    ((⊥ : FHyperideal m n R) : Set R) = {CanonicalFHypergroup.zero m} := rfl

@[simp, grind =] theorem mem_bot :
    x ∈ (⊥ : FHyperideal m n R) ↔ x = CanonicalFHypergroup.zero m := Iff.rfl

@[simp] theorem coe_top : ((⊤ : FHyperideal m n R) : Set R) = Set.univ := rfl

@[simp] theorem mem_top (x : R) : x ∈ (⊤ : FHyperideal m n R) := trivial

@[simp] theorem coe_inf (I₁ I₂ : FHyperideal m n R) :
    ((I₁ ⊓ I₂ : FHyperideal m n R) : Set R) = (I₁ : Set R) ∩ I₂ := rfl

@[simp, grind =] theorem mem_inf : x ∈ I₁ ⊓ I₂ ↔ x ∈ I₁ ∧ x ∈ I₂ := Iff.rfl

@[simp] theorem coe_sInf (𝒮 : Set (FHyperideal m n R)) :
    ((sInf 𝒮 : FHyperideal m n R) : Set R) = ⋂ I ∈ 𝒮, (I : Set R) := rfl

@[simp] theorem coe_iInf {ι : Sort*} (I : ι → FHyperideal m n R) :
    ((⨅ i, I i : FHyperideal m n R) : Set R) = ⋂ i, (I i : Set R) := by ext y; simp [iInf]

@[simp, grind =] theorem mem_iInf {ι : Sort*} {I : ι → FHyperideal m n R} :
    x ∈ ⨅ i, I i ↔ ∀ i, x ∈ I i := by
  rw [← SetLike.mem_coe, coe_iInf, Set.mem_iInter]; rfl

/-- Membership in the binary join `I ⊔ J` of $F$-hyperideals is given by `badd`. -/
theorem mem_sup_iff :
    x ∈ I ⊔ J ↔ ∃ a ∈ I, ∃ b ∈ J, x ∈ CanonicalFHypergroup.badd m a b :=
  Hyperop.mem_hopSet_iff

/-- Directed union of a nonempty chain of $F$-hyperideals. -/
@[expose] def chainUnion {α : Type*} (c : Set α) (f : α → FHyperideal m n R)
    (hchain : ∀ ⦃i⦄, i ∈ c → ∀ ⦃j⦄, j ∈ c → f i ≤ f j ∨ f j ≤ f i) {i₀ : α} (hi₀ : i₀ ∈ c) :
    FHyperideal m n R where
  toFAddSubhypergroup := FAddSubhypergroup.chainUnion c
    (fun i ↦ (f i).toFAddSubhypergroup) (fun _ hi _ hj ↦ hchain hi hj) hi₀
  fhop_mem_subset' y i hyi z hz := by
    have hyi' : y i ∈ ⋃ k ∈ c, ((f k).toFAddSubhypergroup : Set R) := hyi
    rcases Set.mem_iUnion₂.mp hyi' with ⟨k, hk, hyk⟩
    change z ∈ ⋃ k ∈ c, ((f k).toFAddSubhypergroup : Set R)
    exact Set.mem_iUnion₂.mpr ⟨k, hk, (f k).supp_fhop_subset_of_mem i hyk hz⟩

@[simp, grind =] theorem mem_chainUnion {α : Type*} {c : Set α} {f : α → FHyperideal m n R}
    {hchain : ∀ ⦃i⦄, i ∈ c → ∀ ⦃j⦄, j ∈ c → f i ≤ f j ∨ f j ≤ f i} {i₀ : α} {hi₀ : i₀ ∈ c}
    {x : R} : x ∈ chainUnion c f hchain hi₀ ↔ ∃ i ∈ c, x ∈ f i := by
  change x ∈ ⋃ i ∈ c, ((f i).toFAddSubhypergroup : Set R) ↔ ∃ i ∈ c, x ∈ f i
  simp only [Set.mem_iUnion₂, SetLike.mem_coe, mem_toFAddSubhypergroup, exists_prop]

/-- Over a Krasner $F^{(m,n)}$-hyperring with scalar $F$-identity `e'`, `I = ⊤` if and only if
`e' ∈ I`. -/
theorem eq_top_iff_scalarFId_mem {e' : R} (he' : IsScalarFId m n R e') (I : FHyperideal m n R) :
    I = ⊤ ↔ e' ∈ I := by
  refine ⟨fun h ↦ h ▸ mem_top e', fun he'I ↦ SetLike.ext fun a ↦ ⟨fun _ ↦ mem_top a, fun _ ↦ ?_⟩⟩
  have hn : 2 ≤ n := KrasnerFHyperring.two_le_mul (m := m) (n := n) (R := R)
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, hn⟩
  have hne : i₁ ≠ i₀ := Fin.ne_of_val_ne (by simp [i₀, i₁])
  have h1 : singleVec i₀ a e' i₁ = e' := singleVec_of_ne hne a e'
  have hmul : FSemigroup.mulVal (singleVec i₀ a e') = a := he'.mulVal_singleVec_zero a
  exact hmul ▸ I.mulVal_mem i₁ (h1.symm ▸ he'I)

/-- The $F$-hyperideal generated by a subset `X ⊆ R`. -/
@[expose] def span (X : Set R) : FHyperideal m n R := sInf {I : FHyperideal m n R | X ⊆ I}

/-- Definitional unfolding of `FuzzyHyperstructure.FHyperideal.span`. -/
lemma span_def (X : Set R) : span (m := m) (n := n) X = sInf {I : FHyperideal m n R | X ⊆ I} :=
  rfl

/-- Membership characterization for `FHyperideal.span`. -/
theorem mem_span_iff {X : Set R} :
    x ∈ span (m := m) (n := n) X ↔ ∀ I : FHyperideal m n R, X ⊆ I → x ∈ I := by
  rw [span_def, ← SetLike.mem_coe, coe_sInf]
  simp

/-- Any generating subset `X` lies inside `FHyperideal.span X`. -/
theorem subset_span {X : Set R} : X ⊆ (span (m := m) (n := n) X : Set R) := fun _ hx ↦
  mem_span_iff.mpr fun _ hI ↦ hI hx

/-- `FHyperideal.span X` is the least $F$-hyperideal containing `X`. -/
theorem span_le {X : Set R} : span (m := m) (n := n) X ≤ I ↔ X ⊆ I :=
  ⟨subset_span.trans, fun h _ hx ↦ mem_span_iff.mp hx I h⟩

/-- `FHyperideal.span` forms a `GaloisInsertion` with the carrier coercion. -/
@[expose] def giSpan : GaloisInsertion (span (m := m) (n := n) (R := R)) (↑) :=
  ⟨fun X _ ↦ span X, fun _ _ ↦ span_le, fun _ ↦ subset_span, fun _ _ ↦ rfl⟩

/-- An $F$-hyperideal `M` is maximal if it is a coatom in the lattice `FHyperideal m n R`. -/
@[expose] def IsMaximal (M : FHyperideal m n R) : Prop := IsCoatom M

/-- Definitional unfolding of `FuzzyHyperstructure.FHyperideal.IsMaximal`. -/
lemma isMaximal_def (M : FHyperideal m n R) : M.IsMaximal = IsCoatom M := rfl

/-- Characterization of maximal $F$-hyperideals. -/
@[grind =] theorem isMaximal_iff {M : FHyperideal m n R} :
    M.IsMaximal ↔ M ≠ ⊤ ∧ ∀ J : FHyperideal m n R, M < J → J = ⊤ := Iff.rfl

/-- A proper maximal $F$-hyperideal satisfies `M ≠ ⊤`. -/
theorem IsMaximal.ne_top {M : FHyperideal m n R} (hM : M.IsMaximal) : M ≠ ⊤ := hM.1

end Basic

/-- The Jacobson radical `J(R)` of a Krasner $F^{(m,n)}$-hyperring: intersection of all maximal
$F$-hyperideals of `R` (equal to `⊤` if none exist). -/
@[expose] def jacobsonRadical (m n : ℕ) (R : Type*) [KrasnerFHyperring m n R] :
    FHyperideal m n R :=
  sInf {M : FHyperideal m n R | M.IsMaximal}

/-- Definitional unfolding of `FuzzyHyperstructure.FHyperideal.jacobsonRadical`. -/
lemma jacobsonRadical_def (m n : ℕ) (R : Type*) [KrasnerFHyperring m n R] :
    jacobsonRadical m n R = sInf {M : FHyperideal m n R | M.IsMaximal} := rfl

section SpecialClasses
variable {m n : ℕ} {R : Type*} [KrasnerFHyperring m n R] {I J : FHyperideal m n R} {x : R}

/-- Elementwise characterization of membership in the Jacobson radical `jacobsonRadical m n R`. -/
theorem mem_jacobsonRadical_iff :
    x ∈ jacobsonRadical m n R ↔ ∀ M : FHyperideal m n R, M.IsMaximal → x ∈ M := by
  rw [jacobsonRadical_def, ← SetLike.mem_coe, coe_sInf]
  simp

/-- A proper $F$-hyperideal `P ≠ ⊤` is prime if for all nonzero fuzzy subsets `μ : Fin n → L_*^R`,
`supp (eval fhop μ) ⊆ P` implies `supp (μ i) ⊆ P` for some `i : Fin n`. -/
@[expose] def IsPrime (P : FHyperideal m n R) : Prop :=
  P ≠ ⊤ ∧ ∀ μ : Fin n → LFuzzySet unitInterval R,
    (∀ i, μ i ≠ ⊥) →
    supp (eval FSemihypergroup.fhop μ) ⊆ (P : Set R) →
    ∃ i : Fin n, supp (μ i) ⊆ (P : Set R)

/-- Definitional unfolding of `FuzzyHyperstructure.FHyperideal.IsPrime`. -/
lemma isPrime_def (P : FHyperideal m n R) :
    P.IsPrime = (P ≠ ⊤ ∧ ∀ μ : Fin n → LFuzzySet unitInterval R,
      (∀ i, μ i ≠ ⊥) →
      supp (eval FSemihypergroup.fhop μ) ⊆ (P : Set R) →
      ∃ i : Fin n, supp (μ i) ⊆ (P : Set R)) := rfl

/-- Characterization of `FHyperideal.IsPrime`. -/
@[grind =] theorem isPrime_iff {P : FHyperideal m n R} :
    P.IsPrime ↔ P ≠ ⊤ ∧ ∀ μ : Fin n → LFuzzySet unitInterval R,
      (∀ i, μ i ≠ ⊥) →
      supp (eval FSemihypergroup.fhop μ) ⊆ (P : Set R) →
      ∃ i : Fin n, supp (μ i) ⊆ (P : Set R) := Iff.rfl

/-- Every prime $F$-hyperideal is proper (`P ≠ ⊤`). -/
theorem IsPrime.ne_top {P : FHyperideal m n R} (hP : P.IsPrime) : P ≠ ⊤ := hP.1

/-- The $F$-radical `√I^F` of an $F$-hyperideal `I`, defined as the intersection of all prime
$F$-hyperideals containing `I` (automatically `⊤` when no such prime exists). -/
@[expose] def radical (I : FHyperideal m n R) : FHyperideal m n R :=
  sInf {P : FHyperideal m n R | P.IsPrime ∧ I ≤ P}

/-- Definitional unfolding of `FuzzyHyperstructure.FHyperideal.radical`. -/
lemma radical_def (I : FHyperideal m n R) :
    I.radical = sInf {P : FHyperideal m n R | P.IsPrime ∧ I ≤ P} := rfl

/-- Elementwise characterization of `FHyperideal.radical`. -/
theorem mem_radical_iff :
    x ∈ I.radical ↔ ∀ P : FHyperideal m n R, P.IsPrime → I ≤ P → x ∈ P := by
  rw [radical_def, ← SetLike.mem_coe, coe_sInf]
  simp [and_imp]

/-- Every $F$-hyperideal is contained in its $F$-radical: `I ≤ I.radical`. -/
theorem le_radical (I : FHyperideal m n R) : I ≤ I.radical :=
  le_sInf fun _ hP ↦ hP.2

/-- Monotonicity of `FHyperideal.radical` under inclusion. -/
theorem radical_mono {I J : FHyperideal m n R} (h : I ≤ J) : I.radical ≤ J.radical :=
  le_sInf fun _ hP ↦ sInf_le ⟨hP.1, h.trans hP.2⟩

/-- A proper $F$-hyperideal `Q ≠ ⊤` is primary with respect to scalar $F$-identity `e'` if
whenever `supp (eval fhop μ) ⊆ Q` for nonzero `μ : Fin n → L_*^R`, there exists `i : Fin n`
such that `supp (μ i) ⊆ Q` or `supp (eval fhop (Function.update μ i (crisp {e'}))) ⊆ √Q^F`. -/
@[expose] def IsPrimary (e' : R) (Q : FHyperideal m n R) : Prop :=
  Q ≠ ⊤ ∧ ∀ μ : Fin n → LFuzzySet unitInterval R,
    (∀ i, μ i ≠ ⊥) →
    supp (eval FSemihypergroup.fhop μ) ⊆ (Q : Set R) →
    ∃ i : Fin n, supp (μ i) ⊆ (Q : Set R) ∨
      supp (eval FSemihypergroup.fhop (Function.update μ i (crisp {e'}))) ⊆
        (Q.radical : Set R)

/-- Definitional unfolding of `FuzzyHyperstructure.FHyperideal.IsPrimary`. -/
lemma isPrimary_def (e' : R) (Q : FHyperideal m n R) :
    Q.IsPrimary e' = (Q ≠ ⊤ ∧ ∀ μ : Fin n → LFuzzySet unitInterval R,
      (∀ i, μ i ≠ ⊥) →
      supp (eval FSemihypergroup.fhop μ) ⊆ (Q : Set R) →
      ∃ i : Fin n, supp (μ i) ⊆ (Q : Set R) ∨
        supp (eval FSemihypergroup.fhop (Function.update μ i (crisp {e'}))) ⊆
          (Q.radical : Set R)) := rfl

/-- A proper $F$-hyperideal `Q ≠ ⊤` is strongly primary with respect to scalar $F$-identity `e'`
if whenever `supp (eval fhop μ) ⊆ Q` for nonzero `μ : Fin n → L_*^R`, for EVERY slot `i : Fin n`,
`supp (μ i) ⊆ Q` or `supp (eval fhop (Function.update μ i (crisp {e'}))) ⊆ √Q^F`. -/
@[expose] def IsStrongPrimary (e' : R) (Q : FHyperideal m n R) : Prop :=
  Q ≠ ⊤ ∧ ∀ μ : Fin n → LFuzzySet unitInterval R,
    (∀ i, μ i ≠ ⊥) →
    supp (eval FSemihypergroup.fhop μ) ⊆ (Q : Set R) →
    ∀ i : Fin n, supp (μ i) ⊆ (Q : Set R) ∨
      supp (eval FSemihypergroup.fhop (Function.update μ i (crisp {e'}))) ⊆
        (Q.radical : Set R)

/-- Definitional unfolding of `FuzzyHyperstructure.FHyperideal.IsStrongPrimary`. -/
lemma isStrongPrimary_def (e' : R) (Q : FHyperideal m n R) :
    Q.IsStrongPrimary e' = (Q ≠ ⊤ ∧ ∀ μ : Fin n → LFuzzySet unitInterval R,
      (∀ i, μ i ≠ ⊥) →
      supp (eval FSemihypergroup.fhop μ) ⊆ (Q : Set R) →
      ∀ i : Fin n, supp (μ i) ⊆ (Q : Set R) ∨
        supp (eval FSemihypergroup.fhop (Function.update μ i (crisp {e'}))) ⊆
          (Q.radical : Set R)) := rfl

/-- Every primary $F$-hyperideal is proper (`Q ≠ ⊤`). -/
theorem IsPrimary.ne_top {e' : R} {Q : FHyperideal m n R} (hQ : Q.IsPrimary e') : Q ≠ ⊤ := hQ.1

/-- Every strongly primary $F$-hyperideal is primary. -/
theorem IsStrongPrimary.toIsPrimary {e' : R} {Q : FHyperideal m n R}
    (hQ : Q.IsStrongPrimary e') : Q.IsPrimary e' :=
  ⟨hQ.1, fun μ hμ hsub ↦ ⟨⟨0, by
    have := KrasnerFHyperring.two_le_mul (m := m) (n := n) (R := R); omega⟩,
    hQ.2 μ hμ hsub _⟩⟩

end SpecialClasses

end FHyperideal

end FHyperidealDefs

section HomomorphismsAndDiscrete

/-- A homomorphism of Krasner $F^{(m,n)}$-hyperrings `(R₁, f₁, g₁)` and `(R₂, f₂, g₂)`:
a map `h : R₁ → R₂` preserving `zero`, `supp ∘ hadd`, and `supp ∘ fhop`. -/
@[ext] structure FHyperringHom (m n : ℕ) (R₁ R₂ : Type*)
    [KrasnerFHyperring m n R₁] [KrasnerFHyperring m n R₂] where
  /-- Underlying function between carriers. -/
  toFun : R₁ → R₂
  /-- Preservation of the additive $F$-identity `zero`. -/
  map_zero' : toFun (CanonicalFHypergroup.zero m) = CanonicalFHypergroup.zero m
  /-- Preservation of `m`-ary hyperaddition supports. -/
  map_hadd' : ∀ x : Fin m → R₁,
    toFun '' supp (CanonicalFHypergroup.hadd x) = supp (CanonicalFHypergroup.hadd (toFun ∘ x))
  /-- Preservation of `n`-ary hypermultiplication supports. -/
  map_fhop' : ∀ x : Fin n → R₁,
    toFun '' supp (FSemihypergroup.fhop x) = supp (FSemihypergroup.fhop (toFun ∘ x))

namespace FHyperringHom

section Basic
variable {m n : ℕ} {R₁ R₂ R₃ : Type*}
variable [KrasnerFHyperring m n R₁] [KrasnerFHyperring m n R₂] [KrasnerFHyperring m n R₃]

/-- `FunLike` instance for `FHyperringHom`. -/
instance instFunLike : FunLike (FHyperringHom m n R₁ R₂) R₁ R₂ where
  coe h := h.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp] theorem map_zero (h : FHyperringHom m n R₁ R₂) :
    h (CanonicalFHypergroup.zero m) = CanonicalFHypergroup.zero m := h.map_zero'

theorem map_hadd (h : FHyperringHom m n R₁ R₂) (x : Fin m → R₁) :
    h '' supp (CanonicalFHypergroup.hadd x) = supp (CanonicalFHypergroup.hadd (h ∘ x)) :=
  h.map_hadd' x

theorem map_fhop (h : FHyperringHom m n R₁ R₂) (x : Fin n → R₁) :
    h '' supp (FSemihypergroup.fhop x) = supp (FSemihypergroup.fhop (h ∘ x)) :=
  h.map_fhop' x

/-- Identity homomorphism on a Krasner $F^{(m,n)}$-hyperring. -/
@[expose] def id (m n : ℕ) (R : Type*) [KrasnerFHyperring m n R] : FHyperringHom m n R R where
  toFun := _root_.id
  map_zero' := rfl
  map_hadd' _ := Set.image_id _
  map_fhop' _ := Set.image_id _

@[simp] theorem id_apply (x : R₁) : FHyperringHom.id m n R₁ x = x := rfl

/-- Composition of Krasner $F^{(m,n)}$-hyperring homomorphisms. -/
@[expose] def comp (g : FHyperringHom m n R₂ R₃) (f : FHyperringHom m n R₁ R₂) :
    FHyperringHom m n R₁ R₃ where
  toFun := g ∘ f
  map_zero' := by simp [f.map_zero, g.map_zero]
  map_hadd' x := by rw [Set.image_comp, f.map_hadd, g.map_hadd]; rfl
  map_fhop' x := by rw [Set.image_comp, f.map_fhop, g.map_fhop]; rfl

@[simp] theorem comp_apply (g : FHyperringHom m n R₂ R₃) (f : FHyperringHom m n R₁ R₂) (x : R₁) :
    g.comp f x = g (f x) := rfl

/-- Every Krasner $F^{(m,n)}$-hyperring homomorphism preserves the single-valued product
`FSemigroup.mulVal`. -/
@[simp] theorem map_mulVal (h : FHyperringHom m n R₁ R₂) (x : Fin n → R₁) :
    h (FSemigroup.mulVal x) = FSemigroup.mulVal (h ∘ x) := by
  have himg := h.map_fhop x
  rw [FSemigroup.supp_fhop_eq_singleton, FSemigroup.supp_fhop_eq_singleton, Set.image_singleton,
    Set.singleton_eq_singleton_iff] at himg
  exact himg

/-- Every Krasner $F^{(m,n)}$-hyperring homomorphism preserves additive inverses. -/
@[simp] theorem map_inv (h : FHyperringHom m n R₁ R₂) (a : R₁) :
    h (CanonicalFHypergroup.inv m a) = CanonicalFHypergroup.inv m (h a) := by
  have hm : 2 ≤ m := CanonicalFHypergroup.two_le_add (m := m) R₁
  have h0 : CanonicalFHypergroup.zero m ∈
      supp (CanonicalFHypergroup.hadd
        (pairVec (m := m) a (CanonicalFHypergroup.inv m a) (CanonicalFHypergroup.zero m))) :=
    CanonicalFHypergroup.zero_mem_hadd_inv a
  have hmem : h (CanonicalFHypergroup.zero m) ∈
      h '' supp (CanonicalFHypergroup.hadd
        (pairVec (m := m) a (CanonicalFHypergroup.inv m a) (CanonicalFHypergroup.zero m))) :=
    ⟨_, h0, rfl⟩
  rw [h.map_zero, h.map_hadd] at hmem
  have hvec : h ∘ pairVec (m := m) a (CanonicalFHypergroup.inv m a)
      (CanonicalFHypergroup.zero m) =
      pairVec (m := m) (h a) (h (CanonicalFHypergroup.inv m a))
        (CanonicalFHypergroup.zero m) := by
    ext k
    simp only [Function.comp_apply, pairVec_def]
    split_ifs <;> simp [h.map_zero]
  rw [hvec] at hmem
  exact CanonicalFHypergroup.eq_inv_of_zero_mem hmem

end Basic

end FHyperringHom

namespace FHyperideal

/-- Pullback (preimage) `h⁻¹(J)` of an $F$-hyperideal `J` along a homomorphism `h : R₁ → R₂`. -/
@[expose] def comap {m n : ℕ} {R₁ R₂ : Type*}
    [KrasnerFHyperring m n R₁] [KrasnerFHyperring m n R₂]
    (h : FHyperringHom m n R₁ R₂) (J : FHyperideal m n R₂) : FHyperideal m n R₁ where
  carrier := h ⁻¹' (J : Set R₂)
  zero_mem' := by change h (CanonicalFHypergroup.zero m) ∈ J; rw [h.map_zero]; exact J.zero_mem
  hadd_subset' x hx z hz := by
    change h z ∈ J
    have hmem : h z ∈ h '' supp (CanonicalFHypergroup.hadd x) := ⟨z, hz, rfl⟩
    rw [h.map_hadd] at hmem
    exact J.hadd_subset (fun i ↦ hx i) hmem
  inv_mem' ha := by change h (CanonicalFHypergroup.inv m _) ∈ J; rw [h.map_inv]; exact J.inv_mem ha
  fhop_mem_subset' x i hi z hz := by
    rw [FSemigroup.mem_supp_fhop_iff] at hz
    subst hz
    change h (FSemigroup.mulVal x) ∈ J
    rw [h.map_mulVal]
    exact J.mulVal_mem i hi

@[simp] theorem coe_comap {m n : ℕ} {R₁ R₂ : Type*}
    [KrasnerFHyperring m n R₁] [KrasnerFHyperring m n R₂]
    (h : FHyperringHom m n R₁ R₂) (J : FHyperideal m n R₂) :
    (comap h J : Set R₁) = h ⁻¹' (J : Set R₂) := rfl

@[simp, grind =] theorem mem_comap {m n : ℕ} {R₁ R₂ : Type*}
    [KrasnerFHyperring m n R₁] [KrasnerFHyperring m n R₂]
    {h : FHyperringHom m n R₁ R₂} {J : FHyperideal m n R₂} {x : R₁} :
    x ∈ comap h J ↔ h x ∈ J := Iff.rfl

end FHyperideal

private lemma finProd_mem_ideal {R : Type*} [CommRing R] (I : Ideal R) :
    ∀ {k : ℕ} {x : Fin k → R} (i : Fin k), x i ∈ I → finProd x ∈ I
  | 0, _, i, _ => Fin.elim0 i
  | k + 1, x, i, hi => by
    rw [finProd_succ]
    by_cases hi0 : i.val = 0
    · have hi' : i = 0 := Fin.ext hi0
      subst hi'
      exact I.mul_mem_right _ hi
    · obtain ⟨i', hi'⟩ : ∃ i' : Fin k, i = i'.succ :=
        ⟨⟨i.val - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
      subst hi'
      exact I.mul_mem_left _ (finProd_mem_ideal I i' hi)

/-- Lift an ideal `I : Ideal R` of a commutative ring `R` to an $F$-hyperideal of
`DiscreteCommFHyper hm hn t ht`. -/
@[expose] noncomputable def idealToFHyperideal {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {R : Type*} [CommRing R] (t : unitInterval) (ht : 0 < t) (I : Ideal R) :
    @FHyperideal m n R (DiscreteCommFHyper hm hn t ht).toKrasnerFHyperring :=
  @FHyperideal.ofBadd m n R (DiscreteCommFHyper hm hn t ht).toKrasnerFHyperring (I : Set R)
    I.zero_mem
    (fun a b ha hb z hz ↦ by
      have hm0 : 2 ≤ m := hm
      have hz' : z ∈ supp (fuzzySetOfSet {∑ k : Fin m, pairVec (m := m) a b (0 : R) k} t) := hz
      rw [supp_fuzzySetOfSet ht, Set.mem_singleton_iff] at hz'
      subst hz'
      exact I.sum_mem fun k _ ↦ by
        simp only [pairVec_def]
        split_ifs
        · exact ha
        · exact hb
        · exact I.zero_mem)
    (fun a ha ↦ I.neg_mem ha)
    (fun x i hi ↦ by
      rw [discreteCommFHyper_mulVal hm hn t ht, ← finProd_eq_prod]
      exact finProd_mem_ideal I i hi)

@[simp] theorem coe_idealToFHyperideal {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {R : Type*} [CommRing R] (t : unitInterval) (ht : 0 < t) (I : Ideal R) :
    ((idealToFHyperideal hm hn t ht I :
      @FHyperideal m n R (DiscreteCommFHyper hm hn t ht).toKrasnerFHyperring) : Set R) =
      (I : Set R) := rfl

@[simp, grind =] theorem mem_idealToFHyperideal {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {R : Type*} [CommRing R] (t : unitInterval) (ht : 0 < t) (I : Ideal R) (x : R) :
    x ∈ idealToFHyperideal hm hn t ht I ↔ x ∈ I := Iff.rfl

/-- Concrete non-vacuity witness: in `DiscreteCommFHyper` on `ℤ` at `m = n = 3` and `t = 1`,
the even integers form a nontrivial proper prime $F$-hyperideal. -/
theorem exists_prime_fhyperideal :
    ∃ (R : Type) (hR : CommKrasnerFHyperring 3 3 R)
      (P : @FHyperideal 3 3 R hR.toKrasnerFHyperring),
      Nontrivial R ∧ P ≠ ⊥ ∧ P ≠ ⊤ ∧ P.IsPrime := by
  let hR : CommKrasnerFHyperring 3 3 ℤ := DiscreteCommFHyper (by omega) (by omega) 1 zero_lt_one
  let P : @FHyperideal 3 3 ℤ hR.toKrasnerFHyperring :=
    idealToFHyperideal (by omega) (by omega) 1 zero_lt_one (Ideal.span {(2 : ℤ)})
  have hPtop : P ≠ ⊤ := by
    intro htop
    have h1 : (1 : ℤ) ∈ P := htop ▸ FHyperideal.mem_top (R := ℤ) 1
    rw [mem_idealToFHyperideal, Ideal.mem_span_singleton] at h1
    omega
  refine ⟨ℤ, hR, P, inferInstance, ?_, hPtop, hPtop, ?_⟩
  · intro hbot
    have h2 : (2 : ℤ) ∈ P :=
      (mem_idealToFHyperideal _ _ _ _ _ _).mpr (Ideal.subset_span rfl)
    rw [hbot] at h2
    have hz : (2 : ℤ) = (0 : ℤ) := (@FHyperideal.mem_bot 3 3 ℤ hR.toKrasnerFHyperring 2).mp h2
    omega
  · intro μ hμ hsub
    by_contra hnone
    push Not at hnone
    have hex : ∀ i : Fin 3, ∃ a ∈ supp (μ i), a ∉ P := fun i ↦ Set.not_subset.mp (hnone i)
    choose a ha haP using hex
    have hprod_mem : (∏ i : Fin 3, a i) ∈ P := by
      have hmem : ∏ i : Fin 3, a i ∈
          supp (eval (G := ℤ) (n := 3) (@FSemihypergroup.fhop 3 ℤ hR.toFSemihypergroup) μ) := by
        rw [mem_supp_eval_iff]
        refine ⟨a, ha, ?_⟩
        rw [discreteFHyper_fhop, supp_fuzzySetOfSet zero_lt_one, Set.mem_singleton_iff,
          finProd_eq_prod]
      exact hsub hmem
    rw [mem_idealToFHyperideal, Ideal.mem_span_singleton] at hprod_mem
    have hprime : Prime (2 : ℤ) := Int.prime_two
    have hdiv : (2 : ℤ) ∣ a 0 * a 1 * a 2 := by
      simpa [Fin.prod_univ_three] using hprod_mem
    rcases hprime.dvd_or_dvd hdiv with h01 | h2
    · rcases hprime.dvd_or_dvd h01 with h0 | h1
      · exact haP 0 ((mem_idealToFHyperideal _ _ _ _ _ _).mpr (Ideal.mem_span_singleton.mpr h0))
      · exact haP 1 ((mem_idealToFHyperideal _ _ _ _ _ _).mpr (Ideal.mem_span_singleton.mpr h1))
    · exact haP 2 ((mem_idealToFHyperideal _ _ _ _ _ _).mpr (Ideal.mem_span_singleton.mpr h2))

end HomomorphismsAndDiscrete

end FuzzyHyperstructure
