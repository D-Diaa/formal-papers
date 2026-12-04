module

public import PaperLib.GroupTheory.SmallCancellation.FreeProductBubble

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Quotient
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Elimination of Interior Self-Gluings and the Lyndon–Schupp Theorem

Completes the van Kampen small-cancellation pipeline over arbitrary indexed free products
`Monoid.CoprodI H` of groups:

1. **No interior self-gluing**
   (`Monoid.CoprodI.FreeProdDiagram.IsMinimalShort.no_interior_self_gluing`): in a minimal short
   free-product diagram over a $C'(1/6)$ relator set `R`, no interior face has a self-glued edge
   (`faceOf D.M (D.M.α d) ≠ faceOf D.M d`).
2. **Short-word exclusion and Lyndon–Schupp embedding**
   (`Monoid.CoprodI.three_le_wordLen_of_mem_normalClosure`,
   `Monoid.CoprodI.of_mem_normalClosure_iff_eq_one`,
   `Monoid.CoprodI.injective_quotient_comp_of`,
   `Monoid.CoprodI.disjoint_map_quotient_range_of`): under `SatisfiesSmallCanc 6 R`, every
   non-identity element of `Subgroup.normalClosure R` has reduced word length `≥ 3`, every factor
   `H i` embeds injectively into `CoprodI H ⧸ Subgroup.normalClosure R`, and distinct factor images
   intersect trivially in the quotient.
3. **Hypothesis-sharpness counterexample**
   (`Monoid.CoprodI.exists_not_injective_quotient_comp_of_without_smallCanc`): omitting
   `SatisfiesSmallCanc 6 R` allows a symmetrized relator set on `Bool → Multiplicative ℤ` for which
   factor injectivity fails.

## Main declarations

* `Monoid.CoprodI.FreeProdDiagram.IsMinimalShort.no_interior_self_gluing`: absence of self-glued
  interior edges in minimal short $C'(1/6)$ diagrams.
* `Monoid.CoprodI.three_le_wordLen_of_mem_normalClosure`: every `w ∈ Subgroup.normalClosure R`
  with `w ≠ 1` satisfies `3 ≤ wordLen w` under `SatisfiesSmallCanc 6 R`.
* `Monoid.CoprodI.of_mem_normalClosure_iff_eq_one`: `of g ∈ Subgroup.normalClosure R ↔ g = 1`.
* `Monoid.CoprodI.injective_quotient_comp_of`: injectivity of every canonical factor homomorphism
  into `CoprodI H ⧸ Subgroup.normalClosure R`.
* `Monoid.CoprodI.disjoint_map_quotient_range_of`: pairwise trivial intersection of distinct factor
  images in `CoprodI H ⧸ Subgroup.normalClosure R`.
* `Monoid.CoprodI.exists_not_injective_quotient_comp_of_without_smallCanc`: sharpness witness when
  `SatisfiesSmallCanc 6 R` is dropped.
-/

@[expose] public section

namespace Monoid.CoprodI

open Group

section CombMapHelpers

private lemma same_orbit_of_agree_local {α β : Type*} [Finite α] [Finite β]
    (p : Equiv.Perm α) (q : Equiv.Perm β) (f : β → α) (hf : Function.Injective f)
    (d₀ : α) (b₀ : β) (hb₀ : f b₀ = d₀)
    (hstep : ∀ k : ℕ, f ((q ^ k) b₀) = (p ^ k) d₀ → f (q ((q ^ k) b₀)) = p (f ((q ^ k) b₀))) :
    (∀ k : ℕ, f ((q ^ k) b₀) = (p ^ k) d₀) ∧ cycleLen q b₀ = cycleLen p d₀ := by
  have hpow : ∀ k : ℕ, f ((q ^ k) b₀) = (p ^ k) d₀ := fun k ↦ by
    induction k with
    | zero => exact hb₀
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hstep k ih, ih, pow_succ']; rfl
  refine ⟨hpow, le_antisymm ?_ ?_⟩
  · by_contra hlt
    exact cycleLen_minimal q b₀ (cycleLen_pos p d₀) (by omega)
      (hf (by rw [hpow, hb₀, pow_cycleLen]))
  · by_contra hlt
    exact cycleLen_minimal p d₀ (cycleLen_pos q b₀) (by omega) (by rw [← hpow, pow_cycleLen, hb₀])

/-- Partition a finite permutation cycle into contiguous arcs cut at a nonempty set of cut indices,
returning `S.card` starting indices and positive lengths summing to `cycleLen` with no cut strictly
inside any arc and pairwise disjoint coverage. -/
private lemma cycle_cut_partition_fp {α : Type*} [Finite α] (p : Equiv.Perm α) (d₀ : α)
    (isCut : α → Prop) [DecidablePred isCut] :
    let L := cycleLen p d₀
    let S := (Finset.univ : Finset (Fin L)).filter (fun i ↦ isCut ((p ^ i.1) d₀))
    S.Nonempty →
    ∃ (starts : Fin S.card → ℕ) (lens : Fin S.card → ℕ),
      (∀ r, starts r < L) ∧ (∀ r, 1 ≤ lens r) ∧ (∑ r : Fin S.card, lens r = L) ∧
      (∀ (r : Fin S.card) (j : ℕ), 1 ≤ j → j < lens r → ¬ isCut ((p ^ j) ((p ^ starts r) d₀))) ∧
      (∀ r₁ r₂ j₁ j₂, j₁ < lens r₁ → j₂ < lens r₂ →
        (p ^ j₁) ((p ^ starts r₁) d₀) = (p ^ j₂) ((p ^ starts r₂) d₀) → r₁ = r₂ ∧ j₁ = j₂) := by
  intro L S hSne
  let k := S.card
  have hk_pos : 0 < k := Finset.card_pos.mpr hSne
  let e : Fin k ↪o Fin L := S.orderEmbOfFin rfl
  let e₀ : ℕ := (e ⟨0, hk_pos⟩).1
  let starts : Fin k → ℕ := fun r ↦ (e r).1
  let rel : Fin k → ℕ := fun r ↦ (e r).1 - e₀
  let lens : Fin k → ℕ := fun r ↦
    (if h : r.1 + 1 < k then rel ⟨r.1 + 1, h⟩ else L) - rel r
  have he_ge0 : ∀ r : Fin k, e₀ ≤ (e r).1 := fun r ↦ e.monotone (by simp [Fin.le_def])
  have hrel_lt : ∀ r : Fin k, rel r < L := fun r ↦ by dsimp only [rel]; have := (e r).2; omega
  have hrel_mono : ∀ {r₁ r₂ : Fin k}, r₁ ≤ r₂ → rel r₁ ≤ rel r₂ := fun h ↦
    Nat.sub_le_sub_right (e.monotone h) e₀
  have hrel_strict : ∀ {r₁ r₂ : Fin k}, r₁ < r₂ → rel r₁ < rel r₂ := fun {r₁ r₂} h ↦ by
    dsimp only [rel]; have h1 : (e r₁).1 < (e r₂).1 := e.strictMono h; have := he_ge0 r₁; omega
  have hlen_pos : ∀ r, 1 ≤ lens r := fun r ↦ by
    dsimp only [lens]; split_ifs with h
    · have := hrel_strict (show r < ⟨r.1 + 1, h⟩ by simp [Fin.lt_def]); omega
    · have := hrel_lt r; omega
  have hsum : ∑ r : Fin k, lens r = L := by
    have hpart : ∀ (m : ℕ) (hm : m < k),
        ∑ r ∈ Finset.univ.filter (fun x : Fin k ↦ x.1 < m), lens r = rel ⟨m, hm⟩ := fun m ↦ by
      induction m with
      | zero => intro _; simp [Finset.filter_false, rel, e₀]
      | succ m ih =>
        intro hm
        have hflt : Finset.univ.filter (fun x : Fin k ↦ x.1 < m + 1) =
            insert ⟨m, by omega⟩ (Finset.univ.filter (fun x : Fin k ↦ x.1 < m)) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        rw [hflt, Finset.sum_insert (by simp), ih (by omega)]
        have hlm : lens ⟨m, by omega⟩ = rel ⟨m + 1, hm⟩ - rel ⟨m, by omega⟩ := by
          dsimp only [lens]; simp only [hm, ↓reduceDIte]
        have hle := hrel_mono (show (⟨m, by omega⟩ : Fin k) ≤ ⟨m + 1, hm⟩ by simp [Fin.le_def])
        rw [hlm]; omega
    have hsplit : (Finset.univ : Finset (Fin k)) =
        insert ⟨k - 1, by omega⟩ (Finset.univ.filter (fun x : Fin k ↦ x.1 < k - 1)) := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
        Fin.ext_iff, true_iff]; omega
    rw [hsplit, Finset.sum_insert (by simp), hpart (k - 1) (by omega)]
    have hlast : lens ⟨k - 1, by omega⟩ = L - rel ⟨k - 1, by omega⟩ := by
      dsimp only [lens]; simp only [show ¬ (k - 1 + 1 < k) by omega, ↓reduceDIte]
    have := hrel_lt ⟨k - 1, by omega⟩; rw [hlast]; omega
  have hrel_add_lt : ∀ (r : Fin k) (j : ℕ), j < lens r → rel r + j < L := fun r j hj ↦ by
    dsimp only [lens] at hj; split_ifs at hj with h
    · have := hrel_lt ⟨r.1 + 1, h⟩; omega
    · omega
  have hshift : ∀ (r : Fin k) (j : ℕ),
      (p ^ j) ((p ^ starts r) d₀) = (p ^ (rel r + j)) ((p ^ e₀) d₀) := fun r j ↦ by
    rw [← Equiv.Perm.mul_apply, ← pow_add, ← Equiv.Perm.mul_apply, ← pow_add]
    congr 2; dsimp only [starts, rel]; have := he_ge0 r; omega
  have hcl_e0 : cycleLen p ((p ^ e₀) d₀) = L :=
    (cycleLen_of_sameCycle p ((sameCycle_iff_exists_nat_pow p d₀ _).mpr ⟨e₀, rfl⟩)).symm
  have hnot_cut : ∀ (r : Fin k) (j : ℕ), 1 ≤ j → j < lens r →
      ¬ isCut ((p ^ j) ((p ^ starts r) d₀)) := fun r j hj1 hj hcut ↦ by
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_comm, ← pow_mod_cycleLen] at hcut
    rcases (show (⟨(starts r + j) % L, Nat.mod_lt _ (cycleLen_pos p d₀)⟩ : Fin L) ∈ Set.range e by
        rw [Finset.range_orderEmbOfFin S rfl]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcut⟩) with ⟨m, hm⟩
    have hval : (e m).1 = (starts r + j) % L := congrArg Fin.val hm
    have hrel_m : rel m = rel r + j := by
      have h1 : (p ^ (rel m)) ((p ^ e₀) d₀) = (p ^ (rel r + j)) ((p ^ e₀) d₀) := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, ← Equiv.Perm.mul_apply, ← pow_add,
          show rel m + e₀ = (e m).1 by have := he_ge0 m; dsimp only [rel]; omega,
          show rel r + j + e₀ = starts r + j by have := he_ge0 r; dsimp only [starts, rel]; omega,
          hval, pow_mod_cycleLen]
      exact congrArg Fin.val (@pow_injOn_fin_cycleLen _ _ p ((p ^ e₀) d₀)
        ⟨rel m, hcl_e0.symm ▸ hrel_lt m⟩ ⟨rel r + j, hcl_e0.symm ▸ hrel_add_lt r j hj⟩ h1)
    dsimp only [lens] at hj; split_ifs at hj with hr
    · have h1 : r < m := by
        by_contra hle; have := hrel_mono (not_lt.mp hle); omega
      have h2 : m < ⟨r.1 + 1, hr⟩ := by
        by_contra hle; have := hrel_mono (not_lt.mp hle); omega
      have : r.1 < m.1 ∧ m.1 < r.1 + 1 := ⟨h1, h2⟩; omega
    · have hm_le : rel m ≤ rel r := hrel_mono (show m ≤ r by
        have := r.2; have := m.2; simp only [Fin.le_def]; omega)
      omega
  have hinj : ∀ r₁ r₂ j₁ j₂, j₁ < lens r₁ → j₂ < lens r₂ →
      (p ^ j₁) ((p ^ starts r₁) d₀) = (p ^ j₂) ((p ^ starts r₂) d₀) →
      r₁ = r₂ ∧ j₁ = j₂ := fun r₁ r₂ j₁ j₂ hj₁ hj₂ heq ↦ by
    rw [hshift r₁ j₁, hshift r₂ j₂] at heq
    have hEq : rel r₁ + j₁ = rel r₂ + j₂ := congrArg Fin.val
      (@pow_injOn_fin_cycleLen _ _ p ((p ^ e₀) d₀)
        ⟨_, hcl_e0.symm ▸ hrel_add_lt r₁ j₁ hj₁⟩ ⟨_, hcl_e0.symm ▸ hrel_add_lt r₂ j₂ hj₂⟩ heq)
    have hlt_abs : ∀ a b ja jb, a < b → ja < lens a → rel a + ja = rel b + jb → False :=
      fun a b ja jb hab hja hE ↦ by
        have ha : a.1 + 1 < k := by have := b.2; have : a.1 < b.1 := hab; omega
        dsimp only [lens] at hja; simp only [ha, ↓reduceDIte] at hja
        have hle := hrel_mono (show (⟨a.1 + 1, ha⟩ : Fin k) ≤ b by
          simp only [Fin.le_def]; have : a.1 < b.1 := hab; omega)
        omega
    rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
    · exact False.elim (hlt_abs r₁ r₂ j₁ j₂ hlt hj₁ hEq)
    · exact ⟨rfl, by omega⟩
    · exact False.elim (hlt_abs r₂ r₁ j₂ j₁ hgt hj₂ hEq.symm)
  exact ⟨starts, lens, fun r ↦ (e r).2, hlen_pos, hsum, hnot_cut, hinj⟩

/-- At a dart `x` of a face `f`, if every dart `y` of `f` has `M.σ (M.α y) ≠ M.α y` and
`¬ (3 ≤ vertDeg M (vertOf M x))`, then `vertDeg M (vertOf M x) = 2`. -/
private lemma vertDeg_eq_two_of_not_three_le (M : CombMap) {x : M.Dart}
    {g : Quotient (orbitSetoid M.φ)} (hx : faceOf M x = g)
    (hσ : ∀ y : M.Dart, faceOf M y = g → M.σ (M.α y) ≠ M.α y)
    (hlt3 : ¬ 3 ≤ vertDeg M (vertOf M x)) : vertDeg M (vertOf M x) = 2 := by
  have hφ_inv : M.φ (M.φ⁻¹ x) = x := M.φ.apply_symm_apply x
  have hprev : faceOf M (M.φ⁻¹ x) = g := by rw [← faceOf_φ M, hφ_inv]; exact hx
  have hv : vertOf M x = vertOf M (M.α (M.φ⁻¹ x)) := by
    conv_lhs => rw [← hφ_inv, CombMap.φ_apply]
    exact vertOf_σ M _
  have hge2 : 2 ≤ vertDeg M (vertOf M x) := by
    rw [hv]; exact two_le_vertDeg_of_σ_ne M _ (hσ _ hprev)
  omega

/-- Along a degree-`2` interior chain of length `L`, opposite darts run in reverse along a single
face. -/
private lemma pure_arc_opp_steps_fp (M : CombMap) (a : M.Dart) (L : ℕ)
    (hσ : ∀ j : ℕ, 1 ≤ j → j < L →
      M.σ (M.α ((M.φ ^ (j - 1)) a)) ≠ M.α ((M.φ ^ (j - 1)) a))
    (hdeg : ∀ j : ℕ, 1 ≤ j → j < L → vertDeg M (vertOf M ((M.φ ^ j) a)) = 2) :
    (∀ j : ℕ, j + 1 < L → M.φ (M.α ((M.φ ^ (j + 1)) a)) = M.α ((M.φ ^ j) a)) ∧
    (∀ k : ℕ, k < L →
      (M.φ ^ k) (M.α ((M.φ ^ (L - 1)) a)) = M.α ((M.φ ^ (L - 1 - k)) a)) ∧
    (∀ j : ℕ, j < L → faceOf M (M.α ((M.φ ^ j) a)) = faceOf M (M.α a)) := by
  have hstep : ∀ j : ℕ, j + 1 < L → M.φ (M.α ((M.φ ^ (j + 1)) a)) = M.α ((M.φ ^ j) a) :=
    fun j hj ↦ by
      have hpow : (M.φ ^ (j + 1)) a = M.φ ((M.φ ^ j) a) := by rw [pow_succ', Equiv.Perm.mul_apply]
      rw [hpow]
      exact φ_α_φ_of_vertDeg_eq_two M ((M.φ ^ j) a) (hσ (j + 1) (by omega) hj)
        (by rw [← hpow]; exact hdeg (j + 1) (by omega) hj)
  have hpow_opp : ∀ k : ℕ, k < L →
      (M.φ ^ k) (M.α ((M.φ ^ (L - 1)) a)) = M.α ((M.φ ^ (L - 1 - k)) a) := fun k ↦ by
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega),
        show L - 1 - k = (L - 1 - (k + 1)) + 1 by omega]
      exact hstep (L - 1 - (k + 1)) (by omega)
  have hface : ∀ j : ℕ, j < L → faceOf M (M.α ((M.φ ^ j) a)) = faceOf M (M.α a) := fun j ↦ by
    induction j with
    | zero => intro _; rfl
    | succ j ih => intro hj; rw [← ih (by omega), ← hstep j hj, faceOf_φ]
  exact ⟨hstep, hpow_opp, hface⟩

/-- In a connected map `M`, if `f` is a face whose darts all have `vertDeg = 2`, then `M.α` swaps
`f` with `faceOf M (M.α d₀)` and every dart of `M` lies in one of those two faces. -/
private lemma all_deg_two_two_faces_fp (M : CombMap) (hiso : IsEmpty M.Iso)
    (hconn : M.numComps = 1) (d₀ : M.Dart)
    (hdeg : ∀ x : M.Dart, faceOf M x = faceOf M d₀ → vertDeg M (vertOf M x) = 2)
    (hσ : ∀ x : M.Dart, faceOf M x = faceOf M d₀ → M.σ (M.α x) ≠ M.α x) :
    (∀ y : M.Dart, faceOf M y = faceOf M (M.α d₀) → faceOf M (M.α y) = faceOf M d₀) ∧
    (∀ z : M.Dart, faceOf M z = faceOf M d₀ ∨ faceOf M z = faceOf M (M.α d₀)) := by
  have hopp : ∀ x : M.Dart, faceOf M x = faceOf M d₀ → faceOf M (M.α x) = faceOf M (M.α d₀) :=
    fun x hx ↦ by
      rcases (sameCycle_iff_exists_nat_pow M.φ d₀ x).mp ((faceOf_eq_iff M d₀ x).mp hx.symm) with
        ⟨k, rfl⟩
      induction k with
      | zero => rfl
      | succ k ih =>
        have hk := faceOf_pow_φ M k d₀
        rw [pow_succ', Equiv.Perm.mul_apply,
          faceOf_α_φ_of_vertDeg_eq_two M _ (hσ _ hk) (hdeg _ ((faceOf_φ M _).trans hk))]
        exact ih hk
  have hα_of_f' : ∀ y : M.Dart, faceOf M y = faceOf M (M.α d₀) → faceOf M (M.α y) = faceOf M d₀ :=
    fun y hy ↦ by
      rcases (sameCycle_iff_exists_nat_pow M.φ (M.α d₀) y).mp
          ((faceOf_eq_iff M (M.α d₀) y).mp hy.symm) with ⟨k, rfl⟩
      induction k with
      | zero => rw [pow_zero, Equiv.Perm.coe_one, id_eq, M.α_involution]
      | succ k ih =>
        set u := M.α ((M.φ ^ k) (M.α d₀))
        have hu : faceOf M u = faceOf M d₀ := ih (faceOf_pow_φ M k (M.α d₀))
        have hφ_inv : M.φ (M.φ⁻¹ u) = u := M.φ.apply_symm_apply u
        have hu_prev : faceOf M (M.φ⁻¹ u) = faceOf M d₀ := by
          rw [← faceOf_φ M (M.φ⁻¹ u), hφ_inv]; exact hu
        have hstep := φ_α_φ_of_vertDeg_eq_two M (M.φ⁻¹ u) (hσ _ hu_prev)
          (by rw [hφ_inv]; exact hdeg u hu)
        rw [hφ_inv] at hstep
        rw [pow_succ', Equiv.Perm.mul_apply, ← M.α_involution ((M.φ ^ k) (M.α d₀)), hstep,
          M.α_involution]
        exact hu_prev
  have hstep_rel : ∀ u v : M.Dart, (M.α u = v ∨ M.σ u = v) →
      (faceOf M u = faceOf M d₀ ∨ faceOf M u = faceOf M (M.α d₀)) →
      (faceOf M v = faceOf M d₀ ∨ faceOf M v = faceOf M (M.α d₀)) := by
    rintro u v (rfl | rfl) (h | h)
    · exact Or.inr (hopp u h)
    · exact Or.inl (hα_of_f' u h)
    · have hφ_inv : M.φ (M.φ⁻¹ u) = u := M.φ.apply_symm_apply u
      have hp : faceOf M (M.φ⁻¹ u) = faceOf M d₀ := by rw [← faceOf_φ M, hφ_inv]; exact h
      have hstep := φ_α_φ_of_vertDeg_eq_two M (M.φ⁻¹ u) (hσ _ hp) (by rw [hφ_inv]; exact hdeg u h)
      rw [hφ_inv, CombMap.φ_apply, M.α_involution] at hstep
      exact Or.inr (hstep.symm ▸ hopp _ hp)
    · rw [show M.σ u = M.φ (M.α u) by rw [CombMap.φ_apply, M.α_involution], faceOf_φ]
      exact Or.inl (hα_of_f' u h)
  have hclosed : ∀ a b : M.Dart, Relation.EqvGen (fun u v ↦ M.α u = v ∨ M.σ u = v) a b →
      ((faceOf M a = faceOf M d₀ ∨ faceOf M a = faceOf M (M.α d₀)) ↔
       (faceOf M b = faceOf M d₀ ∨ faceOf M b = faceOf M (M.α d₀))) := fun a b hr ↦ by
    induction hr with
    | rel u v huv =>
      refine ⟨hstep_rel u v huv, fun h ↦ ?_⟩
      rcases huv with rfl | rfl
      · exact M.α_involution u ▸ hstep_rel (M.α u) (M.α (M.α u)) (Or.inl rfl) h
      · rcases h with h | h
        · have hαu : faceOf M (M.α u) = faceOf M d₀ := by
            rw [← faceOf_φ M (M.α u), CombMap.φ_apply, M.α_involution]; exact h
          exact Or.inr (M.α_involution u ▸ hopp _ hαu)
        · have hαv : faceOf M (M.α (M.σ u)) = faceOf M d₀ := hα_of_f' _ h
          have hφ1 : M.φ (M.α (M.σ u)) = M.σ (M.σ u) := by rw [CombMap.φ_apply, M.α_involution]
          have hstep := φ_α_φ_of_vertDeg_eq_two M (M.α (M.σ u)) (hσ _ hαv)
            (hdeg _ ((faceOf_φ M _).trans hαv))
          rw [CombMap.φ_apply, M.α_involution, CombMap.φ_apply, M.α_involution] at hstep
          exact Or.inl (M.σ.injective hstep ▸
            ((faceOf_φ M _).symm.trans (by rw [hφ1])).symm.trans hαv)
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  exact ⟨hα_of_f', fun z ↦ (hclosed d₀ z (compSetoid_all M hiso hconn d₀ z)).mp (Or.inl rfl)⟩

/-- Number of indices in `Fin (cycleLen M.φ d₀)` whose dart has tail vertex degree at least `3`
is bounded above by `branchCard M g` when `faceOf M d₀ = g`. -/
private lemma card_filter_branch_le_branchCard (M : CombMap) (d₀ : M.Dart)
    (g : Quotient (orbitSetoid M.φ)) (hd₀ : faceOf M d₀ = g) :
    ((Finset.univ : Finset (Fin (cycleLen M.φ d₀))).filter
      fun i ↦ 3 ≤ vertDeg M (vertOf M ((M.φ ^ i.1) d₀))).card ≤ branchCard M g := by
  classical
  change _ ≤ (Finset.univ.filter fun d : M.Dart ↦ faceOf M d = g ∧ 3 ≤ vertDeg M (vertOf M d)).card
  exact Finset.card_le_card_of_injOn (fun i : Fin (cycleLen M.φ d₀) ↦ (M.φ ^ i.1) d₀)
    (fun i hi ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (faceOf_pow_φ M i.1 d₀).trans hd₀, (Finset.mem_filter.mp hi).2⟩)
    (fun i _ j _ heq ↦ pow_injOn_fin_cycleLen M.φ d₀ heq)

end CombMapHelpers

section ArcCycleHelpers

variable {I : Type*} {H : I → Type*} [∀ i, Group (H i)]

private lemma rawArcWord_prefix_rawFaceWord (M : CombMap) (lbl : M.Dart → Letter H)
    (d : M.Dart) {s : ℕ} (hs : s ≤ cycleLen M.φ d) :
    rawArcWord M lbl d s <+: rawFaceWord M lbl d :=
  ⟨rawArcWord M lbl ((M.φ ^ s) d) (cycleLen M.φ d - s), by
    rw [← rawArcWord_add, show s + (cycleLen M.φ d - s) = cycleLen M.φ d by omega, rawFaceWord_def]⟩

private lemma invLetters_rawArcWord_eq_opp (M : CombMap) (lbl : M.Dart → Letter H)
    (lbl_α : ∀ d, lbl (M.α d) = invLetter (lbl d)) (a e₀ : M.Dart) (s : ℕ)
    (hopp : ∀ k : ℕ, k < s → (M.φ ^ k) e₀ = M.α ((M.φ ^ (s - 1 - k)) a)) :
    invLetters (rawArcWord M lbl a s) = rawArcWord M lbl e₀ s :=
  List.ext_getElem (by simp) fun k hk1 hk2 ↦ by
    have hk : k < s := by simpa using hk1
    rw [invLetters_getElem, rawArcWord_getElem M lbl e₀ s hk2, hopp k hk, lbl_α,
      rawArcWord_getElem M lbl a s (by simp; omega), rawArcWord_length]

/-- Pure-arc small-cancellation bound along a degree-`2` interior arc on `d₀` whose opposite face
carries a prefix of `rotList k₂ W₂` for a subdivided relator `W₂` of `r₂ ∈ R`. -/
private lemma pure_arc_lt_cycleLen_of_opp_prefix {R : Set (CoprodI H)}
    (hsc : SatisfiesSmallCanc 6 R) (M : CombMap) (lbl : M.Dart → Letter H)
    (lbl_α : ∀ d, lbl (M.α d) = invLetter (lbl d))
    {d₀ : M.Dart} {r₁ : CoprodI H} (hr₁ : r₁ ∈ R)
    (hsub₁ : IsSubdivisionOf (rawFaceWord M lbl d₀) r₁)
    (hσ_g : ∀ x : M.Dart, faceOf M x = faceOf M d₀ → M.σ (M.α x) ≠ M.α x)
    {k₀ s : ℕ} (hs_pos : 1 ≤ s) (hs_le : s ≤ cycleLen M.φ d₀)
    (hdeg2_s : ∀ j : ℕ, 1 ≤ j → j < s →
      vertDeg M (vertOf M ((M.φ ^ j) ((M.φ ^ k₀) d₀))) = 2)
    (hred_s : ∀ j : ℕ, j + 1 < s →
      (lbl ((M.φ ^ j) ((M.φ ^ k₀) d₀))).1 ≠ (lbl (M.φ ((M.φ ^ j) ((M.φ ^ k₀) d₀)))).1)
    {r₂ : CoprodI H} (hr₂ : r₂ ∈ R) {W₂ : List (Letter H)} (hsub₂ : IsSubdivisionOf W₂ r₂)
    (k₂ : ℕ) (hpre_opp : rawArcWord M lbl (M.α ((M.φ ^ (s - 1)) ((M.φ ^ k₀) d₀))) s <+:
      rotList k₂ W₂)
    (hnc_opp : evalLetters (rawFaceWord M lbl ((M.φ ^ k₀) d₀)) ≠
      (evalLetters (rotList (k₂ + s) W₂))⁻¹) :
    6 * s < cycleLen M.φ d₀ := by
  set a := (M.φ ^ k₀) d₀
  have hcl_a : cycleLen M.φ a = cycleLen M.φ d₀ :=
    (cycleLen_of_sameCycle M.φ ((sameCycle_iff_exists_nat_pow M.φ d₀ a).mpr ⟨k₀, rfl⟩)).symm
  have hopp := pure_arc_opp_steps_fp M a s
    (fun j _ _ ↦ hσ_g _ ((faceOf_pow_φ M (j - 1) a).trans (faceOf_pow_φ M k₀ d₀))) hdeg2_s
  set A := rawArcWord M lbl a s
  have hA_len : A.length = s := rawArcWord_length M lbl a s
  have hA_red : IsReducedLetters A := fun j hj ↦ by
    rw [rawArcWord_getElem M lbl a s (by rw [rawArcWord_length]; omega),
      rawArcWord_getElem M lbl a s hj, pow_succ', Equiv.Perm.mul_apply]
    exact hred_s j (hA_len ▸ hj)
  have hpre₁ : A <+: rotList k₀ (rawFaceWord M lbl d₀) := by
    rw [← rawFaceWord_pow M lbl d₀ k₀]
    exact rawArcWord_prefix_rawFaceWord M lbl a (hcl_a.symm ▸ hs_le)
  have hpre₂ : invLetters A <+: rotList k₂ W₂ := by
    rwa [invLetters_rawArcWord_eq_opp M lbl lbl_α a _ s hopp.2.1]
  have hnc : evalLetters (rotList k₀ (rawFaceWord M lbl d₀)) ≠
      (evalLetters (rotList (k₂ + A.length) W₂))⁻¹ := by
    rwa [← rawFaceWord_pow M lbl d₀ k₀, hA_len]
  have hlt := subdivision_arc_lt_length hsc hr₁ hr₂ hsub₁ hsub₂
    (hA_len ▸ hs_pos) hA_red hpre₁ hpre₂ hnc
  rwa [hA_len, rawFaceWord_length] at hlt

/-- Pure interior arc bound when the opposite face is also an interior `R`-subdivided face. -/
private lemma pure_int_arc_lt_cycleLen {R : Set (CoprodI H)} (hsc : SatisfiesSmallCanc 6 R)
    (M : CombMap) (lbl : M.Dart → Letter H) (lbl_α : ∀ d, lbl (M.α d) = invLetter (lbl d))
    {d₀ : M.Dart} {r₁ : CoprodI H} (hr₁ : r₁ ∈ R)
    (hsub₁ : IsSubdivisionOf (rawFaceWord M lbl d₀) r₁)
    (hσ_g : ∀ x : M.Dart, faceOf M x = faceOf M d₀ → M.σ (M.α x) ≠ M.α x)
    {k₀ s : ℕ} (hs_pos : 1 ≤ s) (hs_le : s ≤ cycleLen M.φ d₀)
    (hdeg2_s : ∀ j : ℕ, 1 ≤ j → j < s →
      vertDeg M (vertOf M ((M.φ ^ j) ((M.φ ^ k₀) d₀))) = 2)
    (hred_s : ∀ j : ℕ, j + 1 < s →
      (lbl ((M.φ ^ j) ((M.φ ^ k₀) d₀))).1 ≠ (lbl (M.φ ((M.φ ^ j) ((M.φ ^ k₀) d₀)))).1)
    {a₂ : M.Dart} (ha₂ : faceOf M a₂ = faceOf M (M.α ((M.φ ^ k₀) d₀)))
    {r₂ : CoprodI H} (hr₂ : r₂ ∈ R) (hsub₂ : IsSubdivisionOf (rawFaceWord M lbl a₂) r₂)
    (hno_cancel : evalLetters (rawFaceWord M lbl ((M.φ ^ k₀) d₀)) ≠
      (evalLetters (rawFaceWord M lbl (M.φ (M.α ((M.φ ^ k₀) d₀)))))⁻¹) :
    6 * s < cycleLen M.φ d₀ := by
  set a := (M.φ ^ k₀) d₀
  have hcl_a : cycleLen M.φ a = cycleLen M.φ d₀ :=
    (cycleLen_of_sameCycle M.φ ((sameCycle_iff_exists_nat_pow M.φ d₀ a).mpr ⟨k₀, rfl⟩)).symm
  have hopp := pure_arc_opp_steps_fp M a s
    (fun j _ _ ↦ hσ_g _ ((faceOf_pow_φ M (j - 1) a).trans (faceOf_pow_φ M k₀ d₀))) hdeg2_s
  set e₀ := M.α ((M.φ ^ (s - 1)) a)
  rcases (sameCycle_iff_exists_nat_pow M.φ a₂ e₀).mp
      ((faceOf_eq_iff M a₂ e₀).mp (ha₂.trans (hopp.2.2 (s - 1) (by omega)).symm)) with ⟨k₂, hk₂⟩
  have hs_le_e₀ : s ≤ cycleLen M.φ e₀ := by
    by_contra hgt
    let L₂ := cycleLen M.φ e₀
    have hL₂_pos : 0 < L₂ := cycleLen_pos M.φ e₀
    have heq_opp : (M.φ ^ L₂) e₀ = e₀ := pow_cycleLen M.φ e₀
    rw [hopp.2.1 L₂ (by omega)] at heq_opp
    have hval := congrArg Fin.val (@pow_injOn_fin_cycleLen _ _ M.φ a
      ⟨s - 1 - L₂, by rw [hcl_a]; omega⟩ ⟨s - 1, by rw [hcl_a]; omega⟩ (M.α.injective heq_opp))
    dsimp only at hval; omega
  have hrot2 : rotList (k₂ + s) (rawFaceWord M lbl a₂) = rawFaceWord M lbl (M.φ (M.α a)) := by
    rw [← rawFaceWord_pow M lbl a₂ (k₂ + s), show k₂ + s = 1 + ((s - 1) + k₂) by omega,
      pow_add, pow_add, pow_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hk₂,
      hopp.2.1 (s - 1) (by omega), Nat.sub_self, pow_zero, Equiv.Perm.coe_one, id_eq]
  exact pure_arc_lt_cycleLen_of_opp_prefix hsc M lbl lbl_α hr₁ hsub₁ hσ_g hs_pos hs_le hdeg2_s
    hred_s hr₂ hsub₂ k₂ (by rw [← rawFaceWord_pow M lbl a₂ k₂, hk₂]
                            exact rawArcWord_prefix_rawFaceWord M lbl e₀ hs_le_e₀)
    (by rw [hrot2]; exact hno_cancel)

end ArcCycleHelpers

section NoInteriorSelfGluing

variable {I : Type*} {H : I → Type*} [∀ i, Group (H i)]

/-- Auxiliary planar bubble structure for eliminating self-glued interior edges in free-product
$C'(1/6)$ diagrams: `fExt` is a sub-cycle of a subdivided relator `WExt` of `rExt ∈ R` with a
single jump dart `xBad ∈ fExt` and at most one potential degree-`1` attachment vertex
`vertOf M (M.φ xBad)`. -/
private structure FPInteriorBubble (R : Set (CoprodI H)) where
  M : CombMap
  hiso : IsEmpty M.Iso
  hconn : M.numComps = 1
  hpl : M.eulerChar = 2
  fExt : Quotient (orbitSetoid M.φ)
  lbl : M.Dart → Letter H
  lbl_α : ∀ d, lbl (M.α d) = invLetter (lbl d)
  xBad : M.Dart
  hxBad_mem : faceOf M xBad = fExt
  hdeg : ∀ x : M.Dart, vertOf M x ≠ vertOf M (M.φ xBad) → M.σ x ≠ x
  sub_int : ∀ f : Quotient (orbitSetoid M.φ), f ≠ fExt →
    ∃ a : M.Dart, faceOf M a = f ∧ ∃ r ∈ R, IsSubdivisionOf (rawFaceWord M lbl a) r
  rExt : CoprodI H
  hrExt : rExt ∈ R
  WExt : List (Letter H)
  hsub_ext : IsSubdivisionOf WExt rExt
  kExt : M.Dart → ℕ
  ext_arc : ∀ e₀ : M.Dart, faceOf M e₀ = fExt → ∀ s : ℕ, 1 ≤ s →
    (∀ k : ℕ, k + 1 < s → (M.φ ^ k) e₀ ≠ xBad) →
    rawArcWord M lbl e₀ s <+: rotList (kExt e₀) WExt
  hdeg2_int : ∀ x : M.Dart, faceOf M x ≠ fExt →
    vertOf M (M.φ x) ≠ vertOf M (M.φ xBad) → vertDeg M (vertOf M (M.φ x)) = 2 →
    (lbl x).1 ≠ (lbl (M.φ x)).1
  hno_cancel_int : ∀ x : M.Dart, faceOf M x ≠ fExt → faceOf M (M.α x) ≠ fExt →
    faceOf M x ≠ faceOf M (M.α x) →
    evalLetters (rawFaceWord M lbl x) ≠ (evalLetters (rawFaceWord M lbl (M.φ (M.α x))))⁻¹
  hno_cancel_ext : ∀ (a : M.Dart) (s : ℕ), 1 ≤ s → faceOf M a ≠ fExt →
    faceOf M (M.α ((M.φ ^ (s - 1)) a)) = fExt →
    (∀ k : ℕ, k + 1 < s → (M.φ ^ k) (M.α ((M.φ ^ (s - 1)) a)) ≠ xBad) →
    (M.φ ^ (s - 1)) (M.α ((M.φ ^ (s - 1)) a)) = M.α a →
    evalLetters (rawFaceWord M lbl a) ≠
      (evalLetters (rotList (kExt (M.α ((M.φ ^ (s - 1)) a)) + s) WExt))⁻¹

/-- Deleting a self-glued interior edge `d₀` of a planar map `M` splits `M` into two planar
components and produces a strictly smaller `FPInteriorBubble R` on the component away from `dExt`.
-/
private lemma shrink_fpInteriorBubble {R : Set (CoprodI H)}
    (M : CombMap) (hiso : IsEmpty M.Iso) (hconn : M.numComps = 1) (hpl : M.eulerChar = 2)
    (fExt : Quotient (orbitSetoid M.φ)) (lbl : M.Dart → Letter H)
    (lbl_α : ∀ d, lbl (M.α d) = invLetter (lbl d))
    (dExt : M.Dart) (hdExt : faceOf M dExt = fExt)
    (vBadOpt : Option (Quotient (orbitSetoid M.σ)))
    (hvBad_ext : ∀ v, vBadOpt = some v → ∀ z : M.Dart, vertOf M z = v →
      M.σ.SameCycle z (M.φ dExt))
    (hdeg : ∀ x : M.Dart, some (vertOf M x) ≠ vBadOpt → M.σ x ≠ x)
    (sub_int : ∀ f : Quotient (orbitSetoid M.φ), f ≠ fExt →
      ∃ a : M.Dart, faceOf M a = f ∧ ∃ r ∈ R, IsSubdivisionOf (rawFaceWord M lbl a) r)
    (hdeg2_int : ∀ x : M.Dart, faceOf M x ≠ fExt → some (vertOf M (M.φ x)) ≠ vBadOpt →
      vertDeg M (vertOf M (M.φ x)) = 2 → (lbl x).1 ≠ (lbl (M.φ x)).1)
    (hno_cancel_int : ∀ x : M.Dart, faceOf M x ≠ fExt → faceOf M (M.α x) ≠ fExt →
      faceOf M x ≠ faceOf M (M.α x) →
      evalLetters (rawFaceWord M lbl x) ≠ (evalLetters (rawFaceWord M lbl (M.φ (M.α x))))⁻¹)
    (d₀ : M.Dart) (hf₀ : faceOf M d₀ ≠ fExt) (hself : faceOf M (M.α d₀) = faceOf M d₀)
    (hσ_d₀ : M.σ d₀ ≠ d₀) (hσ_ad₀ : M.σ (M.α d₀) ≠ M.α d₀) :
    ∃ B : FPInteriorBubble R, Fintype.card B.M.Dart < Fintype.card M.Dart := by
  classical
  have hsc : M.φ.SameCycle d₀ (M.α d₀) := (faceOf_eq_iff M d₀ (M.α d₀)).mp hself.symm
  obtain ⟨hφ1, hφ2, hiso₁, h2c, hχ₁, hM₁_σ, hcover, hsep⟩ :=
    deleteEdge_sameFace_split_fp M hiso hconn hpl d₀ hsc hσ_d₀ hσ_ad₀
  set M₁ := M.deleteEdge d₀
  have hdExt_ne : dExt ≠ d₀ ∧ dExt ≠ M.α d₀ :=
    ⟨fun h ↦ hf₀ (by rw [← h]; exact hdExt),
     fun h ↦ hf₀ (hself.symm.trans (by rw [← h]; exact hdExt))⟩
  let dExt₁ : M₁.Dart := ⟨⟨dExt, hdExt_ne.1⟩, hdExt_ne.2⟩
  have build_bubble : ∀ (e : M.Dart) (hfe : faceOf M e ≠ fExt)
      (hself_e : faceOf M (M.α e) = faceOf M e) (he_ne : M.φ e ≠ d₀ ∧ M.φ e ≠ M.α d₀)
      (hae_ne : M.φ (M.α e) ≠ d₀ ∧ M.φ (M.α e) ≠ M.α d₀) (he_set : e = d₀ ∨ e = M.α d₀)
      (hp_sep : ¬ M₁.compSetoid.r ⟨⟨M.φ e, he_ne.1⟩, he_ne.2⟩
          ⟨⟨M.φ (M.α e), hae_ne.1⟩, hae_ne.2⟩)
      (hExt_other : M₁.compSetoid.r dExt₁ ⟨⟨M.φ (M.α e), hae_ne.1⟩, hae_ne.2⟩),
      ∃ B : FPInteriorBubble R, Fintype.card B.M.Dart < Fintype.card M.Dart := by
    intro e hfe hself_e he_ne hae_ne he_set hp_sep hExt_other
    let q₀ : M₁.Dart := ⟨⟨M.φ e, he_ne.1⟩, he_ne.2⟩
    let q₁ : M₁.Dart := ⟨⟨M.φ (M.α e), hae_ne.1⟩, hae_ne.2⟩
    have hrc := M₁.restrictComp_eulerChar_of_two_comps hiso₁ h2c hχ₁ hp_sep
    set C := M₁.restrictComp q₀
    have hcard_lt : Fintype.card C.Dart < Fintype.card M.Dart := by
      have h1 : Fintype.card C.Dart ≤ Fintype.card M₁.Dart :=
        Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      have h2 : Fintype.card M₁.Dart + 2 = Fintype.card M.Dart := deleteEdge_card_dart M d₀
      omega
    have hαe_in : ∀ x : M.Dart, x ≠ d₀ ∧ x ≠ M.α d₀ ↔ x ≠ e ∧ x ≠ M.α e := fun x ↦ by
      rcases he_set with rfl | rfl; · exact Iff.rfl
      · rw [M.α_involution]; exact and_comm
    have hφe_ne : M.φ e ≠ e ∧ M.φ e ≠ M.α e := (hαe_in (M.φ e)).mp he_ne
    have hφae_ne : M.φ (M.α e) ≠ e ∧ M.φ (M.α e) ≠ M.α e := (hαe_in (M.φ (M.α e))).mp hae_ne
    have hdel_φ_ne : ∀ x : M₁.Dart, M.φ x.1.1 ≠ e → M.φ x.1.1 ≠ M.α e →
        (M₁.φ x).1.1 = M.φ x.1.1 := fun x h1 h2 ↦ by
      rcases he_set with he | he
      · rw [he] at h1 h2; exact deleteEdge_φ_eq_of_ne M d₀ x h1 h2
      · rw [he, M.α_involution] at h2; rw [he] at h1; exact deleteEdge_φ_eq_of_ne M d₀ x h2 h1
    have hdel_φ_ae : ∀ x : M₁.Dart, M.φ x.1.1 = M.α e → (M₁.φ x).1.1 = M.φ e := fun x h ↦ by
      rcases he_set with he | he
      · rw [he] at h ⊢; exact deleteEdge_φ_of_eq_ad M d₀ x h (he ▸ hφe_ne.1)
      · rw [he, M.α_involution] at h; rw [he]
        exact deleteEdge_φ_of_eq_d M d₀ x h (by rw [he] at hφe_ne; exact hφe_ne.1)
    have hM₁_φ_sc : ∀ u v : M₁.Dart, faceOf M u.1.1 ≠ faceOf M e →
        M.φ.SameCycle u.1.1 v.1.1 → M₁.φ.SameCycle u v := fun u v hu hsc_uv ↦ by
      have hpow : ∀ k : ℕ, ((M₁.φ ^ k) u).1.1 = (M.φ ^ k) u.1.1 := fun k ↦ by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, ← ih]
          exact hdel_φ_ne _ (fun h ↦ hu (by rw [← h, faceOf_φ, ih, faceOf_pow_φ]))
            (fun h ↦ hu (by rw [← hself_e, ← h, faceOf_φ, ih, faceOf_pow_φ]))
      rcases (sameCycle_iff_exists_nat_pow M.φ u.1.1 v.1.1).mp hsc_uv with ⟨k, hk⟩
      exact (sameCycle_iff_exists_nat_pow M₁.φ u v).mpr
        ⟨k, Subtype.ext (Subtype.ext ((hpow k).trans hk))⟩
    have hx_not_e : ∀ x : C.Dart, M.φ x.1.1.1 ≠ e := fun x hx ↦ by
      have hαx : M.σ (M.α x.1.1.1) = e := by rwa [CombMap.φ_apply] at hx
      have hsc_q1 : M.σ.SameCycle (M.α x.1.1.1) q₁.1.1 := by
        have h1 : M.σ.SameCycle (M.α x.1.1.1) (M.σ (M.σ (M.α x.1.1.1))) :=
          (sameCycle_iff_exists_nat_pow M.σ _ _).mpr ⟨2, by rw [pow_succ', pow_one]; rfl⟩
        rwa [hαx, ← M.α_involution e, ← CombMap.φ_apply] at h1
      exact hp_sep (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ x.2)
        (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel x.1 (M₁.α x.1) (Or.inl rfl))
          (hM₁_σ (M₁.α x.1) q₁ hsc_q1)))
    have hx_not_ext : ∀ x : C.Dart, faceOf M x.1.1.1 ≠ fExt := fun x hx ↦
      hp_sep (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ x.2)
        (Relation.EqvGen.trans _ _ _ (comp_of_sameCycle_φ M₁
          (hM₁_φ_sc dExt₁ x.1 (hdExt.symm ▸ hfe.symm)
            ((faceOf_eq_iff M dExt x.1.1.1).mp (hdExt.trans hx.symm))).symm) hExt_other))
    have hx_not_vBad : ∀ x : C.Dart, some (vertOf M x.1.1.1) ≠ vBadOpt := fun x hvb ↦ by
      cases hvopt : vBadOpt with
      | none => rw [hvopt] at hvb; cases hvb
      | some vb =>
        rw [hvopt] at hvb
        have hφdExt_ext : faceOf M (M.φ dExt) = fExt := (faceOf_φ M dExt).trans hdExt
        let φdExt₁ : M₁.Dart := ⟨⟨M.φ dExt, fun h ↦ hf₀ (h ▸ hφdExt_ext)⟩,
          fun h ↦ hf₀ (hself.symm.trans (h ▸ hφdExt_ext))⟩
        have hr_φ : M₁.compSetoid.r φdExt₁ dExt₁ := comp_of_sameCycle_φ M₁
          (hM₁_φ_sc dExt₁ φdExt₁ (hdExt.symm ▸ hfe.symm)
            ((sameCycle_iff_exists_nat_pow M.φ dExt _).mpr ⟨1, by rw [pow_one]⟩)).symm
        exact hp_sep (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ x.2)
          (Relation.EqvGen.trans _ _ _
            (hM₁_σ x.1 φdExt₁ (hvBad_ext vb hvopt x.1.1.1 (Option.some.inj hvb)))
            (Relation.EqvGen.trans _ _ _ hr_φ hExt_other)))
    let yVal := M.φ⁻¹ (M.α e)
    have hy_φ : M.φ yVal = M.α e := M.φ.apply_symm_apply (M.α e)
    have hy_ne : yVal ≠ d₀ ∧ yVal ≠ M.α d₀ := (hαe_in yVal).mpr
      ⟨fun h ↦ hφe_ne.2 (h ▸ hy_φ), fun h ↦ hφae_ne.2 (h ▸ hy_φ)⟩
    let y₁ : M₁.Dart := ⟨⟨yVal, hy_ne.1⟩, hy_ne.2⟩
    have hy_in : M₁.compSetoid.r y₁ q₀ := by
      have h1 : M.σ.SameCycle (M.α yVal) (M.σ (M.σ (M.α yVal))) :=
        (sameCycle_iff_exists_nat_pow M.σ _ _).mpr ⟨2, by rw [pow_succ', pow_one]; rfl⟩
      rw [show M.σ (M.α yVal) = M.α e by rwa [← CombMap.φ_apply], ← CombMap.φ_apply] at h1
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel y₁ (M₁.α y₁) (Or.inl rfl))
        (hM₁_σ (M₁.α y₁) q₀ h1)
    let xBad : C.Dart := ⟨y₁, hy_in⟩
    have hCxBad : (C.φ xBad).1 = q₀ := Subtype.ext (Subtype.ext (hdel_φ_ae y₁ hy_φ))
    have hCφ_ne : ∀ x : C.Dart, x ≠ xBad → (C.φ x).1.1.1 = M.φ x.1.1.1 := fun x hx ↦
      hdel_φ_ne x.1 (hx_not_e x) fun heq ↦
        hx (Subtype.ext (Subtype.ext (Subtype.ext (M.φ.injective (heq.trans hy_φ.symm)))))
    have hCφ_face : ∀ x : C.Dart, faceOf M (C.φ x).1.1.1 = faceOf M x.1.1.1 := fun x ↦ by
      by_cases hx : x = xBad
      · subst hx; rw [hCxBad]
        exact (faceOf_φ M e).trans (hself_e.symm.trans (by rw [← hy_φ, faceOf_φ]))
      · rw [hCφ_ne x hx]; exact faceOf_φ M x.1.1.1
    let fExtC := faceOf C xBad
    have hfExtC_iff : ∀ x : C.Dart, faceOf C x = fExtC ↔ faceOf M x.1.1.1 = faceOf M e := by
      have hy_face : faceOf M yVal = faceOf M e := by rw [← faceOf_φ M yVal, hy_φ]; exact hself_e
      intro x; constructor
      · intro hx
        rcases (sameCycle_iff_exists_nat_pow C.φ x xBad).mp ((faceOf_eq_iff C x xBad).mp hx) with
          ⟨k, hxk⟩
        have hstep_f : ∀ m : ℕ, faceOf M ((C.φ ^ m) x).1.1.1 = faceOf M x.1.1.1 := fun m ↦ by
          induction m with
          | zero => rfl
          | succ m ihm => rw [pow_succ', Equiv.Perm.mul_apply, hCφ_face, ihm]
        exact (hstep_f k).symm.trans ((congrArg (fun u : C.Dart ↦ faceOf M u.1.1.1) hxk).trans
          hy_face)
      · intro hx
        rcases (sameCycle_iff_exists_nat_pow M.φ x.1.1.1 yVal).mp
            ((faceOf_eq_iff M x.1.1.1 yVal).mp (hx.trans hy_face.symm)) with ⟨k, hk⟩
        have hex : ∃ n ≤ k, (C.φ ^ n) x = xBad := by
          induction k with
          | zero => exact ⟨0, le_rfl, Subtype.ext (Subtype.ext (Subtype.ext hk))⟩
          | succ k _ =>
            by_cases hhit : ∃ n ≤ k, (C.φ ^ n) x = xBad
            · rcases hhit with ⟨n, hn, hEq⟩; exact ⟨n, by omega, hEq⟩
            · have hpow : ∀ n ≤ k + 1, ((C.φ ^ n) x).1.1.1 = (M.φ ^ n) x.1.1.1 := fun n ↦ by
                induction n with
                | zero => intro _; rfl
                | succ n ihn =>
                  intro hn; rw [pow_succ', Equiv.Perm.mul_apply,
                    hCφ_ne _ fun h ↦ hhit ⟨n, by omega, h⟩, ihn (by omega),
                    pow_succ', Equiv.Perm.mul_apply]
              exact ⟨k + 1, le_rfl,
                Subtype.ext (Subtype.ext (Subtype.ext ((hpow (k + 1) le_rfl).trans hk)))⟩
        rcases hex with ⟨n, _, hn⟩
        exact Quotient.sound ((sameCycle_iff_exists_nat_pow C.φ x xBad).mpr ⟨n, hn⟩)
    have hCσ_step_of_ne : ∀ z : C.Dart, vertOf C z ≠ vertOf C (C.φ xBad) →
        (C.σ z).1.1.1 = M.σ z.1.1.1 := fun z hz ↦ by
      have hne_ae : ¬ M.σ.SameCycle z.1.1.1 (M.α e) := fun hsc_ae ↦ by
        have hsc_q0 : M.σ.SameCycle z.1.1.1 q₀.1.1 := hsc_ae.trans
          ((sameCycle_iff_exists_nat_pow M.σ (M.α e) _).mpr ⟨1, by rw [pow_one]; rfl⟩)
        let ad : {w : M.Dart // w ≠ d₀} := ⟨M.α d₀, M.α_no_fix d₀⟩
        let eqv : M₁.Dart ≃ {u : {w : M.Dart // w ≠ d₀} // u ≠ ad} :=
          Equiv.subtypeEquivRight fun _ ↦
            ⟨fun h heq ↦ h (congrArg Subtype.val heq), fun h heq ↦ h (Subtype.ext heq)⟩
        have hpunc : (puncturePerm (puncturePerm M.σ d₀) ad).SameCycle (eqv z.1) (eqv q₀) := by
          rw [sameCycle_puncturePerm_iff, sameCycle_puncturePerm_iff]; exact hsc_q0
        rcases (sameCycle_iff_exists_nat_pow _ (eqv z.1) (eqv q₀)).mp hpunc with ⟨k, hk⟩
        have hpow : ∀ n, eqv ((C.σ ^ n) z).1 =
            ((puncturePerm (puncturePerm M.σ d₀) ad) ^ n) (eqv z.1) := fun n ↦ by
          induction n with
          | zero => rfl
          | succ n ihn =>
            rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, ← ihn]; rfl
        exact hz (Quotient.sound ((sameCycle_iff_exists_nat_pow C.σ z (C.φ xBad)).mpr
          ⟨k, Subtype.ext ((eqv.injective ((hpow k).trans hk)).trans hCxBad.symm)⟩))
      have hne_e : ¬ M.σ.SameCycle z.1.1.1 e := fun hsc_e ↦
        hp_sep (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ z.2)
          (hM₁_σ z.1 q₁ (hsc_e.trans ((sameCycle_iff_exists_nat_pow M.σ e _).mpr
            ⟨1, by rw [pow_one]; change M.σ e = M.φ (M.α e)
                   rw [CombMap.φ_apply, M.α_involution]⟩))))
      have hσ_ne_d : M.σ z.1.1.1 ≠ d₀ ∧ M.σ z.1.1.1 ≠ M.α d₀ := (hαe_in _).mpr
        ⟨fun h ↦ hne_e ((sameCycle_iff_exists_nat_pow M.σ z.1.1.1 e).mpr ⟨1, by simpa using h⟩),
         fun h ↦ hne_ae ((sameCycle_iff_exists_nat_pow M.σ z.1.1.1 _).mpr ⟨1, by simpa using h⟩)⟩
      change ((M.deleteEdge d₀).σ z.1).1.1 = M.σ z.1.1.1
      rw [deleteEdge_σ_val]; simp only [hσ_ne_d.1, hσ_ne_d.2, ↓reduceIte]
    have hC_vertDeg_eq : ∀ z : C.Dart, vertOf C z ≠ vertOf C (C.φ xBad) →
        vertDeg C (vertOf C z) = vertDeg M (vertOf M z.1.1.1) := fun z hz ↦ by
      rw [vertDeg_eq_cycleLen, vertDeg_eq_cycleLen]
      exact (same_orbit_of_agree_local M.σ C.σ (fun u : C.Dart ↦ u.1.1.1)
        (fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.ext h))) z.1.1.1 z rfl
        (fun k _ ↦ hCσ_step_of_ne ((C.σ ^ k) z) fun heq ↦ hz ((Quotient.sound
          ((sameCycle_iff_exists_nat_pow C.σ z _).mpr ⟨k, rfl⟩)).trans heq))).2
    have huntouched_C : ∀ x : C.Dart, faceOf C x ≠ fExtC →
        (∀ k : ℕ, ((C.φ ^ k) x).1.1.1 = (M.φ ^ k) x.1.1.1) ∧
        rawFaceWord C (fun u ↦ lbl u.1.1.1) x = rawFaceWord M lbl x.1.1.1 := fun x hx ↦ by
      have horb := same_orbit_of_agree_local M.φ C.φ (fun u : C.Dart ↦ u.1.1.1)
        (fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.ext h))) x.1.1.1 x rfl
        (fun k _ ↦ hCφ_ne _ (fun h ↦ hx ((faceOf_pow_φ C k x).symm.trans (by rw [h]))))
      refine ⟨horb.1, List.ext_getElem (by simp [horb.2]) fun i hi _ ↦ ?_⟩
      rw [rawFaceWord_getElem, rawFaceWord_getElem, horb.1 i]
    obtain ⟨a₀, ha₀, r₀, hr₀, hsub₀⟩ := sub_int (faceOf M e) hfe
    set W₀ := rawFaceWord M lbl a₀
    let kExt : C.Dart → ℕ := fun z ↦
      if hz : faceOf C z = fExtC then
        (Nat.find ((sameCycle_iff_exists_nat_pow M.φ a₀ z.1.1.1).mp
          ((faceOf_eq_iff M a₀ z.1.1.1).mp (ha₀.trans ((hfExtC_iff z).mp hz).symm)))) %
            cycleLen M.φ a₀
      else 0
    have hkExt_spec : ∀ z : C.Dart, faceOf C z = fExtC → (M.φ ^ kExt z) a₀ = z.1.1.1 :=
      fun z hz ↦ by
        dsimp only [kExt]; simp only [hz, ↓reduceDIte]; rw [pow_mod_cycleLen]
        exact Nat.find_spec ((sameCycle_iff_exists_nat_pow M.φ a₀ z.1.1.1).mp
          ((faceOf_eq_iff M a₀ z.1.1.1).mp (ha₀.trans ((hfExtC_iff z).mp hz).symm)))
    have hcl_fExtC_lt : ∀ e₀ : C.Dart, faceOf C e₀ = fExtC →
        cycleLen C.φ e₀ < cycleLen M.φ a₀ := fun e₀ he₀ ↦ by
      rw [← cycleLen_of_sameCycle C.φ ((faceOf_eq_iff C xBad e₀).mp he₀.symm),
        cycleLen_of_sameCycle M.φ ((faceOf_eq_iff M a₀ e).mp ha₀)]
      let E_rest := Finset.univ.filter fun u : M.Dart ↦ faceOf M u = faceOf M e ∧ u ≠ e
      have hcard_le1 : cycleLen C.φ xBad ≤ E_rest.card := by
        have h1 : (Finset.univ : Finset (Fin (cycleLen C.φ xBad))).card ≤ E_rest.card :=
          Finset.card_le_card_of_injOn (fun i : Fin (cycleLen C.φ xBad) ↦ ((C.φ ^ i.1) xBad).1.1.1)
            (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (hfExtC_iff _).mp (faceOf_pow_φ C i.1 xBad),
              ((hαe_in _).mp ⟨((C.φ ^ i.1) xBad).1.1.2, ((C.φ ^ i.1) xBad).1.2⟩).1⟩)
            (fun i _ j _ hij ↦ pow_injOn_fin_cycleLen C.φ xBad
              (Subtype.ext (Subtype.ext (Subtype.ext hij))))
        simpa using h1
      have hsub_ss : E_rest ⊂ Finset.univ.filter (fun u : M.Dart ↦ faceOf M u = faceOf M e) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨fun u hu ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.1⟩, fun heq ↦
            (Finset.mem_filter.mp (heq ▸ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩ :
              e ∈ Finset.univ.filter (fun u : M.Dart ↦ faceOf M u = faceOf M e)))).2.2 rfl⟩
      have hcard_lt_orb := Finset.card_lt_card hsub_ss
      have horb_e : (Finset.univ.filter fun u : M.Dart ↦ faceOf M u = faceOf M e).card =
          cycleLen M.φ e := (cycleLen_eq_card_orbit M.φ e).symm
      omega
    have hext_pow_and_le : ∀ (e₀ : C.Dart), faceOf C e₀ = fExtC → ∀ (s : ℕ), 1 ≤ s →
        (∀ k : ℕ, k + 1 < s → (C.φ ^ k) e₀ ≠ xBad) →
        (∀ k : ℕ, k < s → ((C.φ ^ k) e₀).1.1.1 = (M.φ ^ k) e₀.1.1.1) ∧
          s ≤ cycleLen M.φ e₀.1.1.1 := fun e₀ he₀ s _ hno_xb ↦ by
      have hpow : ∀ k : ℕ, k < s → ((C.φ ^ k) e₀).1.1.1 = (M.φ ^ k) e₀.1.1.1 := fun k ↦ by
        induction k with
        | zero => intro _; rfl
        | succ k ih =>
          intro hk; rw [pow_succ', Equiv.Perm.mul_apply, hCφ_ne _ (hno_xb k hk), ih (by omega),
            pow_succ', Equiv.Perm.mul_apply]
      have hs_le_C : s ≤ cycleLen C.φ e₀ := by
        by_contra hgt
        rcases (sameCycle_iff_exists_nat_pow C.φ e₀ xBad).mp ((faceOf_eq_iff C e₀ xBad).mp he₀) with
          ⟨m, hm⟩
        have hr_lt := Nat.mod_lt m (cycleLen_pos C.φ e₀)
        exact hno_xb (m % cycleLen C.φ e₀) (by omega) (by rw [pow_mod_cycleLen, hm])
      have hcl_e0 : cycleLen M.φ e₀.1.1.1 = cycleLen M.φ a₀ :=
        (cycleLen_of_sameCycle M.φ
          ((faceOf_eq_iff M a₀ e₀.1.1.1).mp (ha₀.trans ((hfExtC_iff e₀).mp he₀).symm))).symm
      exact ⟨hpow, le_of_lt (lt_of_le_of_lt hs_le_C (hcl_e0 ▸ hcl_fExtC_lt e₀ he₀))⟩
    refine ⟨{
      M := C, hiso := M₁.restrictComp_isEmpty_iso q₀, hconn := M₁.restrictComp_numComps q₀
      hpl := hrc.1, fExt := fExtC, lbl := fun x ↦ lbl x.1.1.1, lbl_α := fun x ↦ lbl_α x.1.1.1
      xBad := xBad, hxBad_mem := rfl
      hdeg := fun z hz hfix ↦ hdeg z.1.1.1 (hx_not_vBad z)
        ((hCσ_step_of_ne z hz).symm.trans (congrArg (fun u : C.Dart ↦ u.1.1.1) hfix))
      sub_int := fun f hf ↦ by
        obtain ⟨x, hx⟩ := Quotient.exists_rep f; change faceOf C x = f at hx
        obtain ⟨a, ha, r, hr, hsub⟩ := sub_int (faceOf M x.1.1.1) (hx_not_ext x)
        rcases (sameCycle_iff_exists_nat_pow M.φ x.1.1.1 a).mp ((faceOf_eq_iff M _ _).mp ha.symm)
          with ⟨k, hk⟩
        let y := (C.φ ^ k) x
        have hy_val : y.1.1.1 = a := ((huntouched_C x (hx.symm ▸ hf)).1 k).trans hk
        have hy_f : faceOf C y = f := (faceOf_pow_φ C k x).trans hx
        exact ⟨y, hy_f, r, hr,
          ((huntouched_C y (hy_f.symm ▸ hf)).2.trans (by rw [hy_val])).symm ▸ hsub⟩
      rExt := r₀, hrExt := hr₀, WExt := W₀, hsub_ext := hsub₀, kExt := kExt
      ext_arc := fun e₀ he₀ s hs1 hno_xb ↦ by
        obtain ⟨hpow, hs_le⟩ := hext_pow_and_le e₀ he₀ s hs1 hno_xb
        have harc_eq : rawArcWord C (fun u ↦ lbl u.1.1.1) e₀ s = rawArcWord M lbl e₀.1.1.1 s :=
          List.ext_getElem (by simp) fun k hk _ ↦ by
            rw [rawArcWord_getElem, rawArcWord_getElem, hpow k (by simpa using hk)]
        rw [harc_eq, ← rawFaceWord_pow M lbl a₀ (kExt e₀), hkExt_spec e₀ he₀]
        exact rawArcWord_prefix_rawFaceWord M lbl e₀.1.1.1 hs_le
      hdeg2_int := fun x hx hv_ne hdeg2 ↦ by
        have hx_step : (C.φ x).1.1.1 = M.φ x.1.1.1 := hCφ_ne x (fun h ↦ hx (by rw [h]))
        rw [hx_step]
        exact hdeg2_int x.1.1.1 (hx_not_ext x) (hx_step ▸ hx_not_vBad (C.φ x))
          (by rw [← hx_step, ← hC_vertDeg_eq (C.φ x) hv_ne]; exact hdeg2)
      hno_cancel_int := fun x hf₁ hf₂ hne ↦ by
        have hneM : faceOf M x.1.1.1 ≠ faceOf M (M.α x.1.1.1) := fun heq ↦
          hne (Quotient.sound ((M₁.restrictComp_φ_sameCycle q₀ x (C.α x)).mpr
            (hM₁_φ_sc x.1 (C.α x).1 (fun h ↦ hf₁ ((hfExtC_iff x).mpr h))
              ((faceOf_eq_iff M _ _).mp heq))))
        rw [(huntouched_C x hf₁).2, (huntouched_C (C.φ (C.α x)) (by rw [faceOf_φ]; exact hf₂)).2,
          hCφ_ne (C.α x) (fun h ↦ hf₂ (by rw [h]))]
        exact hno_cancel_int x.1.1.1 (hx_not_ext x) (hx_not_ext (C.α x)) hneM
      hno_cancel_ext := fun a s hs1 ha_int he₀_ext hno_xb hlast_eq ↦ by
        set e₀ := C.α ((C.φ ^ (s - 1)) a)
        obtain ⟨hpow_e₀, _⟩ := hext_pow_and_le e₀ he₀_ext s hs1 hno_xb
        have he₀_last : (M.φ ^ (s - 1)) e₀.1.1.1 = M.α a.1.1.1 := by
          rw [← hpow_e₀ (s - 1) (by omega), hlast_eq]; rfl
        have hrot_s : rotList (kExt e₀ + s) W₀ = rawFaceWord M lbl (M.φ (M.α a.1.1.1)) := by
          rw [← rawFaceWord_pow M lbl a₀ (kExt e₀ + s),
            show kExt e₀ + s = 1 + ((s - 1) + kExt e₀) by omega,
            pow_add, pow_add, pow_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
            hkExt_spec e₀ he₀_ext, he₀_last]
        have hneM : faceOf M a.1.1.1 ≠ faceOf M (M.α a.1.1.1) := by
          have h1 : faceOf M (M.α a.1.1.1) = faceOf M e :=
            (hfExtC_iff (C.α a)).mp (by rw [← hlast_eq, faceOf_pow_φ]; exact he₀_ext)
          rw [h1]; exact fun h ↦ ha_int ((hfExtC_iff a).mpr h)
        rw [(huntouched_C a ha_int).2, hrot_s]
        exact hno_cancel_int a.1.1.1 (hx_not_ext a) (hx_not_ext (C.α a)) hneM }, hcard_lt⟩
  rcases hcover dExt₁ with h1 | h2
  · have hφ1' : M.φ (M.α (M.α d₀)) ≠ d₀ ∧ M.φ (M.α (M.α d₀)) ≠ M.α d₀ := by
      rw [M.α_involution]; exact hφ1
    have hα2 : (⟨⟨M.φ (M.α (M.α d₀)), hφ1'.1⟩, hφ1'.2⟩ : M₁.Dart) = ⟨⟨M.φ d₀, hφ1.1⟩, hφ1.2⟩ :=
      Subtype.ext (Subtype.ext (by dsimp only; rw [M.α_involution]))
    exact build_bubble (M.α d₀) (hself.symm ▸ hf₀) (by rw [M.α_involution]; exact hself.symm)
      hφ2 hφ1' (Or.inr rfl) (fun h ↦ hsep (Relation.EqvGen.symm _ _ (by rwa [hα2] at h)))
      (by rwa [hα2])
  · exact build_bubble d₀ hf₀ hself hφ1 hφ2 (Or.inl rfl) hsep h2

/-- No `FPInteriorBubble R` can exist when `SatisfiesSmallCanc 6 R`. -/
private lemma not_fpInteriorBubble {R : Set (CoprodI H)} (hsc : SatisfiesSmallCanc 6 R) :
    ∀ (n : ℕ) (B : FPInteriorBubble R), Fintype.card B.M.Dart = n → False := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro B hcard; classical
    set vBad := vertOf B.M (B.M.φ B.xBad)
    have hvBad_αxBad : vertOf B.M (B.M.α B.xBad) = vBad := by
      dsimp only [vBad]; rw [CombMap.φ_apply]; exact (vertOf_σ B.M (B.M.α B.xBad)).symm
    have hσ_int : ∀ x : B.M.Dart, faceOf B.M x ≠ B.fExt → B.M.σ (B.M.α x) ≠ B.M.α x := by
      intro x hx hfix
      by_cases hv : vertOf B.M (B.M.α x) = vBad
      · rcases (sameCycle_iff_exists_nat_pow B.M.σ (B.M.α x) (B.M.φ B.xBad)).mp
            ((vertOf_eq_iff B.M _ _).mp hv) with ⟨k, hk⟩
        have hpow_fix : ∀ m : ℕ, (B.M.σ ^ m) (B.M.α x) = B.M.α x := fun m ↦ by
          induction m with
          | zero => rfl
          | succ m ihm => rw [pow_succ', Equiv.Perm.mul_apply, ihm, hfix]
        have heq_xb : B.M.α x = B.M.φ B.xBad := (hpow_fix k).symm.trans hk
        have hφx : B.M.φ x = B.M.α x := by rw [CombMap.φ_apply]; exact hfix
        exact hx ((by rw [← hφx, faceOf_φ] : faceOf B.M (B.M.α x) = faceOf B.M x).symm.trans
          (by rw [heq_xb, faceOf_φ]; exact B.hxBad_mem))
      · exact B.hdeg (B.M.α x) hv hfix
    have hno_self : ∀ d : B.M.Dart, faceOf B.M d ≠ B.fExt →
        faceOf B.M (B.M.α d) ≠ faceOf B.M d := fun d hf hself ↦ by
      have hσ_d : B.M.σ d ≠ d := by
        have h1 := hσ_int (B.M.α d) (hself.symm ▸ hf); rwa [B.M.α_involution] at h1
      obtain ⟨B', hlt⟩ := shrink_fpInteriorBubble B.M B.hiso B.hconn B.hpl B.fExt B.lbl B.lbl_α
        B.xBad B.hxBad_mem (some vBad)
        (fun v hv z hz ↦
          (vertOf_eq_iff B.M z (B.M.φ B.xBad)).mp (hz.trans (Option.some.inj hv).symm))
        (fun x hx ↦ B.hdeg x fun h ↦ hx (congrArg some h)) B.sub_int
        (fun x hx hv h2 ↦ B.hdeg2_int x hx (fun h ↦ hv (congrArg some h)) h2)
        B.hno_cancel_int d hf hself hσ_d (hσ_int d hf)
      exact ih _ (hcard ▸ hlt) B' rfl
    obtain ⟨g, hg, hb5⟩ := exists_face_le_five_of_at_most_one_deg_one B.M B.hiso B.hpl B.fExt
      (some vBad) fun v hv ↦ Quotient.inductionOn v (fun d hd ↦
        two_le_vertDeg_of_σ_ne B.M d (B.hdeg d fun h ↦ hd (congrArg some h))) hv
    obtain ⟨d₀, hd₀, r₁, hr₁, hsub₁⟩ := B.sub_int g hg
    set L := cycleLen B.M.φ d₀
    have hL_pos : 0 < L := cycleLen_pos B.M.φ d₀
    have hσ_g : ∀ x : B.M.Dart, faceOf B.M x = g → B.M.σ (B.M.α x) ≠ B.M.α x :=
      fun x hx ↦ hσ_int x (hx.symm ▸ hg)
    let isCut : B.M.Dart → Prop := fun d ↦ 3 ≤ vertDeg B.M (vertOf B.M d) ∨ vertOf B.M d = vBad
    let S : Finset (Fin L) := Finset.univ.filter (fun i ↦ isCut ((B.M.φ ^ i.1) d₀))
    have hSne : S.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hno_cut : ∀ x : B.M.Dart, faceOf B.M x = g → ¬ isCut x := fun x hx ↦ by
        rcases (sameCycle_iff_exists_nat_pow B.M.φ d₀ x).mp
            ((faceOf_eq_iff B.M d₀ x).mp (hd₀.trans hx.symm)) with ⟨k, hk⟩
        have hnot : (⟨k % L, Nat.mod_lt k hL_pos⟩ : Fin L) ∉ S := hempty ▸ Finset.notMem_empty _
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        rwa [pow_mod_cycleLen, hk] at hnot
      have hdeg2 : ∀ x : B.M.Dart, faceOf B.M x = faceOf B.M d₀ →
          vertDeg B.M (vertOf B.M x) = 2 := fun x hx ↦
        vertDeg_eq_two_of_not_three_le B.M (hx.trans hd₀) hσ_g
          fun h ↦ hno_cut x (hx.trans hd₀) (Or.inl h)
      have h2f := all_deg_two_two_faces_fp B.M B.hiso B.hconn d₀ hdeg2
        (fun x hx ↦ hσ_g x (hx.trans hd₀))
      have hxBad_opp := (h2f.2 B.xBad).resolve_left (by rw [B.hxBad_mem, hd₀]; exact hg.symm)
      exact hno_cut (B.M.α B.xBad) ((h2f.1 B.xBad hxBad_opp).trans hd₀) (Or.inr hvBad_αxBad)
    have hScard : S.card ≤ 6 := by
      let S₁ : Finset (Fin L) :=
        Finset.univ.filter (fun i ↦ 3 ≤ vertDeg B.M (vertOf B.M ((B.M.φ ^ i.1) d₀)))
      have hS₁ : S₁.card ≤ branchCard B.M g := card_filter_branch_le_branchCard B.M d₀ g hd₀
      by_cases hv3 : 3 ≤ vertDeg B.M vBad
      · have hle := Finset.card_le_card (show S ⊆ S₁ from fun i hi ↦ by
          simp only [S, S₁, isCut, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact hi.elim id fun hv ↦ hv.symm ▸ hv3)
        omega
      · let S₂ : Finset (Fin L) :=
          Finset.univ.filter (fun i ↦ vertOf B.M ((B.M.φ ^ i.1) d₀) = vBad)
        have hS₂_le1 : S₂.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj ↦ by
          have hcl_le2 : cycleLen B.M.σ (B.M.φ B.xBad) ≤ 2 := by
            have h := vertDeg_eq_cycleLen B.M (B.M.φ B.xBad)
            change vertDeg B.M vBad = _ at h; omega
          have hmem_vBad : ∀ z : B.M.Dart, vertOf B.M z = vBad → faceOf B.M z = g →
              z = B.M.σ (B.M.φ B.xBad) := fun z hz hzg ↦ by
            rcases (sameCycle_iff_exists_nat_pow B.M.σ (B.M.φ B.xBad) z).mp
                ((vertOf_eq_iff B.M _ _).mp hz.symm) with ⟨k, hk⟩
            have hrem_lt := Nat.mod_lt k (cycleLen_pos B.M.σ (B.M.φ B.xBad))
            have hzr : (B.M.σ ^ (k % cycleLen B.M.σ (B.M.φ B.xBad))) (B.M.φ B.xBad) = z := by
              rw [pow_mod_cycleLen, hk]
            rcases (by omega : k % cycleLen B.M.σ (B.M.φ B.xBad) = 0 ∨
                k % cycleLen B.M.σ (B.M.φ B.xBad) = 1) with hr0 | hr1
            · rw [hr0, pow_zero, Equiv.Perm.coe_one, id_eq] at hzr
              exact False.elim (hg (hzg.symm.trans (by rw [← hzr, faceOf_φ]; exact B.hxBad_mem)))
            · rw [hr1, pow_one] at hzr; exact hzr.symm
          exact pow_injOn_fin_cycleLen B.M.φ d₀
            ((hmem_vBad _ (Finset.mem_filter.mp hi).2 ((faceOf_pow_φ B.M i.1 d₀).trans hd₀)).trans
             (hmem_vBad _ (Finset.mem_filter.mp hj).2 ((faceOf_pow_φ B.M j.1 d₀).trans hd₀)).symm)
        have hle := (Finset.card_le_card (show S ⊆ S₁ ∪ S₂ from fun i hi ↦ by
          simp only [S, S₁, S₂, isCut, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_union] at hi ⊢; exact hi)).trans (Finset.card_union_le S₁ S₂)
        omega
    obtain ⟨starts, lens, _, hlen_pos, hsum, hnot_cut, _⟩ :=
      cycle_cut_partition_fp B.M.φ d₀ isCut hSne
    have hsum_L : ∑ r : Fin S.card, lens r = L := hsum
    have harc_lt : ∀ r : Fin S.card, 6 * lens r < L := fun r ↦ by
      set s := lens r; have hs_pos : 1 ≤ s := hlen_pos r
      set a := (B.M.φ ^ starts r) d₀
      have ha_mem : faceOf B.M a = g := (faceOf_pow_φ B.M (starts r) d₀).trans hd₀
      have hdeg2_r : ∀ j : ℕ, 1 ≤ j → j < s →
          vertDeg B.M (vertOf B.M ((B.M.φ ^ j) a)) = 2 := fun j hj1 hj ↦
        vertDeg_eq_two_of_not_three_le B.M ((faceOf_pow_φ B.M j a).trans ha_mem) hσ_g
          fun h ↦ hnot_cut r j hj1 hj (Or.inl h)
      have hs_le_L : s ≤ L :=
        hsum_L ▸ Finset.single_le_sum (f := lens) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
      have hred_r : ∀ j : ℕ, j + 1 < s →
          (B.lbl ((B.M.φ ^ j) a)).1 ≠ (B.lbl (B.M.φ ((B.M.φ ^ j) a))).1 := fun j hj_s ↦ by
        have hstep_pow : (B.M.φ ^ (j + 1)) a = B.M.φ ((B.M.φ ^ j) a) := by
          rw [pow_succ', Equiv.Perm.mul_apply]
        exact B.hdeg2_int ((B.M.φ ^ j) a) ((faceOf_pow_φ B.M j a).trans ha_mem ▸ hg)
          (hstep_pow ▸ fun h ↦ hnot_cut r (j + 1) (by omega) hj_s (Or.inr h))
          (hstep_pow ▸ hdeg2_r (j + 1) (by omega) hj_s)
      by_cases hfe : faceOf B.M (B.M.α a) = B.fExt
      · have hopp := pure_arc_opp_steps_fp B.M a s
          (fun j _ _ ↦ hσ_g _ ((faceOf_pow_φ B.M (j - 1) a).trans ha_mem)) hdeg2_r
        set e₀ := B.M.α ((B.M.φ ^ (s - 1)) a)
        have he₀_ext : faceOf B.M e₀ = B.fExt := (hopp.2.2 (s - 1) (by omega)).trans hfe
        have hne_bad : ∀ k : ℕ, k + 1 < s → (B.M.φ ^ k) e₀ ≠ B.xBad := fun k hk hEq ↦ by
          rw [hopp.2.1 k (by omega)] at hEq
          exact hnot_cut r (s - 1 - k) (by omega) (by omega)
            (Or.inr (by rw [← B.M.α_involution ((B.M.φ ^ (s - 1 - k)) a), hEq]; exact hvBad_αxBad))
        exact pure_arc_lt_cycleLen_of_opp_prefix hsc B.M B.lbl B.lbl_α hr₁ hsub₁
          (fun x hx ↦ hσ_g x (hx.trans hd₀)) hs_pos hs_le_L hdeg2_r hred_r B.hrExt B.hsub_ext
          (B.kExt e₀) (B.ext_arc e₀ he₀_ext s hs_pos hne_bad)
          (B.hno_cancel_ext a s hs_pos (ha_mem.symm ▸ hg) he₀_ext hne_bad
            (by simpa using hopp.2.1 (s - 1) (by omega)))
      · obtain ⟨a₂, ha₂, r₂, hr₂, hsub₂⟩ := B.sub_int (faceOf B.M (B.M.α a)) hfe
        exact pure_int_arc_lt_cycleLen hsc B.M B.lbl B.lbl_α hr₁ hsub₁
          (fun x hx ↦ hσ_g x (hx.trans hd₀)) hs_pos hs_le_L hdeg2_r hred_r ha₂ hr₂ hsub₂
          (B.hno_cancel_int a (ha_mem.symm ▸ hg) hfe fun h ↦ hno_self a (ha_mem.symm ▸ hg) h.symm)
    have hsum_lt : ∑ r : Fin S.card, 6 * lens r < ∑ r : Fin S.card, (fun _ ↦ L) r :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr
        ⟨⟨0, Finset.card_pos.mpr hSne⟩⟩) fun r _ ↦ harc_lt r
    rw [← Finset.mul_sum, hsum_L, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at hsum_lt
    have hSc := Nat.mul_le_mul_right L hScard; omega

/-- **No Interior Self-Gluing**: in a minimal short free-product diagram over a `C'(1/6)` relator
set `R`, no interior face has a self-glued edge (`faceOf D.M (D.M.α d) ≠ faceOf D.M d`). -/
theorem FreeProdDiagram.IsMinimalShort.no_interior_self_gluing {R : Set (CoprodI H)}
    (hsc : SatisfiesSmallCanc 6 R) {D : FreeProdDiagram R} (hmin : D.IsMinimalShort)
    {d : D.M.Dart} (hf : faceOf D.M d ≠ D.fExt) :
    faceOf D.M (D.M.α d) ≠ faceOf D.M d := fun hself ↦ by
  have hsym := hsc.1
  have hlen2 : ∀ r ∈ R, 2 ≤ wordLen r := fun r hr ↦ by have := hsc.2.1 r hr; omega
  obtain ⟨B, _⟩ := shrink_fpInteriorBubble D.M D.hiso D.hconn D.hpl D.fExt D.lbl D.lbl_α
    D.dStart D.dStart_mem none (fun _ h ↦ by cases h) (fun x _ ↦ hmin.σ_ne_self x)
    (fun f hfe ↦ (hmin.isRFace_of_ne_fExt hsym hfe).2)
    (fun x hx _ h2 ↦ hmin.no_degTwo_same_factor hsym hx h2)
    (fun x hf₁ hf₂ hne ↦ hmin.no_cancelling_rfaces hsym hlen2 hf₁ hf₂ hne)
    d hf hself (hmin.σ_ne_self d) (hmin.σ_ne_self (D.M.α d))
  exact not_fpInteriorBubble hsc _ B rfl

end NoInteriorSelfGluing

section LyndonSchupp

variable {I : Type*} {H : I → Type*} [∀ i, Group (H i)]

/-- **Greendlinger Short-Word Bound over Free Products**: if `R` satisfies $C'(1/6)$, then every
non-identity element `w ∈ Subgroup.normalClosure R` has reduced word length `3 ≤ wordLen w`. -/
theorem three_le_wordLen_of_mem_normalClosure {R : Set (CoprodI H)}
    (hsc : SatisfiesSmallCanc 6 R) {w : CoprodI H}
    (hw : w ∈ Subgroup.normalClosure R) (hw1 : w ≠ 1) :
    3 ≤ wordLen w := by
  classical
  by_contra hlt3
  have hsym := hsc.1
  have hlen2 : ∀ r ∈ R, 2 ≤ wordLen r := fun r hr ↦ by have := hsc.2.1 r hr; omega
  obtain ⟨u, hcr_u, hlen_u⟩ := exists_isCyclicallyReduced_conj w
  set w₀ := u * w * u⁻¹
  have hw₀_ne1 : w₀ ≠ 1 := fun h1 ↦ hw1 (by
    have hc : u⁻¹ * w₀ * u = w := by dsimp only [w₀]; group
    rw [← hc, h1]; simp)
  have hw₀_le2 : wordLen w₀ ≤ 2 := by omega
  obtain ⟨D, hmin, _⟩ := exists_minimalShort_freeProdDiagram hsym hlen2
    (Subgroup.normalClosure_normal.conj_mem w hw u) hw₀_ne1 hcr_u hw₀_le2
  obtain ⟨g, hg, hb5⟩ := exists_face_le_five_of_at_most_one_deg_one D.M D.hiso D.hpl D.fExt
    none fun v _ ↦ hmin.two_le_vertDeg v
  obtain ⟨d₀, hd₀, r₁, hr₁, hsub₁⟩ := (hmin.isRFace_of_ne_fExt hsym hg).2
  set L := cycleLen D.M.φ d₀
  have hL_pos : 0 < L := cycleLen_pos D.M.φ d₀
  have hL_ge7 : 7 ≤ L := by
    have := hsc.2.1 r₁ hr₁; have := hsub₁.wordLen_le; have := D.faceWord_length d₀; omega
  set E_set := Finset.univ.filter fun d : D.M.Dart ↦ faceOf D.M d = D.fExt
  have hExt_card_le2 : E_set.card ≤ 2 := by
    have h1 : E_set.card = cycleLen D.M.φ D.dStart := by
      dsimp only [E_set]; simp only [← D.dStart_mem]; exact (cycleLen_eq_card_orbit D.M.φ _).symm
    have := D.boundaryWord_length; have := hmin.1.2.1; omega
  have hint_arc_lt : ∀ (k₀ s : ℕ), 1 ≤ s → s ≤ L →
      (∀ j : ℕ, 1 ≤ j → j < s → vertDeg D.M (vertOf D.M ((D.M.φ ^ j) ((D.M.φ ^ k₀) d₀))) = 2) →
      faceOf D.M (D.M.α ((D.M.φ ^ k₀) d₀)) ≠ D.fExt → 6 * s < L := by
    intro k₀ s hs_pos hs_le hdeg2_s hfe
    obtain ⟨a₂, ha₂, r₂, hr₂, hsub₂⟩ := (hmin.isRFace_of_ne_fExt hsym hfe).2
    have ha_int : faceOf D.M ((D.M.φ ^ k₀) d₀) ≠ D.fExt :=
      ((faceOf_pow_φ D.M k₀ d₀).trans hd₀).symm ▸ hg
    exact pure_int_arc_lt_cycleLen hsc D.M D.lbl D.lbl_α hr₁ hsub₁
      (fun x _ ↦ hmin.σ_ne_self _) hs_pos hs_le hdeg2_s
      (fun j hj_s ↦ by
        have hstep : (D.M.φ ^ (j + 1)) ((D.M.φ ^ k₀) d₀) =
            D.M.φ ((D.M.φ ^ j) ((D.M.φ ^ k₀) d₀)) := by rw [pow_succ', Equiv.Perm.mul_apply]
        exact hmin.no_degTwo_same_factor hsym
          (((faceOf_pow_φ D.M j _).trans ((faceOf_pow_φ D.M k₀ d₀).trans hd₀)).symm ▸ hg)
          (hstep ▸ hdeg2_s (j + 1) (by omega) hj_s))
      ha₂ hr₂ hsub₂ (hmin.no_cancelling_rfaces hsym hlen2 ha_int hfe
        fun h ↦ hmin.no_interior_self_gluing hsc ha_int h.symm)
  let isBranch : D.M.Dart → Prop := fun d ↦ 3 ≤ vertDeg D.M (vertOf D.M d)
  let S : Finset (Fin L) := Finset.univ.filter (fun i ↦ isBranch ((D.M.φ ^ i.1) d₀))
  have hScard_le : S.card ≤ branchCard D.M g := card_filter_branch_le_branchCard D.M d₀ g hd₀
  by_cases hSne : S.Nonempty
  · obtain ⟨starts, lens, _, hlen_pos, hsum, hnot_cut, hinj⟩ :=
      cycle_cut_partition_fp D.M.φ d₀ isBranch hSne
    have hsum_L : ∑ r : Fin S.card, lens r = L := hsum
    have hm_le5 : S.card ≤ 5 := hScard_le.trans hb5
    have hdeg2_arc : ∀ (r : Fin S.card) (j : ℕ), 1 ≤ j → j < lens r →
        vertDeg D.M (vertOf D.M ((D.M.φ ^ j) ((D.M.φ ^ starts r) d₀))) = 2 := fun r j hj1 hj ↦ by
      have := hnot_cut r j hj1 hj
      have := hmin.two_le_vertDeg (vertOf D.M ((D.M.φ ^ j) ((D.M.φ ^ starts r) d₀))); omega
    let I_ext : Finset (Fin S.card) :=
      Finset.univ.filter fun r ↦ faceOf D.M (D.M.α ((D.M.φ ^ starts r) d₀)) = D.fExt
    let I_int : Finset (Fin S.card) :=
      Finset.univ.filter fun r ↦ faceOf D.M (D.M.α ((D.M.φ ^ starts r) d₀)) ≠ D.fExt
    have hunion : (Finset.univ : Finset (Fin S.card)) = I_ext ∪ I_int := by
      ext r; simp only [I_ext, I_int, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
        true_and, true_iff]; exact em _
    have hdisj : Disjoint I_ext I_int := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hcard_part : S.card = I_ext.card + I_int.card := by
      have h1 := congrArg Finset.card hunion
      rwa [Finset.card_univ, Fintype.card_fin, Finset.card_union_of_disjoint hdisj] at h1
    have hsum_split : (∑ r ∈ I_ext, lens r) + (∑ r ∈ I_int, lens r) = L := by
      rw [← Finset.sum_union hdisj, ← hunion, hsum_L]
    have hint_le : ∀ r ∈ I_int, 6 * lens r ≤ L - 1 := fun r hr ↦ by
      have hs_le : lens r ≤ L :=
        hsum_L ▸ Finset.single_le_sum (f := lens) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
      have := hint_arc_lt (starts r) (lens r) (hlen_pos r) hs_le (hdeg2_arc r)
        (Finset.mem_filter.mp hr).2
      omega
    have hsum_ext_le2 : ∑ r ∈ I_ext, lens r ≤ 2 := by
      let S_sigma := I_ext.sigma fun r ↦ Finset.univ (α := Fin (lens r))
      have hcard_sig : S_sigma.card = ∑ r ∈ I_ext, lens r := by simp [S_sigma]
      have hle_E : S_sigma.card ≤ E_set.card := Finset.card_le_card_of_injOn
        (fun p : Σ r : Fin S.card, Fin (lens r) ↦
          D.M.α ((D.M.φ ^ p.2.1) ((D.M.φ ^ starts p.1) d₀)))
        (fun p hp ↦ by
          have hopp := pure_arc_opp_steps_fp D.M ((D.M.φ ^ starts p.1) d₀) (lens p.1)
            (fun _ _ _ ↦ hmin.σ_ne_self _) (hdeg2_arc p.1)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hopp.2.2 p.2.1 p.2.2).trans (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).1).2⟩)
        (fun p₁ _ p₂ _ heq ↦ by
          obtain ⟨hr_eq, hj_eq⟩ := hinj p₁.1 p₂.1 p₁.2.1 p₂.2.1 p₁.2.2 p₂.2.2 (D.M.α.injective heq)
          rcases p₁ with ⟨r₁, j₁⟩; rcases p₂ with ⟨r₂, j₂⟩
          dsimp only at hr_eq hj_eq; subst hr_eq; exact Sigma.ext rfl (heq_of_eq (Fin.ext hj_eq)))
      omega
    have h6_int : 6 * (∑ r ∈ I_int, lens r) ≤ I_int.card * (L - 1) := by
      calc 6 * ∑ r ∈ I_int, lens r = ∑ r ∈ I_int, 6 * lens r := Finset.mul_sum _ _ _
        _ ≤ ∑ r ∈ I_int, (fun _ ↦ L - 1) r := Finset.sum_le_sum hint_le
        _ = I_int.card * (L - 1) := by simp
    by_cases hExt_empty : I_ext = ∅
    · have hI_int_card : I_int.card ≤ 5 := by
        rw [hExt_empty, Finset.card_empty, zero_add] at hcard_part; omega
      have hsum_ext0 : ∑ r ∈ I_ext, lens r = 0 := by rw [hExt_empty]; simp
      have := Nat.mul_le_mul_right (L - 1) hI_int_card; omega
    · have hExt_pos : 1 ≤ I_ext.card :=
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hExt_empty)
      have hI_int_le4 : I_int.card ≤ 4 := by omega
      have := Nat.mul_le_mul_right (L - 1) hI_int_le4; omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    have hdeg2_all : ∀ j : ℕ, 1 ≤ j → j < L →
        vertDeg D.M (vertOf D.M ((D.M.φ ^ j) d₀)) = 2 := fun j _ hj ↦ by
      have hnot : (⟨j, hj⟩ : Fin L) ∉ S := hSne ▸ Finset.notMem_empty _
      simp only [S, isBranch, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      have := hmin.two_le_vertDeg (vertOf D.M ((D.M.φ ^ j) d₀)); omega
    by_cases hfe : faceOf D.M (D.M.α d₀) = D.fExt
    · have hopp := pure_arc_opp_steps_fp D.M d₀ L (fun _ _ _ ↦ hmin.σ_ne_self _) hdeg2_all
      have hL_le_E : L ≤ E_set.card := by
        have h1 : (Finset.univ : Finset (Fin L)).card ≤ E_set.card :=
          Finset.card_le_card_of_injOn (fun j : Fin L ↦ D.M.α ((D.M.φ ^ j.1) d₀))
            (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hopp.2.2 j.1 j.2).trans hfe⟩)
            (fun i _ j _ heq ↦ pow_injOn_fin_cycleLen D.M.φ d₀ (D.M.α.injective heq))
        simpa using h1
      omega
    · have := hint_arc_lt 0 L hL_pos le_rfl (by simpa using hdeg2_all) (by simpa using hfe); omega

/-- **Lyndon–Schupp Factor Triviality Criterion**: under `SatisfiesSmallCanc 6 R`, a canonical
factor element `of g` belongs to `Subgroup.normalClosure R` if and only if `g = 1`. -/
theorem of_mem_normalClosure_iff_eq_one {R : Set (CoprodI H)}
    (hsc : SatisfiesSmallCanc 6 R) {i : I} {g : H i} :
    of g ∈ Subgroup.normalClosure R ↔ g = 1 := by
  refine ⟨fun hmem ↦ ?_, fun h ↦ h ▸ (map_one (of (M := H) (i := i))).symm ▸ one_mem _⟩
  by_contra hg1
  have hge3 := three_le_wordLen_of_mem_normalClosure hsc hmem
    (fun h1 ↦ hg1 (of_injective i (by simpa using h1)))
  have := wordLen_of_ne_one hg1; omega

/-- **Lyndon–Schupp Factor Embedding Theorem**: under `SatisfiesSmallCanc 6 R`, the composite
homomorphism `H i →* CoprodI H ⧸ Subgroup.normalClosure R` is injective for every `i : I`. -/
theorem injective_quotient_comp_of {R : Set (CoprodI H)}
    (hsc : SatisfiesSmallCanc 6 R) (i : I) :
    Function.Injective
      ((QuotientGroup.mk' (Subgroup.normalClosure R)).comp (of (M := H) (i := i))) := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro g hg
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff] at hg
  exact (of_mem_normalClosure_iff_eq_one hsc).mp hg

/-- **Lyndon–Schupp Factor Disjointness Theorem**: under `SatisfiesSmallCanc 6 R`, the images of
distinct factors `H i` and `H j` (`i ≠ j`) in `CoprodI H ⧸ Subgroup.normalClosure R` intersect
trivially. -/
theorem disjoint_map_quotient_range_of {R : Set (CoprodI H)}
    (hsc : SatisfiesSmallCanc 6 R) {i j : I} (hij : i ≠ j) :
    Subgroup.map (QuotientGroup.mk' (Subgroup.normalClosure R)) (of (M := H) (i := i)).range ⊓
      Subgroup.map (QuotientGroup.mk' (Subgroup.normalClosure R)) (of (M := H) (i := j)).range =
      ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro q ⟨hq₁, hq₂⟩
  rcases Subgroup.mem_map.mp hq₁ with ⟨_, ⟨g, rfl⟩, rfl⟩
  rcases Subgroup.mem_map.mp hq₂ with ⟨_, ⟨h, rfl⟩, heq⟩
  have hrel : (of g : CoprodI H) * (of h)⁻¹ ∈ Subgroup.normalClosure R := by
    rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_mul, map_inv, ← heq,
      mul_inv_cancel]
  have hprod_eq_one : (of g : CoprodI H) * (of h)⁻¹ = 1 := by
    by_contra hne1
    have hge3 := three_le_wordLen_of_mem_normalClosure hsc hrel hne1
    have hle1_g : wordLen (of g : CoprodI H) ≤ 1 := wordLen_le_one_iff.mpr (Or.inr ⟨i, g, rfl⟩)
    have hle1_h : wordLen ((of h : CoprodI H)⁻¹) ≤ 1 := by
      rw [wordLen_inv]; exact wordLen_le_one_iff.mpr (Or.inr ⟨j, h, rfl⟩)
    have := wordLen_mul_le (of g : CoprodI H) (of h)⁻¹; omega
  by_cases hg1 : g = 1
  · subst hg1; simp
  · exfalso
    by_cases hh1 : h = 1
    · subst hh1; simp only [map_one, inv_one, mul_one] at hprod_eq_one
      exact hg1 (of_injective i (by simpa using hprod_eq_one))
    · rw [← map_inv] at hprod_eq_one
      exact hij ((of_mul_of_eq_one_iff hg1 (inv_ne_one.mpr hh1)).mp hprod_eq_one).1

/-- **Hypothesis-Sharpness Counterexample**: omitting `SatisfiesSmallCanc 6 R` allows a symmetrized
relator set `R` on `Monoid.CoprodI (fun _ : Bool ↦ Multiplicative ℤ)` for which
`injective_quotient_comp_of` fails. -/
theorem exists_not_injective_quotient_comp_of_without_smallCanc :
    ∃ R : Set (CoprodI (fun _ : Bool ↦ Multiplicative ℤ)), IsSymmetrized R ∧
      ¬ Function.Injective ((QuotientGroup.mk' (Subgroup.normalClosure R)).comp
        (of (M := fun _ : Bool ↦ Multiplicative ℤ) (i := true))) := by
  let g₁ : Multiplicative ℤ := Multiplicative.ofAdd (1 : ℤ)
  let a : CoprodI (fun _ : Bool ↦ Multiplicative ℤ) := of (i := true) g₁
  let R := symmetrizedClosure {a}
  refine ⟨R, isSymmetrized_symmetrizedClosure {a}, fun hinj ↦ (by decide : g₁ ≠ 1) (hinj ?_)⟩
  simp only [MonoidHom.comp_apply, map_one, QuotientGroup.mk'_apply]
  exact (QuotientGroup.eq_one_iff a).mpr
    (normalClosure_symmetrizedClosure {a} ▸ Subgroup.subset_normalClosure (Set.mem_singleton a))

end LyndonSchupp

end Monoid.CoprodI
