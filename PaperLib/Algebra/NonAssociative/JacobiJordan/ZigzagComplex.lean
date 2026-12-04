module

public import PaperLib.Algebra.NonAssociative.JacobiJordan.Cohomology
public import PaperLib.Algebra.Group.SymmetricMultilinear
public import Mathlib.LinearAlgebra.Alternating.Basic

import Mathlib.LinearAlgebra.Multilinear.Curry

/-!
# All-Degree Zigzag Complex, Symmetric/Alternating Cochains, and Cohomology

This module extends the low-degree zigzag cohomology of Jacobi–Jordan algebras (`Cohomology.lean`)
to arbitrary degree `p : ℕ` over any commutative ring `R`, following the Baklouti–Benayadi–
Makhlouf–Mansour zigzag complex:

1. **Index-omission embeddings (`omitTwo`)**: order-preserving maps `Fin q → Fin (q + 2)` omitting
   two indices, with strict monotonicity and range characterization.
2. **Symmetric and alternating cochain spaces**: `zigzagSymSubmodule R A V p` of symmetric
   `p`-multilinear maps (`MultilinearMap.IsSymmetric`) and alternating `p`-cochains via
   `AlternatingMap.toMultilinearMapLM`.
3. **All-degree zigzag differentials**: `zigzagD ρ p` (symmetric-type differential `d^p`),
   `zigzagAltDiff ρ p`, and `zigzagDelta ρ p` (alternating-type differential `δ^p`) for every
   `p : ℕ`.
4. **General cochain complex theorem**: `zigzagD_comp_zigzagDelta` proving `d^{p+1} ∘ δ^p = 0`
   for every `p : ℕ`, every Jacobi–Jordan `R`-algebra `A`, and every representation `(V, ρ)`.
5. **Cocycles, coboundaries, cohomology, and low-degree bridging**: `zigzagCocycle`,
   `zigzagSymCocycle`, `zigzagAltCocycle`, `zigzagCoboundary`, `ZigzagH`, `ZigzagSymH`, the
   symmetry inclusions `zigzagCoboundary ρ 2 ≤ zigzagSymCocycle ρ 2` and
   `zigzagCoboundary 0 3 ≤ zigzagSymCocycle 0 3`, currying `LinearEquiv`s matching degrees `0`,
   `1`, and `2` of `Cohomology.lean`, and concrete non-vacuity and separation witnesses on
   `NilpotentTwoDim` and `HeisenbergThreeDim`.

All results hold under standard Lean axioms.

## Main declarations

- `JacobiJordan.omitTwo`, `JacobiJordan.omitTwo_strictMono`, `JacobiJordan.range_omitTwo`
- `JacobiJordan.zigzagSymSubmodule`, `JacobiJordan.mem_zigzagSymSubmodule_iff`
- `JacobiJordan.zigzagD`, `JacobiJordan.zigzagAltDiff`, `JacobiJordan.zigzagDelta`
- `JacobiJordan.zigzagD_comp_zigzagDelta`
- `JacobiJordan.zigzagCocycle`, `JacobiJordan.zigzagSymCocycle`, `JacobiJordan.zigzagAltCocycle`,
  `JacobiJordan.zigzagCoboundary`, `JacobiJordan.ZigzagH`, `JacobiJordan.ZigzagSymH`
- `JacobiJordan.zigzagCoboundary_le_zigzagCocycle`,
  `JacobiJordan.zigzagCoboundary_two_le_zigzagSymCocycle`,
  `JacobiJordan.zigzagCoboundary_three_le_zigzagSymCocycle_zero`
- `JacobiJordan.multilinearFinZeroEquiv`, `JacobiJordan.multilinearFinOneEquiv`,
  `JacobiJordan.multilinearFinTwoEquiv`, `JacobiJordan.multilinearFinThreeEquiv`
-/

public section

namespace JacobiJordan

/-! ### 1. Two-index omission maps and combinatorial identities -/

section OmitTwo

/-- Order-preserving embedding `Fin q → Fin (q + 2)` omitting two distinct indices `i` and `j`.
When `i = j`, this defaults to `i.succAbove ∘ Fin.castSucc`. -/
def omitTwo {q : ℕ} (i j : Fin (q + 2)) : Fin q → Fin (q + 2) :=
  if h : i < j then fun k ↦ i.succAbove ((j.pred (Fin.ne_zero_of_lt h)).succAbove k)
  else if h' : j < i then fun k ↦ j.succAbove ((i.pred (Fin.ne_zero_of_lt h')).succAbove k)
  else fun k ↦ i.succAbove k.castSucc

/-- Definitional characterization of `JacobiJordan.omitTwo`. -/
theorem omitTwo_def {q : ℕ} (i j : Fin (q + 2)) :
    omitTwo i j =
      if h : i < j then fun k ↦ i.succAbove ((j.pred (Fin.ne_zero_of_lt h)).succAbove k)
      else if h' : j < i then fun k ↦ j.succAbove ((i.pred (Fin.ne_zero_of_lt h')).succAbove k)
      else fun k ↦ i.succAbove k.castSucc := by
  dsimp [omitTwo]

/-- Explicit formula for `omitTwo i j` when `i < j`. -/
theorem omitTwo_of_lt {q : ℕ} {i j : Fin (q + 2)} (h : i < j) (k : Fin q) :
    omitTwo i j k = i.succAbove ((j.pred (Fin.ne_zero_of_lt h)).succAbove k) := by
  rw [omitTwo_def, dite_eq_left h]

/-- Symmetry of `omitTwo` in its two omitted indices. -/
theorem omitTwo_comm {q : ℕ} (i j : Fin (q + 2)) : omitTwo i j = omitTwo j i := by
  rw [omitTwo_def, omitTwo_def]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [dite_eq_left h, dite_eq_right (not_lt_of_gt h), dite_eq_left h]
  · simp
  · rw [dite_eq_right (not_lt_of_gt h), dite_eq_left h, dite_eq_left h]

/-- `omitTwo i j k` is never equal to `i` when `i ≠ j`. -/
theorem omitTwo_ne_left {q : ℕ} {i j : Fin (q + 2)} (hij : i ≠ j) (k : Fin q) :
    omitTwo i j k ≠ i := by
  rcases lt_or_gt_of_ne hij with h | h
  · rw [omitTwo_of_lt h]; exact Fin.succAbove_ne _ _
  · rw [omitTwo_comm, omitTwo_of_lt h]; intro heq
    exact Fin.succAbove_ne _ _ (Fin.succAbove_right_injective
      (heq.trans (Fin.succAbove_pred_of_lt j i h).symm))

/-- `omitTwo i j k` is never equal to `j` when `i ≠ j`. -/
theorem omitTwo_ne_right {q : ℕ} {i j : Fin (q + 2)} (hij : i ≠ j) (k : Fin q) :
    omitTwo i j k ≠ j := by rw [omitTwo_comm]; exact omitTwo_ne_left hij.symm k

/-- For `i ≠ j`, `omitTwo i j` is strictly monotone. -/
theorem omitTwo_strictMono {q : ℕ} {i j : Fin (q + 2)} (hij : i ≠ j) :
    StrictMono (omitTwo i j) := by
  rcases lt_or_gt_of_ne hij with h | h
  · rw [show omitTwo i j = fun k ↦ i.succAbove ((j.pred (Fin.ne_zero_of_lt h)).succAbove k)
      from funext (omitTwo_of_lt h)]
    exact (Fin.strictMono_succAbove i).comp (Fin.strictMono_succAbove _)
  · rw [omitTwo_comm, show omitTwo j i = fun k ↦
      j.succAbove ((i.pred (Fin.ne_zero_of_lt h)).succAbove k) from funext (omitTwo_of_lt h)]
    exact (Fin.strictMono_succAbove j).comp (Fin.strictMono_succAbove _)

/-- For `i ≠ j`, `omitTwo i j` is injective. -/
theorem omitTwo_injective {q : ℕ} {i j : Fin (q + 2)} (hij : i ≠ j) :
    Function.Injective (omitTwo i j) := (omitTwo_strictMono hij).injective

/-- For `i ≠ j`, the range of `omitTwo i j` is the complement of `{i, j}`. -/
theorem range_omitTwo {q : ℕ} {i j : Fin (q + 2)} (hij : i ≠ j) :
    Set.range (omitTwo i j) = ({i, j} : Set (Fin (q + 2)))ᶜ := by
  ext x; constructor
  · rintro ⟨k, rfl⟩ (hxi | hxj)
    · exact omitTwo_ne_left hij k hxi
    · exact omitTwo_ne_right hij k hxj
  · intro hx
    have hxi : x ≠ i := fun h ↦ hx (Or.inl h)
    have hxj : x ≠ j := fun h ↦ hx (Or.inr h)
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq hxi
      have hyp : y ≠ j.pred (Fin.ne_zero_of_lt hlt) :=
        fun hyeq ↦ hxj (by rw [← hy, hyeq]; exact Fin.succAbove_pred_of_lt i j hlt)
      obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hyp
      exact ⟨k, by rw [omitTwo_of_lt hlt, hk, hy]⟩
    · obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq hxj
      have hyp : y ≠ i.pred (Fin.ne_zero_of_lt hlt) :=
        fun hyeq ↦ hxi (by rw [← hy, hyeq]; exact Fin.succAbove_pred_of_lt j i hlt)
      obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hyp
      exact ⟨k, by rw [omitTwo_comm, omitTwo_of_lt hlt, hk, hy]⟩

private lemma omitTwo_val_of_lt {q : ℕ} {i j : Fin (q + 2)} (h : i < j) (k : Fin q) :
    (omitTwo i j k).val =
      if k.val < i.val then k.val else if k.val + 1 < j.val then k.val + 1 else k.val + 2 := by
  rw [omitTwo_of_lt h]; have hjne : j ≠ 0 := Fin.ne_zero_of_lt h; have hij : i.val < j.val := h
  by_cases hki : k.val < i.val
  · have hkj : k.castSucc < j.pred hjne := by simp [Fin.lt_def]; omega
    have hki' : k.castSucc.castSucc < i := by simpa [Fin.lt_def] using hki
    rw [Fin.succAbove_of_castSucc_lt _ _ hkj, Fin.succAbove_of_castSucc_lt _ _ hki',
      ite_eq_left hki]; rfl
  · rw [ite_eq_right hki]
    by_cases hkj : k.val + 1 < j.val
    · have hkjp : k.castSucc < j.pred hjne := by simp [Fin.lt_def]; omega
      have hik : i ≤ k.castSucc.castSucc := by simp [Fin.le_def]; omega
      rw [Fin.succAbove_of_castSucc_lt _ _ hkjp, Fin.succAbove_of_le_castSucc _ _ hik,
        ite_eq_left hkj]; rfl
    · rw [ite_eq_right hkj]
      have hjpk : j.pred hjne ≤ k.castSucc := by simp [Fin.le_def]; omega
      have hik : i ≤ k.succ.castSucc := by simp [Fin.le_def]; omega
      rw [Fin.succAbove_of_le_castSucc _ _ hjpk, Fin.succAbove_of_le_castSucc _ _ hik]; rfl

private lemma strictMono_eq_of_range_eq {n : ℕ} {α : Type*} [LinearOrder α]
    {f g : Fin n → α} (hf : StrictMono f) (hg : StrictMono g)
    (hrange : Set.range f = Set.range g) : f = g := by
  choose e he using fun i : Fin n ↦ Set.mem_range.mp (hrange ▸ Set.mem_range_self i)
  choose e' he' using fun j : Fin n ↦ Set.mem_range.mp (hrange.symm ▸ Set.mem_range_self j)
  have he_sm : StrictMono e := fun _ _ hab ↦ hg.lt_iff_lt.mp (by rw [he, he]; exact hf hab)
  have he'_sm : StrictMono e' := fun _ _ hab ↦ hf.lt_iff_lt.mp (by rw [he', he']; exact hg hab)
  ext i; have hid₁ := he_sm.id_le i; have hid₂ := he'_sm.id_le (e i)
  have hee' : e' (e i) = i := hf.injective ((he' (e i)).trans (he i))
  rw [hee'] at hid₂
  exact (he i).symm.trans (congrArg g (le_antisymm hid₂ hid₁))

private lemma succAbove_comp_succAbove_eq_omitTwo {q : ℕ} (i : Fin (q + 2)) (a : Fin (q + 1)) :
    i.succAbove ∘ a.succAbove = omitTwo i (i.succAbove a) := by
  refine strictMono_eq_of_range_eq ((Fin.strictMono_succAbove i).comp (Fin.strictMono_succAbove a))
    (omitTwo_strictMono (Fin.ne_succAbove i a)) ?_
  rw [range_omitTwo (Fin.ne_succAbove i a), Set.range_comp, Fin.range_succAbove]
  ext x; simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_insert_iff,
    not_or]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦
      hyx ▸ ⟨Fin.succAbove_ne i y, fun h ↦ hy (Fin.succAbove_right_injective h)⟩,
    fun ⟨hxi, hxa⟩ ↦ let ⟨y, hy⟩ := Fin.exists_succAbove_eq hxi
      ⟨y, fun h ↦ hxa (hy ▸ congrArg i.succAbove h), hy⟩⟩

private lemma omitTwo_zero_succ {q : ℕ} (r : Fin (q + 1)) :
    omitTwo (0 : Fin (q + 2)) r.succ = Fin.succ ∘ r.succAbove := by
  ext k; rw [omitTwo_of_lt (Fin.succ_pos r)]; simp [Fin.pred_succ]

private lemma omitTwo_succ_succ {m : ℕ} {r s : Fin (m + 2)} (hrs : r < s) :
    omitTwo r.succ s.succ = Fin.cons (0 : Fin (m + 3)) (Fin.succ ∘ omitTwo r s) := by
  refine strictMono_eq_of_range_eq (omitTwo_strictMono (Fin.succ_lt_succ_iff.mpr hrs).ne) ?_ ?_
  · intro a b hab
    cases a using Fin.cases <;> cases b using Fin.cases
    · exact (lt_irrefl _ hab).elim
    · simp
    · exact (Fin.not_lt_zero _ hab).elim
    · simpa [Fin.cons_succ] using omitTwo_strictMono hrs.ne (Fin.succ_lt_succ_iff.mp hab)
  · rw [range_omitTwo (Fin.succ_lt_succ_iff.mpr hrs).ne, Fin.range_cons, Set.range_comp,
      range_omitTwo hrs.ne]
    ext x; cases x using Fin.cases with
    | zero => simp [(Fin.succ_ne_zero _).symm]
    | succ y =>
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.succ_inj,
        not_or, Set.mem_image]
      exact ⟨fun hy ↦ Or.inr ⟨y, hy, rfl⟩,
        fun h ↦ h.elim (fun h0 ↦ (Fin.succ_ne_zero y h0).elim) fun ⟨_, hz, hzy⟩ ↦ hzy ▸ hz⟩

private lemma cons_comp_cons_succ {α : Type*} {n m : ℕ} (x : α) (u : Fin (n + 1) → α)
    (f : Fin m → Fin (n + 1)) :
    Fin.cons x u ∘ Fin.cons 0 (Fin.succ ∘ f) = Fin.cons x (u ∘ f) := by
  ext k; cases k using Fin.cases <;> rfl

end OmitTwo

/-! ### 2. Symmetric and alternating cochain submodules -/

section Submodules

/-- The `R`-submodule of symmetric `p`-multilinear maps `Fin p → A →ₗ V`. -/
def zigzagSymSubmodule (R A V : Type*) [CommSemiring R] [AddCommMonoid A] [Module R A]
    [AddCommMonoid V] [Module R V] (p : ℕ) :
    Submodule R (MultilinearMap (RingHom.id R) (fun _ : Fin p ↦ A) V) where
  carrier := {c | MultilinearMap.IsSymmetric c}
  zero_mem' := MultilinearMap.IsSymmetric.zero
  add_mem' ha hb := ha.add hb
  smul_mem' r _ ha := ha.smul r

/-- Carrier characterization of `JacobiJordan.zigzagSymSubmodule`. -/
theorem zigzagSymSubmodule_def (R A V : Type*) [CommSemiring R] [AddCommMonoid A] [Module R A]
    [AddCommMonoid V] [Module R V] (p : ℕ) :
    (zigzagSymSubmodule R A V p : Set (MultilinearMap (RingHom.id R) (fun _ : Fin p ↦ A) V)) =
      {c | MultilinearMap.IsSymmetric c} := by dsimp [zigzagSymSubmodule]

/-- Membership characterization for `JacobiJordan.zigzagSymSubmodule`. -/
@[simp, grind =]
theorem mem_zigzagSymSubmodule_iff {R A V : Type*} [CommSemiring R] [AddCommMonoid A]
    [Module R A] [AddCommMonoid V] [Module R V] {p : ℕ}
    {c : MultilinearMap (RingHom.id R) (fun _ : Fin p ↦ A) V} :
    c ∈ zigzagSymSubmodule R A V p ↔ MultilinearMap.IsSymmetric c := Iff.rfl

/-- Symmetry in degree `2` is equivalent to swapping the two arguments `![x, y]`. -/
theorem mem_zigzagSymSubmodule_two_iff {R A V : Type*} [CommSemiring R] [AddCommMonoid A]
    [Module R A] [AddCommMonoid V] [Module R V]
    {c : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ A) V} :
    c ∈ zigzagSymSubmodule R A V 2 ↔ ∀ x y : A, c ![x, y] = c ![y, x] := by
  rw [mem_zigzagSymSubmodule_iff, MultilinearMap.isSymmetric_iff]; constructor
  · intro h x y
    have hs := h (Equiv.swap (0 : Fin 2) 1) ![x, y]
    have hcomp : (![x, y] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) = ![y, x] := by ext i; fin_cases i <;> rfl
    exact (hcomp ▸ hs).symm
  · intro h σ v
    have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    generalize ha : σ 0 = a; generalize hb : σ 1 = b; rw [ha, hb] at h01
    fin_cases a <;> fin_cases b <;> dsimp only at ha hb h01 <;> (try exact absurd rfl h01)
    · rw [show v ∘ σ = v from by ext i; fin_cases i <;> [exact congrArg v ha; exact congrArg v hb]]
    · rw [show v ∘ σ = ![v 1, v 0] from by
          ext i; fin_cases i <;> [exact congrArg v ha; exact congrArg v hb],
        show v = ![v 0, v 1] from by ext i; fin_cases i <;> rfl]
      exact h (v 1) (v 0)

end Submodules

/-! ### 3. All-degree zigzag differentials `d^p`, `δ̃^p`, and `δ^p` -/

section PairSums

private abbrev PairLT (m : ℕ) := {p : Fin m × Fin m // p.1 < p.2}

private lemma sum_Ioi_fin2 {G : Type*} [AddCommMonoid G] (f : Fin 2 → Fin 2 → G) :
    (∑ i : Fin 2, ∑ j ∈ Finset.Ioi i, f i j) = f 0 1 := by
  rw [Fin.sum_univ_two, show Finset.Ioi (0 : Fin 2) = {1} by decide,
    show Finset.Ioi (1 : Fin 2) = ∅ by decide]; simp

private lemma sum_Ioi_fin3 {G : Type*} [AddCommMonoid G] (f : Fin 3 → Fin 3 → G) :
    (∑ i : Fin 3, ∑ j ∈ Finset.Ioi i, f i j) = f 0 1 + f 0 2 + f 1 2 := by
  rw [Fin.sum_univ_three, show Finset.Ioi (0 : Fin 3) = {1, 2} by decide,
    show Finset.Ioi (1 : Fin 3) = {2} by decide, show Finset.Ioi (2 : Fin 3) = ∅ by decide]
  simp [add_assoc]

private lemma sum_Ioi_eq_sum_pairs {m : ℕ} {G : Type*} [AddCommMonoid G]
    (f : Fin m → Fin m → G) :
    (∑ i : Fin m, ∑ j ∈ Finset.Ioi i, f i j) = ∑ p : PairLT m, f p.1.1 p.1.2 := by
  have h1 : (∑ i : Fin m, ∑ j ∈ Finset.Ioi i, f i j) =
      ∑ p : Fin m × Fin m with p.1 < p.2, f p.1 p.2 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter]; congr 1; ext j; simp [Finset.mem_Ioi]
  rw [h1]
  exact Finset.sum_subtype (Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2)
    (by simp) (fun p ↦ f p.1 p.2)

end PairSums

section Differentials

private lemma update_comp_succAbove_eq_update {α : Type*} {q : ℕ} [DecidableEq (Fin (q + 2))]
    (v : Fin (q + 2) → α) {i k : Fin (q + 2)} (hik : i ≠ k) :
    ∃ t : Fin (q + 1), i.succAbove t = k ∧
      ∀ z : α, Function.update v k z ∘ i.succAbove = Function.update (v ∘ i.succAbove) t z := by
  obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq hik.symm
  refine ⟨t, ht, fun z ↦ ?_⟩; ext s
  by_cases hst : s = t
  · subst hst; simp [ht]
  · simp [Function.update_of_ne hst,
      Function.update_of_ne (ht ▸ Fin.succAbove_right_injective.ne hst)]

private lemma update_comp_omitTwo_eq_update {α : Type*} {q : ℕ} [DecidableEq (Fin (q + 2))]
    (v : Fin (q + 2) → α) {i j k : Fin (q + 2)} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    ∃ t : Fin q, omitTwo i j t = k ∧
      ∀ z : α, Function.update v k z ∘ omitTwo i j = Function.update (v ∘ omitTwo i j) t z := by
  obtain ⟨t, ht⟩ := (range_omitTwo hij).ge (not_or.mpr ⟨hki, hkj⟩)
  refine ⟨t, ht, fun z ↦ ?_⟩; ext s
  by_cases hst : s = t
  · subst hst; simp [ht]
  · simp [Function.update_of_ne hst,
      Function.update_of_ne (ht ▸ (omitTwo_injective hij).ne hst)]

variable {R A V : Type*} [CommRing R] [NonUnitalNonAssocCommRing A] [Module R A]
  [AddCommGroup V] [Module R V]

private def faceTerm {q : ℕ} (ρ : A →ₗ[R] Module.End R V)
    (c : MultilinearMap (RingHom.id R) (fun _ : Fin (q + 1) ↦ A) V) (i : Fin (q + 2)) :
    MultilinearMap (RingHom.id R) (fun _ : Fin (q + 2) ↦ A) V :=
  MultilinearMap.mk' (fun v ↦ ρ (v i) (c (v ∘ i.succAbove)))
    (fun v k x y ↦ by
      by_cases hik : i = k
      · subst hik
        have hc (z) : Function.update v i z ∘ i.succAbove = v ∘ i.succAbove := by ext t; simp
        simp [hc, map_add]
      · obtain ⟨t, _, hupd⟩ := update_comp_succAbove_eq_update v hik
        simp [Function.update_of_ne hik, hupd, c.map_update_add, map_add])
    (fun v k r x ↦ by
      by_cases hik : i = k
      · subst hik
        have hc (z) : Function.update v i z ∘ i.succAbove = v ∘ i.succAbove := by ext t; simp
        simp [hc, map_smul]
      · obtain ⟨t, _, hupd⟩ := update_comp_succAbove_eq_update v hik
        simp [Function.update_of_ne hik, hupd, c.map_update_smul, map_smul])

variable [SMulCommClass R A A] [IsScalarTower R A A]

private def pairTerm {q : ℕ} (c : MultilinearMap (RingHom.id R) (fun _ : Fin (q + 1) ↦ A) V)
    {i j : Fin (q + 2)} (hij : i ≠ j) :
    MultilinearMap (RingHom.id R) (fun _ : Fin (q + 2) ↦ A) V :=
  MultilinearMap.mk' (fun v ↦ c (Fin.cons (v i * v j) (v ∘ omitTwo i j)))
    (fun v k x y ↦ by
      by_cases hki : k = i
      · subst hki
        have hc : ∀ z, Function.update v k z ∘ omitTwo k j = v ∘ omitTwo k j := fun _ ↦ by
          ext t; simp [Function.update_of_ne (omitTwo_ne_left hij t)]
        simp [hc, Function.update_of_ne hij.symm, add_mul, c.cons_add]
      · by_cases hkj : k = j
        · subst hkj
          have hc : ∀ z, Function.update v k z ∘ omitTwo i k = v ∘ omitTwo i k := fun _ ↦ by
            ext t; simp [Function.update_of_ne (omitTwo_ne_right hij t)]
          simp [hc, Function.update_of_ne hij, mul_add, c.cons_add]
        · obtain ⟨t, _, hupd⟩ := update_comp_omitTwo_eq_update v hij hki hkj
          simp [Function.update_of_ne (Ne.symm hki), Function.update_of_ne (Ne.symm hkj),
            hupd, Fin.cons_update, c.map_update_add])
    (fun v k r x ↦ by
      by_cases hki : k = i
      · subst hki
        have hc : ∀ z, Function.update v k z ∘ omitTwo k j = v ∘ omitTwo k j := fun _ ↦ by
          ext t; simp [Function.update_of_ne (omitTwo_ne_left hij t)]
        simp [hc, Function.update_of_ne hij.symm, smul_mul_assoc, c.cons_smul]
      · by_cases hkj : k = j
        · subst hkj
          have hc : ∀ z, Function.update v k z ∘ omitTwo i k = v ∘ omitTwo i k := fun _ ↦ by
            ext t; simp [Function.update_of_ne (omitTwo_ne_right hij t)]
          simp [hc, Function.update_of_ne hij, mul_smul_comm, c.cons_smul]
        · obtain ⟨t, _, hupd⟩ := update_comp_omitTwo_eq_update v hij hki hkj
          simp [Function.update_of_ne (Ne.symm hki), Function.update_of_ne (Ne.symm hkj),
            hupd, Fin.cons_update, c.map_update_smul])

private def zigzagDiffAux (sgn : ℤ) (ρ : A →ₗ[R] Module.End R V) : ∀ p : ℕ,
    MultilinearMap (RingHom.id R) (fun _ : Fin p ↦ A) V →ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin (p + 1) ↦ A) V
  | 0 =>
    { toFun := fun c ↦ MultilinearMap.mk' (fun v ↦ ρ (v 0) (c Fin.elim0))
        (fun v i x y ↦ by have hi := Fin.eq_zero i; subst hi; simp [map_add])
        (fun v i r x ↦ by have hi := Fin.eq_zero i; subst hi; simp [map_smul])
      map_add' := fun _ _ ↦ by ext v; simp [map_add]
      map_smul' := fun _ _ ↦ by ext v; simp [map_smul] }
  | q + 1 =>
    { toFun := fun c ↦
        (∑ i : Fin (q + 2), faceTerm ρ c i) + sgn • ∑ p : PairLT (q + 2), pairTerm c p.2.ne
      map_add' := fun _ _ ↦ by
        ext v; simp only [add_apply, smul_apply, sum_apply, faceTerm, pairTerm,
          MultilinearMap.mk'_apply, map_add, Finset.sum_add_distrib, smul_add]; abel
      map_smul' := fun r _ ↦ by
        ext v; simp only [add_apply, smul_apply, sum_apply, faceTerm, pairTerm,
          MultilinearMap.mk'_apply, map_smul, Finset.smul_sum, smul_add, RingHom.id_apply]
        congr 1; refine Finset.sum_congr rfl fun _ _ ↦ smul_comm sgn r _ }

/-- Degree-`p` symmetric-type zigzag differential
`d^p : C^p(A, V) →ₗ[R] C^{p+1}(A, V)`. -/
def zigzagD (ρ : A →ₗ[R] Module.End R V) (p : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin p ↦ A) V →ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin (p + 1) ↦ A) V :=
  zigzagDiffAux 1 ρ p

/-- Definitional pointwise formula for `JacobiJordan.zigzagD`. -/
theorem zigzagD_def (ρ : A →ₗ[R] Module.End R V) (p : ℕ)
    (c : MultilinearMap (RingHom.id R) (fun _ : Fin p ↦ A) V) (v : Fin (p + 1) → A) :
    zigzagD ρ p c v =
      match p, c, v with
      | 0, c, v => ρ (v 0) (c Fin.elim0)
      | q + 1, c, v =>
        ∑ i : Fin (q + 2), ρ (v i) (c (v ∘ i.succAbove)) +
          ∑ i : Fin (q + 2), ∑ j ∈ Finset.Ioi i, c (Fin.cons (v i * v j) (v ∘ omitTwo i j)) := by
  cases p <;> simp [zigzagD, zigzagDiffAux, faceTerm, pairTerm, sum_Ioi_eq_sum_pairs]

/-- Degree-`0` evaluation formula for `JacobiJordan.zigzagD`. -/
@[simp, grind =]
theorem zigzagD_zero_apply (ρ : A →ₗ[R] Module.End R V)
    (c : MultilinearMap (RingHom.id R) (fun _ : Fin 0 ↦ A) V) (v : Fin 1 → A) :
    zigzagD ρ 0 c v = ρ (v 0) (c Fin.elim0) := by simp [zigzagD, zigzagDiffAux]

/-- Positive-degree evaluation formula for `JacobiJordan.zigzagD`. -/
@[simp, grind =]
theorem zigzagD_succ_apply (ρ : A →ₗ[R] Module.End R V) (q : ℕ)
    (c : MultilinearMap (RingHom.id R) (fun _ : Fin (q + 1) ↦ A) V) (v : Fin (q + 2) → A) :
    zigzagD ρ (q + 1) c v =
      ∑ i : Fin (q + 2), ρ (v i) (c (v ∘ i.succAbove)) +
        ∑ i : Fin (q + 2), ∑ j ∈ Finset.Ioi i, c (Fin.cons (v i * v j) (v ∘ omitTwo i j)) := by
  simp [zigzagD, zigzagDiffAux, faceTerm, pairTerm, sum_Ioi_eq_sum_pairs]

/-- Degree-`p` alternating-sign zigzag differential on all multilinear cochains
`C^p(A, V) →ₗ[R] C^{p+1}(A, V)`. -/
def zigzagAltDiff (ρ : A →ₗ[R] Module.End R V) (p : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin p ↦ A) V →ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin (p + 1) ↦ A) V :=
  zigzagDiffAux (-1) ρ p

/-- Definitional pointwise formula for `JacobiJordan.zigzagAltDiff`. -/
theorem zigzagAltDiff_def (ρ : A →ₗ[R] Module.End R V) (p : ℕ)
    (c : MultilinearMap (RingHom.id R) (fun _ : Fin p ↦ A) V) (v : Fin (p + 1) → A) :
    zigzagAltDiff ρ p c v =
      match p, c, v with
      | 0, c, v => ρ (v 0) (c Fin.elim0)
      | q + 1, c, v =>
        ∑ i : Fin (q + 2), ρ (v i) (c (v ∘ i.succAbove)) -
          ∑ i : Fin (q + 2), ∑ j ∈ Finset.Ioi i, c (Fin.cons (v i * v j) (v ∘ omitTwo i j)) := by
  cases p <;>
    simp [zigzagAltDiff, zigzagDiffAux, faceTerm, pairTerm, sum_Ioi_eq_sum_pairs, sub_eq_add_neg]

/-- Degree-`0` evaluation formula for `JacobiJordan.zigzagAltDiff`. -/
@[simp, grind =]
theorem zigzagAltDiff_zero_apply (ρ : A →ₗ[R] Module.End R V)
    (c : MultilinearMap (RingHom.id R) (fun _ : Fin 0 ↦ A) V) (v : Fin 1 → A) :
    zigzagAltDiff ρ 0 c v = ρ (v 0) (c Fin.elim0) := by simp [zigzagAltDiff, zigzagDiffAux]

/-- Positive-degree evaluation formula for `JacobiJordan.zigzagAltDiff`. -/
@[simp, grind =]
theorem zigzagAltDiff_succ_apply (ρ : A →ₗ[R] Module.End R V) (q : ℕ)
    (c : MultilinearMap (RingHom.id R) (fun _ : Fin (q + 1) ↦ A) V) (v : Fin (q + 2) → A) :
    zigzagAltDiff ρ (q + 1) c v =
      ∑ i : Fin (q + 2), ρ (v i) (c (v ∘ i.succAbove)) -
        ∑ i : Fin (q + 2), ∑ j ∈ Finset.Ioi i, c (Fin.cons (v i * v j) (v ∘ omitTwo i j)) := by
  simp [zigzagAltDiff, zigzagDiffAux, faceTerm, pairTerm, sum_Ioi_eq_sum_pairs, sub_eq_add_neg]

/-- Degree-`p` alternating zigzag differential `δ^p : C_{\mathrm{alt}}^p(A, V) →ₗ[R] C^{p+1}(A, V)`
obtained by restricting `zigzagAltDiff ρ p` along `AlternatingMap.toMultilinearMapLM`. -/
def zigzagDelta (ρ : A →ₗ[R] Module.End R V) (p : ℕ) :
    (A [⋀^Fin p]→ₗ[R] V) →ₗ[R] MultilinearMap (RingHom.id R) (fun _ : Fin (p + 1) ↦ A) V :=
  (zigzagAltDiff ρ p).comp AlternatingMap.toMultilinearMapLM

/-- Definitional characterization of `JacobiJordan.zigzagDelta`. -/
theorem zigzagDelta_def (ρ : A →ₗ[R] Module.End R V) (p : ℕ) :
    zigzagDelta ρ p = (zigzagAltDiff ρ p).comp AlternatingMap.toMultilinearMapLM := by
  dsimp [zigzagDelta]

/-- Degree-`0` evaluation formula for `JacobiJordan.zigzagDelta`. -/
@[simp, grind =]
theorem zigzagDelta_zero_apply (ρ : A →ₗ[R] Module.End R V)
    (g : A [⋀^Fin 0]→ₗ[R] V) (v : Fin 1 → A) :
    zigzagDelta ρ 0 g v = ρ (v 0) (g Fin.elim0) := by simp [zigzagDelta_def]

/-- Positive-degree evaluation formula for `JacobiJordan.zigzagDelta`. -/
@[simp, grind =]
theorem zigzagDelta_succ_apply (ρ : A →ₗ[R] Module.End R V) (q : ℕ)
    (g : A [⋀^Fin (q + 1)]→ₗ[R] V) (v : Fin (q + 2) → A) :
    zigzagDelta ρ (q + 1) g v =
      ∑ i : Fin (q + 2), ρ (v i) (g (v ∘ i.succAbove)) -
        ∑ i : Fin (q + 2), ∑ j ∈ Finset.Ioi i, g (Fin.cons (v i * v j) (v ∘ omitTwo i j)) := by
  simp [zigzagDelta_def]

end Differentials

/-! ### 4. The all-degree zigzag complex identity `d^{p+1} ∘ δ^p = 0` -/

section FinHelpers

private abbrev Ord3 (n : ℕ) :=
  {t : Fin (n + 3) × Fin (n + 3) × Fin (n + 3) // t.1 < t.2.1 ∧ t.2.1 < t.2.2}

private lemma sum_Ioi_zero {n : ℕ} {G : Type*} [AddCommGroup G] (f : Fin (n + 2) → G) :
    ∑ j ∈ Finset.Ioi (0 : Fin (n + 2)), f j = ∑ r : Fin (n + 1), f r.succ := by
  rw [show Finset.Ioi (0 : Fin (n + 2)) = Finset.univ.filter fun j : Fin (n + 2) ↦ 0 < j by
    ext j; simp, Finset.sum_filter, Fin.sum_univ_succ]; simp [Fin.succ_pos]

private lemma sum_Ioi_succ {n : ℕ} {G : Type*} [AddCommGroup G]
    (r : Fin (n + 1)) (f : Fin (n + 2) → G) :
    ∑ b ∈ Finset.Ioi r.succ, f b = ∑ s ∈ Finset.Ioi r, f s.succ := by
  symm; refine Finset.sum_bij (fun (s : Fin (n + 1)) _ ↦ s.succ) (fun s hs ↦ ?_)
    (fun _ _ _ _ h ↦ Fin.succ_inj.mp h) (fun b hb ↦ ?_) fun _ _ ↦ rfl
  · simpa [Finset.mem_Ioi, Fin.succ_lt_succ_iff] using hs
  · have hlt : r.succ < b := Finset.mem_Ioi.mp hb
    obtain ⟨s, rfl⟩ := Fin.exists_succ_eq.mpr (Fin.ne_zero_of_lt hlt)
    exact ⟨s, Finset.mem_Ioi.mpr (Fin.succ_lt_succ_iff.mp hlt), rfl⟩

private lemma cons_comp_succ_succAbove {α : Type*} {n : ℕ} (x : α) (u : Fin (n + 1) → α)
    (r : Fin (n + 1)) : Fin.cons x u ∘ r.succ.succAbove = Fin.cons x (u ∘ r.succAbove) := by
  ext k; cases k using Fin.cases with
  | zero => rw [Function.comp_apply, Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])]; rfl
  | succ t => simp [Fin.succ_succAbove_succ]

private lemma cons_cons_swap_zero_one {α : Type*} {m : ℕ} (x y : α) (w : Fin m → α) :
    Fin.cons y (Fin.cons x w) = (Fin.cons x (Fin.cons y w)) ∘ Equiv.swap (0 : Fin (m + 2)) 1 := by
  ext k; cases k using Fin.cases with
  | zero => simp
  | succ k' => cases k' using Fin.cases with
    | zero => simp
    | succ t =>
      have h1 : t.succ.succ ≠ (1 : Fin (m + 2)) := fun h ↦ by
        have hv := congrArg Fin.val h; rw [Fin.val_succ, Fin.val_succ, Fin.val_one] at hv; omega
      rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) h1]; rfl

private lemma sum_double_succAbove_eq_sum_pairs {n : ℕ} {G : Type*} [AddCommGroup G]
    (f : Fin (n + 3) → Fin (n + 3) → (Fin (n + 1) → Fin (n + 3)) → G) :
    (∑ i : Fin (n + 3), ∑ a : Fin (n + 2), f i (i.succAbove a) (i.succAbove ∘ a.succAbove)) =
      ∑ p : PairLT (n + 3),
        (f p.1.1 p.1.2 (omitTwo p.1.1 p.1.2) + f p.1.2 p.1.1 (omitTwo p.1.1 p.1.2)) := by
  let L := {p : Fin (n + 3) × Fin (n + 2) // p.1 ≤ p.2.castSucc}
  let U := {p : Fin (n + 3) × Fin (n + 2) // p.2.castSucc < p.1}
  let eL : L ≃ PairLT (n + 3) :=
    { toFun := fun ⟨⟨i, a⟩, h⟩ ↦ ⟨⟨i, a.succ⟩, Fin.le_castSucc_iff.mp h⟩
      invFun := fun ⟨⟨i, j⟩, h⟩ ↦ ⟨⟨i, j.pred (Fin.ne_zero_of_lt h)⟩, by
        have hij : i.val < j.val := h; simp [Fin.le_def]; omega⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by ext <;> simp
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by ext <;> simp }
  let eU : U ≃ PairLT (n + 3) :=
    { toFun := fun ⟨⟨i, a⟩, h⟩ ↦ ⟨⟨a.castSucc, i⟩, h⟩
      invFun := fun ⟨⟨i, j⟩, h⟩ ↦ ⟨⟨j, i.castPred (Fin.ne_last_of_lt h)⟩, by
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.coe_castPred]; exact h⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by ext <;> simp
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by ext <;> simp }
  have hsplit : (∑ i : Fin (n + 3), ∑ a : Fin (n + 2),
      f i (i.succAbove a) (i.succAbove ∘ a.succAbove)) =
      (∑ x : L, f x.1.1 (x.1.1.succAbove x.1.2) (x.1.1.succAbove ∘ x.1.2.succAbove)) +
      (∑ x : U, f x.1.1 (x.1.1.succAbove x.1.2) (x.1.1.succAbove ∘ x.1.2.succAbove)) := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Fin (n + 3) × Fin (n + 2))) (fun p ↦ p.1 ≤ p.2.castSucc)]
    congr 1
    · exact Finset.sum_subtype _ (by simp) _
    · rw [show Finset.univ.filter (fun p : Fin (n + 3) × Fin (n + 2) ↦ ¬ p.1 ≤ p.2.castSucc) =
          Finset.univ.filter (fun p : Fin (n + 3) × Fin (n + 2) ↦ p.2.castSucc < p.1) by
        ext p; simp [not_le]]
      exact Finset.sum_subtype _ (by simp) _
  rw [hsplit, Finset.sum_add_distrib]; congr 1
  · refine Fintype.sum_equiv eL _ _ fun ⟨⟨i, a⟩, h⟩ ↦ ?_
    rw [succAbove_comp_succAbove_eq_omitTwo, Fin.succAbove_of_le_castSucc i a h]; rfl
  · refine Fintype.sum_equiv eU _ _ fun ⟨⟨i, a⟩, h⟩ ↦ ?_
    rw [succAbove_comp_succAbove_eq_omitTwo, Fin.succAbove_of_castSucc_lt i a h, omitTwo_comm]; rfl

private def idxRemove {m : ℕ} (k x : Fin (m + 2)) : Fin (m + 1) :=
  ⟨if x.val < k.val then x.val else x.val - 1, by have hx := x.isLt; split_ifs <;> omega⟩

private lemma idxRemove_congr {m : ℕ} {k k' x : Fin (m + 2)} (hk : k' = k) :
    idxRemove k' x = idxRemove k x := by cases hk; rfl

private lemma succAbove_idxRemove {m : ℕ} {k x : Fin (m + 2)} (hxk : x ≠ k) :
    k.succAbove (idxRemove k x) = x := by
  have hne : x.val ≠ k.val := fun h ↦ hxk (Fin.ext h)
  by_cases h : x.val < k.val
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [idxRemove, Fin.lt_def, h])]
    ext; simp [idxRemove, h]
  · rw [Fin.succAbove_of_le_castSucc _ _ (by simp [idxRemove, Fin.le_def, h]; omega)]
    ext; simp [idxRemove, h]; omega

private lemma idxRemove_succAbove {m : ℕ} (k : Fin (m + 2)) (a : Fin (m + 1)) :
    idxRemove k (k.succAbove a) = a := by
  by_cases h : a.castSucc < k
  · have hlt : a.val < k.val := h
    rw [Fin.succAbove_of_castSucc_lt _ _ h]; ext; simp [idxRemove, hlt]
  · have hk : ¬(a.val + 1 < k.val) := by have : k.val ≤ a.val := le_of_not_gt h; omega
    rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]
    ext; simp [idxRemove, hk]

private lemma idxRemove_lt_idxRemove {m : ℕ} {k x y : Fin (m + 2)}
    (hxk : x ≠ k) (hyk : y ≠ k) (hxy : x < y) : idxRemove k x < idxRemove k y := by
  have h1 : x.val ≠ k.val := fun h ↦ hxk (Fin.ext h)
  have h2 : y.val ≠ k.val := fun h ↦ hyk (Fin.ext h)
  have h3 : x.val < y.val := hxy; simp only [idxRemove, Fin.lt_def]; split_ifs <;> omega

private def idxRemoveTwo {n : ℕ} {i j : Fin (n + 3)} (hij : i < j) (k : Fin (n + 3)) :
    Fin (n + 1) :=
  ⟨if k.val < i.val then k.val else if k.val < j.val then k.val - 1 else k.val - 2, by
    have hk := k.isLt; have hij' : i.val < j.val := hij; split_ifs <;> omega⟩

private lemma idxRemoveTwo_congr {n : ℕ} {i i' j j' k : Fin (n + 3)} (hi : i' = i) (hj : j' = j)
    (h' : i' < j') (h : i < j) : idxRemoveTwo h' k = idxRemoveTwo h k := by cases hi; cases hj; rfl

private lemma omitTwo_idxRemoveTwo {n : ℕ} {i j k : Fin (n + 3)} (hij : i < j)
    (hki : k ≠ i) (hkj : k ≠ j) : omitTwo i j (idxRemoveTwo hij k) = k := by
  have h1 : k.val ≠ i.val := fun h ↦ hki (Fin.ext h)
  have h2 : k.val ≠ j.val := fun h ↦ hkj (Fin.ext h)
  have h3 : i.val < j.val := hij
  ext; rw [omitTwo_val_of_lt hij]; simp only [idxRemoveTwo]; split_ifs <;> omega

private lemma idxRemoveTwo_omitTwo {n : ℕ} {i j : Fin (n + 3)} (hij : i < j) (r : Fin (n + 1)) :
    idxRemoveTwo hij (omitTwo i j r) = r := by
  have h1 : (omitTwo i j r).val ≠ i.val := fun h ↦ omitTwo_ne_left hij.ne r (Fin.ext h)
  have h2 : (omitTwo i j r).val ≠ j.val := fun h ↦ omitTwo_ne_right hij.ne r (Fin.ext h)
  have h3 : i.val < j.val := hij
  ext; simp only [idxRemoveTwo, omitTwo_val_of_lt hij]; split_ifs <;> omega

private lemma idxRemoveTwo_lt_idxRemoveTwo {n : ℕ} {a b x y : Fin (n + 3)} (hab : a < b)
    (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b) (hxy : x < y) :
    idxRemoveTwo hab x < idxRemoveTwo hab y := by
  have hxa' : x.val ≠ a.val := fun h ↦ hxa (Fin.ext h)
  have hxb' : x.val ≠ b.val := fun h ↦ hxb (Fin.ext h)
  have hya' : y.val ≠ a.val := fun h ↦ hya (Fin.ext h)
  have hyb' : y.val ≠ b.val := fun h ↦ hyb (Fin.ext h)
  have hab' : a.val < b.val := hab; have hxy' : x.val < y.val := hxy
  simp only [idxRemoveTwo, Fin.lt_def]; split_ifs <;> omega

private lemma range_omitTwo_comp {n : ℕ} {a b : Fin (n + 4)} {c d : Fin (n + 2)}
    (hab : a ≠ b) (hcd : c ≠ d) :
    Set.range (omitTwo a b ∘ omitTwo c d) =
      ({a, b, omitTwo a b c, omitTwo a b d} : Set (Fin (n + 4)))ᶜ := by
  ext z; simp only [Set.mem_range, Function.comp_apply, Set.mem_compl_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, not_or]; constructor
  · rintro ⟨w, rfl⟩
    exact ⟨omitTwo_ne_left hab _, omitTwo_ne_right hab _,
      fun h ↦ omitTwo_ne_left hcd w (omitTwo_injective hab h),
      fun h ↦ omitTwo_ne_right hcd w (omitTwo_injective hab h)⟩
  · rintro ⟨hza, hzb, hzc, hzd⟩
    obtain ⟨u, hu⟩ := (range_omitTwo hab).ge (not_or.mpr ⟨hza, hzb⟩)
    obtain ⟨w, hw⟩ := (range_omitTwo hcd).ge
      (not_or.mpr ⟨fun h ↦ hzc (hu ▸ congrArg _ h), fun h ↦ hzd (hu ▸ congrArg _ h)⟩)
    exact ⟨w, hw ▸ hu⟩

private def tri1ToTri2 {n : ℕ} :
    (PairLT (n + 3) × Fin (n + 1)) ≃ (Fin (n + 3) × PairLT (n + 2)) where
  toFun := fun ⟨⟨⟨i, j⟩, hij⟩, r⟩ ↦
    let k := omitTwo i j r
    ⟨k, ⟨⟨idxRemove k i, idxRemove k j⟩, idxRemove_lt_idxRemove
      (omitTwo_ne_left hij.ne r).symm (omitTwo_ne_right hij.ne r).symm hij⟩⟩
  invFun := fun ⟨k, ⟨⟨a, b⟩, hab⟩⟩ ↦
    ⟨⟨⟨k.succAbove a, k.succAbove b⟩, Fin.strictMono_succAbove k hab⟩,
      idxRemoveTwo (Fin.strictMono_succAbove k hab) k⟩
  left_inv := fun ⟨⟨⟨i, j⟩, hij⟩, r⟩ ↦ by
    dsimp only
    have hki := (omitTwo_ne_left hij.ne r).symm; have hkj := (omitTwo_ne_right hij.ne r).symm
    have ha := succAbove_idxRemove hki; have hb := succAbove_idxRemove hkj
    refine Prod.ext (Subtype.ext (Prod.ext ha hb)) ?_
    have hlt := Fin.strictMono_succAbove (omitTwo i j r) (idxRemove_lt_idxRemove hki hkj hij)
    rw [idxRemoveTwo_congr ha hb hlt hij, idxRemoveTwo_omitTwo]
  right_inv := fun ⟨k, ⟨⟨a, b⟩, hab⟩⟩ ↦ by
    dsimp only
    have hk : omitTwo (k.succAbove a) (k.succAbove b)
        (idxRemoveTwo (Fin.strictMono_succAbove k hab) k) = k :=
      omitTwo_idxRemoveTwo _ (Fin.ne_succAbove k a) (Fin.ne_succAbove k b)
    have ha' : idxRemove (omitTwo (k.succAbove a) (k.succAbove b)
        (idxRemoveTwo (Fin.strictMono_succAbove k hab) k)) (k.succAbove a) = a := by
      rw [idxRemove_congr hk, idxRemove_succAbove]
    have hb' : idxRemove (omitTwo (k.succAbove a) (k.succAbove b)
        (idxRemoveTwo (Fin.strictMono_succAbove k hab) k)) (k.succAbove b) = b := by
      rw [idxRemove_congr hk, idxRemove_succAbove]
    exact Prod.ext hk (Subtype.ext (Prod.ext ha' hb'))

private lemma tri1ToTri2_comp {n : ℕ} (x : PairLT (n + 3) × Fin (n + 1)) :
    let y := tri1ToTri2 x
    omitTwo x.1.1.1 x.1.1.2 ∘ x.2.succAbove = y.1.succAbove ∘ omitTwo y.2.1.1 y.2.1.2 := by
  rcases x with ⟨⟨⟨i, j⟩, hij⟩, r⟩; change i < j at hij
  dsimp only; simp only [tri1ToTri2, Equiv.coe_fn_mk]
  set k := omitTwo i j r
  have hki := (omitTwo_ne_left hij.ne r).symm; have hkj := (omitTwo_ne_right hij.ne r).symm
  have hka := succAbove_idxRemove hki; have hkb := succAbove_idxRemove hkj
  have hab := idxRemove_lt_idxRemove hki hkj hij
  refine strictMono_eq_of_range_eq ((omitTwo_strictMono hij.ne).comp (Fin.strictMono_succAbove r))
    ((Fin.strictMono_succAbove k).comp (omitTwo_strictMono hab.ne)) ?_
  rw [Set.range_comp, Set.range_comp, Fin.range_succAbove, range_omitTwo hab.ne]
  ext z; simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_insert_iff,
    not_or]; constructor
  · rintro ⟨t, htr, rfl⟩
    obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq (fun h ↦ htr (omitTwo_injective hij.ne h))
    exact ⟨y, ⟨fun hya ↦ omitTwo_ne_left hij.ne t (hy.symm.trans (hya ▸ hka)),
      fun hyb ↦ omitTwo_ne_right hij.ne t (hy.symm.trans (hyb ▸ hkb))⟩, hy⟩
  · rintro ⟨y, ⟨hya, hyb⟩, rfl⟩
    obtain ⟨t, ht⟩ := (range_omitTwo hij.ne).ge (not_or.mpr
      ⟨fun h ↦ hya (Fin.succAbove_right_injective (h.trans hka.symm)),
       fun h ↦ hyb (Fin.succAbove_right_injective (h.trans hkb.symm))⟩)
    exact ⟨t, fun htr ↦ Fin.ne_succAbove k y (ht.symm.trans (congrArg _ htr)).symm, ht⟩

private def ord3SumEquivTri1 (n : ℕ) :
    (Ord3 n ⊕ Ord3 n ⊕ Ord3 n) ≃ (PairLT (n + 3) × Fin (n + 1)) where
  toFun
    | Sum.inl ⟨⟨a, b, c⟩, hab, _⟩ => ⟨⟨⟨a, b⟩, hab⟩, idxRemoveTwo hab c⟩
    | Sum.inr (Sum.inl ⟨⟨a, b, c⟩, _, hbc⟩) => ⟨⟨⟨b, c⟩, hbc⟩, idxRemoveTwo hbc a⟩
    | Sum.inr (Sum.inr ⟨⟨a, b, c⟩, hab, hbc⟩) =>
      ⟨⟨⟨a, c⟩, hab.trans hbc⟩, idxRemoveTwo (hab.trans hbc) b⟩
  invFun := fun ⟨⟨⟨i, j⟩, hij⟩, r⟩ ↦
    let k := omitTwo i j r
    if hki : k < i then Sum.inr (Sum.inl ⟨⟨k, i, j⟩, hki, hij⟩)
    else if hkj : k < j then Sum.inr (Sum.inr ⟨⟨i, k, j⟩,
      lt_of_le_of_ne (not_lt.mp hki) (omitTwo_ne_left hij.ne r).symm, hkj⟩)
    else Sum.inl ⟨⟨i, j, k⟩, hij, lt_of_le_of_ne (not_lt.mp hkj) (omitTwo_ne_right hij.ne r).symm⟩
  left_inv x := by
    rcases x with ⟨⟨a, b, c⟩, hab, hbc⟩ | ⟨⟨a, b, c⟩, hab, hbc⟩ | ⟨⟨a, b, c⟩, hab, hbc⟩ <;>
      dsimp only
    · have hk := omitTwo_idxRemoveTwo hab (hab.trans hbc).ne' hbc.ne'
      rw [dite_eq_right (by rw [hk]; exact not_lt_of_gt (hab.trans hbc)),
        dite_eq_right (by rw [hk]; exact not_lt_of_gt hbc)]
      congr 1; apply Subtype.ext; simp [hk]
    · have hk := omitTwo_idxRemoveTwo hbc hab.ne (hab.trans hbc).ne
      rw [dite_eq_left (by rw [hk]; exact hab)]; congr 2; apply Subtype.ext; simp [hk]
    · have hk := omitTwo_idxRemoveTwo (hab.trans hbc) hab.ne' hbc.ne
      rw [dite_eq_right (by rw [hk]; exact not_lt_of_gt hab), dite_eq_left (by rw [hk]; exact hbc)]
      congr 2; apply Subtype.ext; simp [hk]
  right_inv := fun ⟨⟨⟨i, j⟩, hij⟩, r⟩ ↦ by
    dsimp only; set k := omitTwo i j r; by_cases hki : k < i
    · rw [dite_eq_left hki]; exact Prod.ext rfl (idxRemoveTwo_omitTwo hij r)
    · rw [dite_eq_right hki]; by_cases hkj : k < j
      · rw [dite_eq_left hkj]; exact Prod.ext rfl (idxRemoveTwo_omitTwo hij r)
      · rw [dite_eq_right hkj]; exact Prod.ext rfl (idxRemoveTwo_omitTwo hij r)

private lemma omitTwo_succAbove_eq_of_triple {n : ℕ} {a b c x y z u v w : Fin (n + 3)}
    (hxy : x < y) (hzx : z ≠ x) (hzy : z ≠ y) (huv : u < v) (hwu : w ≠ u) (hwv : w ≠ v)
    (hset : ({x, y, z} : Set (Fin (n + 3))) = {a, b, c})
    (hset' : ({u, v, w} : Set (Fin (n + 3))) = {a, b, c}) :
    omitTwo x y ∘ (idxRemoveTwo hxy z).succAbove =
      omitTwo u v ∘ (idxRemoveTwo huv w).succAbove := by
  refine strictMono_eq_of_range_eq ((omitTwo_strictMono hxy.ne).comp (Fin.strictMono_succAbove _))
    ((omitTwo_strictMono huv.ne).comp (Fin.strictMono_succAbove _)) ?_
  have hrange : ∀ {p q s : Fin (n + 3)} (hpq : p < q) (hsp : s ≠ p) (hsq : s ≠ q),
      Set.range (omitTwo p q ∘ (idxRemoveTwo hpq s).succAbove) =
        ({p, q, s} : Set (Fin (n + 3)))ᶜ := by
    intro p q s hpq hsp hsq; ext t
    simp only [Set.mem_range, Function.comp_apply, Set.mem_compl_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or]; constructor
    · rintro ⟨k, rfl⟩; set m := (idxRemoveTwo hpq s).succAbove k
      exact ⟨omitTwo_ne_left hpq.ne m, omitTwo_ne_right hpq.ne m, fun heq ↦ Fin.ne_succAbove _ k
        (omitTwo_injective hpq.ne (heq.trans (omitTwo_idxRemoveTwo hpq hsp hsq).symm)).symm⟩
    · rintro ⟨htp, htq, hts⟩
      obtain ⟨m, hm⟩ := (range_omitTwo hpq.ne).ge (not_or.mpr ⟨htp, htq⟩)
      have hm_ne : m ≠ idxRemoveTwo hpq s := fun heq ↦
        hts (hm.symm.trans ((congrArg (omitTwo p q) heq).trans (omitTwo_idxRemoveTwo hpq hsp hsq)))
      obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hm_ne
      exact ⟨k, hk ▸ hm⟩
  rw [hrange hxy hzx hzy, hrange huv hwu hwv, hset, hset']

end FinHelpers

section ComplexIdentity

variable {R A V : Type*} [CommRing R] [NonUnitalNonAssocCommRing A] [Module R A]
  [AddCommGroup V] [Module R V]

/-- The zero linear map `0 : A →ₗ[R] Module.End R V` is a representation of `A`. -/
theorem isRep_zero : IsRep (0 : A →ₗ[R] Module.End R V) := by rw [isRep_iff]; intro x y v; simp

private lemma pieceA_zero {n : ℕ} (ρ : A →ₗ[R] Module.End R V) (hρ : IsRep ρ)
    (g : A [⋀^Fin (n + 1)]→ₗ[R] V) (v : Fin (n + 3) → A) :
    (∑ i : Fin (n + 3), ∑ a : Fin (n + 2),
        ρ (v i) (ρ (v (i.succAbove a)) (g (v ∘ i.succAbove ∘ a.succAbove)))) +
      (∑ i : Fin (n + 3), ∑ j ∈ Finset.Ioi i, ρ (v i * v j) (g (v ∘ omitTwo i j))) = 0 := by
  rw [sum_double_succAbove_eq_sum_pairs (n := n) (fun x y s ↦ ρ (v x) (ρ (v y) (g (v ∘ s)))),
    sum_Ioi_eq_sum_pairs (fun i j : Fin (n + 3) ↦ ρ (v i * v j) (g (v ∘ omitTwo i j))),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [(isRep_iff ρ).mp hρ (v p.1.1) (v p.1.2) (g (v ∘ omitTwo p.1.1 p.1.2))]; abel

private lemma pieceB_eq {n : ℕ} (ρ : A →ₗ[R] Module.End R V)
    (g : A [⋀^Fin (n + 1)]→ₗ[R] V) (v : Fin (n + 3) → A) :
    (∑ i : Fin (n + 3), ∑ j ∈ Finset.Ioi i, ∑ r : Fin (n + 1),
        ρ (v (omitTwo i j r)) (g (Fin.cons (v i * v j) (v ∘ omitTwo i j ∘ r.succAbove)))) =
      ∑ k : Fin (n + 3), ∑ a : Fin (n + 2), ∑ b ∈ Finset.Ioi a,
        ρ (v k) (g (Fin.cons (v (k.succAbove a) * v (k.succAbove b))
          (v ∘ k.succAbove ∘ omitTwo a b))) := by
  rw [sum_Ioi_eq_sum_pairs (m := n + 3), ← Fintype.sum_prod_type']
  simp_rw [sum_Ioi_eq_sum_pairs (m := n + 2)]; rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv tri1ToTri2 _ _ fun ⟨⟨⟨i, j⟩, hij⟩, r⟩ ↦ ?_
  have ha := succAbove_idxRemove (omitTwo_ne_left hij.ne r).symm
  have hb := succAbove_idxRemove (omitTwo_ne_right hij.ne r).symm
  have hcomp := tri1ToTri2_comp ⟨⟨⟨i, j⟩, hij⟩, r⟩
  dsimp only at hcomp; simp only [tri1ToTri2, Equiv.coe_fn_mk] at hcomp ⊢; rw [ha, hb, ← hcomp]

private lemma pieceC_zero [IsJacobiJordan A] {n : ℕ}
    (g : A [⋀^Fin (n + 1)]→ₗ[R] V) (v : Fin (n + 3) → A) :
    (∑ i : Fin (n + 3), ∑ j ∈ Finset.Ioi i, ∑ r : Fin (n + 1),
        g (Fin.cons ((v i * v j) * v (omitTwo i j r))
          (v ∘ omitTwo i j ∘ r.succAbove))) = 0 := by
  rw [sum_Ioi_eq_sum_pairs (m := n + 3), ← Fintype.sum_prod_type',
    ← Fintype.sum_equiv (ord3SumEquivTri1 n) _
      (fun y ↦ g (Fin.cons ((v y.1.1.1 * v y.1.1.2) * v (omitTwo y.1.1.1 y.1.1.2 y.2))
        (v ∘ omitTwo y.1.1.1 y.1.1.2 ∘ y.2.succAbove))) (fun _ ↦ rfl),
    Fintype.sum_sum_type, Fintype.sum_sum_type, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun ⟨⟨a, b, c⟩, hab, hbc⟩ _ ↦ ?_
  have hac : a < c := hab.trans hbc; simp only [ord3SumEquivTri1, Equiv.coe_fn_mk]
  have hc2 := omitTwo_succAbove_eq_of_triple hbc hab.ne hac.ne hab hac.ne' hbc.ne'
    (by ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto) rfl
  have hc3 := omitTwo_succAbove_eq_of_triple hac hab.ne' hbc.ne hab hac.ne' hbc.ne'
    (by ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto) rfl
  rw [omitTwo_idxRemoveTwo hab hac.ne' hbc.ne', omitTwo_idxRemoveTwo hbc hab.ne hac.ne,
    omitTwo_idxRemoveTwo hac hab.ne' hbc.ne, hc2, hc3]
  set w : Fin n → A := v ∘ omitTwo a b ∘ (idxRemoveTwo hab c).succAbove
  change g.toMultilinearMap (Fin.cons ((v a * v b) * v c) w) +
    (g.toMultilinearMap (Fin.cons ((v b * v c) * v a) w) +
      g.toMultilinearMap (Fin.cons ((v a * v c) * v b) w)) = 0
  rw [← add_assoc, ← MultilinearMap.cons_add, ← MultilinearMap.cons_add, mul_comm (v a) (v c),
    IsJacobiJordan.jacobi (v a) (v b) (v c)]
  exact g.toMultilinearMap.map_coord_zero 0 (by simp)

private lemma pieceD_zero {m : ℕ} (g : A [⋀^Fin (m + 2)]→ₗ[R] V) (v : Fin (m + 4) → A) :
    (∑ i : Fin (m + 4), ∑ j ∈ Finset.Ioi i, ∑ r : Fin (m + 2), ∑ s ∈ Finset.Ioi r,
        g (Fin.cons (v i * v j) (Fin.cons (v (omitTwo i j r) * v (omitTwo i j s))
          (v ∘ omitTwo i j ∘ omitTwo r s)))) = 0 := by
  simp_rw [sum_Ioi_eq_sum_pairs (m := m + 2)]
  rw [sum_Ioi_eq_sum_pairs (m := m + 4), ← Fintype.sum_prod_type']
  let swapQ : PairLT (m + 4) × PairLT (m + 2) → PairLT (m + 4) × PairLT (m + 2) :=
    fun ⟨⟨⟨i, j⟩, hij⟩, ⟨⟨r, s⟩, hrs⟩⟩ ↦
      let i' := omitTwo i j r; let j' := omitTwo i j s
      let hi'j' : i' < j' := omitTwo_strictMono hij.ne hrs
      ⟨⟨⟨i', j'⟩, hi'j'⟩, ⟨⟨idxRemoveTwo hi'j' i, idxRemoveTwo hi'j' j⟩,
        idxRemoveTwo_lt_idxRemoveTwo hi'j' (omitTwo_ne_left hij.ne r).symm
          (omitTwo_ne_left hij.ne s).symm (omitTwo_ne_right hij.ne r).symm
          (omitTwo_ne_right hij.ne s).symm hij⟩⟩
  refine Finset.sum_involution (fun q _ ↦ swapQ q) ?_ ?_ (fun _ _ ↦ Finset.mem_univ _) ?_
  · rintro ⟨⟨⟨i, j⟩, hij⟩, ⟨⟨r, s⟩, hrs⟩⟩ _; dsimp only [swapQ]
    set i' := omitTwo i j r; set j' := omitTwo i j s
    have hi'j' := omitTwo_strictMono hij.ne hrs
    set r' := idxRemoveTwo hi'j' i; set s' := idxRemoveTwo hi'j' j
    have hi'_eq := omitTwo_idxRemoveTwo hi'j'
      (omitTwo_ne_left hij.ne r).symm (omitTwo_ne_left hij.ne s).symm
    have hj'_eq := omitTwo_idxRemoveTwo hi'j'
      (omitTwo_ne_right hij.ne r).symm (omitTwo_ne_right hij.ne s).symm
    have hrs' := idxRemoveTwo_lt_idxRemoveTwo hi'j' (omitTwo_ne_left hij.ne r).symm
      (omitTwo_ne_left hij.ne s).symm (omitTwo_ne_right hij.ne r).symm
      (omitTwo_ne_right hij.ne s).symm hij
    have hcomp_eq : omitTwo i' j' ∘ omitTwo r' s' = omitTwo i j ∘ omitTwo r s := by
      refine strictMono_eq_of_range_eq
        ((omitTwo_strictMono hi'j'.ne).comp (omitTwo_strictMono hrs'.ne))
        ((omitTwo_strictMono hij.ne).comp (omitTwo_strictMono hrs.ne)) ?_
      rw [range_omitTwo_comp hi'j'.ne hrs'.ne, range_omitTwo_comp hij.ne hrs.ne, hi'_eq, hj'_eq]
      ext z; simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hi'_eq, hj'_eq, hcomp_eq, cons_cons_swap_zero_one]
    have hswap := g.map_swap (Fin.cons (v i' * v j') (Fin.cons (v i * v j)
      (v ∘ omitTwo i j ∘ omitTwo r s))) (Fin.zero_ne_one : (0 : Fin (m + 2)) ≠ 1)
    change g (Fin.cons (v i' * v j') (Fin.cons (v i * v j)
        (v ∘ omitTwo i j ∘ omitTwo r s)) ∘ ⇑(Equiv.swap 0 1)) +
      g (Fin.cons (v i' * v j') (Fin.cons (v i * v j) (v ∘ omitTwo i j ∘ omitTwo r s))) = 0
    rw [hswap, neg_add_cancel]
  · rintro ⟨⟨⟨i, j⟩, hij⟩, ⟨⟨r, s⟩, _⟩⟩ _ _ hself
    exact omitTwo_ne_left hij.ne r (congrArg (fun q ↦ q.1.1.1) hself)
  · rintro ⟨⟨⟨i, j⟩, hij⟩, ⟨⟨r, s⟩, hrs⟩⟩ _; dsimp only [swapQ]
    set i' := omitTwo i j r; set j' := omitTwo i j s
    have hi'j' := omitTwo_strictMono hij.ne hrs
    have hi'' := omitTwo_idxRemoveTwo hi'j'
      (omitTwo_ne_left hij.ne r).symm (omitTwo_ne_left hij.ne s).symm
    have hj'' := omitTwo_idxRemoveTwo hi'j'
      (omitTwo_ne_right hij.ne r).symm (omitTwo_ne_right hij.ne s).symm
    have hrs' := idxRemoveTwo_lt_idxRemoveTwo hi'j' (omitTwo_ne_left hij.ne r).symm
      (omitTwo_ne_left hij.ne s).symm (omitTwo_ne_right hij.ne r).symm
      (omitTwo_ne_right hij.ne s).symm hij
    have hi''j'' := omitTwo_strictMono hi'j'.ne hrs'
    exact Prod.ext (Subtype.ext (Prod.ext hi'' hj'')) (Subtype.ext (Prod.ext
      ((idxRemoveTwo_congr hi'' hj'' hi''j'' hij).trans (idxRemoveTwo_omitTwo hij r))
      ((idxRemoveTwo_congr hi'' hj'' hi''j'' hij).trans (idxRemoveTwo_omitTwo hij s))))

private lemma pieceCD_zero [IsJacobiJordan A] {n : ℕ} (g : A [⋀^Fin (n + 1)]→ₗ[R] V)
    (v : Fin (n + 3) → A) :
    (∑ i : Fin (n + 3), ∑ j ∈ Finset.Ioi i, ∑ a : Fin (n + 2), ∑ b ∈ Finset.Ioi a,
        let w := Fin.cons (v i * v j) (v ∘ omitTwo i j)
        g (Fin.cons (w a * w b) (w ∘ omitTwo a b))) = 0 := by
  cases n with
  | zero =>
    change (∑ i : Fin 3, ∑ j ∈ Finset.Ioi i, ∑ a : Fin 2, ∑ b ∈ Finset.Ioi a,
        let w := Fin.cons (v i * v j) (v ∘ omitTwo i j)
        g (Fin.cons (w a * w b) (w ∘ omitTwo a b))) = 0
    simp_rw [sum_Ioi_fin2]
    rw [show (∑ i : Fin 3, ∑ j ∈ Finset.Ioi i, let w := Fin.cons (v i * v j) (v ∘ omitTwo i j)
        g (Fin.cons (w 0 * w 1) (w ∘ omitTwo 0 1))) = ∑ i : Fin 3, ∑ j ∈ Finset.Ioi i, ∑ r : Fin 1,
        g (Fin.cons ((v i * v j) * v (omitTwo i j r)) (v ∘ omitTwo i j ∘ r.succAbove)) from
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [Fin.sum_univ_one]; have hc : Fin.cons (v i * v j) (v ∘ omitTwo i j) ∘
          omitTwo (0 : Fin 2) 1 = v ∘ omitTwo i j ∘ (0 : Fin 1).succAbove := by
          rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, omitTwo_zero_succ]; rfl
        dsimp only; rw [hc]; rfl]
    exact pieceC_zero g v
  | succ m =>
    have hsplit : ∀ i : Fin (m + 4), ∀ j ∈ Finset.Ioi i,
        (∑ a : Fin (m + 3), ∑ b ∈ Finset.Ioi a, let w := Fin.cons (v i * v j) (v ∘ omitTwo i j)
            g (Fin.cons (w a * w b) (w ∘ omitTwo a b))) =
          (∑ r : Fin (m + 2), g (Fin.cons ((v i * v j) * v (omitTwo i j r))
              (v ∘ omitTwo i j ∘ r.succAbove))) -
            ∑ r : Fin (m + 2), ∑ s ∈ Finset.Ioi r,
              g (Fin.cons (v i * v j) (Fin.cons (v (omitTwo i j r) * v (omitTwo i j s))
                (v ∘ omitTwo i j ∘ omitTwo r s))) := by
      intro i j _; dsimp only; rw [Fin.sum_univ_succ, sub_eq_add_neg]; congr 1
      · rw [sum_Ioi_zero]; refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [omitTwo_zero_succ]; rfl
      · rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [sum_Ioi_succ, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hc : Fin.cons (v i * v j) (v ∘ omitTwo i j) ∘ omitTwo r.succ s.succ =
            Fin.cons (v i * v j) (v ∘ omitTwo i j ∘ omitTwo r s) := by
          rw [omitTwo_succ_succ (Finset.mem_Ioi.mp hs), cons_comp_cons_succ]; rfl
        have h1 : (Fin.cons (v i * v j) (v ∘ omitTwo i j) : Fin (m + 3) → A) r.succ =
            v (omitTwo i j r) := by simp
        have h2 : (Fin.cons (v i * v j) (v ∘ omitTwo i j) : Fin (m + 3) → A) s.succ =
            v (omitTwo i j s) := by simp
        rw [h1, h2, hc, cons_cons_swap_zero_one, g.map_swap (Fin.cons (v i * v j) _)
          (Fin.zero_ne_one : (0 : Fin (m + 2)) ≠ 1)]
    have htot : (∑ i : Fin (m + 4), ∑ j ∈ Finset.Ioi i, ∑ a : Fin (m + 3), ∑ b ∈ Finset.Ioi a,
          let w := Fin.cons (v i * v j) (v ∘ omitTwo i j)
          g (Fin.cons (w a * w b) (w ∘ omitTwo a b))) =
        (∑ i : Fin (m + 4), ∑ j ∈ Finset.Ioi i, ∑ r : Fin (m + 2),
          g (Fin.cons ((v i * v j) * v (omitTwo i j r)) (v ∘ omitTwo i j ∘ r.succAbove))) -
        ∑ i : Fin (m + 4), ∑ j ∈ Finset.Ioi i, ∑ r : Fin (m + 2), ∑ s ∈ Finset.Ioi r,
          g (Fin.cons (v i * v j) (Fin.cons (v (omitTwo i j r) * v (omitTwo i j s))
            (v ∘ omitTwo i j ∘ omitTwo r s))) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j hj ↦ hsplit i j hj
    rw [htot, pieceC_zero g v, pieceD_zero g v, sub_zero]

section ComplexMain

variable [SMulCommClass R A A] [IsScalarTower R A A]

/-- **General zigzag cochain complex identity**: `d^{p+1} ∘ δ^p = 0` in every degree `p : ℕ`,
for every Jacobi–Jordan `R`-algebra `A` and every representation `(V, ρ)`. -/
theorem zigzagD_comp_zigzagDelta [IsJacobiJordan A] {ρ : A →ₗ[R] Module.End R V}
    (hρ : IsRep ρ) (p : ℕ) : (zigzagD ρ (p + 1)).comp (zigzagDelta ρ p) = 0 := by
  ext g v; simp only [LinearMap.comp_apply, LinearMap.zero_apply, zero_apply]
  cases p with
  | zero =>
    rw [zigzagD_succ_apply, sum_Ioi_fin2, Fin.sum_univ_two, zigzagDelta_zero_apply,
      zigzagDelta_zero_apply, zigzagDelta_zero_apply, show (v ∘ (0 : Fin 2).succAbove) 0 = v 1
        from rfl, show (v ∘ (1 : Fin 2).succAbove) 0 = v 0 from rfl, Fin.cons_zero,
      (isRep_iff ρ).mp hρ (v 0) (v 1) (g Fin.elim0)]; abel
  | succ n =>
    rw [zigzagD_succ_apply]
    have hS1 : (∑ i : Fin (n + 3), ρ (v i) (zigzagDelta ρ (n + 1) g (v ∘ i.succAbove))) =
          (∑ i : Fin (n + 3), ∑ a : Fin (n + 2),
            ρ (v i) (ρ (v (i.succAbove a)) (g (v ∘ i.succAbove ∘ a.succAbove)))) -
          (∑ i : Fin (n + 3), ∑ a : Fin (n + 2), ∑ b ∈ Finset.Ioi a,
            ρ (v i) (g (Fin.cons (v (i.succAbove a) * v (i.succAbove b))
              (v ∘ i.succAbove ∘ omitTwo a b)))) := by
      simp only [zigzagDelta_succ_apply, map_sub, map_sum, Finset.sum_sub_distrib]; rfl
    have hpart1 : ∀ i : Fin (n + 3), ∀ j ∈ Finset.Ioi i,
        let w : Fin (n + 2) → A := Fin.cons (v i * v j) (v ∘ omitTwo i j)
        ∑ k : Fin (n + 2), ρ (w k) (g (w ∘ k.succAbove)) =
          ρ (v i * v j) (g (v ∘ omitTwo i j)) + ∑ r : Fin (n + 1), ρ (v (omitTwo i j r))
            (g (Fin.cons (v i * v j) (v ∘ omitTwo i j ∘ r.succAbove))) := by
      intro i j _; dsimp only; rw [Fin.sum_univ_succ]; congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [cons_comp_succ_succAbove]; rfl
    have hS2 : (∑ i : Fin (n + 3), ∑ j ∈ Finset.Ioi i,
            zigzagDelta ρ (n + 1) g (Fin.cons (v i * v j) (v ∘ omitTwo i j))) =
          (∑ i : Fin (n + 3), ∑ j ∈ Finset.Ioi i, ρ (v i * v j) (g (v ∘ omitTwo i j))) +
          (∑ i : Fin (n + 3), ∑ j ∈ Finset.Ioi i, ∑ r : Fin (n + 1),
            ρ (v (omitTwo i j r)) (g (Fin.cons (v i * v j) (v ∘ omitTwo i j ∘ r.succAbove)))) -
          (∑ i : Fin (n + 3), ∑ j ∈ Finset.Ioi i, ∑ a : Fin (n + 2), ∑ b ∈ Finset.Ioi a,
            let w := Fin.cons (v i * v j) (v ∘ omitTwo i j)
            g (Fin.cons (w a * w b) (w ∘ omitTwo a b))) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ by
        rw [zigzagDelta_succ_apply, hpart1 i j hj]
    rw [hS1, hS2, pieceCD_zero g v, pieceB_eq ρ g v, sub_zero,
      show ∀ x y z : V, (x - y) + (z + y) = x + z from fun _ _ _ ↦ by abel,
      pieceA_zero ρ hρ g v]

/-- Pointwise form of `zigzagD_comp_zigzagDelta`: `d^{p+1}(δ^p(g)) = 0`. -/
theorem zigzagD_zigzagDelta_eq_zero [IsJacobiJordan A] {ρ : A →ₗ[R] Module.End R V}
    (hρ : IsRep ρ) (p : ℕ) (g : A [⋀^Fin p]→ₗ[R] V) :
    zigzagD ρ (p + 1) (zigzagDelta ρ p g) = 0 :=
  LinearMap.congr_fun (zigzagD_comp_zigzagDelta hρ p) g

/-- For every linear map `ρ : A →ₗ[R] Module.End R V` and alternating `1`-cochain `g`,
`δ¹(g)` is a symmetric `2`-cochain. -/
theorem zigzagDelta_one_isSymmetric (ρ : A →ₗ[R] Module.End R V) (g : A [⋀^Fin 1]→ₗ[R] V) :
    MultilinearMap.IsSymmetric (zigzagDelta ρ 1 g) := by
  rw [← mem_zigzagSymSubmodule_iff, mem_zigzagSymSubmodule_two_iff]; intro x y
  rw [zigzagDelta_succ_apply, zigzagDelta_succ_apply, sum_Ioi_fin2, sum_Ioi_fin2,
    Fin.sum_univ_two, Fin.sum_univ_two,
    show (![x, y] ∘ (0 : Fin 2).succAbove) = ![y] from by ext i; fin_cases i; rfl,
    show (![x, y] ∘ (1 : Fin 2).succAbove) = ![x] from by ext i; fin_cases i; rfl,
    show (![y, x] ∘ (0 : Fin 2).succAbove) = ![x] from by ext i; fin_cases i; rfl,
    show (![y, x] ∘ (1 : Fin 2).succAbove) = ![y] from by ext i; fin_cases i; rfl,
    show Fin.cons (α := fun _ ↦ A) (![x, y] 0 * ![x, y] 1) (![x, y] ∘ omitTwo (0 : Fin 2) 1) =
        Fin.cons (α := fun _ ↦ A) (![y, x] 0 * ![y, x] 1) (![y, x] ∘ omitTwo (0 : Fin 2) 1)
      from by ext i; fin_cases i; simp [mul_comm]]
  change ρ x (g ![y]) + ρ y (g ![x]) - _ = ρ y (g ![x]) + ρ x (g ![y]) - _
  rw [add_comm (ρ x (g ![y]))]

/-- For the trivial representation `ρ = 0`, `δ²(g)` is a symmetric `3`-cochain for every
alternating `2`-cochain `g`. -/
theorem zigzagDelta_two_zero_isSymmetric (g : A [⋀^Fin 2]→ₗ[R] V) :
    MultilinearMap.IsSymmetric (zigzagDelta (0 : A →ₗ[R] Module.End R V) 2 g) := by
  have hformula : ∀ w : Fin 3 → A, zigzagDelta (0 : A →ₗ[R] Module.End R V) 2 g w =
      -(g ![w 0 * w 1, w 2] + g ![w 0 * w 2, w 1] + g ![w 1 * w 2, w 0]) := by
    intro w; rw [zigzagDelta_succ_apply, sum_Ioi_fin3]
    rw [show ∑ i : Fin 3, (0 : A →ₗ[R] Module.End R V) (w i) (g (w ∘ i.succAbove)) = 0 by simp,
      zero_sub,
      show Fin.cons (w 0 * w 1) (w ∘ omitTwo (0 : Fin 3) 1) = ![w 0 * w 1, w 2] from by
        ext k; fin_cases k <;> simp [omitTwo_of_lt],
      show Fin.cons (w 0 * w 2) (w ∘ omitTwo (0 : Fin 3) 2) = ![w 0 * w 2, w 1] from by
        ext k; fin_cases k <;> simp [omitTwo_of_lt],
      show Fin.cons (w 1 * w 2) (w ∘ omitTwo (1 : Fin 3) 2) = ![w 1 * w 2, w 0] from by
        ext k; fin_cases k <;> simp [omitTwo_of_lt]]
  rw [MultilinearMap.isSymmetric_iff]; intro σ v
  rw [hformula (v ∘ σ), hformula v]; congr 1
  have hcases : (σ 0, σ 1, σ 2) = (0, 1, 2) ∨ (σ 0, σ 1, σ 2) = (0, 2, 1) ∨
      (σ 0, σ 1, σ 2) = (1, 0, 2) ∨ (σ 0, σ 1, σ 2) = (1, 2, 0) ∨
      (σ 0, σ 1, σ 2) = (2, 0, 1) ∨ (σ 0, σ 1, σ 2) = (2, 1, 0) := by
    have hab : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    have hac : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
    have hbc : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
    revert hab hac hbc; generalize σ 0 = a; generalize σ 1 = b; generalize σ 2 = c
    revert a b c; decide
  dsimp only [Function.comp_apply]
  rcases hcases with h | h | h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
    rcases h with ⟨h0, h1, h2⟩ <;> rw [h0, h1, h2] <;>
    (try rw [mul_comm (v 1) (v 0)]) <;> (try rw [mul_comm (v 2) (v 0)]) <;>
    (try rw [mul_comm (v 2) (v 1)]) <;> abel

end ComplexMain

end ComplexIdentity

/-! ### 5. Cocycles, coboundaries, and cohomology quotients -/

section Cohomology

variable {R A V : Type*} [CommRing R] [NonUnitalNonAssocCommRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A] [AddCommGroup V] [Module R V]

/-- Degree-`p` zigzag cocycle submodule `Z^p(A, V) = ker(d^p)`. -/
def zigzagCocycle (ρ : A →ₗ[R] Module.End R V) (p : ℕ) :
    Submodule R (MultilinearMap (RingHom.id R) (fun _ : Fin p ↦ A) V) := LinearMap.ker (zigzagD ρ p)

/-- Definitional characterization of `JacobiJordan.zigzagCocycle`. -/
theorem zigzagCocycle_def (ρ : A →ₗ[R] Module.End R V) (p : ℕ) :
    zigzagCocycle ρ p = LinearMap.ker (zigzagD ρ p) := by dsimp [zigzagCocycle]

/-- Membership characterization for `JacobiJordan.zigzagCocycle`. -/
@[simp, grind =]
theorem mem_zigzagCocycle_iff (ρ : A →ₗ[R] Module.End R V) (p : ℕ)
    (c : MultilinearMap (RingHom.id R) (fun _ : Fin p ↦ A) V) :
    c ∈ zigzagCocycle ρ p ↔ zigzagD ρ p c = 0 := by rw [zigzagCocycle_def, LinearMap.mem_ker]

/-- Degree-`p` symmetric zigzag cocycle submodule `Z_{\mathrm{sym}}^p(A, V)`. -/
def zigzagSymCocycle (ρ : A →ₗ[R] Module.End R V) (p : ℕ) :
    Submodule R (MultilinearMap (RingHom.id R) (fun _ : Fin p ↦ A) V) :=
  zigzagCocycle ρ p ⊓ zigzagSymSubmodule R A V p

/-- Definitional characterization of `JacobiJordan.zigzagSymCocycle`. -/
theorem zigzagSymCocycle_def (ρ : A →ₗ[R] Module.End R V) (p : ℕ) :
    zigzagSymCocycle ρ p = zigzagCocycle ρ p ⊓ zigzagSymSubmodule R A V p := by
  dsimp [zigzagSymCocycle]

/-- Membership characterization for `JacobiJordan.zigzagSymCocycle`. -/
@[simp, grind =]
theorem mem_zigzagSymCocycle_iff (ρ : A →ₗ[R] Module.End R V) (p : ℕ)
    (c : MultilinearMap (RingHom.id R) (fun _ : Fin p ↦ A) V) :
    c ∈ zigzagSymCocycle ρ p ↔ zigzagD ρ p c = 0 ∧ MultilinearMap.IsSymmetric c := by
  rw [zigzagSymCocycle_def, Submodule.mem_inf, mem_zigzagCocycle_iff, mem_zigzagSymSubmodule_iff]

/-- Degree-`p` alternating zigzag cocycle submodule `Z_{\mathrm{alt}}^p(A, V)`. -/
def zigzagAltCocycle (ρ : A →ₗ[R] Module.End R V) (p : ℕ) :
    Submodule R (A [⋀^Fin p]→ₗ[R] V) :=
  (zigzagCocycle ρ p).comap AlternatingMap.toMultilinearMapLM

/-- Definitional characterization of `JacobiJordan.zigzagAltCocycle`. -/
theorem zigzagAltCocycle_def (ρ : A →ₗ[R] Module.End R V) (p : ℕ) :
    zigzagAltCocycle ρ p = (zigzagCocycle ρ p).comap AlternatingMap.toMultilinearMapLM := by
  dsimp [zigzagAltCocycle]

/-- Membership characterization for `JacobiJordan.zigzagAltCocycle`. -/
@[simp, grind =]
theorem mem_zigzagAltCocycle_iff (ρ : A →ₗ[R] Module.End R V) (p : ℕ)
    (g : A [⋀^Fin p]→ₗ[R] V) :
    g ∈ zigzagAltCocycle ρ p ↔ zigzagD ρ p g.toMultilinearMap = 0 := by
  rw [zigzagAltCocycle_def, Submodule.mem_comap, mem_zigzagCocycle_iff]; rfl

/-- Degree-`p` zigzag coboundary submodule `B^p(A, V)`, equal to `⊥` in degree `0` and
`range(δ^{p-1})` in positive degree. -/
def zigzagCoboundary (ρ : A →ₗ[R] Module.End R V) :
    ∀ p : ℕ, Submodule R (MultilinearMap (RingHom.id R) (fun _ : Fin p ↦ A) V)
  | 0 => ⊥
  | q + 1 => LinearMap.range (zigzagDelta ρ q)

/-- Degree-`0` zigzag coboundaries vanish. -/
@[simp, grind =]
theorem zigzagCoboundary_zero (ρ : A →ₗ[R] Module.End R V) :
    zigzagCoboundary ρ 0 = ⊥ := by dsimp [zigzagCoboundary]

/-- Positive-degree zigzag coboundaries equal `range(δ^q)`. -/
@[simp, grind =]
theorem zigzagCoboundary_succ (ρ : A →ₗ[R] Module.End R V) (q : ℕ) :
    zigzagCoboundary ρ (q + 1) = LinearMap.range (zigzagDelta ρ q) := by dsimp [zigzagCoboundary]

/-- Every zigzag coboundary is a zigzag cocycle (`B^p(A, V) ≤ Z^p(A, V)`). -/
theorem zigzagCoboundary_le_zigzagCocycle [IsJacobiJordan A] {ρ : A →ₗ[R] Module.End R V}
    (hρ : IsRep ρ) (p : ℕ) : zigzagCoboundary ρ p ≤ zigzagCocycle ρ p := by
  cases p; · simp
  rw [zigzagCoboundary_succ, zigzagCocycle_def, LinearMap.range_le_ker_iff]
  exact zigzagD_comp_zigzagDelta hρ _

/-- In degree `2`, every zigzag coboundary lies in the symmetric cocycle submodule
`B²(A, V) ≤ Z_{\mathrm{sym}}²(A, V)`. -/
theorem zigzagCoboundary_two_le_zigzagSymCocycle [IsJacobiJordan A]
    {ρ : A →ₗ[R] Module.End R V} (hρ : IsRep ρ) :
    zigzagCoboundary ρ 2 ≤ zigzagSymCocycle ρ 2 := by
  refine le_inf (zigzagCoboundary_le_zigzagCocycle hρ 2) ?_
  rw [zigzagCoboundary_succ]; rintro _ ⟨g, rfl⟩; exact zigzagDelta_one_isSymmetric ρ g

/-- For the trivial representation `ρ = 0` in degree `3`, every zigzag coboundary lies in the
symmetric cocycle submodule `B³(A, V) ≤ Z_{\mathrm{sym}}³(A, V)`. -/
theorem zigzagCoboundary_three_le_zigzagSymCocycle_zero [IsJacobiJordan A] :
    zigzagCoboundary (0 : A →ₗ[R] Module.End R V) 3 ≤
      zigzagSymCocycle (0 : A →ₗ[R] Module.End R V) 3 := by
  refine le_inf (zigzagCoboundary_le_zigzagCocycle isRep_zero 3) ?_
  rw [zigzagCoboundary_succ]; rintro _ ⟨g, rfl⟩; exact zigzagDelta_two_zero_isSymmetric g

/-- Degree-`p` zigzag cohomology `H^p(A, V) = Z^p(A, V) / (Z^p(A, V) ∩ B^p(A, V))`. -/
abbrev ZigzagH (ρ : A →ₗ[R] Module.End R V) (p : ℕ) : Type _ :=
  (zigzagCocycle ρ p) ⧸ (Submodule.comap (zigzagCocycle ρ p).subtype (zigzagCoboundary ρ p))

/-- Degree-`p` symmetric zigzag cohomology
`H_{\mathrm{sym}}^p(A, V) = Z_{\mathrm{sym}}^p(A, V) / (Z_{\mathrm{sym}}^p(A, V) ∩ B^p(A, V))`.
-/
abbrev ZigzagSymH (ρ : A →ₗ[R] Module.End R V) (p : ℕ) : Type _ :=
  (zigzagSymCocycle ρ p) ⧸
    (Submodule.comap (zigzagSymCocycle ρ p).subtype (zigzagCoboundary ρ p))

end Cohomology

/-! ### 6. Low-degree currying equivalences and bridging to `Cohomology.lean` -/

section LowDegree

variable {R A V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

section Equivs

variable [AddCommGroup A] [Module R A]

variable (R A V) in
/-- Canonical `R`-linear equivalence between `0`-multilinear maps `Fin 0 → A → V` and `V`. -/
def multilinearFinZeroEquiv : MultilinearMap (RingHom.id R) (fun _ : Fin 0 ↦ A) V ≃ₗ[R] V :=
  (MultilinearMap.constLinearEquivOfIsEmpty R (RingHom.id R) (fun _ : Fin 0 ↦ A) V).symm

/-- Evaluation of `JacobiJordan.multilinearFinZeroEquiv`. -/
@[simp, grind =]
theorem multilinearFinZeroEquiv_apply (c : MultilinearMap (RingHom.id R) (fun _ : Fin 0 ↦ A) V) :
    multilinearFinZeroEquiv R A V c = c Fin.elim0 := by
  dsimp [multilinearFinZeroEquiv]; rw [MultilinearMap.constLinearEquivOfIsEmpty_symm_apply]
  congr 1; exact Subsingleton.elim 0 Fin.elim0

/-- Inverse evaluation of `JacobiJordan.multilinearFinZeroEquiv`. -/
@[simp, grind =]
theorem multilinearFinZeroEquiv_symm_apply (v : V) (w : Fin 0 → A) :
    (multilinearFinZeroEquiv R A V).symm v w = v := by dsimp [multilinearFinZeroEquiv]; rfl

variable (R A V) in
/-- Canonical `R`-linear equivalence between `1`-multilinear maps `Fin 1 → A → V` and
`A →ₗ[R] V`. -/
def multilinearFinOneEquiv :
    MultilinearMap (RingHom.id R) (fun _ : Fin 1 ↦ A) V ≃ₗ[R] (A →ₗ[R] V) :=
  (MultilinearMap.ofSubsingletonₗ R (RingHom.id R) A V (0 : Fin 1)).symm

/-- Evaluation of `JacobiJordan.multilinearFinOneEquiv`. -/
@[simp, grind =]
theorem multilinearFinOneEquiv_apply (c : MultilinearMap (RingHom.id R) (fun _ : Fin 1 ↦ A) V)
    (x : A) : multilinearFinOneEquiv R A V c x = c ![x] := by
  dsimp [multilinearFinOneEquiv]; change c (fun _ ↦ x) = c ![x]; congr 1; ext i; fin_cases i; rfl

/-- Inverse evaluation of `JacobiJordan.multilinearFinOneEquiv`. -/
@[simp, grind =]
theorem multilinearFinOneEquiv_symm_apply (f : A →ₗ[R] V) (v : Fin 1 → A) :
    (multilinearFinOneEquiv R A V).symm f v = f (v 0) := by dsimp [multilinearFinOneEquiv]; rfl

variable (R A V) in
/-- Canonical `R`-linear equivalence between `2`-multilinear maps `Fin 2 → A → V` and
`A →ₗ[R] A →ₗ[R] V`. -/
def multilinearFinTwoEquiv :
    MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ A) V ≃ₗ[R] (A →ₗ[R] A →ₗ[R] V) :=
  (multilinearCurryLeftEquiv (RingHom.id R) (fun _ : Fin 2 ↦ A) V).trans
    (LinearEquiv.congrRight (multilinearFinOneEquiv R A V))

/-- Evaluation of `JacobiJordan.multilinearFinTwoEquiv`. -/
@[simp, grind =]
theorem multilinearFinTwoEquiv_apply (c : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ A) V)
    (x y : A) : multilinearFinTwoEquiv R A V c x y = c ![x, y] := by
  dsimp [multilinearFinTwoEquiv, LinearEquiv.congrRight]
  rw [multilinearCurryLeftEquiv_apply, multilinearFinOneEquiv_apply, MultilinearMap.curryLeft_apply]
  congr 1

/-- Inverse evaluation of `JacobiJordan.multilinearFinTwoEquiv`. -/
@[simp, grind =]
theorem multilinearFinTwoEquiv_symm_apply (f : A →ₗ[R] A →ₗ[R] V) (v : Fin 2 → A) :
    (multilinearFinTwoEquiv R A V).symm f v = f (v 0) (v 1) := by
  dsimp [multilinearFinTwoEquiv]; rfl

variable (R A V) in
/-- Canonical `R`-linear equivalence between `3`-multilinear maps `Fin 3 → A → V` and
`A →ₗ[R] A →ₗ[R] A →ₗ[R] V`. -/
def multilinearFinThreeEquiv :
    MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ A) V ≃ₗ[R] (A →ₗ[R] A →ₗ[R] A →ₗ[R] V) :=
  (multilinearCurryLeftEquiv (RingHom.id R) (fun _ : Fin 3 ↦ A) V).trans
    (LinearEquiv.congrRight (multilinearFinTwoEquiv R A V))

/-- Evaluation of `JacobiJordan.multilinearFinThreeEquiv`. -/
@[simp, grind =]
theorem multilinearFinThreeEquiv_apply (c : MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ A) V)
    (x y z : A) : multilinearFinThreeEquiv R A V c x y z = c ![x, y, z] := by
  dsimp [multilinearFinThreeEquiv, LinearEquiv.congrRight]
  rw [multilinearCurryLeftEquiv_apply, multilinearFinTwoEquiv_apply, MultilinearMap.curryLeft_apply]
  congr 1

/-- Inverse evaluation of `JacobiJordan.multilinearFinThreeEquiv`. -/
@[simp, grind =]
theorem multilinearFinThreeEquiv_symm_apply (f : A →ₗ[R] A →ₗ[R] A →ₗ[R] V) (v : Fin 3 → A) :
    (multilinearFinThreeEquiv R A V).symm f v = f (v 0) (v 1) (v 2) := by
  dsimp [multilinearFinThreeEquiv]; rfl

variable (R A V) in
/-- Canonical `R`-linear equivalence between alternating `0`-cochains `A [⋀^Fin 0]→ₗ[R] V` and
`V`. -/
def alternatingFinZeroEquiv : (A [⋀^Fin 0]→ₗ[R] V) ≃ₗ[R] V where
  toFun g := g Fin.elim0
  invFun v := AlternatingMap.constOfIsEmpty R A (Fin 0) v
  left_inv g := by ext w; have hw : w = Fin.elim0 := Subsingleton.elim w Fin.elim0; subst hw; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `JacobiJordan.alternatingFinZeroEquiv`. -/
@[simp, grind =]
theorem alternatingFinZeroEquiv_apply (g : A [⋀^Fin 0]→ₗ[R] V) :
    alternatingFinZeroEquiv R A V g = g Fin.elim0 := by dsimp [alternatingFinZeroEquiv]; rfl

/-- Inverse evaluation of `JacobiJordan.alternatingFinZeroEquiv`. -/
@[simp, grind =]
theorem alternatingFinZeroEquiv_symm_apply (v : V) (w : Fin 0 → A) :
    (alternatingFinZeroEquiv R A V).symm v w = v := by dsimp [alternatingFinZeroEquiv]; rfl

variable (R A V) in
/-- Canonical `R`-linear equivalence between alternating `1`-cochains `A [⋀^Fin 1]→ₗ[R] V` and
`A →ₗ[R] V`. -/
def alternatingFinOneEquiv : (A [⋀^Fin 1]→ₗ[R] V) ≃ₗ[R] (A →ₗ[R] V) where
  toEquiv := (AlternatingMap.ofSubsingleton R A V 0).symm
  map_add' _ _ := by ext _; rfl
  map_smul' _ _ := by ext _; rfl

/-- Evaluation of `JacobiJordan.alternatingFinOneEquiv`. -/
@[simp, grind =]
theorem alternatingFinOneEquiv_apply (g : A [⋀^Fin 1]→ₗ[R] V) (x : A) :
    alternatingFinOneEquiv R A V g x = g ![x] := by
  dsimp [alternatingFinOneEquiv]; change g (fun _ ↦ x) = g ![x]; congr 1; ext i; fin_cases i; rfl

/-- Inverse evaluation of `JacobiJordan.alternatingFinOneEquiv`. -/
@[simp, grind =]
theorem alternatingFinOneEquiv_symm_apply (f : A →ₗ[R] V) (v : Fin 1 → A) :
    (alternatingFinOneEquiv R A V).symm f v = f (v 0) := by dsimp [alternatingFinOneEquiv]; rfl

end Equivs

section Bridging

variable [NonUnitalNonAssocCommRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]

/-- Degree-`0` zigzag differential `zigzagD ρ 0` matches `zigzagD0 ρ` from `Cohomology.lean`. -/
theorem multilinearFinOneEquiv_zigzagD_zero (ρ : A →ₗ[R] Module.End R V)
    (c : MultilinearMap (RingHom.id R) (fun _ : Fin 0 ↦ A) V) :
    multilinearFinOneEquiv R A V (zigzagD ρ 0 c) =
      zigzagD0 ρ (multilinearFinZeroEquiv R A V c) := by ext x; simp

/-- Degree-`1` zigzag differential `zigzagD ρ 1` matches `zigzagD1 ρ` from `Cohomology.lean`. -/
theorem multilinearFinTwoEquiv_zigzagD_one (ρ : A →ₗ[R] Module.End R V)
    (c : MultilinearMap (RingHom.id R) (fun _ : Fin 1 ↦ A) V) :
    multilinearFinTwoEquiv R A V (zigzagD ρ 1 c) =
      zigzagD1 ρ (multilinearFinOneEquiv R A V c) := by
  ext x y
  rw [multilinearFinTwoEquiv_apply, zigzagD_succ_apply, sum_Ioi_fin2, Fin.sum_univ_two,
    zigzagD1_apply]; simp only [multilinearFinOneEquiv_apply]
  rw [show (![x, y] ∘ (0 : Fin 2).succAbove) = ![y] from by ext i; fin_cases i; rfl,
    show (![x, y] ∘ (1 : Fin 2).succAbove) = ![x] from by ext i; fin_cases i; rfl,
    show Fin.cons (![x, y] 0 * ![x, y] 1) (![x, y] ∘ omitTwo (0 : Fin 2) 1) = ![x * y] from by
      ext i; fin_cases i; rfl]; rfl

/-- Degree-`2` zigzag differential `zigzagD ρ 2` matches `zigzagD2 ρ` from `Cohomology.lean`. -/
theorem multilinearFinThreeEquiv_zigzagD_two (ρ : A →ₗ[R] Module.End R V)
    (c : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ A) V) :
    multilinearFinThreeEquiv R A V (zigzagD ρ 2 c) =
      zigzagD2 ρ (multilinearFinTwoEquiv R A V c) := by
  ext x y z
  rw [multilinearFinThreeEquiv_apply, zigzagD_succ_apply, sum_Ioi_fin3, Fin.sum_univ_three,
    zigzagD2_apply]; simp only [multilinearFinTwoEquiv_apply]
  rw [show (![x, y, z] ∘ (0 : Fin 3).succAbove) = ![y, z] from by ext i; fin_cases i <;> rfl,
    show (![x, y, z] ∘ (1 : Fin 3).succAbove) = ![x, z] from by ext i; fin_cases i <;> rfl,
    show (![x, y, z] ∘ (2 : Fin 3).succAbove) = ![x, y] from by ext i; fin_cases i <;> rfl,
    show Fin.cons (![x, y, z] 0 * ![x, y, z] 1) (![x, y, z] ∘ omitTwo (0 : Fin 3) 1) =
      ![x * y, z] from by ext i; fin_cases i <;> simp [omitTwo_of_lt],
    show Fin.cons (![x, y, z] 0 * ![x, y, z] 2) (![x, y, z] ∘ omitTwo (0 : Fin 3) 2) =
      ![x * z, y] from by ext i; fin_cases i <;> simp [omitTwo_of_lt],
    show Fin.cons (![x, y, z] 1 * ![x, y, z] 2) (![x, y, z] ∘ omitTwo (1 : Fin 3) 2) =
      ![y * z, x] from by ext i; fin_cases i <;> simp [omitTwo_of_lt]]; ac_rfl

/-- Degree-`0` alternating differential `zigzagDelta ρ 0` matches `zigzagDelta0 ρ` from
`Cohomology.lean`. -/
theorem multilinearFinOneEquiv_zigzagDelta_zero (ρ : A →ₗ[R] Module.End R V)
    (g : A [⋀^Fin 0]→ₗ[R] V) :
    multilinearFinOneEquiv R A V (zigzagDelta ρ 0 g) =
      zigzagDelta0 ρ (alternatingFinZeroEquiv R A V g) := by ext x; simp

/-- Degree-`1` alternating differential `zigzagDelta ρ 1` matches `zigzagDelta1 ρ` from
`Cohomology.lean`. -/
theorem multilinearFinTwoEquiv_zigzagDelta_one (ρ : A →ₗ[R] Module.End R V)
    (g : A [⋀^Fin 1]→ₗ[R] V) :
    multilinearFinTwoEquiv R A V (zigzagDelta ρ 1 g) =
      zigzagDelta1 ρ (alternatingFinOneEquiv R A V g) := by
  ext x y
  rw [multilinearFinTwoEquiv_apply, zigzagDelta_succ_apply, sum_Ioi_fin2, Fin.sum_univ_two,
    zigzagDelta1_apply]; simp only [alternatingFinOneEquiv_apply]
  rw [show (![x, y] ∘ (0 : Fin 2).succAbove) = ![y] from by ext i; fin_cases i; rfl,
    show (![x, y] ∘ (1 : Fin 2).succAbove) = ![x] from by ext i; fin_cases i; rfl,
    show Fin.cons (![x, y] 0 * ![x, y] 1) (![x, y] ∘ omitTwo (0 : Fin 2) 1) = ![x * y] from by
      ext i; fin_cases i; rfl]; rfl

end Bridging

end LowDegree

/-! ### 7. Non-vacuity and separation witnesses -/

section Witnesses

private def twoDimDetForm (R : Type*) [CommRing R] : NilpotentTwoDim R [⋀^Fin 2]→ₗ[R] R where
  toFun v := ((NilpotentTwoDim.ofProd R).symm (v 0)).1 * ((NilpotentTwoDim.ofProd R).symm (v 1)).2 -
    ((NilpotentTwoDim.ofProd R).symm (v 0)).2 * ((NilpotentTwoDim.ofProd R).symm (v 1)).1
  map_update_add' v i x y := by fin_cases i <;> simp <;> ring
  map_update_smul' v i r x := by
    fin_cases i <;> simp [Function.update, NilpotentTwoDim.symm_smul, smul_eq_mul] <;> ring
  map_eq_zero_of_eq' v i j hv hij := by
    fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij)
    · rw [show v 0 = v 1 by simpa using hv]; ring
    · rw [show v 1 = v 0 by simpa using hv]; ring

/-- Non-vacuity of the all-degree zigzag complex on `NilpotentTwoDim R` with its adjoint
representation. -/
theorem zigzagD_comp_zigzagDelta_nilpotentTwoDim (R : Type*) [CommRing R] (p : ℕ) :
    (zigzagD (adjointRep R (NilpotentTwoDim R)) (p + 1)).comp
      (zigzagDelta (adjointRep R (NilpotentTwoDim R)) p) = 0 :=
  zigzagD_comp_zigzagDelta (isRep_adjointRep (R := R) (A := NilpotentTwoDim R)) p

/-- Non-vacuity of the all-degree zigzag complex on `HeisenbergThreeDim R` with its adjoint
representation. -/
theorem zigzagD_comp_zigzagDelta_heisenbergThreeDim (R : Type*) [CommRing R] (p : ℕ) :
    (zigzagD (adjointRep R (HeisenbergThreeDim R)) (p + 1)).comp
      (zigzagDelta (adjointRep R (HeisenbergThreeDim R)) p) = 0 :=
  zigzagD_comp_zigzagDelta (isRep_adjointRep (R := R) (A := HeisenbergThreeDim R)) p

/-- Over any nontrivial commutative ring `R`, `NilpotentTwoDim R` admits a nonzero symmetric
`2`-cocycle with respect to the adjoint representation. -/
theorem exists_ne_zero_mem_zigzagSymCocycle_two_nilpotentTwoDim (R : Type*) [CommRing R]
    [Nontrivial R] :
    ∃ c ∈ zigzagSymCocycle (adjointRep R (NilpotentTwoDim R)) 2, c ≠ 0 := by
  let c : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ NilpotentTwoDim R) (NilpotentTwoDim R) :=
    MultilinearMap.mk'
      (fun v ↦ NilpotentTwoDim.ofProd R
        (0, ((NilpotentTwoDim.ofProd R).symm (v 0)).1 * ((NilpotentTwoDim.ofProd R).symm (v 1)).1))
      (fun v i x y ↦ by
        fin_cases i <;>
          exact (NilpotentTwoDim.ofProd R).symm.injective (by ext <;> simp [add_mul, mul_add]))
      (fun v i r x ↦ by
        fin_cases i <;> exact (NilpotentTwoDim.ofProd R).symm.injective
          (by ext <;> simp [smul_eq_mul, mul_assoc, mul_left_comm]))
  refine ⟨c, ?_, ?_⟩
  · rw [mem_zigzagSymCocycle_iff]; constructor
    · ext v; simp only [zigzagD_succ_apply, zero_apply]
      have h1 : ∀ i : Fin 3, adjointRep R (NilpotentTwoDim R) (v i) (c (v ∘ i.succAbove)) = 0 :=
        fun i ↦ (NilpotentTwoDim.ofProd R).symm.injective (by ext <;> simp [adjointRep_apply, c])
      have h2 : ∀ i j : Fin 3, c (Fin.cons (v i * v j) (v ∘ omitTwo i j)) = 0 :=
        fun i j ↦ (NilpotentTwoDim.ofProd R).symm.injective (by ext <;> simp [c])
      simp [h1, h2]
    · rw [← mem_zigzagSymSubmodule_iff, mem_zigzagSymSubmodule_two_iff]
      intro x y; exact (NilpotentTwoDim.ofProd R).symm.injective (by ext <;> simp [c, mul_comm])
  · intro hc; let e1 := NilpotentTwoDim.ofProd R (1, 0)
    have h2 := congrArg (fun p ↦ ((NilpotentTwoDim.ofProd R).symm p).2)
      (DFunLike.congr_fun hc ![e1, e1]); simp [c, e1] at h2

/-- Over `ℚ`, `NilpotentTwoDim ℚ` admits a nonzero symmetric `3`-cocycle for the trivial
representation `ρ = 0`. -/
theorem exists_ne_zero_mem_zigzagSymCocycle_three_zero_nilpotentTwoDim :
    ∃ c ∈ zigzagSymCocycle (0 : NilpotentTwoDim ℚ →ₗ[ℚ] Module.End ℚ ℚ) 3, c ≠ 0 := by
  refine ⟨zigzagDelta 0 2 (twoDimDetForm ℚ),
    zigzagCoboundary_three_le_zigzagSymCocycle_zero ⟨twoDimDetForm ℚ, rfl⟩, ?_⟩
  intro hc; let e1 := NilpotentTwoDim.ofProd ℚ (1, 0)
  have hval := DFunLike.congr_fun hc ![e1, e1, e1]
  rw [zigzagDelta_succ_apply, sum_Ioi_fin3] at hval
  have ho01 : omitTwo (0 : Fin 3) 1 0 = 2 := by rw [omitTwo_of_lt (by decide)]; rfl
  have ho02 : omitTwo (0 : Fin 3) 2 0 = 1 := by rw [omitTwo_of_lt (by decide)]; rfl
  have ho12 : omitTwo (1 : Fin 3) 2 0 = 0 := by rw [omitTwo_of_lt (by decide)]; rfl
  simp only [zero_apply, LinearMap.zero_apply, Finset.sum_const_zero, zero_sub, neg_eq_zero,
    show twoDimDetForm ℚ (Fin.cons (![e1, e1, e1] 0 * ![e1, e1, e1] 1)
      (![e1, e1, e1] ∘ omitTwo (0 : Fin 3) 1)) = -1 by simp [twoDimDetForm, e1, ho01],
    show twoDimDetForm ℚ (Fin.cons (![e1, e1, e1] 0 * ![e1, e1, e1] 2)
      (![e1, e1, e1] ∘ omitTwo (0 : Fin 3) 2)) = -1 by simp [twoDimDetForm, e1, ho02],
    show twoDimDetForm ℚ (Fin.cons (![e1, e1, e1] 1 * ![e1, e1, e1] 2)
      (![e1, e1, e1] ∘ omitTwo (1 : Fin 3) 2)) = -1 by simp [twoDimDetForm, e1, ho12]] at hval
  norm_num at hval

/-- In degree `3`, the inclusion `B³(A, V) ≤ Z_{\mathrm{sym}}³(A, V)` fails in general when the
representation `ρ` is nontrivial, as witnessed by `NilpotentTwoDim ℚ` with `adjointRep`. -/
theorem not_zigzagCoboundary_three_le_zigzagSymCocycle_nilpotentTwoDim :
    ¬ (zigzagCoboundary (adjointRep ℚ (NilpotentTwoDim ℚ)) 3 ≤
      zigzagSymCocycle (adjointRep ℚ (NilpotentTwoDim ℚ)) 3) := by
  intro hle
  let e1 : NilpotentTwoDim ℚ := NilpotentTwoDim.ofProd ℚ (1, 0)
  let e2 : NilpotentTwoDim ℚ := NilpotentTwoDim.ofProd ℚ (0, 1)
  let g : NilpotentTwoDim ℚ [⋀^Fin 2]→ₗ[ℚ] NilpotentTwoDim ℚ := (twoDimDetForm ℚ).smulRight e1
  have hmem : zigzagDelta (adjointRep ℚ (NilpotentTwoDim ℚ)) 2 g ∈
      zigzagSymCocycle (adjointRep ℚ (NilpotentTwoDim ℚ)) 3 := hle ⟨g, rfl⟩
  have heq := (MultilinearMap.isSymmetric_iff.mp ((mem_zigzagSymCocycle_iff _ _ _).mp hmem).2)
    (Equiv.swap (1 : Fin 3) 2) ![e1, e1, e2]
  rw [show (![e1, e1, e2] ∘ ⇑(Equiv.swap (1 : Fin 3) 2)) = ![e1, e2, e1] from by
    ext i; fin_cases i <;> rfl] at heq
  have ho01 : omitTwo (0 : Fin 3) 1 0 = 2 := by rw [omitTwo_of_lt (by decide)]; rfl
  have ho02 : omitTwo (0 : Fin 3) 2 0 = 1 := by rw [omitTwo_of_lt (by decide)]; rfl
  have ho12 : omitTwo (1 : Fin 3) 2 0 = 0 := by rw [omitTwo_of_lt (by decide)]; rfl
  have s0L : (![e1, e2, e1] ∘ (0 : Fin 3).succAbove) = ![e2, e1] := by ext i; fin_cases i <;> rfl
  have s1L : (![e1, e2, e1] ∘ (1 : Fin 3).succAbove) = ![e1, e1] := by ext i; fin_cases i <;> rfl
  have s2L : (![e1, e2, e1] ∘ (2 : Fin 3).succAbove) = ![e1, e2] := by ext i; fin_cases i <;> rfl
  have s0R : (![e1, e1, e2] ∘ (0 : Fin 3).succAbove) = ![e1, e2] := by ext i; fin_cases i <;> rfl
  have s1R : (![e1, e1, e2] ∘ (1 : Fin 3).succAbove) = ![e1, e2] := by ext i; fin_cases i <;> rfl
  have s2R : (![e1, e1, e2] ∘ (2 : Fin 3).succAbove) = ![e1, e1] := by ext i; fin_cases i <;> rfl
  have hg2 : ∀ u : Fin 2 → NilpotentTwoDim ℚ, g u = (((NilpotentTwoDim.ofProd ℚ).symm (u 0)).1 *
      ((NilpotentTwoDim.ofProd ℚ).symm (u 1)).2 - ((NilpotentTwoDim.ofProd ℚ).symm (u 0)).2 *
      ((NilpotentTwoDim.ofProd ℚ).symm (u 1)).1) • e1 := fun _ ↦ rfl
  have hlhs : ((NilpotentTwoDim.ofProd ℚ).symm
      (zigzagDelta (adjointRep ℚ (NilpotentTwoDim ℚ)) 2 g ![e1, e2, e1])).2 = 0 := by
    rw [zigzagDelta_succ_apply, sum_Ioi_fin3, Fin.sum_univ_three, s0L, s1L, s2L]
    simp [hg2, e1, e2, adjointRep_apply, ho01, ho02, ho12]
  have hrhs : ((NilpotentTwoDim.ofProd ℚ).symm
      (zigzagDelta (adjointRep ℚ (NilpotentTwoDim ℚ)) 2 g ![e1, e1, e2])).2 = 2 := by
    rw [zigzagDelta_succ_apply, sum_Ioi_fin3, Fin.sum_univ_three, s0R, s1R, s2R]
    simp [hg2, e1, e2, adjointRep_apply, ho01, ho02, ho12]; norm_num
  have hzero := congrArg (fun p ↦ ((NilpotentTwoDim.ofProd ℚ).symm p).2) heq
  rw [hlhs, hrhs] at hzero; norm_num at hzero

end Witnesses

end JacobiJordan
