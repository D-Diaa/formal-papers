module

public import PaperLib.InformationTheory.LocallyRepairableCode.DualCheckLocality
public import Mathlib.Algebra.Polynomial.Expand

/-!
# Multiply Available Locally Repairable Codes and Interleaved Codes

This module develops $t$-available $r$-locally repairable linear codes
(`IsAvailableLocallyRepairable`) and $s$-way interleaved linear codes (`interleavedCode`),
establishing dimension scaling, minimum Hamming distance preservation, $(t, r)$-availability
preservation, and the polynomial-expansion identity
`cyclicCodeOfGenPoly (m₀ * s) (expand F s g₀) = interleavedCode s (cyclicCodeOfGenPoly m₀ g₀)`.

## Main declarations

* `TauCeti.IsAvailableLocallyRepairable`, `TauCeti.isAvailableLocallyRepairable_one_iff`:
  $t$-available $r$-local predicate and equivalence at $t = 1$ with `IsLocallyRepairable`.
* `TauCeti.interleavedSlice`, `TauCeti.interleavedCode`: $s$-way interleaved linear code scaling
  length and dimension by $s$ while preserving minimum distance and $(t, r)$-availability.
* `TauCeti.cyclicCodeOfGenPoly_expand_eq_interleavedCode`,
  `TauCeti.cyclicCodeOfGenPoly_X_pow_sub_one_eq_interleavedCode`: polynomial-expansion and
  single-parity-check tensor identities.
-/

@[expose] public section

namespace TauCeti

open Polynomial Submodule
open PaperLib.InformationTheory.Coding (wordSupport mem_wordSupport card_wordSupport)

section AvailabilityPredicate

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F] [DecidableEq ι]

/-- A linear code `C` of length `|ι|` is **`t`-available-`r`-local** if every coordinate `i : ι`
admits a family `S` of `t` dual parity checks of Hamming weight `r + 1` containing `i` whose
supports intersect pairwise strictly in `{i}`. -/
def IsAvailableLocallyRepairable (C : LinearCode F ι) (t r : ℕ) : Prop :=
  ∀ i : ι, ∃ S : Finset (ι → F), S.card = t ∧
    (∀ h ∈ S, h ∈ C.euclideanDual ∧ hammingNorm h = r + 1 ∧ i ∈ wordSupport h) ∧
    (S : Set (ι → F)).Pairwise fun h₁ h₂ ↦ wordSupport h₁ ∩ wordSupport h₂ = {i}

/-- Defining equation for `IsAvailableLocallyRepairable`. -/
theorem isAvailableLocallyRepairable_def (C : LinearCode F ι) (t r : ℕ) :
    IsAvailableLocallyRepairable C t r =
      (∀ i : ι, ∃ S : Finset (ι → F), S.card = t ∧
        (∀ h ∈ S, h ∈ C.euclideanDual ∧ hammingNorm h = r + 1 ∧ i ∈ wordSupport h) ∧
        (S : Set (ι → F)).Pairwise fun h₁ h₂ ↦ wordSupport h₁ ∩ wordSupport h₂ = {i}) :=
  rfl

/-- Logical characterization of `IsAvailableLocallyRepairable`. -/
@[simp, grind =]
theorem isAvailableLocallyRepairable_iff {C : LinearCode F ι} {t r : ℕ} :
    IsAvailableLocallyRepairable C t r ↔
      ∀ i : ι, ∃ S : Finset (ι → F), S.card = t ∧
        (∀ h ∈ S, h ∈ C.euclideanDual ∧ hammingNorm h = r + 1 ∧ i ∈ wordSupport h) ∧
        (S : Set (ι → F)).Pairwise fun h₁ h₂ ↦ wordSupport h₁ ∩ wordSupport h₂ = {i} :=
  Iff.rfl

/-- Equivalent "at least `t` checks" characterization of `IsAvailableLocallyRepairable`. -/
theorem isAvailableLocallyRepairable_iff_le_card {C : LinearCode F ι} {t r : ℕ} :
    IsAvailableLocallyRepairable C t r ↔
      ∀ i : ι, ∃ S : Finset (ι → F), t ≤ S.card ∧
        (∀ h ∈ S, h ∈ C.euclideanDual ∧ hammingNorm h = r + 1 ∧ i ∈ wordSupport h) ∧
        (S : Set (ι → F)).Pairwise fun h₁ h₂ ↦ wordSupport h₁ ∩ wordSupport h₂ = {i} := by
  constructor
  · intro h i
    obtain ⟨S, hcard, hmem, hpair⟩ := h i
    exact ⟨S, hcard.symm.le, hmem, hpair⟩
  · intro h i
    obtain ⟨S, hle, hmem, hpair⟩ := h i
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hle
    exact ⟨T, hTcard, fun x hx ↦ hmem x (hTS hx), hpair.mono (Finset.coe_subset.mpr hTS)⟩

/-- Every linear code is vacuously `0`-available-`r`-local. -/
theorem isAvailableLocallyRepairable_zero (C : LinearCode F ι) (r : ℕ) :
    IsAvailableLocallyRepairable C 0 r :=
  fun _ ↦ ⟨∅, rfl, by simp, by simp⟩

/-- Availability is monotone downward in `t`. -/
theorem IsAvailableLocallyRepairable.mono_availability {C : LinearCode F ι} {t₁ t₂ r : ℕ}
    (ht : t₁ ≤ t₂) (h : IsAvailableLocallyRepairable C t₂ r) :
    IsAvailableLocallyRepairable C t₁ r := by
  rw [isAvailableLocallyRepairable_iff_le_card] at h ⊢
  intro i
  obtain ⟨S, hle, hmem, hpair⟩ := h i
  exact ⟨S, ht.trans hle, hmem, hpair⟩

/-- Availability is antitone in the code `C`. -/
theorem IsAvailableLocallyRepairable.anti {C₁ C₂ : LinearCode F ι} {t r : ℕ} (hle : C₁ ≤ C₂)
    (h : IsAvailableLocallyRepairable C₂ t r) :
    IsAvailableLocallyRepairable C₁ t r := by
  intro i
  obtain ⟨S, hcard, hmem, hpair⟩ := h i
  refine ⟨S, hcard, fun x hx ↦ ?_, hpair⟩
  obtain ⟨hdual, hwt, hi⟩ := hmem x hx
  exact ⟨euclideanDual_antitone hle hdual, hwt, hi⟩

/-- **`1`-availability equivalence**: a linear code is `1`-available-`r`-local if and only if it
satisfies `IsLocallyRepairable C r`. -/
theorem isAvailableLocallyRepairable_one_iff {C : LinearCode F ι} {r : ℕ} :
    IsAvailableLocallyRepairable C 1 r ↔ IsLocallyRepairable C r := by
  classical
  constructor
  · intro h
    rw [isLocallyRepairable_iff]
    intro i
    obtain ⟨S, hcard, hmem, _⟩ := h i
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
    obtain ⟨hdual, hwt, hi⟩ := hmem x (Finset.mem_singleton_self x)
    exact ⟨x, hdual, hwt, mem_wordSupport.mp hi⟩
  · intro h i
    obtain ⟨x, hdual, hwt, hne⟩ := isLocallyRepairable_iff.mp h i
    exact ⟨{x}, Finset.card_singleton x,
      fun y hy ↦ (Finset.mem_singleton.mp hy) ▸ ⟨hdual, hwt, mem_wordSupport.mpr hne⟩, by simp⟩

end AvailabilityPredicate

section InterleavedCodes

/-- Coordinate projection extracting the `a`-th residue slice (`j = q * s + a`) of a length-`m₀ * s`
word. -/
def interleavedSlice {F : Type*} [Semiring F] (s : ℕ) {m₀ : ℕ} (a : Fin s) :
    (Fin (m₀ * s) → F) →ₗ[F] (Fin m₀ → F) where
  toFun c q := c ⟨q.1 * s + a.1, by nlinarith [q.2, a.2]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Defining equation for `interleavedSlice`. -/
theorem interleavedSlice_def {F : Type*} [Semiring F] (s : ℕ) {m₀ : ℕ} (a : Fin s) :
    interleavedSlice (F := F) s (m₀ := m₀) a =
      { toFun := fun c q ↦ c ⟨q.1 * s + a.1, by nlinarith [q.2, a.2]⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } :=
  rfl

/-- Coordinate evaluation of `interleavedSlice`. -/
@[simp, grind =]
theorem interleavedSlice_apply {F : Type*} [Semiring F] (s : ℕ) {m₀ : ℕ} (a : Fin s)
    (c : Fin (m₀ * s) → F) (q : Fin m₀) :
    interleavedSlice s a c q = c ⟨q.1 * s + a.1, by nlinarith [q.2, a.2]⟩ :=
  rfl

/-- `s`-way interleaved linear code on `Fin (m₀ * s)` whose `s` residue slices each belong to `C₀`
(corresponding to parity-check matrix `H₀ ⊗ I_s`). -/
def interleavedCode {F : Type*} [Semiring F] (s : ℕ) {m₀ : ℕ}
    (C₀ : LinearCode F (Fin m₀)) : LinearCode F (Fin (m₀ * s)) :=
  ⨅ a : Fin s, C₀.comap (interleavedSlice s a)

/-- Defining equation for `interleavedCode`. -/
theorem interleavedCode_def {F : Type*} [Semiring F] (s : ℕ) {m₀ : ℕ}
    (C₀ : LinearCode F (Fin m₀)) :
    interleavedCode s C₀ = ⨅ a : Fin s, C₀.comap (interleavedSlice s a) :=
  rfl

/-- Membership characterization for `interleavedCode`. -/
@[simp, grind =]
theorem mem_interleavedCode_iff {F : Type*} [Semiring F] {s m₀ : ℕ}
    {C₀ : LinearCode F (Fin m₀)} {c : Fin (m₀ * s) → F} :
    c ∈ interleavedCode s C₀ ↔ ∀ a : Fin s, interleavedSlice s a c ∈ C₀ := by
  simp [interleavedCode_def]

private def interleaveIndexEquiv (m₀ s : ℕ) : Fin m₀ × Fin s ≃ Fin (m₀ * s) where
  toFun p := ⟨p.1.1 * s + p.2.1, by nlinarith [p.1.2, p.2.2]⟩
  invFun j :=
    have hs : 0 < s := Nat.pos_of_ne_zero fun hs0 ↦ by subst hs0; exact Fin.elim0 j
    (⟨j.1 / s, (Nat.div_lt_iff_lt_mul hs).mpr j.2⟩, ⟨j.1 % s, Nat.mod_lt j.1 hs⟩)
  left_inv := fun ⟨q, a⟩ ↦ by
    ext
    · dsimp
      rw [mul_comm q.1 s, Nat.mul_add_div a.2.pos, Nat.div_eq_of_lt a.2, add_zero]
    · dsimp
      rw [mul_comm q.1 s, Nat.mul_add_mod, Nat.mod_eq_of_lt a.2]
  right_inv j := by
    ext
    dsimp
    have hs : 0 < s := Nat.pos_of_ne_zero fun hs0 ↦ by subst hs0; exact Fin.elim0 j
    rw [mul_comm (j.1 / s) s, Nat.div_add_mod]

private def interleavedCodeEquiv {F : Type*} [Semiring F] (s : ℕ) {m₀ : ℕ}
    (C₀ : LinearCode F (Fin m₀)) :
    (Fin s → C₀) ≃ₗ[F] interleavedCode s C₀ where
  toFun f :=
    ⟨fun j ↦ (f ((interleaveIndexEquiv m₀ s).symm j).2).1 ((interleaveIndexEquiv m₀ s).symm j).1,
      mem_interleavedCode_iff.mpr fun a ↦ by
        have heq : (fun q : Fin m₀ ↦
            (f ((interleaveIndexEquiv m₀ s).symm (interleaveIndexEquiv m₀ s (q, a))).2).1
              ((interleaveIndexEquiv m₀ s).symm (interleaveIndexEquiv m₀ s (q, a))).1) =
            (f a).1 := by
          ext q
          simp
        change (fun q : Fin m₀ ↦
            (f ((interleaveIndexEquiv m₀ s).symm (interleaveIndexEquiv m₀ s (q, a))).2).1
              ((interleaveIndexEquiv m₀ s).symm (interleaveIndexEquiv m₀ s (q, a))).1) ∈ C₀
        rw [heq]
        exact (f a).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c a := ⟨interleavedSlice s a c.1, (mem_interleavedCode_iff.mp c.2) a⟩
  left_inv f := by
    ext a q
    change (f ((interleaveIndexEquiv m₀ s).symm (interleaveIndexEquiv m₀ s (q, a))).2).1
      ((interleaveIndexEquiv m₀ s).symm (interleaveIndexEquiv m₀ s (q, a))).1 = (f a).1 q
    simp
  right_inv c := by
    ext j
    obtain ⟨⟨q, a⟩, hqa⟩ := (interleaveIndexEquiv m₀ s).surjective j
    subst hqa
    change c.1 (interleaveIndexEquiv m₀ s
      ((interleaveIndexEquiv m₀ s).symm (interleaveIndexEquiv m₀ s (q, a)))) =
      c.1 (interleaveIndexEquiv m₀ s (q, a))
    simp

/-- Dimension of `interleavedCode s C₀`: `Module.finrank F (interleavedCode s C₀) =
s * Module.finrank F C₀`. -/
theorem finrank_interleavedCode {F : Type*} [Field F] (s : ℕ) {m₀ : ℕ}
    (C₀ : LinearCode F (Fin m₀)) :
    Module.finrank F (interleavedCode s C₀) = s * Module.finrank F C₀ := by
  rw [← (interleavedCodeEquiv s C₀).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private lemma hammingNorm_eq_sum_interleavedSlice {F : Type*} [Semiring F] [DecidableEq F]
    {s m₀ : ℕ} (c : Fin (m₀ * s) → F) :
    hammingNorm c = ∑ a : Fin s, hammingNorm (interleavedSlice s a c) := by
  have hnorm : ∀ {n : ℕ} (x : Fin n → F),
      hammingNorm x = ∑ i : Fin n, if x i ≠ 0 then 1 else 0 := fun x ↦ by
    rw [← card_wordSupport, ← Finset.univ_inter (wordSupport x), ← Finset.filter_mem_eq_inter,
      Finset.card_filter]
    simp_rw [mem_wordSupport]
  rw [hnorm c]
  simp_rw [hnorm]
  rw [← (interleaveIndexEquiv m₀ s).sum_comp (fun j ↦ if c j ≠ 0 then 1 else 0),
    Fintype.sum_prod_type_right]
  rfl

/-- Minimum Hamming distance of `interleavedCode s C₀` (`1 ≤ s`, `C₀ ≠ ⊥`): interleaving preserves
minimum distance `hammingMinDist (interleavedCode s C₀) = hammingMinDist C₀`. -/
theorem hammingMinDist_interleavedCode {F : Type*} [Field F] [DecidableEq F] {s m₀ : ℕ}
    (hs : 1 ≤ s) {C₀ : LinearCode F (Fin m₀)} (hC₀ : C₀ ≠ ⊥) :
    (interleavedCode s C₀ : Set (Fin (m₀ * s) → F)).hammingMinDist =
      (C₀ : Set (Fin m₀ → F)).hammingMinDist := by
  obtain ⟨u₀, hu₀C, hu₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC₀
  have hnt₀ : (C₀ : Set (Fin m₀ → F)).Nontrivial := ⟨u₀, hu₀C, 0, C₀.zero_mem, hu₀_ne⟩
  let a₀ : Fin s := ⟨0, hs⟩
  let lift0 : C₀ → interleavedCode s C₀ := fun u ↦
    interleavedCodeEquiv s C₀ (Pi.single a₀ u)
  have hlift0_wt : ∀ u : C₀, hammingNorm (lift0 u).1 = hammingNorm u.1 := by
    intro u
    rw [hammingNorm_eq_sum_interleavedSlice, Finset.sum_eq_single a₀]
    · have h := congrArg Subtype.val
        (congrFun ((interleavedCodeEquiv s C₀).symm_apply_apply (Pi.single a₀ u)) a₀)
      change interleavedSlice s a₀ (lift0 u).1 =
        (Pi.single (M := fun _ : Fin s ↦ ↥C₀) a₀ u a₀).1 at h
      rw [Pi.single_eq_same] at h
      rw [h]
    · intro b _ hb
      have h := congrArg Subtype.val
        (congrFun ((interleavedCodeEquiv s C₀).symm_apply_apply (Pi.single a₀ u)) b)
      change interleavedSlice s b (lift0 u).1 =
        (Pi.single (M := fun _ : Fin s ↦ ↥C₀) a₀ u b).1 at h
      rw [Pi.single_eq_of_ne hb, ZeroMemClass.coe_zero] at h
      rw [h, hammingNorm_zero]
    · intro habs; exact False.elim (habs (Finset.mem_univ a₀))
  have hc₀_ne : (lift0 ⟨u₀, hu₀C⟩).1 ≠ 0 := by
    intro h0
    have hwt := hlift0_wt ⟨u₀, hu₀C⟩
    rw [h0, hammingNorm_zero] at hwt
    exact hu₀_ne (hammingNorm_eq_zero.mp hwt.symm)
  have hnt : (interleavedCode s C₀ : Set (Fin (m₀ * s) → F)).Nontrivial :=
    ⟨(lift0 ⟨u₀, hu₀C⟩).1, (lift0 ⟨u₀, hu₀C⟩).2, 0, Submodule.zero_mem _, hc₀_ne⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨x, hx, y, hy, hxy, hd_eq⟩ := Set.exists_hammingDist_eq_hammingMinDist hnt₀
    let c := lift0 ⟨-x + y, C₀.add_mem (C₀.neg_mem hx) hy⟩
    have hc_ne : c.1 ≠ 0 := by
      intro h0
      have hwt := hlift0_wt ⟨-x + y, C₀.add_mem (C₀.neg_mem hx) hy⟩
      rw [h0, hammingNorm_zero] at hwt
      have hsub0 : -x + y = 0 := hammingNorm_eq_zero.mp hwt.symm
      exact hxy (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using hsub0)).symm
    calc
      (interleavedCode s C₀ : Set (Fin (m₀ * s) → F)).hammingMinDist ≤ hammingNorm c.1 :=
        Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _) c.2 hc_ne
      _ = hammingNorm (-x + y) := hlift0_wt _
      _ = hammingDist x y := (hammingDist_eq_hammingNorm x y).symm
      _ = (C₀ : Set (Fin m₀ → F)).hammingMinDist := hd_eq
  · refine (Set.le_hammingMinDist_iff hnt).mpr fun x hx y hy hxy ↦ ?_
    let c := -x + y
    have hc_mem : c ∈ interleavedCode s C₀ :=
      (interleavedCode s C₀).add_mem ((interleavedCode s C₀).neg_mem hx) hy
    have hc_ne : c ≠ 0 := fun h0 ↦
      hxy (eq_of_sub_eq_zero (by simpa [c, sub_eq_add_neg, add_comm] using h0)).symm
    have hex_slice : ∃ a : Fin s, interleavedSlice s a c ≠ 0 := by
      by_contra hall
      push Not at hall
      have hwt0 : hammingNorm c = 0 := by
        rw [hammingNorm_eq_sum_interleavedSlice]
        exact Finset.sum_eq_zero fun a _ ↦ by rw [hall a, hammingNorm_zero]
      exact hc_ne (hammingNorm_eq_zero.mp hwt0)
    obtain ⟨a, ha_ne⟩ := hex_slice
    rw [hammingDist_eq_hammingNorm]
    change (C₀ : Set (Fin m₀ → F)).hammingMinDist ≤ hammingNorm c
    rw [hammingNorm_eq_sum_interleavedSlice]
    have h0_mem : (0 : Fin m₀ → F) ∈ (C₀ : Set (Fin m₀ → F)) := C₀.zero_mem
    have ha_mem : interleavedSlice s a c ∈ (C₀ : Set (Fin m₀ → F)) :=
      (mem_interleavedCode_iff.mp hc_mem) a
    calc
      (C₀ : Set (Fin m₀ → F)).hammingMinDist ≤ hammingNorm (interleavedSlice s a c) :=
        Set.hammingMinDist_le_hammingNorm h0_mem ha_mem ha_ne
      _ ≤ ∑ b : Fin s, hammingNorm (interleavedSlice s b c) :=
        Finset.single_le_sum (f := fun b ↦ hammingNorm (interleavedSlice s b c))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)

/-- `s`-way interleaving preserves `(t, r)`-availability (`H₀ ⊗ I_s` parity-check replication). -/
theorem IsAvailableLocallyRepairable.interleavedCode {F : Type*} [Field F] [DecidableEq F]
    (s : ℕ) {m₀ t r : ℕ} {C₀ : LinearCode F (Fin m₀)}
    (hC₀ : IsAvailableLocallyRepairable C₀ t r) :
    IsAvailableLocallyRepairable (TauCeti.interleavedCode s C₀) t r := by
  classical
  intro j
  let qa := (interleaveIndexEquiv m₀ s).symm j
  let q := qa.1
  let a := qa.2
  have hj_eq : interleaveIndexEquiv m₀ s (q, a) = j :=
    (interleaveIndexEquiv m₀ s).apply_symm_apply j
  obtain ⟨S₀, hS₀_card, hS₀_mem, hS₀_pair⟩ := hC₀ q
  let liftDual : (Fin m₀ → F) → (Fin (m₀ * s) → F) := fun h k ↦
    if ((interleaveIndexEquiv m₀ s).symm k).2 = a then
      h ((interleaveIndexEquiv m₀ s).symm k).1
    else 0
  let emb : Fin m₀ ↪ Fin (m₀ * s) :=
    ⟨fun q' ↦ interleaveIndexEquiv m₀ s (q', a),
      fun _ _ heq ↦ (Prod.mk.inj ((interleaveIndexEquiv m₀ s).injective heq)).1⟩
  have hemb : ∀ q' : Fin m₀, emb q' = interleaveIndexEquiv m₀ s (q', a) := fun _ ↦ rfl
  have hsupp_lift : ∀ h : Fin m₀ → F, wordSupport (liftDual h) = (wordSupport h).map emb := by
    intro h
    ext k
    simp only [mem_wordSupport, liftDual, Finset.mem_map]
    constructor
    · intro hk
      by_cases hka : ((interleaveIndexEquiv m₀ s).symm k).2 = a
      · simp only [hka, ↓reduceIte] at hk
        refine ⟨((interleaveIndexEquiv m₀ s).symm k).1, hk, ?_⟩
        rw [hemb]
        calc
          interleaveIndexEquiv m₀ s (((interleaveIndexEquiv m₀ s).symm k).1, a) =
              interleaveIndexEquiv m₀ s ((interleaveIndexEquiv m₀ s).symm k) := by
            rw [← hka, Prod.mk.eta]
          _ = k := (interleaveIndexEquiv m₀ s).apply_symm_apply k
      · simp only [hka, ↓reduceIte] at hk
        exact False.elim (hk rfl)
    · rintro ⟨q', hq', rfl⟩
      rw [hemb, Equiv.symm_apply_apply]
      simpa using hq'
  have hinj_lift : Function.Injective liftDual := by
    intro h₁ h₂ heq
    ext q'
    have hk := congrFun heq (interleaveIndexEquiv m₀ s (q', a))
    simpa [liftDual] using hk
  let S : Finset (Fin (m₀ * s) → F) := S₀.image liftDual
  refine ⟨S, Finset.card_image_of_injective _ hinj_lift ▸ hS₀_card, ?_, ?_⟩
  · intro h' hh'
    obtain ⟨h, hhS₀, rfl⟩ := Finset.mem_image.mp hh'
    obtain ⟨hh_dual, hh_wt, hq_supp⟩ := hS₀_mem h hhS₀
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_euclideanDual]
      intro c hc
      rw [dotProduct, ← (interleaveIndexEquiv m₀ s).sum_comp
        (fun k ↦ c k * liftDual h k), Fintype.sum_prod_type_right]
      rw [Finset.sum_eq_single a]
      · have hslice_mem : interleavedSlice s a c ∈ C₀ :=
          (mem_interleavedCode_iff.mp hc) a
        have horth := mem_euclideanDual.mp hh_dual (interleavedSlice s a c) hslice_mem
        have hcongr :
            (∑ q' : Fin m₀, c (interleaveIndexEquiv m₀ s (q', a)) *
              liftDual h (interleaveIndexEquiv m₀ s (q', a))) =
            interleavedSlice s a c ⬝ᵥ h :=
          Finset.sum_congr rfl fun q' _ ↦ by
            dsimp only [liftDual]
            simp only [Equiv.symm_apply_apply, ↓reduceIte]
            rfl
        rw [hcongr]
        exact horth
      · intro b _ hb
        refine Finset.sum_eq_zero fun q' _ ↦ ?_
        simp [liftDual, hb]
      · intro habs; exact False.elim (habs (Finset.mem_univ a))
    · rw [← card_wordSupport, hsupp_lift, Finset.card_map,
        card_wordSupport]
      exact hh_wt
    · rw [hsupp_lift, Finset.mem_map]
      exact ⟨q, hq_supp, hj_eq⟩
  · intro h₁' hh₁' h₂' hh₂' hne'
    obtain ⟨h₁, hh₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hh₁')
    obtain ⟨h₂, hh₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hh₂')
    have hne : h₁ ≠ h₂ := fun h ↦ hne' (congrArg liftDual h)
    have hinter₀ := hS₀_pair hh₁ hh₂ hne
    rw [hsupp_lift h₁, hsupp_lift h₂, ← Finset.map_inter, hinter₀, Finset.map_singleton,
      hemb, hj_eq]

/-- **Polynomial-expansion identity for interleaved cyclic codes**: if `g₀ ∣ X ^ m₀ - 1` over a
field `F` (`m₀ ≠ 0`, `s ≠ 0`), then `Polynomial.expand F s g₀ ∣ X ^ (m₀ * s) - 1` and
`cyclicCodeOfGenPoly (m₀ * s) (Polynomial.expand F s g₀) =
interleavedCode s (cyclicCodeOfGenPoly m₀ g₀)`. -/
theorem cyclicCodeOfGenPoly_expand_eq_interleavedCode {F : Type*} [Field F] {m₀ s : ℕ}
    [NeZero m₀] [NeZero s] {g₀ : F[X]} (hg₀ : g₀ ∣ X ^ m₀ - 1) :
    Polynomial.expand F s g₀ ∣ X ^ (m₀ * s) - 1 ∧
      cyclicCodeOfGenPoly (m₀ * s) (Polynomial.expand F s g₀) =
        interleavedCode s (cyclicCodeOfGenPoly m₀ g₀) := by
  have hm₀_pos : 0 < m₀ := NeZero.pos m₀
  have hs_pos : 0 < s := NeZero.pos s
  let _ : NeZero (m₀ * s) := ⟨Nat.ne_of_gt (Nat.mul_pos hm₀_pos hs_pos)⟩
  have hdvd_exp : Polynomial.expand F s g₀ ∣ X ^ (m₀ * s) - 1 := by
    have hmap := map_dvd (Polynomial.expand F s) hg₀
    simpa [map_sub, map_pow, expand_X, map_one, ← pow_mul, mul_comm s m₀] using hmap
  refine ⟨hdvd_exp, ?_⟩
  have hle : interleavedCode s (cyclicCodeOfGenPoly m₀ g₀) ≤
      cyclicCodeOfGenPoly (m₀ * s) (Polynomial.expand F s g₀) := by
    intro c hc
    rw [mem_cyclicCodeOfGenPoly]
    have hdecomp : codewordToPoly c =
        ∑ a : Fin s, X ^ a.1 * Polynomial.expand F s (codewordToPoly (interleavedSlice s a c)) := by
      have hdef : ∀ {n : ℕ} (v : Fin n → F),
          codewordToPoly v = ∑ i : Fin n, Polynomial.monomial i.1 (v i) :=
        fun v ↦ LinearMap.congr_fun (codewordToPoly_def _) v
      rw [hdef c, ← (interleaveIndexEquiv m₀ s).sum_comp
        (fun j ↦ Polynomial.monomial j.1 (c j)), Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hdef (interleavedSlice s a c), map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [expand_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial]
      change C (c ⟨q.1 * s + a.1, _⟩) * X ^ (q.1 * s + a.1) =
        X ^ a.1 * (C (c ⟨q.1 * s + a.1, _⟩) * X ^ (q.1 * s))
      rw [pow_add]
      ring
    rw [hdecomp]
    refine Finset.dvd_sum fun a _ ↦ ?_
    have ha_mem : g₀ ∣ codewordToPoly (interleavedSlice s a c) :=
      mem_cyclicCodeOfGenPoly.mp ((mem_interleavedCode_iff.mp hc) a)
    exact dvd_mul_of_dvd_right (map_dvd (Polynomial.expand F s) ha_mem) _
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  rw [finrank_interleavedCode, finrank_cyclicCodeOfGenPoly hg₀,
    finrank_cyclicCodeOfGenPoly hdvd_exp, natDegree_expand]
  rw [Nat.mul_sub_left_distrib, mul_comm s m₀, mul_comm s g₀.natDegree]

/-- **Tensor-product characterization of the base cyclic LRC**: `cyclicCodeOfGenPoly ((r + 1) * s)
(X ^ s - 1)` coincides with the `s`-way interleaving of `singleParityCheckCode` (parity-check matrix
`(1 1 … 1) ⊗ I_s`). -/
theorem cyclicCodeOfGenPoly_X_pow_sub_one_eq_interleavedCode (r : ℕ) {s : ℕ} [NeZero s] :
    cyclicCodeOfGenPoly ((r + 1) * s) (X ^ s - 1 : (ZMod 2)[X]) =
      interleavedCode s (singleParityCheckCode (ZMod 2) (Fin (r + 1))) := by
  have hdvd : (X - 1 : (ZMod 2)[X]) ∣ X ^ (r + 1) - 1 := by
    simpa using sub_dvd_pow_sub_pow (X : (ZMod 2)[X]) 1 (r + 1)
  have hexp : Polynomial.expand (ZMod 2) s (X - 1 : (ZMod 2)[X]) = X ^ s - 1 := by
    simp [map_sub, expand_X]
  rw [← hexp, (cyclicCodeOfGenPoly_expand_eq_interleavedCode hdvd).2, cyclicCodeOfGenPoly_X_sub_one]

end InterleavedCodes

end TauCeti
