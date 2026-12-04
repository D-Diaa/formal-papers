module

public import PaperLib.Order.Lattice.InvolutiveStoneFinite
import Mathlib.Order.Zorn

/-!
# Prime-Filter Representation for Perfect Paradefinite Algebras

This module develops prime filters of bounded distributive lattices and establishes the
Cignoli–Gomes subdirect representation theorem for perfect paradefinite algebras via
homomorphisms into `Order.ParadefiniteSix` and `Order.ParadefiniteThree`.

## Main definitions and results

* `Order.IsPrimeFilter`: prime filters of bounded lattices and their basic membership API.
* `Order.exists_isPrimeFilter_separating`: Birkhoff–Stone prime-filter separation in bounded
  distributive lattices.
* `Order.ParadefiniteSix.isPrimeFilter_iff` and
  `Order.ParadefiniteSix.isPrimeFilter_iff_exists_canonical_hom`: classification of all four
  prime filters of `Order.ParadefiniteSix` (`↑et`, `↑b`, `↑n`, `↑f`) and their realization as
  preimages of `Order.ParadefiniteSix.upsetB` under canonical endomorphisms.
* `Order.PerfectParadefiniteAlgebra.primeFilterHom`: canonical homomorphism
  `L → Order.ParadefiniteSix` associated to a prime filter `P`.
* `Order.PerfectParadefiniteAlgebra.le_iff_forall_hom_six` and
  `Order.PerfectParadefiniteAlgebra.eq_iff_forall_hom_six`: order and equality separation
  (subdirect representation) by homomorphisms into `Order.ParadefiniteSix`.
* `Order.PerfectParadefiniteAlgebra.eq_top_iff_forall_hom_three` and
  `Order.PerfectParadefiniteAlgebra.exists_hom_pi_three_eq_top_iff`: top-element separation by
  homomorphisms into `Order.ParadefiniteThree` and powers thereof.

## Axioms

All results in this module rely solely on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

universe u

namespace Order

open InvolutionLattice

/-- A subset `P` of a bounded lattice `L` is a **prime filter** if it is a proper filter
(`⊤ ∈ P`, `⊥ ∉ P`, upward-closed, closed under binary meets) satisfying the primality condition
`a ⊔ b ∈ P → a ∈ P ∨ b ∈ P`. -/
def IsPrimeFilter {L : Type*} [Lattice L] [BoundedOrder L] (P : Set L) : Prop :=
  ⊤ ∈ P ∧ ⊥ ∉ P ∧ IsUpperSet P ∧
    (∀ a b, a ∈ P → b ∈ P → a ⊓ b ∈ P) ∧
    (∀ a b, a ⊔ b ∈ P → a ∈ P ∨ b ∈ P)

/-- Unfolding characterization of `Order.IsPrimeFilter`. -/
theorem isPrimeFilter_iff {L : Type*} [Lattice L] [BoundedOrder L] (P : Set L) :
    IsPrimeFilter P ↔
      ⊤ ∈ P ∧ ⊥ ∉ P ∧ IsUpperSet P ∧
        (∀ a b, a ∈ P → b ∈ P → a ⊓ b ∈ P) ∧
        (∀ a b, a ⊔ b ∈ P → a ∈ P ∨ b ∈ P) := by
  rfl

namespace IsPrimeFilter

variable {L : Type*} [Lattice L] [BoundedOrder L] {P : Set L}

/-- Every prime filter contains `⊤`. -/
theorem top_mem (hP : IsPrimeFilter P) : (⊤ : L) ∈ P := hP.1

/-- No prime filter contains `⊥`. -/
theorem bot_notMem (hP : IsPrimeFilter P) : (⊥ : L) ∉ P := hP.2.1

/-- Every prime filter is an upper set. -/
theorem isUpperSet (hP : IsPrimeFilter P) : IsUpperSet P := hP.2.2.1

/-- Every prime filter is closed under binary meets. -/
theorem inf_mem (hP : IsPrimeFilter P) {a b : L} (ha : a ∈ P) (hb : b ∈ P) : a ⊓ b ∈ P :=
  hP.2.2.2.1 a b ha hb

/-- Membership of a join in a prime filter splits into membership of one of the summands. -/
theorem mem_or_mem_of_sup_mem (hP : IsPrimeFilter P) {a b : L} (hab : a ⊔ b ∈ P) :
    a ∈ P ∨ b ∈ P :=
  hP.2.2.2.2 a b hab

/-- Meet membership equivalence for a prime filter. -/
theorem inf_mem_iff (hP : IsPrimeFilter P) (a b : L) : a ⊓ b ∈ P ↔ a ∈ P ∧ b ∈ P :=
  ⟨fun h ↦ ⟨hP.isUpperSet inf_le_left h, hP.isUpperSet inf_le_right h⟩,
    fun ⟨ha, hb⟩ ↦ hP.inf_mem ha hb⟩

/-- Join membership equivalence for a prime filter. -/
theorem sup_mem_iff (hP : IsPrimeFilter P) (a b : L) : a ⊔ b ∈ P ↔ a ∈ P ∨ b ∈ P :=
  ⟨hP.mem_or_mem_of_sup_mem, fun h ↦ h.elim (hP.isUpperSet le_sup_left)
    (hP.isUpperSet le_sup_right)⟩

end IsPrimeFilter

/-- **Birkhoff–Stone Prime Filter Separation**: in any bounded distributive lattice `L`, if
`¬ a ≤ b`, then there exists a prime filter `P` with `a ∈ P` and `b ∉ P`. -/
theorem exists_isPrimeFilter_separating {L : Type*} [DistribLattice L] [BoundedOrder L]
    {a b : L} (h : ¬ a ≤ b) :
    ∃ P : Set L, IsPrimeFilter P ∧ a ∈ P ∧ b ∉ P := by
  let S : Set (Set L) :=
    {F | a ∈ F ∧ b ∉ F ∧ IsUpperSet F ∧ ∀ x y, x ∈ F → y ∈ F → x ⊓ y ∈ F}
  have hF0 : {x : L | a ≤ x} ∈ S :=
    ⟨le_rfl, h, fun _ _ hxy hx ↦ hx.trans hxy, fun _ _ hx hy ↦ le_inf hx hy⟩
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ F ∈ c, F ⊆ ub := by
    intro c hcS hc hne
    refine ⟨⋃₀ c, ⟨?_, ?_, ?_, ?_⟩, fun F hF ↦ Set.subset_sUnion_of_mem hF⟩
    · obtain ⟨F, hF⟩ := hne
      exact Set.mem_sUnion.mpr ⟨F, hF, (hcS hF).1⟩
    · rintro ⟨F, hF, hbF⟩
      exact (hcS hF).2.1 hbF
    · intro x y hxy ⟨F, hF, hxF⟩
      exact ⟨F, hF, (hcS hF).2.2.1 hxy hxF⟩
    · intro x y ⟨F₁, hF₁, hx₁⟩ ⟨F₂, hF₂, hy₂⟩
      rcases hc.total hF₁ hF₂ with hsub | hsub
      · exact ⟨F₂, hF₂, (hcS hF₂).2.2.2 x y (hsub hx₁) hy₂⟩
      · exact ⟨F₁, hF₁, (hcS hF₁).2.2.2 x y hx₁ (hsub hy₂)⟩
  obtain ⟨P, hFP, hmax⟩ := zorn_subset_nonempty S hchain {x : L | a ≤ x} hF0
  have hPS : P ∈ S := hmax.prop
  refine ⟨P, ⟨?_, ?_, hPS.2.2.1, hPS.2.2.2, ?_⟩, hPS.1, hPS.2.1⟩
  · exact hPS.2.2.1 le_top hPS.1
  · intro hbot
    exact hPS.2.1 (hPS.2.2.1 bot_le hbot)
  · intro x y hxy
    by_contra hnot
    push Not at hnot
    obtain ⟨hxP, hyP⟩ := hnot
    have hmem : ∀ z : L, z ∉ P → ∃ p ∈ P, p ⊓ z ≤ b := by
      intro z hzP
      let Q : Set L := {w | ∃ p ∈ P, p ⊓ z ≤ w}
      have hPQ : P ⊆ Q := fun p hp ↦ ⟨p, hp, inf_le_left⟩
      have hzQ : z ∈ Q := ⟨a, hPS.1, inf_le_right⟩
      have hQne : Q ≠ P := fun hEq ↦ hzP (hEq ▸ hzQ)
      have hQnotS : Q ∉ S := fun hQS ↦ hQne (hmax.eq_of_subset hQS hPQ).symm
      have hQ_upper : IsUpperSet Q := by
        intro u v huv ⟨p, hp, hle⟩
        exact ⟨p, hp, hle.trans huv⟩
      have hQ_inf : ∀ u v, u ∈ Q → v ∈ Q → u ⊓ v ∈ Q := by
        intro u v ⟨p, hp, hpu⟩ ⟨q, hq, hqv⟩
        refine ⟨p ⊓ q, hPS.2.2.2 p q hp hq, ?_⟩
        exact le_inf ((inf_le_inf_right z inf_le_left).trans hpu)
          ((inf_le_inf_right z inf_le_right).trans hqv)
      by_contra hno
      exact hQnotS ⟨hPQ hPS.1, hno, hQ_upper, hQ_inf⟩
    obtain ⟨p, hpP, hpx⟩ := hmem x hxP
    obtain ⟨q, hqP, hqy⟩ := hmem y hyP
    have hpq : p ⊓ q ∈ P := hPS.2.2.2 p q hpP hqP
    have hmem_inf : (p ⊓ q) ⊓ (x ⊔ y) ∈ P := hPS.2.2.2 _ _ hpq hxy
    have hle_b : (p ⊓ q) ⊓ (x ⊔ y) ≤ b := by
      rw [inf_sup_left]
      exact sup_le ((inf_le_inf_right x inf_le_left).trans hpx)
        ((inf_le_inf_right y inf_le_right).trans hqy)
    exact hPS.2.1 (hPS.2.2.1 hle_b hmem_inf)

/-- The preimage of `ParadefiniteSix.upsetB` under any perfect paradefinite homomorphism is a
prime filter. -/
theorem PerfectParadefiniteHom.isPrimeFilter_preimage_upsetB {L : Type*}
    [PerfectParadefiniteAlgebra L] (f : PerfectParadefiniteHom L ParadefiniteSix) :
    IsPrimeFilter ((f : L → ParadefiniteSix) ⁻¹' ParadefiniteSix.upsetB) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [ParadefiniteSix.mem_upsetB_iff]
  · simp [ParadefiniteSix.mem_upsetB_iff]
  · intro x y hxy hx
    rw [Set.mem_preimage, ParadefiniteSix.mem_upsetB_iff_le] at hx ⊢
    exact hx.trans (OrderHomClass.mono f hxy)
  · intro x y hx hy
    rw [Set.mem_preimage, ParadefiniteSix.mem_upsetB_iff_le] at hx hy ⊢
    rw [map_inf]
    exact le_inf hx hy
  · intro x y hxy
    rw [Set.mem_preimage, map_sup, ParadefiniteSix.mem_upsetB_iff] at hxy
    rw [Set.mem_preimage, Set.mem_preimage, ParadefiniteSix.mem_upsetB_iff,
      ParadefiniteSix.mem_upsetB_iff]
    cases hx : f x <;> cases hy : f y <;> simp_all

namespace ParadefiniteSix

/-- Classification of all prime filters of `ParadefiniteSix`: the four principal filters
`↑et`, `↑b`, `↑n`, and `↑f`. -/
theorem isPrimeFilter_iff (P : Set ParadefiniteSix) :
    IsPrimeFilter P ↔
      P = {x | ParadefiniteSix.et ≤ x} ∨
      P = {x | ParadefiniteSix.b ≤ x} ∨
      P = {x | ParadefiniteSix.n ≤ x} ∨
      P = {x | ParadefiniteSix.f ≤ x} := by
  constructor
  · intro hP
    have het : ParadefiniteSix.et ∈ P := by
      rw [← ParadefiniteSix.top_eq]
      exact hP.top_mem
    have hef : ParadefiniteSix.ef ∉ P := by
      rw [← ParadefiniteSix.bot_eq]
      exact hP.bot_notMem
    by_cases hf : ParadefiniteSix.f ∈ P
    · right; right; right
      ext x
      simp only [Set.mem_ofPred_eq]
      cases x
      · exact ⟨fun hx ↦ (hef hx).elim, fun h ↦ absurd h (by decide)⟩
      · exact ⟨fun _ ↦ le_rfl, fun _ ↦ hf⟩
      · exact ⟨fun _ ↦ by decide, fun _ ↦ hP.isUpperSet (by decide : ParadefiniteSix.f ≤ .n) hf⟩
      · exact ⟨fun _ ↦ by decide, fun _ ↦ hP.isUpperSet (by decide : ParadefiniteSix.f ≤ .b) hf⟩
      · exact ⟨fun _ ↦ by decide, fun _ ↦ hP.isUpperSet (by decide : ParadefiniteSix.f ≤ .t) hf⟩
      · exact ⟨fun _ ↦ by decide, fun _ ↦ het⟩
    · by_cases hn : ParadefiniteSix.n ∈ P
      · have hb : ParadefiniteSix.b ∉ P := fun hb ↦
          hf (by simpa only [inf_n_b] using hP.inf_mem hn hb)
        have ht : ParadefiniteSix.t ∈ P :=
          hP.isUpperSet (by decide : ParadefiniteSix.n ≤ .t) hn
        right; right; left
        ext x
        simp only [Set.mem_ofPred_eq]
        cases x
        · exact ⟨fun hx ↦ (hef hx).elim, fun h ↦ absurd h (by decide)⟩
        · exact ⟨fun hx ↦ (hf hx).elim, fun h ↦ absurd h (by decide)⟩
        · exact ⟨fun _ ↦ le_rfl, fun _ ↦ hn⟩
        · exact ⟨fun hx ↦ (hb hx).elim, fun h ↦ absurd h (by decide)⟩
        · exact ⟨fun _ ↦ by decide, fun _ ↦ ht⟩
        · exact ⟨fun _ ↦ by decide, fun _ ↦ het⟩
      · by_cases hb : ParadefiniteSix.b ∈ P
        · have ht : ParadefiniteSix.t ∈ P :=
            hP.isUpperSet (by decide : ParadefiniteSix.b ≤ .t) hb
          right; left
          ext x
          simp only [Set.mem_ofPred_eq]
          cases x
          · exact ⟨fun hx ↦ (hef hx).elim, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun hx ↦ (hf hx).elim, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun hx ↦ (hn hx).elim, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun _ ↦ le_rfl, fun _ ↦ hb⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ ht⟩
          · exact ⟨fun _ ↦ by decide, fun _ ↦ het⟩
        · have ht : ParadefiniteSix.t ∉ P := fun ht ↦ by
            have hsup : ParadefiniteSix.n ⊔ .b ∈ P := by rwa [sup_n_b]
            exact (hP.mem_or_mem_of_sup_mem hsup).elim hn hb
          left
          ext x
          simp only [Set.mem_ofPred_eq]
          cases x
          · exact ⟨fun hx ↦ (hef hx).elim, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun hx ↦ (hf hx).elim, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun hx ↦ (hn hx).elim, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun hx ↦ (hb hx).elim, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun hx ↦ (ht hx).elim, fun h ↦ absurd h (by decide)⟩
          · exact ⟨fun _ ↦ le_rfl, fun _ ↦ het⟩
  · rintro (rfl | rfl | rfl | rfl)
    · rw [← preimage_toThreeN_upsetB]
      exact PerfectParadefiniteHom.isPrimeFilter_preimage_upsetB toThreeN
    · rw [← preimage_id_upsetB]
      exact PerfectParadefiniteHom.isPrimeFilter_preimage_upsetB
        (PerfectParadefiniteHom.id ParadefiniteSix)
    · rw [← preimage_swapBN_upsetB]
      exact PerfectParadefiniteHom.isPrimeFilter_preimage_upsetB swapBN
    · rw [← preimage_toThreeB_upsetB]
      exact PerfectParadefiniteHom.isPrimeFilter_preimage_upsetB toThreeB

/-- Every prime filter of `ParadefiniteSix` is the preimage of `ParadefiniteSix.upsetB` under
one of the four canonical endomorphisms `id`, `swapBN`, `toThreeB`, `toThreeN`. -/
theorem isPrimeFilter_iff_exists_canonical_hom (P : Set ParadefiniteSix) :
    IsPrimeFilter P ↔
      P = (PerfectParadefiniteHom.id ParadefiniteSix : ParadefiniteSix → ParadefiniteSix) ⁻¹'
            upsetB ∨
      P = (swapBN : ParadefiniteSix → ParadefiniteSix) ⁻¹' upsetB ∨
      P = (toThreeB : ParadefiniteSix → ParadefiniteSix) ⁻¹' upsetB ∨
      P = (toThreeN : ParadefiniteSix → ParadefiniteSix) ⁻¹' upsetB := by
  rw [isPrimeFilter_iff, preimage_id_upsetB, preimage_swapBN_upsetB, preimage_toThreeB_upsetB,
    preimage_toThreeN_upsetB]
  tauto

/-- Every prime filter of `ParadefiniteSix` is realized as the preimage of `upsetB` under some
perfect paradefinite endomorphism of `ParadefiniteSix`. -/
theorem exists_endomorphism_preimage_upsetB {P : Set ParadefiniteSix} (hP : IsPrimeFilter P) :
    ∃ f : PerfectParadefiniteHom ParadefiniteSix ParadefiniteSix,
      (f : ParadefiniteSix → ParadefiniteSix) ⁻¹' upsetB = P := by
  rcases (isPrimeFilter_iff_exists_canonical_hom P).mp hP with rfl | rfl | rfl | rfl
  · exact ⟨PerfectParadefiniteHom.id ParadefiniteSix, rfl⟩
  · exact ⟨swapBN, rfl⟩
  · exact ⟨toThreeB, rfl⟩
  · exact ⟨toThreeN, rfl⟩

end ParadefiniteSix

namespace PerfectParadefiniteAlgebra

section

variable {L : Type*} [PerfectParadefiniteAlgebra L]

private def evalOfBools (d n a i : Bool) : ParadefiniteSix :=
  if d then .et
  else if !n then .ef
  else if a then (if i then .b else .t)
  else (if i then .f else .n)

private def validQuad (d n a i : Bool) : Bool :=
  (!d || a) && (!a || n) && (!d || !i) && (n || i)

private theorem evalOfBools_sup :
    ∀ dx nx ax ix dy ny ay iy : Bool,
      validQuad dx nx ax ix = true → validQuad dy ny ay iy = true →
      evalOfBools (dx || dy) (nx || ny) (ax || ay) (ix && iy) =
        evalOfBools dx nx ax ix ⊔ evalOfBools dy ny ay iy := by
  decide

private theorem evalOfBools_inf :
    ∀ dx nx ax ix dy ny ay iy : Bool,
      validQuad dx nx ax ix = true → validQuad dy ny ay iy = true →
      evalOfBools (dx && dy) (nx && ny) (ax && ay) (ix || iy) =
        evalOfBools dx nx ax ix ⊓ evalOfBools dy ny ay iy := by
  decide

private theorem evalOfBools_inv :
    ∀ dx nx ax ix : Bool,
      validQuad dx nx ax ix = true →
      evalOfBools (!nx) (!dx) ix ax = InvolutionLattice.inv (evalOfBools dx nx ax ix) := by
  decide

private theorem evalOfBools_cons :
    ∀ dx nx ax ix : Bool,
      validQuad dx nx ax ix = true →
      evalOfBools (dx || !nx) (dx || !nx) (dx || !nx) (!(dx || !nx)) =
        PerfectParadefiniteAlgebra.cons (evalOfBools dx nx ax ix) := by
  decide

private theorem evalOfBools_b_le_iff :
    ∀ dx nx ax ix : Bool,
      validQuad dx nx ax ix = true →
      (ParadefiniteSix.b ≤ evalOfBools dx nx ax ix ↔ ax = true) := by
  decide

private theorem evalOfBools_eq_et_iff :
    ∀ dx nx ax ix : Bool,
      validQuad dx nx ax ix = true →
      (evalOfBools dx nx ax ix = .et ↔ dx = true) := by
  decide

private def primeFilterEval (P : Set L) [DecidablePred (· ∈ P)] (x : L) : ParadefiniteSix :=
  if delta x ∈ P then .et
  else if nablaOfCons x ∉ P then .ef
  else if x ∈ P then (if InvolutionLattice.inv x ∈ P then .b else .t)
  else (if InvolutionLattice.inv x ∈ P then .f else .n)

private theorem primeFilterEval_eq_evalOfBools (P : Set L) [DecidablePred (· ∈ P)] (x : L) :
    primeFilterEval P x =
      evalOfBools (decide (delta x ∈ P)) (decide (nablaOfCons x ∈ P))
        (decide (x ∈ P)) (decide (InvolutionLattice.inv x ∈ P)) := by
  simp only [primeFilterEval, evalOfBools, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not]

private theorem inv_delta_mem_iff {P : Set L} (hP : IsPrimeFilter P) (x : L) :
    InvolutionLattice.inv (delta x) ∈ P ↔ delta x ∉ P := by
  constructor
  · intro hinv hmem
    have hbot : (⊥ : L) ∈ P := by
      rw [← delta_inf_inv_delta x]
      exact hP.inf_mem hmem hinv
    exact hP.bot_notMem hbot
  · intro hnot
    have htop : delta x ⊔ InvolutionLattice.inv (delta x) ∈ P := by
      rw [delta_sup_inv_delta]
      exact hP.top_mem
    exact (hP.mem_or_mem_of_sup_mem htop).resolve_left hnot

private theorem inv_nablaOfCons_mem_iff {P : Set L} (hP : IsPrimeFilter P) (x : L) :
    InvolutionLattice.inv (nablaOfCons x) ∈ P ↔ nablaOfCons x ∉ P := by
  constructor
  · intro hinv hmem
    have hbot : (⊥ : L) ∈ P := by
      rw [← nablaOfCons_inf_inv_nablaOfCons x]
      exact hP.inf_mem hmem hinv
    exact hP.bot_notMem hbot
  · intro hnot
    have htop : nablaOfCons x ⊔ InvolutionLattice.inv (nablaOfCons x) ∈ P := by
      rw [nablaOfCons_sup_inv_nablaOfCons]
      exact hP.top_mem
    exact (hP.mem_or_mem_of_sup_mem htop).resolve_left hnot

private theorem delta_mem_imp_mem {P : Set L} (hP : IsPrimeFilter P) {x : L}
    (h : delta x ∈ P) : x ∈ P :=
  hP.isUpperSet (delta_le x) h

private theorem mem_imp_nablaOfCons_mem {P : Set L} (hP : IsPrimeFilter P) {x : L}
    (h : x ∈ P) : nablaOfCons x ∈ P :=
  hP.isUpperSet (le_nablaOfCons x) h

private theorem delta_mem_imp_inv_notMem {P : Set L} (hP : IsPrimeFilter P) {x : L}
    (h : delta x ∈ P) : InvolutionLattice.inv x ∉ P := by
  intro hinv
  have hbot : (⊥ : L) ∈ P := by
    have : delta x ⊓ InvolutionLattice.inv x = ⊥ := by
      rw [delta_def]
      calc
        x ⊓ cons x ⊓ InvolutionLattice.inv x = x ⊓ InvolutionLattice.inv x ⊓ cons x := by ac_rfl
        _ = ⊥ := inf_inv_inf_cons x
    rw [← this]
    exact hP.inf_mem h hinv
  exact hP.bot_notMem hbot

private theorem nablaOfCons_notMem_imp_inv_mem {P : Set L} (hP : IsPrimeFilter P) {x : L}
    (h : nablaOfCons x ∉ P) : InvolutionLattice.inv x ∈ P := by
  have htop : nablaOfCons x ⊔ InvolutionLattice.inv x = ⊤ := by
    have hbot : InvolutionLattice.inv (nablaOfCons x) ⊓ x = ⊥ := by
      rw [← pcompl_eq_inv_nabla, inf_comm]
      exact (le_pcompl_iff_inf_eq_bot x (pcompl x)).mp le_rfl
    have hc := congrArg InvolutionLattice.inv hbot
    rw [InvolutionLattice.inv_inf, InvolutionLattice.inv_inv, InvolutionLattice.inv_bot] at hc
    exact hc
  have hm : nablaOfCons x ⊔ InvolutionLattice.inv x ∈ P := htop ▸ hP.top_mem
  exact (hP.mem_or_mem_of_sup_mem hm).resolve_left h

private theorem validQuad_of_isPrimeFilter {P : Set L} [DecidablePred (· ∈ P)]
    (hP : IsPrimeFilter P) (x : L) :
    validQuad (decide (delta x ∈ P)) (decide (nablaOfCons x ∈ P))
      (decide (x ∈ P)) (decide (InvolutionLattice.inv x ∈ P)) = true := by
  simp only [validQuad, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · by_cases h : delta x ∈ P
    · exact Or.inr (delta_mem_imp_mem hP h)
    · exact Or.inl h
  · by_cases h : x ∈ P
    · exact Or.inr (mem_imp_nablaOfCons_mem hP h)
    · exact Or.inl h
  · by_cases h : delta x ∈ P
    · exact Or.inr (delta_mem_imp_inv_notMem hP h)
    · exact Or.inl h
  · by_cases h : nablaOfCons x ∈ P
    · exact Or.inl h
    · exact Or.inr (nablaOfCons_notMem_imp_inv_mem hP h)

private theorem decide_or_eq (p q : Prop) [Decidable p] [Decidable q] [Decidable (p ∨ q)] :
    decide (p ∨ q) = (decide p || decide q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

private theorem decide_and_eq (p q : Prop) [Decidable p] [Decidable q] [Decidable (p ∧ q)] :
    decide (p ∧ q) = (decide p && decide q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

private theorem primeFilterEval_map_sup {P : Set L} [DecidablePred (· ∈ P)]
    (hP : IsPrimeFilter P) (x y : L) :
    primeFilterEval P (x ⊔ y) = primeFilterEval P x ⊔ primeFilterEval P y := by
  rw [primeFilterEval_eq_evalOfBools, primeFilterEval_eq_evalOfBools,
    primeFilterEval_eq_evalOfBools]
  have hd : decide (delta (x ⊔ y) ∈ P) = (decide (delta x ∈ P) || decide (delta y ∈ P)) := by
    simp only [delta_sup, hP.sup_mem_iff, decide_or_eq]
  have hn : decide (nablaOfCons (x ⊔ y) ∈ P) =
      (decide (nablaOfCons x ∈ P) || decide (nablaOfCons y ∈ P)) := by
    simp only [nablaOfCons_sup, hP.sup_mem_iff, decide_or_eq]
  have ha : decide (x ⊔ y ∈ P) = (decide (x ∈ P) || decide (y ∈ P)) := by
    simp only [hP.sup_mem_iff, decide_or_eq]
  have hi : decide (InvolutionLattice.inv (x ⊔ y) ∈ P) =
      (decide (InvolutionLattice.inv x ∈ P) && decide (InvolutionLattice.inv y ∈ P)) := by
    simp only [InvolutionLattice.inv_sup, hP.inf_mem_iff, decide_and_eq]
  rw [hd, hn, ha, hi]
  exact evalOfBools_sup _ _ _ _ _ _ _ _
    (validQuad_of_isPrimeFilter hP x) (validQuad_of_isPrimeFilter hP y)

private theorem primeFilterEval_map_inf {P : Set L} [DecidablePred (· ∈ P)]
    (hP : IsPrimeFilter P) (x y : L) :
    primeFilterEval P (x ⊓ y) = primeFilterEval P x ⊓ primeFilterEval P y := by
  rw [primeFilterEval_eq_evalOfBools, primeFilterEval_eq_evalOfBools,
    primeFilterEval_eq_evalOfBools]
  have hd : decide (delta (x ⊓ y) ∈ P) = (decide (delta x ∈ P) && decide (delta y ∈ P)) := by
    simp only [delta_inf, hP.inf_mem_iff, decide_and_eq]
  have hn : decide (nablaOfCons (x ⊓ y) ∈ P) =
      (decide (nablaOfCons x ∈ P) && decide (nablaOfCons y ∈ P)) := by
    simp only [nablaOfCons_inf, hP.inf_mem_iff, decide_and_eq]
  have ha : decide (x ⊓ y ∈ P) = (decide (x ∈ P) && decide (y ∈ P)) := by
    simp only [hP.inf_mem_iff, decide_and_eq]
  have hi : decide (InvolutionLattice.inv (x ⊓ y) ∈ P) =
      (decide (InvolutionLattice.inv x ∈ P) || decide (InvolutionLattice.inv y ∈ P)) := by
    simp only [InvolutionLattice.inv_inf, hP.sup_mem_iff, decide_or_eq]
  rw [hd, hn, ha, hi]
  exact evalOfBools_inf _ _ _ _ _ _ _ _
    (validQuad_of_isPrimeFilter hP x) (validQuad_of_isPrimeFilter hP y)

private theorem primeFilterEval_map_inv {P : Set L} [DecidablePred (· ∈ P)]
    (hP : IsPrimeFilter P) (x : L) :
    primeFilterEval P (InvolutionLattice.inv x) =
      InvolutionLattice.inv (primeFilterEval P x) := by
  rw [primeFilterEval_eq_evalOfBools, primeFilterEval_eq_evalOfBools]
  have hd : decide (delta (InvolutionLattice.inv x) ∈ P) = !decide (nablaOfCons x ∈ P) := by
    rw [delta_eq_inv_nabla_inv, InvolutionLattice.inv_inv]
    simp only [inv_nablaOfCons_mem_iff hP, decide_not]
  have hn : decide (nablaOfCons (InvolutionLattice.inv x) ∈ P) = !decide (delta x ∈ P) := by
    have hEq : nablaOfCons (InvolutionLattice.inv x) = InvolutionLattice.inv (delta x) := by
      rw [delta_eq_inv_nabla_inv, InvolutionLattice.inv_inv]
    rw [hEq]
    simp only [inv_delta_mem_iff hP, decide_not]
  have hi : decide (InvolutionLattice.inv (InvolutionLattice.inv x) ∈ P) = decide (x ∈ P) := by
    rw [InvolutionLattice.inv_inv]
  rw [hd, hn, hi]
  exact evalOfBools_inv _ _ _ _ (validQuad_of_isPrimeFilter hP x)

private theorem primeFilterEval_map_cons {P : Set L} [DecidablePred (· ∈ P)]
    (hP : IsPrimeFilter P) (x : L) :
    primeFilterEval P (cons x) = PerfectParadefiniteAlgebra.cons (primeFilterEval P x) := by
  rw [primeFilterEval_eq_evalOfBools, primeFilterEval_eq_evalOfBools]
  have hcmem : cons x ∈ P ↔ delta x ∈ P ∨ nablaOfCons x ∉ P := by
    rw [cons_eq_delta_sup_pcompl, pcompl_eq_inv_nabla, hP.sup_mem_iff,
      inv_nablaOfCons_mem_iff hP x]
  have hc : decide (cons x ∈ P) = (decide (delta x ∈ P) || !decide (nablaOfCons x ∈ P)) := by
    simp only [hcmem, decide_or_eq, decide_not]
  have hic : decide (InvolutionLattice.inv (cons x) ∈ P) =
      !(decide (delta x ∈ P) || !decide (nablaOfCons x ∈ P)) := by
    have hiff : InvolutionLattice.inv (cons x) ∈ P ↔ cons x ∉ P := by
      rw [← delta_cons x]
      exact inv_delta_mem_iff hP (cons x)
    simp only [hiff, decide_not, hc]
  rw [delta_cons, nablaOfCons_cons, hc, hic]
  exact evalOfBools_cons _ _ _ _ (validQuad_of_isPrimeFilter hP x)

/-- The canonical homomorphism `L → ParadefiniteSix` associated to a prime filter `P` of a
perfect paradefinite algebra `L` (Cignoli–Gomes representation). -/
noncomputable def primeFilterHom (P : Set L) (hP : IsPrimeFilter P) :
    PerfectParadefiniteHom L ParadefiniteSix where
  toFun := @primeFilterEval L _ P (Classical.decPred _)
  map_sup' := @primeFilterEval_map_sup L _ P (Classical.decPred _) hP
  map_inf' := @primeFilterEval_map_inf L _ P (Classical.decPred _) hP
  map_top' := by
    dsimp only [primeFilterEval]
    split_ifs <;> simp_all [hP.top_mem]
  map_bot' := by
    dsimp only [primeFilterEval]
    split_ifs <;> simp_all [hP.bot_notMem]
  map_inv' := @primeFilterEval_map_inv L _ P (Classical.decPred _) hP
  map_cons' := @primeFilterEval_map_cons L _ P (Classical.decPred _) hP

/-- Explicit evaluation formula for `PerfectParadefiniteAlgebra.primeFilterHom`. -/
theorem primeFilterHom_apply (P : Set L) [DecidablePred (· ∈ P)] (hP : IsPrimeFilter P) (x : L) :
    primeFilterHom P hP x =
      if delta x ∈ P then .et
      else if nablaOfCons x ∉ P then .ef
      else if x ∈ P then (if InvolutionLattice.inv x ∈ P then .b else .t)
      else (if InvolutionLattice.inv x ∈ P then .f else .n) := by
  have h1 : primeFilterHom P hP x = @primeFilterEval L _ P (Classical.decPred _) x := rfl
  rw [h1]
  dsimp only [primeFilterEval]
  split_ifs <;> rfl

/-- `primeFilterHom P hP x ∈ ParadefiniteSix.upsetB` if and only if `x ∈ P`. -/
theorem primeFilterHom_mem_upsetB_iff {P : Set L} (hP : IsPrimeFilter P) (x : L) :
    primeFilterHom P hP x ∈ ParadefiniteSix.upsetB ↔ x ∈ P := by
  classical
  change primeFilterEval P x ∈ ParadefiniteSix.upsetB ↔ x ∈ P
  rw [ParadefiniteSix.mem_upsetB_iff_le, primeFilterEval_eq_evalOfBools,
    evalOfBools_b_le_iff _ _ _ _ (validQuad_of_isPrimeFilter hP x), decide_eq_true_eq]

/-- `primeFilterHom P hP x = .et` if and only if `delta x ∈ P`. -/
theorem primeFilterHom_eq_et_iff {P : Set L} (hP : IsPrimeFilter P) (x : L) :
    primeFilterHom P hP x = .et ↔ delta x ∈ P := by
  classical
  change primeFilterEval P x = .et ↔ delta x ∈ P
  rw [primeFilterEval_eq_evalOfBools,
    evalOfBools_eq_et_iff _ _ _ _ (validQuad_of_isPrimeFilter hP x), decide_eq_true_eq]

/-- Order separation by homomorphisms into `ParadefiniteSix`. -/
theorem le_iff_forall_hom_six (a b : L) :
    a ≤ b ↔ ∀ h : PerfectParadefiniteHom L ParadefiniteSix, h a ≤ h b := by
  constructor
  · intro hab h
    exact OrderHomClass.mono h hab
  · intro hforall
    by_contra hnot
    obtain ⟨P, hP, haP, hbP⟩ := exists_isPrimeFilter_separating hnot
    have hle := hforall (primeFilterHom P hP)
    have hba : ParadefiniteSix.b ≤ primeFilterHom P hP a :=
      (ParadefiniteSix.mem_upsetB_iff_le _).mp ((primeFilterHom_mem_upsetB_iff hP a).mpr haP)
    have hbb : primeFilterHom P hP b ∈ ParadefiniteSix.upsetB :=
      (ParadefiniteSix.mem_upsetB_iff_le _).mpr (hba.trans hle)
    exact hbP ((primeFilterHom_mem_upsetB_iff hP b).mp hbb)

/-- Equality separation (subdirect representation) by homomorphisms into `ParadefiniteSix`. -/
theorem eq_iff_forall_hom_six (a b : L) :
    a = b ↔ ∀ h : PerfectParadefiniteHom L ParadefiniteSix, h a = h b := by
  constructor
  · intro hab h
    rw [hab]
  · intro hforall
    exact le_antisymm
      ((le_iff_forall_hom_six a b).mpr fun h ↦ (hforall h).le)
      ((le_iff_forall_hom_six b a).mpr fun h ↦ (hforall h).symm.le)

/-- Top-element characterization by homomorphisms into `ParadefiniteThree`. -/
theorem eq_top_iff_forall_hom_three (a : L) :
    a = ⊤ ↔ ∀ h : PerfectParadefiniteHom L ParadefiniteThree, h a = .et := by
  constructor
  · intro ha h
    rw [ha, map_top, ParadefiniteThree.top_eq]
  · intro hforall
    by_contra hne
    have hnd : ¬ (⊤ : L) ≤ delta a := by
      intro hle
      exact hne ((delta_eq_top_iff a).mp (top_le_iff.mp hle))
    obtain ⟨P, hP, _, hdaP⟩ := exists_isPrimeFilter_separating hnd
    have h3 : (ParadefiniteSix.toThree.comp (primeFilterHom P hP)) a = .et :=
      hforall (ParadefiniteSix.toThree.comp (primeFilterHom P hP))
    rw [PerfectParadefiniteHom.comp_apply, ParadefiniteSix.toThree_eq_et_iff,
      primeFilterHom_eq_et_iff hP] at h3
    exact hdaP h3

end

/-- Existence of a homomorphism into a power of `ParadefiniteThree` whose top-fiber is `{⊤}`. -/
theorem exists_hom_pi_three_eq_top_iff (L : Type u) [PerfectParadefiniteAlgebra L] :
    ∃ (I : Type u) (f : PerfectParadefiniteHom L (I → ParadefiniteThree)),
      ∀ x : L, f x = (fun _ ↦ .et) ↔ x = ⊤ := by
  refine ⟨{P : Set L // IsPrimeFilter P},
    PerfectParadefiniteHom.pi fun P ↦ ParadefiniteSix.toThree.comp (primeFilterHom P.1 P.2),
    fun x ↦ ?_⟩
  constructor
  · intro hfx
    rw [eq_top_iff_forall_hom_three]
    have hdx : ∀ P : Set L, IsPrimeFilter P → delta x ∈ P := by
      intro P hP
      have hval := congrFun hfx ⟨P, hP⟩
      simp only [PerfectParadefiniteHom.pi_apply, PerfectParadefiniteHom.comp_apply,
        ParadefiniteSix.toThree_eq_et_iff, primeFilterHom_eq_et_iff hP] at hval
      exact hval
    have htop : x = ⊤ := by
      by_contra hne
      have hnd : ¬ (⊤ : L) ≤ delta x := by
        intro hle
        exact hne ((delta_eq_top_iff x).mp (top_le_iff.mp hle))
      obtain ⟨P, hP, _, hdaP⟩ := exists_isPrimeFilter_separating hnd
      exact hdaP (hdx P hP)
    intro h
    rw [htop, map_top, ParadefiniteThree.top_eq]
  · intro hx
    funext P
    rw [hx, PerfectParadefiniteHom.pi_apply, map_top, ParadefiniteThree.top_eq]

end PerfectParadefiniteAlgebra

end Order
