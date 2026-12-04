module

public import PaperLib.Computability.AutomaticSequence.Decimation
public import PaperLib.Computability.RegularSequence.Basic
public import Mathlib.RingTheory.Noetherian.Defs

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Data.Nat.Multiplicity
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Closure Properties, Shifts, Finite Modifications, and Dyadic Recurrences

This module develops structural closure properties of `(R, k)`-regular sequences over
left-Noetherian rings on top of `PaperLib.Computability.RegularSequence.Basic`:

- `PaperLib.Computability.isKRegular_iff_exists_submodule_fg`: over a left-Noetherian ring `R`
  and any `k : ℕ`, a sequence `s : ℕ → M` is `(R, k)`-regular iff it lies in a finitely generated
  `R`-submodule of `ℕ → M` closed under all decimations `b ↦ (n ↦ b (k * n + d))` (`d < k`).
- `PaperLib.Computability.regularSubmodule`, `PaperLib.Computability.mem_regularSubmodule`,
  `PaperLib.Computability.IsKRegular.add_of_isNoetherianRing`,
  `PaperLib.Computability.IsKRegular.sub_of_isNoetherianRing`,
  `PaperLib.Computability.IsKRegular.finset_sum_of_isNoetherianRing`: module closure of
  `(R, k)`-regular sequences over left-Noetherian rings and the commutative-ring submodule
  of regular sequences into an arbitrary module.
- `PaperLib.Computability.IsKRegular.comp_add_one_of_isNoetherianRing`,
  `PaperLib.Computability.IsKRegular.comp_add_of_isNoetherianRing`,
  `PaperLib.Computability.isKRegular_comp_add_iff`,
  `PaperLib.Computability.IsKRegular.shiftRightPad`,
  `PaperLib.Computability.isKRegular_shiftRightPad_iff`: forward and right-padded backward shift
  invariance.
- `PaperLib.Computability.isKRegular_congr_of_finite_ne`,
  `PaperLib.Computability.isKRegular_congr_of_eventually_eq`: invariance under modifying finitely
  many terms.
- `PaperLib.Computability.isKRegular_of_dyadic_recurrence`,
  `PaperLib.Computability.isKRegular_two_multiplicity`,
  `PaperLib.Computability.isKRegular_two_multiplicity_succ`: dyadic block-recurrence criterion and
  `(ℤ, 2)`-regularity of the `2`-adic valuation.

## Main definitions

- `PaperLib.Computability.regularSubmodule`

## Main results

- `PaperLib.Computability.isKRegular_iff_exists_submodule_fg`
- `PaperLib.Computability.mem_regularSubmodule`
- `PaperLib.Computability.IsKRegular.add_of_isNoetherianRing`,
  `PaperLib.Computability.IsKRegular.sub_of_isNoetherianRing`,
  `PaperLib.Computability.IsKRegular.finset_sum_of_isNoetherianRing`
- `PaperLib.Computability.IsKRegular.comp_add_one_of_isNoetherianRing`,
  `PaperLib.Computability.IsKRegular.comp_add_of_isNoetherianRing`,
  `PaperLib.Computability.isKRegular_comp_add_iff`,
  `PaperLib.Computability.IsKRegular.shiftRightPad`,
  `PaperLib.Computability.isKRegular_shiftRightPad_iff`
- `PaperLib.Computability.isKRegular_congr_of_finite_ne`,
  `PaperLib.Computability.isKRegular_congr_of_eventually_eq`
- `PaperLib.Computability.isKRegular_of_dyadic_recurrence`,
  `PaperLib.Computability.isKRegular_two_multiplicity`,
  `PaperLib.Computability.isKRegular_two_multiplicity_succ`

## References

- J.-P. Allouche and J. Shallit, *The ring of $k$-regular sequences*, Theoretical Computer Science
  **98** (1992), 163–197, `doi:10.1016/0304-3975(92)90001-v`.
- J.-P. Allouche and J. Shallit, *The ring of $k$-regular sequences, II*, Theoretical Computer
  Science (2003), `doi:10.1016/s0304-3975(03)00090-2`.
- J.-P. Allouche and J. Shallit, *Automatic Sequences: Theory, Applications, Generalizations*,
  Cambridge University Press, Cambridge, 2003, Chapter 16, `doi:10.1017/cbo9780511546563`,
  ISBN 978-0-521-82332-6.

## Tags

k-regular sequence, Noetherian ring, shift invariance, 2-adic valuation, Allouche-Shallit
-/

public section

namespace PaperLib.Computability

open TauCeti

/-! ### Invariant finitely generated submodule characterization -/

section SubmoduleCharacterization

/-- The `R`-linear decimation operator `b ↦ (n ↦ b (k * n + d))` on `ℕ → M`. -/
private def decimateLinearMap (R : Type*) [Ring R] {M : Type*} [AddCommGroup M] [Module R M]
    (k d : ℕ) : (ℕ → M) →ₗ[R] (ℕ → M) where
  toFun b n := b (k * n + d)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]

/-- Over a left-Noetherian ring `R`, a sequence `s : ℕ → M` is `(R, k)`-regular if and only if
there exists a finitely generated `R`-submodule `N` of `ℕ → M` containing `s` that is invariant
under all decimation operators `b ↦ (n ↦ b (k * n + d))` for `d < k`. -/
theorem isKRegular_iff_exists_submodule_fg [IsNoetherianRing R] {k : ℕ} {s : ℕ → M} :
    IsKRegular R k s ↔
      ∃ N : Submodule R (ℕ → M),
        N.FG ∧ s ∈ N ∧ ∀ b ∈ N, ∀ d < k, (fun n ↦ b (k * n + d)) ∈ N :=
  isKRegular_iff_isRegularSequence.trans
    _root_.Computability.isRegularSequence_iff_exists_fg_invariant

end SubmoduleCharacterization

/-! ### Module closure operations -/

section ModuleClosure

variable {R : Type*} [Ring R] [IsNoetherianRing R] {M : Type*} [AddCommGroup M] [Module R M]
variable {k : ℕ}

/-- Pointwise sum of two `(R, k)`-regular sequences is `(R, k)`-regular over a left-Noetherian
ring `R`. -/
theorem IsKRegular.add_of_isNoetherianRing {s t : ℕ → M} (hs : IsKRegular R k s)
    (ht : IsKRegular R k t) :
    IsKRegular R k (s + t) :=
  isKRegular_iff_isRegularSequence.mpr
    ((isKRegular_iff_isRegularSequence.mp hs).add (isKRegular_iff_isRegularSequence.mp ht))

/-- Pointwise difference of two `(R, k)`-regular sequences is `(R, k)`-regular over a
left-Noetherian ring `R`. -/
theorem IsKRegular.sub_of_isNoetherianRing {s t : ℕ → M} (hs : IsKRegular R k s)
    (ht : IsKRegular R k t) :
    IsKRegular R k (s - t) :=
  isKRegular_iff_isRegularSequence.mpr
    ((isKRegular_iff_isRegularSequence.mp hs).sub (isKRegular_iff_isRegularSequence.mp ht))

/-- Finite sums of `(R, k)`-regular sequences are `(R, k)`-regular over a left-Noetherian
ring `R`. -/
theorem IsKRegular.finset_sum_of_isNoetherianRing {ι : Type*} (I : Finset ι) {f : ι → ℕ → M}
    (hf : ∀ i ∈ I, IsKRegular R k (f i)) :
    IsKRegular R k (∑ i ∈ I, f i) :=
  isKRegular_iff_isRegularSequence.mpr
    (_root_.Computability.IsRegularSequence.finset_sum I f fun i hi ↦
      isKRegular_iff_isRegularSequence.mp (hf i hi))

end ModuleClosure

section CommRingClosure

/-- The `S`-submodule of `(S, k)`-regular sequences in `ℕ → N` over any commutative ring `S`. -/
def regularSubmodule (S : Type*) [CommRing S] (k : ℕ) (N : Type*)
    [AddCommGroup N] [Module S N] : Submodule S (ℕ → N) where
  carrier := {s : ℕ → N | IsKRegular S k s}
  zero_mem' := isKRegular_zero k
  add_mem' hs ht := hs.add ht
  smul_mem' c _ hs := hs.smul c

/-- Membership characterization for `PaperLib.Computability.regularSubmodule`. -/
@[simp, grind =]
theorem mem_regularSubmodule {S : Type*} [CommRing S] {N : Type*}
    [AddCommGroup N] [Module S N] {k : ℕ} {s : ℕ → N} :
    s ∈ regularSubmodule S k N ↔ IsKRegular S k s := by
  rfl

end CommRingClosure

/-! ### Forward shifts, backward shifts, and finite modifications -/

section ShiftsAndFiniteModifications

variable {R : Type*} [Ring R] [IsNoetherianRing R] {M : Type*} [AddCommGroup M] [Module R M]
variable {k : ℕ}

/-- Shifting a `(R, k)`-regular sequence left by one step (`n ↦ s (n + 1)`) preserves
`(R, k)`-regularity over a left-Noetherian ring `R`. -/
theorem IsKRegular.comp_add_one_of_isNoetherianRing {s : ℕ → M} (hs : IsKRegular R k s) :
    IsKRegular R k (fun n ↦ s (n + 1)) :=
  isKRegular_iff_isRegularSequence.mpr (isKRegular_iff_isRegularSequence.mp hs).comp_add_one

/-- Shifting a `(R, k)`-regular sequence left by any offset `c : ℕ` (`n ↦ s (n + c)`) preserves
`(R, k)`-regularity over a left-Noetherian ring `R`. -/
theorem IsKRegular.comp_add_of_isNoetherianRing {s : ℕ → M} (hs : IsKRegular R k s) (c : ℕ) :
    IsKRegular R k (fun n ↦ s (n + c)) :=
  isKRegular_iff_isRegularSequence.mpr
    ((isKRegular_iff_isRegularSequence.mp hs).comp_add_right c)

/-- Modifying a sequence on a finite set of indices preserves `(R, k)`-regularity over a
left-Noetherian ring `R`. -/
theorem isKRegular_congr_of_finite_ne {s t : ℕ → M} (h : {n | s n ≠ t n}.Finite) :
    IsKRegular R k s ↔ IsKRegular R k t := by
  rcases eq_or_ne k 0 with rfl | hk0
  · exact ⟨fun _ ↦ isKRegular_of_le_one (by omega) t, fun _ ↦ isKRegular_of_le_one (by omega) s⟩
  · have : NeZero k := ⟨hk0⟩
    rw [isKRegular_iff_isRegularSequence, isKRegular_iff_isRegularSequence]
    exact _root_.Computability.isRegularSequence_congr_of_finite_ne h

/-- Eventually equal sequences are simultaneously `(R, k)`-regular over a left-Noetherian
ring `R`. -/
theorem isKRegular_congr_of_eventually_eq {s t : ℕ → M} (N : ℕ) (h : ∀ n ≥ N, s n = t n) :
    IsKRegular R k s ↔ IsKRegular R k t := by
  rcases eq_or_ne k 0 with rfl | hk0
  · exact ⟨fun _ ↦ isKRegular_of_le_one (by omega) t, fun _ ↦ isKRegular_of_le_one (by omega) s⟩
  · have : NeZero k := ⟨hk0⟩
    rw [isKRegular_iff_isRegularSequence, isKRegular_iff_isRegularSequence]
    exact _root_.Computability.isRegularSequence_congr_of_eventually_eq h

/-- Right-shifting an `(R, k)`-regular sequence by `c` positions with arbitrary padding `x₀`
preserves `(R, k)`-regularity over a left-Noetherian ring `R`. -/
theorem IsKRegular.shiftRightPad (c : ℕ) (x₀ : M) {s : ℕ → M} (hs : IsKRegular R k s) :
    IsKRegular R k (TauCeti.shiftRightPad c x₀ s) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · exact isKRegular_of_le_one (by omega) _
  · have : NeZero k := ⟨hk0⟩
    exact isKRegular_iff_isRegularSequence.mpr
      ((isKRegular_iff_isRegularSequence.mp hs).shiftRightPad c x₀)

/-- A sequence is `(R, k)`-regular if and only if its right-padded shift `shiftRightPad c x₀ s`
is `(R, k)`-regular over a left-Noetherian ring `R`. -/
theorem isKRegular_shiftRightPad_iff (c : ℕ) (x₀ : M) {s : ℕ → M} :
    IsKRegular R k (shiftRightPad c x₀ s) ↔ IsKRegular R k s := by
  rcases eq_or_ne k 0 with rfl | hk0
  · exact ⟨fun _ ↦ isKRegular_of_le_one (by omega) _, fun _ ↦ isKRegular_of_le_one (by omega) _⟩
  · have : NeZero k := ⟨hk0⟩
    rw [isKRegular_iff_isRegularSequence, isKRegular_iff_isRegularSequence]
    exact _root_.Computability.isRegularSequence_shiftRightPad_iff c x₀

/-- A sequence is `(R, k)`-regular if and only if its left shift `n ↦ s (n + c)` is
`(R, k)`-regular over a left-Noetherian ring `R`. -/
theorem isKRegular_comp_add_iff (c : ℕ) {s : ℕ → M} :
    IsKRegular R k (fun n ↦ s (n + c)) ↔ IsKRegular R k s := by
  rcases eq_or_ne k 0 with rfl | hk0
  · exact ⟨fun _ ↦ isKRegular_of_le_one (by omega) _, fun _ ↦ isKRegular_of_le_one (by omega) _⟩
  · have : NeZero k := ⟨hk0⟩
    rw [isKRegular_iff_isRegularSequence, isKRegular_iff_isRegularSequence]
    exact _root_.Computability.isRegularSequence_comp_add_right_iff c

end ShiftsAndFiniteModifications

/-! ### Dyadic block recurrences and `2`-adic valuation -/

section DyadicExamples

variable {R : Type*} [Ring R] [IsNoetherianRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- Eventual dyadic block-recurrence criterion: if `1 ≤ E` and every block `s (2 ^ E * n + r)`
(`r < 2 ^ E`) eventually (`n ≥ N`) coincides with an element of
`Submodule.span R (boundedKernel 2 (E - 1) s)`, then `s` is `(R, 2)`-regular. -/
theorem isKRegular_of_dyadic_recurrence {s : ℕ → M} {E N : ℕ} (hE : 1 ≤ E)
    (hrec : ∀ r < 2 ^ E, ∃ g ∈ Submodule.span R (boundedKernel 2 (E - 1) s),
      ∀ n ≥ N, s (2 ^ E * n + r) = g n) :
    IsKRegular R 2 s := by
  classical
  let W : Submodule R (ℕ → M) := Submodule.span R (boundedKernel 2 (E - 1) s)
  have hWFG : W.FG := Submodule.fg_span (finite_boundedKernel 2 (E - 1) s)
  choose g hgW hgn using fun r : Fin (2 ^ E) ↦ hrec r.1 r.2
  let dSeq : Fin (2 ^ E) → (ℕ → M) := fun r n ↦ s (2 ^ E * n + r.1) - g r n
  have hd_supp : ∀ r : Fin (2 ^ E), (dSeq r).support.Finite := fun r ↦ by
    refine (Set.finite_Iio N).subset fun n hn ↦ ?_
    by_contra hge
    exact hn (sub_eq_zero.mpr (hgn r n (Nat.le_of_not_lt hge)))
  have hd_reg : ∀ r : Fin (2 ^ E), IsKRegular R 2 (dSeq r) :=
    fun r ↦ isKRegular_of_finite_support 2 (hd_supp r)
  choose Dr hDrFG hdrDr hDrCl using fun r : Fin (2 ^ E) ↦
    isKRegular_iff_exists_submodule_fg.mp (hd_reg r)
  let D : Submodule R (ℕ → M) := ⨆ r : Fin (2 ^ E), Dr r
  have hDFG : D.FG := Submodule.fg_iSup Dr hDrFG
  let Nstar : Submodule R (ℕ → M) := W ⊔ D
  have hNstarFG : Nstar.FG := hWFG.sup hDFG
  have hs_mem : s ∈ Nstar :=
    Submodule.mem_sup_left (Submodule.subset_span (self_mem_boundedKernel 2 (E - 1) s))
  have hDcl : ∀ b ∈ D, ∀ d < 2, (fun n ↦ b (2 * n + d)) ∈ D := by
    intro b hb d hd
    have hmap : D.map (decimateLinearMap R 2 d) ≤ D := by
      simp only [D, Submodule.map_iSup]
      refine iSup_le fun r ↦ ?_
      refine le_trans ?_ (le_iSup Dr r)
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
      exact hDrCl r x hx d hd
    exact hmap (Submodule.mem_map_of_mem hb)
  have hWcl : ∀ b ∈ W, ∀ d < 2, (fun n ↦ b (2 * n + d)) ∈ Nstar := by
    intro b hb d hd
    have hmap : W.map (decimateLinearMap R 2 d) ≤ Nstar := by
      rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
      intro y hy
      rw [SetLike.mem_coe, Submodule.mem_comap]
      obtain ⟨e, he, r, hr, rfl⟩ := mem_boundedKernel.mp hy
      have heq : decimateLinearMap R 2 d (fun n ↦ s (2 ^ e * n + r)) =
          fun n ↦ s (2 ^ (e + 1) * n + (2 ^ e * d + r)) := by
        funext n
        simp only [decimateLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
        congr 1
        rw [pow_succ']
        ring
      have hr' : 2 ^ e * d + r < 2 ^ (e + 1) := by
        rw [pow_succ']
        have : d ≤ 1 := by omega
        nlinarith
      rw [heq]
      rcases lt_or_eq_of_le he with hlt | he_eq
      · refine Submodule.mem_sup_left (Submodule.subset_span (mem_boundedKernel.mpr ?_))
        exact ⟨e + 1, by omega, 2 ^ e * d + r, hr', rfl⟩
      · have he1 : e + 1 = E := by omega
        let rFin : Fin (2 ^ E) := ⟨2 ^ e * d + r, he1 ▸ hr'⟩
        have hdecomp : (fun n ↦ s (2 ^ (e + 1) * n + (2 ^ e * d + r))) =
            g rFin + dSeq rFin := by
          funext n
          simp [dSeq, rFin, he1]
        rw [hdecomp]
        exact Submodule.add_mem _
          (Submodule.mem_sup_left (hgW rFin))
          (Submodule.mem_sup_right (Submodule.mem_iSup_of_mem rFin (hdrDr rFin)))
    exact hmap (Submodule.mem_map_of_mem hb)
  refine isKRegular_iff_exists_submodule_fg.mpr ⟨Nstar, hNstarFG, hs_mem, ?_⟩
  intro b hb d hd
  obtain ⟨bw, hbw, bd, hbd, rfl⟩ := Submodule.mem_sup.mp hb
  have hsplit : (fun n ↦ (bw + bd) (2 * n + d)) =
      (fun n ↦ bw (2 * n + d)) + (fun n ↦ bd (2 * n + d)) := rfl
  rw [hsplit]
  exact Submodule.add_mem _ (hWcl bw hbw d hd) (Submodule.mem_sup_right (hDcl bd hbd d hd))

private lemma multiplicity_two_two_mul {n : ℕ} (hn : 1 ≤ n) :
    multiplicity 2 (2 * n) = multiplicity 2 n + 1 := by
  have hfin : FiniteMultiplicity 2 (2 * n) := Nat.finiteMultiplicity_iff.mpr ⟨by omega, by omega⟩
  have hfin2 : FiniteMultiplicity 2 2 := Nat.finiteMultiplicity_iff.mpr ⟨by omega, by omega⟩
  rw [multiplicity_mul Nat.prime_two.prime hfin, multiplicity_self hfin2, add_comm]

private lemma multiplicity_two_two_mul_add_one (n : ℕ) :
    multiplicity 2 (2 * n + 1) = 0 :=
  multiplicity_eq_zero_of_not_dvd (by omega)

/-- The `2`-adic valuation `n ↦ (multiplicity 2 n : ℤ)` is `(ℤ, 2)`-regular on `ℕ`. -/
theorem isKRegular_two_multiplicity :
    IsKRegular ℤ 2 (fun n : ℕ ↦ (multiplicity 2 n : ℤ)) := by
  let v : ℕ → ℤ := fun n ↦ (multiplicity 2 n : ℤ)
  refine isKRegular_of_dyadic_recurrence (E := 3) (N := 0) (by omega) fun r hr ↦ ?_
  have hv0 : v ∈ Submodule.span ℤ (boundedKernel 2 2 v) :=
    Submodule.subset_span (self_mem_boundedKernel 2 2 v)
  have hv20 : (fun n ↦ v (2 * n)) ∈ Submodule.span ℤ (boundedKernel 2 2 v) :=
    Submodule.subset_span (mem_boundedKernel.mpr ⟨1, by omega, 0, by omega, by simp [v]⟩)
  have hv42 : (fun n ↦ v (4 * n + 2)) ∈ Submodule.span ℤ (boundedKernel 2 2 v) :=
    Submodule.subset_span (mem_boundedKernel.mpr ⟨2, by omega, 2, by omega, by simp [v]⟩)
  have hv40_eq : ∀ n, v (4 * n) = 2 * v (2 * n) - v n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [v]
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      have h2n1 : 1 ≤ 2 * n := by omega
      have h4 : 4 * n = 2 * (2 * n) := by ring
      simp only [v, h4, multiplicity_two_two_mul h2n1, multiplicity_two_two_mul hn1]
      push_cast
      ring
  have hv80_eq : ∀ n, v (8 * n) = 3 * v (2 * n) - 2 * v n := by
    intro n
    have h8 : 8 * n = 4 * (2 * n) := by ring
    have h4 : 2 * (2 * n) = 4 * n := by ring
    rw [h8, hv40_eq (2 * n), h4, hv40_eq n]
    ring
  have hv42_eq : ∀ n, v (4 * n + 2) = 1 := by
    intro n
    have h42 : 4 * n + 2 = 2 * (2 * n + 1) := by ring
    simp [v, h42, multiplicity_two_two_mul (Nat.succ_pos (2 * n)),
      multiplicity_two_two_mul_add_one n]
  have hv84_eq : ∀ n, v (8 * n + 4) = 2 := by
    intro n
    have h84 : 8 * n + 4 = 2 * (2 * (2 * n + 1)) := by ring
    simp [v, h84, multiplicity_two_two_mul (by omega : 1 ≤ 2 * (2 * n + 1)),
      multiplicity_two_two_mul (Nat.succ_pos (2 * n)), multiplicity_two_two_mul_add_one n]
  have hodd : ∀ m, v (2 * m + 1) = 0 := fun m ↦ by
    simp [v, multiplicity_two_two_mul_add_one m]
  have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases hr_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨3 • (fun n ↦ v (2 * n)) - 2 • v,
      Submodule.sub_mem _ (Submodule.smul_mem _ _ hv20) (Submodule.smul_mem _ _ hv0),
      fun n _ ↦ ?_⟩
    change v (2 ^ 3 * n + 0) = (3 • (fun m ↦ v (2 * m)) - 2 • v) n
    have hidx : 2 ^ 3 * n + 0 = 8 * n := by ring
    rw [hidx, hv80_eq n]
    simp [zsmul_eq_mul]
  · refine ⟨0, Submodule.zero_mem _, fun n _ ↦ ?_⟩
    change v (2 ^ 3 * n + 1) = 0
    have hidx : 2 ^ 3 * n + 1 = 2 * (4 * n) + 1 := by ring
    rw [hidx, hodd]
  · refine ⟨fun n ↦ v (4 * n + 2), hv42, fun n _ ↦ ?_⟩
    change v (2 ^ 3 * n + 2) = v (4 * n + 2)
    have hidx : 2 ^ 3 * n + 2 = 4 * (2 * n) + 2 := by ring
    rw [hidx, hv42_eq (2 * n), hv42_eq n]
  · refine ⟨0, Submodule.zero_mem _, fun n _ ↦ ?_⟩
    change v (2 ^ 3 * n + 3) = 0
    have hidx : 2 ^ 3 * n + 3 = 2 * (4 * n + 1) + 1 := by ring
    rw [hidx, hodd]
  · refine ⟨2 • (fun n ↦ v (4 * n + 2)), Submodule.smul_mem _ _ hv42, fun n _ ↦ ?_⟩
    change v (2 ^ 3 * n + 4) = (2 • fun m ↦ v (4 * m + 2)) n
    have hidx : 2 ^ 3 * n + 4 = 8 * n + 4 := by ring
    rw [hidx, hv84_eq n]
    simp [hv42_eq n]
  · refine ⟨0, Submodule.zero_mem _, fun n _ ↦ ?_⟩
    change v (2 ^ 3 * n + 5) = 0
    have hidx : 2 ^ 3 * n + 5 = 2 * (4 * n + 2) + 1 := by ring
    rw [hidx, hodd]
  · refine ⟨fun n ↦ v (4 * n + 2), hv42, fun n _ ↦ ?_⟩
    change v (2 ^ 3 * n + 6) = v (4 * n + 2)
    have hidx : 2 ^ 3 * n + 6 = 4 * (2 * n + 1) + 2 := by ring
    rw [hidx, hv42_eq (2 * n + 1), hv42_eq n]
  · refine ⟨0, Submodule.zero_mem _, fun n _ ↦ ?_⟩
    change v (2 ^ 3 * n + 7) = 0
    have hidx : 2 ^ 3 * n + 7 = 2 * (4 * n + 3) + 1 := by ring
    rw [hidx, hodd]

/-- The `1`-shifted `2`-adic valuation `n ↦ (multiplicity 2 (n + 1) : ℤ)` is `(ℤ, 2)`-regular. -/
theorem isKRegular_two_multiplicity_succ :
    IsKRegular ℤ 2 (fun n : ℕ ↦ (multiplicity 2 (n + 1) : ℤ)) :=
  isKRegular_two_multiplicity.comp_add_one_of_isNoetherianRing

end DyadicExamples

end PaperLib.Computability
