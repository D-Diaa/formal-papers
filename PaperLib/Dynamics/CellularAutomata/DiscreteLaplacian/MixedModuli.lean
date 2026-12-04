module

public import PaperLib.Dynamics.CellularAutomata.DiscreteLaplacian.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

/-!
# Mixed-Modulus Discrete Laplacian Dynamics and Modular Projections

This module formalizes mixed-modulus integer discrete Laplacian evolutions
`F_{M, k}(u)(x) = (L_M u)(x) mod k` on finitely supported configurations `G →₀ ℤ`, trajectories
along arbitrary modulus schedules `ks : List ℤ`, discrete light-cone support propagation bounds,
the prime-modulus homomorphism bridge `PaperLib.Dynamics.toZModConfig` relating constant-modulus
integer trajectories to `ZMod p`-linear `PaperLib.Dynamics.laplacianOp` trajectories, and explicit
witnesses of order dependence `F_{M, 2} ∘ F_{M, 3} ≠ F_{M, 3} ∘ F_{M, 2}` on `ℤ × ℤ` for both
`PaperLib.Dynamics.mooreMask` and `PaperLib.Dynamics.diagonalMask`.

## Main definitions

* `PaperLib.Dynamics.modStep`, `PaperLib.Dynamics.modTrajectory`: one-step modular reduction
  `u ↦ (L_M u) mod k` and multi-step trajectory along a schedule `ks : List ℤ`.
* `PaperLib.Dynamics.toZModConfig`: coefficientwise projection from `G →₀ ℤ` to `G →₀ ZMod p`.

## Main results

* `PaperLib.Dynamics.support_modStep_subset`, `PaperLib.Dynamics.support_modTrajectory_subset`,
  `PaperLib.Dynamics.support_modTrajectory_rect_subset`: finite propagation bounds along arbitrary
  schedules.
* `PaperLib.Dynamics.toZModConfig_modStep`,
  `PaperLib.Dynamics.toZModConfig_modTrajectory_replicate`,
  `PaperLib.Dynamics.modTrajectory_replicate_apply_eq_val`: prime-modulus homomorphism bridge to
  `ZMod p` linear dynamics.
* `PaperLib.Dynamics.modStep_two_three_ne_three_two_moore`,
  `PaperLib.Dynamics.modStep_two_three_ne_three_two_diagonal`: order-dependence witnesses for
  `mooreMask` and `diagonalMask`.

## References

* O. Martin, A. M. Odlyzko, and S. Wolfram, *Algebraic properties of cellular automata*,
  Comm. Math. Phys. **93** (1984), no. 2, 219–258, `doi:10.1007/bf01223745`.
* G. A. Hedlund, *Endomorphisms and automorphisms of the shift dynamical system*,
  Math. Systems Theory **3** (1969), 320–375, `doi:10.1007/bf01691062`.
* T. Ceccherini-Silberstein and M. Coornaert, *Cellular Automata and Groups*, Springer Monographs
  in Mathematics, Springer, 2010, `doi:10.1007/978-3-642-14034-1`.
-/

public section

namespace PaperLib.Dynamics

open Pointwise

/-! ### One-step modular operator and scheduled trajectories -/

section MixedEvolution

variable {G : Type*} [AddCommGroup G]

/-- One-step mixed-modulus discrete Laplacian update `u ↦ (L_M u) mod k` on `G →₀ ℤ`. -/
noncomputable def modStep (M : Finset G) (k : ℤ) (u : G →₀ ℤ) : G →₀ ℤ :=
  (laplacianOp (R := ℤ) M u).mapRange (· % k) (Int.zero_emod k)

/-- Definitional expansion of `modStep`. -/
theorem modStep_def (M : Finset G) (k : ℤ) (u : G →₀ ℤ) :
    modStep M k u = (laplacianOp (R := ℤ) M u).mapRange (· % k) (Int.zero_emod k) := by rfl

/-- Pointwise evaluation of `modStep`. -/
@[simp, grind =]
theorem modStep_apply (M : Finset G) (k : ℤ) (u : G →₀ ℤ) (x : G) :
    modStep M k u x = (laplacianOp (R := ℤ) M u x) % k :=
  Finsupp.mapRange_apply

/-- Support propagation for a single mixed-modulus step `modStep M k u`. -/
theorem support_modStep_subset [DecidableEq G] (M : Finset G) (k : ℤ) (u : G →₀ ℤ) :
    (modStep M k u).support ⊆ u.support + insert 0 M :=
  Finsupp.support_mapRange.trans (support_laplacianOp_subset M u)

/-- Mixed-modulus trajectory along a finite schedule of moduli `ks : List ℤ`. -/
noncomputable def modTrajectory (M : Finset G) (ks : List ℤ) (u₀ : G →₀ ℤ) : G →₀ ℤ :=
  ks.foldl (fun u k ↦ modStep M k u) u₀

/-- Definitional expansion of `modTrajectory`. -/
theorem modTrajectory_def (M : Finset G) (ks : List ℤ) (u₀ : G →₀ ℤ) :
    modTrajectory M ks u₀ = ks.foldl (fun u k ↦ modStep M k u) u₀ := by rfl

/-- Empty schedule leaves the initial configuration unchanged. -/
@[simp]
theorem modTrajectory_nil (M : Finset G) (u₀ : G →₀ ℤ) :
    modTrajectory M [] u₀ = u₀ := by rfl

/-- Prepending a modulus step to a schedule. -/
@[simp]
theorem modTrajectory_cons (M : Finset G) (k : ℤ) (ks : List ℤ) (u₀ : G →₀ ℤ) :
    modTrajectory M (k :: ks) u₀ = modTrajectory M ks (modStep M k u₀) := by rfl

/-- Concatenating two modulus schedules composes the corresponding trajectories. -/
@[simp]
theorem modTrajectory_append (M : Finset G) (ks₁ ks₂ : List ℤ) (u₀ : G →₀ ℤ) :
    modTrajectory M (ks₁ ++ ks₂) u₀ = modTrajectory M ks₂ (modTrajectory M ks₁ u₀) :=
  List.foldl_append

/-- Constant-modulus trajectory step recurrence. -/
theorem modTrajectory_replicate_succ (M : Finset G) (n : ℕ) (k : ℤ) (u₀ : G →₀ ℤ) :
    modTrajectory M (List.replicate (n + 1) k) u₀ =
      modStep M k (modTrajectory M (List.replicate n k) u₀) := by
  rw [modTrajectory_def, List.replicate_succ', List.foldl_concat]
  rfl

/-- Discrete light-cone support bound along an arbitrary schedule `ks : List ℤ`. -/
theorem support_modTrajectory_subset [DecidableEq G] (M : Finset G) (ks : List ℤ)
    (u₀ : G →₀ ℤ) :
    (modTrajectory M ks u₀).support ⊆ u₀.support + minkowskiPow (insert 0 M) ks.length := by
  induction ks generalizing u₀ with
  | nil =>
    simp only [modTrajectory_nil, List.length_nil, minkowskiPow_zero]
    intro x hx
    exact Finset.mem_add.mpr ⟨x, hx, 0, Finset.mem_singleton_self 0, add_zero x⟩
  | cons k ks ih =>
    rw [modTrajectory_cons, List.length_cons, minkowskiPow_succ]
    refine (ih (modStep M k u₀)).trans ?_
    have hstep : (modStep M k u₀).support + minkowskiPow (insert 0 M) ks.length ⊆
        (u₀.support + insert 0 M) + minkowskiPow (insert 0 M) ks.length :=
      Finset.add_subset_add_right (support_modStep_subset M k u₀)
    simpa [add_assoc, add_comm, add_left_comm] using hstep

/-- Rectangular support bound on `ℤ × ℤ` along any modulus schedule `ks : List ℤ` when
`M ⊆ mooreMask`. -/
theorem support_modTrajectory_rect_subset {M : Finset (ℤ × ℤ)} (hM : M ⊆ mooreMask)
    (ks : List ℤ) (u₀ : ℤ × ℤ →₀ ℤ) {x₀ x₁ y₀ y₁ : ℤ}
    (hu₀ : ∀ p ∈ u₀.support, x₀ ≤ p.1 ∧ p.1 ≤ x₁ ∧ y₀ ≤ p.2 ∧ p.2 ≤ y₁) :
    ∀ p ∈ (modTrajectory M ks u₀).support,
      x₀ - ks.length ≤ p.1 ∧ p.1 ≤ x₁ + ks.length ∧
        y₀ - ks.length ≤ p.2 ∧ p.2 ≤ y₁ + ks.length := by
  have hD : ∀ d ∈ insert (0 : ℤ × ℤ) M, -1 ≤ d.1 ∧ d.1 ≤ 1 ∧ -1 ≤ d.2 ∧ d.2 ≤ 1 := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hdM
    · decide
    · have := (mem_mooreMask_iff d).mp (hM hdM)
      exact ⟨this.1.1, this.1.2, this.2.1.1, this.2.1.2⟩
  have hpow : ∀ n : ℕ, ∀ d ∈ minkowskiPow (insert (0 : ℤ × ℤ) M) n,
      -(n : ℤ) ≤ d.1 ∧ d.1 ≤ n ∧ -(n : ℤ) ≤ d.2 ∧ d.2 ≤ n := by
    intro n
    induction n with
    | zero =>
      intro d hd
      rw [minkowskiPow_zero, Finset.mem_singleton] at hd
      subst hd
      simp
    | succ n ih =>
      intro d hd
      rw [minkowskiPow_succ, Finset.mem_add] at hd
      rcases hd with ⟨a, ha, b, hb, rfl⟩
      obtain ⟨ha1, ha2, ha3, ha4⟩ := ih a ha
      obtain ⟨hb1, hb2, hb3, hb4⟩ := hD b hb
      simp only [Prod.fst_add, Prod.snd_add, Nat.cast_add, Nat.cast_one]
      omega
  intro p hp
  have hp' := Finset.mem_add.mp (support_modTrajectory_subset M ks u₀ hp)
  rcases hp' with ⟨a, ha, d, hd, rfl⟩
  obtain ⟨ha1, ha2, ha3, ha4⟩ := hu₀ a ha
  obtain ⟨hd1, hd2, hd3, hd4⟩ := hpow ks.length d hd
  simp only [Prod.fst_add, Prod.snd_add]
  omega

end MixedEvolution

/-! ### Prime-modulus homomorphism bridge -/

section PrimeBridge

/-- Coefficientwise modular reduction `G →₀ ℤ` to `G →₀ ZMod p`. -/
noncomputable def toZModConfig {G : Type*} (p : ℕ) (u : G →₀ ℤ) : G →₀ ZMod p :=
  u.mapRange (Int.cast : ℤ → ZMod p) Int.cast_zero

/-- Definitional expansion of `toZModConfig`. -/
theorem toZModConfig_def {G : Type*} (p : ℕ) (u : G →₀ ℤ) :
    toZModConfig p u = u.mapRange (Int.cast : ℤ → ZMod p) Int.cast_zero := by rfl

/-- Pointwise evaluation of `toZModConfig`. -/
@[simp, grind =]
theorem toZModConfig_apply {G : Type*} (p : ℕ) (u : G →₀ ℤ) (x : G) :
    toZModConfig p u x = (u x : ZMod p) :=
  Finsupp.mapRange_apply

variable {G : Type*} [AddCommGroup G]

/-- Reducing `modStep M p u` modulo `p` equals applying `laplacianOp (R := ZMod p) M` to
`toZModConfig p u`. -/
@[simp]
theorem toZModConfig_modStep (p : ℕ) (M : Finset G) (u : G →₀ ℤ) :
    toZModConfig p (modStep M (p : ℤ) u) = laplacianOp (R := ZMod p) M (toZModConfig p u) := by
  ext x
  rw [toZModConfig_apply, modStep_apply, ZMod.intCast_mod]
  simp [laplacianOp_apply]

/-- Iterating `modStep M p` for `t` steps projects via `toZModConfig p` to
`(laplacianOp (R := ZMod p) M ^ t) (toZModConfig p u₀)`. -/
theorem toZModConfig_modTrajectory_replicate (p : ℕ) (M : Finset G) (t : ℕ) (u₀ : G →₀ ℤ) :
    toZModConfig p (modTrajectory M (List.replicate t (p : ℤ)) u₀) =
      (laplacianOp (R := ZMod p) M ^ t) (toZModConfig p u₀) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [modTrajectory_replicate_succ, toZModConfig_modStep, ih, pow_succ', mul_apply_eq_comp]

/-- For a prime `p`, every entry of `modTrajectory M (List.replicate t p) u₀` equals the canonical
`.val` representative in `{0, ..., p - 1}` of `(laplacianOp M ^ t) (toZModConfig p u₀)` whenever
`1 ≤ t` or `0 ≤ u₀ x ∧ u₀ x < p`. -/
theorem modTrajectory_replicate_apply_eq_val {p : ℕ} [Fact p.Prime] (M : Finset G)
    {t : ℕ} (u₀ : G →₀ ℤ) (x : G) (ht : 1 ≤ t ∨ (0 ≤ u₀ x ∧ u₀ x < p)) :
    modTrajectory M (List.replicate t (p : ℤ)) u₀ x =
      (((laplacianOp (R := ZMod p) M ^ t) (toZModConfig p u₀) x).val : ℤ) := by
  have hp : p.Prime := Fact.out
  cases t with
  | zero =>
    obtain ⟨hx0, hxp⟩ := ht.resolve_left (by omega)
    simp only [List.replicate_zero, modTrajectory_nil, pow_zero, one_apply_eq_self,
      toZModConfig_apply]
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hx0
    have hnp : n < p := Int.ofNat_lt.mp (hn ▸ hxp)
    rw [hn, Int.cast_natCast, ZMod.val_cast_of_lt hnp]
  | succ k =>
    have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
    have hp_pos : (0 : ℤ) < p := Int.natCast_pos.mpr hp.pos
    have hproj := congr_arg (fun f : G →₀ ZMod p ↦ ((f x).val : ℤ))
      (toZModConfig_modTrajectory_replicate p M (k + 1) u₀)
    rw [toZModConfig_apply, modTrajectory_replicate_succ, modStep_apply] at hproj
    set z : ℤ :=
      laplacianOp (R := ℤ) M (modTrajectory M (List.replicate k (p : ℤ)) u₀) x % (p : ℤ)
    have hz_nonneg : 0 ≤ z := Int.emod_nonneg _ hp0
    have hz_lt : z < p := Int.emod_lt_of_pos _ hp_pos
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hz_nonneg
    have hnp : n < p := Int.ofNat_lt.mp (hn ▸ hz_lt)
    have hz_eq : ((z : ZMod p).val : ℤ) = z := by
      rw [hn, Int.cast_natCast, ZMod.val_cast_of_lt hnp]
    rw [modTrajectory_replicate_succ, modStep_apply]
    exact hz_eq.symm.trans hproj

end PrimeBridge

/-! ### Order dependence witnesses on `ℤ × ℤ` -/

section OrderDependence

private lemma laplacianOp_mooreMask_apply (u : ℤ × ℤ →₀ ℤ) (x : ℤ × ℤ) :
    laplacianOp (R := ℤ) mooreMask u x =
      u (x - (1, 0)) + u (x - (-1, 0)) + u (x - (0, 1)) + u (x - (0, -1)) +
        u (x - (1, 1)) + u (x - (1, -1)) + u (x - (-1, 1)) + u (x - (-1, -1)) - 8 * u x := by
  have hmoore : mooreMask =
      {(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1)} := by
    rw [mooreMask_def]
    decide
  rw [laplacianOp_apply, card_mooreMask, hmoore,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private lemma laplacianOp_diagonalMask_apply (u : ℤ × ℤ →₀ ℤ) (x : ℤ × ℤ) :
    laplacianOp (R := ℤ) diagonalMask u x =
      u (x - (1, 1)) + u (x - (1, -1)) + u (x - (-1, 1)) + u (x - (-1, -1)) - 4 * u x := by
  rw [laplacianOp_apply, card_diagonalMask, diagonalMask_def,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  ring

/-- For the eight-neighbor Moore mask on `ℤ × ℤ`, `modStep mooreMask 2` and
`modStep mooreMask 3` do not commute. -/
theorem modStep_two_three_ne_three_two_moore :
    modStep mooreMask 2 ∘ modStep mooreMask 3 ≠ modStep mooreMask 3 ∘ modStep mooreMask 2 := by
  intro hcomm
  let u₀ : ℤ × ℤ →₀ ℤ := Finsupp.single (0, 0) 1
  have hu₀ : ∀ a b : ℤ, u₀ (a, b) = if a = 0 ∧ b = 0 then 1 else 0 := fun a b ↦ by
    simp [u₀, Finsupp.single_apply, eq_comm]
  let u₃ := modStep mooreMask 3 u₀
  have hu₃ : ∀ a b : ℤ, u₃ (a, b) =
      (u₀ (a - 1, b) + u₀ (a + 1, b) + u₀ (a, b - 1) + u₀ (a, b + 1) +
        u₀ (a - 1, b - 1) + u₀ (a - 1, b + 1) + u₀ (a + 1, b - 1) + u₀ (a + 1, b + 1) -
        8 * u₀ (a, b)) % 3 := fun a b ↦ by
    rw [modStep_apply, laplacianOp_mooreMask_apply]
    simp only [Prod.mk_sub_mk, sub_neg_eq_add, sub_zero]
  have hlhs : (modStep mooreMask 2 ∘ modStep mooreMask 3) u₀ (0, 0) = 0 := by
    change modStep mooreMask 2 u₃ (0, 0) = 0
    rw [modStep_apply, laplacianOp_mooreMask_apply]
    simp only [Prod.mk_sub_mk, sub_neg_eq_add, sub_zero, hu₃, hu₀]
    norm_num
  let u₂ := modStep mooreMask 2 u₀
  have hu₂ : ∀ a b : ℤ, u₂ (a, b) =
      (u₀ (a - 1, b) + u₀ (a + 1, b) + u₀ (a, b - 1) + u₀ (a, b + 1) +
        u₀ (a - 1, b - 1) + u₀ (a - 1, b + 1) + u₀ (a + 1, b - 1) + u₀ (a + 1, b + 1) -
        8 * u₀ (a, b)) % 2 := fun a b ↦ by
    rw [modStep_apply, laplacianOp_mooreMask_apply]
    simp only [Prod.mk_sub_mk, sub_neg_eq_add, sub_zero]
  have hrhs : (modStep mooreMask 3 ∘ modStep mooreMask 2) u₀ (0, 0) = 2 := by
    change modStep mooreMask 3 u₂ (0, 0) = 2
    rw [modStep_apply, laplacianOp_mooreMask_apply]
    simp only [Prod.mk_sub_mk, sub_neg_eq_add, sub_zero, hu₂, hu₀]
    norm_num
  have hval := congr_arg (fun f : (ℤ × ℤ →₀ ℤ) → (ℤ × ℤ →₀ ℤ) ↦ f u₀ (0, 0)) hcomm
  exact absurd (hlhs.symm.trans (hval.trans hrhs)) (by norm_num)

/-- For the four-neighbor diagonal mask on `ℤ × ℤ`, `modStep diagonalMask 2` and
`modStep diagonalMask 3` do not commute. -/
theorem modStep_two_three_ne_three_two_diagonal :
    modStep diagonalMask 2 ∘ modStep diagonalMask 3 ≠
      modStep diagonalMask 3 ∘ modStep diagonalMask 2 := by
  intro hcomm
  let w₀ : ℤ × ℤ →₀ ℤ := Finsupp.single (0, 0) 1
  have hw₀ : ∀ a b : ℤ, w₀ (a, b) = if a = 0 ∧ b = 0 then 1 else 0 := fun a b ↦ by
    simp [w₀, Finsupp.single_apply, eq_comm]
  let w₃ := modStep diagonalMask 3 w₀
  have hw₃ : ∀ a b : ℤ, w₃ (a, b) =
      (w₀ (a - 1, b - 1) + w₀ (a - 1, b + 1) + w₀ (a + 1, b - 1) + w₀ (a + 1, b + 1) -
        4 * w₀ (a, b)) % 3 := fun a b ↦ by
    rw [modStep_apply, laplacianOp_diagonalMask_apply]
    simp only [Prod.mk_sub_mk, sub_neg_eq_add]
  have hlhs : (modStep diagonalMask 2 ∘ modStep diagonalMask 3) w₀ (0, 0) = 0 := by
    change modStep diagonalMask 2 w₃ (0, 0) = 0
    rw [modStep_apply, laplacianOp_diagonalMask_apply]
    simp only [Prod.mk_sub_mk, sub_neg_eq_add, hw₃, hw₀]
    norm_num
  let w₂ := modStep diagonalMask 2 w₀
  have hw₂ : ∀ a b : ℤ, w₂ (a, b) =
      (w₀ (a - 1, b - 1) + w₀ (a - 1, b + 1) + w₀ (a + 1, b - 1) + w₀ (a + 1, b + 1) -
        4 * w₀ (a, b)) % 2 := fun a b ↦ by
    rw [modStep_apply, laplacianOp_diagonalMask_apply]
    simp only [Prod.mk_sub_mk, sub_neg_eq_add]
  have hrhs : (modStep diagonalMask 3 ∘ modStep diagonalMask 2) w₀ (0, 0) = 1 := by
    change modStep diagonalMask 3 w₂ (0, 0) = 1
    rw [modStep_apply, laplacianOp_diagonalMask_apply]
    simp only [Prod.mk_sub_mk, sub_neg_eq_add, hw₂, hw₀]
    norm_num
  have hval := congr_arg (fun f : (ℤ × ℤ →₀ ℤ) → (ℤ × ℤ →₀ ℤ) ↦ f w₀ (0, 0)) hcomm
  exact absurd (hlhs.symm.trans (hval.trans hrhs)) (by norm_num)

end OrderDependence

end PaperLib.Dynamics
