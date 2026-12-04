module

public import PaperLib.Combinatorics.RibbonGraph.CleanMap.TubeSurgery
public import Mathlib.Data.ZMod.Defs

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cyclic Covers of Ribbon Graphs Along Closed 1-Cocycles

Defines closed `1`-cocycles (`PaperLib.RibbonGraph.IsClosedCocycle`), cocycle evaluation along
`rot`/`edgeRev` move lists (`PaperLib.RibbonGraph.applyCocycleMoves`), and finite `m`-sheeted
cyclic covers (`PaperLib.RibbonGraph.cyclicCover`) on `PaperLib.RibbonGraph`, proving preservation
of triangulations, linear scaling of vertex/edge/face counts and Euler characteristic by `m`,
exact vertex-degree preservation, a unit-loop connectivity criterion, and construction of a
canonical closed integer `1`-cocycle (`PaperLib.RibbonGraph.tubeSurgeryCocycle`) on `tubeSurgery`
whose finite cyclic covers are all connected.

## Main declarations

* `PaperLib.RibbonGraph.IsClosedCocycle`, `PaperLib.RibbonGraph.isClosedCocycle_iff`,
  `PaperLib.RibbonGraph.isClosedCocycle_iff_of_isTriangulation`,
  `PaperLib.RibbonGraph.isClosedCocycle_map`, `PaperLib.RibbonGraph.isClosedCocycle_intCast`:
  closed `1`-cocycles and functoriality.
* `PaperLib.RibbonGraph.applyCocycleMoves`: evaluation of `rot`/`edgeRev` move words with cocycle
  accumulation.
* `PaperLib.RibbonGraph.cyclicCover`, `PaperLib.RibbonGraph.facePerm_cyclicCover`,
  `PaperLib.RibbonGraph.rot_cyclicCover`, `PaperLib.RibbonGraph.edgeRev_cyclicCover`: finite
  cyclic cover construction and transition laws.
* `PaperLib.RibbonGraph.isTriangulation_cyclicCover`,
  `PaperLib.RibbonGraph.vertexCount_cyclicCover`, `PaperLib.RibbonGraph.edgeCount_cyclicCover`,
  `PaperLib.RibbonGraph.faceCount_cyclicCover`, `PaperLib.RibbonGraph.eulerChar_cyclicCover`,
  `PaperLib.RibbonGraph.vertexDegree_cyclicCover`,
  `PaperLib.RibbonGraph.isConnected_cyclicCover_of_unit_loop`,
  `PaperLib.RibbonGraph.isConnected_cyclicCover_intCast`: invariants, vertex degrees, and
  connectivity of cyclic covers.
* `PaperLib.RibbonGraph.tubeSurgeryCocycle`, `PaperLib.RibbonGraph.tubeSurgery_cocycle_connected`:
  canonical closed `1`-cocycle on `tubeSurgery` with connected `m`-sheeted cyclic covers for all
  `m ≥ 1`.
-/

public section

universe u

namespace PaperLib.RibbonGraph
open TauCeti

open RibbonGraphTriangulation

/-! ### Private permutation, orbit, and face-sum helpers -/

section Helpers

variable (M : RibbonGraph.{u})

private theorem rot_eq_edgeRev_mul_facePerm_inv : M.rot = M.edgeRev * M.facePerm⁻¹ := by
  rw [M.facePerm_def, inv_inv, ← mul_assoc, M.edgeRev_mul_self, one_mul]

private theorem rot_apply_eq (d : M.D) : M.rot d = M.edgeRev (M.facePerm⁻¹ d) := by
  rw [M.rot_eq_edgeRev_mul_facePerm_inv, Equiv.Perm.mul_apply]

private theorem faceOf_pow_facePerm (k : ℕ) (d : M.D) :
    M.faceOf ((M.facePerm ^ k) d) = M.faceOf d := (M.faceOf_eq_faceOf_iff.mpr ⟨k, rfl⟩).symm

private theorem facePerm_pow_faceDegree (d : M.D) :
    (M.facePerm ^ M.faceDegree (M.faceOf d)) d = d := by
  rw [Equiv.Perm.coe_pow, M.faceDegree_faceOf_eq_minimalPeriod]
  exact Function.iterate_minimalPeriod

private theorem sameCycle_iff_exists_nat_pow {α : Type*} [Finite α]
    (σ : Equiv.Perm α) (x y : α) : σ.SameCycle x y ↔ ∃ k : ℕ, (σ ^ k) x = y := by
  have _ := Fintype.ofFinite α; refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ⟨k, hk⟩⟩
  have hpos : 0 < orderOf σ := orderOf_pos σ
  refine ⟨(n % (orderOf σ : ℤ)).toNat, ?_⟩
  rw [← hn, ← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg n (by positivity))]
  conv_rhs => rw [← Int.emod_add_mul_ediv n (orderOf σ : ℤ), zpow_add, zpow_mul,
    zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one]

private theorem exists_pow_facePerm {a b : M.D} (h : M.faceOf a = M.faceOf b) :
    ∃ k : ℕ, (M.facePerm ^ k) a = b :=
  (sameCycle_iff_exists_nat_pow M.facePerm a b).mp (M.faceOf_eq_faceOf_iff.mp h)

private theorem exists_pow_rot {a b : M.D} (h : M.vertexOf a = M.vertexOf b) :
    ∃ k : ℕ, (M.rot ^ k) a = b :=
  (sameCycle_iff_exists_nat_pow M.rot a b).mp (M.vertexOf_eq_vertexOf_iff.mp h)

private theorem perm_sameCycle_invariant {α β : Type*} [Finite α] (σ : Equiv.Perm α)
    (f : α → β) (hstep : ∀ x, f (σ x) = f x) {x y : α} (hsc : σ.SameCycle x y) : f x = f y := by
  obtain ⟨k, rfl⟩ := (sameCycle_iff_exists_nat_pow σ x y).mp hsc; clear hsc
  induction k with | zero => rfl | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih]

private noncomputable def faceEquivOf (N : RibbonGraph.{u}) {β : Type*} (f : N.D → β)
    (hstep : ∀ d, f (N.facePerm d) = f d)
    (hinj : ∀ d₁ d₂, f d₁ = f d₂ → N.facePerm.SameCycle d₁ d₂)
    (hsurj : Function.Surjective f) : N.Face ≃ β :=
  Equiv.ofBijective (Quotient.lift f fun _ _ ↦ perm_sameCycle_invariant N.facePerm f hstep)
    ⟨fun q₁ q₂ hEq ↦ by
      obtain ⟨d₁, rfl⟩ := N.faceOf_surjective q₁; obtain ⟨d₂, rfl⟩ := N.faceOf_surjective q₂
      exact N.faceOf_eq_faceOf_iff.mpr (hinj d₁ d₂ hEq),
     fun b ↦ by obtain ⟨d, rfl⟩ := hsurj b; exact ⟨N.faceOf d, rfl⟩⟩

private noncomputable def vertexEquivOf (N : RibbonGraph.{u}) {β : Type*} (f : N.D → β)
    (hstep : ∀ d, f (N.rot d) = f d) (hinj : ∀ d₁ d₂, f d₁ = f d₂ → N.rot.SameCycle d₁ d₂)
    (hsurj : Function.Surjective f) : N.Vertex ≃ β :=
  Equiv.ofBijective (Quotient.lift f fun _ _ ↦ perm_sameCycle_invariant N.rot f hstep)
    ⟨fun q₁ q₂ hEq ↦ by
      obtain ⟨d₁, rfl⟩ := N.vertexOf_surjective q₁; obtain ⟨d₂, rfl⟩ := N.vertexOf_surjective q₂
      exact N.vertexOf_eq_vertexOf_iff.mpr (hinj d₁ d₂ hEq),
     fun b ↦ by obtain ⟨d, rfl⟩ := hsurj b; exact ⟨N.vertexOf d, rfl⟩⟩

private theorem pow_mod_of_pow_eq {α : Type*} (σ : Equiv.Perm α) {L : ℕ} {x : α}
    (hL : (σ ^ L) x = x) (k : ℕ) : (σ ^ (k % L)) x = (σ ^ k) x := by
  have hdiv (q : ℕ) : (σ ^ (L * q)) x = x := by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hL, ih]
  conv_rhs => rw [← Nat.mod_add_div k L, pow_add, Equiv.Perm.mul_apply, hdiv (k / L)]

private theorem pow_inj_lt_minimalPeriod {α : Type*} (σ : Equiv.Perm α) (x : α) {p q : ℕ}
    (hp : p < Function.minimalPeriod σ x) (hq : q < Function.minimalPeriod σ x)
    (heq : (σ ^ p) x = (σ ^ q) x) : p = q := by
  have hlt {a b : ℕ} (hab : a < b) (hb : b < Function.minimalPeriod σ x) :
      (σ ^ a) x ≠ (σ ^ b) x := fun h ↦ by
    have hfix : Function.IsPeriodicPt σ (b - a) x := by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow]
      exact (σ ^ a).injective (by rw [← Equiv.Perm.mul_apply, ← pow_add,
        show a + (b - a) = b by omega, h])
    have := hfix.minimalPeriod_le (by omega); omega
  rcases lt_trichotomy p q with h | h | h
  exacts [absurd heq (hlt h hq), h, absurd heq.symm (hlt h hp)]

private theorem faceDegree_eq_of_pow_iff {N M₁ : RibbonGraph.{u}} (x : N.D) (y : M₁.D)
    (h : ∀ k : ℕ, (N.facePerm ^ k) x = x ↔ (M₁.facePerm ^ k) y = y) :
    N.faceDegree (N.faceOf x) = M₁.faceDegree (M₁.faceOf y) := by
  rw [N.faceDegree_faceOf_eq_minimalPeriod, M₁.faceDegree_faceOf_eq_minimalPeriod,
    Function.minimalPeriod_eq_minimalPeriod_iff]
  simpa [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow] using h

private theorem minimalPeriod_eq_three_of_cycle {N : RibbonGraph.{u}} {x y z : N.D}
    (hxy : x ≠ y) (hxz : x ≠ z) (h1 : N.facePerm x = y) (h2 : N.facePerm y = z)
    (h3 : N.facePerm z = x) : N.faceDegree (N.faceOf x) = 3 := by
  rw [N.faceDegree_faceOf_eq_minimalPeriod]
  have hle := (show Function.IsPeriodicPt N.facePerm 3 x by
    simp [Function.IsPeriodicPt, Function.IsFixedPt, h1, h2, h3]).minimalPeriod_le (by omega)
  have hpos := (N.faceDegree_faceOf_eq_minimalPeriod x) ▸ N.faceDegree_pos (N.faceOf x)
  have hit := Function.iterate_minimalPeriod (f := N.facePerm) (x := x)
  by_contra hne
  have hm : Function.minimalPeriod N.facePerm x = 1 ∨
      Function.minimalPeriod N.facePerm x = 2 := by omega
  rcases hm with h | h <;> rw [h] at hit
  · exact hxy (h1.symm.trans hit).symm
  · exact hxz (by simp [h1, h2] at hit; exact hit.symm)

private theorem mem_faceTri_iff_exists {a₀ : M.D} (ha : M.faceDegree (M.faceOf a₀) = 3)
    (x : M.D) : M.faceOf x = M.faceOf a₀ ↔ ∃ i : Fin 3, x = (M.facePerm ^ i.1) a₀ := by
  refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ M.faceOf_pow_facePerm i.1 a₀⟩
  obtain ⟨k, hk⟩ := M.exists_pow_facePerm h.symm
  exact ⟨⟨k % 3, Nat.mod_lt k (by omega)⟩,
    ((pow_mod_of_pow_eq M.facePerm (ha ▸ M.facePerm_pow_faceDegree a₀) k).trans hk).symm⟩

private theorem sum_face_eq_sum_range {A : Type*} [AddCommMonoid A] (c : M.D → A) (d : M.D) :
    ∑ x ∈ Finset.univ.filter (fun x : M.D ↦ M.faceOf x = M.faceOf d), c x =
      ∑ j ∈ Finset.range (M.faceDegree (M.faceOf d)), c ((M.facePerm ^ j) d) := by
  symm; have hper := (M.faceDegree_faceOf_eq_minimalPeriod d).symm
  refine Finset.sum_nbij (fun j ↦ (M.facePerm ^ j) d)
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.faceOf_pow_facePerm j d⟩)
    (fun i hi j hj hij ↦ pow_inj_lt_minimalPeriod M.facePerm d
      (hper ▸ Finset.mem_range.mp hi) (hper ▸ Finset.mem_range.mp hj) hij)
    (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
  obtain ⟨k, hk⟩ := M.exists_pow_facePerm (Finset.mem_filter.mp hx).2.symm
  exact ⟨k % M.faceDegree (M.faceOf d),
    Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt k (M.faceDegree_pos _))),
    (pow_mod_of_pow_eq M.facePerm (M.facePerm_pow_faceDegree d) k).trans hk⟩

private theorem isConnected_of_reach (N : RibbonGraph.{u}) (d₀ : N.D)
    (hreach : ∀ d : N.D, ∃ g : N.monodromyGroup, g • d₀ = d) : N.IsConnected := by
  rw [N.isConnected_iff]; refine ⟨⟨d₀⟩, ⟨fun u v ↦ ?_⟩⟩
  obtain ⟨gu, hgu⟩ := hreach u; obtain ⟨gv, hgv⟩ := hreach v
  exact ⟨gv * gu⁻¹, by rw [mul_smul, ← hgu, inv_smul_smul, hgv]⟩

private theorem lift_pair (σ₁ σ₂ : Equiv.Perm M.D)
    (hgen : Subgroup.closure {σ₁, σ₂} = M.monodromyGroup) (P : M.D → Prop)
    (h1 : ∀ d, P d → P (σ₁ d)) (h2 : ∀ d, P d → P (σ₂ d))
    (hc : M.IsConnected) (d₀ : M.D) (hd₀ : P d₀) (d : M.D) : P d := by
  have _ := Fintype.ofFinite M.D
  have hinv : ∀ σ ∈ M.monodromyGroup, ∀ x, P x → P (σ x) := fun σ hσ ↦ by
    rw [← hgen] at hσ; induction hσ using Subgroup.closure_induction with
    | mem _ hg => rcases hg with rfl | rfl; exacts [h1, h2]
    | one => exact fun _ h ↦ h
    | mul _ _ _ _ ihf ihg => exact fun x hx ↦ ihf _ (ihg x hx)
    | inv f _ ihf =>
      intro x hx
      have hp (k : ℕ) : P ((f ^ k) x) := by
        induction k with
        | zero => exact hx
        | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact ihf _ ih
      have hord : f⁻¹ = f ^ (orderOf f - 1) := mul_right_cancel (b := f) (by
        rw [inv_mul_cancel, ← pow_succ, Nat.sub_add_cancel (orderOf_pos f), pow_orderOf_eq_one])
      rw [hord]; exact hp _
  obtain ⟨_, htr⟩ := M.isConnected_iff.mp hc
  obtain ⟨⟨σ, hσ⟩, hσd⟩ := htr.exists_smul_eq d₀ d; exact hσd ▸ hinv σ hσ d₀ hd₀

private theorem lift_monodromy (P : M.D → Prop)
    (hrot : ∀ d, P d → P (M.rot d)) (hrev : ∀ d, P d → P (M.edgeRev d)) :
    M.IsConnected → ∀ d₀, P d₀ → ∀ d, P d :=
  M.lift_pair M.rot M.edgeRev M.monodromyGroup_def.symm P hrot hrev

end Helpers

/-! ### Cyclic cover along a closed 1-cocycle (`cyclicCover`) -/

section CyclicCover

variable (M : RibbonGraph.{u})

/-- A closed `A`-valued `1`-cocycle on `M` is an antisymmetric dart map (`c (M.edgeRev d) = -c d`)
whose sum around every face of `M` is zero. -/
@[expose] def IsClosedCocycle {A : Type*} [AddCommGroup A] (c : M.D → A) : Prop :=
  (∀ d : M.D, c (M.edgeRev d) = -c d) ∧
    (∀ d : M.D, ∑ x ∈ Finset.univ.filter (fun x : M.D ↦ M.faceOf x = M.faceOf d), c x = 0)

/-- Characterization of `M.IsClosedCocycle c`. -/
@[grind =] theorem isClosedCocycle_iff {A : Type*} [AddCommGroup A] (c : M.D → A) :
    M.IsClosedCocycle c ↔ (∀ d : M.D, c (M.edgeRev d) = -c d) ∧
      (∀ d : M.D, ∑ x ∈ Finset.univ.filter (fun x : M.D ↦ M.faceOf x = M.faceOf d), c x = 0) :=
  Iff.rfl

/-- On a triangulation, `M.IsClosedCocycle c` simplifies to antisymmetry and vanishing three-term
face sums `c d + c (M.facePerm d) + c (M.facePerm (M.facePerm d)) = 0`. -/
theorem isClosedCocycle_iff_of_isTriangulation {A : Type*} [AddCommGroup A]
    (ht : M.IsTriangulation) (c : M.D → A) :
    M.IsClosedCocycle c ↔ (∀ d : M.D, c (M.edgeRev d) = -c d) ∧
      (∀ d : M.D, c d + c (M.facePerm d) + c (M.facePerm (M.facePerm d)) = 0) := by
  refine and_congr_right fun _ ↦ forall_congr' fun d ↦ ?_
  rw [M.sum_face_eq_sum_range c d, M.isTriangulation_iff.mp ht (M.faceOf d)]
  simp [Finset.sum_range_succ, pow_succ', Equiv.Perm.mul_apply, add_assoc]

/-- Pushing a closed `1`-cocycle along an additive group homomorphism preserves closedness. -/
theorem isClosedCocycle_map {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) {c : M.D → A} (hc : M.IsClosedCocycle c) : M.IsClosedCocycle (f ∘ c) :=
  ⟨fun d ↦ by simp [hc.1 d], fun d ↦ by simpa [← map_sum] using congrArg f (hc.2 d)⟩

/-- Modulo-`m` reduction of a closed integer `1`-cocycle is a closed `ZMod m` `1`-cocycle. -/
theorem isClosedCocycle_intCast (m : ℕ) {c : M.D → ℤ} (hc : M.IsClosedCocycle c) :
    M.IsClosedCocycle (fun d ↦ (c d : ZMod m)) :=
  M.isClosedCocycle_map (Int.castAddHom (ZMod m)) hc

/-- Evaluates a sequence of `rot` (`true`) and `edgeRev` (`false`) moves on `M.D × A`,
accumulating `c` along `edgeRev` transitions. -/
@[expose] def applyCocycleMoves {A : Type*} [AddMonoid A] (c : M.D → A) :
    List Bool → M.D × A → M.D × A
  | [], p => p
  | true :: ms, (d, a) => applyCocycleMoves c ms (M.rot d, a)
  | false :: ms, (d, a) => applyCocycleMoves c ms (M.edgeRev d, a + c d)

/-- Base case of `applyCocycleMoves` on the empty move list. -/
@[simp] theorem applyCocycleMoves_nil {A : Type*} [AddMonoid A] (c : M.D → A) (p : M.D × A) :
    M.applyCocycleMoves c [] p = p := rfl

/-- Step of `applyCocycleMoves` on a vertex-rotation move `true`. -/
@[simp] theorem applyCocycleMoves_cons_true {A : Type*} [AddMonoid A] (c : M.D → A)
    (ms : List Bool) (d : M.D) (a : A) :
    M.applyCocycleMoves c (true :: ms) (d, a) = M.applyCocycleMoves c ms (M.rot d, a) := rfl

/-- Step of `applyCocycleMoves` on an edge-reversal move `false`. -/
@[simp] theorem applyCocycleMoves_cons_false {A : Type*} [AddMonoid A] (c : M.D → A)
    (ms : List Bool) (d : M.D) (a : A) :
    M.applyCocycleMoves c (false :: ms) (d, a) =
      M.applyCocycleMoves c ms (M.edgeRev d, a + c d) := rfl

/-- Concatenating move lists composes `applyCocycleMoves`. -/
@[simp] theorem applyCocycleMoves_append {A : Type*} [AddMonoid A] (c : M.D → A)
    (ms₁ ms₂ : List Bool) (p : M.D × A) :
    M.applyCocycleMoves c (ms₁ ++ ms₂) p =
      M.applyCocycleMoves c ms₂ (M.applyCocycleMoves c ms₁ p) := by
  induction ms₁ generalizing p with
  | nil => rfl
  | cons b ms ih => rcases p with ⟨d, a⟩; cases b <;> simp [ih]

/-- Shifting the starting sheet accumulator by `a` shifts `applyCocycleMoves` output by `a`. -/
theorem applyCocycleMoves_add_right {A : Type*} [AddMonoid A] (c : M.D → A)
    (ms : List Bool) (d : M.D) (a b : A) :
    M.applyCocycleMoves c ms (d, a + b) =
      let r := M.applyCocycleMoves c ms (d, b); (r.1, a + r.2) := by
  induction ms generalizing d b with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | false => simpa [add_assoc] using ih (M.edgeRev d) (b + c d)
    | true => exact ih (M.rot d) b

/-- Evaluating `applyCocycleMoves` commutes with additive monoid homomorphisms. -/
theorem applyCocycleMoves_map {A B : Type*} [AddMonoid A] [AddMonoid B] (f : A →+ B)
    (c : M.D → A) (ms : List Bool) (d : M.D) (a : A) :
    M.applyCocycleMoves (f ∘ c) ms (d, f a) =
      let r := M.applyCocycleMoves c ms (d, a); (r.1, f r.2) := by
  induction ms generalizing d a with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | false => simpa [← map_add] using ih (M.edgeRev d) (a + c d)
    | true => exact ih (M.rot d) a

/-- Finite `m`-sheeted cyclic cover of `M` determined by a closed `ZMod m`-valued `1`-cocycle `c`,
with dart set `M.D × ZMod m`, `facePerm (d, r) = (M.facePerm d, r + c d)`, and
`edgeRev (d, r) = (M.edgeRev d, r + c d)`. -/
@[expose] def cyclicCover (m : ℕ) (hm : 0 < m) (c : M.D → ZMod m)
    (hc : M.IsClosedCocycle c) : RibbonGraph.{u} :=
  let fpFun : M.D × ZMod m → M.D × ZMod m | (d, r) => (M.facePerm d, r + c d)
  let fpInv : M.D × ZMod m → M.D × ZMod m | (d, r) => (M.facePerm⁻¹ d, r - c (M.facePerm⁻¹ d))
  let revFun : M.D × ZMod m → M.D × ZMod m | (d, r) => (M.edgeRev d, r + c d)
  have hleft : Function.LeftInverse fpInv fpFun := fun ⟨d, r⟩ ↦ by simp [fpFun, fpInv]
  have hright : Function.RightInverse fpInv fpFun := fun ⟨d, r⟩ ↦ by simp [fpFun, fpInv]
  have hinv : Function.Involutive revFun := fun ⟨d, r⟩ ↦ by
    simp [revFun, M.edgeRev_apply_apply, hc.1 d, add_assoc]
  have hpm : IsPerfectMatching ⟨revFun, revFun, fun x ↦ hinv x, fun x ↦ hinv x⟩ :=
    isPerfectMatching_iff.mpr ⟨hinv, fun ⟨d, r⟩ h ↦ M.edgeRev_ne d (congrArg Prod.fst h)⟩
  @ofFaceEdgeRev (M.D × ZMod m) (@instFintypeProd _ _ _ (@ZMod.fintype m ⟨hm.ne'⟩))
    inferInstance ⟨fpFun, fpInv, hleft, hright⟩
    ⟨revFun, revFun, fun x ↦ hinv x, fun x ↦ hinv x⟩ hpm

/-- Face permutation of `cyclicCover`. -/
@[simp] theorem facePerm_cyclicCover (m : ℕ) (hm : 0 < m) (c : M.D → ZMod m)
    (hc : M.IsClosedCocycle c) (d : M.D) (r : ZMod m) :
    (M.cyclicCover m hm c hc).facePerm (d, r) = (M.facePerm d, r + c d) := by
  dsimp only [cyclicCover]; rw [facePerm_ofFaceEdgeRev]; rfl

/-- Rotation of `cyclicCover`. -/
@[simp] theorem rot_cyclicCover (m : ℕ) (hm : 0 < m) (c : M.D → ZMod m)
    (hc : M.IsClosedCocycle c) (d : M.D) (r : ZMod m) :
    (M.cyclicCover m hm c hc).rot (d, r) = (M.rot d, r) := by
  dsimp only [cyclicCover]; rw [rot_ofFaceEdgeRev]
  exact Prod.ext (M.rot_apply_eq d).symm (sub_add_cancel _ _)

/-- Edge reversal of `cyclicCover`. -/
@[simp] theorem edgeRev_cyclicCover (m : ℕ) (hm : 0 < m) (c : M.D → ZMod m)
    (hc : M.IsClosedCocycle c) (d : M.D) (r : ZMod m) :
    (M.cyclicCover m hm c hc).edgeRev (d, r) = (M.edgeRev d, r + c d) := rfl

private theorem rot_pow_cyclicCover (m : ℕ) (hm : 0 < m) (c : M.D → ZMod m)
    (hc : M.IsClosedCocycle c) (k : ℕ) (d : M.D) (r : ZMod m) :
    ((M.cyclicCover m hm c hc).rot ^ k) (d, r) = ((M.rot ^ k) d, r) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ']
    change (M.cyclicCover m hm c hc).rot (((M.cyclicCover m hm c hc).rot ^ k) _) = _
    rw [ih, M.rot_cyclicCover, pow_succ']; rfl

private theorem facePerm_pow_cyclicCover (m : ℕ) (hm : 0 < m) (c : M.D → ZMod m)
    (hc : M.IsClosedCocycle c) (k : ℕ) (d : M.D) (r : ZMod m) :
    ((M.cyclicCover m hm c hc).facePerm ^ k) (d, r) =
      ((M.facePerm ^ k) d, r + ∑ j ∈ Finset.range k, c ((M.facePerm ^ j) d)) := by
  induction k with
  | zero => simp only [pow_zero, Finset.range_zero, Finset.sum_empty, add_zero]; rfl
  | succ k ih =>
    rw [pow_succ']; change (M.cyclicCover m hm c hc).facePerm
      (((M.cyclicCover m hm c hc).facePerm ^ k) (d, r)) = _
    rw [ih, M.facePerm_cyclicCover, Finset.sum_range_succ, add_assoc, pow_succ']; rfl

private theorem facePerm_pow_deg_cyclicCover (m : ℕ) (hm : 0 < m) (c : M.D → ZMod m)
    (hc : M.IsClosedCocycle c) (d : M.D) (r : ZMod m) :
    ((M.cyclicCover m hm c hc).facePerm ^ M.faceDegree (M.faceOf d)) (d, r) = (d, r) := by
  rw [M.facePerm_pow_cyclicCover, M.facePerm_pow_faceDegree, ← M.sum_face_eq_sum_range c d,
    hc.2 d, add_zero]

/-- Any cyclic cover of a triangulation along a closed cocycle is a triangulation. -/
theorem isTriangulation_cyclicCover (m : ℕ) (hm : 0 < m) (c : M.D → ZMod m)
    (hc : M.IsClosedCocycle c) (ht : M.IsTriangulation) :
    (M.cyclicCover m hm c hc).IsTriangulation := by
  let N := M.cyclicCover m hm c hc; let toC (d : M.D) (r : ZMod m) : N.D := (d, r)
  rw [N.isTriangulation_iff]; intro f; obtain ⟨⟨d, r⟩, rfl⟩ := N.faceOf_surjective f
  exact (faceDegree_eq_of_pow_iff (toC d r) d fun k ↦ by
    dsimp only [N, toC]; rw [M.facePerm_pow_cyclicCover]
    refine ⟨fun h ↦ congrArg Prod.fst h, fun hk ↦ Prod.ext hk ?_⟩
    have hmod := pow_mod_of_pow_eq (M.cyclicCover m hm c hc).facePerm
      (M.facePerm_pow_deg_cyclicCover m hm c hc d r) k
    have hk0 : k % M.faceDegree (M.faceOf d) = 0 := pow_inj_lt_minimalPeriod M.facePerm d
      (M.faceDegree_faceOf_eq_minimalPeriod d ▸ Nat.mod_lt k (M.faceDegree_pos _))
      (M.faceDegree_faceOf_eq_minimalPeriod d ▸ M.faceDegree_pos _)
      ((pow_mod_of_pow_eq M.facePerm (M.facePerm_pow_faceDegree d) k).trans hk)
    rw [M.facePerm_pow_cyclicCover, M.facePerm_pow_cyclicCover, hk0] at hmod
    simpa using (congrArg Prod.snd hmod).symm).trans (M.isTriangulation_iff.mp ht _)

/-- Vertex count of an `m`-sheeted cyclic cover is `m * M.vertexCount`. -/
theorem vertexCount_cyclicCover (m : ℕ) (hm : 0 < m) (c : M.D → ZMod m)
    (hc : M.IsClosedCocycle c) : (M.cyclicCover m hm c hc).vertexCount = m * M.vertexCount := by
  let _ : NeZero m := ⟨hm.ne'⟩; let N := M.cyclicCover m hm c hc
  let eV : N.Vertex ≃ M.Vertex × ZMod m := vertexEquivOf N (fun p ↦ (M.vertexOf p.1, p.2))
    (fun ⟨d, r⟩ ↦ by dsimp only [N]; rw [M.rot_cyclicCover, M.vertexOf_rot])
    (fun ⟨d₁, r₁⟩ ⟨d₂, r₂⟩ hEq ↦ by
      rcases Prod.mk.inj hEq with ⟨hv, rfl⟩; obtain ⟨k, hk⟩ := M.exists_pow_rot hv
      exact ⟨k, by rw [zpow_natCast]; dsimp only [N]; rw [M.rot_pow_cyclicCover, hk]⟩)
    (fun ⟨v, r⟩ ↦ by obtain ⟨d, rfl⟩ := M.vertexOf_surjective v; exact ⟨(d, r), rfl⟩)
  rw [N.vertexCount_def, M.vertexCount_def, Fintype.card_congr eV, Fintype.card_prod,
    ZMod.card, mul_comm]

/-- Edge count of an `m`-sheeted cyclic cover is `m * M.edgeCount`. -/
theorem edgeCount_cyclicCover (m : ℕ) (hm : 0 < m) (c : M.D → ZMod m)
    (hc : M.IsClosedCocycle c) : (M.cyclicCover m hm c hc).edgeCount = m * M.edgeCount := by
  let _ : NeZero m := ⟨hm.ne'⟩; let N := M.cyclicCover m hm c hc
  have hN := N.two_mul_edgeCount; have hM := congrArg (m * ·) M.two_mul_edgeCount
  rw [show (@Fintype.card N.D N.fintypeD) = Fintype.card (M.D × ZMod m) from
    Fintype.card_congr (Equiv.refl _), Fintype.card_prod, ZMod.card, mul_comm] at hN
  dsimp only [N] at hN; linarith

/-- Face count of an `m`-sheeted cyclic cover is `m * M.faceCount`. -/
theorem faceCount_cyclicCover (m : ℕ) (hm : 0 < m) (c : M.D → ZMod m)
    (hc : M.IsClosedCocycle c) : (M.cyclicCover m hm c hc).faceCount = m * M.faceCount := by
  let _ : NeZero m := ⟨hm.ne'⟩; let N := M.cyclicCover m hm c hc
  have hout (f : M.Face) : M.faceOf (Quotient.out f) = f := M.faceOf_def _ ▸ Quotient.out_eq f
  have hbase_sc (d : M.D) : ∃ k : ℕ, k < M.faceDegree (M.faceOf d) ∧
      (M.facePerm ^ k) (Quotient.out (M.faceOf d)) = d := by
    obtain ⟨k, hk⟩ := M.exists_pow_facePerm (hout (M.faceOf d))
    set L := M.faceDegree (M.faceOf (Quotient.out (M.faceOf d)))
    have hL : L = M.faceDegree (M.faceOf d) := by dsimp only [L]; rw [hout]
    exact ⟨k % L, hL ▸ Nat.mod_lt k (M.faceDegree_pos _),
      (pow_mod_of_pow_eq M.facePerm (M.facePerm_pow_faceDegree _) k).trans hk⟩
  let shift (d : M.D) : ZMod m := ∑ j ∈ Finset.range (Classical.choose (hbase_sc d)),
    c ((M.facePerm ^ j) (Quotient.out (M.faceOf d)))
  have hreach (d : M.D) (r : ZMod m) :
      N.facePerm.SameCycle (Quotient.out (M.faceOf d), r - shift d) (d, r) :=
    ⟨((Classical.choose (hbase_sc d) : ℕ) : ℤ), by
      rw [zpow_natCast]; dsimp only [N]
      rw [M.facePerm_pow_cyclicCover, (Classical.choose_spec (hbase_sc d)).2, sub_add_cancel]⟩
  have hsame (f : M.Face) (s₁ s₂ : ZMod m)
      (hsc : N.facePerm.SameCycle (Quotient.out f, s₁) (Quotient.out f, s₂)) : s₁ = s₂ := by
    obtain ⟨n, hn⟩ := (sameCycle_iff_exists_nat_pow N.facePerm _ _).mp hsc
    set d₀ := Quotient.out f; set L := M.faceDegree (M.faceOf d₀)
    have hmod := (pow_mod_of_pow_eq N.facePerm
      (M.facePerm_pow_deg_cyclicCover m hm c hc d₀ s₁) n).trans hn
    dsimp only [N] at hmod
    have h1 : (M.facePerm ^ (n % L)) d₀ = d₀ := by
      rw [M.facePerm_pow_cyclicCover] at hmod; exact congrArg Prod.fst hmod
    have hn0 : n % L = 0 := pow_inj_lt_minimalPeriod M.facePerm d₀
      (M.faceDegree_faceOf_eq_minimalPeriod d₀ ▸ Nat.mod_lt n (M.faceDegree_pos _))
      (M.faceDegree_faceOf_eq_minimalPeriod d₀ ▸ M.faceDegree_pos _) h1
    rw [M.facePerm_pow_cyclicCover, hn0, pow_zero, Equiv.Perm.one_apply, Finset.range_zero,
      Finset.sum_empty, add_zero] at hmod; exact congrArg Prod.snd hmod
  let eF : N.Face ≃ M.Face × ZMod m := faceEquivOf N (fun p ↦ (M.faceOf p.1, p.2 - shift p.1))
    (fun ⟨d, r⟩ ↦ by
      have hf := M.faceOf_facePerm d; have h2 := hreach (M.facePerm d) (r + c d); rw [hf] at h2
      have hsc := h2.trans ((Equiv.Perm.SameCycle.symm ⟨1, by
        rw [zpow_one]; dsimp only [N]; exact M.facePerm_cyclicCover m hm c hc d r⟩).trans
        (hreach d r).symm)
      have heq := hsame (M.faceOf d) _ _ hsc
      dsimp only [N]; rw [M.facePerm_cyclicCover]; exact Prod.ext hf heq)
    (fun ⟨d₁, r₁⟩ ⟨d₂, r₂⟩ hEq ↦ by
      rcases Prod.mk.inj hEq with ⟨hf, hs⟩
      have h2 := hreach d₂ r₂; rw [← hf, ← hs] at h2; exact (hreach d₁ r₁).symm.trans h2)
    (fun ⟨f, s⟩ ↦ ⟨(Quotient.out f, s + shift (Quotient.out f)),
      Prod.ext (hout f) (add_sub_cancel_right s _)⟩)
  rw [N.faceCount_def, M.faceCount_def, Fintype.card_congr eF, Fintype.card_prod,
    ZMod.card, mul_comm]

/-- Euler characteristic of an `m`-sheeted cyclic cover scales by `m`. -/
theorem eulerChar_cyclicCover (m : ℕ) (hm : 0 < m) (c : M.D → ZMod m)
    (hc : M.IsClosedCocycle c) :
    (M.cyclicCover m hm c hc).eulerChar = (m : ℤ) * M.eulerChar := by
  rw [eulerChar_def, eulerChar_def, M.vertexCount_cyclicCover m hm c hc,
    M.edgeCount_cyclicCover m hm c hc, M.faceCount_cyclicCover m hm c hc]
  push_cast; ring

/-- Vertex degrees are preserved identically in a cyclic cover. -/
theorem vertexDegree_cyclicCover (m : ℕ) (hm : 0 < m) (c : M.D → ZMod m)
    (hc : M.IsClosedCocycle c) (d : M.D) (r : ZMod m) :
    (M.cyclicCover m hm c hc).vertexDegree ((M.cyclicCover m hm c hc).vertexOf (d, r)) =
      M.vertexDegree (M.vertexOf d) := by
  let _ : NeZero m := ⟨hm.ne'⟩; let N := M.cyclicCover m hm c hc
  rw [N.vertexDegree_def, M.vertexDegree_def, ← Fintype.card_subtype, ← Fintype.card_subtype]
  refine Fintype.card_congr
    { toFun := fun ⟨⟨d', r'⟩, hp⟩ ↦ ⟨d', by
        obtain ⟨k, hk⟩ := (sameCycle_iff_exists_nat_pow N.rot (d', r') (d, r)).mp
          (N.vertexOf_eq_vertexOf_iff.mp hp)
        dsimp only [N] at hk; rw [M.rot_pow_cyclicCover] at hk
        exact M.vertexOf_eq_vertexOf_iff.mpr ⟨k, congrArg Prod.fst hk⟩⟩
      invFun := fun ⟨d', hd'⟩ ↦ ⟨(d', r), by
        obtain ⟨k, hk⟩ := (sameCycle_iff_exists_nat_pow M.rot d' d).mp
          (M.vertexOf_eq_vertexOf_iff.mp hd')
        exact N.vertexOf_eq_vertexOf_iff.mpr ⟨k, by
          rw [zpow_natCast]; dsimp only [N]; rw [M.rot_pow_cyclicCover, hk]⟩⟩
      left_inv := fun ⟨⟨d', r'⟩, hp⟩ ↦ by
        obtain ⟨k, hk⟩ := (sameCycle_iff_exists_nat_pow N.rot (d', r') (d, r)).mp
          (N.vertexOf_eq_vertexOf_iff.mp hp)
        dsimp only [N] at hk; rw [M.rot_pow_cyclicCover] at hk
        exact Subtype.ext (Prod.ext rfl (congrArg Prod.snd hk).symm)
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- An `m`-sheeted cyclic cover of a connected ribbon graph `M` is connected whenever there is a
closed `applyCocycleMoves` walk starting at `d₀` with cocycle sum `1 : ZMod m`. -/
theorem isConnected_cyclicCover_of_unit_loop (m : ℕ) (hm : 0 < m) (c : M.D → ZMod m)
    (hc : M.IsClosedCocycle c) (hmc : M.IsConnected) (d₀ : M.D) (ms : List Bool)
    (hloop : M.applyCocycleMoves c ms (d₀, 0) = (d₀, 1)) :
    (M.cyclicCover m hm c hc).IsConnected := by
  let _ : NeZero m := ⟨hm.ne'⟩; let N := M.cyclicCover m hm c hc
  let toC (d : M.D) (r : ZMod m) : N.D := (d, r)
  let InOrb (p : N.D) : Prop := ∃ g : N.monodromyGroup, g • toC d₀ 0 = p
  have hstep {p : N.D} {σ : Equiv.Perm N.D} (hσ : σ ∈ N.monodromyGroup) (hp : InOrb p) :
      InOrb (σ p) := let ⟨g, hg⟩ := hp; ⟨⟨_, hσ⟩ * g, by rw [mul_smul, hg]; rfl⟩
  have hNrot (d : M.D) (r : ZMod m) : N.rot (toC d r) = toC (M.rot d) r :=
    M.rot_cyclicCover m hm c hc d r
  have hNrev (d : M.D) (r : ZMod m) : N.edgeRev (toC d r) = toC (M.edgeRev d) (r + c d) :=
    M.edgeRev_cyclicCover m hm c hc d r
  have hmoves : ∀ (ms' : List Bool) (d : M.D) (r : ZMod m), InOrb (toC d r) →
      InOrb (toC (M.applyCocycleMoves c ms' (d, r)).1
        (M.applyCocycleMoves c ms' (d, r)).2) := by
    intro ms'; induction ms' with
    | nil => exact fun _ _ h ↦ h
    | cons hd tl ih =>
      intro d r hp; cases hd with
      | false =>
        refine ih (M.edgeRev d) (r + c d) ?_
        have h := hstep N.edgeRev_mem_monodromyGroup hp; rwa [hNrev] at h
      | true =>
        refine ih (M.rot d) r ?_
        have h := hstep N.rot_mem_monodromyGroup hp; rwa [hNrot] at h
  have hnat (k : ℕ) : InOrb (toC d₀ (k : ZMod m)) := by
    induction k with
    | zero => exact ⟨1, by simp [one_smul]⟩
    | succ k ih =>
      have hm' := hmoves ms d₀ (k : ZMod m) ih
      rw [show (k : ZMod m) = (k : ZMod m) + 0 from (add_zero _).symm,
        M.applyCocycleMoves_add_right, hloop] at hm'
      simpa [Nat.cast_succ] using hm'
  exact isConnected_of_reach N (toC d₀ 0) fun ⟨d, r⟩ ↦
    M.lift_monodromy (fun d ↦ ∀ r : ZMod m, InOrb (toC d r))
      (fun d hd r ↦ by have h := hstep N.rot_mem_monodromyGroup (hd r); rwa [hNrot] at h)
      (fun d hd r ↦ by
        have h := hstep N.edgeRev_mem_monodromyGroup (hd (r - c d))
        rwa [hNrev, sub_add_cancel] at h)
      hmc d₀ (fun r ↦ ZMod.natCast_zmod_val r ▸ hnat r.val) d r

/-- If a closed integer `1`-cocycle `c : M.D → ℤ` admits a closed `applyCocycleMoves` walk of
sum `1`, then every finite cyclic cover `(m ≥ 1)` along `c mod m` is connected. -/
theorem isConnected_cyclicCover_intCast (m : ℕ) (hm : 0 < m) (c : M.D → ℤ)
    (hc : M.IsClosedCocycle c) (hmc : M.IsConnected) (d₀ : M.D) (ms : List Bool)
    (hloop : M.applyCocycleMoves c ms (d₀, 0) = (d₀, 1)) :
    (M.cyclicCover m hm (fun d ↦ (c d : ZMod m)) (M.isClosedCocycle_intCast m hc)).IsConnected :=
  M.isConnected_cyclicCover_of_unit_loop m hm _ (M.isClosedCocycle_intCast m hc) hmc d₀ ms (by
    rw [show (0 : ZMod m) = Int.castAddHom (ZMod m) 0 from (map_zero _).symm]
    change M.applyCocycleMoves ((Int.castAddHom (ZMod m)) ∘ c) ms
      (d₀, Int.castAddHom (ZMod m) 0) = _
    rw [M.applyCocycleMoves_map, hloop]; simp)

/-- Canonical integer `1`-cocycle on `M.tubeSurgery a₀ b₀`, taking `+1` on `(0, i)` (`p_i`),
`-1` on `(1, i)` (`q_i`), `-1` on `(2, j)` (`r_j`), `+1` on `(3, j)` (`w_j`), and `0` on `M.D`. -/
@[expose] def tubeSurgeryCocycle (M : RibbonGraph.{u}) : M.D ⊕ (Fin 4 × Fin 3) → ℤ
  | Sum.inl _ => 0
  | Sum.inr (0, _) => 1
  | Sum.inr (1, _) => -1
  | Sum.inr (2, _) => -1
  | Sum.inr (3, _) => 1

/-- Value of `tubeSurgeryCocycle` on base darts of `M`. -/
@[simp] theorem tubeSurgeryCocycle_inl (M : RibbonGraph.{u}) (d : M.D) :
    tubeSurgeryCocycle M (Sum.inl d) = 0 := rfl

/-- Value of `tubeSurgeryCocycle` on prism-tube darts. -/
@[simp] theorem tubeSurgeryCocycle_inr (M : RibbonGraph.{u}) (t : Fin 4) (k : Fin 3) :
    tubeSurgeryCocycle M (Sum.inr (t, k)) = match t with
      | 0 => 1 | 1 => -1 | 2 => -1 | 3 => 1 := by
  fin_cases t <;> rfl

/-- On a connected ribbon graph `M`, `tubeSurgeryCocycle M` is a closed integer `1`-cocycle on
`M.tubeSurgery a₀ b₀` admitting a closed walk of cocycle sum `1`, so every finite cyclic cover
along its mod-`m` reduction is connected. -/
theorem tubeSurgery_cocycle_connected {a₀ b₀ : M.D} (hne : M.faceOf a₀ ≠ M.faceOf b₀)
    (ha : M.faceDegree (M.faceOf a₀) = 3) (hb : M.faceDegree (M.faceOf b₀) = 3)
    (hc : M.IsConnected) :
    let N := M.tubeSurgery a₀ b₀ hne ha hb
    ∃ hcoc : N.IsClosedCocycle (tubeSurgeryCocycle M),
      (∃ (d₀ : N.D) (ms : List Bool),
        N.applyCocycleMoves (tubeSurgeryCocycle M) ms (d₀, 0) = (d₀, 1)) ∧
      (∀ (m : ℕ) (hm : 0 < m),
        (N.cyclicCover m hm (fun d ↦ (tubeSurgeryCocycle M d : ZMod m))
          (N.isClosedCocycle_intCast m hcoc)).IsConnected) := by
  dsimp only; let N := M.tubeSurgery a₀ b₀ hne ha hb
  let inlN (d : M.D) : N.D := Sum.inl d; let inrN (p : Fin 4 × Fin 3) : N.D := Sum.inr p
  let c : N.D → ℤ := tubeSurgeryCocycle M
  have hrr {t₁ t₂ : Fin 4} {k₁ k₂ : Fin 3} (h : t₁ ≠ t₂) : inrN (t₁, k₁) ≠ inrN (t₂, k₂) :=
    fun e ↦ h (congrArg Prod.fst (Sum.inr.inj e))
  have hrl {p : Fin 4 × Fin 3} {d : M.D} : inrN p ≠ inlN d := fun h ↦ Sum.inr_ne_inl h
  have hNfp_inr (t : Fin 4) (k : Fin 3) : N.facePerm (inrN (t, k)) = match t with
      | 0 => inrN (1, k) | 1 => inlN ((M.facePerm ^ k.1) a₀)
      | 2 => inrN (3, k) | 3 => inlN ((M.facePerm ^ k.1) b₀) :=
    M.facePerm_tubeSurgery_inr t k
  have hNfp_a (i : Fin 3) : N.facePerm (inlN ((M.facePerm ^ i.1) a₀)) = inrN (0, i) :=
    M.facePerm_tubeSurgery_a i
  have hNfp_b (j : Fin 3) : N.facePerm (inlN ((M.facePerm ^ j.1) b₀)) = inrN (2, j) :=
    M.facePerm_tubeSurgery_b j
  have hcoc : N.IsClosedCocycle c := by
    refine ⟨?_, ?_⟩
    · rintro (d | ⟨t, i⟩)
      · dsimp only [N]; rw [M.edgeRev_tubeSurgery_inl]; rfl
      · dsimp only [N]; rw [M.edgeRev_tubeSurgery_inr]; fin_cases t <;> rfl
    · have hface_u (i : Fin 3) : ∑ x ∈ Finset.univ.filter
          (fun x : N.D ↦ N.faceOf x = N.faceOf (inrN (0, i))), c x = 0 := by
        have hdeg : N.faceDegree (N.faceOf (inrN (0, i))) = 3 :=
          minimalPeriod_eq_three_of_cycle (hrr (by decide)) hrl
            (hNfp_inr 0 i) (hNfp_inr 1 i) (hNfp_a i)
        rw [N.sum_face_eq_sum_range c (inrN (0, i)), hdeg, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_one, pow_zero, Equiv.Perm.one_apply, pow_one,
          pow_two, Equiv.Perm.mul_apply, hNfp_inr 0 i, hNfp_inr 1 i]; rfl
      have hface_l (j : Fin 3) : ∑ x ∈ Finset.univ.filter
          (fun x : N.D ↦ N.faceOf x = N.faceOf (inrN (2, j))), c x = 0 := by
        have hdeg : N.faceDegree (N.faceOf (inrN (2, j))) = 3 :=
          minimalPeriod_eq_three_of_cycle (hrr (by decide)) hrl
            (hNfp_inr 2 j) (hNfp_inr 3 j) (hNfp_b j)
        rw [N.sum_face_eq_sum_range c (inrN (2, j)), hdeg, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_one, pow_zero, Equiv.Perm.one_apply, pow_one,
          pow_two, Equiv.Perm.mul_apply, hNfp_inr 2 j, hNfp_inr 3 j]; rfl
      rintro (d | ⟨t, k⟩)
      · by_cases ha' : M.faceOf d = M.faceOf a₀
        · obtain ⟨i, rfl⟩ := (M.mem_faceTri_iff_exists ha d).mp ha'
          exact ((N.faceOf_facePerm _).symm.trans (congrArg N.faceOf (hNfp_a i))) ▸ hface_u i
        by_cases hb' : M.faceOf d = M.faceOf b₀
        · obtain ⟨j, rfl⟩ := (M.mem_faceTri_iff_exists hb d).mp hb'
          exact ((N.faceOf_facePerm _).symm.trans (congrArg N.faceOf (hNfp_b j))) ▸ hface_l j
        rw [N.sum_face_eq_sum_range c (inlN d)]
        exact Finset.sum_eq_zero fun j _ ↦ by
          dsimp only [N, inlN]; rw [M.facePerm_pow_tubeSurgery_inl_ne j ha' hb']; rfl
      · exact match t with
        | 0 => hface_u k
        | 1 => ((congrArg N.faceOf (hNfp_inr 0 k)).symm.trans (N.faceOf_facePerm _)) ▸ hface_u k
        | 2 => hface_l k
        | 3 => ((congrArg N.faceOf (hNfp_inr 2 k)).symm.trans (N.faceOf_facePerm _)) ▸ hface_l k
  have h1 : N.rot (inlN a₀) = inrN (3, 0) := by
    dsimp only [N, inlN, inrN]
    simpa using M.rot_tubeSurgery_a (hne := hne) (ha := ha) (hb := hb) 0
  have h2 : N.edgeRev (inrN (3, 0)) = inrN (1, 0) := by
    dsimp only [N, inrN]
    simpa using M.edgeRev_tubeSurgery_inr (hne := hne) (ha := ha) (hb := hb) 3 0
  have h3 : N.rot (inrN (1, 0)) = inrN (2, 2) := by
    dsimp only [N, inrN]; rw [M.rot_tubeSurgery_inr]; rfl
  have h4 : N.rot (inrN (2, 2)) = inlN (M.rot b₀) := by
    dsimp only [N, inrN, inlN]; rw [M.rot_tubeSurgery_inr]; dsimp only
    rw [show ((2 : Fin 3) + 1).1 = 0 from rfl, pow_zero, Equiv.Perm.one_apply]
  have hbridge : N.applyCocycleMoves c [true, false, true, true] (inlN a₀, 0) =
      (inlN (M.rot b₀), 1) := by
    rw [N.applyCocycleMoves_cons_true, h1, N.applyCocycleMoves_cons_false, h2,
      show (0 : ℤ) + c (inrN (3, 0)) = 1 from rfl, N.applyCocycleMoves_cons_true, h3,
      N.applyCocycleMoves_cons_true, h4, N.applyCocycleMoves_nil]
  have hrep (k : ℕ) (x : N.D) (r : ℤ) :
      N.applyCocycleMoves c (List.replicate k true) (x, r) = ((N.rot ^ k) x, r) := by
    induction k generalizing x r with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, N.applyCocycleMoves_cons_true, ih, ← Equiv.Perm.mul_apply,
        ← pow_succ]
  have hback : ∀ d : M.D, ∃ ms : List Bool,
      N.applyCocycleMoves c ms (inlN (M.rot b₀), (1 : ℤ)) = (inlN d, 1) :=
    M.lift_monodromy
      (fun d ↦ ∃ ms : List Bool,
        N.applyCocycleMoves c ms (inlN (M.rot b₀), (1 : ℤ)) = (inlN d, 1))
      (fun d ⟨ms, hms⟩ ↦ by
        obtain ⟨k, hk⟩ := M.exists_pow_rot_tubeSurgery_inl (hne := hne) (ha := ha) (hb := hb) d
        exact ⟨ms ++ List.replicate k true, by
          rw [N.applyCocycleMoves_append, hms, hrep]; exact congrArg (·, 1) hk⟩)
      (fun d ⟨ms, hms⟩ ↦ ⟨ms ++ [false], by
        rw [N.applyCocycleMoves_append, hms, N.applyCocycleMoves_cons_false,
          N.applyCocycleMoves_nil, M.edgeRev_tubeSurgery_inl]; rfl⟩)
      hc (M.rot b₀) ⟨[], rfl⟩
  obtain ⟨ms_back, hms_back⟩ := hback a₀
  have hloop : N.applyCocycleMoves c ([true, false, true, true] ++ ms_back) (inlN a₀, 0) =
      (inlN a₀, 1) := by rw [N.applyCocycleMoves_append, hbridge, hms_back]
  exact ⟨hcoc, ⟨inlN a₀, _, hloop⟩, fun m hm ↦ N.isConnected_cyclicCover_intCast m hm c hcoc
    (M.isConnected_tubeSurgery hne ha hb hc) (inlN a₀) _ hloop⟩

end CyclicCover

end PaperLib.RibbonGraph
