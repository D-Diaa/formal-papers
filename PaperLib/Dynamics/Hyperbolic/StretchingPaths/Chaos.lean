module

public import PaperLib.Dynamics.Hyperbolic.StretchingPaths.Defs
public import PaperLib.Dynamics.Topological.SensitivityExt

import PaperLib.Dynamics.TopologicalEntropy.IterateProduct
import Mathlib.Dynamics.TopologicalEntropy.Semiconj
import Mathlib.Dynamics.TopologicalEntropy.Subset

/-!
# Chaos, Symbolic Semiconjugacy, Entropy, and Sensitivity from Stretching Along Paths

This module develops topological chaos from Stretching Along Paths (SAP) on oriented rectangles:
bi-invariant cores (`PaperLib.Dynamics.biInvariantCore`), word cylinder subsets
(`PaperLib.Dynamics.cylinderSubset`), the main chaotic-subsystem theorem
(`PaperLib.Dynamics.exists_chaotic_subsystem_of_stretchesAlongPaths`), and planar horseshoe /
single-branch sharpness results (`PaperLib.Dynamics.horseshoeMap`,
`PaperLib.Dynamics.sharpness_single_branch_biInvariantCore_eq_singleton`).

## Main definitions

* `PaperLib.Dynamics.biInvariantCore`: the two-sided bi-invariant core of a set `H` under `Φ`.
* `PaperLib.Dynamics.cylinderSubset`: forward word cylinder subsets for finite binary words.
* `PaperLib.Dynamics.horseshoeMap`: explicit piecewise-affine continuous planar Smale horseshoe
  map on $\mathbb{R}^2$.

## Main results

* `PaperLib.Dynamics.biInvariantCore_subset`, `PaperLib.Dynamics.mapsTo_biInvariantCore`,
  `PaperLib.Dynamics.image_biInvariantCore`,
  `PaperLib.Dynamics.biInvariantCore_eq_iInter_zpow_subtype`,
  `PaperLib.Dynamics.mem_biInvariantCore_iff_forall_zpow_mem`,
  `PaperLib.Dynamics.biInvariantCore_eq_iInter_zpow`, `PaperLib.Dynamics.isClosed_biInvariantCore`,
  `PaperLib.Dynamics.isCompact_biInvariantCore`, `PaperLib.Dynamics.periodicPt_mem_biInvariantCore`.
* `PaperLib.Dynamics.stretchesAlongPaths_cylinderSubset`,
  `PaperLib.Dynamics.exists_periodicPt_mem_cylinderSubset`,
  `PaperLib.Dynamics.exists_chaotic_subsystem_of_stretchesAlongPaths`.
* `PaperLib.Dynamics.horseshoeMap_continuous`, `PaperLib.Dynamics.horseshoeMap_eq_left`,
  `PaperLib.Dynamics.horseshoeMap_eq_right`,
  `PaperLib.Dynamics.sharpness_single_branch_biInvariantCore_eq_singleton`.

## References

* A. Medio, M. Pireddu, and F. Zanolin, *Chaotic dynamics for maps in one and two dimensions: a
  geometrical method and applications to economics*, Internat. J. Bifur. Chaos (2009),
  `doi:10.1142/s0218127409024761`.
* D. Papini and F. Zanolin, *Periodic points and chaotic-like dynamics of planar maps associated to
  nonlinear Hill's equations with indefinite weight*, Georgian Math. J. (2002),
  `doi:10.1515/gmj.2002.339`.
* J. Guckenheimer and P. Holmes, *Nonlinear Oscillations, Dynamical Systems, and Bifurcations of
  Vector Fields*, Applied Mathematical Sciences **42**, Springer-Verlag, New York, 1983,
  `doi:10.1007/978-1-4612-1140-2`.
* A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Encyclopedia of Mathematics and its Applications **54**, Cambridge University Press, Cambridge,
  1995, `doi:10.1017/cbo9780511809187`.
-/

public section

namespace PaperLib.Dynamics

open Set Function _root_.TopologicalSpace _root_.Dynamics
open scoped ENNReal SetRel Topology Uniformity

section BiInvariantCore

/-- The two-sided bi-invariant core of a set `H` under `Φ`: all points `x` admitting a full
bi-infinite orbit `s : ℤ → X` inside `H` with `s 0 = x` and `Φ (s n) = s (n + 1)` for every
`n : ℤ`. -/
def biInvariantCore {X : Type*} (Φ : X → X) (H : Set X) : Set X :=
  {x | ∃ s : ℤ → X, s 0 = x ∧ ∀ n : ℤ, s n ∈ H ∧ Φ (s n) = s (n + 1)}

/-- Definitional unfolding of `PaperLib.Dynamics.biInvariantCore`. -/
lemma biInvariantCore_def {X : Type*} (Φ : X → X) (H : Set X) :
    biInvariantCore Φ H =
      {x | ∃ s : ℤ → X, s 0 = x ∧ ∀ n : ℤ, s n ∈ H ∧ Φ (s n) = s (n + 1)} := by rfl

/-- Membership characterization for `PaperLib.Dynamics.biInvariantCore`. -/
lemma mem_biInvariantCore_iff {X : Type*} {Φ : X → X} {H : Set X} {x : X} :
    x ∈ biInvariantCore Φ H ↔
      ∃ s : ℤ → X, s 0 = x ∧ ∀ n : ℤ, s n ∈ H ∧ Φ (s n) = s (n + 1) := by rfl

/-- Every point in `biInvariantCore Φ H` belongs to `H`. -/
lemma biInvariantCore_subset {X : Type*} (Φ : X → X) (H : Set X) :
    biInvariantCore Φ H ⊆ H := by
  rintro _ ⟨_, h0, hs⟩; exact h0 ▸ (hs 0).1

/-- `biInvariantCore Φ H` is forward-invariant under `Φ`. -/
theorem mapsTo_biInvariantCore {X : Type*} (Φ : X → X) (H : Set X) :
    MapsTo Φ (biInvariantCore Φ H) (biInvariantCore Φ H) := by
  rintro x ⟨s, h0, hs⟩
  refine ⟨fun n ↦ s (n + 1), ?_, fun n ↦ ⟨(hs (n + 1)).1, ?_⟩⟩
  · dsimp only; rw [← h0, zero_add]; exact (hs 0).2.symm
  · dsimp only; rw [add_right_comm]; exact (hs (n + 1)).2

/-- `biInvariantCore Φ H` satisfies exact invariance `Φ '' biInvariantCore Φ H =
biInvariantCore Φ H`. -/
@[simp]
theorem image_biInvariantCore {X : Type*} (Φ : X → X) (H : Set X) :
    Φ '' biInvariantCore Φ H = biInvariantCore Φ H := by
  refine Subset.antisymm (mapsTo_biInvariantCore Φ H).image_subset ?_
  rintro x ⟨s, h0, hs⟩
  refine ⟨s (-1), ⟨fun n ↦ s (n - 1), rfl, fun n ↦ ⟨(hs (n - 1)).1, ?_⟩⟩, ?_⟩
  · dsimp only; rw [show n + 1 - 1 = n - 1 + 1 by omega]; exact (hs (n - 1)).2
  · rw [← h0]; exact (hs (-1)).2.trans (congrArg s (by omega))

/-- When `Φ` agrees on `H ⊆ U` with a bijection `e : Equiv.Perm U`, `biInvariantCore Φ H`
coincides with `⋂ n : ℤ, {x | ∃ hx : x ∈ U, ((e ^ n) ⟨x, hx⟩ : X) ∈ H}`. -/
theorem biInvariantCore_eq_iInter_zpow_subtype {X : Type*} (Φ : X → X) {H U : Set X}
    (e : Equiv.Perm U) (hHU : H ⊆ U) (he : ∀ x (hx : x ∈ H), Φ x = e ⟨x, hHU hx⟩) :
    biInvariantCore Φ H =
      ⋂ n : ℤ, {x : X | ∃ hx : x ∈ U, ((e ^ n) ⟨x, hx⟩ : X) ∈ H} := by
  ext x
  simp only [mem_biInvariantCore_iff, mem_iInter, mem_ofPred_eq]
  constructor
  · rintro ⟨s, rfl, hs⟩ n
    have hx : s 0 ∈ U := hHU (hs 0).1
    refine ⟨hx, ?_⟩
    have hpos : ∀ m : ℕ, (e ^ (m : ℤ)) ⟨s 0, hx⟩ = ⟨s m, hHU (hs m).1⟩ := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show ((m + 1 : ℕ) : ℤ) = 1 + (m : ℤ) by omega, zpow_add, zpow_one,
          Equiv.Perm.mul_apply, ih]
        apply Subtype.ext; dsimp only
        rw [← he (s m) (hs m).1, (hs m).2, add_comm]
    have hneg : ∀ m : ℕ, (e ^ (-(m : ℤ))) ⟨s 0, hx⟩ = ⟨s (-(m : ℤ)), hHU (hs _).1⟩ := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        have hstep : e ⟨s (-((m + 1 : ℕ) : ℤ)), hHU (hs _).1⟩ = (e ^ (-(m : ℤ))) ⟨s 0, hx⟩ := by
          rw [ih]; apply Subtype.ext
          rw [← he _ (hs _).1, (hs _).2, show -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) by omega]
        have hinv := congrArg e.symm hstep
        rw [e.symm_apply_apply] at hinv
        have hneg_add : -((m + 1 : ℕ) : ℤ) = -1 + -(m : ℤ) := by omega
        rw [hneg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, ← hinv]
        apply Subtype.ext; exact congrArg s (by omega)
    cases n with
    | ofNat m => rw [Int.ofNat_eq_natCast, hpos m]; exact (hs m).1
    | negSucc m =>
      have hne : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := rfl
      rw [hne, hneg (m + 1)]; exact (hs _).1
  · intro hn
    obtain ⟨hxU, _⟩ := hn 0
    have hall : ∀ n : ℤ, ((e ^ n) ⟨x, hxU⟩ : X) ∈ H := fun n ↦ (hn n).2
    refine ⟨fun n ↦ ((e ^ n) ⟨x, hxU⟩ : X), by simp, fun n ↦ ⟨hall n, ?_⟩⟩
    have heq := he _ (hall n)
    change Φ ((e ^ n) ⟨x, hxU⟩ : X) = (e ⟨((e ^ n) ⟨x, hxU⟩ : X), hHU (hall n)⟩ : X) at heq
    rw [heq]
    have hmul : e ⟨((e ^ n) ⟨x, hxU⟩ : X), hHU (hall n)⟩ = (e ^ (n + 1)) ⟨x, hxU⟩ := by
      rw [show n + 1 = 1 + n by omega, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    exact congrArg Subtype.val hmul

/-- Membership characterization for `biInvariantCore Φ H` along a local bijection
`e : Equiv.Perm U` agreeing with `Φ` on `H ⊆ U`. -/
theorem mem_biInvariantCore_iff_forall_zpow_mem {X : Type*} {Φ : X → X} {H U : Set X}
    (e : Equiv.Perm U) (hHU : H ⊆ U) (he : ∀ x (hx : x ∈ H), Φ x = e ⟨x, hHU hx⟩) {x : X} :
    x ∈ biInvariantCore Φ H ↔ ∃ hx : x ∈ U, ∀ n : ℤ, ((e ^ n) ⟨x, hx⟩ : X) ∈ H := by
  rw [biInvariantCore_eq_iInter_zpow_subtype Φ e hHU he, mem_iInter]
  exact ⟨fun h ↦ let ⟨hx, _⟩ := h 0; ⟨hx, fun n ↦ (h n).2⟩, fun ⟨hx, h⟩ n ↦ ⟨hx, h n⟩⟩

/-- Global bijection form of `biInvariantCore_eq_iInter_zpow_subtype`: when `Φ` agrees on `H` with
a global bijection `e : Equiv.Perm X`, `biInvariantCore Φ H = ⋂ n : ℤ, (⇑(e ^ n)) ⁻¹' H`. -/
theorem biInvariantCore_eq_iInter_zpow {X : Type*} (Φ : X → X) (H : Set X) (e : Equiv.Perm X)
    (he : ∀ x ∈ H, Φ x = e x) :
    biInvariantCore Φ H = ⋂ n : ℤ, (⇑(e ^ n)) ⁻¹' H := by
  let f : Equiv.Perm (Set.univ : Set X) :=
    { toFun x := ⟨e x.1, mem_univ _⟩, invFun x := ⟨e.symm x.1, mem_univ _⟩,
      left_inv _ := Subtype.ext (e.symm_apply_apply _),
      right_inv _ := Subtype.ext (e.apply_symm_apply _) }
  have hf_pow : ∀ (n : ℤ) (x : X), ((f ^ n) ⟨x, mem_univ x⟩ : X) = (e ^ n) x := fun n x ↦ by
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [show (k : ℤ) + 1 = 1 + k by omega, zpow_add, zpow_one, zpow_add, zpow_one,
        Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]; exact congrArg e ih
    | pred k ih =>
      rw [show -(k : ℤ) - 1 = -1 + -k by omega, zpow_add, zpow_neg_one, zpow_add, zpow_neg_one,
        Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.Perm.inv_def]
      exact congrArg e.symm ih
  rw [biInvariantCore_eq_iInter_zpow_subtype Φ f (subset_univ H) fun x hx ↦ he x hx]
  ext x; simp only [mem_iInter, mem_ofPred_eq, mem_univ, exists_true_left, hf_pow, mem_preimage]

private noncomputable def bwdPreimage {X : Type*} (Φ : X → X) (H : Set X) (y : X) : X :=
  @dite X (∃ z ∈ H, Φ z = y) (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ y)

private lemma fwd_step {X : Type*} (Φ : X → X) (H : Set X) :
    let H_fwd : ℕ → Set X := Nat.rec H (fun _ S ↦ H ∩ Φ ⁻¹' S)
    ∀ m (x : X), x ∈ H_fwd m → Φ^[m] x ∈ H := fun m ↦ by
  induction m with
  | zero => exact fun _ hx ↦ hx
  | succ m ih => intro x hx; rw [Function.iterate_succ_apply]; exact ih (Φ x) hx.2

/-- When `H` is compact in a Hausdorff space and `Φ` is continuous and injective on `H`,
`biInvariantCore Φ H` is closed. -/
theorem isClosed_biInvariantCore {X : Type*} [TopologicalSpace X] [T2Space X]
    {Φ : X → X} {H : Set X} (hH : IsCompact H) (hΦ_cont : ContinuousOn Φ H)
    (hΦ_inj : Set.InjOn Φ H) : IsClosed (biInvariantCore Φ H) := by
  classical
  let H_fwd : ℕ → Set X := Nat.rec H (fun _ S ↦ H ∩ Φ ⁻¹' S)
  let H_bwd : ℕ → Set X := Nat.rec H (fun _ S ↦ Φ '' S ∩ H)
  have hfwd_cl : ∀ n : ℕ, IsClosed (H_fwd n) := fun n ↦ by
    induction n with
    | zero => exact hH.isClosed
    | succ n ih => exact hΦ_cont.preimage_isClosed_of_isClosed hH.isClosed ih
  have hbwd_prop : ∀ n : ℕ, H_bwd n ⊆ H ∧ IsCompact (H_bwd n) := fun n ↦ by
    induction n with
    | zero => exact ⟨Subset.rfl, hH⟩
    | succ n ih =>
      refine ⟨inter_subset_right, ?_⟩
      have himg : IsCompact (Φ '' H_bwd n) := ih.2.image_of_continuousOn (hΦ_cont.mono ih.1)
      exact hH.of_isClosed_subset (himg.isClosed.inter hH.isClosed) inter_subset_right
  let B : Set X := ⋂ n : ℕ, H_bwd n
  let pred : X → X := bwdPreimage Φ H
  have hpred : ∀ y ∈ B, pred y ∈ B ∧ pred y ∈ H ∧ Φ (pred y) = y := fun y hyB ↦ by
    obtain ⟨z₀, hz₀H, hz₀y⟩ := (mem_iInter.mp hyB 1).1
    have hex : ∃ z ∈ H, Φ z = y := ⟨z₀, hz₀H, hz₀y⟩
    have hpred_mem : pred y ∈ H := by
      dsimp only [pred, bwdPreimage]; rw [dite_eq_left hex]; exact (Classical.choose_spec hex).1
    have hpred_eq : Φ (pred y) = y := by
      dsimp only [pred, bwdPreimage]; rw [dite_eq_left hex]; exact (Classical.choose_spec hex).2
    refine ⟨mem_iInter.mpr fun n ↦ ?_, hpred_mem, hpred_eq⟩
    obtain ⟨w, hw, hwy⟩ := (mem_iInter.mp hyB (n + 1)).1
    exact (hΦ_inj ((hbwd_prop n).1 hw) hpred_mem (hwy.trans hpred_eq.symm)) ▸ hw
  have heq : biInvariantCore Φ H = (⋂ n : ℕ, H_fwd n) ∩ B := by
    ext x; constructor
    · rintro ⟨s, rfl, hs⟩
      have hsf : ∀ n k, s k ∈ H_fwd n := fun n ↦ by
        induction n with
        | zero => exact fun k ↦ (hs k).1
        | succ n ih => exact fun k ↦ ⟨(hs k).1, show Φ (s k) ∈ H_fwd n from (hs k).2 ▸ ih (k + 1)⟩
      have hsb : ∀ n k, s k ∈ H_bwd n := fun n ↦ by
        induction n with
        | zero => exact fun k ↦ (hs k).1
        | succ n ih =>
          intro k
          exact ⟨⟨s (k - 1), ih (k - 1), (hs (k - 1)).2.trans (congrArg s (by omega))⟩, (hs k).1⟩
      exact ⟨mem_iInter.mpr fun n ↦ hsf n 0, mem_iInter.mpr fun n ↦ hsb n 0⟩
    · rintro ⟨hxf, hxb⟩
      have hiter_pred : ∀ m : ℕ, pred^[m] x ∈ B := fun m ↦ by
        induction m with
        | zero => exact hxb
        | succ m ih => rw [Function.iterate_succ_apply']; exact (hpred _ ih).1
      let s : ℤ → X
        | Int.ofNat m => Φ^[m] x
        | Int.negSucc m => pred^[m + 1] x
      refine ⟨s, rfl, fun n ↦ ?_⟩
      cases n with
      | ofNat m =>
        refine ⟨fwd_step Φ H m x (mem_iInter.mp hxf m), ?_⟩
        rw [Int.ofNat_eq_natCast, show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by omega]
        exact (Function.iterate_succ_apply' Φ m x).symm
      | negSucc m =>
        have hmem_B : pred^[m + 1] x ∈ B := hiter_pred (m + 1)
        refine ⟨(hbwd_prop 0).1 (mem_iInter.mp hmem_B 0), ?_⟩
        cases m with
        | zero => change Φ (pred x) = x; exact (hpred x hxb).2.2
        | succ m =>
          rw [show Int.negSucc (m + 1) + 1 = Int.negSucc m by omega]
          dsimp only [s]; rw [Function.iterate_succ_apply']
          exact (hpred _ (hiter_pred (m + 1))).2.2
  rw [heq]
  exact (isClosed_iInter hfwd_cl).inter (isClosed_iInter fun n ↦ (hbwd_prop n).2.isClosed)

/-- When `H` is compact in a Hausdorff space and `Φ` is continuous and injective on `H`,
`biInvariantCore Φ H` is compact. -/
theorem isCompact_biInvariantCore {X : Type*} [TopologicalSpace X] [T2Space X]
    {Φ : X → X} {H : Set X} (hH : IsCompact H) (hΦ_cont : ContinuousOn Φ H)
    (hΦ_inj : Set.InjOn Φ H) : IsCompact (biInvariantCore Φ H) :=
  hH.of_isClosed_subset (isClosed_biInvariantCore hH hΦ_cont hΦ_inj) (biInvariantCore_subset Φ H)

/-- Any `k`-periodic point (`k ≥ 1`) whose `0..k-1` iterates remain in `H` belongs to
`biInvariantCore Φ H`. -/
theorem periodicPt_mem_biInvariantCore {X : Type*} {Φ : X → X} {H : Set X} {k : ℕ}
    (hk : 1 ≤ k) {x : X} (hfix : Φ^[k] x = x) (hmem : ∀ j : Fin k, Φ^[(j : ℕ)] x ∈ H) :
    x ∈ biInvariantCore Φ H := by
  have hk_pos : (0 : ℤ) < k := Nat.cast_pos.mpr hk
  let s : ℤ → X := fun n ↦ Φ^[(n % (k : ℤ)).toNat] x
  refine ⟨s, by simp [s], fun n ↦ ?_⟩
  have hnonneg : 0 ≤ n % (k : ℤ) := Int.emod_nonneg n hk_pos.ne'
  have hlt : (n % (k : ℤ)).toNat < k := (Int.toNat_lt hnonneg).mpr (Int.emod_lt_of_pos n hk_pos)
  refine ⟨hmem ⟨_, hlt⟩, ?_⟩
  let r : ℕ := (n % (k : ℤ)).toNat
  have hr_eq : (r : ℤ) = n % (k : ℤ) := Int.toNat_of_nonneg hnonneg
  have hdiv : (k : ℤ) * (n / (k : ℤ)) + (r : ℤ) = n := by rw [hr_eq, Int.mul_ediv_add_emod]
  change Φ (Φ^[r] x) = Φ^[((n + 1) % (k : ℤ)).toNat] x
  rw [← Function.iterate_succ_apply' Φ r x]
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hlt) with hr1 | hr1
  · have hmod : (n + 1) % (k : ℤ) = (r + 1 : ℕ) := by
      rw [show n + 1 = (r + 1 : ℕ) + (k : ℤ) * (n / (k : ℤ)) by omega,
        Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr hr1)
    rw [hmod, Int.toNat_natCast]
  · have hr1z : (r : ℤ) + 1 = k := by exact_mod_cast hr1
    have hmod : (n + 1) % (k : ℤ) = 0 := by
      rw [show n + 1 = (k : ℤ) * (n / (k : ℤ) + 1) by linarith [hr1z, hdiv], Int.mul_emod_right]
    rw [hr1, hfix, hmod]; rfl

end BiInvariantCore

section Cylinders

/-- Forward word cylinder subset `M_{w_0} ∩ Φ⁻¹(M_{w_1}) ∩ ⋯ ∩ Φ^{-(k-1)}(M_{w_{k-1}})` associated
to a binary word `w : Fin k → Bool` and sets `M₀, M₁`. -/
def cylinderSubset {X : Type*} (Φ : X → X) (M₀ M₁ : Set X) {k : ℕ} (w : Fin k → Bool) : Set X :=
  ⋂ i : Fin k, Φ^[(i : ℕ)] ⁻¹' (if w i then M₁ else M₀)

/-- Definitional unfolding of `PaperLib.Dynamics.cylinderSubset`. -/
lemma cylinderSubset_def {X : Type*} (Φ : X → X) (M₀ M₁ : Set X) {k : ℕ} (w : Fin k → Bool) :
    cylinderSubset Φ M₀ M₁ w = ⋂ i : Fin k, Φ^[(i : ℕ)] ⁻¹' (if w i then M₁ else M₀) := by rfl

/-- Membership characterization for `PaperLib.Dynamics.cylinderSubset`. -/
lemma mem_cylinderSubset_iff {X : Type*} {Φ : X → X} {M₀ M₁ : Set X} {k : ℕ}
    {w : Fin k → Bool} {x : X} :
    x ∈ cylinderSubset Φ M₀ M₁ w ↔ ∀ i : Fin k, Φ^[(i : ℕ)] x ∈ if w i then M₁ else M₀ := by
  simp [cylinderSubset]

/-- A length-`1` cylinder subset reduces to `M₁` or `M₀` according to `w 0`. -/
@[simp]
lemma cylinderSubset_fin_one {X : Type*} (Φ : X → X) (M₀ M₁ : Set X) (w : Fin 1 → Bool) :
    cylinderSubset Φ M₀ M₁ w = if w 0 then M₁ else M₀ := by
  ext x; simp only [mem_cylinderSubset_iff, Fin.forall_fin_one, Fin.val_zero,
    Function.iterate_zero, id_eq]

/-- Recursive splitting of a length-`(k + 1)` cylinder subset into head and shifted tail. -/
lemma cylinderSubset_succ {X : Type*} (Φ : X → X) (M₀ M₁ : Set X) {k : ℕ}
    (w : Fin (k + 1) → Bool) :
    cylinderSubset Φ M₀ M₁ w =
      (if w 0 then M₁ else M₀) ∩ Φ ⁻¹' cylinderSubset Φ M₀ M₁ (w ∘ Fin.succ) := by
  ext x; simp only [mem_cylinderSubset_iff, mem_inter_iff, mem_preimage, Fin.forall_fin_succ,
    Fin.val_zero, Function.iterate_zero, id_eq, Fin.val_succ, Function.comp_apply,
    Function.iterate_succ_apply]

/-- Inductive stretching along paths for word cylinders: if `(M₀, Φ)` and `(M₁, Φ)` both stretch
`A` to `A` along paths, then for every `k ≥ 1` and every word `w : Fin k → Bool`,
`(cylinderSubset Φ M₀ M₁ w, Φ^[k])` stretches `A` to `A` along paths. -/
theorem stretchesAlongPaths_cylinderSubset {Φ : ℝ × ℝ → ℝ × ℝ} {M₀ M₁ : Set (ℝ × ℝ)}
    {A : OrientedRectangle} (h₀ : StretchesAlongPaths M₀ Φ A A)
    (h₁ : StretchesAlongPaths M₁ Φ A A) {k : ℕ} (hk : 1 ≤ k) (w : Fin k → Bool) :
    StretchesAlongPaths (cylinderSubset Φ M₀ M₁ w) (Φ^[k]) A A := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [cylinderSubset_fin_one, Function.iterate_one]
      cases hw : w 0
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact h₀
      · simp only [↓reduceIte]; exact h₁
    | succ r =>
      rw [cylinderSubset_succ]
      have h_head : StretchesAlongPaths (if w 0 then M₁ else M₀) Φ A A := by
        cases hw : w 0
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact h₀
        · simp only [↓reduceIte]; exact h₁
      have h_tail : StretchesAlongPaths (cylinderSubset Φ M₀ M₁ (w ∘ Fin.succ)) (Φ^[r + 1]) A A :=
        ih (Nat.succ_pos r) (w ∘ Fin.succ)
      have h_comp := h_head.comp h_tail
      rwa [show Φ^[r + 1] ∘ Φ = Φ^[r + 2] from
        funext fun x ↦ (Function.iterate_succ_apply Φ (r + 1) x).symm] at h_comp

/-- Every nonempty binary word `w : Fin k → Bool` (`k ≥ 1`) is realized by a `k`-periodic point
`p ∈ cylinderSubset Φ M₀ M₁ w ⊆ biInvariantCore Φ H`. -/
theorem exists_periodicPt_mem_cylinderSubset {Φ : ℝ × ℝ → ℝ × ℝ} {M₀ M₁ H : Set (ℝ × ℝ)}
    {A : OrientedRectangle} (h₀ : StretchesAlongPaths M₀ Φ A A)
    (h₁ : StretchesAlongPaths M₁ Φ A A) (hM₀ : M₀ ⊆ H) (hM₁ : M₁ ⊆ H) {k : ℕ} (hk : 1 ≤ k)
    (w : Fin k → Bool) :
    ∃ p ∈ cylinderSubset Φ M₀ M₁ w, Φ^[k] p = p ∧ p ∈ biInvariantCore Φ H := by
  obtain ⟨p, hp_cyl, hp_fix⟩ :=
    exists_fixedPt_of_stretchesAlongPaths (stretchesAlongPaths_cylinderSubset h₀ h₁ hk w)
  have hmem : ∀ j : Fin k, Φ^[(j : ℕ)] p ∈ H := fun j ↦ by
    have hj := mem_cylinderSubset_iff.mp hp_cyl j
    cases h : w j <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at hj
    · exact hM₀ hj
    · exact hM₁ hj
  exact ⟨p, hp_cyl, hp_fix, periodicPt_mem_biInvariantCore hk hp_fix hmem⟩

end Cylinders

section ChaoticSubsystem

private lemma log_two_le_coverEntropy_twoSidedShift_bool :
    let _ : UniformSpace Bool := ⊥
    ENNReal.log 2 ≤ coverEntropy ⇑(twoSidedShift Bool) Set.univ := by
  classical
  let _ : UniformSpace Bool := ⊥
  let U : SetRel (ℤ → Bool) (ℤ → Bool) := {p | p.1 0 = p.2 0}
  have hU : U ∈ 𝓤 (ℤ → Bool) := by
    rw [Pi.uniformity]; refine Filter.mem_iInf_of_mem 0 ?_; rw [Filter.mem_comap]
    have : DiscreteUniformity Bool := ⟨rfl⟩
    refine ⟨SetRel.id, ?_, fun _ h ↦ h⟩
    rw [DiscreteUniformity.eq_principal_setRelId Bool]; exact Filter.mem_principal_self _
  have hcard : ∀ n : ℕ,
      (2 : ℝ≥0∞) ^ n ≤ (netMaxcard ⇑(twoSidedShift Bool) Set.univ U n).toENNReal := by
    intro n
    let emb : (Fin n → Bool) → (ℤ → Bool) := fun w k ↦
      if hk : 0 ≤ k ∧ k < (n : ℤ) then w ⟨k.toNat, by omega⟩ else false
    have hemb_inj : Function.Injective emb := fun w₁ w₂ h ↦ funext fun i ↦ by
      have hi := congrFun h (i : ℤ)
      have h0 : 0 ≤ (i : ℤ) ∧ (i : ℤ) < (n : ℤ) := ⟨Int.natCast_nonneg i, Nat.cast_lt.mpr i.2⟩
      simpa [emb, h0] using hi
    let s : Finset (ℤ → Bool) := Finset.univ.image emb
    have hs_net : IsDynNetIn ⇑(twoSidedShift Bool) Set.univ U n s := by
      refine ⟨subset_univ _, ?_⟩
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
      rintro _ ⟨w₁, rfl⟩ _ ⟨w₂, rfl⟩ hne
      rw [Function.onFun, Set.disjoint_left]
      intro z hz₁ hz₂
      obtain ⟨k, hk⟩ := Function.ne_iff.mp (fun h ↦ hne (congrArg emb h))
      simp only [SetRel.mem_ball, SetRel.mem_inv, mem_dynEntourage, U, Set.mem_ofPred_eq,
        twoSidedShift_iterate_apply, zero_add] at hz₁ hz₂
      have h0 : 0 ≤ (k.1 : ℤ) ∧ (k.1 : ℤ) < (n : ℤ) :=
        ⟨Int.natCast_nonneg _, Nat.cast_lt.mpr k.2⟩
      have he1 : emb w₁ (k.1 : ℤ) = w₁ k := by simp [emb, h0]
      have he2 : emb w₂ (k.1 : ℤ) = w₂ k := by simp [emb, h0]
      exact hk (he1.symm.trans (((hz₁ k.1 k.2).trans (hz₂ k.1 k.2).symm).trans he2))
    have hcard_s : s.card = 2 ^ n := by
      rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
    have hle := hs_net.card_le_netMaxcard; rw [hcard_s] at hle; exact_mod_cast hle
  calc ENNReal.log 2
      = ExpGrowth.expGrowthSup (fun n ↦ (2 : ℝ≥0∞) ^ n) := ExpGrowth.expGrowthSup_pow.symm
    _ ≤ netEntropyEntourage ⇑(twoSidedShift Bool) Set.univ U :=
        ExpGrowth.expGrowthSup_monotone hcard
    _ ≤ coverEntropy ⇑(twoSidedShift Bool) Set.univ := netEntropyEntourage_le_coverEntropy _ _ hU

/-- **SAP Chaotic Subsystem Theorem**: let $F : D_F \to \mathbb{R}^2$ and $G : D_G \to \mathbb{R}^2$
be continuous on $D_F$ and $D_G$, let $A, B$ be oriented rectangles with $B \subseteq D_G$, and let
$K_0, K_1 \subseteq A \cap D_F$ be disjoint compact sets such that $(K_0, F)$ and $(K_1, F)$ stretch
$A$ to $B$ along paths and $(B, G)$ stretches $B$ to $A$ along paths. Assume $\Phi = G \circ F$ is
injective on $H = (K_0 \cup K_1) \cap F^{-1}(B)$. Put $X_\infty = \mathrm{biInvariantCore}(\Phi, H)$
and $\mathrm{Per} = \{q \in X_\infty \mid \exists k \ge 1, \Phi^k(q) = q\}$. Then
$X = \overline{\mathrm{Per}} \subseteq X_\infty$ is a nonempty compact $\Phi$-invariant subset
such that:
1. $\Phi(X) = X$;
2. $(X, \Phi|_X)$ admits a continuous surjective semiconjugacy $\pi : X \to \{0, 1\}^{\mathbb{Z}}$
   onto the two-sided Bernoulli shift recording the symbolic itinerary between `K₀` (`false`) and
   `K₁` (`true`);
3. the periodic points of $\Phi|_{X_\infty}$ are dense in $X$ and every $k$-periodic symbolic
   sequence lifts across $\pi$ to a $k$-periodic point in $X$;
4. $h_{\mathrm{top}}(\Phi, D) \ge h_{\mathrm{top}}(\Phi, X) \ge \log 2$ for every $D \supseteq X$;
5. there exists a nonempty compact $\Phi$-invariant subsystem $\Lambda \subseteq X$ on which
   $\Phi|_\Lambda$ is semiconjugate onto the two-sided Bernoulli shift with the same `(K₀, K₁)`
   itinerary coding, topologically transitive, and sensitive. -/
theorem exists_chaotic_subsystem_of_stretchesAlongPaths
    {F G : ℝ × ℝ → ℝ × ℝ} {DF DG : Set (ℝ × ℝ)}
    {A B : OrientedRectangle} {K₀ K₁ : Set (ℝ × ℝ)}
    (hDF : ContinuousOn F DF) (hDG : ContinuousOn G DG)
    (hK₀_comp : IsCompact K₀) (hK₁_comp : IsCompact K₁) (hdisj : Disjoint K₀ K₁)
    (hK₀_sub : K₀ ⊆ A.base ∩ DF) (hK₁_sub : K₁ ⊆ A.base ∩ DF)
    (hF₀ : StretchesAlongPaths K₀ F A B) (hF₁ : StretchesAlongPaths K₁ F A B)
    (hB_sub : B.base ⊆ DG) (hG : StretchesAlongPaths B.base G B A)
    (hΦ_inj : Set.InjOn (G ∘ F) ((K₀ ∪ K₁) ∩ F ⁻¹' B.base)) :
    ∃ X ⊆ biInvariantCore (G ∘ F) ((K₀ ∪ K₁) ∩ F ⁻¹' B.base),
      X.Nonempty ∧ IsCompact X ∧
      X = closure {q ∈ biInvariantCore (G ∘ F) ((K₀ ∪ K₁) ∩ F ⁻¹' B.base) |
        ∃ k ≥ 1, (G ∘ F)^[k] q = q} ∧
      ∃ hX : MapsTo (G ∘ F) X X, (G ∘ F) '' X = X ∧
        (∃ π : X → (ℤ → Bool), Continuous π ∧ Function.Surjective π ∧
          (∀ x : X, π ⟨(G ∘ F) x.1, hX x.2⟩ = twoSidedShift Bool (π x)) ∧
          (∀ x : X, (π x 0 = false → x.1 ∈ K₀) ∧ (π x 0 = true → x.1 ∈ K₁)) ∧
          Dense {p : X | p.1 ∈ {q ∈ biInvariantCore (G ∘ F) ((K₀ ∪ K₁) ∩ F ⁻¹' B.base) |
            ∃ k ≥ 1, (G ∘ F)^[k] q = q}} ∧
          (∀ (k : ℕ), 0 < k → ∀ s : ℤ → Bool, Function.IsPeriodicPt (twoSidedShift Bool) k s →
            ∃ p : X, π p = s ∧ Function.IsPeriodicPt (G ∘ F) k p.1)) ∧
        ENNReal.log 2 ≤ coverEntropy (G ∘ F) X ∧
        (∀ D : Set (ℝ × ℝ), X ⊆ D → ENNReal.log 2 ≤ coverEntropy (G ∘ F) D) ∧
        (∃ Λ ⊆ X, Λ.Nonempty ∧ IsCompact Λ ∧
          ∃ hΛ : MapsTo (G ∘ F) Λ Λ, (G ∘ F) '' Λ = Λ ∧
            (∃ πΛ : Λ → (ℤ → Bool), Continuous πΛ ∧ Function.Surjective πΛ ∧
              (∀ x : Λ, πΛ ⟨(G ∘ F) x.1, hΛ x.2⟩ = twoSidedShift Bool (πΛ x)) ∧
              (∀ x : Λ, (πΛ x 0 = false → x.1 ∈ K₀) ∧ (πΛ x 0 = true → x.1 ∈ K₁))) ∧
            IsTopologicallyTransitive (hΛ.restrict (G ∘ F) Λ Λ) ∧
            IsMetricSensitive (hΛ.restrict (G ∘ F) Λ Λ)) := by
  classical
  let Φ : ℝ × ℝ → ℝ × ℝ := G ∘ F
  let M₀ : Set (ℝ × ℝ) := K₀ ∩ F ⁻¹' B.base
  let M₁ : Set (ℝ × ℝ) := K₁ ∩ F ⁻¹' B.base
  let H : Set (ℝ × ℝ) := (K₀ ∪ K₁) ∩ F ⁻¹' B.base
  let X_inf : Set (ℝ × ℝ) := biInvariantCore Φ H
  let Per : Set (ℝ × ℝ) := {q ∈ X_inf | ∃ k ≥ 1, Φ^[k] q = q}
  let X : Set (ℝ × ℝ) := closure Per
  have hH_eq : H = M₀ ∪ M₁ := union_inter_distrib_right K₀ K₁ (F ⁻¹' B.base)
  have hM_disj : Disjoint M₀ M₁ := hdisj.mono inter_subset_left inter_subset_left
  have hM₀_sub_H : M₀ ⊆ H := hH_eq ▸ subset_union_left
  have hM₁_sub_H : M₁ ⊆ H := hH_eq ▸ subset_union_right
  have hM₀_comp : IsCompact M₀ :=
    hK₀_comp.of_isClosed_subset
      ((hDF.mono (hK₀_sub.trans inter_subset_right)).preimage_isClosed_of_isClosed
        hK₀_comp.isClosed B.isClosed) inter_subset_left
  have hM₁_comp : IsCompact M₁ :=
    hK₁_comp.of_isClosed_subset
      ((hDF.mono (hK₁_sub.trans inter_subset_right)).preimage_isClosed_of_isClosed
        hK₁_comp.isClosed B.isClosed) inter_subset_left
  have hH_comp : IsCompact H := hH_eq ▸ hM₀_comp.union hM₁_comp
  have hΦ_cont : ContinuousOn Φ H :=
    hDG.comp (hDF.mono (inter_subset_left.trans
      (union_subset (hK₀_sub.trans inter_subset_right) (hK₁_sub.trans inter_subset_right))))
      fun _ hx ↦ hB_sub hx.2
  have hX_inf_cl : IsClosed X_inf := isClosed_biInvariantCore hH_comp hΦ_cont hΦ_inj
  have hX_inf_comp : IsCompact X_inf := isCompact_biInvariantCore hH_comp hΦ_cont hΦ_inj
  have hX_inf_maps : MapsTo Φ X_inf X_inf := mapsTo_biInvariantCore Φ H
  have hX_inf_img : Φ '' X_inf = X_inf := image_biInvariantCore Φ H
  have hΦ₀ : StretchesAlongPaths M₀ Φ A A := hF₀.comp hG
  have hΦ₁ : StretchesAlongPaths M₁ Φ A A := hF₁.comp hG
  have : CompactSpace X_inf := isCompact_iff_compactSpace.mp hX_inf_comp
  let f_inf_fun : X_inf → X_inf := hX_inf_maps.restrict Φ X_inf X_inf
  have hf_inf_cont : Continuous f_inf_fun :=
    (continuousOn_iff_continuous_domRestrict.mp
      (hΦ_cont.mono (biInvariantCore_subset Φ H))).subtype_mk _
  have hf_inf_bij : Bijective f_inf_fun := by
    refine ⟨fun x y hxy ↦ Subtype.ext (hΦ_inj (biInvariantCore_subset Φ H x.2)
      (biInvariantCore_subset Φ H y.2) (congrArg Subtype.val hxy)), fun y ↦ ?_⟩
    have hy : y.1 ∈ Φ '' X_inf := hX_inf_img.symm ▸ y.2
    obtain ⟨x, hx, hxy⟩ := hy
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  let f_inf : X_inf ≃ₜ X_inf :=
    hf_inf_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f_inf_fun hf_inf_bij)
  have hf_inf_iterate : ∀ (m : ℕ) (x : X_inf), ((⇑f_inf)^[m] x : ℝ × ℝ) = Φ^[m] x.1 := fun m x ↦ by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl
  let π_inf : X_inf → (ℤ → Bool) := fun x n ↦ decide (((f_inf ^ n) x : ℝ × ℝ) ∈ M₁)
  have hπ_inf_cont : Continuous π_inf := continuous_pi fun n ↦ by
    rw [continuous_def]
    intro S _
    rw [← Set.biUnion_of_singleton S, preimage_iUnion₂]
    refine isOpen_biUnion fun b _ ↦ ?_
    have hcomp_eq : (fun x : X_inf ↦ decide (((f_inf ^ n) x : ℝ × ℝ) ∈ M₁)) ⁻¹' {b} =
        if b then ((Subtype.val ∘ ⇑(f_inf ^ n)) ⁻¹' M₀)ᶜ
        else ((Subtype.val ∘ ⇑(f_inf ^ n)) ⁻¹' M₁)ᶜ := by
      ext x
      have hxH : ((f_inf ^ n) x : ℝ × ℝ) ∈ M₀ ∪ M₁ :=
        hH_eq ▸ biInvariantCore_subset Φ H ((f_inf ^ n) x).2
      cases b <;> simp only [mem_preimage, mem_singleton_iff, decide_eq_false_iff_not,
        decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte, mem_compl_iff, Function.comp_apply]
      exact ⟨fun hm₁ hm₀ ↦ disjoint_left.mp hM_disj hm₀ hm₁, fun hnM₀ ↦ hxH.resolve_left hnM₀⟩
    rw [hcomp_eq]
    have hfn_cont : Continuous (Subtype.val ∘ ⇑(f_inf ^ n) : X_inf → ℝ × ℝ) :=
      continuous_subtype_val.comp (f_inf ^ n).continuous
    cases b
    · exact (hM₁_comp.isClosed.preimage hfn_cont).isOpen_compl
    · exact (hM₀_comp.isClosed.preimage hfn_cont).isOpen_compl
  have hπ_inf_semi : ∀ x : X_inf, π_inf (f_inf x) = twoSidedShift Bool (π_inf x) := fun x ↦ by
    funext n; simp only [π_inf, twoSidedShift_apply]
    have hpow : (f_inf ^ n) (f_inf x) = (f_inf ^ (n + 1)) x :=
      calc (f_inf ^ n) (f_inf x) = (f_inf ^ n) ((f_inf ^ (1 : ℤ)) x) := by rw [zpow_one]
        _ = (f_inf ^ (n + 1)) x := (homeomorph_zpow_add_apply f_inf n 1 x).symm
    rw [hpow]
  have hper_lift : ∀ (k : ℕ), 0 < k → ∀ s : ℤ → Bool,
      Function.IsPeriodicPt (twoSidedShift Bool) k s →
      ∃ (p : ℝ × ℝ) (hp : p ∈ X_inf),
        p ∈ Per ∧ π_inf ⟨p, hp⟩ = s ∧ Function.IsPeriodicPt Φ k p := by
    intro k hk s hs_per
    let w : Fin k → Bool := fun i ↦ s (i : ℕ)
    obtain ⟨p, hp_cyl, hp_fix, hp_inf⟩ :=
      exists_periodicPt_mem_cylinderSubset hΦ₀ hΦ₁ hM₀_sub_H hM₁_sub_H hk w
    refine ⟨p, hp_inf, ⟨hp_inf, k, hk, hp_fix⟩, funext fun n ↦ ?_, hp_fix⟩
    have hk_pos : (0 : ℤ) < k := Nat.cast_pos.mpr hk
    have hnonneg : 0 ≤ n % (k : ℤ) := Int.emod_nonneg n hk_pos.ne'
    let r : ℕ := (n % (k : ℤ)).toNat
    have hr_lt : r < k := (Int.toNat_lt hnonneg).mpr (Int.emod_lt_of_pos n hk_pos)
    have hs_zpow := congrFun (homeomorph_zpow_eq_iterate_emod_of_isPeriodicPt hk hs_per n) 0
    rw [twoSidedShift_zpow_apply, twoSidedShift_iterate_apply, zero_add, zero_add] at hs_zpow
    have hfp_per : Function.IsPeriodicPt (⇑f_inf) k ⟨p, hp_inf⟩ :=
      Subtype.ext (by rw [hf_inf_iterate]; exact hp_fix)
    have hfp_zpow :=
      congrArg Subtype.val (homeomorph_zpow_eq_iterate_emod_of_isPeriodicPt hk hfp_per n)
    rw [hf_inf_iterate] at hfp_zpow
    have hr_mem := mem_cylinderSubset_iff.mp hp_cyl ⟨r, hr_lt⟩
    dsimp only [π_inf]; rw [hfp_zpow, show s n = w ⟨r, hr_lt⟩ by simpa [w, r] using hs_zpow]
    cases hw : w ⟨r, hr_lt⟩ <;> simp only [hw, Bool.false_eq_true, ↓reduceIte] at hr_mem ⊢
    · exact decide_eq_false (fun hm₁ ↦ disjoint_left.mp hM_disj hr_mem hm₁)
    · exact decide_eq_true hr_mem
  have hPer_sub : Per ⊆ X_inf := fun _ hp ↦ hp.1
  have hX_sub : X ⊆ X_inf := closure_minimal hPer_sub hX_inf_cl
  have hX_ne : X.Nonempty := by
    let s₀ : ℤ → Bool := fun _ ↦ false
    obtain ⟨p, _, hp_Per, _, _⟩ := hper_lift 1 one_pos s₀ (funext fun _ ↦ rfl)
    exact ⟨p, subset_closure hp_Per⟩
  have hX_comp : IsCompact X := hX_inf_comp.of_isClosed_subset isClosed_closure hX_sub
  have hPer_img : Φ '' Per = Per := by
    ext q; constructor
    · rintro ⟨p, ⟨hp_inf, k, hk, hp_fix⟩, rfl⟩
      refine ⟨hX_inf_maps hp_inf, k, hk, ?_⟩
      rw [← Function.iterate_succ_apply Φ k p, Function.iterate_succ_apply' Φ k p, hp_fix]
    · rintro ⟨hq_inf, k, hk, hq_fix⟩
      let q' : ℝ × ℝ := (f_inf.symm ⟨q, hq_inf⟩ : ℝ × ℝ)
      have hq'_inf : q' ∈ X_inf := (f_inf.symm ⟨q, hq_inf⟩).2
      have hΦq' : Φ q' = q := congrArg Subtype.val (f_inf.apply_symm_apply ⟨q, hq_inf⟩)
      have hfix_q' : Φ^[k] q' = q' := by
        have hstep : Φ (Φ^[k] q') = Φ q' := by
          rw [← Function.iterate_succ_apply' Φ k q', Function.iterate_succ_apply, hΦq', hq_fix]
        exact hΦ_inj (biInvariantCore_subset Φ H (hX_inf_maps.iterate k hq'_inf))
          (biInvariantCore_subset Φ H hq'_inf) hstep
      exact ⟨q', ⟨hq'_inf, k, hk, hfix_q'⟩, hΦq'⟩
  let Per_sub : Set X_inf := Subtype.val ⁻¹' Per
  have hPer_sub_img : f_inf '' Per_sub = Per_sub := by
    ext ⟨q, hq_inf⟩; simp only [mem_image, mem_preimage, Per_sub]
    constructor
    · rintro ⟨⟨p, hp_inf⟩, hp_Per, hpq⟩
      have hval : Φ p = q := congrArg Subtype.val hpq
      rw [← hval]
      exact hPer_img ▸ mem_image_of_mem Φ hp_Per
    · intro hq_Per
      obtain ⟨p, hp_Per, hpq⟩ := hPer_img.symm ▸ hq_Per
      exact ⟨⟨p, hPer_sub hp_Per⟩, hp_Per, Subtype.ext hpq⟩
  have hX_eq_val_closure : X = Subtype.val '' closure Per_sub := by
    refine Subset.antisymm ?_ ?_
    · refine closure_minimal ?_ (isClosed_closure.isCompact.image continuous_subtype_val).isClosed
      exact fun p hp_Per ↦ ⟨⟨p, hPer_sub hp_Per⟩, subset_closure hp_Per, rfl⟩
    · refine (image_closure_subset_closure_image continuous_subtype_val).trans (closure_mono ?_)
      rintro _ ⟨⟨p, _⟩, hp_Per, rfl⟩; exact hp_Per
  have hX_img : Φ '' X = X := by
    calc Φ '' X = Φ '' (Subtype.val '' closure Per_sub) := by rw [hX_eq_val_closure]
      _ = Subtype.val '' (f_inf '' closure Per_sub) := by
          ext q; simp only [mem_image, exists_exists_and_eq_and]; rfl
      _ = Subtype.val '' closure (f_inf '' Per_sub) := by rw [f_inf.image_closure]
      _ = X := by rw [hPer_sub_img, ← hX_eq_val_closure]
  have hX_maps : MapsTo Φ X X := fun _ hx ↦ hX_img ▸ mem_image_of_mem Φ hx
  let π : X → (ℤ → Bool) := fun x ↦ π_inf ⟨x.1, hX_sub x.2⟩
  have hπ_cont : Continuous π := hπ_inf_cont.comp (continuous_subtype_val.subtype_mk _)
  have hπ_semi : ∀ x : X, π ⟨Φ x.1, hX_maps x.2⟩ = twoSidedShift Bool (π x) := fun x ↦
    hπ_inf_semi ⟨x.1, hX_sub x.2⟩
  have hX_dense : Dense {p : X | p.1 ∈ Per} := by
    refine dense_iff_inter_open.mpr fun U hU ⟨x, hxU⟩ ↦ ?_
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨q, hqV, hqPer⟩ := mem_closure_iff.mp x.2 V hV hxU
    exact ⟨⟨q, subset_closure hqPer⟩, hqV, hqPer⟩
  have hX_per_lift : ∀ (k : ℕ), 0 < k → ∀ s : ℤ → Bool,
      Function.IsPeriodicPt (twoSidedShift Bool) k s →
      ∃ p : X, π p = s ∧ Function.IsPeriodicPt Φ k p.1 := by
    intro k hk s hs_per
    obtain ⟨p, _, hp_Per, hpi, hp_fix⟩ := hper_lift k hk s hs_per
    exact ⟨⟨p, subset_closure hp_Per⟩, hpi, hp_fix⟩
  have hπ_surj : Function.Surjective π := by
    have : CompactSpace X := isCompact_iff_compactSpace.mp hX_comp
    have hcl : IsClosed (π '' Set.univ) := (isCompact_univ.image hπ_cont).isClosed
    have hsub : Function.periodicPts ⇑(twoSidedShift Bool) ⊆ π '' Set.univ := by
      rintro s ⟨k, hk, hs_per⟩
      obtain ⟨p, rfl, _⟩ := hX_per_lift k hk s hs_per
      exact mem_image_of_mem π (mem_univ p)
    have huniv : π '' Set.univ = Set.univ := by
      rw [← hcl.closure_eq]
      exact Subset.antisymm (subset_univ _)
        ((dense_periodicPts_twoSidedShift Bool).closure_eq ▸ closure_mono hsub)
    exact range_eq_univ.mp (by rwa [← image_univ])
  have h_ent_X : ENNReal.log 2 ≤ coverEntropy Φ X := by
    let _ : UniformSpace Bool := ⊥
    have : CompactSpace X := isCompact_iff_compactSpace.mp hX_comp
    have hπ_uc : UniformContinuous π := CompactSpace.uniformContinuous_of_continuous hπ_cont
    have hsemi_res : Function.Semiconj π (hX_maps.restrict Φ X X) ⇑(twoSidedShift Bool) := hπ_semi
    have hle := coverEntropy_image_le_of_uniformContinuous hsemi_res hπ_uc Set.univ
    rw [image_univ, hπ_surj.range_eq, coverEntropy_restrict hX_maps] at hle
    exact log_two_le_coverEntropy_twoSidedShift_bool.trans hle
  have h_ent_D : ∀ D : Set (ℝ × ℝ), X ⊆ D → ENNReal.log 2 ≤ coverEntropy Φ D := fun D hXD ↦
    h_ent_X.trans (coverEntropy_monotone Φ hXD)
  let _ : MetricSpace (ℤ → Bool) := twoSidedShiftMetricSpace Bool
  obtain ⟨Λ, hΛ_ne, hΛ_comp, hΛ_sub, hΛ_maps, hΛ_img, hπΛ_surj_set, hΛ_tr, hΛ_sens⟩ :=
    exists_compact_invariant_isTopologicallyTransitive_isMetricSensitive_of_semiconj
      hX_comp (hΦ_cont.mono (hX_sub.trans (biInvariantCore_subset Φ H)))
      (hΦ_inj.mono (hX_sub.trans (biInvariantCore_subset Φ H))) hX_img
      hπ_cont hπ_surj hπ_semi (isTopologicallyTransitive_twoSidedShift Bool)
      (isMetricSensitive_twoSidedShift Bool)
  let πΛ : Λ → (ℤ → Bool) := fun y ↦ π ⟨y.1, hΛ_sub y.2⟩
  have hπΛ_cont : Continuous πΛ := hπ_cont.comp (continuous_subtype_val.subtype_mk _)
  have hπΛ_surj : Function.Surjective πΛ := fun s ↦ by
    have hs : s ∈ π '' {x : X | x.1 ∈ Λ} := hπΛ_surj_set.symm ▸ mem_univ s
    rcases hs with ⟨x, hxΛ, rfl⟩
    exact ⟨⟨x.1, hxΛ⟩, rfl⟩
  have hπΛ_semi : ∀ y : Λ, πΛ ⟨Φ y.1, hΛ_maps y.2⟩ = twoSidedShift Bool (πΛ y) := fun y ↦
    hπ_semi ⟨y.1, hΛ_sub y.2⟩
  have hπ_itin : ∀ x : X, (π x 0 = false → x.1 ∈ K₀) ∧ (π x 0 = true → x.1 ∈ K₁) := fun x ↦ by
    have hxH : x.1 ∈ M₀ ∪ M₁ := hH_eq ▸ biInvariantCore_subset Φ H (hX_sub x.2)
    have h0 : π x 0 = decide (x.1 ∈ M₁) := by
      dsimp only [π, π_inf]
      rw [zpow_zero]; rfl
    rw [h0]
    exact ⟨fun hf ↦ (hxH.resolve_right (decide_eq_false_iff_not.mp hf)).1,
      fun ht ↦ (decide_eq_true_iff.mp ht).1⟩
  have hπΛ_itin : ∀ y : Λ, (πΛ y 0 = false → y.1 ∈ K₀) ∧ (πΛ y 0 = true → y.1 ∈ K₁) := fun y ↦
    hπ_itin ⟨y.1, hΛ_sub y.2⟩
  exact ⟨X, hX_sub, hX_ne, hX_comp, rfl, hX_maps, hX_img,
    ⟨π, hπ_cont, hπ_surj, hπ_semi, hπ_itin, hX_dense, hX_per_lift⟩,
    h_ent_X, h_ent_D,
    ⟨Λ, hΛ_sub, hΛ_ne, hΛ_comp, hΛ_maps, hΛ_img, ⟨πΛ, hπΛ_cont, hπΛ_surj, hπΛ_semi, hπΛ_itin⟩,
      hΛ_tr, hΛ_sens⟩⟩

end ChaoticSubsystem

section Examples

/-- Continuous planar horseshoe map on $\mathbb{R}^2$ mapping $[1 / 8, 3 / 8] \times [0, 1]$
affinely onto $[0, 1] \times [1 / 8, 3 / 8]$ and $[5 / 8, 7 / 8] \times [0, 1]$ affinely onto
$[0, 1] \times [5 / 8, 7 / 8]$, with piecewise-affine interpolation on $[3 / 8, 5 / 8]$. -/
noncomputable def horseshoeMap (p : ℝ × ℝ) : ℝ × ℝ :=
  (if p.1 ≤ 3 / 8 then 4 * p.1 - 1 / 2
   else if p.1 ≤ 5 / 8 then 1 - 4 * (p.1 - 3 / 8)
   else 4 * p.1 - 5 / 2,
   if p.1 ≤ 3 / 8 then p.2 / 4 + 1 / 8
   else if p.1 ≤ 5 / 8 then p.2 / 4 + 1 / 8 + 2 * (p.1 - 3 / 8)
   else p.2 / 4 + 5 / 8)

/-- Definitional unfolding of `PaperLib.Dynamics.horseshoeMap`. -/
lemma horseshoeMap_def (p : ℝ × ℝ) :
    horseshoeMap p =
      (if p.1 ≤ 3 / 8 then 4 * p.1 - 1 / 2
       else if p.1 ≤ 5 / 8 then 1 - 4 * (p.1 - 3 / 8)
       else 4 * p.1 - 5 / 2,
       if p.1 ≤ 3 / 8 then p.2 / 4 + 1 / 8
       else if p.1 ≤ 5 / 8 then p.2 / 4 + 1 / 8 + 2 * (p.1 - 3 / 8)
       else p.2 / 4 + 5 / 8) := by rfl

/-- Left-strip evaluation of `PaperLib.Dynamics.horseshoeMap`. -/
lemma horseshoeMap_eq_left {p : ℝ × ℝ} (hp : p.1 ≤ 3 / 8) :
    horseshoeMap p = (4 * p.1 - 1 / 2, p.2 / 4 + 1 / 8) := by simp [horseshoeMap, hp]

/-- Right-strip evaluation of `PaperLib.Dynamics.horseshoeMap`. -/
lemma horseshoeMap_eq_right {p : ℝ × ℝ} (hp : 5 / 8 ≤ p.1) :
    horseshoeMap p = (4 * p.1 - 5 / 2, p.2 / 4 + 5 / 8) := by
  dsimp only [horseshoeMap]
  rcases eq_or_lt_of_le hp with heq | hlt
  · ext <;> dsimp only
    · rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]; linarith
    · rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]; linarith
  · ext <;> dsimp only
    · rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
    · rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]

/-- Global continuity of `PaperLib.Dynamics.horseshoeMap` on `ℝ × ℝ`. -/
@[fun_prop]
theorem horseshoeMap_continuous : Continuous horseshoeMap := by
  have h1_mid : Continuous (fun p : ℝ × ℝ ↦
      if p.1 ≤ 5 / 8 then 1 - 4 * (p.1 - 3 / 8) else 4 * p.1 - 5 / 2) :=
    Continuous.if_le (by fun_prop) (by fun_prop) continuous_fst continuous_const
      fun _ _ ↦ by linarith
  have h1 : Continuous (fun p : ℝ × ℝ ↦ if p.1 ≤ 3 / 8 then 4 * p.1 - 1 / 2
      else if p.1 ≤ 5 / 8 then 1 - 4 * (p.1 - 3 / 8) else 4 * p.1 - 5 / 2) :=
    Continuous.if_le (by fun_prop) h1_mid continuous_fst continuous_const fun p _ ↦ by
      rw [ite_eq_left (by linarith : p.1 ≤ 5 / 8)]; linarith
  have h2_mid : Continuous (fun p : ℝ × ℝ ↦
      if p.1 ≤ 5 / 8 then p.2 / 4 + 1 / 8 + 2 * (p.1 - 3 / 8) else p.2 / 4 + 5 / 8) :=
    Continuous.if_le (by fun_prop) (by fun_prop) continuous_fst continuous_const
      fun _ _ ↦ by linarith
  have h2 : Continuous (fun p : ℝ × ℝ ↦ if p.1 ≤ 3 / 8 then p.2 / 4 + 1 / 8
      else if p.1 ≤ 5 / 8 then p.2 / 4 + 1 / 8 + 2 * (p.1 - 3 / 8) else p.2 / 4 + 5 / 8) :=
    Continuous.if_le (by fun_prop) h2_mid continuous_fst continuous_const fun p _ ↦ by
      rw [ite_eq_left (by linarith : p.1 ≤ 5 / 8)]; linarith
  exact h1.prodMk h2

/-- Planar horseshoe example: `horseshoeMap` on `unitSquareRectangle` with
`K₀ = [1 / 8, 3 / 8] × [0, 1]`, `K₁ = [5 / 8, 7 / 8] × [0, 1]`, and `G = id` satisfies every
hypothesis of `exists_chaotic_subsystem_of_stretchesAlongPaths`, producing a chaotic subsystem with
entropy `≥ ENNReal.log 2` and a topologically transitive, sensitive minimal factor subsystem. -/
private theorem exists_chaotic_subsystem_horseshoeMap :
    let K₀ : Set (ℝ × ℝ) := Icc (1 / 8 : ℝ) (3 / 8) ×ˢ Icc (0 : ℝ) 1
    let K₁ : Set (ℝ × ℝ) := Icc (5 / 8 : ℝ) (7 / 8) ×ˢ Icc (0 : ℝ) 1
    ContinuousOn horseshoeMap planarUnitSquare ∧
      ContinuousOn (id : ℝ × ℝ → ℝ × ℝ) planarUnitSquare ∧
      IsCompact K₀ ∧ IsCompact K₁ ∧ Disjoint K₀ K₁ ∧
      K₀ ⊆ unitSquareRectangle.base ∩ planarUnitSquare ∧
      K₁ ⊆ unitSquareRectangle.base ∩ planarUnitSquare ∧
      StretchesAlongPaths K₀ horseshoeMap unitSquareRectangle unitSquareRectangle ∧
      StretchesAlongPaths K₁ horseshoeMap unitSquareRectangle unitSquareRectangle ∧
      unitSquareRectangle.base ⊆ planarUnitSquare ∧
      StretchesAlongPaths unitSquareRectangle.base id unitSquareRectangle unitSquareRectangle ∧
      Set.InjOn (id ∘ horseshoeMap) ((K₀ ∪ K₁) ∩ horseshoeMap ⁻¹' unitSquareRectangle.base) ∧
      ∃ X ⊆ biInvariantCore (id ∘ horseshoeMap)
          ((K₀ ∪ K₁) ∩ horseshoeMap ⁻¹' unitSquareRectangle.base),
        X.Nonempty ∧ IsCompact X ∧ ENNReal.log 2 ≤ coverEntropy (id ∘ horseshoeMap) X ∧
        (∃ Λ ⊆ X, Λ.Nonempty ∧ IsCompact Λ ∧ ∃ hΛ : MapsTo (id ∘ horseshoeMap) Λ Λ,
          IsTopologicallyTransitive (hΛ.restrict (id ∘ horseshoeMap) Λ Λ) ∧
          IsMetricSensitive (hΛ.restrict (id ∘ horseshoeMap) Λ Λ)) := by
  let K₀ : Set (ℝ × ℝ) := Icc (1 / 8 : ℝ) (3 / 8) ×ˢ Icc (0 : ℝ) 1
  let K₁ : Set (ℝ × ℝ) := Icc (5 / 8 : ℝ) (7 / 8) ×ˢ Icc (0 : ℝ) 1
  have hcont := horseshoeMap_continuous.continuousOn (s := planarUnitSquare)
  have hdisj : Disjoint K₀ K₁ := disjoint_left.mpr fun _ hp₀ hp₁ ↦ by linarith [hp₀.1.2, hp₁.1.1]
  have hK₀_sub : K₀ ⊆ unitSquareRectangle.base ∩ planarUnitSquare := fun _ hp ↦
    let hsq := mem_planarUnitSquare_iff.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2], hp.2⟩
    ⟨hsq, hsq⟩
  have hK₁_sub : K₁ ⊆ unitSquareRectangle.base ∩ planarUnitSquare := fun _ hp ↦
    let hsq := mem_planarUnitSquare_iff.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2], hp.2⟩
    ⟨hsq, hsq⟩
  have hF₀ : StretchesAlongPaths K₀ horseshoeMap unitSquareRectangle unitSquareRectangle := by
    refine stretchesAlongPaths_unitSquare_slab (by norm_num) (by norm_num) (by norm_num)
      horseshoeMap_continuous.continuousOn (fun _ hp ↦ ?_) (Or.inl fun _ _ ↦ ?_)
    · rw [horseshoeMap_eq_left hp.1.2]; exact mem_planarUnitSquare_iff.mpr
        ⟨by linarith [hp.1.1], by linarith [hp.1.2], by linarith [hp.2.1], by linarith [hp.2.2]⟩
    · exact ⟨by rw [horseshoeMap_eq_left (by norm_num)]; norm_num,
        by rw [horseshoeMap_eq_left (by norm_num)]; norm_num⟩
  have hF₁ : StretchesAlongPaths K₁ horseshoeMap unitSquareRectangle unitSquareRectangle := by
    refine stretchesAlongPaths_unitSquare_slab (by norm_num) (by norm_num) (by norm_num)
      horseshoeMap_continuous.continuousOn (fun _ hp ↦ ?_) (Or.inl fun _ _ ↦ ?_)
    · rw [horseshoeMap_eq_right hp.1.1]; exact mem_planarUnitSquare_iff.mpr
        ⟨by linarith [hp.1.1], by linarith [hp.1.2], by linarith [hp.2.1], by linarith [hp.2.2]⟩
    · exact ⟨by rw [horseshoeMap_eq_right (by norm_num)]; norm_num,
        by rw [horseshoeMap_eq_right (by norm_num)]; norm_num⟩
  have hG := StretchesAlongPaths.refl unitSquareRectangle
  have hΦ_inj :
      Set.InjOn (id ∘ horseshoeMap) ((K₀ ∪ K₁) ∩ horseshoeMap ⁻¹' unitSquareRectangle.base) := by
    rintro p ⟨hp, _⟩ q ⟨hq, _⟩ hpq
    change horseshoeMap p = horseshoeMap q at hpq
    rcases hp with hp₀ | hp₁ <;> rcases hq with hq₀ | hq₁
    · rw [horseshoeMap_eq_left hp₀.1.2, horseshoeMap_eq_left hq₀.1.2] at hpq
      exact Prod.ext (by linarith [congrArg Prod.fst hpq]) (by linarith [congrArg Prod.snd hpq])
    · rw [horseshoeMap_eq_left hp₀.1.2, horseshoeMap_eq_right hq₁.1.1] at hpq
      exfalso; linarith [congrArg Prod.snd hpq, hp₀.2.2, hq₁.2.1]
    · rw [horseshoeMap_eq_right hp₁.1.1, horseshoeMap_eq_left hq₀.1.2] at hpq
      exfalso; linarith [congrArg Prod.snd hpq, hp₁.2.1, hq₀.2.2]
    · rw [horseshoeMap_eq_right hp₁.1.1, horseshoeMap_eq_right hq₁.1.1] at hpq
      exact Prod.ext (by linarith [congrArg Prod.fst hpq]) (by linarith [congrArg Prod.snd hpq])
  obtain ⟨X, hX_sub, hX_ne, hX_comp, _, _, _, _, h_ent_X, _,
      Λ, hΛ_sub, hΛ_ne, hΛ_comp, hΛ_maps, _, _, hΛ_tr, hΛ_sens⟩ :=
    exists_chaotic_subsystem_of_stretchesAlongPaths hcont continuousOn_id
      (isCompact_Icc.prod isCompact_Icc) (isCompact_Icc.prod isCompact_Icc) hdisj
      hK₀_sub hK₁_sub hF₀ hF₁ Subset.rfl hG hΦ_inj
  exact ⟨hcont, continuousOn_id, isCompact_Icc.prod isCompact_Icc,
    isCompact_Icc.prod isCompact_Icc, hdisj, hK₀_sub, hK₁_sub, hF₀, hF₁, Subset.rfl, hG,
    hΦ_inj, X, hX_sub, hX_ne, hX_comp, h_ent_X, Λ, hΛ_sub, hΛ_ne, hΛ_comp,
    hΛ_maps, hΛ_tr, hΛ_sens⟩

/-- Sharpness example for omitting the second branch `K₁`: `F (x, y) = (2 * x - 1 / 2, y / 2 +
1 / 4)` on `K₀ = [1 / 4, 3 / 4] × [0, 1]` with `G = id` satisfies the single-branch SAP and
injectivity hypotheses, yet its bi-invariant core collapses to `{(1 / 2, 1 / 2)}`, with zero
entropy (`< ENNReal.log 2`), no surjection onto `ℤ → Bool`, and no sensitive subsystem. -/
theorem sharpness_single_branch_biInvariantCore_eq_singleton :
    let F : ℝ × ℝ → ℝ × ℝ := fun q ↦ (2 * q.1 - 1 / 2, q.2 / 2 + 1 / 4)
    let K₀ : Set (ℝ × ℝ) := Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Icc (0 : ℝ) 1
    let X_inf : Set (ℝ × ℝ) := biInvariantCore (id ∘ F) (K₀ ∩ F ⁻¹' unitSquareRectangle.base)
    StretchesAlongPaths K₀ F unitSquareRectangle unitSquareRectangle ∧
      StretchesAlongPaths unitSquareRectangle.base id unitSquareRectangle unitSquareRectangle ∧
      Set.InjOn (id ∘ F) (K₀ ∩ F ⁻¹' unitSquareRectangle.base) ∧
      X_inf = {(1 / 2, 1 / 2)} ∧
      coverEntropy (id ∘ F) X_inf = 0 ∧
      coverEntropy (id ∘ F) X_inf < ENNReal.log 2 ∧
      (∀ π : X_inf → (ℤ → Bool), ¬ Function.Surjective π) ∧
      (∀ Λ ⊆ X_inf, Λ.Nonempty → ∀ hΛ : MapsTo (id ∘ F) Λ Λ,
        ¬ IsMetricSensitive (hΛ.restrict (id ∘ F) Λ Λ)) := by
  let F : ℝ × ℝ → ℝ × ℝ := fun q ↦ (2 * q.1 - 1 / 2, q.2 / 2 + 1 / 4)
  let K₀ : Set (ℝ × ℝ) := Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Icc (0 : ℝ) 1
  let H : Set (ℝ × ℝ) := K₀ ∩ F ⁻¹' unitSquareRectangle.base
  let X_inf : Set (ℝ × ℝ) := biInvariantCore (id ∘ F) H
  have hInj : Set.InjOn (id ∘ F) H := fun p _ q _ hpq ↦ by
    have h1 := congrArg Prod.fst hpq; have h2 := congrArg Prod.snd hpq
    dsimp only [Function.comp_apply, id_eq, F] at h1 h2
    exact Prod.ext (by linarith) (by linarith)
  have hcore : X_inf = {(1 / 2, 1 / 2)} := by
    ext p; simp only [X_inf, mem_biInvariantCore_iff, mem_singleton_iff]
    constructor
    · rintro ⟨s, rfl, hs⟩
      have hs_fwd : ∀ m : ℕ, (s (m : ℤ)).1 - 1 / 2 = (2 : ℝ) ^ m * ((s 0).1 - 1 / 2) := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih =>
          have hstep := congrArg Prod.fst (hs m).2
          change 2 * (s m).1 - 1 / 2 = (s ((m : ℤ) + 1)).1 at hstep
          rw [show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by omega, ← hstep, pow_succ']; linarith
      have hx_le : ∀ m : ℕ, |(s 0).1 - 1 / 2| ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m := fun m ↦ by
        have hm := (hs m).1.1.1
        have hbd : |(s (m : ℤ)).1 - 1 / 2| ≤ 1 / 4 :=
          abs_le.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩
        rw [hs_fwd m, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)] at hbd
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        calc |(s 0).1 - 1 / 2| = ((2 : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m * |(s 0).1 - 1 / 2|) := by
              field_simp [h2pos.ne']
          _ ≤ ((2 : ℝ) ^ m)⁻¹ * (1 / 4) := mul_le_mul_of_nonneg_left hbd (by positivity)
          _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m := by
              rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, inv_pow, mul_comm]
      have htend : ∀ c : ℝ,
          Filter.Tendsto (fun m : ℕ ↦ c * (1 / 2 : ℝ) ^ m) Filter.atTop (𝓝 0) := fun c ↦ by
        simpa only [mul_zero] using Filter.Tendsto.const_mul c
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      have hx_eq : (s 0).1 = 1 / 2 := sub_eq_zero.mp (abs_nonpos_iff.mp
        (ge_of_tendsto (htend (1 / 4)) (Filter.Eventually.of_forall hx_le)))
      have hs_bwd : ∀ m : ℕ, (s 0).2 - 1 / 2 = (1 / 2 : ℝ) ^ m * ((s (-(m : ℤ))).2 - 1 / 2) :=
        fun m ↦ by
          induction m with
          | zero => simp
          | succ m ih =>
            have hstep := congrArg Prod.snd (hs (-((m + 1 : ℕ) : ℤ))).2
            change (s (-((m + 1 : ℕ) : ℤ))).2 / 2 + 1 / 4 =
              (s (-((m + 1 : ℕ) : ℤ) + 1)).2 at hstep
            rw [show -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) by omega] at hstep
            rw [ih, ← hstep, pow_succ']; ring
      have hy_le : ∀ m : ℕ, |(s 0).2 - 1 / 2| ≤ (1 / 2 : ℝ) * (1 / 2) ^ m := fun m ↦ by
        have hm := (hs (-(m : ℤ))).1.1.2
        have hbd : |(s (-(m : ℤ))).2 - 1 / 2| ≤ 1 / 2 :=
          abs_le.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩
        rw [hs_bwd m, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ m)]
        linarith [mul_le_mul_of_nonneg_left hbd (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m)]
      have hy_eq : (s 0).2 = 1 / 2 := sub_eq_zero.mp (abs_nonpos_iff.mp
        (ge_of_tendsto (htend (1 / 2)) (Filter.Eventually.of_forall hy_le)))
      exact Prod.ext hx_eq hy_eq
    · rintro rfl
      refine ⟨fun _ ↦ (1 / 2, 1 / 2), rfl, fun _ ↦
        ⟨⟨⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩,
          mem_planarUnitSquare_iff.mpr (by norm_num)⟩, by ext <;> norm_num⟩⟩
  have h_ent : coverEntropy (id ∘ F) X_inf = 0 := by rw [hcore]; exact coverEntropy_singleton _ _
  have h_lt : coverEntropy (id ∘ F) X_inf < ENNReal.log 2 := by
    rw [h_ent]; exact ENNReal.zero_lt_log_iff.mpr (by norm_num)
  have h_nosurj : ∀ π : X_inf → (ℤ → Bool), ¬ Function.Surjective π := fun π hsurj ↦ by
    obtain ⟨a, ha⟩ := hsurj (fun _ ↦ false); obtain ⟨b, hb⟩ := hsurj (fun _ ↦ true)
    have ha_eq : (a : ℝ × ℝ) = (1 / 2, 1 / 2) := by simpa [hcore] using a.2
    have hb_eq : (b : ℝ × ℝ) = (1 / 2, 1 / 2) := by simpa [hcore] using b.2
    have hab : a = b := Subtype.ext (ha_eq.trans hb_eq.symm)
    exact Bool.false_ne_true (congrFun (ha.symm.trans ((congrArg π hab).trans hb)) 0)
  have h_nosens : ∀ Λ ⊆ X_inf, Λ.Nonempty → ∀ hΛ : MapsTo (id ∘ F) Λ Λ,
      ¬ IsMetricSensitive (hΛ.restrict (id ∘ F) Λ Λ) := fun Λ hΛ_sub ⟨x₀, hx₀⟩ hΛ hsens ↦ by
    obtain ⟨δ, hδ, hs⟩ := hsens; obtain ⟨y, _, n, hn⟩ := hs ⟨x₀, hx₀⟩ 1 one_pos
    have hy0 : (y : ℝ × ℝ) = (1 / 2, 1 / 2) := by simpa [hcore] using hΛ_sub y.2
    have hx0' : x₀ = (1 / 2, 1 / 2) := by simpa [hcore] using hΛ_sub hx₀
    have hy_eq : y = ⟨x₀, hx₀⟩ := Subtype.ext (hy0.trans hx0'.symm)
    rw [hy_eq, dist_self] at hn; exact lt_irrefl _ (hδ.trans hn)
  have hF_sap : StretchesAlongPaths K₀ F unitSquareRectangle unitSquareRectangle :=
    stretchesAlongPaths_unitSquare_slab (by norm_num) (by norm_num) (by norm_num)
      (Continuous.continuousOn (by fun_prop))
      (fun _ hp ↦ mem_planarUnitSquare_iff.mpr
        ⟨by dsimp only [F]; linarith [hp.1.1], by dsimp only [F]; linarith [hp.1.2],
         by dsimp only [F]; linarith [hp.2.1], by dsimp only [F]; linarith [hp.2.2]⟩)
      (Or.inl fun _ _ ↦ ⟨by dsimp only [F]; norm_num, by dsimp only [F]; norm_num⟩)
  exact ⟨hF_sap, StretchesAlongPaths.refl unitSquareRectangle, hInj, hcore, h_ent, h_lt, h_nosurj,
    h_nosens⟩

end Examples

end PaperLib.Dynamics
