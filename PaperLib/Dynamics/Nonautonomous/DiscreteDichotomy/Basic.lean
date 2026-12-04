module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Module.Complemented
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Module.Equiv.Prod

/-!
# Integer-Indexed Linear Evolution Families and Exponential Dichotomies

Foundational theory for integer-indexed linear difference equations `x_{n+1} = A_n x_n` on normed
and Banach spaces over a nontrivially normed field `𝕜`:
1. Closed algebraic complements (`PaperLib.Submodule.HasClosedComplement`), Banach
   `ClosedComplemented` equivalence, Hilbert orthogonal complements, and finite-dimensional
   supplements.
2. `PaperLib.Dynamics.stepDomain`, forward evolution `PaperLib.Dynamics.intEvol`, unit inverses
   `PaperLib.Dynamics.clmInv`, and two-sided groupoid evolution `PaperLib.Dynamics.intEvolInv`.
3. Kernel-restriction isomorphisms `PaperLib.Dynamics.IsIntKerIso`, backward evolution
   `PaperLib.Dynamics.intEvolBack`, and exponential dichotomies
   `PaperLib.Dynamics.HasIntExpDichotomyWith`, `HasIntExpDichotomyRel`, and `HasIntExpDichotomy`
   (monotonicity, congruence, topological conjugacy, and block-diagonal product stability).
4. Bounded-orbit subspaces `PaperLib.Dynamics.intStableSubspace` and
   `PaperLib.Dynamics.intUnstableSubspace`, range/kernel characterizations, fixed-point and
   compact-operator obstructions, and witnesses.

## Main declarations

- `PaperLib.Submodule.HasClosedComplement`,
  `PaperLib.Submodule.closedComplemented_iff_isClosed_and_hasClosedComplement`,
  `PaperLib.IsClosed.hasClosedComplement_hilbert`,
  `PaperLib.Submodule.hasClosedComplement_of_sup_eq_top_of_finiteDimensional`.
- `PaperLib.Dynamics.stepDomain`, `PaperLib.Dynamics.intEvol`, `PaperLib.Dynamics.intEvolInv`,
  `PaperLib.Dynamics.clmEquivOfIsUnit`, `PaperLib.Dynamics.clmInv`,
  `PaperLib.Dynamics.eq_intEvol_apply_of_ordConnected`,
  `PaperLib.Dynamics.intEvolInv_comp_of_ordConnected`.
- `PaperLib.Dynamics.IsIntKerIso`, `PaperLib.Dynamics.isIntKerIso_iff_bijOn`,
  `PaperLib.Dynamics.intEvolBack`, `PaperLib.Dynamics.intEvol_comp_intEvolBack`,
  `PaperLib.Dynamics.intEvolBack_comp_intEvol_sub_proj`, `PaperLib.Dynamics.intEvolBack_comp`,
  `PaperLib.Dynamics.intEvolBack_eq_clmInv_comp`.
- `PaperLib.Dynamics.HasIntExpDichotomyWith`, `PaperLib.Dynamics.HasIntExpDichotomyRel`,
  `PaperLib.Dynamics.HasIntExpDichotomy`,
  `PaperLib.Dynamics.HasIntExpDichotomyWith.rank_ker_proj_eq`,
  `PaperLib.Dynamics.HasIntExpDichotomyWith.conj`,
  `PaperLib.Dynamics.HasIntExpDichotomyWith.prodMap`.
- `PaperLib.Dynamics.intStableSubspace`, `PaperLib.Dynamics.intUnstableSubspace`,
  `PaperLib.Dynamics.range_proj_eq_intStableSubspace`,
  `PaperLib.Dynamics.ker_proj_eq_intUnstableSubspace`,
  `PaperLib.Dynamics.eq_zero_of_bdd_homog_le`, `PaperLib.Dynamics.eq_zero_of_bdd_homog_univ`,
  `PaperLib.Dynamics.not_hasIntExpDichotomy_of_fixedPoint`,
  `PaperLib.Dynamics.finiteDimensional_ker_proj_zero_of_isCompactOperator`,
  `PaperLib.Dynamics.hasIntExpDichotomy_half_id`, `PaperLib.Dynamics.hasIntExpDichotomy_two_id`,
  `PaperLib.Dynamics.not_hasIntExpDichotomy_id`.
-/

public section
open Filter Topology

/-! ### 1. Closed algebraic complements -/

namespace PaperLib.Submodule
section General
variable {𝕜 : Type*} [Ring 𝕜] {X : Type*} [TopologicalSpace X] [AddCommGroup X] [Module 𝕜 X]
/-- A submodule `S` of a topological module `X` has a *closed complement* if there exists a closed
submodule `Z` that is an algebraic complement of `S`. -/
@[expose] def HasClosedComplement (S : _root_.Submodule 𝕜 X) : Prop :=
  ∃ Z : _root_.Submodule 𝕜 X, IsClosed (Z : Set X) ∧ IsCompl S Z
lemma hasClosedComplement_def (S : _root_.Submodule 𝕜 X) :
    HasClosedComplement S ↔ ∃ Z : _root_.Submodule 𝕜 X, IsClosed (Z : Set X) ∧ IsCompl S Z :=
  Iff.rfl
@[grind =] lemma hasClosedComplement_iff {S : _root_.Submodule 𝕜 X} :
    HasClosedComplement S ↔ ∃ Z : _root_.Submodule 𝕜 X, IsClosed (Z : Set X) ∧ IsCompl S Z :=
  Iff.rfl
/-- The bottom submodule has `⊤` as a closed complement. -/
lemma hasClosedComplement_bot : HasClosedComplement (⊥ : _root_.Submodule 𝕜 X) :=
  ⟨⊤, isClosed_univ, isCompl_bot_top⟩
/-- The top submodule has `⊥` as a closed complement when `X` is `T1Space`. -/
lemma hasClosedComplement_top [T1Space X] : HasClosedComplement (⊤ : _root_.Submodule 𝕜 X) :=
  ⟨⊥, isClosed_singleton, isCompl_top_bot⟩
end General

section Banach
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {X : Type*} [NormedAddCommGroup X]
  [NormedSpace 𝕜 X] [CompleteSpace X]
/-- In a Banach space, a submodule is topologically complemented (`Submodule.ClosedComplemented`)
if and only if it is closed and admits a closed algebraic complement. -/
theorem closedComplemented_iff_isClosed_and_hasClosedComplement {S : _root_.Submodule 𝕜 X} :
    S.ClosedComplemented ↔ IsClosed (S : Set X) ∧ HasClosedComplement S :=
  S.closedComplemented_iff_isClosed_exists_isClosed_isCompl
end Banach
section FiniteDimensionalSupplement
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
/-- If `S ⊔ Y = ⊤` with `Y` finite-dimensional, then `S` admits a closed algebraic complement
`W ≤ Y`. -/
theorem exists_isClosed_isCompl_le_of_sup_eq_top_of_finiteDimensional
    {S Y : _root_.Submodule 𝕜 X} (hsup : S ⊔ Y = ⊤) [FiniteDimensional 𝕜 Y] :
    ∃ W ≤ Y, IsClosed (W : Set X) ∧ IsCompl S W := by
  obtain ⟨W', hcompl⟩ := _root_.Submodule.exists_isCompl (S.comap Y.subtype)
  let W : _root_.Submodule 𝕜 X := W'.map Y.subtype
  have hfin : FiniteDimensional 𝕜 W :=
    (W'.equivMapOfInjective Y.subtype (_root_.Submodule.injective_subtype Y)).finiteDimensional
  refine ⟨W, _root_.Submodule.map_subtype_le Y W', W.isClosed_of_finiteDimensional, ?_⟩
  rw [isCompl_iff]
  refine ⟨disjoint_iff.mpr (_root_.Submodule.eq_bot_iff _ |>.mpr fun x ⟨hxS, hxW⟩ ↦ ?_),
    codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩
  · obtain ⟨y, hyW', rfl⟩ := hxW
    have hybot : y ∈ S.comap Y.subtype ⊓ W' := ⟨hxS, hyW'⟩
    rw [hcompl.inf_eq_bot, _root_.Submodule.mem_bot] at hybot; simp [hybot]
  · have hxtop : x ∈ S ⊔ Y := hsup ▸ _root_.Submodule.mem_top
    obtain ⟨s, hs, y, hy, rfl⟩ := _root_.Submodule.mem_sup.mp hxtop
    obtain ⟨u, hu, w, hw, huw⟩ := _root_.Submodule.mem_sup.mp
      (hcompl.sup_eq_top ▸ _root_.Submodule.mem_top : (⟨y, hy⟩ : Y) ∈ S.comap Y.subtype ⊔ W')
    refine _root_.Submodule.mem_sup.mpr ⟨s + (u : X), S.add_mem hs hu, (w : X),
      _root_.Submodule.mem_map_of_mem hw, ?_⟩
    have hy_eq : (u : X) + (w : X) = y := congrArg Subtype.val huw; rw [add_assoc, hy_eq]
/-- If `S ⊔ Y = ⊤` with `Y` finite-dimensional, then `S` admits a closed complement. -/
theorem hasClosedComplement_of_sup_eq_top_of_finiteDimensional
    {S Y : _root_.Submodule 𝕜 X} (hsup : S ⊔ Y = ⊤) [FiniteDimensional 𝕜 Y] :
    HasClosedComplement S :=
  let ⟨W, _, hWc, hW⟩ := exists_isClosed_isCompl_le_of_sup_eq_top_of_finiteDimensional hsup
  ⟨W, hWc, hW⟩
end FiniteDimensionalSupplement
end PaperLib.Submodule

namespace PaperLib.IsClosed
variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X]
  [InnerProductSpace 𝕜 X] [CompleteSpace X]
/-- In a Hilbert space, every closed submodule admits a closed complement given by its orthogonal
complement `Sᗮ`. -/
theorem hasClosedComplement_hilbert {S : _root_.Submodule 𝕜 X}
    (hS : IsClosed (S : Set X)) : PaperLib.Submodule.HasClosedComplement S := by
  have := hS.completeSpace_coe; exact ⟨Sᗮ, S.isClosed_orthogonal, S.isCompl_orthogonal⟩
end PaperLib.IsClosed

namespace PaperLib.Dynamics

/-! ### 2. Step domains and integer-indexed evolution cocycles -/

section StepDomain

/-- The forward step domain of `J : Set ℤ`, consisting of indices `n ∈ J` with `n + 1 ∈ J`. -/
@[expose] def stepDomain (J : Set ℤ) : Set ℤ := {n ∈ J | n + 1 ∈ J}

lemma stepDomain_def (J : Set ℤ) : stepDomain J = {n ∈ J | n + 1 ∈ J} := rfl
@[simp, grind =] lemma mem_stepDomain_iff {J : Set ℤ} {n : ℤ} :
    n ∈ stepDomain J ↔ n ∈ J ∧ n + 1 ∈ J := Iff.rfl
lemma stepDomain_subset (J : Set ℤ) : stepDomain J ⊆ J := fun _ hn ↦ hn.1
lemma stepDomain_mono {J₁ J₂ : Set ℤ} (h : J₁ ⊆ J₂) : stepDomain J₁ ⊆ stepDomain J₂ :=
  fun _ hn ↦ ⟨h hn.1, h hn.2⟩
@[simp, grind =] lemma stepDomain_univ : stepDomain Set.univ = Set.univ := by ext n; simp
@[simp, grind =] lemma stepDomain_Ici (a : ℤ) : stepDomain (Set.Ici a) = Set.Ici a := by
  ext n; simp only [mem_stepDomain_iff, Set.mem_Ici]; omega
@[simp, grind =] lemma stepDomain_Iic (a : ℤ) : stepDomain (Set.Iic a) = Set.Iio a := by
  ext n; simp only [mem_stepDomain_iff, Set.mem_Iic, Set.mem_Iio]; omega
/-- On an order-connected set `J : Set ℤ`, every integer `k` with `n ≤ k < m` for `n, m ∈ J`
belongs to `stepDomain J`. -/
lemma mem_stepDomain_of_le_of_lt {J : Set ℤ} (hJ : J.OrdConnected) {n k m : ℤ}
    (hn : n ∈ J) (hm : m ∈ J) (hnk : n ≤ k) (hkm : k < m) : k ∈ stepDomain J :=
  ⟨hJ.out hn hm ⟨hnk, hkm.le⟩, hJ.out hn hm ⟨by omega, by omega⟩⟩
end StepDomain

section IntEvol
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {X : Type*} [NormedAddCommGroup X]
  [NormedSpace 𝕜 X]
/-- Auxiliary `d`-step composition `A (n + d - 1) ∘ ⋯ ∘ A n`. -/
@[expose] def intEvolAux (A : ℤ → X →L[𝕜] X) (n : ℤ) : ℕ → X →L[𝕜] X
  | 0 => ContinuousLinearMap.id 𝕜 X
  | d + 1 => (A (n + d)).comp (intEvolAux A n d)
@[simp] lemma intEvolAux_zero (A : ℤ → X →L[𝕜] X) (n : ℤ) :
    intEvolAux A n 0 = ContinuousLinearMap.id 𝕜 X := rfl
@[simp] lemma intEvolAux_succ (A : ℤ → X →L[𝕜] X) (n : ℤ) (d : ℕ) :
    intEvolAux A n (d + 1) = (A (n + d)).comp (intEvolAux A n d) := rfl
/-- The forward integer evolution cocycle `Φ_A(m, n) = A_{m-1} ∘ ⋯ ∘ A_n` for `n ≤ m`,
defaulting to `id` when `m ≤ n`. -/
@[expose] def intEvol (A : ℤ → X →L[𝕜] X) (m n : ℤ) : X →L[𝕜] X := intEvolAux A n (m - n).toNat
lemma intEvol_def (A : ℤ → X →L[𝕜] X) (m n : ℤ) :
    intEvol A m n = intEvolAux A n (m - n).toNat := rfl
@[simp, grind =] lemma intEvol_self (A : ℤ → X →L[𝕜] X) (n : ℤ) :
    intEvol A n n = ContinuousLinearMap.id 𝕜 X := by simp [intEvol]
/-- When `m < n`, `intEvol A m n` defaults to the identity operator. -/
lemma intEvol_of_lt (A : ℤ → X →L[𝕜] X) {m n : ℤ} (hmn : m < n) :
    intEvol A m n = ContinuousLinearMap.id 𝕜 X := by
  rw [intEvol, show (m - n).toNat = 0 by omega, intEvolAux_zero]
/-- When `m ≤ n`, `intEvol A m n` defaults to the identity operator. -/
lemma intEvol_of_le_self (A : ℤ → X →L[𝕜] X) {m n : ℤ} (hmn : m ≤ n) :
    intEvol A m n = ContinuousLinearMap.id 𝕜 X := by
  rw [intEvol, show (m - n).toNat = 0 by omega, intEvolAux_zero]
/-- Left step relation: for `n ≤ m`, `intEvol A (m + 1) n = (A m).comp (intEvol A m n)`. -/
lemma intEvol_add_one_left (A : ℤ → X →L[𝕜] X) {m n : ℤ} (hnm : n ≤ m) :
    intEvol A (m + 1) n = (A m).comp (intEvol A m n) := by
  have h1 : (m + 1 - n).toNat = (m - n).toNat + 1 := by omega
  have h2 : n + ((m - n).toNat : ℤ) = m := by omega
  simp only [intEvol, h1, intEvolAux_succ, h2]
@[simp, grind =] lemma intEvol_add_one_self (A : ℤ → X →L[𝕜] X) (n : ℤ) :
    intEvol A (n + 1) n = A n := by
  rw [intEvol_add_one_left A le_rfl, intEvol_self, ContinuousLinearMap.comp_id]
private lemma intEvol_comp_aux (A : ℤ → X →L[𝕜] X) {k n : ℤ} (hnk : n ≤ k) :
    ∀ d : ℕ, (intEvol A (k + d) k).comp (intEvol A k n) = intEvol A (k + d) n
  | 0 => by simp
  | d + 1 => by
    have hcast : k + ((d + 1 : ℕ) : ℤ) = (k + (d : ℤ)) + 1 := by push_cast; ring
    rw [hcast, intEvol_add_one_left A (by omega), intEvol_add_one_left A (by omega),
      ContinuousLinearMap.comp_assoc, intEvol_comp_aux A hnk d]
/-- Forward cocycle law: for `n ≤ k ≤ m`, `(intEvol A m k).comp (intEvol A k n) = intEvol A m n`. -/
theorem intEvol_comp (A : ℤ → X →L[𝕜] X) {m k n : ℤ} (hnk : n ≤ k) (hkm : k ≤ m) :
    (intEvol A m k).comp (intEvol A k n) = intEvol A m n := by
  have hm : k + ((m - k).toNat : ℤ) = m := by omega
  simpa only [hm] using intEvol_comp_aux A hnk (m - k).toNat
lemma intEvol_comp_apply (A : ℤ → X →L[𝕜] X) {m k n : ℤ} (hnk : n ≤ k) (hkm : k ≤ m) (v : X) :
    intEvol A m k (intEvol A k n v) = intEvol A m n v :=
  DFunLike.congr_fun (intEvol_comp A hnk hkm) v
/-- Right step relation: for `n + 1 ≤ m`, `(intEvol A m (n + 1)).comp (A n) = intEvol A m n`. -/
lemma intEvol_add_one_right (A : ℤ → X →L[𝕜] X) {m n : ℤ} (hnm : n + 1 ≤ m) :
    (intEvol A m (n + 1)).comp (A n) = intEvol A m n := by
  rw [← intEvol_add_one_self A n, intEvol_comp A (by omega) hnm]
private lemma intEvolAux_congr {A₁ A₂ : ℤ → X →L[𝕜] X} {n : ℤ} :
    ∀ d : ℕ, (∀ k : ℤ, n ≤ k → k < n + d → A₁ k = A₂ k) →
      intEvolAux A₁ n d = intEvolAux A₂ n d
  | 0, _ => rfl
  | d + 1, h => by
    simp only [intEvolAux_succ, h (n + d) (by omega) (by omega),
      intEvolAux_congr d fun k hk1 hk2 ↦ h k hk1 (by omega)]
/-- Congruence of `intEvol` on `[n, m)`: `intEvol A₁ m n = intEvol A₂ m n` whenever `A₁` and `A₂`
agree for `n ≤ k < m`. -/
theorem intEvol_congr {A₁ A₂ : ℤ → X →L[𝕜] X} {m n : ℤ}
    (h : ∀ k : ℤ, n ≤ k → k < m → A₁ k = A₂ k) : intEvol A₁ m n = intEvol A₂ m n :=
  intEvolAux_congr (m - n).toNat fun _ hk1 hk2 ↦ h _ hk1 (by omega)
/-- Congruence of `intEvol` on an order-connected set `J` whenever `A₁` and `A₂` agree on
`stepDomain J`. -/
theorem intEvol_congrOn {A₁ A₂ : ℤ → X →L[𝕜] X} {J : Set ℤ} (hJ : J.OrdConnected)
    (h : Set.EqOn A₁ A₂ (stepDomain J)) {m n : ℤ} (hm : m ∈ J) (hn : n ∈ J) :
    intEvol A₁ m n = intEvol A₂ m n :=
  intEvol_congr fun _ hnk hkm ↦ h (mem_stepDomain_of_le_of_lt hJ hn hm hnk hkm)
private lemma eq_intEvol_apply_aux {A : ℤ → X →L[𝕜] X} {J : Set ℤ} (hJ : J.OrdConnected)
    {x : ℤ → X} (hx : ∀ k ∈ stepDomain J, x (k + 1) = A k (x k)) {n : ℤ} (hn : n ∈ J) :
    ∀ d : ℕ, n + (d : ℤ) ∈ J → x (n + d) = intEvol A (n + d) n (x n)
  | 0, _ => by simp
  | d + 1, hmem => by
    have hprev : n + (d : ℤ) ∈ J := hJ.out hn hmem ⟨by omega, by omega⟩
    have hstep : n + (d : ℤ) ∈ stepDomain J :=
      mem_stepDomain_of_le_of_lt hJ hn hmem (by omega) (by omega)
    have hcast : n + ((d + 1 : ℕ) : ℤ) = (n + (d : ℤ)) + 1 := by push_cast; ring
    rw [hcast, hx _ hstep, eq_intEvol_apply_aux hJ hx hn d hprev,
      ← ContinuousLinearMap.comp_apply, ← intEvol_add_one_left A (by omega)]
/-- Homogeneous orbit characterization on an order-connected set `J`: if `x (k + 1) = A k (x k)`
for all `k ∈ stepDomain J`, then `x m = intEvol A m n (x n)` for all `m, n ∈ J` with `n ≤ m`. -/
theorem eq_intEvol_apply_of_ordConnected {A : ℤ → X →L[𝕜] X} {J : Set ℤ} (hJ : J.OrdConnected)
    {x : ℤ → X} (hx : ∀ k ∈ stepDomain J, x (k + 1) = A k (x k))
    {m n : ℤ} (hm : m ∈ J) (hn : n ∈ J) (hnm : n ≤ m) : x m = intEvol A m n (x n) := by
  have hm_eq : m = n + ((m - n).toNat : ℤ) := by omega
  simpa only [← hm_eq] using eq_intEvol_apply_aux hJ hx hn (m - n).toNat (hm_eq ▸ hm)
/-- Index-shift equivalence between backward step recurrences `x n = A (n - 1) (x (n - 1))`
for `n ≤ m` and forward step recurrences `x (k + 1) = A k (x k)` for `k < m`. -/
lemma forall_le_step_sub_one_iff_forall_lt (A : ℤ → X →L[𝕜] X) (x : ℤ → X) (m : ℤ) :
    (∀ n ≤ m, x n = A (n - 1) (x (n - 1))) ↔ (∀ k < m, x (k + 1) = A k (x k)) :=
  ⟨fun h k hkm ↦ by simpa only [add_sub_cancel_right] using h (k + 1) (by omega),
   fun h n hnm ↦ by simpa only [sub_add_cancel] using h (n - 1) (by omega)⟩
/-- Continuous linear equivalence induced by a unit `T` in `X →L[𝕜] X`. -/
@[expose] noncomputable def clmEquivOfIsUnit {T : X →L[𝕜] X} (hT : IsUnit T) : X ≃L[𝕜] X :=
  ContinuousLinearEquiv.ofUnit hT.unit
@[simp] lemma clmEquivOfIsUnit_toContinuousLinearMap {T : X →L[𝕜] X} (hT : IsUnit T) :
    (clmEquivOfIsUnit hT : X →L[𝕜] X) = T := hT.unit_spec
@[simp, grind =] lemma clmEquivOfIsUnit_apply {T : X →L[𝕜] X} (hT : IsUnit T) (x : X) :
    clmEquivOfIsUnit hT x = T x := DFunLike.congr_fun hT.unit_spec x
/-- Inverse CLM of a unit `T : X →L[𝕜] X`, defaulting to `0` if `T` is not a unit. -/
@[expose] noncomputable def clmInv (T : X →L[𝕜] X) : X →L[𝕜] X := by
  classical exact if h : IsUnit T then ((clmEquivOfIsUnit h).symm : X →L[𝕜] X) else 0
lemma clmInv_def (T : X →L[𝕜] X) : clmInv T = by
    classical exact if h : IsUnit T then ((clmEquivOfIsUnit h).symm : X →L[𝕜] X) else 0 := rfl
lemma clmInv_eq_symm_of_isUnit {T : X →L[𝕜] X} (hT : IsUnit T) :
    clmInv T = ((clmEquivOfIsUnit hT).symm : X →L[𝕜] X) := by classical simp [clmInv, hT]
@[simp, grind =] lemma clmEquivOfIsUnit_symm_apply {T : X →L[𝕜] X} (hT : IsUnit T) (x : X) :
    (clmEquivOfIsUnit hT).symm x = clmInv T x := by rw [clmInv_eq_symm_of_isUnit hT]; rfl
@[simp] lemma clmInv_comp_of_isUnit {T : X →L[𝕜] X} (hT : IsUnit T) :
    (clmInv T).comp T = ContinuousLinearMap.id 𝕜 X := by
  rw [clmInv_eq_symm_of_isUnit hT]
  exact ContinuousLinearMap.ext fun x ↦ (clmEquivOfIsUnit hT).symm_apply_apply x
@[simp] lemma comp_clmInv_of_isUnit {T : X →L[𝕜] X} (hT : IsUnit T) :
    T.comp (clmInv T) = ContinuousLinearMap.id 𝕜 X := by
  rw [clmInv_eq_symm_of_isUnit hT]
  exact ContinuousLinearMap.ext fun x ↦ (clmEquivOfIsUnit hT).apply_symm_apply x
lemma clmInv_comp_apply_of_isUnit {T : X →L[𝕜] X} (hT : IsUnit T) (x : X) : clmInv T (T x) = x := by
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
    DFunLike.congr_fun (clmInv_comp_of_isUnit hT) x
lemma comp_clmInv_apply_of_isUnit {T : X →L[𝕜] X} (hT : IsUnit T) (x : X) : T (clmInv T x) = x := by
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
    DFunLike.congr_fun (comp_clmInv_of_isUnit hT) x
lemma isUnit_clmInv {T : X →L[𝕜] X} (hT : IsUnit T) : IsUnit (clmInv T) := by
  rw [clmInv_eq_symm_of_isUnit hT]
  exact ⟨ContinuousLinearEquiv.toUnit (clmEquivOfIsUnit hT).symm, rfl⟩

private lemma isUnit_intEvolAux {A : ℤ → X →L[𝕜] X} {n : ℤ} :
    ∀ d : ℕ, (∀ k : ℤ, n ≤ k → k < n + d → IsUnit (A k)) → IsUnit (intEvolAux A n d)
  | 0, _ => by change IsUnit (1 : X →L[𝕜] X); exact isUnit_one
  | d + 1, h => by
    simpa [intEvolAux, ContinuousLinearMap.mul_def] using
      (h (n + d) (by omega) (by omega)).mul (isUnit_intEvolAux d fun k hk1 hk2 ↦ h k hk1 (by omega))
/-- Invertibility of `intEvol A m n` whenever every step `A k` for `n ≤ k < m` is a unit. -/
theorem isUnit_intEvol {A : ℤ → X →L[𝕜] X} {m n : ℤ}
    (h : ∀ k : ℤ, n ≤ k → k < m → IsUnit (A k)) : IsUnit (intEvol A m n) :=
  isUnit_intEvolAux (m - n).toNat fun _ hk1 hk2 ↦ h _ hk1 (by omega)
/-- Invertibility of `intEvol A m n` on an order-connected set `J` whenever every step `A k`
for `k ∈ stepDomain J` is a unit. -/
theorem isUnit_intEvol_of_ordConnected {A : ℤ → X →L[𝕜] X} {J : Set ℤ} (hJ : J.OrdConnected)
    (h : ∀ k ∈ stepDomain J, IsUnit (A k)) {m n : ℤ} (hm : m ∈ J) (hn : n ∈ J) :
    IsUnit (intEvol A m n) :=
  isUnit_intEvol fun _ hnk hkm ↦ h _ (mem_stepDomain_of_le_of_lt hJ hn hm hnk hkm)
/-- Two-sided integer evolution family extending `intEvol` to backward pairs `m < n` via
`clmInv (intEvol A n m)`. -/
@[expose] noncomputable def intEvolInv (A : ℤ → X →L[𝕜] X) (m n : ℤ) : X →L[𝕜] X :=
  if n ≤ m then intEvol A m n else clmInv (intEvol A n m)
lemma intEvolInv_def (A : ℤ → X →L[𝕜] X) (m n : ℤ) :
    intEvolInv A m n = if n ≤ m then intEvol A m n else clmInv (intEvol A n m) := rfl
lemma intEvolInv_of_le (A : ℤ → X →L[𝕜] X) {m n : ℤ} (hnm : n ≤ m) :
    intEvolInv A m n = intEvol A m n := by simp [intEvolInv, hnm]
lemma intEvolInv_of_lt (A : ℤ → X →L[𝕜] X) {m n : ℤ} (hmn : m < n) :
    intEvolInv A m n = clmInv (intEvol A n m) := by simp [intEvolInv, not_le.mpr hmn]
@[simp, grind =] lemma intEvolInv_self (A : ℤ → X →L[𝕜] X) (n : ℤ) :
    intEvolInv A n n = ContinuousLinearMap.id 𝕜 X := by simp [intEvolInv]
/-- Two-sided evolution `intEvolInv A m n` is a unit for `m, n ∈ J` when steps on `J` are units. -/
theorem isUnit_intEvolInv_of_ordConnected {A : ℤ → X →L[𝕜] X} {J : Set ℤ}
    (hJ : J.OrdConnected) (h : ∀ k ∈ stepDomain J, IsUnit (A k))
    {m n : ℤ} (hm : m ∈ J) (hn : n ∈ J) : IsUnit (intEvolInv A m n) := by
  by_cases hnm : n ≤ m
  · rw [intEvolInv_of_le A hnm]; exact isUnit_intEvol_of_ordConnected hJ h hm hn
  · rw [intEvolInv_of_lt A (lt_of_not_ge hnm)]
    exact isUnit_clmInv (isUnit_intEvol_of_ordConnected hJ h hn hm)

/-- Symmetry inverse law `(intEvolInv A m n).comp (intEvolInv A n m) = id` on `J`. -/
theorem intEvolInv_comp_symm_of_ordConnected {A : ℤ → X →L[𝕜] X} {J : Set ℤ}
    (hJ : J.OrdConnected) (h : ∀ k ∈ stepDomain J, IsUnit (A k))
    {m n : ℤ} (hm : m ∈ J) (hn : n ∈ J) :
    (intEvolInv A m n).comp (intEvolInv A n m) = ContinuousLinearMap.id 𝕜 X := by
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · rw [intEvolInv_of_lt A hmn, intEvolInv_of_le A hmn.le]
    exact clmInv_comp_of_isUnit (isUnit_intEvol_of_ordConnected hJ h hn hm)
  · simp
  · rw [intEvolInv_of_le A hnm.le, intEvolInv_of_lt A hnm]
    exact comp_clmInv_of_isUnit (isUnit_intEvol_of_ordConnected hJ h hm hn)

private lemma intEvolInv_comp_of_le {A : ℤ → X →L[𝕜] X} {J : Set ℤ}
    (hJ : J.OrdConnected) (h : ∀ k ∈ stepDomain J, IsUnit (A k))
    {m k n : ℤ} (hm : m ∈ J) (hk : k ∈ J) (hn : n ∈ J) (hnm : n ≤ m) :
    (intEvolInv A m k).comp (intEvolInv A k n) = intEvolInv A m n := by
  have hu : ∀ {a b}, a ∈ J → b ∈ J → IsUnit (intEvolInv A a b) :=
    fun ha hb ↦ isUnit_intEvolInv_of_ordConnected hJ h ha hb
  have hsymm : ∀ {a b}, a ∈ J → b ∈ J → intEvolInv A a b * intEvolInv A b a = 1 :=
    fun ha hb ↦ intEvolInv_comp_symm_of_ordConnected hJ h ha hb
  rcases le_total k n with hkn | hnk
  · refine (hu hn hk).mul_right_cancel ?_
    calc (intEvolInv A m k * intEvolInv A k n) * intEvolInv A n k
        = intEvolInv A m k * (intEvolInv A k n * intEvolInv A n k) := mul_assoc _ _ _
      _ = intEvolInv A m k := by rw [hsymm hk hn, mul_one]
      _ = (intEvol A m n).comp (intEvol A n k) := by
          rw [intEvolInv_of_le A (hkn.trans hnm), intEvol_comp A hkn hnm]
      _ = intEvolInv A m n * intEvolInv A n k := by
          rw [intEvolInv_of_le A hnm, intEvolInv_of_le A hkn]; rfl
  · rcases le_total k m with hkm | hmk
    · rw [intEvolInv_of_le A hkm, intEvolInv_of_le A hnk, intEvolInv_of_le A hnm]
      exact intEvol_comp A hnk hkm
    · refine (hu hk hm).mul_left_cancel ?_
      calc intEvolInv A k m * (intEvolInv A m k * intEvolInv A k n)
          = (intEvolInv A k m * intEvolInv A m k) * intEvolInv A k n := (mul_assoc _ _ _).symm
        _ = intEvolInv A k n := by rw [hsymm hk hm, one_mul]
        _ = (intEvol A k m).comp (intEvol A m n) := by
            rw [intEvolInv_of_le A hnk, intEvol_comp A hnm hmk]
        _ = intEvolInv A k m * intEvolInv A m n := by
            rw [intEvolInv_of_le A hmk, intEvolInv_of_le A hnm]; rfl

/-- Groupoid cocycle identity for `intEvolInv` on an order-connected set `J` under unit steps. -/
theorem intEvolInv_comp_of_ordConnected {A : ℤ → X →L[𝕜] X} {J : Set ℤ}
    (hJ : J.OrdConnected) (h : ∀ k ∈ stepDomain J, IsUnit (A k))
    {m k n : ℤ} (hm : m ∈ J) (hk : k ∈ J) (hn : n ∈ J) :
    (intEvolInv A m k).comp (intEvolInv A k n) = intEvolInv A m n := by
  rcases le_total n m with hnm | hmn
  · exact intEvolInv_comp_of_le hJ h hm hk hn hnm
  · have hrev : intEvolInv A n k * intEvolInv A k m = intEvolInv A n m :=
      intEvolInv_comp_of_le hJ h hn hk hm hmn
    have hsymm : ∀ {a b : ℤ}, a ∈ J → b ∈ J → intEvolInv A a b * intEvolInv A b a = 1 :=
      fun ha hb ↦ intEvolInv_comp_symm_of_ordConnected hJ h ha hb
    change intEvolInv A m k * intEvolInv A k n = intEvolInv A m n
    calc intEvolInv A m k * intEvolInv A k n
        = intEvolInv A m k * (intEvolInv A k n * (intEvolInv A n m * intEvolInv A m n)) := by
          rw [hsymm hn hm, mul_one]
      _ = intEvolInv A m k * ((intEvolInv A k n * intEvolInv A n k) *
            (intEvolInv A k m * intEvolInv A m n)) := by rw [← hrev]; simp only [mul_assoc]
      _ = intEvolInv A m n := by rw [hsymm hk hn, one_mul, ← mul_assoc, hsymm hm hk, one_mul]

lemma intEvolInv_comp_apply_of_ordConnected {A : ℤ → X →L[𝕜] X} {J : Set ℤ}
    (hJ : J.OrdConnected) (h : ∀ k ∈ stepDomain J, IsUnit (A k))
    {m k n : ℤ} (hm : m ∈ J) (hk : k ∈ J) (hn : n ∈ J) (v : X) :
    intEvolInv A m k (intEvolInv A k n v) = intEvolInv A m n v :=
  DFunLike.congr_fun (intEvolInv_comp_of_ordConnected hJ h hm hk hn) v

end IntEvol

/-! ### 3. Kernel-restriction isomorphisms, backward evolution, and exponential dichotomies -/

section KernelAndBack

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {X : Type*} [NormedAddCommGroup X]
  [NormedSpace 𝕜 X]

/-- `T : X →L[𝕜] X` restricts to a topological linear isomorphism `ker P₁ ≃L[𝕜] ker P₂`. -/
@[expose] def IsIntKerIso (T P₁ P₂ : X →L[𝕜] X) : Prop :=
  ∃ e : (LinearMap.ker (P₁ : X →ₗ[𝕜] X)) ≃L[𝕜] (LinearMap.ker (P₂ : X →ₗ[𝕜] X)),
    ∀ v : LinearMap.ker (P₁ : X →ₗ[𝕜] X), (e v : X) = T v

lemma isIntKerIso_def (T P₁ P₂ : X →L[𝕜] X) :
    IsIntKerIso T P₁ P₂ ↔
      ∃ e : (LinearMap.ker (P₁ : X →ₗ[𝕜] X)) ≃L[𝕜] (LinearMap.ker (P₂ : X →ₗ[𝕜] X)),
        ∀ v : LinearMap.ker (P₁ : X →ₗ[𝕜] X), (e v : X) = T v := Iff.rfl

@[grind =] lemma isIntKerIso_iff {T P₁ P₂ : X →L[𝕜] X} :
    IsIntKerIso T P₁ P₂ ↔
      ∃ e : (LinearMap.ker (P₁ : X →ₗ[𝕜] X)) ≃L[𝕜] (LinearMap.ker (P₂ : X →ₗ[𝕜] X)),
        ∀ v : LinearMap.ker (P₁ : X →ₗ[𝕜] X), (e v : X) = T v := Iff.rfl

lemma isIntKerIso_id (P : X →L[𝕜] X) : IsIntKerIso (ContinuousLinearMap.id 𝕜 X) P P :=
  ⟨ContinuousLinearEquiv.refl 𝕜 _, fun _ ↦ rfl⟩

/-- Composition of kernel-restriction isomorphisms. -/
theorem IsIntKerIso.comp {T₁ T₂ P₁ P₂ P₃ : X →L[𝕜] X}
    (h₂ : IsIntKerIso T₂ P₂ P₃) (h₁ : IsIntKerIso T₁ P₁ P₂) : IsIntKerIso (T₂.comp T₁) P₁ P₃ := by
  rcases h₁ with ⟨e₁, he₁⟩; rcases h₂ with ⟨e₂, he₂⟩
  exact ⟨e₁.trans e₂, fun v ↦ by simp [he₂ (e₁ v), he₁ v]⟩

/-- If `e : X ≃L[𝕜] X` satisfies `e.comp P₁ = P₂.comp e`, then `e` restricts to a kernel
isomorphism `ker P₁ ≃L[𝕜] ker P₂`. -/
theorem isIntKerIso_of_equiv (e : X ≃L[𝕜] X) {P₁ P₂ : X →L[𝕜] X}
    (hcomm : (e : X →L[𝕜] X).comp P₁ = P₂.comp (e : X →L[𝕜] X)) :
    IsIntKerIso (e : X →L[𝕜] X) P₁ P₂ := by
  let fwd : LinearMap.ker (P₁ : X →ₗ[𝕜] X) →L[𝕜] LinearMap.ker (P₂ : X →ₗ[𝕜] X) :=
    ((e : X →L[𝕜] X).comp (LinearMap.ker (P₁ : X →ₗ[𝕜] X)).subtypeL).codRestrict _ fun v ↦ by
      rw [LinearMap.mem_ker]; change P₂ (e v) = 0
      have h1 := DFunLike.congr_fun hcomm (v : X); change e (P₁ v) = P₂ (e v) at h1
      have hv : P₁ v = 0 := LinearMap.mem_ker.mp v.2; rw [← h1, hv, map_zero]
  let bwd : LinearMap.ker (P₂ : X →ₗ[𝕜] X) →L[𝕜] LinearMap.ker (P₁ : X →ₗ[𝕜] X) :=
    ((e.symm : X →L[𝕜] X).comp (LinearMap.ker (P₂ : X →ₗ[𝕜] X)).subtypeL).codRestrict _ fun w ↦ by
      rw [LinearMap.mem_ker]; change P₁ (e.symm w) = 0
      have h1 := DFunLike.congr_fun hcomm (e.symm w)
      change e (P₁ (e.symm w)) = P₂ (e (e.symm w)) at h1
      have hw : P₂ w = 0 := LinearMap.mem_ker.mp w.2
      rw [e.apply_symm_apply, hw] at h1; exact e.injective (by simpa using h1)
  exact ⟨ContinuousLinearEquiv.equivOfInverse fwd bwd
    (fun v ↦ by ext; exact e.symm_apply_apply (v : X))
    (fun w ↦ by ext; exact e.apply_symm_apply (w : X)), fun _ ↦ rfl⟩

/-- If `T : X →L[𝕜] X` is a unit intertwining `P₁` and `P₂`, then `IsIntKerIso T P₁ P₂`. -/
theorem isIntKerIso_of_isUnit {T P₁ P₂ : X →L[𝕜] X} (hT : IsUnit T)
    (hcomm : T.comp P₁ = P₂.comp T) : IsIntKerIso T P₁ P₂ := by
  have he : ((clmEquivOfIsUnit hT : X ≃L[𝕜] X) : X →L[𝕜] X) = T :=
    clmEquivOfIsUnit_toContinuousLinearMap hT
  simpa only [he] using isIntKerIso_of_equiv (clmEquivOfIsUnit hT) (by simpa only [he] using hcomm)

/-- Over a Banach space `X`, `IsIntKerIso T P₁ P₂` holds if and only if `T` maps `ker P₁`
bijectively onto `ker P₂` (by the Banach open mapping theorem). -/
theorem isIntKerIso_iff_bijOn [CompleteSpace X] {T P₁ P₂ : X →L[𝕜] X} :
    IsIntKerIso T P₁ P₂ ↔
      Set.BijOn T (LinearMap.ker (P₁ : X →ₗ[𝕜] X)) (LinearMap.ker (P₂ : X →ₗ[𝕜] X)) := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_, fun y hy ↦ ?_⟩
    · rw [← he ⟨x, hx⟩]; exact (e ⟨x, hx⟩).2
    · exact congrArg Subtype.val
        (e.injective (Subtype.ext ((he ⟨x, hx⟩).trans (hxy.trans (he ⟨y, hy⟩).symm))))
    · exact ⟨(e.symm ⟨y, hy⟩ : X), (e.symm ⟨y, hy⟩).2, by rw [← he, e.apply_symm_apply]⟩
  · intro hbij
    let K₁ := LinearMap.ker (P₁ : X →ₗ[𝕜] X); let K₂ := LinearMap.ker (P₂ : X →ₗ[𝕜] X)
    have := P₁.isClosed_ker.completeSpace_coe; have := P₂.isClosed_ker.completeSpace_coe
    let f : K₁ →ₗ[𝕜] K₂ := (T.toLinearMap.comp K₁.subtype).codRestrict K₂ fun v ↦ hbij.mapsTo v.2
    have hcont : Continuous f := (T.continuous.comp continuous_subtype_val).subtype_mk _
    have hinj : Function.Injective f := fun u v huv ↦
      Subtype.ext (hbij.injOn u.2 v.2 (congrArg Subtype.val huv))
    have hsurj : Function.Surjective f := fun w ↦ by
      obtain ⟨x, hx, hTx⟩ := hbij.surjOn w.2; exact ⟨⟨x, hx⟩, Subtype.ext hTx⟩
    exact ⟨(LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).toContinuousLinearEquivOfContinuous hcont,
      fun _ ↦ rfl⟩
private lemma intEvol_commute_proj_aux {A P : ℤ → X →L[𝕜] X} {J : Set ℤ} (hJ : J.OrdConnected)
    (hcomm : ∀ k ∈ stepDomain J, (A k).comp (P k) = (P (k + 1)).comp (A k)) {n : ℤ} (hn : n ∈ J) :
    ∀ d : ℕ, n + (d : ℤ) ∈ J →
      (intEvol A (n + d) n).comp (P n) = (P (n + d)).comp (intEvol A (n + d) n)
  | 0, _ => by simp
  | d + 1, hmem => by
    have hprev : n + (d : ℤ) ∈ J := hJ.out hn hmem ⟨by omega, by omega⟩
    have hstep : n + (d : ℤ) ∈ stepDomain J :=
      mem_stepDomain_of_le_of_lt hJ hn hmem (by omega) (by omega)
    have hcast : n + ((d + 1 : ℕ) : ℤ) = (n + (d : ℤ)) + 1 := by push_cast; ring
    rw [hcast, intEvol_add_one_left A (by omega), ContinuousLinearMap.comp_assoc,
      intEvol_commute_proj_aux hJ hcomm hn d hprev, ← ContinuousLinearMap.comp_assoc,
      hcomm _ hstep, ContinuousLinearMap.comp_assoc]
/-- Multi-step projection intertwining on an order-connected set `J`. -/
theorem intEvol_commute_proj_of_ordConnected {A P : ℤ → X →L[𝕜] X} {J : Set ℤ} (hJ : J.OrdConnected)
    (hcomm : ∀ k ∈ stepDomain J, (A k).comp (P k) = (P (k + 1)).comp (A k))
    {m n : ℤ} (hm : m ∈ J) (hn : n ∈ J) (hnm : n ≤ m) :
    (intEvol A m n).comp (P n) = (P m).comp (intEvol A m n) := by
  have hm_eq : m = n + ((m - n).toNat : ℤ) := by omega
  simpa only [← hm_eq] using intEvol_commute_proj_aux hJ hcomm hn (m - n).toNat (hm_eq ▸ hm)
private lemma intEvol_isIntKerIso_aux {A P : ℤ → X →L[𝕜] X} {J : Set ℤ} (hJ : J.OrdConnected)
    (hiso : ∀ k ∈ stepDomain J, IsIntKerIso (A k) (P k) (P (k + 1))) {n : ℤ} (hn : n ∈ J) :
    ∀ d : ℕ, n + (d : ℤ) ∈ J → IsIntKerIso (intEvol A (n + d) n) (P n) (P (n + d))
  | 0, _ => by simpa using isIntKerIso_id (P n)
  | d + 1, hmem => by
    have hprev : n + (d : ℤ) ∈ J := hJ.out hn hmem ⟨by omega, by omega⟩
    have hstep : n + (d : ℤ) ∈ stepDomain J :=
      mem_stepDomain_of_le_of_lt hJ hn hmem (by omega) (by omega)
    have hcast : n + ((d + 1 : ℕ) : ℤ) = (n + (d : ℤ)) + 1 := by push_cast; ring
    rw [hcast, intEvol_add_one_left A (by omega)]
    exact (hiso _ hstep).comp (intEvol_isIntKerIso_aux hJ hiso hn d hprev)
/-- Multi-step kernel-restriction isomorphism on an order-connected set `J`. -/
theorem intEvol_isIntKerIso_of_ordConnected {A P : ℤ → X →L[𝕜] X} {J : Set ℤ} (hJ : J.OrdConnected)
    (hiso : ∀ k ∈ stepDomain J, IsIntKerIso (A k) (P k) (P (k + 1)))
    {m n : ℤ} (hm : m ∈ J) (hn : n ∈ J) (hnm : n ≤ m) :
    IsIntKerIso (intEvol A m n) (P n) (P m) := by
  have hm_eq : m = n + ((m - n).toNat : ℤ) := by omega
  simpa only [← hm_eq] using intEvol_isIntKerIso_aux hJ hiso hn (m - n).toNat (hm_eq ▸ hm)
private lemma isIdempotentElem_clm_apply {P : X →L[𝕜] X} (hP : IsIdempotentElem P) (x : X) :
    P (P x) = P x := DFunLike.congr_fun hP.eq x
private lemma sub_proj_mem_ker {P : X →L[𝕜] X} (hP : IsIdempotentElem P) (x : X) :
    (ContinuousLinearMap.id 𝕜 X - P) x ∈ LinearMap.ker (P : X →ₗ[𝕜] X) := by
  rw [LinearMap.mem_ker]; change P (x - P x) = 0
  rw [map_sub, isIdempotentElem_clm_apply hP x, sub_self]
/-- The backward evolution operator `Φ_A(m, n) (Id - P_n)` for `m ≤ n`, obtained by inverting the
kernel restriction `Φ_A(n, m)|_{ker P_m} : ker P_m ≃L[𝕜] ker P_n` on `ker P_n`, defaulting to `0`
when the side conditions fail. -/
@[expose] noncomputable def intEvolBack (A P : ℤ → X →L[𝕜] X) (m n : ℤ) : X →L[𝕜] X := by
  classical
  exact if h : m ≤ n ∧ IsIdempotentElem (P n) ∧ IsIntKerIso (intEvol A n m) (P m) (P n) then
    ((LinearMap.ker (P m : X →ₗ[𝕜] X)).subtypeL.comp
      ((Classical.choose h.2.2).symm : _ →L[𝕜] _)).comp
      ((ContinuousLinearMap.id 𝕜 X - P n).codRestrict (LinearMap.ker (P n : X →ₗ[𝕜] X))
        fun x ↦ by
          rw [LinearMap.mem_ker]; change P n (x - P n x) = 0
          rw [map_sub, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
            DFunLike.congr_fun h.2.1.eq x, sub_self])
  else 0
lemma intEvolBack_def (A P : ℤ → X →L[𝕜] X) (m n : ℤ) :
    intEvolBack A P m n = by
      classical
      exact if h : m ≤ n ∧ IsIdempotentElem (P n) ∧ IsIntKerIso (intEvol A n m) (P m) (P n) then
        ((LinearMap.ker (P m : X →ₗ[𝕜] X)).subtypeL.comp
          ((Classical.choose h.2.2).symm : _ →L[𝕜] _)).comp
          ((ContinuousLinearMap.id 𝕜 X - P n).codRestrict (LinearMap.ker (P n : X →ₗ[𝕜] X))
            fun x ↦ by
              rw [LinearMap.mem_ker]; change P n (x - P n x) = 0
              rw [map_sub, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
                DFunLike.congr_fun h.2.1.eq x, sub_self])
      else 0 := rfl

lemma intEvolBack_apply_mem_ker {A P : ℤ → X →L[𝕜] X} {m n : ℤ}
    (hmn : m ≤ n) (hPn : IsIdempotentElem (P n))
    (hiso : IsIntKerIso (intEvol A n m) (P m) (P n)) (x : X) :
    intEvolBack A P m n x ∈ LinearMap.ker (P m : X →ₗ[𝕜] X) := by
  classical
  have h : m ≤ n ∧ IsIdempotentElem (P n) ∧ IsIntKerIso (intEvol A n m) (P m) (P n) :=
    ⟨hmn, hPn, hiso⟩
  rw [intEvolBack, dite_eq_left_of_eq_true (eq_true h)]; exact Submodule.coe_mem _

/-- Left inverse relation: `intEvol A n m ∘ intEvolBack A P m n = id - P n`. -/
theorem intEvol_comp_intEvolBack {A P : ℤ → X →L[𝕜] X} {m n : ℤ}
    (hmn : m ≤ n) (hPn : IsIdempotentElem (P n))
    (hiso : IsIntKerIso (intEvol A n m) (P m) (P n)) :
    (intEvol A n m).comp (intEvolBack A P m n) = ContinuousLinearMap.id 𝕜 X - P n := by
  classical
  have h : m ≤ n ∧ IsIdempotentElem (P n) ∧ IsIntKerIso (intEvol A n m) (P m) (P n) :=
    ⟨hmn, hPn, hiso⟩
  ext x; rw [ContinuousLinearMap.comp_apply, intEvolBack, dite_eq_left_of_eq_true (eq_true h)]
  set e := Classical.choose h.2.2; have he := Classical.choose_spec h.2.2
  let w : LinearMap.ker (P n : X →ₗ[𝕜] X) :=
    ⟨(ContinuousLinearMap.id 𝕜 X - P n) x, sub_proj_mem_ker hPn x⟩
  change intEvol A n m (e.symm w : X) = (ContinuousLinearMap.id 𝕜 X - P n) x
  rw [← he (e.symm w), e.apply_symm_apply]

/-- Uniqueness of `intEvolBack A P m n`: any continuous linear map landing in `ker (P m)` whose
left composition with `intEvol A n m` equals `id - P n` must equal `intEvolBack A P m n`. -/
theorem eq_intEvolBack_of_comp {A P : ℤ → X →L[𝕜] X} {m n : ℤ} {B : X →L[𝕜] X}
    (hmn : m ≤ n) (hPn : IsIdempotentElem (P n))
    (hiso : IsIntKerIso (intEvol A n m) (P m) (P n))
    (hker : ∀ x : X, B x ∈ LinearMap.ker (P m : X →ₗ[𝕜] X))
    (hcomp : (intEvol A n m).comp B = ContinuousLinearMap.id 𝕜 X - P n) :
    B = intEvolBack A P m n := by
  rcases hiso with ⟨e, he⟩; have hcomp_back := intEvol_comp_intEvolBack hmn hPn ⟨e, he⟩; ext x
  have heq : (e ⟨B x, hker x⟩ : X) =
      (e ⟨intEvolBack A P m n x, intEvolBack_apply_mem_ker hmn hPn ⟨e, he⟩ x⟩ : X) := by
    rw [he, he]; exact (DFunLike.congr_fun hcomp x).trans (DFunLike.congr_fun hcomp_back x).symm
  exact congrArg Subtype.val (e.injective (Subtype.ext heq))

lemma proj_comp_intEvolBack {A P : ℤ → X →L[𝕜] X} {m n : ℤ}
    (hmn : m ≤ n) (hPn : IsIdempotentElem (P n))
    (hiso : IsIntKerIso (intEvol A n m) (P m) (P n)) : (P m).comp (intEvolBack A P m n) = 0 :=
  ContinuousLinearMap.ext fun x ↦ intEvolBack_apply_mem_ker hmn hPn hiso x
lemma intEvolBack_comp_proj {A P : ℤ → X →L[𝕜] X} {m n : ℤ}
    (hmn : m ≤ n) (hPn : IsIdempotentElem (P n))
    (hiso : IsIntKerIso (intEvol A n m) (P m) (P n)) : (intEvolBack A P m n).comp (P n) = 0 := by
  rcases hiso with ⟨e, he⟩; have hcomp_back := intEvol_comp_intEvolBack hmn hPn ⟨e, he⟩; ext x
  have hzero : (e ⟨intEvolBack A P m n (P n x),
      intEvolBack_apply_mem_ker hmn hPn ⟨e, he⟩ (P n x)⟩ : X) = (e 0 : X) := by
    rw [map_zero, Submodule.coe_zero, he]
    have h1 := DFunLike.congr_fun hcomp_back (P n x)
    change intEvol A n m (intEvolBack A P m n (P n x)) = P n x - P n (P n x) at h1
    rw [h1, isIdempotentElem_clm_apply hPn x, sub_self]
  exact congrArg Subtype.val (e.injective (Subtype.ext hzero))
lemma intEvolBack_comp_id_sub_proj {A P : ℤ → X →L[𝕜] X} {m n : ℤ}
    (hmn : m ≤ n) (hPn : IsIdempotentElem (P n))
    (hiso : IsIntKerIso (intEvol A n m) (P m) (P n)) :
    (intEvolBack A P m n).comp (ContinuousLinearMap.id 𝕜 X - P n) = intEvolBack A P m n := by
  rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id,
    intEvolBack_comp_proj hmn hPn hiso, sub_zero]
@[simp, grind =] lemma intEvolBack_self {A P : ℤ → X →L[𝕜] X} {n : ℤ}
    (hPn : IsIdempotentElem (P n)) : intEvolBack A P n n = ContinuousLinearMap.id 𝕜 X - P n :=
  (eq_intEvolBack_of_comp le_rfl hPn (by simpa using isIntKerIso_id (P n))
    (sub_proj_mem_ker hPn) (by simp)).symm
/-- Right inverse relation on `ker (P m)`:
`(intEvolBack A P m n).comp ((intEvol A n m).comp (id - P m)) = id - P m`. -/
theorem intEvolBack_comp_intEvol_sub_proj {A P : ℤ → X →L[𝕜] X} {m n : ℤ}
    (hmn : m ≤ n) (hPm : IsIdempotentElem (P m)) (hPn : IsIdempotentElem (P n))
    (hiso : IsIntKerIso (intEvol A n m) (P m) (P n)) :
    (intEvolBack A P m n).comp ((intEvol A n m).comp (ContinuousLinearMap.id 𝕜 X - P m)) =
      ContinuousLinearMap.id 𝕜 X - P m := by
  rcases hiso with ⟨e, he⟩; have hcomp_back := intEvol_comp_intEvolBack hmn hPn ⟨e, he⟩; ext x
  let u : X := (ContinuousLinearMap.id 𝕜 X - P m) x
  have hu_ker : u ∈ LinearMap.ker (P m : X →ₗ[𝕜] X) := sub_proj_mem_ker hPm x
  have hAu_ker : intEvol A n m u ∈ LinearMap.ker (P n : X →ₗ[𝕜] X) := by
    rw [← he ⟨u, hu_ker⟩]; exact (e ⟨u, hu_ker⟩).2
  have heq : (e ⟨intEvolBack A P m n (intEvol A n m u),
      intEvolBack_apply_mem_ker hmn hPn ⟨e, he⟩ (intEvol A n m u)⟩ : X) = (e ⟨u, hu_ker⟩ : X) := by
    rw [he, he]; have h1 := DFunLike.congr_fun hcomp_back (intEvol A n m u)
    change intEvol A n m (intEvolBack A P m n (intEvol A n m u)) =
      intEvol A n m u - P n (intEvol A n m u) at h1
    have hPz : P n (intEvol A n m u) = 0 := LinearMap.mem_ker.mp hAu_ker; rw [h1, hPz, sub_zero]
  exact congrArg Subtype.val (e.injective (Subtype.ext heq))
/-- Backward cocycle law: for `m ≤ k ≤ n`, idempotent `P k, P n`, and kernel isomorphisms on
`(k, m)` and `(n, k)`, `(intEvolBack A P m k).comp (intEvolBack A P k n) = intEvolBack A P m n`. -/
theorem intEvolBack_comp {A P : ℤ → X →L[𝕜] X} {m k n : ℤ}
    (hmk : m ≤ k) (hkn : k ≤ n) (hPk : IsIdempotentElem (P k)) (hPn : IsIdempotentElem (P n))
    (hiso₁ : IsIntKerIso (intEvol A k m) (P m) (P k))
    (hiso₂ : IsIntKerIso (intEvol A n k) (P k) (P n)) :
    (intEvolBack A P m k).comp (intEvolBack A P k n) = intEvolBack A P m n := by
  have hiso : IsIntKerIso (intEvol A n m) (P m) (P n) := by
    rw [← intEvol_comp A hmk hkn]; exact hiso₂.comp hiso₁
  refine eq_intEvolBack_of_comp (le_trans hmk hkn) hPn hiso
    (fun x ↦ intEvolBack_apply_mem_ker hmk hPk hiso₁ _) ?_
  rw [← intEvol_comp A hmk hkn, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc (intEvol A k m), intEvol_comp_intEvolBack hmk hPk hiso₁,
    ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp,
    proj_comp_intEvolBack hkn hPn hiso₂, sub_zero, intEvol_comp_intEvolBack hkn hPn hiso₂]
/-- Intermediate forward cancellation: for `m ≤ k ≤ n`,
`(intEvol A k m).comp (intEvolBack A P m n) = intEvolBack A P k n`. -/
theorem intEvol_comp_intEvolBack_le {A P : ℤ → X →L[𝕜] X} {m k n : ℤ}
    (hmk : m ≤ k) (hkn : k ≤ n) (hPk : IsIdempotentElem (P k)) (hPn : IsIdempotentElem (P n))
    (hiso₁ : IsIntKerIso (intEvol A k m) (P m) (P k))
    (hiso₂ : IsIntKerIso (intEvol A n k) (P k) (P n)) :
    (intEvol A k m).comp (intEvolBack A P m n) = intEvolBack A P k n := by
  rw [← intEvolBack_comp hmk hkn hPk hPn hiso₁ hiso₂, ← ContinuousLinearMap.comp_assoc,
    intEvol_comp_intEvolBack hmk hPk hiso₁, ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.id_comp, proj_comp_intEvolBack hkn hPn hiso₂, sub_zero]
/-- When `intEvol A n m` is a unit intertwining `P m` and `P n`, `intEvolBack A P m n` equals
`(clmInv (intEvol A n m)).comp (id - P n)`. -/
theorem intEvolBack_eq_clmInv_comp {A P : ℤ → X →L[𝕜] X} {m n : ℤ}
    (hmn : m ≤ n) (hPn : IsIdempotentElem (P n)) (hunit : IsUnit (intEvol A n m))
    (hcomm : (intEvol A n m).comp (P m) = (P n).comp (intEvol A n m)) :
    intEvolBack A P m n = (clmInv (intEvol A n m)).comp (ContinuousLinearMap.id 𝕜 X - P n) := by
  symm; refine eq_intEvolBack_of_comp hmn hPn (isIntKerIso_of_isUnit hunit hcomm) (fun x ↦ ?_) ?_
  · rw [LinearMap.mem_ker]; let y : X := (ContinuousLinearMap.id 𝕜 X - P n) x
    have hy : P n y = 0 := LinearMap.mem_ker.mp (sub_proj_mem_ker hPn x)
    have hT : intEvol A n m (P m (clmInv (intEvol A n m) y)) = 0 := by
      have h1 := DFunLike.congr_fun hcomm (clmInv (intEvol A n m) y)
      change intEvol A n m (P m (clmInv (intEvol A n m) y)) =
        P n (intEvol A n m (clmInv (intEvol A n m) y)) at h1
      rw [h1, comp_clmInv_apply_of_isUnit hunit y, hy]
    change P m (clmInv (intEvol A n m) y) = 0
    simpa [clmInv_comp_apply_of_isUnit hunit] using congrArg (clmInv (intEvol A n m)) hT
  · rw [← ContinuousLinearMap.comp_assoc, comp_clmInv_of_isUnit hunit, ContinuousLinearMap.id_comp]
end KernelAndBack

section DichotomyDefs
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {X : Type*} [NormedAddCommGroup X]
  [NormedSpace 𝕜 X]
/-- Explicit-constant uniform exponential dichotomy on `J : Set ℤ` for `x_{n+1} = A_n x_n`
relative to projections `P`, with constant `K > 0` and exponent `α > 0`. -/
@[expose] def HasIntExpDichotomyWith (J : Set ℤ) (A P : ℤ → X →L[𝕜] X) (K α : ℝ) : Prop :=
  0 < K ∧ 0 < α ∧ (∀ n ∈ J, IsIdempotentElem (P n)) ∧
  (∀ n ∈ stepDomain J, (A n).comp (P n) = (P (n + 1)).comp (A n) ∧
    IsIntKerIso (A n) (P n) (P (n + 1))) ∧
  (∀ m ∈ J, ∀ n ∈ J, n ≤ m → ‖(intEvol A m n).comp (P n)‖ ≤ K * Real.exp (-α * (m - n))) ∧
  (∀ m ∈ J, ∀ n ∈ J, m ≤ n → ‖intEvolBack A P m n‖ ≤ K * Real.exp (-α * (n - m)))
lemma hasIntExpDichotomyWith_def (J : Set ℤ) (A P : ℤ → X →L[𝕜] X) (K α : ℝ) :
    HasIntExpDichotomyWith J A P K α ↔
      0 < K ∧ 0 < α ∧ (∀ n ∈ J, IsIdempotentElem (P n)) ∧
      (∀ n ∈ stepDomain J, (A n).comp (P n) = (P (n + 1)).comp (A n) ∧
        IsIntKerIso (A n) (P n) (P (n + 1))) ∧
      (∀ m ∈ J, ∀ n ∈ J, n ≤ m → ‖(intEvol A m n).comp (P n)‖ ≤ K * Real.exp (-α * (m - n))) ∧
      (∀ m ∈ J, ∀ n ∈ J, m ≤ n → ‖intEvolBack A P m n‖ ≤ K * Real.exp (-α * (n - m))) := Iff.rfl
@[grind =] lemma hasIntExpDichotomyWith_iff {J : Set ℤ} {A P : ℤ → X →L[𝕜] X} {K α : ℝ} :
    HasIntExpDichotomyWith J A P K α ↔
      0 < K ∧ 0 < α ∧ (∀ n ∈ J, IsIdempotentElem (P n)) ∧
      (∀ n ∈ stepDomain J, (A n).comp (P n) = (P (n + 1)).comp (A n) ∧
        IsIntKerIso (A n) (P n) (P (n + 1))) ∧
      (∀ m ∈ J, ∀ n ∈ J, n ≤ m → ‖(intEvol A m n).comp (P n)‖ ≤ K * Real.exp (-α * (m - n))) ∧
      (∀ m ∈ J, ∀ n ∈ J, m ≤ n → ‖intEvolBack A P m n‖ ≤ K * Real.exp (-α * (n - m))) := Iff.rfl
/-- Uniform exponential dichotomy on `J : Set ℤ` relative to a fixed projection family `P`. -/
@[expose] def HasIntExpDichotomyRel (J : Set ℤ) (A P : ℤ → X →L[𝕜] X) : Prop :=
  ∃ K α : ℝ, HasIntExpDichotomyWith J A P K α
lemma hasIntExpDichotomyRel_def (J : Set ℤ) (A P : ℤ → X →L[𝕜] X) :
    HasIntExpDichotomyRel J A P ↔ ∃ K α : ℝ, HasIntExpDichotomyWith J A P K α := Iff.rfl
@[grind =] lemma hasIntExpDichotomyRel_iff {J : Set ℤ} {A P : ℤ → X →L[𝕜] X} :
    HasIntExpDichotomyRel J A P ↔ ∃ K α : ℝ, HasIntExpDichotomyWith J A P K α := Iff.rfl
/-- Existence of a uniform exponential dichotomy on `J : Set ℤ` for `x_{n+1} = A_n x_n`. -/
@[expose] def HasIntExpDichotomy (J : Set ℤ) (A : ℤ → X →L[𝕜] X) : Prop :=
  ∃ P : ℤ → X →L[𝕜] X, HasIntExpDichotomyRel J A P
lemma hasIntExpDichotomy_def (J : Set ℤ) (A : ℤ → X →L[𝕜] X) :
    HasIntExpDichotomy J A ↔ ∃ P : ℤ → X →L[𝕜] X, HasIntExpDichotomyRel J A P := Iff.rfl
@[grind =] lemma hasIntExpDichotomy_iff {J : Set ℤ} {A : ℤ → X →L[𝕜] X} :
    HasIntExpDichotomy J A ↔ ∃ P : ℤ → X →L[𝕜] X, HasIntExpDichotomyRel J A P := Iff.rfl
namespace HasIntExpDichotomyWith
variable {J J₁ J₂ : Set ℤ} {A A₁ A₂ P : ℤ → X →L[𝕜] X} {K α : ℝ}

lemma pos_K (hd : HasIntExpDichotomyWith J A P K α) : 0 < K := hd.1
lemma pos_α (hd : HasIntExpDichotomyWith J A P K α) : 0 < α := hd.2.1
lemma idempotent (hd : HasIntExpDichotomyWith J A P K α) {n : ℤ} (hn : n ∈ J) :
    IsIdempotentElem (P n) := hd.2.2.1 n hn
lemma comm_step (hd : HasIntExpDichotomyWith J A P K α) {n : ℤ} (hn : n ∈ stepDomain J) :
    (A n).comp (P n) = (P (n + 1)).comp (A n) := (hd.2.2.2.1 n hn).1
lemma isIntKerIso_step (hd : HasIntExpDichotomyWith J A P K α) {n : ℤ} (hn : n ∈ stepDomain J) :
    IsIntKerIso (A n) (P n) (P (n + 1)) := (hd.2.2.2.1 n hn).2
lemma norm_stable_le (hd : HasIntExpDichotomyWith J A P K α) {m n : ℤ} (hm : m ∈ J) (hn : n ∈ J)
    (hnm : n ≤ m) : ‖(intEvol A m n).comp (P n)‖ ≤ K * Real.exp (-α * (m - n)) :=
  hd.2.2.2.2.1 m hm n hn hnm
lemma norm_unstable_le (hd : HasIntExpDichotomyWith J A P K α) {m n : ℤ} (hm : m ∈ J) (hn : n ∈ J)
    (hmn : m ≤ n) : ‖intEvolBack A P m n‖ ≤ K * Real.exp (-α * (n - m)) :=
  hd.2.2.2.2.2 m hm n hn hmn

/-- Multi-step projection intertwining under `HasIntExpDichotomyWith`. -/
theorem comm_intEvol (hJ : J.OrdConnected) (hd : HasIntExpDichotomyWith J A P K α)
    {m n : ℤ} (hm : m ∈ J) (hn : n ∈ J) (hnm : n ≤ m) :
    (intEvol A m n).comp (P n) = (P m).comp (intEvol A m n) :=
  intEvol_commute_proj_of_ordConnected hJ (fun _ hk ↦ hd.comm_step hk) hm hn hnm
/-- Multi-step kernel-restriction isomorphism under `HasIntExpDichotomyWith`. -/
theorem isIntKerIso_intEvol (hJ : J.OrdConnected) (hd : HasIntExpDichotomyWith J A P K α)
    {m n : ℤ} (hm : m ∈ J) (hn : n ∈ J) (hnm : n ≤ m) :
    IsIntKerIso (intEvol A m n) (P n) (P m) :=
  intEvol_isIntKerIso_of_ordConnected hJ (fun _ hk ↦ hd.isIntKerIso_step hk) hm hn hnm
/-- Uniform bound `‖P n‖ ≤ K` for `n ∈ J`. -/
theorem norm_proj_le (hd : HasIntExpDichotomyWith J A P K α) {n : ℤ} (hn : n ∈ J) :
    ‖P n‖ ≤ K := by simpa using hd.norm_stable_le hn hn le_rfl
/-- Uniform complementary projection bound `‖id - P n‖ ≤ K` for `n ∈ J`. -/
theorem norm_id_sub_proj_le (hd : HasIntExpDichotomyWith J A P K α) {n : ℤ} (hn : n ∈ J) :
    ‖ContinuousLinearMap.id 𝕜 X - P n‖ ≤ K := by
  simpa [intEvolBack_self (hd.idempotent hn)] using hd.norm_unstable_le hn hn le_rfl
/-- Constancy of `Module.rank 𝕜 (ker (P m))` across an order-connected interval `J`. -/
theorem rank_ker_proj_eq (hJ : J.OrdConnected) (hd : HasIntExpDichotomyWith J A P K α)
    {m n : ℤ} (hm : m ∈ J) (hn : n ∈ J) :
    Module.rank 𝕜 (LinearMap.ker (P m : X →ₗ[𝕜] X)) =
      Module.rank 𝕜 (LinearMap.ker (P n : X →ₗ[𝕜] X)) := by
  rcases le_total n m with hnm | hmn
  · rcases hd.isIntKerIso_intEvol hJ hm hn hnm with ⟨e, _⟩; exact e.toLinearEquiv.rank_eq.symm
  · rcases hd.isIntKerIso_intEvol hJ hn hm hmn with ⟨e, _⟩; exact e.toLinearEquiv.rank_eq
/-- Monotonicity of `HasIntExpDichotomyWith` under subset inclusion `J₁ ⊆ J₂`. -/
theorem mono (hsub : J₁ ⊆ J₂) (hd : HasIntExpDichotomyWith J₂ A P K α) :
    HasIntExpDichotomyWith J₁ A P K α :=
  ⟨hd.pos_K, hd.pos_α, fun _ hn ↦ hd.idempotent (hsub hn),
   fun _ hn ↦ ⟨hd.comm_step (stepDomain_mono hsub hn),
     hd.isIntKerIso_step (stepDomain_mono hsub hn)⟩,
   fun _ hm _ hn hnm ↦ hd.norm_stable_le (hsub hm) (hsub hn) hnm,
   fun _ hm _ hn hmn ↦ hd.norm_unstable_le (hsub hm) (hsub hn) hmn⟩

private lemma intEvolBack_eq_zero_of_not_isIntKerIso {A P : ℤ → X →L[𝕜] X} {m n : ℤ}
    (hnot : ¬ IsIntKerIso (intEvol A n m) (P m) (P n)) : intEvolBack A P m n = 0 := by
  classical rw [intEvolBack_def]; split_ifs with hp <;> [exact absurd hp.2.2 hnot; rfl]
private lemma intEvolBack_congrOn {J : Set ℤ} (hJ : J.OrdConnected) {A₁ A₂ P : ℤ → X →L[𝕜] X}
    (heq : Set.EqOn A₁ A₂ (stepDomain J)) {m n : ℤ} (hm : m ∈ J) (hn : n ∈ J) (hmn : m ≤ n)
    (hPn : IsIdempotentElem (P n)) : intEvolBack A₁ P m n = intEvolBack A₂ P m n := by
  have hev : intEvol A₁ n m = intEvol A₂ n m := intEvol_congrOn hJ heq hn hm
  by_cases hiso₁ : IsIntKerIso (intEvol A₁ n m) (P m) (P n)
  · have hiso₂ : IsIntKerIso (intEvol A₂ n m) (P m) (P n) := hev ▸ hiso₁
    refine eq_intEvolBack_of_comp hmn hPn hiso₂ (intEvolBack_apply_mem_ker hmn hPn hiso₁) ?_
    rw [← hev]; exact intEvol_comp_intEvolBack hmn hPn hiso₁
  · have hiso₂ : ¬ IsIntKerIso (intEvol A₂ n m) (P m) (P n) := hev ▸ hiso₁
    rw [intEvolBack_eq_zero_of_not_isIntKerIso hiso₁, intEvolBack_eq_zero_of_not_isIntKerIso hiso₂]
/-- Congruence of `HasIntExpDichotomyWith` when `A₁` and `A₂` agree on `stepDomain J`. -/
theorem congr (hJ : J.OrdConnected) (heq : Set.EqOn A₁ A₂ (stepDomain J))
    (hd : HasIntExpDichotomyWith J A₁ P K α) : HasIntExpDichotomyWith J A₂ P K α := by
  refine ⟨hd.pos_K, hd.pos_α, fun _ hn ↦ hd.idempotent hn, fun n hn ↦ ?_,
    fun m hm n hn hnm ↦ ?_, fun m hm n hn hmn ↦ ?_⟩
  · rw [← heq hn]; exact ⟨hd.comm_step hn, hd.isIntKerIso_step hn⟩
  · rw [← intEvol_congrOn hJ heq hm hn]; exact hd.norm_stable_le hm hn hnm
  · rw [← intEvolBack_congrOn hJ heq hm hn hmn (hd.idempotent hn)]
    exact hd.norm_unstable_le hm hn hmn
/-- Equivalence of `HasIntExpDichotomyWith` under agreement on `stepDomain J`. -/
theorem congr_iff (hJ : J.OrdConnected) (heq : Set.EqOn A₁ A₂ (stepDomain J)) :
    HasIntExpDichotomyWith J A₁ P K α ↔ HasIntExpDichotomyWith J A₂ P K α :=
  ⟨congr hJ heq, congr hJ heq.symm⟩
end HasIntExpDichotomyWith

/-- Monotonicity of `HasIntExpDichotomyRel` under subset inclusion `J₁ ⊆ J₂`. -/
theorem HasIntExpDichotomyRel.mono {J₁ J₂ : Set ℤ} {A P : ℤ → X →L[𝕜] X} (hsub : J₁ ⊆ J₂)
    (hd : HasIntExpDichotomyRel J₂ A P) : HasIntExpDichotomyRel J₁ A P :=
  let ⟨K, α, h⟩ := hd; ⟨K, α, h.mono hsub⟩
/-- Monotonicity of `HasIntExpDichotomy` under subset inclusion `J₁ ⊆ J₂`. -/
theorem HasIntExpDichotomy.mono {J₁ J₂ : Set ℤ} {A : ℤ → X →L[𝕜] X} (hsub : J₁ ⊆ J₂)
    (hd : HasIntExpDichotomy J₂ A) : HasIntExpDichotomy J₁ A :=
  let ⟨P, h⟩ := hd; ⟨P, h.mono hsub⟩
/-- Congruence equivalence for `HasIntExpDichotomyRel` on `stepDomain J`. -/
theorem HasIntExpDichotomyRel.congr_iff {J : Set ℤ} {A₁ A₂ P : ℤ → X →L[𝕜] X}
    (hJ : J.OrdConnected) (heq : Set.EqOn A₁ A₂ (stepDomain J)) :
    HasIntExpDichotomyRel J A₁ P ↔ HasIntExpDichotomyRel J A₂ P :=
  ⟨fun ⟨K, α, h⟩ ↦ ⟨K, α, h.congr hJ heq⟩, fun ⟨K, α, h⟩ ↦ ⟨K, α, h.congr hJ heq.symm⟩⟩
/-- Congruence equivalence for `HasIntExpDichotomy` on `stepDomain J`. -/
theorem HasIntExpDichotomy.congr_iff {J : Set ℤ} {A₁ A₂ : ℤ → X →L[𝕜] X}
    (hJ : J.OrdConnected) (heq : Set.EqOn A₁ A₂ (stepDomain J)) :
    HasIntExpDichotomy J A₁ ↔ HasIntExpDichotomy J A₂ := by
  simp only [hasIntExpDichotomy_iff, HasIntExpDichotomyRel.congr_iff hJ heq]
end DichotomyDefs

section ConjugacyAndProduct

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {X : Type*} [NormedAddCommGroup X]
  [NormedSpace 𝕜 X] {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

private abbrev conjOp (e : X ≃L[𝕜] Y) (T : X →L[𝕜] X) : Y →L[𝕜] Y :=
  (e : X →L[𝕜] Y).comp (T.comp (e.symm : Y →L[𝕜] X))
private lemma opNorm_conj_le (e : X ≃L[𝕜] Y) (T : X →L[𝕜] X) :
    ‖conjOp e T‖ ≤ ‖(e : X →L[𝕜] Y)‖ * ‖(e.symm : Y →L[𝕜] X)‖ * ‖T‖ := by
  calc ‖conjOp e T‖ ≤ ‖(e : X →L[𝕜] Y)‖ * ‖T.comp (e.symm : Y →L[𝕜] X)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖(e : X →L[𝕜] Y)‖ * (‖T‖ * ‖(e.symm : Y →L[𝕜] X)‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ = ‖(e : X →L[𝕜] Y)‖ * ‖(e.symm : Y →L[𝕜] X)‖ * ‖T‖ := by ring
private lemma isIdempotentElem_conj (e : X ≃L[𝕜] Y) {P : X →L[𝕜] X} (hP : IsIdempotentElem P) :
    IsIdempotentElem (conjOp e P) := by
  rw [IsIdempotentElem]; ext y; change e (P (e.symm (e (P (e.symm y))))) = e (P (e.symm y))
  rw [e.symm_apply_apply, isIdempotentElem_clm_apply hP]
private lemma intEvolAux_conj (e : X ≃L[𝕜] Y) (A : ℤ → X →L[𝕜] X) (n : ℤ) :
    ∀ d : ℕ, intEvolAux (fun k ↦ conjOp e (A k)) n d = conjOp e (intEvolAux A n d)
  | 0 => by ext; simp
  | d + 1 => by simp only [intEvolAux_succ, intEvolAux_conj e A n d]; ext y; simp
private lemma intEvol_conj (e : X ≃L[𝕜] Y) (A : ℤ → X →L[𝕜] X) (m n : ℤ) :
    intEvol (fun k ↦ conjOp e (A k)) m n = conjOp e (intEvol A m n) :=
  intEvolAux_conj e A n (m - n).toNat

private noncomputable def kerConjEquiv (e : X ≃L[𝕜] Y) (P : X →L[𝕜] X) :
    LinearMap.ker (P : X →ₗ[𝕜] X) ≃L[𝕜] LinearMap.ker ((conjOp e P : Y →L[𝕜] Y) : Y →ₗ[𝕜] Y) :=
  let fwd := ((e : X →L[𝕜] Y).comp (LinearMap.ker (P : X →ₗ[𝕜] X)).subtypeL).codRestrict _
    fun v ↦ by
      rw [LinearMap.mem_ker]; have hv : P v = 0 := LinearMap.mem_ker.mp v.2
      change e (P (e.symm (e v))) = 0; simp [hv]
  let bwd := ((e.symm : Y →L[𝕜] X).comp
      (LinearMap.ker ((conjOp e P : Y →L[𝕜] Y) : Y →ₗ[𝕜] Y)).subtypeL).codRestrict _ fun w ↦ by
    rw [LinearMap.mem_ker]; change P (e.symm w) = 0
    have hw : conjOp e P w = 0 := LinearMap.mem_ker.mp w.2
    change e (P (e.symm w)) = 0 at hw; exact e.injective (by simpa using hw)
  ContinuousLinearEquiv.equivOfInverse fwd bwd
    (fun v ↦ by ext; exact e.symm_apply_apply (v : X))
    (fun w ↦ by ext; exact e.apply_symm_apply (w : Y))

private lemma isIntKerIso_conj (e : X ≃L[𝕜] Y) {T P₁ P₂ : X →L[𝕜] X}
    (hiso : IsIntKerIso T P₁ P₂) : IsIntKerIso (conjOp e T) (conjOp e P₁) (conjOp e P₂) := by
  rcases hiso with ⟨e₀, he₀⟩
  refine ⟨(kerConjEquiv e P₁).symm.trans (e₀.trans (kerConjEquiv e P₂)), fun w ↦ ?_⟩
  change e (e₀ ((kerConjEquiv e P₁).symm w) : X) = e (T (e.symm w)); rw [he₀]; rfl
private lemma intEvolBack_conj (e : X ≃L[𝕜] Y) (A P : ℤ → X →L[𝕜] X) {m n : ℤ}
    (hmn : m ≤ n) (hPn : IsIdempotentElem (P n)) (hiso : IsIntKerIso (intEvol A n m) (P m) (P n)) :
    intEvolBack (fun k ↦ conjOp e (A k)) (fun k ↦ conjOp e (P k)) m n =
      conjOp e (intEvolBack A P m n) := by
  have hiso' : IsIntKerIso (intEvol (fun k ↦ conjOp e (A k)) n m)
      (conjOp e (P m)) (conjOp e (P n)) := by rw [intEvol_conj]; exact isIntKerIso_conj e hiso
  symm; refine eq_intEvolBack_of_comp hmn (isIdempotentElem_conj e hPn) hiso' (fun y ↦ ?_) ?_
  · rw [LinearMap.mem_ker]; change e (P m (e.symm (e (intEvolBack A P m n (e.symm y))))) = 0
    simp [show P m (intEvolBack A P m n (e.symm y)) = 0 from
      intEvolBack_apply_mem_ker hmn hPn hiso (e.symm y)]
  · rw [intEvol_conj]; ext y
    have hc := DFunLike.congr_fun (intEvol_comp_intEvolBack hmn hPn hiso) (e.symm y)
    simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearEquiv.coe_coe] at hc ⊢
    rw [ContinuousLinearEquiv.symm_apply_apply, hc, map_sub, ContinuousLinearEquiv.apply_symm_apply]
/-- Topological conjugacy invariance of `HasIntExpDichotomyWith` along `e : X ≃L[𝕜] Y`. -/
theorem HasIntExpDichotomyWith.conj {J : Set ℤ} {A P : ℤ → X →L[𝕜] X} {K α : ℝ}
    (hd : HasIntExpDichotomyWith J A P K α) (e : X ≃L[𝕜] Y) :
    HasIntExpDichotomyWith J
      (fun n ↦ (e : X →L[𝕜] Y).comp ((A n).comp (e.symm : Y →L[𝕜] X)))
      (fun n ↦ (e : X →L[𝕜] Y).comp ((P n).comp (e.symm : Y →L[𝕜] X)))
      (max 1 (‖(e : X →L[𝕜] Y)‖ * ‖(e.symm : Y →L[𝕜] X)‖) * K) α := by
  let C : ℝ := max 1 (‖(e : X →L[𝕜] Y)‖ * ‖(e.symm : Y →L[𝕜] X)‖)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC_ge : ‖(e : X →L[𝕜] Y)‖ * ‖(e.symm : Y →L[𝕜] X)‖ ≤ C := le_max_right _ _
  refine ⟨mul_pos hC_pos hd.pos_K, hd.pos_α, fun _ hn ↦ isIdempotentElem_conj e (hd.idempotent hn),
    fun n hn ↦ ⟨?_, isIntKerIso_conj e (hd.isIntKerIso_step hn)⟩, ?_, ?_⟩
  · ext y; change e (A n (e.symm (e (P n (e.symm y))))) =
        e (P (n + 1) (e.symm (e (A n (e.symm y)))))
    rw [e.symm_apply_apply, e.symm_apply_apply]
    exact congrArg e (DFunLike.congr_fun (hd.comm_step hn) (e.symm y))
  · intro m hm n hn hnm
    have hcomp : (intEvol (fun k ↦ conjOp e (A k)) m n).comp (conjOp e (P n)) =
        conjOp e ((intEvol A m n).comp (P n)) := by rw [intEvol_conj]; ext y; simp
    rw [hcomp]; exact (opNorm_conj_le e _).trans ((mul_le_mul hC_ge
      (hd.norm_stable_le hm hn hnm) (norm_nonneg _) hC_pos.le).trans_eq (by ring))
  · intro m hm n hn hmn
    by_cases hiso : IsIntKerIso (intEvol A n m) (P m) (P n)
    · rw [intEvolBack_conj e A P hmn (hd.idempotent hn) hiso]
      exact (opNorm_conj_le e _).trans ((mul_le_mul hC_ge
        (hd.norm_unstable_le hm hn hmn) (norm_nonneg _) hC_pos.le).trans_eq (by ring))
    · have hnot : ¬ IsIntKerIso (intEvol (fun k ↦ conjOp e (A k)) n m)
          (conjOp e (P m)) (conjOp e (P n)) := fun h' ↦ hiso <| by
        rw [intEvol_conj] at h'; have hback := isIntKerIso_conj e.symm h'
        have hfix : ∀ T : X →L[𝕜] X, conjOp e.symm (conjOp e T) = T := fun T ↦ by ext x; simp
        simp only [hfix] at hback; exact hback
      rw [HasIntExpDichotomyWith.intEvolBack_eq_zero_of_not_isIntKerIso hnot, norm_zero]
      exact mul_nonneg (mul_pos hC_pos hd.pos_K).le (Real.exp_pos _).le
/-- Topological conjugacy invariance of `HasIntExpDichotomyRel` along `e : X ≃L[𝕜] Y`. -/
theorem hasIntExpDichotomyRel_conj_iff {J : Set ℤ} {A P : ℤ → X →L[𝕜] X} (e : X ≃L[𝕜] Y) :
    HasIntExpDichotomyRel J
        (fun n ↦ (e : X →L[𝕜] Y).comp ((A n).comp (e.symm : Y →L[𝕜] X)))
        (fun n ↦ (e : X →L[𝕜] Y).comp ((P n).comp (e.symm : Y →L[𝕜] X))) ↔
      HasIntExpDichotomyRel J A P := by
  constructor
  · rintro ⟨K, α, h⟩; have hback := h.conj e.symm
    have hfix : ∀ F : ℤ → X →L[𝕜] X, (fun n ↦ conjOp e.symm (conjOp e (F n))) = F := fun F ↦ by
      funext n; ext x; simp
    rw [hfix, hfix] at hback; exact ⟨_, α, hback⟩
  · rintro ⟨K, α, h⟩; exact ⟨_, α, h.conj e⟩
/-- Topological conjugacy invariance of `HasIntExpDichotomy` along `e : X ≃L[𝕜] Y`. -/
theorem hasIntExpDichotomy_conj_iff {J : Set ℤ} {A : ℤ → X →L[𝕜] X} (e : X ≃L[𝕜] Y) :
    HasIntExpDichotomy J (fun n ↦ (e : X →L[𝕜] Y).comp ((A n).comp (e.symm : Y →L[𝕜] X))) ↔
      HasIntExpDichotomy J A := by
  constructor
  · rintro ⟨Q, hQ⟩; refine ⟨fun n ↦ conjOp e.symm (Q n), (hasIntExpDichotomyRel_conj_iff e).mp ?_⟩
    have hQ' : (fun n ↦ conjOp e (conjOp e.symm (Q n))) = Q := by funext n; ext y; simp
    simpa only [hQ'] using hQ
  · rintro ⟨P, hP⟩; exact ⟨_, (hasIntExpDichotomyRel_conj_iff e).mpr hP⟩

private lemma opNorm_prodMap_le (f : X →L[𝕜] X) (g : Y →L[𝕜] Y) : ‖f.prodMap g‖ ≤ max ‖f‖ ‖g‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (norm_nonneg f)) fun ⟨x, y⟩ ↦ ?_
  change ‖(f x, g y)‖ ≤ max ‖f‖ ‖g‖ * ‖(x, y)‖; rw [Prod.norm_def, Prod.norm_def]
  exact max_le ((f.le_opNorm x).trans (mul_le_mul (le_max_left _ _) (le_max_left _ _)
      (norm_nonneg x) (le_max_of_le_left (norm_nonneg f))))
    ((g.le_opNorm y).trans (mul_le_mul (le_max_right _ _) (le_max_right _ _)
      (norm_nonneg y) (le_max_of_le_left (norm_nonneg f))))
private lemma max_mul_exp_le {K₁ K₂ α₁ α₂ d : ℝ} (hK₁ : 0 ≤ K₁) (hd : 0 ≤ d)
    {a b : ℝ} (ha : a ≤ K₁ * Real.exp (-α₁ * d)) (hb : b ≤ K₂ * Real.exp (-α₂ * d)) :
    max a b ≤ max K₁ K₂ * Real.exp (-min α₁ α₂ * d) := by
  have hK : 0 ≤ max K₁ K₂ := le_max_of_le_left hK₁
  have he₁ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left α₁ α₂)) hd)
  have he₂ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right α₁ α₂)) hd)
  exact max_le (ha.trans (mul_le_mul (le_max_left _ _) he₁ (Real.exp_pos _).le hK))
    (hb.trans (mul_le_mul (le_max_right _ _) he₂ (Real.exp_pos _).le hK))
private lemma intEvolAux_prodMap (A₁ : ℤ → X →L[𝕜] X) (A₂ : ℤ → Y →L[𝕜] Y) (n : ℤ) :
    ∀ d : ℕ, intEvolAux (fun k ↦ (A₁ k).prodMap (A₂ k)) n d =
      (intEvolAux A₁ n d).prodMap (intEvolAux A₂ n d)
  | 0 => ContinuousLinearMap.ext fun _ ↦ Prod.ext rfl rfl
  | d + 1 => by simp only [intEvolAux_succ, intEvolAux_prodMap A₁ A₂ n d]
                exact ContinuousLinearMap.ext fun _ ↦ Prod.ext rfl rfl
private lemma intEvol_prodMap (A₁ : ℤ → X →L[𝕜] X) (A₂ : ℤ → Y →L[𝕜] Y) (m n : ℤ) :
    intEvol (fun k ↦ (A₁ k).prodMap (A₂ k)) m n = (intEvol A₁ m n).prodMap (intEvol A₂ m n) :=
  intEvolAux_prodMap A₁ A₂ n (m - n).toNat

private noncomputable def kerProdEquiv (P₁ : X →L[𝕜] X) (P₂ : Y →L[𝕜] Y) :
    LinearMap.ker ((P₁.prodMap P₂ : (X × Y) →L[𝕜] (X × Y)) : (X × Y) →ₗ[𝕜] (X × Y)) ≃L[𝕜]
      LinearMap.ker (P₁ : X →ₗ[𝕜] X) × LinearMap.ker (P₂ : Y →ₗ[𝕜] Y) :=
  let K := LinearMap.ker ((P₁.prodMap P₂ : (X × Y) →L[𝕜] (X × Y)) : (X × Y) →ₗ[𝕜] (X × Y))
  let p₁ : K →L[𝕜] LinearMap.ker (P₁ : X →ₗ[𝕜] X) :=
    ((ContinuousLinearMap.fst 𝕜 X Y).comp K.subtypeL).codRestrict _ fun w ↦
      congrArg Prod.fst (LinearMap.mem_ker.mp w.2)
  let p₂ : K →L[𝕜] LinearMap.ker (P₂ : Y →ₗ[𝕜] Y) :=
    ((ContinuousLinearMap.snd 𝕜 X Y).comp K.subtypeL).codRestrict _ fun w ↦
      congrArg Prod.snd (LinearMap.mem_ker.mp w.2)
  let bwd : (LinearMap.ker (P₁ : X →ₗ[𝕜] X) × LinearMap.ker (P₂ : Y →ₗ[𝕜] Y)) →L[𝕜] K :=
    ((LinearMap.ker (P₁ : X →ₗ[𝕜] X)).subtypeL.prodMap
      (LinearMap.ker (P₂ : Y →ₗ[𝕜] Y)).subtypeL).codRestrict K fun v ↦
        Prod.ext (LinearMap.mem_ker.mp v.1.2) (LinearMap.mem_ker.mp v.2.2)
  ContinuousLinearEquiv.equivOfInverse (p₁.prod p₂) bwd
    (fun _ ↦ Subtype.ext (Prod.ext rfl rfl)) (fun _ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl))

private lemma isIntKerIso_prodMap {T₁ P₁ Q₁ : X →L[𝕜] X} {T₂ P₂ Q₂ : Y →L[𝕜] Y}
    (h₁ : IsIntKerIso T₁ P₁ Q₁) (h₂ : IsIntKerIso T₂ P₂ Q₂) :
    IsIntKerIso (T₁.prodMap T₂) (P₁.prodMap P₂) (Q₁.prodMap Q₂) := by
  rcases h₁ with ⟨e₁, he₁⟩; rcases h₂ with ⟨e₂, he₂⟩
  exact ⟨(kerProdEquiv P₁ P₂).trans ((e₁.prodCongr e₂).trans (kerProdEquiv Q₁ Q₂).symm),
    fun _ ↦ Prod.ext (he₁ _) (he₂ _)⟩

private lemma intEvolBack_prodMap {A₁ P₁ : ℤ → X →L[𝕜] X} {A₂ P₂ : ℤ → Y →L[𝕜] Y}
    {m n : ℤ} (hmn : m ≤ n) (hP₁ : IsIdempotentElem (P₁ n)) (hP₂ : IsIdempotentElem (P₂ n))
    (hiso₁ : IsIntKerIso (intEvol A₁ n m) (P₁ m) (P₁ n))
    (hiso₂ : IsIntKerIso (intEvol A₂ n m) (P₂ m) (P₂ n)) :
    intEvolBack (fun k ↦ (A₁ k).prodMap (A₂ k)) (fun k ↦ (P₁ k).prodMap (P₂ k)) m n =
      (intEvolBack A₁ P₁ m n).prodMap (intEvolBack A₂ P₂ m n) := by
  have hPn : IsIdempotentElem ((P₁ n).prodMap (P₂ n)) := by
    rw [IsIdempotentElem]; exact ContinuousLinearMap.ext fun ⟨x, y⟩ ↦
      Prod.ext (isIdempotentElem_clm_apply hP₁ x) (isIdempotentElem_clm_apply hP₂ y)
  have hiso : IsIntKerIso (intEvol (fun k ↦ (A₁ k).prodMap (A₂ k)) n m)
      ((P₁ m).prodMap (P₂ m)) ((P₁ n).prodMap (P₂ n)) := by
    rw [intEvol_prodMap]; exact isIntKerIso_prodMap hiso₁ hiso₂
  symm; refine eq_intEvolBack_of_comp hmn hPn hiso (fun ⟨x, y⟩ ↦ ?_) ?_
  · rw [LinearMap.mem_ker]; exact Prod.ext (intEvolBack_apply_mem_ker hmn hP₁ hiso₁ x)
      (intEvolBack_apply_mem_ker hmn hP₂ hiso₂ y)
  · rw [intEvol_prodMap]; exact ContinuousLinearMap.ext fun ⟨x, y⟩ ↦
      Prod.ext (DFunLike.congr_fun (intEvol_comp_intEvolBack hmn hP₁ hiso₁) x)
        (DFunLike.congr_fun (intEvol_comp_intEvolBack hmn hP₂ hiso₂) y)

private lemma isIntKerIso_left_of_prodMap {T₁ P₁ Q₁ : X →L[𝕜] X} {T₂ P₂ Q₂ : Y →L[𝕜] Y}
    (h : IsIntKerIso (T₁.prodMap T₂) (P₁.prodMap P₂) (Q₁.prodMap Q₂)) : IsIntKerIso T₁ P₁ Q₁ := by
  rcases h with ⟨e, he⟩; let e' := (kerProdEquiv P₁ P₂).symm.trans (e.trans (kerProdEquiv Q₁ Q₂))
  have he' : ∀ p : LinearMap.ker (P₁ : X →ₗ[𝕜] X) × LinearMap.ker (P₂ : Y →ₗ[𝕜] Y),
      ((e' p).1 : X) = T₁ p.1 ∧ ((e' p).2 : Y) = T₂ p.2 := fun p ↦
    ⟨congrArg Prod.fst (he _), congrArg Prod.snd (he _)⟩
  let KP₁ := LinearMap.ker (P₁ : X →ₗ[𝕜] X); let KP₂ := LinearMap.ker (P₂ : Y →ₗ[𝕜] Y)
  let KQ₁ := LinearMap.ker (Q₁ : X →ₗ[𝕜] X); let KQ₂ := LinearMap.ker (Q₂ : Y →ₗ[𝕜] Y)
  refine ⟨ContinuousLinearEquiv.equivOfInverse
      ((ContinuousLinearMap.fst 𝕜 KQ₁ KQ₂).comp
        ((e' : (KP₁ × KP₂) →L[𝕜] (KQ₁ × KQ₂)).comp (ContinuousLinearMap.inl 𝕜 KP₁ KP₂)))
      ((ContinuousLinearMap.fst 𝕜 KP₁ KP₂).comp
        ((e'.symm : (KQ₁ × KQ₂) →L[𝕜] (KP₁ × KP₂)).comp
          (ContinuousLinearMap.inl 𝕜 KQ₁ KQ₂))) ?_ ?_, fun v ↦ ?_⟩
  · intro v
    have hv2 : (e' (v, (0 : LinearMap.ker (P₂ : Y →ₗ[𝕜] Y)))).2 = 0 :=
      Subtype.ext (by rw [(he' (v, 0)).2]; exact map_zero T₂)
    have hq : ((e' (v, (0 : LinearMap.ker (P₂ : Y →ₗ[𝕜] Y)))).1,
        (0 : LinearMap.ker (Q₂ : Y →ₗ[𝕜] Y))) = e' (v, 0) := Prod.ext rfl hv2.symm
    change (e'.symm ((e' (v, (0 : LinearMap.ker (P₂ : Y →ₗ[𝕜] Y)))).1,
      (0 : LinearMap.ker (Q₂ : Y →ₗ[𝕜] Y)))).1 = v; rw [hq, e'.symm_apply_apply]
  · intro w; let u := e'.symm (w, (0 : LinearMap.ker (Q₂ : Y →ₗ[𝕜] Y)))
    have hu_apply := e'.apply_symm_apply (w, (0 : LinearMap.ker (Q₂ : Y →ₗ[𝕜] Y)))
    have hu_eq : (T₁ u.1, T₂ u.2) = ((w : X), (0 : Y)) := Prod.ext
      ((he' u).1.symm.trans (congrArg (fun p ↦ (p.1 : X)) hu_apply))
      ((he' u).2.symm.trans (congrArg (fun p ↦ (p.2 : Y)) hu_apply))
    have hu2_map : e' (0, u.2) = 0 := Prod.ext
      (Subtype.ext (by rw [(he' (0, u.2)).1]; exact map_zero T₁))
      (Subtype.ext (by rw [(he' (0, u.2)).2]; exact congrArg Prod.snd hu_eq))
    have hu2_zero : u.2 = 0 := congrArg Prod.snd (e'.injective (hu2_map.trans (map_zero e').symm))
    have hinl_u : (u.1, (0 : LinearMap.ker (P₂ : Y →ₗ[𝕜] Y))) = u := Prod.ext rfl hu2_zero.symm
    change (e' (u.1, (0 : LinearMap.ker (P₂ : Y →ₗ[𝕜] Y)))).1 = w
    rw [hinl_u]; exact Subtype.ext (by rw [(he' u).1]; exact congrArg Prod.fst hu_eq)
  · change ((e' (v, (0 : LinearMap.ker (P₂ : Y →ₗ[𝕜] Y)))).1 : X) = T₁ v; exact (he' (v, 0)).1

private lemma isIntKerIso_right_of_prodMap {T₁ P₁ Q₁ : X →L[𝕜] X} {T₂ P₂ Q₂ : Y →L[𝕜] Y}
    (h : IsIntKerIso (T₁.prodMap T₂) (P₁.prodMap P₂) (Q₁.prodMap Q₂)) : IsIntKerIso T₂ P₂ Q₂ := by
  let s := ContinuousLinearEquiv.prodComm 𝕜 X Y; have hswap := isIntKerIso_conj s h
  have hfix : ∀ (A : X →L[𝕜] X) (B : Y →L[𝕜] Y), conjOp s (A.prodMap B) = B.prodMap A :=
    fun _ _ ↦ ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ Prod.ext rfl rfl
  rw [hfix, hfix, hfix] at hswap; exact isIntKerIso_left_of_prodMap hswap

/-- Block-diagonal product stability of `HasIntExpDichotomyWith` on `X × Y`. -/
theorem HasIntExpDichotomyWith.prodMap {J : Set ℤ}
    {A₁ P₁ : ℤ → X →L[𝕜] X} {K₁ α₁ : ℝ} {A₂ P₂ : ℤ → Y →L[𝕜] Y} {K₂ α₂ : ℝ}
    (hd₁ : HasIntExpDichotomyWith J A₁ P₁ K₁ α₁) (hd₂ : HasIntExpDichotomyWith J A₂ P₂ K₂ α₂) :
    HasIntExpDichotomyWith J (fun n ↦ (A₁ n).prodMap (A₂ n))
      (fun n ↦ (P₁ n).prodMap (P₂ n)) (max K₁ K₂) (min α₁ α₂) := by
  have hK_pos : 0 < max K₁ K₂ := lt_of_lt_of_le hd₁.pos_K (le_max_left _ _)
  refine ⟨hK_pos, lt_min hd₁.pos_α hd₂.pos_α, ?_, ?_, ?_, ?_⟩
  · intro n hn; rw [IsIdempotentElem]; exact ContinuousLinearMap.ext fun ⟨x, y⟩ ↦
      Prod.ext (isIdempotentElem_clm_apply (hd₁.idempotent hn) x)
        (isIdempotentElem_clm_apply (hd₂.idempotent hn) y)
  · intro n hn; exact ⟨ContinuousLinearMap.ext fun ⟨x, y⟩ ↦
      Prod.ext (DFunLike.congr_fun (hd₁.comm_step hn) x) (DFunLike.congr_fun (hd₂.comm_step hn) y),
      isIntKerIso_prodMap (hd₁.isIntKerIso_step hn) (hd₂.isIntKerIso_step hn)⟩
  · intro m hm n hn hnm
    have hcomp : (intEvol (fun k ↦ (A₁ k).prodMap (A₂ k)) m n).comp ((P₁ n).prodMap (P₂ n)) =
        ((intEvol A₁ m n).comp (P₁ n)).prodMap ((intEvol A₂ m n).comp (P₂ n)) := by
      rw [intEvol_prodMap]; exact ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ Prod.ext rfl rfl
    rw [hcomp]; exact (opNorm_prodMap_le _ _).trans (max_mul_exp_le hd₁.pos_K.le
      (by exact_mod_cast sub_nonneg.mpr hnm) (hd₁.norm_stable_le hm hn hnm)
      (hd₂.norm_stable_le hm hn hnm))
  · intro m hm n hn hmn
    by_cases hiso₁ : IsIntKerIso (intEvol A₁ n m) (P₁ m) (P₁ n)
    · by_cases hiso₂ : IsIntKerIso (intEvol A₂ n m) (P₂ m) (P₂ n)
      · rw [intEvolBack_prodMap hmn (hd₁.idempotent hn) (hd₂.idempotent hn) hiso₁ hiso₂]
        exact (opNorm_prodMap_le _ _).trans (max_mul_exp_le hd₁.pos_K.le
          (by exact_mod_cast sub_nonneg.mpr hmn) (hd₁.norm_unstable_le hm hn hmn)
          (hd₂.norm_unstable_le hm hn hmn))
      · have hnot : ¬ IsIntKerIso (intEvol (fun k ↦ (A₁ k).prodMap (A₂ k)) n m)
            ((P₁ m).prodMap (P₂ m)) ((P₁ n).prodMap (P₂ n)) := by
          rw [intEvol_prodMap]; exact fun h ↦ hiso₂ (isIntKerIso_right_of_prodMap h)
        rw [HasIntExpDichotomyWith.intEvolBack_eq_zero_of_not_isIntKerIso hnot, norm_zero]
        exact mul_nonneg hK_pos.le (Real.exp_pos _).le
    · have hnot : ¬ IsIntKerIso (intEvol (fun k ↦ (A₁ k).prodMap (A₂ k)) n m)
          ((P₁ m).prodMap (P₂ m)) ((P₁ n).prodMap (P₂ n)) := by
        rw [intEvol_prodMap]; exact fun h ↦ hiso₁ (isIntKerIso_left_of_prodMap h)
      rw [HasIntExpDichotomyWith.intEvolBack_eq_zero_of_not_isIntKerIso hnot, norm_zero]
      exact mul_nonneg hK_pos.le (Real.exp_pos _).le

/-- Block-diagonal product stability of `HasIntExpDichotomyRel` on `X × Y`. -/
theorem HasIntExpDichotomyRel.prodMap {J : Set ℤ}
    {A₁ P₁ : ℤ → X →L[𝕜] X} {A₂ P₂ : ℤ → Y →L[𝕜] Y}
    (hd₁ : HasIntExpDichotomyRel J A₁ P₁) (hd₂ : HasIntExpDichotomyRel J A₂ P₂) :
    HasIntExpDichotomyRel J (fun n ↦ (A₁ n).prodMap (A₂ n)) (fun n ↦ (P₁ n).prodMap (P₂ n)) :=
  let ⟨_, _, h₁⟩ := hd₁; let ⟨_, _, h₂⟩ := hd₂; ⟨_, _, h₁.prodMap h₂⟩
/-- Block-diagonal product stability of `HasIntExpDichotomy` on `X × Y`. -/
theorem HasIntExpDichotomy.prodMap {J : Set ℤ} {A₁ : ℤ → X →L[𝕜] X} {A₂ : ℤ → Y →L[𝕜] Y}
    (hd₁ : HasIntExpDichotomy J A₁) (hd₂ : HasIntExpDichotomy J A₂) :
    HasIntExpDichotomy J (fun n ↦ (A₁ n).prodMap (A₂ n)) :=
  let ⟨_, h₁⟩ := hd₁; let ⟨_, h₂⟩ := hd₂; ⟨_, h₁.prodMap h₂⟩
end ConjugacyAndProduct

/-! ### 4. Bounded-orbit subspaces, dynamical characterizations, obstructions, and witnesses -/

section BoundedOrbits

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {X : Type*} [NormedAddCommGroup X]
  [NormedSpace 𝕜 X]

/-- Stable bounded-orbit subspace at index `m` on `J : Set ℤ`: vectors `v : X` whose forward
orbit `n ↦ ‖intEvol A n m v‖` is bounded above on `{n ∈ J | m ≤ n}`. -/
@[expose] def intStableSubspace (A : ℤ → X →L[𝕜] X) (J : Set ℤ) (m : ℤ) : Submodule 𝕜 X where
  carrier := {v : X | BddAbove ((fun n : ℤ ↦ ‖intEvol A n m v‖) '' {n ∈ J | m ≤ n})}
  zero_mem' := ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩
  add_mem' := by
    rintro u v ⟨M₁, hM₁⟩ ⟨M₂, hM₂⟩
    exact ⟨M₁ + M₂, by
      rintro _ ⟨n, hn, rfl⟩; dsimp only; rw [map_add]
      exact (norm_add_le _ _).trans (add_le_add (hM₁ ⟨n, hn, rfl⟩) (hM₂ ⟨n, hn, rfl⟩))⟩
  smul_mem' := by
    rintro c v ⟨M, hM⟩
    exact ⟨‖c‖ * M, by
      rintro _ ⟨n, hn, rfl⟩; dsimp only; rw [map_smul, norm_smul]
      exact mul_le_mul_of_nonneg_left (hM ⟨n, hn, rfl⟩) (norm_nonneg c)⟩

@[simp, grind =] lemma mem_intStableSubspace_iff {A : ℤ → X →L[𝕜] X} {J : Set ℤ} {m : ℤ} {v : X} :
    v ∈ intStableSubspace A J m ↔
      BddAbove ((fun n : ℤ ↦ ‖intEvol A n m v‖) '' {n ∈ J | m ≤ n}) := Iff.rfl
/-- Unstable bounded-orbit subspace at index `m` on `J : Set ℤ`: vectors `v : X` admitting a
backward solution `x : ℤ → X` with `x m = v`, `x (n + 1) = A n (x n)` for `n ∈ stepDomain J, n < m`,
and `n ↦ ‖x n‖` bounded above on `{n ∈ J | n ≤ m}`. -/
@[expose] def intUnstableSubspace (A : ℤ → X →L[𝕜] X) (J : Set ℤ) (m : ℤ) : Submodule 𝕜 X where
  carrier :=
    {v : X | ∃ x : ℤ → X, BddAbove ((fun n : ℤ ↦ ‖x n‖) '' {n ∈ J | n ≤ m}) ∧
      x m = v ∧ ∀ n ∈ stepDomain J, n < m → x (n + 1) = A n (x n)}
  zero_mem' := ⟨fun _ ↦ 0, ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩, rfl, fun _ _ _ ↦ by simp⟩
  add_mem' := by
    rintro u v ⟨x₁, ⟨M₁, hM₁⟩, hx₁m, hx₁s⟩ ⟨x₂, ⟨M₂, hM₂⟩, hx₂m, hx₂s⟩
    refine ⟨fun n ↦ x₁ n + x₂ n, ⟨M₁ + M₂, ?_⟩, by simp [hx₁m, hx₂m], fun n hn hnm ↦ ?_⟩
    · rintro _ ⟨n, hn, rfl⟩; dsimp only
      exact (norm_add_le _ _).trans (add_le_add (hM₁ ⟨n, hn, rfl⟩) (hM₂ ⟨n, hn, rfl⟩))
    · simp only [hx₁s n hn hnm, hx₂s n hn hnm, map_add]
  smul_mem' := by
    rintro c v ⟨x, ⟨M, hM⟩, hxm, hxs⟩
    refine ⟨fun n ↦ c • x n, ⟨‖c‖ * M, ?_⟩, by simp [hxm], fun n hn hnm ↦ ?_⟩
    · rintro _ ⟨n, hn, rfl⟩; dsimp only; rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hM ⟨n, hn, rfl⟩) (norm_nonneg c)
    · simp only [hxs n hn hnm, map_smul]
@[grind =] lemma mem_intUnstableSubspace_iff {A : ℤ → X →L[𝕜] X} {J : Set ℤ} {m : ℤ} {v : X} :
    v ∈ intUnstableSubspace A J m ↔
      ∃ x : ℤ → X, BddAbove ((fun n : ℤ ↦ ‖x n‖) '' {n ∈ J | n ≤ m}) ∧
        x m = v ∧ ∀ n ∈ stepDomain J, n < m → x (n + 1) = A n (x n) := Iff.rfl
/-- Characterization of `intUnstableSubspace` on `Set.Iic 0` using backward recurrences. -/
theorem mem_intUnstableSubspace_Iic_zero_iff {A : ℤ → X →L[𝕜] X} {m : ℤ} (hm : m ≤ 0) {v : X} :
    v ∈ intUnstableSubspace A (Set.Iic 0) m ↔
      ∃ x : ℤ → X, BddAbove ((fun n : ℤ ↦ ‖x n‖) '' {n : ℤ | n ≤ m}) ∧
        x m = v ∧ ∀ n ≤ m, x n = A (n - 1) (x (n - 1)) := by
  have hset : {n ∈ Set.Iic (0 : ℤ) | n ≤ m} = {n : ℤ | n ≤ m} := Set.ext fun n ↦ by
    simp only [Set.mem_Iic]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans hm, h⟩⟩
  have hstep : ∀ x : ℤ → X,
      (∀ n ∈ stepDomain (Set.Iic 0), n < m → x (n + 1) = A n (x n)) ↔
        (∀ n ≤ m, x n = A (n - 1) (x (n - 1))) := fun x ↦ by
    rw [forall_le_step_sub_one_iff_forall_lt]; simp only [stepDomain_Iic, Set.mem_Iio]
    exact ⟨fun h k hkm ↦ h k (lt_of_lt_of_le hkm hm) hkm, fun h k _ hkm ↦ h k hkm⟩
  rw [mem_intUnstableSubspace_iff, hset]; simp only [hstep]
/-- Characterization of `intUnstableSubspace` on `Set.univ` using backward recurrences. -/
theorem mem_intUnstableSubspace_univ_iff {A : ℤ → X →L[𝕜] X} (m : ℤ) {v : X} :
    v ∈ intUnstableSubspace A Set.univ m ↔
      ∃ x : ℤ → X, BddAbove ((fun n : ℤ ↦ ‖x n‖) '' {n : ℤ | n ≤ m}) ∧
        x m = v ∧ ∀ n ≤ m, x n = A (n - 1) (x (n - 1)) := by
  have hset : {n ∈ (Set.univ : Set ℤ) | n ≤ m} = {n : ℤ | n ≤ m} := by ext; simp
  rw [mem_intUnstableSubspace_iff, hset]
  simp only [stepDomain_univ, Set.mem_univ, forall_true_left, forall_le_step_sub_one_iff_forall_lt]
private lemma exp_neg_mul_sub_le_one {α : ℝ} (hα : 0 < α) {a b : ℤ} (hab : a ≤ b) :
    Real.exp (-α * ((b : ℝ) - (a : ℝ))) ≤ 1 :=
  Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) (sub_nonneg.mpr (Int.cast_le.mpr hab)))
private lemma exp_neg_mul_sub_le_exp {α : ℝ} (hα : 0 < α) {a b : ℤ} {N : ℕ}
    (h : (N : ℤ) ≤ a - b) :
    Real.exp (-α * ((a : ℝ) - (b : ℝ))) ≤ Real.exp (-α * (N : ℝ)) := by
  have h1 : (N : ℝ) ≤ ((a - b : ℤ) : ℝ) := Int.cast_le.mpr h
  rw [Int.cast_sub] at h1
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h1 (neg_nonpos.mpr hα.le))
private lemma eq_zero_of_le_mul_exp_neg {x : X} {K α C : ℝ} (hα : 0 < α)
    (h : ∀ N : ℕ, ‖x‖ ≤ K * Real.exp (-α * (N : ℝ)) * C) : x = 0 := by
  have hlin : Tendsto (fun N : ℕ ↦ -α * (N : ℝ)) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα) tendsto_natCast_atTop_atTop
  have htend : Tendsto (fun N : ℕ ↦ K * Real.exp (-α * (N : ℝ)) * C) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hlin)).mul tendsto_const_nhds)
  exact norm_eq_zero.mp (le_antisymm (ge_of_tendsto htend (Eventually.of_forall h)) (norm_nonneg x))

/-- Dynamical range characterization: on any order-connected set `J` unbounded above,
`range (P m) = intStableSubspace A J m`. -/
theorem range_proj_eq_intStableSubspace {J : Set ℤ} (hJ : J.OrdConnected)
    {A P : ℤ → X →L[𝕜] X} {K α : ℝ} (hd : HasIntExpDichotomyWith J A P K α)
    {m : ℤ} (hm : m ∈ J) (htop : ∀ N : ℤ, ∃ n ∈ J, N ≤ n) :
    LinearMap.range (P m : X →ₗ[𝕜] X) = intStableSubspace A J m := by
  ext v; constructor
  · rintro ⟨u, rfl⟩; refine ⟨K * ‖P m u‖, ?_⟩; rintro _ ⟨n, ⟨hn, hmn⟩, rfl⟩; dsimp only
    change ‖intEvol A n m (P m u)‖ ≤ K * ‖P m u‖
    have hcomp : intEvol A n m (P m u) = ((intEvol A n m).comp (P m)) (P m u) := by
      simp [isIdempotentElem_clm_apply (hd.idempotent hm)]
    rw [hcomp]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      ((hd.norm_stable_le hn hm hmn).trans (by
        simpa using mul_le_mul_of_nonneg_left (exp_neg_mul_sub_le_one hd.pos_α hmn) hd.pos_K.le))
      (norm_nonneg _))
  · rintro ⟨M, hM⟩; let w : X := (ContinuousLinearMap.id 𝕜 X - P m) v
    have hw_zero : w = 0 := eq_zero_of_le_mul_exp_neg hd.pos_α fun N ↦ by
      obtain ⟨n, hn, hN⟩ := htop (m + N); have hmn : m ≤ n := by omega
      have hsub_le : ‖intEvol A n m w‖ ≤ M + K * ‖v‖ := by
        have hp_n : ‖((intEvol A n m).comp (P m)) v‖ ≤ K * ‖v‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
            ((hd.norm_stable_le hn hm hmn).trans (by
              simpa using mul_le_mul_of_nonneg_left
                (exp_neg_mul_sub_le_one hd.pos_α hmn) hd.pos_K.le)) (norm_nonneg _))
        have heq : intEvol A n m w = intEvol A n m v - ((intEvol A n m).comp (P m)) v := by
          simp [w, map_sub]
        rw [heq]; exact (norm_sub_le _ _).trans (add_le_add (hM ⟨n, ⟨hn, hmn⟩, rfl⟩) hp_n)
      have hw_rec : intEvolBack A P m n (intEvol A n m w) = w :=
        DFunLike.congr_fun (intEvolBack_comp_intEvol_sub_proj hmn (hd.idempotent hm)
          (hd.idempotent hn) (hd.isIntKerIso_intEvol hJ hn hm hmn)) v
      calc ‖w‖ = ‖intEvolBack A P m n (intEvol A n m w)‖ := by rw [hw_rec]
        _ ≤ ‖intEvolBack A P m n‖ * ‖intEvol A n m w‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (K * Real.exp (-α * ((n : ℝ) - (m : ℝ)))) * (M + K * ‖v‖) :=
            mul_le_mul (hd.norm_unstable_le hm hn hmn) hsub_le (norm_nonneg _)
              (mul_nonneg hd.pos_K.le (Real.exp_pos _).le)
        _ ≤ K * Real.exp (-α * (N : ℝ)) * (M + K * ‖v‖) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (exp_neg_mul_sub_le_exp hd.pos_α (by omega)) hd.pos_K.le)
              ((norm_nonneg _).trans hsub_le)
    have hsub : v - P m v = 0 := by simpa [w] using hw_zero
    exact ⟨v, (sub_eq_zero.mp hsub).symm⟩

/-- Specialization of `range_proj_eq_intStableSubspace` to `Set.Ici 0` at index `0`. -/
theorem range_proj_zero_eq_intStableSubspace_Ici {A P : ℤ → X →L[𝕜] X} {K α : ℝ}
    (hd : HasIntExpDichotomyWith (Set.Ici 0) A P K α) :
    LinearMap.range (P 0 : X →ₗ[𝕜] X) = intStableSubspace A (Set.Ici 0) 0 :=
  range_proj_eq_intStableSubspace Set.ordConnected_Ici hd (Set.mem_Ici.mpr le_rfl)
    fun N ↦ ⟨max N 0, le_max_right N 0, le_max_left _ _⟩
/-- Specialization of `range_proj_eq_intStableSubspace` to `Set.univ`. -/
theorem range_proj_eq_intStableSubspace_univ {A P : ℤ → X →L[𝕜] X} {K α : ℝ}
    (hd : HasIntExpDichotomyWith Set.univ A P K α) (m : ℤ) :
    LinearMap.range (P m : X →ₗ[𝕜] X) = intStableSubspace A Set.univ m :=
  range_proj_eq_intStableSubspace Set.ordConnected_univ hd (Set.mem_univ m)
    fun N ↦ ⟨N, Set.mem_univ _, le_rfl⟩
private lemma bdd_homog_le_spec {J : Set ℤ} (hJ : J.OrdConnected)
    {A P : ℤ → X →L[𝕜] X} {K α : ℝ} (hd : HasIntExpDichotomyWith J A P K α)
    {m : ℤ} (hm : m ∈ J) (hbot : ∀ N : ℤ, ∃ n ∈ J, n ≤ N)
    {x : ℤ → X} (hbdd : BddAbove ((fun n : ℤ ↦ ‖x n‖) '' {n ∈ J | n ≤ m}))
    (hstep : ∀ k ∈ stepDomain J, k < m → x (k + 1) = A k (x k)) :
    x m ∈ LinearMap.ker (P m : X →ₗ[𝕜] X) ∧ ∀ n ∈ J, n ≤ m → x n = intEvolBack A P n m (x m) := by
  rcases hbdd with ⟨M, hM⟩
  have hM0 : 0 ≤ M := (norm_nonneg (x m)).trans (hM ⟨m, ⟨hm, le_rfl⟩, rfl⟩)
  have hevol : ∀ r ∈ J, r ≤ m → ∀ n ∈ J, n ≤ r → x r = intEvol A r n (x n) :=
    fun r hr _ n hn hnr ↦ by
      refine eq_intEvol_apply_of_ordConnected (J := J ∩ Set.Iic r)
        (hJ.inter Set.ordConnected_Iic) (fun k hk ↦ ?_) ⟨hr, (le_rfl : r ≤ r)⟩ ⟨hn, hnr⟩ hnr
      rcases hk with ⟨⟨hkJ, _⟩, ⟨hk1J, hk1r⟩⟩; have hk1r' : k + 1 ≤ r := Set.mem_Iic.mp hk1r
      exact hstep k ⟨hkJ, hk1J⟩ (by omega)
  have hker_all : ∀ r ∈ J, r ≤ m → P r (x r) = 0 := fun r hr hrm ↦
    eq_zero_of_le_mul_exp_neg hd.pos_α fun N ↦ by
      obtain ⟨n, hn, hnN⟩ := hbot (r - N); have hnr : n ≤ r := by omega
      have hcomm := DFunLike.congr_fun (hd.comm_intEvol hJ hr hn hnr) (x n)
      have hPr : P r (x r) = ((intEvol A r n).comp (P n)) (x n) := by
        rw [hevol r hr hrm n hn hnr]; simpa using hcomm.symm
      rw [hPr]; calc ‖((intEvol A r n).comp (P n)) (x n)‖
            ≤ ‖(intEvol A r n).comp (P n)‖ * ‖x n‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (K * Real.exp (-α * ((r : ℝ) - (n : ℝ)))) * M := mul_le_mul
            (hd.norm_stable_le hr hn hnr) (hM ⟨n, ⟨hn, hnr.trans hrm⟩, rfl⟩)
            (norm_nonneg _) (mul_nonneg hd.pos_K.le (Real.exp_pos _).le)
        _ ≤ K * Real.exp (-α * (N : ℝ)) * M := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (exp_neg_mul_sub_le_exp hd.pos_α (by omega)) hd.pos_K.le) hM0
  refine ⟨hker_all m hm le_rfl, fun n hn hnm ↦ ?_⟩
  have hsub_eq : (ContinuousLinearMap.id 𝕜 X - P n) (x n) = x n := by simp [hker_all n hn hnm]
  have hrec := DFunLike.congr_fun (intEvolBack_comp_intEvol_sub_proj hnm (hd.idempotent hn)
    (hd.idempotent hm) (hd.isIntKerIso_intEvol hJ hm hn hnm)) (x n)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hsub_eq,
    ← hevol m hm le_rfl n hn hnm] at hrec
  exact hrec.symm
/-- Uniqueness of bounded backward solutions on `J`: any solution `x` bounded on `{n ∈ J | n ≤ m}`
is determined by `x n = intEvolBack A P n m (x m)`. -/
theorem eq_intEvolBack_of_bdd_homog {J : Set ℤ} (hJ : J.OrdConnected)
    {A P : ℤ → X →L[𝕜] X} {K α : ℝ} (hd : HasIntExpDichotomyWith J A P K α)
    {m : ℤ} (hm : m ∈ J) (hbot : ∀ N : ℤ, ∃ n ∈ J, n ≤ N) {v : X}
    {x : ℤ → X} (hbdd : BddAbove ((fun n : ℤ ↦ ‖x n‖) '' {n ∈ J | n ≤ m}))
    (hxm : x m = v) (hstep : ∀ k ∈ stepDomain J, k < m → x (k + 1) = A k (x k)) :
    ∀ n ∈ J, n ≤ m → x n = intEvolBack A P n m v := fun n hn hnm ↦ by
  rw [← hxm]; exact (bdd_homog_le_spec hJ hd hm hbot hbdd hstep).2 n hn hnm
/-- Any bounded backward solution on `{n ∈ J | n ≤ m}` with `x m = 0` vanishes identically. -/
theorem eq_zero_of_bdd_homog_le {J : Set ℤ} (hJ : J.OrdConnected)
    {A : ℤ → X →L[𝕜] X} (hd : HasIntExpDichotomy J A)
    {m : ℤ} (hm : m ∈ J) (hbot : ∀ N : ℤ, ∃ n ∈ J, n ≤ N)
    {x : ℤ → X} (hbdd : BddAbove ((fun n : ℤ ↦ ‖x n‖) '' {n ∈ J | n ≤ m}))
    (hxm : x m = 0) (hstep : ∀ k ∈ stepDomain J, k < m → x (k + 1) = A k (x k)) :
    ∀ n ∈ J, n ≤ m → x n = 0 := by
  rcases hd with ⟨P, K, α, hd⟩
  intro n hn hnm; rw [eq_intEvolBack_of_bdd_homog hJ hd hm hbot hbdd hxm hstep n hn hnm, map_zero]
/-- Dynamical kernel characterization: on any order-connected set `J` unbounded below,
`ker (P m) = intUnstableSubspace A J m`. -/
theorem ker_proj_eq_intUnstableSubspace {J : Set ℤ} (hJ : J.OrdConnected)
    {A P : ℤ → X →L[𝕜] X} {K α : ℝ} (hd : HasIntExpDichotomyWith J A P K α)
    {m : ℤ} (hm : m ∈ J) (hbot : ∀ N : ℤ, ∃ n ∈ J, n ≤ N) :
    LinearMap.ker (P m : X →ₗ[𝕜] X) = intUnstableSubspace A J m := by
  ext v; constructor
  · intro hv; refine ⟨fun n ↦ intEvolBack A P n m v, ⟨K * ‖v‖, ?_⟩, ?_, fun k hk hkm ↦ ?_⟩
    · rintro _ ⟨n, ⟨hn, hnm⟩, rfl⟩; dsimp only
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        ((hd.norm_unstable_le hn hm hnm).trans (by
          simpa using mul_le_mul_of_nonneg_left
            (exp_neg_mul_sub_le_one hd.pos_α hnm) hd.pos_K.le)) (norm_nonneg _))
    · dsimp only; have hPv : P m v = 0 := LinearMap.mem_ker.mp hv
      rw [intEvolBack_self (hd.idempotent hm)]; simp [hPv]
    · have hcomp := intEvol_comp_intEvolBack_le (by omega : k ≤ k + 1) (by omega : k + 1 ≤ m)
        (hd.idempotent hk.2) (hd.idempotent hm) (hd.isIntKerIso_intEvol hJ hk.2 hk.1 (by omega))
        (hd.isIntKerIso_intEvol hJ hm hk.2 (by omega))
      simpa only [ContinuousLinearMap.comp_apply, intEvol_add_one_self] using
        (DFunLike.congr_fun hcomp v).symm
  · rintro ⟨x, hbdd, hxm, hstep⟩; simpa [hxm] using (bdd_homog_le_spec hJ hd hm hbot hbdd hstep).1
/-- Specialization of `ker_proj_eq_intUnstableSubspace` to `Set.Iic 0` at index `0`. -/
theorem ker_proj_zero_eq_intUnstableSubspace_Iic {A P : ℤ → X →L[𝕜] X} {K α : ℝ}
    (hd : HasIntExpDichotomyWith (Set.Iic 0) A P K α) :
    LinearMap.ker (P 0 : X →ₗ[𝕜] X) = intUnstableSubspace A (Set.Iic 0) 0 :=
  ker_proj_eq_intUnstableSubspace Set.ordConnected_Iic hd (Set.mem_Iic.mpr le_rfl)
    fun N ↦ ⟨min N 0, min_le_right N 0, min_le_left _ _⟩
/-- Specialization of `ker_proj_eq_intUnstableSubspace` to `Set.univ`. -/
theorem ker_proj_eq_intUnstableSubspace_univ {A P : ℤ → X →L[𝕜] X} {K α : ℝ}
    (hd : HasIntExpDichotomyWith Set.univ A P K α) (m : ℤ) :
    LinearMap.ker (P m : X →ₗ[𝕜] X) = intUnstableSubspace A Set.univ m :=
  ker_proj_eq_intUnstableSubspace Set.ordConnected_univ hd (Set.mem_univ m)
    fun N ↦ ⟨N, Set.mem_univ _, le_rfl⟩
/-- On `ℤ`, an exponential dichotomy admits no nonzero globally bounded homogeneous solution. -/
theorem eq_zero_of_bdd_homog_univ {A : ℤ → X →L[𝕜] X} (hd : HasIntExpDichotomy Set.univ A)
    {x : ℤ → X} (hbdd : BddAbove (Set.range (fun n : ℤ ↦ ‖x n‖)))
    (hstep : ∀ n : ℤ, x (n + 1) = A n (x n)) : ∀ n : ℤ, x n = 0 := by
  rcases hd with ⟨P, K, α, hd⟩; rcases hbdd with ⟨M, hM⟩; intro n
  have hstab : x n ∈ LinearMap.range (P n : X →ₗ[𝕜] X) := by
    rw [range_proj_eq_intStableSubspace_univ hd n]; refine ⟨M, ?_⟩
    rintro _ ⟨k, ⟨_, hnk⟩, rfl⟩; dsimp only
    rw [← eq_intEvol_apply_of_ordConnected Set.ordConnected_univ (fun j _ ↦ hstep j)
      (Set.mem_univ k) (Set.mem_univ n) hnk]; exact hM ⟨k, rfl⟩
  have hunst : x n ∈ LinearMap.ker (P n : X →ₗ[𝕜] X) := by
    rw [ker_proj_eq_intUnstableSubspace_univ hd n]
    exact ⟨x, ⟨M, by rintro _ ⟨k, _, rfl⟩; exact hM ⟨k, rfl⟩⟩, rfl, fun k _ _ ↦ hstep k⟩
  rcases hstab with ⟨u, hu⟩
  have hidem : P n (x n) = x n := by
    rw [← hu]; exact isIdempotentElem_clm_apply (hd.idempotent (Set.mem_univ n)) u
  have hker : P n (x n) = 0 := LinearMap.mem_ker.mp hunst; rw [← hidem, hker]
private lemma intEvol_const_fixedPoint (T : X →L[𝕜] X) {w : X} (hfix : T w = w) (m n : ℤ) :
    intEvol (fun _ : ℤ ↦ T) m n w = w := by
  suffices ∀ d : ℕ, intEvolAux (fun _ : ℤ ↦ T) n d w = w from this (m - n).toNat
  intro d; induction d with | zero => simp | succ d ih => simp [ih, hfix]
/-- Fixed-point obstruction: a constant family `n ↦ T` with a nonzero fixed point `T w = w`
admits no exponential dichotomy on `Set.univ`, `Set.Ici 0`, or `Set.Iic 0`. -/
theorem not_hasIntExpDichotomy_of_fixedPoint {T : X →L[𝕜] X} {w : X} (hw : w ≠ 0)
    (hfix : T w = w) {J : Set ℤ}
    (hJ : J ∈ ({Set.univ, Set.Ici (0 : ℤ), Set.Iic (0 : ℤ)} : Set (Set ℤ))) :
    ¬ HasIntExpDichotomy J (fun _ : ℤ ↦ T) := by
  rintro ⟨P, K, α, hd⟩; rcases hJ with rfl | rfl | rfl
  · exact hw (eq_zero_of_bdd_homog_univ ⟨P, K, α, hd⟩ ⟨‖w‖, by rintro _ ⟨_, rfl⟩; rfl⟩
      (fun _ ↦ hfix.symm) 0)
  · have hmem : w ∈ LinearMap.range (P 0 : X →ₗ[𝕜] X) := by
      rw [range_proj_zero_eq_intStableSubspace_Ici hd]
      exact ⟨‖w‖, by rintro _ ⟨n, _, rfl⟩; simp [intEvol_const_fixedPoint T hfix]⟩
    rcases hmem with ⟨u, hu⟩
    have hPw : P 0 w = w := by
      rw [← hu]; exact isIdempotentElem_clm_apply (hd.idempotent (Set.mem_Ici.mpr le_rfl)) u
    exact hw (eq_zero_of_le_mul_exp_neg hd.pos_α fun N ↦ by
      have h1 := ContinuousLinearMap.le_opNorm ((intEvol (fun _ : ℤ ↦ T) N 0).comp (P 0)) w
      simp only [ContinuousLinearMap.comp_apply, hPw, intEvol_const_fixedPoint T hfix] at h1
      simpa using h1.trans (mul_le_mul_of_nonneg_right (hd.norm_stable_le
        (Int.natCast_nonneg N : (0 : ℤ) ≤ N) (Set.mem_Ici.mpr le_rfl) (Int.natCast_nonneg N))
        (norm_nonneg w)))
  · have hback := eq_intEvolBack_of_bdd_homog Set.ordConnected_Iic hd (Set.mem_Iic.mpr le_rfl)
      (fun N ↦ ⟨min N 0, min_le_right N 0, min_le_left _ _⟩)
      ⟨‖w‖, by rintro _ ⟨_, _, rfl⟩; rfl⟩ rfl (fun _ _ _ ↦ hfix.symm)
    exact hw (eq_zero_of_le_mul_exp_neg hd.pos_α fun N ↦ by
      have hle : -(N : ℤ) ≤ 0 := neg_nonpos.mpr (Int.natCast_nonneg N)
      have h1 := ContinuousLinearMap.le_opNorm (intEvolBack (fun _ : ℤ ↦ T) P (-(N : ℤ)) 0) w
      rw [← hback (-(N : ℤ)) (Set.mem_Iic.mpr hle) hle] at h1
      simpa using h1.trans (mul_le_mul_of_nonneg_right (hd.norm_unstable_le
        (Set.mem_Iic.mpr hle) (Set.mem_Iic.mpr le_rfl) hle) (norm_nonneg w)))
section Compactness
variable [CompleteSpace 𝕜]
/-- Compactness obstruction on `Set.Ici 0`: if `A` has an exponential dichotomy on `Set.Ici 0`
relative to `P` and some `A n` (`n ≥ 0`) is compact, then `ker (P 0)` is finite-dimensional. -/
theorem finiteDimensional_ker_proj_zero_of_isCompactOperator {A P : ℤ → X →L[𝕜] X}
    (hd : HasIntExpDichotomyRel (Set.Ici (0 : ℤ)) A P)
    (hcomp : ∃ n ∈ Set.Ici (0 : ℤ), IsCompactOperator (A n)) :
    FiniteDimensional 𝕜 (LinearMap.ker (P 0 : X →ₗ[𝕜] X)) := by
  rcases hd with ⟨K, α, hd⟩; rcases hcomp with ⟨n, hn, hAn⟩
  rcases hd.isIntKerIso_step (by simpa using hn : n ∈ stepDomain (Set.Ici (0 : ℤ))) with ⟨en, hen⟩
  have hcod : IsCompactOperator (en : LinearMap.ker (P n : X →ₗ[𝕜] X) →
      LinearMap.ker (P (n + 1) : X →ₗ[𝕜] X)) := by
    have hfun : (en : LinearMap.ker (P n : X →ₗ[𝕜] X) → LinearMap.ker (P (n + 1) : X →ₗ[𝕜] X)) =
        Set.codRestrict (A n ∘ (LinearMap.ker (P n : X →ₗ[𝕜] X)).subtypeL)
          (LinearMap.ker (P (n + 1) : X →ₗ[𝕜] X)) (fun v ↦ by
            change A n (v : X) ∈ _; rw [← hen v]; exact (en v).2) := by ext v; exact hen v
    rw [hfun]; exact (hAn.comp_clm (LinearMap.ker (P n : X →ₗ[𝕜] X)).subtypeL).codRestrict _
      (P (n + 1)).isClosed_ker
  have hid_comp : IsCompactOperator (id : LinearMap.ker (P n : X →ₗ[𝕜] X) →
      LinearMap.ker (P n : X →ₗ[𝕜] X)) := by
    have hcomp_id : (id : LinearMap.ker (P n : X →ₗ[𝕜] X) → LinearMap.ker (P n : X →ₗ[𝕜] X)) =
        (en.symm : _ →L[𝕜] _) ∘ en := by ext v; simp
    rw [hcomp_id]; exact hcod.clm_comp
      (en.symm : LinearMap.ker (P (n + 1) : X →ₗ[𝕜] X) →L[𝕜] LinearMap.ker (P n : X →ₗ[𝕜] X))
  have hfin_n : FiniteDimensional 𝕜 (LinearMap.ker (P n : X →ₗ[𝕜] X)) :=
    FiniteDimensional.of_isCompactOperator_id hid_comp
  rcases hd.isIntKerIso_intEvol Set.ordConnected_Ici hn (Set.mem_Ici.mpr le_rfl) hn with ⟨e0, _⟩
  exact e0.symm.toLinearEquiv.finiteDimensional
/-- Cardinal-rank form of `finiteDimensional_ker_proj_zero_of_isCompactOperator`. -/
theorem rank_ker_proj_zero_lt_aleph0_of_isCompactOperator {A P : ℤ → X →L[𝕜] X}
    (hd : HasIntExpDichotomyRel (Set.Ici (0 : ℤ)) A P)
    (hcomp : ∃ n ∈ Set.Ici (0 : ℤ), IsCompactOperator (A n)) :
    Module.rank 𝕜 (LinearMap.ker (P 0 : X →ₗ[𝕜] X)) < Cardinal.aleph0 := by
  have := finiteDimensional_ker_proj_zero_of_isCompactOperator hd hcomp
  exact Module.rank_lt_aleph0 𝕜 _
end Compactness
end BoundedOrbits
section Witnesses
variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
private lemma intEvol_const_smul_id (c : 𝕜) (m n : ℤ) :
    intEvol (fun _ : ℤ ↦ c • ContinuousLinearMap.id 𝕜 X) m n =
      (c ^ (m - n).toNat) • ContinuousLinearMap.id 𝕜 X := by
  suffices ∀ d : ℕ, intEvolAux (fun _ : ℤ ↦ c • ContinuousLinearMap.id 𝕜 X) n d =
      (c ^ d) • ContinuousLinearMap.id 𝕜 X from this (m - n).toNat
  intro d; induction d with
  | zero => simp
  | succ d ih => simp only [intEvolAux_succ, ih]; ext x; simp [pow_succ, mul_comm, smul_smul]
private lemma norm_half_pow_smul_id_le {a b : ℤ} (hab : a ≤ b) :
    ‖((1 / 2 : 𝕜) ^ (b - a).toNat) • ContinuousLinearMap.id 𝕜 X‖ ≤
      1 * Real.exp (-Real.log 2 * ((b : ℝ) - (a : ℝ))) := by
  have hhalf : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hcast : ((b - a).toNat : ℝ) = (b - a : ℤ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
  have hexp : (1 / 2 : ℝ) ^ (b - a).toNat = Real.exp (-Real.log 2 * ((b : ℝ) - (a : ℝ))) := by
    rw [hhalf, ← Real.exp_nat_mul, hcast, Int.cast_sub]; ring_nf
  rw [one_mul, ← hexp, norm_smul, norm_pow, show (1 / 2 : 𝕜) = ((1 / 2 : ℝ) : 𝕜) by push_cast; rfl,
    RCLike.norm_ofReal, abs_of_pos (by norm_num)]
  exact mul_le_of_le_one_right (pow_nonneg (by norm_num) _) ContinuousLinearMap.norm_id_le
/-- Positive witness: `x_{n+1} = (1/2) x_n` has an exponential dichotomy on any `J : Set ℤ`. -/
theorem hasIntExpDichotomy_half_id (J : Set ℤ) :
    HasIntExpDichotomy J (fun _ : ℤ ↦ (1 / 2 : 𝕜) • ContinuousLinearMap.id 𝕜 X) := by
  have hid : IsIdempotentElem (ContinuousLinearMap.id 𝕜 X) := by rw [IsIdempotentElem]; ext; simp
  refine ⟨fun _ ↦ ContinuousLinearMap.id 𝕜 X, 1, Real.log 2, one_pos, Real.log_pos (by norm_num),
    fun _ _ ↦ hid, fun _ _ ↦ ⟨rfl, ⟨ContinuousLinearEquiv.refl 𝕜 _, fun v ↦ by
      have hv : (v : X) = 0 := v.2
      change (v : X) = ((1 / 2 : 𝕜) • ContinuousLinearMap.id 𝕜 X) (v : X); simp [hv]⟩⟩,
    fun m _ n _ hnm ↦ by
      rw [intEvol_const_smul_id (1 / 2 : 𝕜) m n, ContinuousLinearMap.comp_id]
      exact norm_half_pow_smul_id_le hnm,
    fun m _ n _ hmn ↦ by
      have hiso : IsIntKerIso (intEvol (fun _ : ℤ ↦ (1 / 2 : 𝕜) • ContinuousLinearMap.id 𝕜 X) n m)
          (ContinuousLinearMap.id 𝕜 X) (ContinuousLinearMap.id 𝕜 X) :=
        ⟨ContinuousLinearEquiv.refl 𝕜 _, fun v ↦ by
          have hv : (v : X) = 0 := v.2; change (v : X) = intEvol _ n m (v : X); rw [hv, map_zero]⟩
      rw [(eq_intEvolBack_of_comp (B := 0) hmn hid hiso (fun _ ↦ by simp) (by simp)).symm,
        norm_zero, one_mul]; exact (Real.exp_pos _).le⟩
/-- Positive witness: `x_{n+1} = 2 x_n` has an exponential dichotomy on any `J : Set ℤ`. -/
theorem hasIntExpDichotomy_two_id (J : Set ℤ) :
    HasIntExpDichotomy J (fun _ : ℤ ↦ (2 : 𝕜) • ContinuousLinearMap.id 𝕜 X) := by
  have h0 : IsIdempotentElem (0 : X →L[𝕜] X) := by rw [IsIdempotentElem]; ext; simp
  refine ⟨fun _ ↦ 0, 1, Real.log 2, one_pos, Real.log_pos (by norm_num), fun _ _ ↦ h0,
    fun _ _ ↦ by
      have hcomm : ((2 : 𝕜) • ContinuousLinearMap.id 𝕜 X).comp (0 : X →L[𝕜] X) =
          (0 : X →L[𝕜] X).comp ((2 : 𝕜) • ContinuousLinearMap.id 𝕜 X) := by simp
      let eX : X ≃L[𝕜] X := ContinuousLinearEquiv.equivOfInverse
        ((2 : 𝕜) • ContinuousLinearMap.id 𝕜 X) ((1 / 2 : 𝕜) • ContinuousLinearMap.id 𝕜 X)
        (fun _ ↦ by simp [smul_smul]) (fun _ ↦ by simp [smul_smul])
      exact ⟨hcomm, isIntKerIso_of_equiv eX hcomm⟩,
    fun m _ n _ _ ↦ by simp [one_mul, (Real.exp_pos _).le],
    fun m _ n _ hmn ↦ by
      let fwd : X →L[𝕜] X := (2 : 𝕜) ^ (n - m).toNat • ContinuousLinearMap.id 𝕜 X
      let bwd : X →L[𝕜] X := (1 / 2 : 𝕜) ^ (n - m).toNat • ContinuousLinearMap.id 𝕜 X
      let eX : X ≃L[𝕜] X := ContinuousLinearEquiv.equivOfInverse fwd bwd
        (fun _ ↦ by simp [fwd, bwd, smul_smul]) (fun _ ↦ by simp [fwd, bwd, smul_smul])
      have hiso : IsIntKerIso
          (intEvol (fun _ : ℤ ↦ (2 : 𝕜) • ContinuousLinearMap.id 𝕜 X) n m) 0 0 := by
        rw [intEvol_const_smul_id (2 : 𝕜) n m]; exact isIntKerIso_of_equiv eX (by simp)
      have hcomp : (intEvol (fun _ : ℤ ↦ (2 : 𝕜) • ContinuousLinearMap.id 𝕜 X) n m).comp bwd =
          ContinuousLinearMap.id 𝕜 X - 0 := by
        rw [intEvol_const_smul_id (2 : 𝕜) n m, sub_zero]; ext x; simp [bwd, smul_smul]
      rw [(eq_intEvolBack_of_comp hmn h0 hiso (fun _ ↦ by simp) hcomp).symm]
      exact norm_half_pow_smul_id_le hmn⟩
/-- Negative witness: on any nontrivial normed space `X`, the identity family `n ↦ id` has no
exponential dichotomy on `Set.univ`, `Set.Ici 0`, or `Set.Iic 0`. -/
theorem not_hasIntExpDichotomy_id [Nontrivial X] {J : Set ℤ}
    (hJ : J ∈ ({Set.univ, Set.Ici (0 : ℤ), Set.Iic (0 : ℤ)} : Set (Set ℤ))) :
    ¬ HasIntExpDichotomy J (fun _ : ℤ ↦ ContinuousLinearMap.id 𝕜 X) := by
  obtain ⟨w, hw⟩ := exists_ne (0 : X)
  exact not_hasIntExpDichotomy_of_fixedPoint hw (rfl : ContinuousLinearMap.id 𝕜 X w = w) hJ
end Witnesses
end PaperLib.Dynamics
