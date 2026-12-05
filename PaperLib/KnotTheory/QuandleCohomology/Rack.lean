module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Algebra.Quandle
public import Mathlib.LinearAlgebra.Quotient.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Tactic.Abel

/-!
# Right Rack Modules, Pre-Simplicial Differentials, and Two-Term Rack Cohomology

This module develops right modules over racks, pre-simplicial left and right face operators,
anti-commuting left and right rack differentials, degenerate tuples, and two-term distributive rack
cohomology $R$-modules $H^{k,\mathrm{R}}_{\alpha_l, \alpha_r}(M, Q, A)$ on canonical `Mathlib`
carriers (`Shelf`, `Rack`, `Quandle.Dihedral`, `Submodule`, `HasQuotient`).

## Main declarations

- `Rack.RightModule`, `Rack.RightModule.actRightEquiv`, `Rack.RightModule.trivial`,
  `Rack.instRightModuleSelf`, `Rack.instRightModulePUnit`, `Rack.Cochain`, `Rack.faceRight`,
  `Rack.faceLeft`, `Rack.diffRight`, `Rack.diffLeft`, `Rack.twoTermDiff`, `Rack.IsDegenerateTuple`,
  `Rack.twoTermCocycleSubmodule`, `Rack.twoTermCoboundarySubmodule`,
  `Rack.twoTermCoboundaryInCocycle`, `Rack.TwoTermCohomology`, `Rack.twoTermCohomologyMk`.
- `Rack.faceRight_faceRight`, `Rack.faceLeft_faceLeft`, `Rack.faceRight_faceLeft`,
  `Rack.faceRight_faceLeft_succ`, `Rack.diffRight_comp_diffRight`, `Rack.diffLeft_comp_diffLeft`,
  `Rack.diffLeft_comp_diffRight_add_diffRight_comp_diffLeft`, `Rack.twoTermDiff_comp_twoTermDiff`,
  `Rack.diffRight_dihedral_three_ne_zero`, `Rack.diffLeft_dihedral_three_ne_zero`,
  `Rack.twoTermDiff_one_one_dihedral_three_ne_zero`.
-/

@[expose] public section

open scoped Quandles

/-! ### Right Rack Modules -/

namespace Rack

/-- A right module over a rack $Q$: a type $M$ with actions $\triangleleft, \triangleleft^{-1} : M
\to Q \to M$ satisfying $(m \triangleleft b) \triangleleft c = (m \triangleleft c) \triangleleft (b
\triangleleft c)$ (with $b \triangleleft c = c \triangleright b$) and right invertibility. -/
class RightModule (Q : Type*) [outParam (Rack Q)] (M : Type*) where
  /-- Right rack action $m \triangleleft b$ of $b \in Q$ on $m \in M$. -/
  actRight : M → Q → M
  /-- Inverse right rack action $m \triangleleft^{-1} b$ of $b \in Q$ on $m \in M$. -/
  invActRight : M → Q → M
  /-- Right self-distributivity $(m \triangleleft b) \triangleleft c = (m \triangleleft c)
  \triangleleft (c \triangleright b)$. -/
  actRight_self_distrib : ∀ (m : M) (b c : Q),
    actRight (actRight m b) c = actRight (actRight m c) (c ◃ b)
  /-- Right action followed by inverse right action by $b$ is the identity. -/
  invActRight_actRight : ∀ (m : M) (b : Q), invActRight (actRight m b) b = m
  /-- Inverse right action followed by right action by $b$ is the identity. -/
  actRight_invActRight : ∀ (m : M) (b : Q), actRight (invActRight m b) b = m

attribute [simp, grind =] RightModule.invActRight_actRight RightModule.actRight_invActRight

namespace RightModule
section General
variable {Q M : Type*} [Rack Q] [RightModule Q M]
variable (M) in
/-- Permutation of $M$ induced by right rack action of $b \in Q$. -/
def actRightEquiv (b : Q) : M ≃ M :=
  ⟨fun m ↦ actRight m b, fun m ↦ invActRight m b,
    fun m ↦ invActRight_actRight m b, fun m ↦ actRight_invActRight m b⟩

/-- Evaluation of `Rack.RightModule.actRightEquiv` at $m \in M$. -/
@[simp, grind =] theorem actRightEquiv_apply (b : Q) (m : M) :
    actRightEquiv M b m = actRight m b := rfl

/-- Evaluation of `(Rack.RightModule.actRightEquiv M b).symm` at $m \in M$. -/
@[simp, grind =] theorem actRightEquiv_symm_apply (b : Q) (m : M) :
    (actRightEquiv M b).symm m = invActRight m b := rfl

/-- Right rack action by a fixed element $b \in Q$ is injective. -/
theorem actRight_left_inj (b : Q) {m₁ m₂ : M} :
    actRight m₁ b = actRight m₂ b ↔ m₁ = m₂ := (actRightEquiv M b).injective.eq_iff

/-- Mixed right self-distributivity for $(m \triangleleft b) \triangleleft^{-1} c$. -/
theorem actRight_invActRight_distrib (m : M) (b c : Q) :
    invActRight (actRight m b) c = actRight (invActRight m c) (c ◃⁻¹ b) := by
  apply (actRight_left_inj c).mp
  rw [actRight_invActRight, actRight_self_distrib, actRight_invActRight, Rack.act_invAct_eq]

/-- Mixed right self-distributivity for $(m \triangleleft^{-1} b) \triangleleft c$. -/
theorem invActRight_actRight_distrib (m : M) (b c : Q) :
    actRight (invActRight m b) c = invActRight (actRight m c) (c ◃ b) := by
  apply (actRight_left_inj (c ◃ b)).mp
  rw [actRight_invActRight, ← actRight_self_distrib, actRight_invActRight]

/-- Inverse right self-distributivity for $(m \triangleleft^{-1} b) \triangleleft^{-1} c$. -/
theorem invActRight_self_distrib (m : M) (b c : Q) :
    invActRight (invActRight m b) c = invActRight (invActRight m c) (c ◃⁻¹ b) := by
  apply (actRight_left_inj c).mp
  rw [actRight_invActRight, invActRight_actRight_distrib, actRight_invActRight, Rack.act_invAct_eq]
end General

/-- Trivial right $Q$-module structure on any type $M$ ($m \triangleleft b = m$). -/
@[instance_reducible] def trivial (Q M : Type*) [Rack Q] : RightModule Q M :=
  ⟨fun m _ ↦ m, fun m _ ↦ m, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
end RightModule

/-- Canonical self-module structure on a rack $Q$ via $x \triangleleft y = y \triangleright x$
(`Shelf.act y x`) and $x \triangleleft^{-1} y = y \triangleright^{-1} x$ (`Rack.invAct y x`). -/
instance instRightModuleSelf (Q : Type*) [Rack Q] : RightModule Q Q :=
  ⟨fun x y ↦ y ◃ x, fun x y ↦ y ◃⁻¹ x, fun _ _ _ ↦ Shelf.self_distrib,
    fun x y ↦ Rack.invAct_act_eq y x, fun x y ↦ Rack.act_invAct_eq y x⟩

/-- Self-module right action on a rack $Q$ unfolds to `y ◃ x`. -/
@[simp, grind =] theorem self_actRight_eq {Q : Type*} [Rack Q] (x y : Q) :
    RightModule.actRight x y = y ◃ x := rfl

/-- Self-module inverse right action on a rack $Q$ unfolds to `y ◃⁻¹ x`. -/
@[simp, grind =] theorem self_invActRight_eq {Q : Type*} [Rack Q] (x y : Q) :
    RightModule.invActRight x y = y ◃⁻¹ x := rfl

/-- Canonical trivial right $Q$-module instance on `PUnit`. -/
instance instRightModulePUnit (Q : Type*) [Rack Q] : RightModule Q PUnit :=
  RightModule.trivial Q PUnit

/-! ### Rack Cochains, Pre-Simplicial Face Maps, and Two-Term Differentials -/

/-- Rack $k$-cochains $C^k(M, Q, A) = (M \to (\mathrm{Fin}\,k \to Q) \to A)$. -/
abbrev Cochain (M Q : Type*) (k : ℕ) (A : Type*) : Type _ := M → (Fin k → Q) → A

/-- Right pre-simplicial face operator $\partial_i^r : Q^{k+1} \to Q^k$. -/
def faceRight {Q : Type*} {k : ℕ} (i : Fin (k + 1)) (a : Fin (k + 1) → Q) (j : Fin k) : Q :=
  if j.val < i.val then a j.castSucc else a j.succ

/-- Definitional unfolding of `Rack.faceRight`. -/
theorem faceRight_def {Q : Type*} {k : ℕ} (i : Fin (k + 1)) (a : Fin (k + 1) → Q) :
    faceRight i a = fun j : Fin k ↦ if j.val < i.val then a j.castSucc else a j.succ := rfl

/-- Coordinatewise evaluation of `Rack.faceRight`. -/
@[simp, grind =] theorem faceRight_apply {Q : Type*} {k : ℕ} (i : Fin (k + 1))
    (a : Fin (k + 1) → Q) (j : Fin k) :
    faceRight i a j = if j.val < i.val then a j.castSucc else a j.succ := rfl

/-- Left pre-simplicial face operator $\partial_i^l : Q^{k+1} \to Q^k$ over a shelf $Q$. -/
def faceLeft {Q : Type*} [Shelf Q] {k : ℕ} (i : Fin (k + 1)) (a : Fin (k + 1) → Q) (j : Fin k) :
    Q := if j.val < i.val then a i ◃ a j.castSucc else a j.succ

/-- Definitional unfolding of `Rack.faceLeft`. -/
theorem faceLeft_def {Q : Type*} [Shelf Q] {k : ℕ} (i : Fin (k + 1)) (a : Fin (k + 1) → Q) :
    faceLeft i a = fun j : Fin k ↦ if j.val < i.val then a i ◃ a j.castSucc else a j.succ := rfl

/-- Coordinatewise evaluation of `Rack.faceLeft`. -/
@[simp, grind =] theorem faceLeft_apply {Q : Type*} [Shelf Q] {k : ℕ} (i : Fin (k + 1))
    (a : Fin (k + 1) → Q) (j : Fin k) :
    faceLeft i a j = if j.val < i.val then a i ◃ a j.castSucc else a j.succ := rfl

/-- First pre-simplicial identity: $\partial_v^r \partial_u^r(a) = \partial_u^r \partial_{v+1}^r(a)$
for $0 \le u \le v \le k$. -/
theorem faceRight_faceRight {Q : Type*} {k : ℕ} (a : Fin (k + 2) → Q) {u v : Fin (k + 1)}
    (huv : u ≤ v) : faceRight v (faceRight u.castSucc a) = faceRight u (faceRight v.succ a) := by
  have huv_val : u.val ≤ v.val := huv; ext w
  simp only [faceRight_apply, Fin.val_castSucc, Fin.val_succ]; split_ifs <;> first | rfl | omega

/-- Second pre-simplicial identity: $\partial_v^l \partial_u^l(a) = \partial_u^l
\partial_{v+1}^l(a)$ for $0 \le u \le v \le k$ over any shelf $Q$. -/
theorem faceLeft_faceLeft {Q : Type*} [Shelf Q] {k : ℕ} (a : Fin (k + 2) → Q) {u v : Fin (k + 1)}
    (huv : u ≤ v) : faceLeft v (faceLeft u.castSucc a) = faceLeft u (faceLeft v.succ a) := by
  have huv_val : u.val ≤ v.val := huv; ext w
  simp only [faceLeft_apply, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> first | rfl | exact Shelf.self_distrib | omega

/-- Third pre-simplicial identity: $\partial_v^r \partial_u^l(a) = \partial_u^l \partial_{v+1}^r(a)$
for $0 \le u \le v \le k$ over any shelf $Q$. -/
theorem faceRight_faceLeft {Q : Type*} [Shelf Q] {k : ℕ} (a : Fin (k + 2) → Q) {u v : Fin (k + 1)}
    (huv : u ≤ v) : faceRight v (faceLeft u.castSucc a) = faceLeft u (faceRight v.succ a) := by
  have huv_val : u.val ≤ v.val := huv; ext w
  simp only [faceRight_apply, faceLeft_apply, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> first | rfl | omega

/-- Fourth pre-simplicial identity: $\partial_u^r \partial_{v+1}^l(a) = \partial_v^l
\partial_u^r(a)$ for $0 \le u \le v \le k$ over any shelf $Q$. -/
theorem faceRight_faceLeft_succ {Q : Type*} [Shelf Q] {k : ℕ} (a : Fin (k + 2) → Q)
    {u v : Fin (k + 1)} (huv : u ≤ v) :
    faceRight u (faceLeft v.succ a) = faceLeft v (faceRight u.castSucc a) := by
  have huv_val : u.val ≤ v.val := huv; ext w
  simp only [faceRight_apply, faceLeft_apply, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> first | rfl | omega

section Differentials
variable {R M Q : Type*} [CommRing R] {k : ℕ} {A : Type*} [AddCommGroup A] [Module R A]

/-- Right rack differential $d^k_r : C^k(M, Q, A) \to_R C^{k+1}(M, Q, A)$. -/
def diffRight : Cochain M Q k A →ₗ[R] Cochain M Q (k + 1) A where
  toFun φ m a := ∑ i : Fin (k + 1), (-1 : R) ^ (i : ℕ) • φ m (faceRight i a)
  map_add' φ ψ := by ext m a; simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' r φ := by
    ext m a; simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ smul_comm ((-1 : R) ^ (i : ℕ)) r (φ m (faceRight i a))

/-- Definitional unfolding of `Rack.diffRight`. -/
theorem diffRight_def (φ : Cochain M Q k A) (m : M) (a : Fin (k + 1) → Q) :
    diffRight (R := R) φ m a = ∑ i : Fin (k + 1), (-1 : R) ^ (i : ℕ) • φ m (faceRight i a) := rfl

/-- Pointwise evaluation of `Rack.diffRight`. -/
@[simp, grind =] theorem diffRight_apply (φ : Cochain M Q k A) (m : M) (a : Fin (k + 1) → Q) :
    (diffRight (R := R) φ) m a = ∑ i : Fin (k + 1), (-1 : R) ^ (i : ℕ) • φ m (faceRight i a) := rfl
end Differentials

section RackDifferentials
variable {R : Type*} [CommRing R]

/-- Left rack differential $d^k_l : C^k(M, Q, A) \to_R C^{k+1}(M, Q, A)$. -/
def diffLeft {M Q : Type*} [Rack Q] [RightModule Q M] {k : ℕ} {A : Type*} [AddCommGroup A]
    [Module R A] : Cochain M Q k A →ₗ[R] Cochain M Q (k + 1) A where
  toFun φ m a :=
    ∑ i : Fin (k + 1), (-1 : R) ^ (i : ℕ) • φ (RightModule.actRight m (a i)) (faceLeft i a)
  map_add' φ ψ := by ext m a; simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' r φ := by
    ext m a; simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦
      smul_comm ((-1 : R) ^ (i : ℕ)) r (φ (RightModule.actRight m (a i)) (faceLeft i a))

/-- Definitional unfolding of `Rack.diffLeft`. -/
theorem diffLeft_def {M Q : Type*} [Rack Q] [RightModule Q M] {k : ℕ} {A : Type*} [AddCommGroup A]
    [Module R A] (φ : Cochain M Q k A) (m : M) (a : Fin (k + 1) → Q) :
    diffLeft (R := R) φ m a =
      ∑ i : Fin (k + 1), (-1 : R) ^ (i : ℕ) • φ (RightModule.actRight m (a i)) (faceLeft i a) := rfl

/-- Pointwise evaluation of `Rack.diffLeft`. -/
@[simp, grind =] theorem diffLeft_apply {M Q : Type*} [Rack Q] [RightModule Q M] {k : ℕ}
    {A : Type*} [AddCommGroup A] [Module R A] (φ : Cochain M Q k A) (m : M) (a : Fin (k + 1) → Q) :
    (diffLeft (R := R) φ) m a =
      ∑ i : Fin (k + 1), (-1 : R) ^ (i : ℕ) • φ (RightModule.actRight m (a i)) (faceLeft i a) := rfl

/-- Two-term rack differential $d^k_{\alpha_l, \alpha_r} = \alpha_l d^k_l - \alpha_r d^k_r$. -/
def twoTermDiff (α_l α_r : R) {M Q : Type*} [Rack Q] [RightModule Q M] {k : ℕ} {A : Type*}
    [AddCommGroup A] [Module R A] : Cochain M Q k A →ₗ[R] Cochain M Q (k + 1) A :=
  α_l • diffLeft - α_r • diffRight

/-- Definitional unfolding of `Rack.twoTermDiff`. -/
theorem twoTermDiff_def (α_l α_r : R) {M Q : Type*} [Rack Q] [RightModule Q M] {k : ℕ} {A : Type*}
    [AddCommGroup A] [Module R A] :
    (twoTermDiff α_l α_r : Cochain M Q k A →ₗ[R] Cochain M Q (k + 1) A) =
      α_l • diffLeft - α_r • diffRight := rfl

/-- Pointwise evaluation of `Rack.twoTermDiff`. -/
@[simp, grind =] theorem twoTermDiff_apply (α_l α_r : R) {M Q : Type*} [Rack Q] [RightModule Q M]
    {k : ℕ} {A : Type*} [AddCommGroup A] [Module R A] (φ : Cochain M Q k A) (m : M)
    (a : Fin (k + 1) → Q) :
    twoTermDiff α_l α_r φ m a =
      α_l • diffLeft (R := R) φ m a - α_r • diffRight (R := R) φ m a := rfl
end RackDifferentials

private def preSimplicialSwap (k : ℕ) : Fin (k + 2) × Fin (k + 1) → Fin (k + 2) × Fin (k + 1)
  | (i, j) => if h : i.val ≤ j.val then (j.succ, ⟨i.val, Nat.lt_of_le_of_lt h j.isLt⟩)
      else (j.castSucc, ⟨i.val - 1, by omega⟩)

private lemma involutive_preSimplicialSwap (k : ℕ) :
    Function.Involutive (preSimplicialSwap k) := by
  rintro ⟨i, j⟩
  by_cases hij : i.val ≤ j.val
  · have hlt : ¬ j.succ.val ≤ i.val := by simp only [Fin.val_succ]; omega
    simp only [preSimplicialSwap, hij, hlt, ↓reduceDIte]; ext <;> simp
  · have hle : j.castSucc.val ≤ i.val - 1 := by simp only [Fin.val_castSucc]; omega
    simp only [preSimplicialSwap, hij, hle, ↓reduceDIte]
    exact Prod.ext (Fin.ext (by simp only [Fin.val_succ]; omega)) (Fin.ext (by simp))

private lemma double_sum_sign_pair_add_eq_zero {R A : Type*} [CommRing R] [AddCommGroup A]
    [Module R A] {k : ℕ} (F G : Fin (k + 1) → Fin (k + 2) → A)
    (h1 : ∀ {u v : Fin (k + 1)}, u ≤ v → F v u.castSucc = G u v.succ)
    (h2 : ∀ {u v : Fin (k + 1)}, u ≤ v → F u v.succ = G v u.castSucc) :
    (∑ i : Fin (k + 2), (-1 : R) ^ (i : ℕ) • ∑ j : Fin (k + 1), (-1 : R) ^ (j : ℕ) • F j i) +
      (∑ i : Fin (k + 2), (-1 : R) ^ (i : ℕ) • ∑ j : Fin (k + 1), (-1 : R) ^ (j : ℕ) • G j i) =
        0 := by
  simp only [Finset.smul_sum, smul_smul, ← pow_add]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  have hsumG : (∑ p : Fin (k + 2) × Fin (k + 1), (-1 : R) ^ (p.1.val + p.2.val) • G p.2 p.1) =
      ∑ p : Fin (k + 2) × Fin (k + 1), -((-1 : R) ^ (p.1.val + p.2.val) • F p.2 p.1) := by
    refine Fintype.sum_bijective (preSimplicialSwap k)
      (involutive_preSimplicialSwap k).bijective _ _ fun ⟨i, j⟩ ↦ ?_
    by_cases hij : i.val ≤ j.val
    · simp only [preSimplicialSwap, hij, ↓reduceDIte]
      let u : Fin (k + 1) := ⟨i.val, Nat.lt_of_le_of_lt hij j.isLt⟩
      change (-1 : R) ^ (i.val + j.val) • G j i = -((-1 : R) ^ (j.succ.val + u.val) • F u j.succ)
      rw [show i = u.castSucc from Fin.ext rfl, ← h2 (show u ≤ j from hij),
        show j.succ.val + u.val = (u.castSucc.val + j.val) + 1 by
          simp only [Fin.val_succ, Fin.val_castSucc]; omega,
        pow_succ, mul_neg_one, neg_smul, neg_neg]
    · simp only [preSimplicialSwap, hij, ↓reduceDIte]
      let v : Fin (k + 1) := ⟨i.val - 1, by omega⟩
      change (-1 : R) ^ (i.val + j.val) • G j i =
        -((-1 : R) ^ (j.castSucc.val + v.val) • F v j.castSucc)
      rw [show i = v.succ from Fin.ext (by simp only [Fin.val_succ, v]; omega),
        ← h1 (show j ≤ v by change j.val ≤ i.val - 1; omega),
        show v.succ.val + j.val = (j.castSucc.val + v.val) + 1 by
          simp only [Fin.val_succ, Fin.val_castSucc]; omega,
        pow_succ, mul_neg_one, neg_smul]
  rw [hsumG, Finset.sum_neg_distrib, add_neg_cancel]

private lemma double_sum_sign_eq_zero {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    {k : ℕ} (F : Fin (k + 1) → Fin (k + 2) → A)
    (hF : ∀ {u v : Fin (k + 1)}, u ≤ v → F v u.castSucc = F u v.succ) :
    (∑ i : Fin (k + 2), (-1 : R) ^ (i : ℕ) • ∑ j : Fin (k + 1), (-1 : R) ^ (j : ℕ) • F j i) =
      0 := by
  simp only [Finset.smul_sum, smul_smul, ← pow_add]
  rw [← Fintype.sum_prod_type', ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun p : Fin (k + 2) × Fin (k + 1) ↦ p.1.val ≤ p.2.val)]
  let sLe := Finset.univ.filter (fun p : Fin (k + 2) × Fin (k + 1) ↦ p.1.val ≤ p.2.val)
  let sGt := Finset.univ.filter (fun p : Fin (k + 2) × Fin (k + 1) ↦ ¬ p.1.val ≤ p.2.val)
  have hbij : (∑ p ∈ sGt, (-1 : R) ^ (p.1.val + p.2.val) • F p.2 p.1) =
      ∑ p ∈ sLe, -((-1 : R) ^ (p.1.val + p.2.val) • F p.2 p.1) := by
    symm; refine Finset.sum_nbij (preSimplicialSwap k) ?_
      (involutive_preSimplicialSwap k).injective.injOn ?_ ?_
    · rintro ⟨i, j⟩ hp; have hij : i.val ≤ j.val := (Finset.mem_filter.mp hp).2
      simp only [sGt, Finset.mem_filter, Finset.mem_univ, true_and, preSimplicialSwap, hij,
        ↓reduceDIte, Fin.val_succ]; omega
    · rintro ⟨i, j⟩ hp; have hij : ¬ i.val ≤ j.val := (Finset.mem_filter.mp hp).2
      refine ⟨preSimplicialSwap k (i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        involutive_preSimplicialSwap k (i, j)⟩
      simp only [preSimplicialSwap, hij, ↓reduceDIte, Fin.val_castSucc]; omega
    · rintro ⟨i, j⟩ hp; have hij : i.val ≤ j.val := (Finset.mem_filter.mp hp).2
      simp only [preSimplicialSwap, hij, ↓reduceDIte]
      let u : Fin (k + 1) := ⟨i.val, Nat.lt_of_le_of_lt hij j.isLt⟩
      change -((-1 : R) ^ (i.val + j.val) • F j i) = (-1 : R) ^ (j.succ.val + u.val) • F u j.succ
      rw [show i = u.castSucc from Fin.ext rfl, hF (show u ≤ j from hij),
        show j.succ.val + u.val = (u.castSucc.val + j.val) + 1 by
          simp only [Fin.val_succ, Fin.val_castSucc]; omega,
        pow_succ, mul_neg_one, neg_smul]
  change (∑ p ∈ sLe, _) + (∑ p ∈ sGt, _) = 0
  rw [hbij, Finset.sum_neg_distrib, add_neg_cancel]

/-- The right rack differential squares to zero: $d^{k+1}_r \circ d^k_r = 0$. -/
theorem diffRight_comp_diffRight {R M Q : Type*} [CommRing R] {k : ℕ} {A : Type*}
    [AddCommGroup A] [Module R A] :
    (diffRight ∘ₗ diffRight : Cochain M Q k A →ₗ[R] Cochain M Q (k + 2) A) = 0 := by
  ext φ m a; simp only [LinearMap.comp_apply, diffRight_apply, LinearMap.zero_apply, Pi.zero_apply]
  exact double_sum_sign_eq_zero (fun j i ↦ φ m (faceRight j (faceRight i a))) fun huv ↦ by
    rw [faceRight_faceRight a huv]

/-- The left rack differential squares to zero: $d^{k+1}_l \circ d^k_l = 0$. -/
theorem diffLeft_comp_diffLeft {R M Q : Type*} [CommRing R] [Rack Q] [RightModule Q M] {k : ℕ}
    {A : Type*} [AddCommGroup A] [Module R A] :
    (diffLeft ∘ₗ diffLeft : Cochain M Q k A →ₗ[R] Cochain M Q (k + 2) A) = 0 := by
  ext φ m a; simp only [LinearMap.comp_apply, diffLeft_apply, LinearMap.zero_apply, Pi.zero_apply]
  refine double_sum_sign_eq_zero
    (fun j i ↦ φ (RightModule.actRight (RightModule.actRight m (a i)) (faceLeft i a j))
      (faceLeft j (faceLeft i a))) fun {u v} huv ↦ ?_
  have hu_lt : u.val < v.succ.val := by simp only [Fin.val_succ]; exact Nat.lt_succ_of_le huv
  have hv_nlt : ¬ v.val < u.castSucc.val := Nat.not_lt.mpr huv
  rw [faceLeft_apply u.castSucc a v, ite_eq_right hv_nlt, faceLeft_apply v.succ a u,
    ite_eq_left hu_lt, RightModule.actRight_self_distrib, faceLeft_faceLeft a huv]

/-- The left and right rack differentials anti-commute: $d^{k+1}_l \circ d^k_r + d^{k+1}_r \circ
d^k_l = 0$. -/
theorem diffLeft_comp_diffRight_add_diffRight_comp_diffLeft {R M Q : Type*} [CommRing R] [Rack Q]
    [RightModule Q M] {k : ℕ} {A : Type*} [AddCommGroup A] [Module R A] :
    (diffLeft ∘ₗ diffRight + diffRight ∘ₗ diffLeft :
        Cochain M Q k A →ₗ[R] Cochain M Q (k + 2) A) = 0 := by
  ext φ m a; simp only [LinearMap.add_apply, LinearMap.comp_apply, diffLeft_apply, diffRight_apply,
    LinearMap.zero_apply, Pi.zero_apply, Pi.add_apply]
  refine double_sum_sign_pair_add_eq_zero
    (fun j i ↦ φ (RightModule.actRight m (a i)) (faceRight j (faceLeft i a)))
    (fun j i ↦ φ (RightModule.actRight m (faceRight i a j)) (faceLeft j (faceRight i a)))
    (fun {u v} huv ↦ ?_) (fun {u v} huv ↦ ?_)
  · have hu_lt : u.val < v.succ.val := by simp only [Fin.val_succ]; exact Nat.lt_succ_of_le huv
    rw [faceRight_apply v.succ a u, ite_eq_left hu_lt, faceRight_faceLeft a huv]
  · have hv_nlt : ¬ v.val < u.castSucc.val := Nat.not_lt.mpr huv
    rw [faceRight_apply u.castSucc a v, ite_eq_right hv_nlt, faceRight_faceLeft_succ a huv]

/-- For all $\alpha_l, \alpha_r \in R$, the two-term rack differential squares to zero:
$d^{k+1}_{\alpha_l, \alpha_r} \circ d^k_{\alpha_l, \alpha_r} = 0$. -/
theorem twoTermDiff_comp_twoTermDiff {R : Type*} [CommRing R] (α_l α_r : R) {M Q : Type*}
    [Rack Q] [RightModule Q M] {k : ℕ} {A : Type*} [AddCommGroup A] [Module R A] :
    (twoTermDiff α_l α_r ∘ₗ twoTermDiff α_l α_r :
        Cochain M Q k A →ₗ[R] Cochain M Q (k + 2) A) = 0 := by
  have halg : (twoTermDiff α_l α_r ∘ₗ twoTermDiff α_l α_r :
        Cochain M Q k A →ₗ[R] Cochain M Q (k + 2) A) =
      (α_l * α_l) • (diffLeft ∘ₗ diffLeft) -
        (α_l * α_r) • (diffLeft ∘ₗ diffRight + diffRight ∘ₗ diffLeft) +
        (α_r * α_r) • (diffRight ∘ₗ diffRight) := by
    rw [twoTermDiff_def, twoTermDiff_def]
    simp only [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.smul_comp, LinearMap.comp_smul,
      smul_sub, smul_add, smul_smul, mul_comm α_r α_l]; abel
  rw [halg, diffLeft_comp_diffLeft, diffLeft_comp_diffRight_add_diffRight_comp_diffLeft,
    diffRight_comp_diffRight, smul_zero, smul_zero, smul_zero, sub_zero, add_zero]

private def dihedralOfZMod {n : ℕ} (x : ZMod n) : Quandle.Dihedral n := x

private def dihedralToZMod {n : ℕ} (x : Quandle.Dihedral n) : ZMod n := x

/-- On $R_3 = \mathrm{Dihedral}\,3$ with $M = R_3$ and $R = A = \mathbb{Z}$, $d^1_r \ne 0$. -/
theorem diffRight_dihedral_three_ne_zero :
    (diffRight : Cochain (Quandle.Dihedral 3) (Quandle.Dihedral 3) 1 ℤ →ₗ[ℤ]
        Cochain (Quandle.Dihedral 3) (Quandle.Dihedral 3) 2 ℤ) ≠ 0 := fun h ↦ by
  have heval := congrFun (congrFun (LinearMap.congr_fun h
    (fun _ a ↦ ((dihedralToZMod (a 0)).val : ℤ))) (dihedralOfZMod 0))
    ![dihedralOfZMod 0, dihedralOfZMod 1]
  rw [diffRight_apply, Fin.sum_univ_two] at heval; exact absurd heval (by decide)

/-- On $R_3 = \mathrm{Dihedral}\,3$ with $M = R_3$ and $R = A = \mathbb{Z}$, $d^1_l \ne 0$. -/
theorem diffLeft_dihedral_three_ne_zero :
    (diffLeft : Cochain (Quandle.Dihedral 3) (Quandle.Dihedral 3) 1 ℤ →ₗ[ℤ]
        Cochain (Quandle.Dihedral 3) (Quandle.Dihedral 3) 2 ℤ) ≠ 0 := fun h ↦ by
  have heval := congrFun (congrFun (LinearMap.congr_fun h
    (fun _ a ↦ ((dihedralToZMod (a 0)).val : ℤ))) (dihedralOfZMod 0))
    ![dihedralOfZMod 0, dihedralOfZMod 1]
  rw [diffLeft_apply, Fin.sum_univ_two] at heval; exact absurd heval (by decide)

/-- On $R_3 = \mathrm{Dihedral}\,3$ with $M = R_3$ and $R = A = \mathbb{Z}$, $d^1_{1, 1} \ne 0$. -/
theorem twoTermDiff_one_one_dihedral_three_ne_zero :
    (twoTermDiff (1 : ℤ) 1 : Cochain (Quandle.Dihedral 3) (Quandle.Dihedral 3) 1 ℤ →ₗ[ℤ]
        Cochain (Quandle.Dihedral 3) (Quandle.Dihedral 3) 2 ℤ) ≠ 0 := fun h ↦ by
  have heval := congrFun (congrFun (LinearMap.congr_fun h
    (fun _ a ↦ ((dihedralToZMod (a 0)).val : ℤ))) (dihedralOfZMod 0))
    ![dihedralOfZMod 0, dihedralOfZMod 1]
  rw [twoTermDiff_apply, diffLeft_apply, diffRight_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    at heval; exact absurd heval (by decide)

/-! ### Degenerate Tuples and Two-Term Rack Cohomology -/

/-- A $k$-tuple $a : \mathrm{Fin}\,k \to Q$ is degenerate if $a_i = a_{i+1}$ for some $0 \le i < i +
1 < k$. -/
def IsDegenerateTuple {Q : Type*} {k : ℕ} (a : Fin k → Q) : Prop :=
  ∃ i : Fin k, ∃ h : i.val + 1 < k, a i = a ⟨i.val + 1, h⟩

/-- Definitional unfolding of `Rack.IsDegenerateTuple`. -/
theorem isDegenerateTuple_def {Q : Type*} {k : ℕ} (a : Fin k → Q) :
    IsDegenerateTuple a = ∃ i : Fin k, ∃ h : i.val + 1 < k, a i = a ⟨i.val + 1, h⟩ := rfl

/-- Characterization of `Rack.IsDegenerateTuple` by adjacent equal coordinates. -/
@[grind =] theorem isDegenerateTuple_iff {Q : Type*} {k : ℕ} (a : Fin k → Q) :
    IsDegenerateTuple a ↔ ∃ i : Fin k, ∃ h : i.val + 1 < k, a i = a ⟨i.val + 1, h⟩ := Iff.rfl

/-- No $0$-tuple is degenerate. -/
@[simp] theorem not_isDegenerateTuple_zero {Q : Type*} (a : Fin 0 → Q) : ¬ IsDegenerateTuple a :=
  fun ⟨i, _⟩ ↦ Fin.elim0 i

/-- No $1$-tuple is degenerate. -/
@[simp] theorem not_isDegenerateTuple_one {Q : Type*} (a : Fin 1 → Q) : ¬ IsDegenerateTuple a := by
  rintro ⟨i, hi, -⟩; omega

/-- A $(k + 1)$-tuple $a$ is degenerate iff $a_r = a_{r+1}$ for some $r \in \mathrm{Fin}\,k$. -/
theorem isDegenerateTuple_succ_iff {Q : Type*} {k : ℕ} (a : Fin (k + 1) → Q) :
    IsDegenerateTuple a ↔ ∃ r : Fin k, a r.castSucc = a r.succ :=
  ⟨fun ⟨i, hi, heq⟩ ↦ ⟨⟨i.val, Nat.lt_of_succ_lt_succ hi⟩, heq⟩,
    fun ⟨r, hr⟩ ↦ ⟨r.castSucc, Nat.succ_lt_succ r.isLt, hr⟩⟩

/-- A $2$-tuple $a : \mathrm{Fin}\,2 \to Q$ is degenerate iff $a_0 = a_1$. -/
@[simp, grind =] theorem isDegenerateTuple_two_iff {Q : Type*} (a : Fin 2 → Q) :
    IsDegenerateTuple a ↔ a 0 = a 1 := by rw [isDegenerateTuple_succ_iff, Fin.exists_fin_one]; rfl

/-- Positive and negative witnesses for `Rack.IsDegenerateTuple` on $R_3 = \mathrm{Dihedral}\,3$. -/
theorem exists_dihedral_three_isDegenerateTuple_and_not :
    (∃ a : Fin 2 → Quandle.Dihedral 3, IsDegenerateTuple a) ∧
      ∃ a : Fin 2 → Quandle.Dihedral 3, ¬ IsDegenerateTuple a :=
  ⟨⟨![dihedralOfZMod 0, dihedralOfZMod 0], by simp⟩,
    ⟨![dihedralOfZMod 0, dihedralOfZMod 1], fun h ↦ by
      rw [isDegenerateTuple_two_iff] at h
      exact absurd (congrArg dihedralToZMod h) (by decide)⟩⟩

section TwoTermRackCohomology
variable (R : Type*) [CommRing R] (α_l α_r : R) (M Q : Type*) [Rack Q] [RightModule Q M]

/-- Two-term rack $k$-cocycle submodule $\ker(d^k_{\alpha_l, \alpha_r}) \subseteq C^k(M, Q, A)$. -/
def twoTermCocycleSubmodule (k : ℕ) (A : Type*) [AddCommGroup A] [Module R A] :
    Submodule R (Cochain M Q k A) := LinearMap.ker (twoTermDiff α_l α_r)

/-- Definitional unfolding of `Rack.twoTermCocycleSubmodule`. -/
theorem twoTermCocycleSubmodule_def (k : ℕ) (A : Type*) [AddCommGroup A] [Module R A] :
    twoTermCocycleSubmodule R α_l α_r M Q k A = LinearMap.ker (twoTermDiff α_l α_r) := rfl

/-- Two-term rack $k$-coboundary submodule ($\bot$ for $k = 0$, $\mathrm{im}(d^n_{\alpha_l,
\alpha_r})$ for $k = n + 1$). -/
def twoTermCoboundarySubmodule :
    (k : ℕ) → (A : Type*) → [AddCommGroup A] → [Module R A] → Submodule R (Cochain M Q k A)
  | 0, _, _, _ => ⊥
  | n + 1, _, _, _ => LinearMap.range (twoTermDiff α_l α_r (M := M) (Q := Q) (k := n))

/-- The degree-$0$ rack coboundary submodule is $\bot$. -/
@[simp] theorem twoTermCoboundarySubmodule_zero (A : Type*) [AddCommGroup A] [Module R A] :
    twoTermCoboundarySubmodule R α_l α_r M Q 0 A = ⊥ := rfl

/-- The degree-$(n+1)$ rack coboundary submodule is $\mathrm{im}(d^n_{\alpha_l, \alpha_r})$. -/
@[simp] theorem twoTermCoboundarySubmodule_succ (n : ℕ) (A : Type*) [AddCommGroup A] [Module R A] :
    twoTermCoboundarySubmodule R α_l α_r M Q (n + 1) A =
      LinearMap.range (twoTermDiff α_l α_r (M := M) (Q := Q) (k := n)) := rfl

/-- Rack $k$-coboundaries pulled back into `Rack.twoTermCocycleSubmodule`. -/
def twoTermCoboundaryInCocycle (k : ℕ) (A : Type*) [AddCommGroup A] [Module R A] :
    Submodule R (twoTermCocycleSubmodule R α_l α_r M Q k A) :=
  (twoTermCoboundarySubmodule R α_l α_r M Q k A).comap
    (twoTermCocycleSubmodule R α_l α_r M Q k A).subtype

/-- Definitional unfolding of `Rack.twoTermCoboundaryInCocycle`. -/
theorem twoTermCoboundaryInCocycle_def (k : ℕ) (A : Type*) [AddCommGroup A] [Module R A] :
    twoTermCoboundaryInCocycle R α_l α_r M Q k A =
      (twoTermCoboundarySubmodule R α_l α_r M Q k A).comap
        (twoTermCocycleSubmodule R α_l α_r M Q k A).subtype := rfl

/-- Two-term distributive rack cohomology $R$-module $H^{k,\mathrm{R}}_{\alpha_l, \alpha_r}(M,Q,A) =
\ker(d^k_{\alpha_l, \alpha_r}) / \mathrm{im}(d^{k-1}_{\alpha_l, \alpha_r})$. -/
def TwoTermCohomology (k : ℕ) (A : Type*) [AddCommGroup A] [Module R A] : Type _ :=
  twoTermCocycleSubmodule R α_l α_r M Q k A ⧸ twoTermCoboundaryInCocycle R α_l α_r M Q k A

/-- Definitional unfolding of `Rack.TwoTermCohomology`. -/
theorem twoTermCohomology_def (k : ℕ) (A : Type*) [AddCommGroup A] [Module R A] :
    TwoTermCohomology R α_l α_r M Q k A =
      (twoTermCocycleSubmodule R α_l α_r M Q k A ⧸
        twoTermCoboundaryInCocycle R α_l α_r M Q k A) := rfl

/-- Canonical additive commutative group structure on `Rack.TwoTermCohomology`. -/
instance instAddCommGroupTwoTermCohomology (k : ℕ) (A : Type*) [AddCommGroup A] [Module R A] :
    AddCommGroup (TwoTermCohomology R α_l α_r M Q k A) :=
  Submodule.Quotient.addCommGroup (twoTermCoboundaryInCocycle R α_l α_r M Q k A)

/-- Canonical $R$-module structure on `Rack.TwoTermCohomology`. -/
instance instModuleTwoTermCohomology (k : ℕ) (A : Type*) [AddCommGroup A] [Module R A] :
    Module R (TwoTermCohomology R α_l α_r M Q k A) :=
  Submodule.Quotient.module (twoTermCoboundaryInCocycle R α_l α_r M Q k A)

/-- Canonical $R$-linear cohomology class projection onto `Rack.TwoTermCohomology`. -/
def twoTermCohomologyMk (k : ℕ) (A : Type*) [AddCommGroup A] [Module R A] :
    twoTermCocycleSubmodule R α_l α_r M Q k A →ₗ[R] TwoTermCohomology R α_l α_r M Q k A :=
  Submodule.mkQ (twoTermCoboundaryInCocycle R α_l α_r M Q k A)

/-- Definitional unfolding of `Rack.twoTermCohomologyMk`. -/
theorem twoTermCohomologyMk_def (k : ℕ) (A : Type*) [AddCommGroup A] [Module R A] :
    twoTermCohomologyMk R α_l α_r M Q k A =
      Submodule.mkQ (twoTermCoboundaryInCocycle R α_l α_r M Q k A) := rfl

/-- Surjectivity of `Rack.twoTermCohomologyMk`. -/
theorem surjective_twoTermCohomologyMk (k : ℕ) (A : Type*) [AddCommGroup A] [Module R A] :
    Function.Surjective (twoTermCohomologyMk R α_l α_r M Q k A) :=
  Submodule.mkQ_surjective (twoTermCoboundaryInCocycle R α_l α_r M Q k A)
end TwoTermRackCohomology

section TwoTermRackSimp
variable {R M Q A : Type*} [CommRing R] {α_l α_r : R} [Rack Q] [RightModule Q M] {k : ℕ}
  [AddCommGroup A] [Module R A]
/-- Membership in `Rack.twoTermCocycleSubmodule` means vanishing under `Rack.twoTermDiff`. -/
@[simp, grind =] theorem mem_twoTermCocycleSubmodule_iff {φ : Cochain M Q k A} :
    φ ∈ twoTermCocycleSubmodule R α_l α_r M Q k A ↔ twoTermDiff α_l α_r φ = 0 := Iff.rfl

/-- Membership in `Rack.twoTermCoboundaryInCocycle` means the underlying cochain is a rack
coboundary. -/
@[simp, grind =] theorem mem_twoTermCoboundaryInCocycle_iff
    {φ : twoTermCocycleSubmodule R α_l α_r M Q k A} :
    φ ∈ twoTermCoboundaryInCocycle R α_l α_r M Q k A ↔
      φ.1 ∈ twoTermCoboundarySubmodule R α_l α_r M Q k A := Iff.rfl

/-- A rack cocycle represents zero in `Rack.TwoTermCohomology` iff it is a rack coboundary. -/
@[simp, grind =] theorem twoTermCohomologyMk_eq_zero_iff
    (φ : twoTermCocycleSubmodule R α_l α_r M Q k A) :
    twoTermCohomologyMk R α_l α_r M Q k A φ = 0 ↔
      φ.1 ∈ twoTermCoboundarySubmodule R α_l α_r M Q k A :=
  Submodule.Quotient.mk_eq_zero (twoTermCoboundaryInCocycle R α_l α_r M Q k A)
end TwoTermRackSimp

end Rack

end
