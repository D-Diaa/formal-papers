module

public import PaperLib.KnotTheory.QuandleCohomology.Rack
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel

/-!
# Quandle Two-Term Cohomology, Subcomplex Comparison, and Shadow 2-Cocycles

This module develops the quandle cochain subcomplex $C^\bullet_{\mathrm{Q}}(M, Q, A)$ inside
rack cochains, stability under left, right, and two-term differentials, two-term distributive
quandle cohomology $H^k_{\alpha_l, \alpha_r}(M, Q, A)$, low-degree subcomplex comparison theorems
($k = 0, 1, 2$), the six-term shadow $2$-cocycle bridge, the Carter--Kamada--Saito shadow
$2$-cocycle on $R_3 = \mathrm{Dihedral}\,3$, and nontriviality of
$H^2_{1, 1}(R_3, R_3, \mathbb{Z}/3\mathbb{Z})$ and $H^1_{1, -1}(R_3, R_3, \mathbb{Z})$.

## Main declarations

- `Quandle.cochainSubmodule`, `Quandle.diffRight_mem_cochainSubmodule`,
  `Quandle.diffLeft_mem_cochainSubmodule`, `Quandle.twoTermDiff_mem_cochainSubmodule`,
  `Quandle.twoTermDiff`, `Quandle.twoTermDiff_comp_twoTermDiff`, `Quandle.twoTermCocycleSubmodule`,
  `Quandle.twoTermCoboundarySubmodule`, `Quandle.TwoTermCohomology`, `Quandle.twoTermCohomologyMk`,
  `Quandle.toRackCocycle`, `Quandle.toRackCohomology`, `Quandle.toRackCohomologyZeroEquiv`,
  `Quandle.toRackCohomologyOneEquiv`, `Quandle.injective_toRackCohomology_two`,
  `Quandle.not_surjective_toRackCohomology_two_same`.
- `Rack.IsShadowTwoCocycle`, `Rack.ofShadowTwoCochain`, `Rack.toShadowTwoCochain`,
  `Rack.isShadowTwoCocycle_iff_mem_cochainSubmodule_and_ker`,
  `Quandle.mem_cochainSubmodule_and_ker_twoTermDiff_iff_isShadowTwoCocycle`,
  `Quandle.cksShadowCocycle`, `Quandle.isShadowTwoCocycle_cksShadowCocycle`,
  `Quandle.instNontrivialTwoTermCohomologyCKS`,
  `Quandle.instNontrivialTwoTermCohomologyPosDihedralThree`,
  `Quandle.nontrivial_twoTermCohomology_pos_dihedral_three`.
-/

@[expose] public section

open scoped Quandles

/-! ### Quandle Cochain Subcomplex, Stability, and Subcomplex Comparison -/

namespace Quandle

/-- On a quandle $Q$, the self-module right action satisfies $x \triangleleft x = x$. -/
@[grind =] theorem actRight_self {Q : Type*} [Quandle Q] (x : Q) :
    Rack.RightModule.actRight x x = x := Quandle.fix

/-- On a quandle $Q$, the self-module inverse action satisfies $x \triangleleft^{-1} x = x$. -/
@[grind =] theorem invActRight_self {Q : Type*} [Quandle Q] (x : Q) :
    Rack.RightModule.invActRight x x = x := Quandle.fix_inv

/-- Quandle $k$-cochain submodule $C^k_{\mathrm{Q}}(M, Q, A) \subseteq C^k(M, Q, A)$ of cochains
vanishing on all degenerate $k$-tuples. -/
def cochainSubmodule (R M Q : Type*) (k : ℕ) (A : Type*) [Semiring R] [AddCommMonoid A]
    [Module R A] : Submodule R (Rack.Cochain M Q k A) where
  carrier := {φ | ∀ (m : M) (a : Fin k → Q), Rack.IsDegenerateTuple a → φ m a = 0}
  zero_mem' _ _ _ := rfl
  add_mem' hφ hψ m a ha := by simp [hφ m a ha, hψ m a ha]
  smul_mem' r φ hφ m a ha := by simp [hφ m a ha]

/-- Definitional unfolding of `Quandle.cochainSubmodule`. -/
theorem cochainSubmodule_def (R M Q : Type*) (k : ℕ) (A : Type*) [Semiring R] [AddCommMonoid A]
    [Module R A] :
    (cochainSubmodule R M Q k A : Set (Rack.Cochain M Q k A)) =
      {φ | ∀ (m : M) (a : Fin k → Q), Rack.IsDegenerateTuple a → φ m a = 0} := rfl

/-- Membership in `Quandle.cochainSubmodule` means vanishing on all degenerate tuples. -/
@[simp, grind =] theorem mem_cochainSubmodule_iff {R M Q : Type*} {k : ℕ} {A : Type*} [Semiring R]
    [AddCommMonoid A] [Module R A] {φ : Rack.Cochain M Q k A} :
    φ ∈ cochainSubmodule R M Q k A ↔
      ∀ (m : M) (a : Fin k → Q), Rack.IsDegenerateTuple a → φ m a = 0 := Iff.rfl

/-- Characterization of $C^2_{\mathrm{Q}}(M, Q, A)$ by diagonal vanishing $\varphi(m,(x,x)) = 0$. -/
theorem mem_cochainSubmodule_two_iff {R M Q A : Type*} [Semiring R] [AddCommMonoid A]
    [Module R A] {φ : Rack.Cochain M Q 2 A} :
    φ ∈ cochainSubmodule R M Q 2 A ↔ ∀ (m : M) (x : Q), φ m ![x, x] = 0 := by
  rw [mem_cochainSubmodule_iff]
  refine ⟨fun h m x ↦ h m ![x, x] (by simp), fun h m a ha ↦ ?_⟩
  rw [Rack.isDegenerateTuple_two_iff] at ha
  rw [show a = ![a 0, a 0] by ext i; fin_cases i <;> [rfl; simpa using ha.symm]]
  exact h m (a 0)

private lemma alternating_sum_eq_zero_of_adjacent {R A : Type*} [CommRing R] [AddCommGroup A]
    [Module R A] {k : ℕ} (r : Fin k) (g : Fin (k + 1) → A) (h_adj : g r.castSucc = g r.succ)
    (h_other : ∀ i : Fin (k + 1), i ≠ r.castSucc → i ≠ r.succ → g i = 0) :
    ∑ i : Fin (k + 1), (-1 : R) ^ (i : ℕ) • g i = 0 := by
  have hne : r.castSucc ≠ r.succ := fun h ↦ by have := congrArg Fin.val h; simp at this
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r.castSucc),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ r.succ⟩),
    Finset.sum_eq_zero fun i hi ↦ ?_, add_zero]
  · simp only [Fin.val_castSucc, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, h_adj,
      add_neg_cancel]
  · rcases Finset.mem_erase.mp hi with ⟨hi_succ, hi'⟩
    rw [h_other i (Finset.mem_erase.mp hi').1 hi_succ, smul_zero]

private lemma isDegenerateTuple_face_of_ne {Q : Type*} {k : ℕ} (f : Q → Q) (r : Fin k)
    (a : Fin (k + 1) → Q) (hr : a r.castSucc = a r.succ) {i : Fin (k + 1)}
    (hi1 : i ≠ r.castSucc) (hi2 : i ≠ r.succ) :
    Rack.IsDegenerateTuple
      (fun j : Fin k ↦ if j.val < i.val then f (a j.castSucc) else a j.succ) := by
  have hine1 : i.val ≠ r.val := fun h ↦ hi1 (Fin.ext h)
  have hine2 : i.val ≠ r.val + 1 := fun h ↦ hi2 (Fin.ext h)
  by_cases hir : i.val < r.val
  · have hu_lt : r.val - 1 < k := by omega
    have hu1_lt : (r.val - 1) + 1 < k := by omega
    refine ⟨⟨r.val - 1, hu_lt⟩, hu1_lt, ?_⟩
    have h1 : ¬ r.val - 1 < i.val := by omega
    have h2 : ¬ (r.val - 1) + 1 < i.val := by omega
    simp only [h1, h2, ↓reduceIte]
    rw [show (⟨r.val - 1, hu_lt⟩ : Fin k).succ = r.castSucc by
        ext; simp only [Fin.val_succ, Fin.val_castSucc]; omega,
      show (⟨(r.val - 1) + 1, hu1_lt⟩ : Fin k).succ = r.succ by
        ext; simp only [Fin.val_succ]; omega, hr]
  · have hir' : r.val + 1 < i.val := by omega
    have hr1_lt : r.val + 1 < k := by omega
    refine ⟨r, hr1_lt, ?_⟩
    have h1 : r.val < i.val := by omega
    simp only [h1, hir', ↓reduceIte]
    rw [show (⟨r.val + 1, hr1_lt⟩ : Fin k).castSucc = r.succ from Fin.ext rfl, hr]

/-- The right differential $d^k_r$ preserves $C^\bullet_{\mathrm{Q}}(M, Q, A)$. -/
theorem diffRight_mem_cochainSubmodule {R M Q : Type*} [CommRing R] {k : ℕ} {A : Type*}
    [AddCommGroup A] [Module R A] {φ : Rack.Cochain M Q k A}
    (hφ : φ ∈ cochainSubmodule R M Q k A) :
    Rack.diffRight (R := R) φ ∈ cochainSubmodule R M Q (k + 1) A := by
  intro m a ha; obtain ⟨r, hr⟩ := (Rack.isDegenerateTuple_succ_iff a).mp ha
  rw [Rack.diffRight_apply]
  refine alternating_sum_eq_zero_of_adjacent r (fun i ↦ φ m (Rack.faceRight i a)) ?_
    fun i hi1 hi2 ↦ hφ m _ (isDegenerateTuple_face_of_ne id r a hr hi1 hi2)
  congr 1; ext j; simp only [Rack.faceRight_apply, Fin.val_castSucc, Fin.val_succ]
  by_cases hjeq : j = r
  · subst hjeq; simp [hr]
  · have hjne : j.val ≠ r.val := fun h ↦ hjeq (Fin.ext h); split_ifs <;> first | rfl | omega

/-- Over any quandle $Q$, the left differential $d^k_l$ preserves $C^\bullet_{\mathrm{Q}}(M, Q, A)$.
-/
theorem diffLeft_mem_cochainSubmodule {R M Q : Type*} [CommRing R] [Quandle Q]
    [Rack.RightModule Q M] {k : ℕ} {A : Type*} [AddCommGroup A] [Module R A]
    {φ : Rack.Cochain M Q k A} (hφ : φ ∈ cochainSubmodule R M Q k A) :
    Rack.diffLeft (R := R) φ ∈ cochainSubmodule R M Q (k + 1) A := by
  intro m a ha; obtain ⟨r, hr⟩ := (Rack.isDegenerateTuple_succ_iff a).mp ha
  rw [Rack.diffLeft_apply]
  refine alternating_sum_eq_zero_of_adjacent r
    (fun i ↦ φ (Rack.RightModule.actRight m (a i)) (Rack.faceLeft i a)) ?_
    fun i hi1 hi2 ↦ hφ _ _ (isDegenerateTuple_face_of_ne (a i ◃ ·) r a hr hi1 hi2)
  rw [hr]; congr 1; ext j; simp only [Rack.faceLeft_apply, Fin.val_castSucc, Fin.val_succ]
  by_cases hjeq : j = r
  · subst hjeq; simp [hr]
  · have hjne : j.val ≠ r.val := fun h ↦ hjeq (Fin.ext h)
    split_ifs <;> first | exact congrArg (· ◃ a j.castSucc) hr | rfl | omega

/-- Over any quandle $Q$, $d^k_{\alpha_l, \alpha_r}$ preserves $C^\bullet_{\mathrm{Q}}(M, Q, A)$. -/
theorem twoTermDiff_mem_cochainSubmodule {R : Type*} [CommRing R] (α_l α_r : R) {M Q : Type*}
    [Quandle Q] [Rack.RightModule Q M] {k : ℕ} {A : Type*} [AddCommGroup A] [Module R A]
    {φ : Rack.Cochain M Q k A} (hφ : φ ∈ cochainSubmodule R M Q k A) :
    Rack.twoTermDiff α_l α_r φ ∈ cochainSubmodule R M Q (k + 1) A :=
  (cochainSubmodule R M Q (k + 1) A).sub_mem
    ((cochainSubmodule R M Q (k + 1) A).smul_mem α_l (diffLeft_mem_cochainSubmodule hφ))
    ((cochainSubmodule R M Q (k + 1) A).smul_mem α_r (diffRight_mem_cochainSubmodule hφ))

/-- Restricted two-term quandle differential $d^{k,\mathrm{Q}}_{\alpha_l, \alpha_r} :
C^k_{\mathrm{Q}}(M, Q, A) \to_R C^{k+1}_{\mathrm{Q}}(M, Q, A)$. -/
def twoTermDiff {R : Type*} [CommRing R] (α_l α_r : R) {M Q : Type*} [Quandle Q]
    [Rack.RightModule Q M] {k : ℕ} {A : Type*} [AddCommGroup A] [Module R A] :
    cochainSubmodule R M Q k A →ₗ[R] cochainSubmodule R M Q (k + 1) A where
  toFun φ := ⟨Rack.twoTermDiff α_l α_r φ.1, twoTermDiff_mem_cochainSubmodule α_l α_r φ.2⟩
  map_add' φ ψ := Subtype.ext (map_add (Rack.twoTermDiff α_l α_r) φ.1 ψ.1)
  map_smul' r φ := Subtype.ext (map_smul (Rack.twoTermDiff α_l α_r) r φ.1)

/-- Definitional unfolding of `Quandle.twoTermDiff` on underlying rack cochains. -/
theorem twoTermDiff_def {R : Type*} [CommRing R] (α_l α_r : R) {M Q : Type*} [Quandle Q]
    [Rack.RightModule Q M] {k : ℕ} {A : Type*} [AddCommGroup A] [Module R A]
    (φ : cochainSubmodule R M Q k A) :
    (twoTermDiff α_l α_r φ).1 = Rack.twoTermDiff α_l α_r φ.1 := rfl

/-- Coercion of `Quandle.twoTermDiff` to `Rack.Cochain` agrees with `Rack.twoTermDiff`. -/
@[simp, grind =] theorem coe_twoTermDiff_apply {R : Type*} [CommRing R] (α_l α_r : R)
    {M Q : Type*} [Quandle Q] [Rack.RightModule Q M] {k : ℕ} {A : Type*} [AddCommGroup A]
    [Module R A] (φ : cochainSubmodule R M Q k A) :
    (twoTermDiff α_l α_r φ : Rack.Cochain M Q (k + 1) A) = Rack.twoTermDiff α_l α_r φ.1 := rfl

/-- The restricted quandle differential squares to zero: $d^{k+1,\mathrm{Q}}_{\alpha_l, \alpha_r}
\circ d^{k,\mathrm{Q}}_{\alpha_l, \alpha_r} = 0$. -/
theorem twoTermDiff_comp_twoTermDiff {R : Type*} [CommRing R] (α_l α_r : R) {M Q : Type*}
    [Quandle Q] [Rack.RightModule Q M] {k : ℕ} {A : Type*} [AddCommGroup A] [Module R A] :
    (twoTermDiff α_l α_r ∘ₗ twoTermDiff α_l α_r :
        cochainSubmodule R M Q k A →ₗ[R] cochainSubmodule R M Q (k + 2) A) = 0 := by
  ext φ m a; exact congrFun (congrFun
    (LinearMap.congr_fun (Rack.twoTermDiff_comp_twoTermDiff α_l α_r) φ.1) m) a

section TwoTermQuandleCohomology
variable (R : Type*) [CommRing R] (α_l α_r : R) (M Q : Type*) [Quandle Q] [Rack.RightModule Q M]

/-- Two-term quandle $k$-cocycle submodule $C^k_{\mathrm{Q}}(M, Q, A) \cap \ker(d^k_{\alpha_l,
\alpha_r}) \subseteq C^k(M, Q, A)$. -/
def twoTermCocycleSubmodule (k : ℕ) (A : Type*) [AddCommGroup A] [Module R A] :
    Submodule R (Rack.Cochain M Q k A) :=
  cochainSubmodule R M Q k A ⊓ Rack.twoTermCocycleSubmodule R α_l α_r M Q k A

/-- Two-term quandle $k$-coboundary submodule ($\bot$ for $k = 0$, $d^n_{\alpha_l,
\alpha_r}(C^n_{\mathrm{Q}})$ for $k = n + 1$). -/
def twoTermCoboundarySubmodule :
    (k : ℕ) → (A : Type*) → [AddCommGroup A] → [Module R A] → Submodule R (Rack.Cochain M Q k A)
  | 0, _, _, _ => ⊥
  | n + 1, A, _, _ => (cochainSubmodule R M Q n A).map (Rack.twoTermDiff α_l α_r)

/-- The degree-$0$ quandle coboundary submodule is $\bot$. -/
@[simp] theorem twoTermCoboundarySubmodule_zero (A : Type*) [AddCommGroup A] [Module R A] :
    twoTermCoboundarySubmodule R α_l α_r M Q 0 A = ⊥ := rfl

/-- Degree-$(n+1)$ quandle coboundaries equal $d^n_{\alpha_l, \alpha_r}(C^n_{\mathrm{Q}})$. -/
@[simp] theorem twoTermCoboundarySubmodule_succ (n : ℕ) (A : Type*) [AddCommGroup A] [Module R A] :
    twoTermCoboundarySubmodule R α_l α_r M Q (n + 1) A =
      (cochainSubmodule R M Q n A).map (Rack.twoTermDiff α_l α_r) := rfl

/-- Quandle $k$-coboundaries pulled back into `Quandle.twoTermCocycleSubmodule`. -/
def twoTermCoboundaryInCocycle (k : ℕ) (A : Type*) [AddCommGroup A] [Module R A] :
    Submodule R (twoTermCocycleSubmodule R α_l α_r M Q k A) :=
  (twoTermCoboundarySubmodule R α_l α_r M Q k A).comap
    (twoTermCocycleSubmodule R α_l α_r M Q k A).subtype

/-- Two-term distributive quandle cohomology $R$-module $H^k_{\alpha_l, \alpha_r}(M, Q, A)$ as the
quotient of quandle $k$-cocycles by quandle $k$-coboundaries. -/
def TwoTermCohomology (k : ℕ) (A : Type*) [AddCommGroup A] [Module R A] : Type _ :=
  twoTermCocycleSubmodule R α_l α_r M Q k A ⧸ twoTermCoboundaryInCocycle R α_l α_r M Q k A

/-- Definitional unfolding of `Quandle.TwoTermCohomology`. -/
theorem twoTermCohomology_def (k : ℕ) (A : Type*) [AddCommGroup A] [Module R A] :
    TwoTermCohomology R α_l α_r M Q k A =
      (twoTermCocycleSubmodule R α_l α_r M Q k A ⧸
        twoTermCoboundaryInCocycle R α_l α_r M Q k A) := rfl

/-- Canonical additive commutative group structure on `Quandle.TwoTermCohomology`. -/
instance instAddCommGroupTwoTermCohomology (k : ℕ) (A : Type*) [AddCommGroup A] [Module R A] :
    AddCommGroup (TwoTermCohomology R α_l α_r M Q k A) :=
  Submodule.Quotient.addCommGroup (twoTermCoboundaryInCocycle R α_l α_r M Q k A)

/-- Canonical $R$-module structure on `Quandle.TwoTermCohomology`. -/
instance instModuleTwoTermCohomology (k : ℕ) (A : Type*) [AddCommGroup A] [Module R A] :
    Module R (TwoTermCohomology R α_l α_r M Q k A) :=
  Submodule.Quotient.module (twoTermCoboundaryInCocycle R α_l α_r M Q k A)

/-- Canonical $R$-linear cohomology class projection onto `Quandle.TwoTermCohomology`. -/
def twoTermCohomologyMk (k : ℕ) (A : Type*) [AddCommGroup A] [Module R A] :
    twoTermCocycleSubmodule R α_l α_r M Q k A →ₗ[R] TwoTermCohomology R α_l α_r M Q k A :=
  Submodule.mkQ (twoTermCoboundaryInCocycle R α_l α_r M Q k A)

/-- Surjectivity of `Quandle.twoTermCohomologyMk`. -/
theorem surjective_twoTermCohomologyMk (k : ℕ) (A : Type*) [AddCommGroup A] [Module R A] :
    Function.Surjective (twoTermCohomologyMk R α_l α_r M Q k A) :=
  Submodule.mkQ_surjective (twoTermCoboundaryInCocycle R α_l α_r M Q k A)

/-- Canonical $R$-linear inclusion of quandle $k$-cocycles into rack $k$-cocycles. -/
def toRackCocycle (k : ℕ) (A : Type*) [AddCommGroup A] [Module R A] :
    twoTermCocycleSubmodule R α_l α_r M Q k A →ₗ[R]
      Rack.twoTermCocycleSubmodule R α_l α_r M Q k A := Submodule.inclusion inf_le_right

/-- Inclusion of quandle $k$-cocycles maps quandle $k$-coboundaries into rack $k$-coboundaries. -/
theorem twoTermCoboundaryInCocycle_le_comap_toRackCocycle (k : ℕ) (A : Type*) [AddCommGroup A]
    [Module R A] :
    twoTermCoboundaryInCocycle R α_l α_r M Q k A ≤
      (Rack.twoTermCoboundaryInCocycle R α_l α_r M Q k A).comap
        (toRackCocycle R α_l α_r M Q k A) := by
  intro φ hφ; cases k with | zero => exact hφ | succ n => rcases hφ with ⟨ψ, _, hψ⟩; exact ⟨ψ, hψ⟩

/-- Canonical $R$-linear subcomplex comparison map $H^k_{\alpha_l, \alpha_r}(M, Q, A) \to_R
H^{k,\mathrm{R}}_{\alpha_l, \alpha_r}(M, Q, A)$. -/
def toRackCohomology (k : ℕ) (A : Type*) [AddCommGroup A] [Module R A] :
    TwoTermCohomology R α_l α_r M Q k A →ₗ[R] Rack.TwoTermCohomology R α_l α_r M Q k A :=
  Submodule.mapQ (twoTermCoboundaryInCocycle R α_l α_r M Q k A)
    (Rack.twoTermCoboundaryInCocycle R α_l α_r M Q k A) (toRackCocycle R α_l α_r M Q k A)
    (twoTermCoboundaryInCocycle_le_comap_toRackCocycle R α_l α_r M Q k A)

/-- Definitional unfolding of `Quandle.toRackCohomology`. -/
theorem toRackCohomology_def (k : ℕ) (A : Type*) [AddCommGroup A] [Module R A] :
    toRackCohomology R α_l α_r M Q k A =
      Submodule.mapQ (twoTermCoboundaryInCocycle R α_l α_r M Q k A)
        (Rack.twoTermCoboundaryInCocycle R α_l α_r M Q k A) (toRackCocycle R α_l α_r M Q k A)
        (twoTermCoboundaryInCocycle_le_comap_toRackCocycle R α_l α_r M Q k A) := rfl

/-- Explicit $R$-linear isomorphism $H^0_{\alpha_l, \alpha_r}(M, Q, A) \simeq_R
H^{0,\mathrm{R}}_{\alpha_l, \alpha_r}(M, Q, A)$ lifting `Quandle.toRackCohomology` in degree $0$. -/
def toRackCohomologyZeroEquiv (A : Type*) [AddCommGroup A] [Module R A] :
    TwoTermCohomology R α_l α_r M Q 0 A ≃ₗ[R] Rack.TwoTermCohomology R α_l α_r M Q 0 A :=
  LinearEquiv.ofLinearMap (toRackCohomology R α_l α_r M Q 0 A)
    (Submodule.mapQ (Rack.twoTermCoboundaryInCocycle R α_l α_r M Q 0 A)
      (twoTermCoboundaryInCocycle R α_l α_r M Q 0 A)
      ({ toFun := fun ψ ↦ ⟨ψ.1, ⟨fun _ a ha ↦ (Rack.not_isDegenerateTuple_zero a ha).elim, ψ.2⟩⟩
         map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }) fun _ hψ ↦ hψ)
    (by ext ⟨ψ, hψ⟩; rfl) (by ext ⟨φ, hφ⟩; rfl)

/-- Forward evaluation of `Quandle.toRackCohomologyZeroEquiv` agrees with `toRackCohomology`. -/
@[simp, grind =] theorem toRackCohomologyZeroEquiv_apply (A : Type*) [AddCommGroup A] [Module R A]
    (x : TwoTermCohomology R α_l α_r M Q 0 A) :
    toRackCohomologyZeroEquiv R α_l α_r M Q A x = toRackCohomology R α_l α_r M Q 0 A x := rfl

/-- Inverse evaluation of `Quandle.toRackCohomologyZeroEquiv` on a degree-$0$ rack cocycle class. -/
@[simp, grind =] theorem toRackCohomologyZeroEquiv_symm_mk (A : Type*) [AddCommGroup A]
    [Module R A] (ψ : Rack.twoTermCocycleSubmodule R α_l α_r M Q 0 A) :
    (toRackCohomologyZeroEquiv R α_l α_r M Q A).symm
        (Rack.twoTermCohomologyMk R α_l α_r M Q 0 A ψ) =
      twoTermCohomologyMk R α_l α_r M Q 0 A
        ⟨ψ.1, ⟨fun _ a ha ↦ (Rack.not_isDegenerateTuple_zero a ha).elim, ψ.2⟩⟩ := rfl

/-- `Quandle.toRackCohomology` is bijective in degree $0$. -/
theorem bijective_toRackCohomology_zero (A : Type*) [AddCommGroup A] [Module R A] :
    Function.Bijective (toRackCohomology R α_l α_r M Q 0 A) :=
  (toRackCohomologyZeroEquiv R α_l α_r M Q A).bijective

/-- Explicit $R$-linear isomorphism $H^1_{\alpha_l, \alpha_r}(M, Q, A) \simeq_R
H^{1,\mathrm{R}}_{\alpha_l, \alpha_r}(M, Q, A)$ lifting `Quandle.toRackCohomology` in degree $1$. -/
def toRackCohomologyOneEquiv (A : Type*) [AddCommGroup A] [Module R A] :
    TwoTermCohomology R α_l α_r M Q 1 A ≃ₗ[R] Rack.TwoTermCohomology R α_l α_r M Q 1 A :=
  LinearEquiv.ofLinearMap (toRackCohomology R α_l α_r M Q 1 A)
    (Submodule.mapQ (Rack.twoTermCoboundaryInCocycle R α_l α_r M Q 1 A)
      (twoTermCoboundaryInCocycle R α_l α_r M Q 1 A)
      ({ toFun := fun ψ ↦ ⟨ψ.1, ⟨fun _ a ha ↦ (Rack.not_isDegenerateTuple_one a ha).elim, ψ.2⟩⟩
         map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl })
      fun _ ⟨η, hη⟩ ↦ ⟨η, fun _ a ha ↦ (Rack.not_isDegenerateTuple_zero a ha).elim, hη⟩)
    (by ext ⟨ψ, hψ⟩; rfl) (by ext ⟨φ, hφ⟩; rfl)

/-- Forward evaluation of `Quandle.toRackCohomologyOneEquiv` agrees with `toRackCohomology`. -/
@[simp, grind =] theorem toRackCohomologyOneEquiv_apply (A : Type*) [AddCommGroup A] [Module R A]
    (x : TwoTermCohomology R α_l α_r M Q 1 A) :
    toRackCohomologyOneEquiv R α_l α_r M Q A x = toRackCohomology R α_l α_r M Q 1 A x := rfl

/-- Inverse evaluation of `Quandle.toRackCohomologyOneEquiv` on a degree-$1$ rack cocycle class. -/
@[simp, grind =] theorem toRackCohomologyOneEquiv_symm_mk (A : Type*) [AddCommGroup A]
    [Module R A] (ψ : Rack.twoTermCocycleSubmodule R α_l α_r M Q 1 A) :
    (toRackCohomologyOneEquiv R α_l α_r M Q A).symm
        (Rack.twoTermCohomologyMk R α_l α_r M Q 1 A ψ) =
      twoTermCohomologyMk R α_l α_r M Q 1 A
        ⟨ψ.1, ⟨fun _ a ha ↦ (Rack.not_isDegenerateTuple_one a ha).elim, ψ.2⟩⟩ := rfl

/-- `Quandle.toRackCohomology` is bijective in degree $1$. -/
theorem bijective_toRackCohomology_one (A : Type*) [AddCommGroup A] [Module R A] :
    Function.Bijective (toRackCohomology R α_l α_r M Q 1 A) :=
  (toRackCohomologyOneEquiv R α_l α_r M Q A).bijective
end TwoTermQuandleCohomology

/-- Membership in `Quandle.twoTermCocycleSubmodule` means degenerate-tuple and differential
vanishing. -/
@[simp, grind =] theorem mem_twoTermCocycleSubmodule_iff {R : Type*} [CommRing R] {α_l α_r : R}
    {M Q : Type*} [Quandle Q] [Rack.RightModule Q M] {k : ℕ} {A : Type*} [AddCommGroup A]
    [Module R A] {φ : Rack.Cochain M Q k A} :
    φ ∈ twoTermCocycleSubmodule R α_l α_r M Q k A ↔
      φ ∈ cochainSubmodule R M Q k A ∧ Rack.twoTermDiff α_l α_r φ = 0 := Iff.rfl

/-- A quandle cocycle represents zero in `Quandle.TwoTermCohomology` iff it is a quandle coboundary.
-/
@[simp, grind =] theorem twoTermCohomologyMk_eq_zero_iff {R : Type*} [CommRing R] {α_l α_r : R}
    {M Q : Type*} [Quandle Q] [Rack.RightModule Q M] {k : ℕ} {A : Type*} [AddCommGroup A]
    [Module R A] (φ : twoTermCocycleSubmodule R α_l α_r M Q k A) :
    twoTermCohomologyMk R α_l α_r M Q k A φ = 0 ↔
      φ.1 ∈ twoTermCoboundarySubmodule R α_l α_r M Q k A :=
  Submodule.Quotient.mk_eq_zero (twoTermCoboundaryInCocycle R α_l α_r M Q k A)

/-- Underlying cochain of `Quandle.toRackCocycle φ` is `φ.1`. -/
@[simp, grind =] theorem toRackCocycle_apply_coe {R : Type*} [CommRing R] {α_l α_r : R}
    {M Q : Type*} [Quandle Q] [Rack.RightModule Q M] {k : ℕ} {A : Type*} [AddCommGroup A]
    [Module R A] (φ : twoTermCocycleSubmodule R α_l α_r M Q k A) :
    (toRackCocycle R α_l α_r M Q k A φ).1 = φ.1 := rfl

/-- Evaluation of `Quandle.toRackCohomology` on a quandle cocycle class `[φ]`. -/
@[simp, grind =] theorem toRackCohomology_mk {R : Type*} [CommRing R] {α_l α_r : R} {M Q : Type*}
    [Quandle Q] [Rack.RightModule Q M] {k : ℕ} {A : Type*} [AddCommGroup A] [Module R A]
    (φ : twoTermCocycleSubmodule R α_l α_r M Q k A) :
    toRackCohomology R α_l α_r M Q k A (twoTermCohomologyMk R α_l α_r M Q k A φ) =
      Rack.twoTermCohomologyMk R α_l α_r M Q k A (toRackCocycle R α_l α_r M Q k A φ) := rfl

/-- In degree $2$, the subcomplex comparison map `Quandle.toRackCohomology` is injective. -/
theorem injective_toRackCohomology_two (R : Type*) [CommRing R] (α_l α_r : R) (M Q : Type*)
    [Quandle Q] [Rack.RightModule Q M] (A : Type*) [AddCommGroup A] [Module R A] :
    Function.Injective (toRackCohomology R α_l α_r M Q 2 A) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx
  obtain ⟨φ, rfl⟩ := surjective_twoTermCohomologyMk R α_l α_r M Q 2 A x
  rw [LinearMap.mem_ker, toRackCohomology_mk, Rack.twoTermCohomologyMk_eq_zero_iff,
    toRackCocycle_apply_coe, Rack.twoTermCoboundarySubmodule_succ] at hx
  obtain ⟨η, hη⟩ := hx
  rw [twoTermCohomologyMk_eq_zero_iff, twoTermCoboundarySubmodule_succ]
  exact ⟨η, fun _ a ha ↦ (Rack.not_isDegenerateTuple_one a ha).elim, hη⟩

/-- At equal weights $(\alpha, \alpha)$ in degree $2$, `Quandle.toRackCohomology` is not surjective
whenever $M$ and $Q$ are nonempty and $A$ is nontrivial. -/
theorem not_surjective_toRackCohomology_two_same (R : Type*) [CommRing R] (α : R) (M Q : Type*)
    [Quandle Q] [Rack.RightModule Q M] [Nonempty M] [Nonempty Q] (A : Type*) [AddCommGroup A]
    [Module R A] [Nontrivial A] :
    ¬ Function.Surjective (toRackCohomology R α α M Q 2 A) := by
  intro hsurj
  obtain ⟨m₀⟩ := ‹Nonempty M›; obtain ⟨q₀⟩ := ‹Nonempty Q›; obtain ⟨a₀, ha₀⟩ := exists_ne (0 : A)
  let φ : Rack.Cochain M Q 2 A := fun _ _ ↦ a₀
  have hφ_cocycle : φ ∈ Rack.twoTermCocycleSubmodule R α α M Q 2 A := by
    ext m a; rw [Rack.twoTermDiff_apply, Rack.diffLeft_apply, Rack.diffRight_apply,
      Fin.sum_univ_three]; simp only [φ, Pi.zero_apply, sub_self]
  obtain ⟨x, hx⟩ := hsurj (Rack.twoTermCohomologyMk R α α M Q 2 A ⟨φ, hφ_cocycle⟩)
  obtain ⟨ψ, rfl⟩ := surjective_twoTermCohomologyMk R α α M Q 2 A x
  rw [toRackCohomology_mk, ← sub_eq_zero, ← map_sub, Rack.twoTermCohomologyMk_eq_zero_iff,
    Rack.twoTermCoboundarySubmodule_succ] at hx
  obtain ⟨η, hη⟩ := hx
  have hdeg : Rack.IsDegenerateTuple ![q₀, q₀] := by simp
  have h1 : Rack.twoTermDiff α α η m₀ ![q₀, q₀] = 0 :=
    twoTermDiff_mem_cochainSubmodule α α
      (fun _ a ha ↦ (Rack.not_isDegenerateTuple_one a ha).elim) m₀ ![q₀, q₀] hdeg
  have heval : Rack.twoTermDiff α α η m₀ ![q₀, q₀] = ψ.1 m₀ ![q₀, q₀] - a₀ :=
    congrFun (congrFun hη m₀) ![q₀, q₀]
  rw [h1, ψ.2.1 m₀ ![q₀, q₀] hdeg, zero_sub, zero_eq_neg] at heval; exact ha₀ heval

end Quandle

/-! ### Shadow 2-Cocycles, Carter–Kamada–Saito Cocycle, and Positive Degree-1 Cohomology -/

namespace Rack

/-- A ternary map $\omega : M \to Q \to Q \to A$ over a rack $Q$ and right $Q$-module $M$ is a
shadow $2$-cocycle if $\omega(m, a, a) = 0$ and $\omega$ satisfies the six-term shadow $2$-cocycle
equation. -/
def IsShadowTwoCocycle {M Q A : Type*} [Rack Q] [RightModule Q M] [AddCommMonoid A]
    (ω : M → Q → Q → A) : Prop :=
  (∀ (m : M) (a : Q), ω m a a = 0) ∧ ∀ (m : M) (a b c : Q),
    ω m a b + ω (RightModule.actRight m b) (b ◃ a) c + ω m b c =
      ω (RightModule.actRight m c) (c ◃ a) (c ◃ b) + ω m a c + ω (RightModule.actRight m a) b c

/-- Definitional unfolding of `Rack.IsShadowTwoCocycle`. -/
theorem isShadowTwoCocycle_def {M Q A : Type*} [Rack Q] [RightModule Q M] [AddCommMonoid A]
    (ω : M → Q → Q → A) :
    IsShadowTwoCocycle ω = ((∀ (m : M) (a : Q), ω m a a = 0) ∧ ∀ (m : M) (a b c : Q),
      ω m a b + ω (RightModule.actRight m b) (b ◃ a) c + ω m b c =
        ω (RightModule.actRight m c) (c ◃ a) (c ◃ b) + ω m a c +
          ω (RightModule.actRight m a) b c) := rfl

/-- Characterization of `Rack.IsShadowTwoCocycle` by diagonal vanishing and the six-term law. -/
@[simp, grind =] theorem isShadowTwoCocycle_iff {M Q A : Type*} [Rack Q] [RightModule Q M]
    [AddCommMonoid A] (ω : M → Q → Q → A) :
    IsShadowTwoCocycle ω ↔ (∀ (m : M) (a : Q), ω m a a = 0) ∧ ∀ (m : M) (a b c : Q),
      ω m a b + ω (RightModule.actRight m b) (b ◃ a) c + ω m b c =
        ω (RightModule.actRight m c) (c ◃ a) (c ◃ b) + ω m a c +
          ω (RightModule.actRight m a) b c := Iff.rfl

/-- Views a ternary shadow map $\omega : M \to Q \to Q \to A$ as a rack $2$-cochain. -/
def ofShadowTwoCochain {M Q A : Type*} (ω : M → Q → Q → A) : Cochain M Q 2 A :=
  fun m x ↦ ω m (x 0) (x 1)

/-- Pointwise evaluation of `Rack.ofShadowTwoCochain`. -/
@[simp, grind =] theorem ofShadowTwoCochain_apply {M Q A : Type*} (ω : M → Q → Q → A) (m : M)
    (x : Fin 2 → Q) : ofShadowTwoCochain ω m x = ω m (x 0) (x 1) := rfl

/-- Evaluates a rack $2$-cochain as a ternary shadow map $(m, a, b) \mapsto \varphi(m, (a, b))$. -/
def toShadowTwoCochain {M Q A : Type*} (φ : Cochain M Q 2 A) : M → Q → Q → A :=
  fun m a b ↦ φ m ![a, b]

/-- Pointwise evaluation of `Rack.toShadowTwoCochain`. -/
@[simp, grind =] theorem toShadowTwoCochain_apply {M Q A : Type*} (φ : Cochain M Q 2 A) (m : M)
    (a b : Q) : toShadowTwoCochain φ m a b = φ m ![a, b] := rfl

private lemma twoTermDiff_one_one_ofShadowTwoCochain {R M Q A : Type*} [CommRing R] [Rack Q]
    [RightModule Q M] [AddCommGroup A] [Module R A] (ω : M → Q → Q → A) (m : M) (x : Fin 3 → Q) :
    twoTermDiff (1 : R) 1 (ofShadowTwoCochain ω) m x =
      (ω (RightModule.actRight m (x 0)) (x 1) (x 2) -
        ω (RightModule.actRight m (x 1)) (x 1 ◃ x 0) (x 2) +
        ω (RightModule.actRight m (x 2)) (x 2 ◃ x 0) (x 2 ◃ x 1)) -
        (ω m (x 1) (x 2) - ω m (x 0) (x 2) + ω m (x 0) (x 1)) := by
  have hp2 : (-1 : R) ^ 2 = 1 := by ring
  rw [twoTermDiff_apply, one_smul, one_smul, diffLeft_apply, diffRight_apply,
    Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, hp2, one_smul,
    neg_one_smul, ofShadowTwoCochain_apply, faceLeft_apply, faceRight_apply, Fin.castSucc_zero,
    Fin.castSucc_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Nat.lt_irrefl, ↓reduceIte,
    Nat.zero_lt_succ, Nat.one_lt_succ_succ, Nat.not_lt_zero, sub_eq_add_neg]

/-- Degree-$2$ shadow cocycle characterization: $\omega : M \to Q \to Q \to A$ satisfies
`Rack.IsShadowTwoCocycle ω` iff `Rack.ofShadowTwoCochain ω` belongs to $C^2_{\mathrm{Q}}(M, Q, A)
\cap \ker(d^2_{1, 1})$. -/
theorem isShadowTwoCocycle_iff_mem_cochainSubmodule_and_ker {R M Q A : Type*} [CommRing R]
    [Rack Q] [RightModule Q M] [AddCommGroup A] [Module R A] (ω : M → Q → Q → A) :
    IsShadowTwoCocycle ω ↔
      ofShadowTwoCochain ω ∈ Quandle.cochainSubmodule R M Q 2 A ∧
        ofShadowTwoCochain ω ∈ LinearMap.ker (twoTermDiff (1 : R) 1) := by
  rw [isShadowTwoCocycle_iff, Quandle.mem_cochainSubmodule_two_iff]
  refine and_congr (forall_congr' fun m ↦ forall_congr' fun a ↦ by simp)
    ⟨fun h ↦ ?_, fun h m a b c ↦ ?_⟩
  · rw [LinearMap.mem_ker]; ext m x
    change twoTermDiff (1 : R) 1 (ofShadowTwoCochain ω) m x = 0
    rw [twoTermDiff_one_one_ofShadowTwoCochain, sub_eq_zero]
    have h' := congrArg (fun t ↦ t - ω m (x 0) (x 2) -
      ω (RightModule.actRight m (x 1)) (x 1 ◃ x 0) (x 2)) (h m (x 0) (x 1) (x 2)).symm
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h'
  · rw [LinearMap.mem_ker] at h
    have heval : twoTermDiff (1 : R) 1 (ofShadowTwoCochain ω) m ![a, b, c] = 0 :=
      congrFun (congrFun h m) ![a, b, c]
    rw [twoTermDiff_one_one_ofShadowTwoCochain, sub_eq_zero] at heval
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at heval
    have h' := congrArg (fun t ↦ t + ω m a c + ω (RightModule.actRight m b) (b ◃ a) c) heval.symm
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h'

end Rack

namespace Quandle

/-- Over a quandle $Q$, a rack $2$-cochain $\varphi \in C^2(M, Q, A)$ lies in $C^2_{\mathrm{Q}}(M,
Q, A) \cap \ker(d^2_{1, 1})$ iff `Rack.toShadowTwoCochain φ` is a shadow $2$-cocycle. -/
theorem mem_cochainSubmodule_and_ker_twoTermDiff_iff_isShadowTwoCocycle {R M Q A : Type*}
    [CommRing R] [Quandle Q] [Rack.RightModule Q M] [AddCommGroup A] [Module R A]
    (φ : Rack.Cochain M Q 2 A) :
    (φ ∈ cochainSubmodule R M Q 2 A ∧ φ ∈ LinearMap.ker (Rack.twoTermDiff (1 : R) 1)) ↔
      Rack.IsShadowTwoCocycle (Rack.toShadowTwoCochain φ) := by
  have hleft : Rack.ofShadowTwoCochain (Rack.toShadowTwoCochain φ) = φ := by
    ext m x; rw [Rack.ofShadowTwoCochain_apply, Rack.toShadowTwoCochain_apply,
      show ![x 0, x 1] = x by ext i; fin_cases i <;> rfl]
  rw [Rack.isShadowTwoCocycle_iff_mem_cochainSubmodule_and_ker (R := R), hleft]

/-- Carter--Kamada--Saito shadow $2$-cochain $\omega_{\mathrm{CKS}} : R_3 \to R_3 \to R_3 \to
\mathbb{Z}/3\mathbb{Z}$ on $R_3 = \mathrm{Dihedral}\,3$. -/
def cksShadowCocycle (m a b : Dihedral 3) : ZMod 3 :=
  let m' : ZMod 3 := m; let a' : ZMod 3 := a; let b' : ZMod 3 := b
  if a' = b' then 0 else if (m' = 2 ∧ a' ≠ 2 ∧ b' ≠ 2) ∨ (m' ≠ 2 ∧ a' = 2) then 1 else 0

/-- Definitional unfolding of `Quandle.cksShadowCocycle`. -/
theorem cksShadowCocycle_def (m a b : Dihedral 3) :
    cksShadowCocycle m a b = (let m' : ZMod 3 := m; let a' : ZMod 3 := a; let b' : ZMod 3 := b
      if a' = b' then 0 else if (m' = 2 ∧ a' ≠ 2 ∧ b' ≠ 2) ∨ (m' ≠ 2 ∧ a' = 2) then 1 else 0) :=
  rfl

private def cksShadowFormula (m a b : ZMod 3) : ZMod 3 :=
  if a = b then 0 else if (m = 2 ∧ a ≠ 2 ∧ b ≠ 2) ∨ (m ≠ 2 ∧ a = 2) then 1 else 0

private lemma cksShadowFormula_cocycle : ∀ m a b c : ZMod 3,
    cksShadowFormula m a b + cksShadowFormula (2 * b - m) (2 * b - a) c + cksShadowFormula m b c =
      cksShadowFormula (2 * c - m) (2 * c - a) (2 * c - b) + cksShadowFormula m a c +
        cksShadowFormula (2 * a - m) b c := by decide

/-- The Carter--Kamada--Saito shadow $2$-cochain on $R_3$ over $\mathbb{Z}/3\mathbb{Z}$ is a shadow
$2$-cocycle. -/
theorem isShadowTwoCocycle_cksShadowCocycle : Rack.IsShadowTwoCocycle cksShadowCocycle :=
  (Rack.isShadowTwoCocycle_iff _).mpr
    ⟨fun _ _ ↦ ite_eq_left rfl, fun m a b c ↦ cksShadowFormula_cocycle m a b c⟩

/-- The Carter--Kamada--Saito shadow $2$-cocycle on $R_3$ is nonzero ($\omega_{\mathrm{CKS}}(0, 2,
0) = 1 \ne 0$). -/
theorem cksShadowCocycle_ne_zero : cksShadowCocycle ≠ 0 := fun h ↦
  absurd (congrFun (congrFun (congrFun h (show Dihedral 3 from (0 : ZMod 3)))
    (show Dihedral 3 from (2 : ZMod 3))) (show Dihedral 3 from (0 : ZMod 3))) (by decide)

/-- Negative witness: constant nonzero map on $R_3$ over $\mathbb{Z}/3\mathbb{Z}$ is not a shadow
$2$-cocycle. -/
theorem not_isShadowTwoCocycle_const_dihedral_three :
    ¬ Rack.IsShadowTwoCocycle (fun _ _ _ : Dihedral 3 ↦ (1 : ZMod 3)) := fun h ↦
  absurd (h.1 (show Dihedral 3 from (0 : ZMod 3)) (show Dihedral 3 from (0 : ZMod 3))) (by decide)

/-- Standard degree-$2$ quandle cohomology $H^2_{1, 1}(R_3, R_3, \mathbb{Z}/3\mathbb{Z})$ is
nontrivial, witnessed by `Quandle.cksShadowCocycle` on $(0, 0, 1) + (0, 1, 2) + (0, 2, 0)$. -/
instance instNontrivialTwoTermCohomologyCKS :
    Nontrivial (TwoTermCohomology (ZMod 3) 1 1 (Dihedral 3) (Dihedral 3) 2 (ZMod 3)) := by
  have hmem := (Rack.isShadowTwoCocycle_iff_mem_cochainSubmodule_and_ker (R := ZMod 3)
    cksShadowCocycle).mp isShadowTwoCocycle_cksShadowCocycle
  refine ⟨⟨twoTermCohomologyMk (ZMod 3) 1 1 (Dihedral 3) (Dihedral 3) 2 (ZMod 3)
    ⟨Rack.ofShadowTwoCochain cksShadowCocycle, hmem⟩, 0, ?_⟩⟩
  rw [Ne, twoTermCohomologyMk_eq_zero_iff, twoTermCoboundarySubmodule_succ]
  rintro ⟨ψ, -, hψ⟩
  let z0 : Dihedral 3 := (0 : ZMod 3); let z1 : Dihedral 3 := (1 : ZMod 3)
  let z2 : Dihedral 3 := (2 : ZMod 3)
  have coboundary_two (a b : Dihedral 3) :
      Rack.twoTermDiff (1 : ZMod 3) 1 ψ z0 ![a, b] =
        (ψ (a ◃ z0) (fun _ ↦ b) - ψ (b ◃ z0) (fun _ ↦ b ◃ a)) -
          (ψ z0 (fun _ ↦ b) - ψ z0 (fun _ ↦ a)) := by
    rw [Rack.twoTermDiff_apply, one_smul, one_smul, Rack.diffLeft_apply, Rack.diffRight_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul,
      Rack.self_actRight_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      sub_eq_add_neg]
    rw [show Rack.faceLeft 0 ![a, b] = fun _ ↦ b by ext j; rw [Fin.eq_zero j]; simp,
      show Rack.faceLeft 1 ![a, b] = fun _ ↦ b ◃ a by ext j; rw [Fin.eq_zero j]; simp,
      show Rack.faceRight 0 ![a, b] = fun _ ↦ b by ext j; rw [Fin.eq_zero j]; simp,
      show Rack.faceRight 1 ![a, b] = fun _ ↦ a by ext j; rw [Fin.eq_zero j]; simp]
  have eval_pair (a b : Dihedral 3) :
      cksShadowCocycle z0 a b = (ψ (a ◃ z0) (fun _ ↦ b) - ψ (b ◃ z0) (fun _ ↦ b ◃ a)) -
        (ψ z0 (fun _ ↦ b) - ψ z0 (fun _ ↦ a)) :=
    (congrFun (congrFun hψ z0) ![a, b]).symm.trans (coboundary_two a b)
  have e1 := eval_pair z0 z1; have e2 := eval_pair z1 z2; have e3 := eval_pair z2 z0
  rw [show z0 ◃ z0 = z0 from rfl, show z1 ◃ z0 = z2 from rfl] at e1
  rw [show z1 ◃ z0 = z2 from rfl, show z2 ◃ z0 = z1 from rfl, show z2 ◃ z1 = z0 from rfl] at e2
  rw [show z2 ◃ z0 = z1 from rfl, show z0 ◃ z0 = z0 from rfl, show z0 ◃ z2 = z1 from rfl] at e3
  have hsum : cksShadowCocycle z0 z0 z1 + cksShadowCocycle z0 z1 z2 +
      cksShadowCocycle z0 z2 z0 = 0 := by rw [e1, e2, e3]; abel
  exact absurd hsum (by decide)

/-- Positive degree-$1$ quandle cohomology $H^1_{1, -1}(R_3, R_3, \mathbb{Z})$ on the Fox dihedral
quandle $R_3 = \mathrm{Dihedral}\,3$ is nontrivial. -/
instance instNontrivialTwoTermCohomologyPosDihedralThree :
    Nontrivial (TwoTermCohomology ℤ 1 (-1) (Dihedral 3) (Dihedral 3) 1 ℤ) := by
  let φ : Rack.Cochain (Dihedral 3) (Dihedral 3) 1 ℤ := fun _ _ ↦ 1
  have hφ_cocycle : φ ∈ twoTermCocycleSubmodule ℤ 1 (-1) (Dihedral 3) (Dihedral 3) 1 ℤ := by
    refine ⟨fun _ a ha ↦ (Rack.not_isDegenerateTuple_one a ha).elim, ?_⟩
    ext m a; rw [Rack.twoTermDiff_apply, Rack.diffLeft_apply, Rack.diffRight_apply,
      Fin.sum_univ_two]; simp [φ]
  refine ⟨⟨twoTermCohomologyMk ℤ 1 (-1) (Dihedral 3) (Dihedral 3) 1 ℤ ⟨φ, hφ_cocycle⟩, 0, ?_⟩⟩
  rw [Ne, twoTermCohomologyMk_eq_zero_iff, twoTermCoboundarySubmodule_succ]
  rintro ⟨ψ, -, hψ⟩; let z0 : Dihedral 3 := (0 : ZMod 3)
  have heval : Rack.twoTermDiff (1 : ℤ) (-1) ψ z0 ![z0] = 1 := congrFun (congrFun hψ z0) ![z0]
  rw [Rack.twoTermDiff_apply, Rack.diffLeft_apply, Rack.diffRight_apply,
    Fin.sum_univ_one, Fin.sum_univ_one] at heval
  simp only [one_smul, neg_one_smul, sub_neg_eq_add, Fin.val_zero, pow_zero,
    Matrix.cons_val_zero, actRight_self] at heval
  rw [Subsingleton.elim (Rack.faceLeft 0 ![z0]) (Rack.faceRight 0 ![z0])] at heval; omega

/-- Named theorem witnessing $H^1_{1, -1}(R_3, R_3, \mathbb{Z}) \ne 0$. -/
theorem nontrivial_twoTermCohomology_pos_dihedral_three :
    Nontrivial (TwoTermCohomology ℤ 1 (-1) (Dihedral 3) (Dihedral 3) 1 ℤ) := inferInstance

end Quandle

end
