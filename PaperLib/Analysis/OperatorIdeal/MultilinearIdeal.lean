module

public import PaperLib.Analysis.Normed.HomogeneousPoly.AronBerner
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
public import TauCeti.Analysis.Normed.Operator.DunfordPettis.Basic

import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded

/-!
# Ideals of Multilinear Operators, Homogeneous Polynomials, Hyper-Ideals, and Coherence

Develops the Banach-space theory of ideals of continuous multilinear mappings and homogeneous
polynomials, following Pietsch (1983), Floret and García (2003), Pellegrino and Ribeiro (2014),
Botelho and Torres (2015), and Ribeiro, Santos, and Torres (2022) under standard Lean axioms.

## Main declarations

- `ContinuousMultilinearMap`: `symmetrize`, `polarize_ofMultilinear`, `ofFunctionals`,
  `finiteTypeSubmodule`, `mulLinearRight`, `mulScalarForm`, `compMultilinearBlocks`.
- `PaperLib.ContinuousHomogeneousPoly`: `compRightCLM`, `polarize_compRightCLM`, `mulScalar`,
  `polarize_mulScalar`, `polarize_mulScalar_ofCLM`, `evalFirst`, `polarize_evalFirst`,
  `continuousMultilinearCurryFin1_polarize`.
- `MultilinearIdeal`: `IsBanachOperatorIdeal`, `IsBanachMultiIdeal`, `IsSymmetricMultiIdeal`,
  `IsStronglySymmetricMultiIdeal`, `IsBanachPolyIdeal`, `isBanachPolyIdeal_of_polarize`,
  `IsHyperIdeal`, `IsHyperIdeal.isBanachMultiIdeal`, `IsHyperIdeal.comp_deg_one`,
  `IsCoherentCompatible`, `isCoherentCompatible_of_polarize`, `IsStronglyCoherent`,
  `isStronglyCoherent_of_polarize`, `isHyperIdeal_top`, `isStronglyCoherent_top`,
  `isBanachOperatorIdeal_compactOperator`, `dunfordPettisSubmodule`,
  `isBanachOperatorIdeal_dunfordPettis`.
-/

public section
noncomputable section

open Filter Finset Metric Topology
open scoped BigOperators

universe u v

/-! ### Part 1: Multilinear symmetrization, finite-type maps, products, and block composition -/

namespace ContinuousMultilinearMap

section Symmetrize
variable {𝕜 E F : Type*} {m : ℕ} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
/-- Symmetrization `(m!)⁻¹ • ∑ σ, T.domDomCongr σ` of a continuous `m`-multilinear map. -/
def symmetrize (T : ContinuousMultilinearMap 𝕜 (fun _ : Fin m ↦ E) F) :
    ContinuousMultilinearMap 𝕜 (fun _ : Fin m ↦ E) F :=
  ((m.factorial : 𝕜)⁻¹) • ∑ σ : Equiv.Perm (Fin m), T.domDomCongr σ

theorem symmetrize_def (T : ContinuousMultilinearMap 𝕜 (fun _ : Fin m ↦ E) F) :
    T.symmetrize = ((m.factorial : 𝕜)⁻¹) • ∑ σ : Equiv.Perm (Fin m), T.domDomCongr σ := by rfl

@[simp, grind =] theorem symmetrize_apply (T : ContinuousMultilinearMap 𝕜 (fun _ : Fin m ↦ E) F)
    (x : Fin m → E) :
    T.symmetrize x = ((m.factorial : 𝕜)⁻¹) • ∑ σ : Equiv.Perm (Fin m), T (fun i ↦ x (σ i)) := by
  simp [symmetrize]

@[simp] theorem symmetrize_domDomCongr (T : ContinuousMultilinearMap 𝕜 (fun _ : Fin m ↦ E) F)
    (τ : Equiv.Perm (Fin m)) : T.symmetrize.domDomCongr τ = T.symmetrize := by
  ext x; simp only [domDomCongr_apply, symmetrize_apply]; congr 1
  exact Equiv.sum_comp (Equiv.mulLeft τ) fun ρ : Equiv.Perm (Fin m) ↦ T (fun i ↦ x (ρ i))

/-- On the diagonal `(x, …, x)`, `T.symmetrize` coincides with `T`. -/
theorem symmetrize_diag (T : ContinuousMultilinearMap 𝕜 (fun _ : Fin m ↦ E) F) (x : E) :
    T.symmetrize (fun _ ↦ x) = T (fun _ ↦ x) := by
  have hfact : (m.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
  rw [symmetrize_apply, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul, inv_mul_cancel₀ hfact, one_smul]

/-- Symmetrizing an already symmetric continuous multilinear map leaves it unchanged. -/
theorem symmetrize_eq_self {T : ContinuousMultilinearMap 𝕜 (fun _ : Fin m ↦ E) F}
    (hT : ∀ σ : Equiv.Perm (Fin m), T.domDomCongr σ = T) : T.symmetrize = T := by
  have hfact : (m.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
  rw [symmetrize_def, Finset.sum_congr rfl fun σ _ ↦ hT σ, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul,
    inv_mul_cancel₀ hfact, one_smul]

/-- Symmetrization is norm-contractive: `‖T.symmetrize‖ ≤ ‖T‖`. -/
theorem norm_symmetrize_le (T : ContinuousMultilinearMap 𝕜 (fun _ : Fin m ↦ E) F) :
    ‖T.symmetrize‖ ≤ ‖T‖ := by
  have hpos : (0 : ℝ) < m.factorial := Nat.cast_pos.2 (Nat.factorial_pos m)
  have hdom (σ : Equiv.Perm (Fin m)) : ‖T.domDomCongr σ‖ ≤ ‖T‖ :=
    opNorm_le_bound (norm_nonneg T) fun x ↦
      (T.le_opNorm fun i ↦ x (σ i)).trans_eq (by rw [Equiv.prod_comp σ fun i ↦ ‖x i‖])
  rw [symmetrize_def, norm_smul, norm_inv, RCLike.norm_natCast]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun σ _ ↦ hdom σ)) (by positivity)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ hpos.ne']

@[simp] theorem symmetrize_zero :
    (0 : ContinuousMultilinearMap 𝕜 (fun _ : Fin m ↦ E) F).symmetrize = 0 := by ext x; simp

theorem symmetrize_add (S T : ContinuousMultilinearMap 𝕜 (fun _ : Fin m ↦ E) F) :
    (S + T).symmetrize = S.symmetrize + T.symmetrize := by
  ext x; simp [symmetrize_apply, Finset.sum_add_distrib, smul_add]

theorem symmetrize_smul (c : 𝕜) (T : ContinuousMultilinearMap 𝕜 (fun _ : Fin m ↦ E) F) :
    (c • T).symmetrize = c • T.symmetrize := by
  ext x; simp [symmetrize_apply, Finset.smul_sum, smul_comm _ c]

/-- Polarizing the diagonal polynomial of `T` recovers its symmetrization `T.symmetrize`. -/
theorem polarize_ofMultilinear (T : ContinuousMultilinearMap 𝕜 (fun _ : Fin m ↦ E) F) :
    PaperLib.ContinuousHomogeneousPoly.polarize
      (PaperLib.ContinuousHomogeneousPoly.ofMultilinear T) = T.symmetrize :=
  (PaperLib.ContinuousHomogeneousPoly.polarize_unique (symmetrize_domDomCongr T) fun x ↦ by
    rw [symmetrize_diag, PaperLib.ContinuousHomogeneousPoly.ofMultilinear_apply]).symm
end Symmetrize

section FiniteType
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {m : ℕ} {E : Fin m → Type*} {F : Type*}
  [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
/-- Elementary rank-one multilinear operator `x ↦ (∏ i, φ i (x i)) • y`. -/
def ofFunctionals (φ : ∀ i : Fin m, StrongDual 𝕜 (E i)) (y : F) : ContinuousMultilinearMap 𝕜 E F :=
  ((ContinuousMultilinearMap.mkPiAlgebra 𝕜 (Fin m) 𝕜).compContinuousLinearMap φ).smulRight y

theorem ofFunctionals_def (φ : ∀ i : Fin m, StrongDual 𝕜 (E i)) (y : F) : ofFunctionals φ y =
    ((ContinuousMultilinearMap.mkPiAlgebra 𝕜 (Fin m) 𝕜).compContinuousLinearMap φ).smulRight y :=
  by rfl

@[simp, grind =] theorem ofFunctionals_apply (φ : ∀ i : Fin m, StrongDual 𝕜 (E i)) (y : F)
    (x : ∀ i, E i) : ofFunctionals φ y x = (∏ i, φ i (x i)) • y := by simp [ofFunctionals]

/-- Submultiplicative norm bound `‖ofFunctionals φ y‖ ≤ (∏ i, ‖φ i‖) * ‖y‖`. -/
theorem norm_ofFunctionals_le (φ : ∀ i : Fin m, StrongDual 𝕜 (E i)) (y : F) :
    ‖ofFunctionals φ y‖ ≤ (∏ i, ‖φ i‖) * ‖y‖ := by
  refine opNorm_le_bound (by positivity) fun x ↦ ?_
  rw [ofFunctionals_apply, norm_smul, norm_prod]
  have hprod : ∏ i, ‖φ i (x i)‖ ≤ ∏ i, (‖φ i‖ * ‖x i‖) := by
    gcongr with i; exact (φ i).le_opNorm (x i)
  exact (mul_le_mul_of_nonneg_right hprod (norm_nonneg y)).trans_eq
    (by rw [Finset.prod_mul_distrib]; ring)

variable (𝕜 E F) in
/-- Submodule of finite-type continuous `m`-multilinear maps spanned by elementary tensors. -/
def finiteTypeSubmodule : Submodule 𝕜 (ContinuousMultilinearMap 𝕜 E F) :=
  Submodule.span 𝕜 {T | ∃ (φ : ∀ i, StrongDual 𝕜 (E i)) (y : F), T = ofFunctionals φ y}

variable (𝕜 E F) in
theorem finiteTypeSubmodule_def : finiteTypeSubmodule 𝕜 E F =
    Submodule.span 𝕜 {T | ∃ (φ : ∀ i, StrongDual 𝕜 (E i)) (y : F), T = ofFunctionals φ y} := by rfl

/-- Every elementary tensor `ofFunctionals φ y` belongs to `finiteTypeSubmodule`. -/
theorem ofFunctionals_mem_finiteTypeSubmodule (φ : ∀ i : Fin m, StrongDual 𝕜 (E i)) (y : F) :
    ofFunctionals φ y ∈ finiteTypeSubmodule 𝕜 E F := Submodule.subset_span ⟨φ, y, rfl⟩
end FiniteType

/-- The scalar multiplication map `mkPiAlgebra 𝕜 (Fin m) 𝕜` has finite type. -/
theorem mkPiAlgebra_mem_finiteTypeSubmodule {𝕜 : Type*} [NontriviallyNormedField 𝕜] (m : ℕ) :
    ContinuousMultilinearMap.mkPiAlgebra 𝕜 (Fin m) 𝕜 ∈
      finiteTypeSubmodule 𝕜 (fun _ : Fin m ↦ 𝕜) 𝕜 := by
  have heq : ContinuousMultilinearMap.mkPiAlgebra 𝕜 (Fin m) 𝕜 =
      ofFunctionals (fun _ : Fin m ↦ ContinuousLinearMap.id 𝕜 𝕜) (1 : 𝕜) := by ext; simp
  exact heq ▸ ofFunctionals_mem_finiteTypeSubmodule _ _

private lemma castSucc_update_castSucc {m : ℕ} {E : Fin (m + 1) → Type*}
    [DecidableEq (Fin (m + 1))] [DecidableEq (Fin m)] (x : ∀ i, E i) (j : Fin m)
    (w : E j.castSucc) : (fun i : Fin m ↦ Function.update x j.castSucc w i.castSucc) =
      Function.update (fun i : Fin m ↦ x i.castSucc) j w := by
  ext i; by_cases hij : i = j
  · subst hij; simp
  · simp [Function.update_of_ne hij, Function.update_of_ne (Fin.castSucc_injective m |>.ne hij)]

section MulLinearRight
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {m : ℕ} {E : Fin (m + 1) → Type*} {F : Type*}
  [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
/-- Product `x ↦ γ (x (Fin.last m)) • T (fun i ↦ x i.castSucc)` of `T` with a functional `γ`. -/
def mulLinearRight (T : ContinuousMultilinearMap 𝕜 (fun i : Fin m ↦ E i.castSucc) F)
    (γ : StrongDual 𝕜 (E (Fin.last m))) : ContinuousMultilinearMap 𝕜 E F :=
  MultilinearMap.mkContinuous
    { toFun := fun x ↦ γ (x (Fin.last m)) • T (fun i ↦ x i.castSucc)
      map_update_add' := fun x i ↦ Fin.lastCases (fun _ _ ↦ by simp [add_smul]) (fun j _ _ ↦ by
        classical
        simp only [Function.update_of_ne (Fin.castSucc_ne_last j).symm,
          castSucc_update_castSucc, T.map_update_add, smul_add]) i
      map_update_smul' := fun x i c ↦ Fin.lastCases (fun _ ↦ by simp [mul_smul]) (fun j _ ↦ by
        classical
        simp only [Function.update_of_ne (Fin.castSucc_ne_last j).symm,
          castSucc_update_castSucc, T.map_update_smul]
        exact smul_comm _ _ _) i }
    (‖γ‖ * ‖T‖) fun x ↦ by
      dsimp; rw [norm_smul]
      exact (mul_le_mul (γ.le_opNorm _) (T.le_opNorm _) (norm_nonneg _)
        (by positivity)).trans_eq (by rw [Fin.prod_univ_castSucc]; ring)

@[simp, grind =] theorem mulLinearRight_apply
    (T : ContinuousMultilinearMap 𝕜 (fun i : Fin m ↦ E i.castSucc) F)
    (γ : StrongDual 𝕜 (E (Fin.last m))) (x : ∀ i, E i) :
    T.mulLinearRight γ x = γ (x (Fin.last m)) • T (fun i ↦ x i.castSucc) := by rfl

/-- Submultiplicative norm bound `‖T.mulLinearRight γ‖ ≤ ‖γ‖ * ‖T‖`. -/
theorem norm_mulLinearRight_le (T : ContinuousMultilinearMap 𝕜 (fun i : Fin m ↦ E i.castSucc) F)
    (γ : StrongDual 𝕜 (E (Fin.last m))) : ‖T.mulLinearRight γ‖ ≤ ‖γ‖ * ‖T‖ :=
  MultilinearMap.mkContinuous_norm_le _ (by positivity) _
end MulLinearRight

private lemma update_castAdd_natAdd {m n : ℕ} {E : Fin (m + n) → Type*} [DecidableEq (Fin (m + n))]
    (x : ∀ k, E k) (i : Fin m) (w : E (Fin.castAdd n i)) :
    (fun j : Fin n ↦ Function.update x (Fin.castAdd n i) w (Fin.natAdd m j)) =
      fun j : Fin n ↦ x (Fin.natAdd m j) := funext fun j ↦ Function.update_of_ne (fun h ↦ by
    have hv := congrArg Fin.val h; simp only [Fin.val_natAdd, Fin.val_castAdd] at hv; omega) w x

private lemma update_castAdd_castAdd {m n : ℕ} {E : Fin (m + n) → Type*}
    [DecidableEq (Fin (m + n))] [DecidableEq (Fin m)] (x : ∀ k, E k) (i : Fin m)
    (w : E (Fin.castAdd n i)) :
    (fun i' ↦ Function.update x (Fin.castAdd n i) w (Fin.castAdd n i')) =
      Function.update (fun i' ↦ x (Fin.castAdd n i')) i w := by
  ext i'; by_cases h : i' = i
  · subst h; simp
  · simp [Function.update_of_ne h, Function.update_of_ne (Fin.castAdd_injective m n |>.ne h)]

private lemma update_natAdd_castAdd {m n : ℕ} {E : Fin (m + n) → Type*} [DecidableEq (Fin (m + n))]
    (x : ∀ k, E k) (j : Fin n) (w : E (Fin.natAdd m j)) :
    (fun i : Fin m ↦ Function.update x (Fin.natAdd m j) w (Fin.castAdd n i)) =
      fun i : Fin m ↦ x (Fin.castAdd n i) := funext fun i ↦ Function.update_of_ne (fun h ↦ by
    have hv := congrArg Fin.val h; simp only [Fin.val_natAdd, Fin.val_castAdd] at hv; omega) w x

private lemma update_natAdd_natAdd {m n : ℕ} {E : Fin (m + n) → Type*}
    [DecidableEq (Fin (m + n))] [DecidableEq (Fin n)] (x : ∀ k, E k) (j : Fin n)
    (w : E (Fin.natAdd m j)) :
    (fun j' ↦ Function.update x (Fin.natAdd m j) w (Fin.natAdd m j')) =
      Function.update (fun j' ↦ x (Fin.natAdd m j')) j w := by
  ext j'; by_cases h : j' = j
  · subst h; simp
  · simp [Function.update_of_ne h, Function.update_of_ne (Fin.natAdd_injective n m |>.ne h)]

section MulScalarForm
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {m n : ℕ} {E : Fin (m + n) → Type*} {F : Type*}
  [∀ k, SeminormedAddCommGroup (E k)] [∀ k, NormedSpace 𝕜 (E k)]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
/-- Product of an `m`-multilinear operator `T` with a scalar `n`-multilinear form `Q`. -/
def mulScalarForm (T : ContinuousMultilinearMap 𝕜 (fun i : Fin m ↦ E (Fin.castAdd n i)) F)
    (Q : ContinuousMultilinearMap 𝕜 (fun j : Fin n ↦ E (Fin.natAdd m j)) 𝕜) :
    ContinuousMultilinearMap 𝕜 E F :=
  MultilinearMap.mkContinuous
    { toFun := fun x ↦ Q (fun j ↦ x (Fin.natAdd m j)) • T (fun i ↦ x (Fin.castAdd n i))
      map_update_add' := fun x k ↦ Fin.addCases
        (fun _ _ _ ↦ by
          classical
          simp [update_castAdd_natAdd, update_castAdd_castAdd, T.map_update_add, smul_add])
        (fun _ _ _ ↦ by
          classical
          simp [update_natAdd_castAdd, update_natAdd_natAdd, Q.map_update_add, add_smul]) k
      map_update_smul' := fun x k c ↦ Fin.addCases
        (fun _ _ ↦ by
          classical
          simp only [update_castAdd_natAdd, update_castAdd_castAdd, T.map_update_smul]
          exact smul_comm _ _ _)
        (fun _ _ ↦ by
          classical
          simp [update_natAdd_castAdd, update_natAdd_natAdd, Q.map_update_smul, mul_smul]) k }
    (‖Q‖ * ‖T‖) fun x ↦ by
      dsimp; rw [norm_smul]
      exact (mul_le_mul (Q.le_opNorm _) (T.le_opNorm _) (norm_nonneg _)
        (by positivity)).trans_eq (by rw [Fin.prod_univ_add]; ring)

@[simp, grind =] theorem mulScalarForm_apply
    (T : ContinuousMultilinearMap 𝕜 (fun i : Fin m ↦ E (Fin.castAdd n i)) F)
    (Q : ContinuousMultilinearMap 𝕜 (fun j : Fin n ↦ E (Fin.natAdd m j)) 𝕜) (x : ∀ k, E k) :
    T.mulScalarForm Q x = Q (fun j ↦ x (Fin.natAdd m j)) • T (fun i ↦ x (Fin.castAdd n i)) := by rfl

/-- Submultiplicative norm bound `‖T.mulScalarForm Q‖ ≤ ‖Q‖ * ‖T‖`. -/
theorem norm_mulScalarForm_le
    (T : ContinuousMultilinearMap 𝕜 (fun i : Fin m ↦ E (Fin.castAdd n i)) F)
    (Q : ContinuousMultilinearMap 𝕜 (fun j : Fin n ↦ E (Fin.natAdd m j)) 𝕜) :
    ‖T.mulScalarForm Q‖ ≤ ‖Q‖ * ‖T‖ := MultilinearMap.mkContinuous_norm_le _ (by positivity) _
end MulScalarForm

private lemma block_update_eq {m n : ℕ} {k : Fin m → ℕ} {G : Fin n → Type*} {E : Fin m → Type*}
    [DecidableEq (Fin n)] [DecidableEq (Fin m)] [∀ i, DecidableEq (Fin (k i))]
    (e : Fin n ≃ Σ i : Fin m, Fin (k i)) (B : ∀ i : Fin m, (∀ j, G (e.symm ⟨i, j⟩)) → E i)
    (x : ∀ r : Fin n, G r) (i₀ : Fin m) (j₀ : Fin (k i₀)) (y : G (e.symm ⟨i₀, j₀⟩)) :
    (fun i : Fin m ↦ B i fun j ↦ Function.update x (e.symm ⟨i₀, j₀⟩) y (e.symm ⟨i, j⟩)) =
    Function.update (fun i : Fin m ↦ B i fun j ↦ x (e.symm ⟨i, j⟩)) i₀
      (B i₀ (Function.update (fun j ↦ x (e.symm ⟨i₀, j⟩)) j₀ y)) := by
  ext i; by_cases hi : i = i₀
  · subst hi; rw [Function.update_self]; congr 1; ext j
    by_cases hj : j = j₀
    · subst hj; simp
    · have hne : e.symm ⟨i, j⟩ ≠ e.symm ⟨i, j₀⟩ :=
        e.symm.injective.ne fun h ↦ hj (Sigma.mk.inj_iff.1 h |>.2 |> eq_of_heq)
      simp [Function.update_of_ne hj, Function.update_of_ne hne]
  · rw [Function.update_of_ne hi]; congr 1; ext j
    exact Function.update_of_ne (e.symm.injective.ne fun h ↦ hi (Sigma.mk.inj_iff.1 h).1) y x

section BlockComp
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {m n : ℕ} {k : Fin m → ℕ}
  {G : Fin n → Type*} {E : Fin m → Type*} {F H : Type*}
  [∀ r, SeminormedAddCommGroup (G r)] [∀ r, NormedSpace 𝕜 (G r)]
  [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [SeminormedAddCommGroup H] [NormedSpace 𝕜 H]
/-- Block multilinear composition `x ↦ t (A (fun i ↦ B i (fun j ↦ x (e.symm ⟨i, j⟩))))`. -/
def compMultilinearBlocks (e : Fin n ≃ Σ i : Fin m, Fin (k i)) (t : F →L[𝕜] H)
    (A : ContinuousMultilinearMap 𝕜 E F)
    (B : ∀ i : Fin m, ContinuousMultilinearMap 𝕜 (fun j : Fin (k i) ↦ G (e.symm ⟨i, j⟩)) (E i)) :
    ContinuousMultilinearMap 𝕜 G H :=
  MultilinearMap.mkContinuous
    { toFun := fun x ↦ t (A (fun i ↦ B i (fun j ↦ x (e.symm ⟨i, j⟩))))
      map_update_add' := fun x r y₁ y₂ ↦ by
        classical obtain ⟨⟨i₀, j₀⟩, rfl⟩ := e.symm.surjective r
        simp only [block_update_eq e (fun i ↦ B i) x i₀ j₀,
          (B i₀).map_update_add, A.map_update_add, t.map_add]
      map_update_smul' := fun x r c y ↦ by
        classical obtain ⟨⟨i₀, j₀⟩, rfl⟩ := e.symm.surjective r
        simp only [block_update_eq e (fun i ↦ B i) x i₀ j₀,
          (B i₀).map_update_smul, A.map_update_smul, t.map_smul, RingHom.id_apply] }
    (‖t‖ * ‖A‖ * ∏ i, ‖B i‖) fun x ↦ by
      refine (t.le_opNorm _).trans <|
        (mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg t)).trans ?_
      have hle : ∏ i : Fin m, ‖B i (fun j ↦ x (e.symm ⟨i, j⟩))‖ ≤
          ∏ i : Fin m, (‖B i‖ * ∏ j : Fin (k i), ‖x (e.symm ⟨i, j⟩)‖) := by
        gcongr with i; exact (B i).le_opNorm _
      have hB : ∏ i : Fin m, ‖B i (fun j ↦ x (e.symm ⟨i, j⟩))‖ ≤
          (∏ i : Fin m, ‖B i‖) * ∏ r : Fin n, ‖x r‖ := hle.trans_eq <| by
        rw [Finset.prod_mul_distrib, ← Fintype.prod_sigma (f := fun p ↦ ‖x (e.symm p)‖),
          Equiv.prod_comp e.symm fun r ↦ ‖x r‖]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hB (norm_nonneg A)) (norm_nonneg t)).trans_eq (by ring)

@[simp, grind =] theorem compMultilinearBlocks_apply (e : Fin n ≃ Σ i : Fin m, Fin (k i))
    (t : F →L[𝕜] H) (A : ContinuousMultilinearMap 𝕜 E F)
    (B : ∀ i : Fin m, ContinuousMultilinearMap 𝕜 (fun j : Fin (k i) ↦ G (e.symm ⟨i, j⟩)) (E i))
    (x : ∀ r : Fin n, G r) :
    compMultilinearBlocks e t A B x = t (A (fun i ↦ B i (fun j ↦ x (e.symm ⟨i, j⟩)))) := by rfl

/-- Submultiplicative norm bound `‖compMultilinearBlocks e t A B‖ ≤ ‖t‖ * ‖A‖ * ∏ i, ‖B i‖`. -/
theorem norm_compMultilinearBlocks_le (e : Fin n ≃ Σ i : Fin m, Fin (k i)) (t : F →L[𝕜] H)
    (A : ContinuousMultilinearMap 𝕜 E F)
    (B : ∀ i : Fin m, ContinuousMultilinearMap 𝕜 (fun j : Fin (k i) ↦ G (e.symm ⟨i, j⟩)) (E i)) :
    ‖compMultilinearBlocks e t A B‖ ≤ ‖t‖ * ‖A‖ * ∏ i, ‖B i‖ :=
  MultilinearMap.mkContinuous_norm_le _ (by positivity) _
end BlockComp
end ContinuousMultilinearMap

/-! ### Part 2: Homogeneous polynomial composition, scalar products, and partial evaluation -/

private def liftPermSucc {m : ℕ} (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) :=
  ⟨Fin.cases 0 fun i ↦ (σ i).succ, Fin.cases 0 fun i ↦ (σ.symm i).succ,
    Fin.cases rfl fun i ↦ by simp, Fin.cases rfl fun i ↦ by simp⟩

namespace PaperLib.ContinuousHomogeneousPoly

section PolyOps
variable {𝕜 E F G : Type*} {m n : ℕ} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [SeminormedAddCommGroup G]
  [NormedSpace 𝕜 G]
/-- Pre-composition `x ↦ P (u x)` of a continuous `m`-homogeneous polynomial `P` with `u`. -/
def compRightCLM (P : ContinuousHomogeneousPoly 𝕜 m E F) (u : G →L[𝕜] E) :
    ContinuousHomogeneousPoly 𝕜 m G F :=
  ⟨P ∘ u, let ⟨A, hA⟩ := P.exists_multilinear
    ⟨A.compContinuousLinearMap fun _ ↦ u, fun x ↦ hA (u x)⟩⟩

@[simp, grind =] theorem compRightCLM_apply (P : ContinuousHomogeneousPoly 𝕜 m E F)
    (u : G →L[𝕜] E) (x : G) : P.compRightCLM u x = P (u x) := by rfl

/-- Operator norm bound `‖P.compRightCLM u‖ ≤ ‖P‖ * ‖u‖ ^ m`. -/
theorem norm_compRightCLM_le (P : ContinuousHomogeneousPoly 𝕜 m E F) (u : G →L[𝕜] E) :
    ‖P.compRightCLM u‖ ≤ ‖P‖ * ‖u‖ ^ m :=
  (norm_le_iff (by positivity)).2 fun x ↦ (P.le_norm_mul_pow (u x)).trans <|
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (u.le_opNorm x) m)
      (norm_nonneg P)).trans_eq (by rw [mul_pow]; ring)

/-- Pointwise product `x ↦ Q x • P x` of `P` with a scalar `n`-homogeneous polynomial `Q`. -/
def mulScalar (P : ContinuousHomogeneousPoly 𝕜 m E F) (Q : ContinuousHomogeneousPoly 𝕜 n E 𝕜) :
    ContinuousHomogeneousPoly 𝕜 (m + n) E F :=
  ⟨fun x ↦ Q x • P x, let ⟨A, hA⟩ := P.exists_multilinear; let ⟨B, hB⟩ := Q.exists_multilinear
    ⟨A.mulScalarForm B, fun x ↦ by
      rw [ContinuousMultilinearMap.mulScalarForm_apply, ← hA x, ← hB x]; rfl⟩⟩

@[simp, grind =] theorem mulScalar_apply (P : ContinuousHomogeneousPoly 𝕜 m E F)
    (Q : ContinuousHomogeneousPoly 𝕜 n E 𝕜) (x : E) : P.mulScalar Q x = Q x • P x := by rfl

/-- Submultiplicative norm bound `‖P.mulScalar Q‖ ≤ ‖Q‖ * ‖P‖`. -/
theorem norm_mulScalar_le (P : ContinuousHomogeneousPoly 𝕜 m E F)
    (Q : ContinuousHomogeneousPoly 𝕜 n E 𝕜) : ‖P.mulScalar Q‖ ≤ ‖Q‖ * ‖P‖ :=
  (norm_le_iff (by positivity)).2 fun x ↦ by
    rw [mulScalar_apply, norm_smul]
    exact (mul_le_mul (Q.le_norm_mul_pow x) (P.le_norm_mul_pow x) (norm_nonneg _)
      (by positivity)).trans_eq (by rw [pow_add]; ring)
end PolyOps

section PolarizeOps
variable {𝕜 E F G : Type*} {m n : ℕ} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
/-- Polarization commutes with pre-composition by a continuous linear map. -/
theorem polarize_compRightCLM (P : ContinuousHomogeneousPoly 𝕜 m E F) (u : G →L[𝕜] E) :
    polarize (P.compRightCLM u) = (polarize P).compContinuousLinearMap fun _ ↦ u := by
  refine (polarize_unique (fun σ ↦ ?_) fun x ↦ by
    simp [polarize_diag]).symm
  ext x; simpa [ContinuousMultilinearMap.domDomCongr_apply] using
    DFunLike.congr_fun (polarize_domDomCongr P σ)
      (fun i ↦ u (x i))

/-- Polarizing `P.mulScalar Q` yields the symmetrization of `(polarize P).mulScalarForm`. -/
theorem polarize_mulScalar (P : ContinuousHomogeneousPoly 𝕜 m E F)
    (Q : ContinuousHomogeneousPoly 𝕜 n E 𝕜) :
    polarize (P.mulScalar Q) = ((polarize P).mulScalarForm (polarize Q)).symmetrize := by
  have heq : P.mulScalar Q = ofMultilinear ((polarize P).mulScalarForm (polarize Q)) :=
    ext fun x ↦ by simp [polarize_diag]
  rw [heq, ContinuousMultilinearMap.polarize_ofMultilinear]

/-- Polarizing `P.mulScalar (ofCLM γ)` yields `((polarize P).mulLinearRight γ).symmetrize`. -/
theorem polarize_mulScalar_ofCLM (P : ContinuousHomogeneousPoly 𝕜 m E F) (γ : StrongDual 𝕜 E) :
    polarize (P.mulScalar (ofCLM γ)) =
      ((polarize P).mulLinearRight γ).symmetrize := by
  have heq : P.mulScalar (ofCLM γ) =
      ofMultilinear ((polarize P).mulLinearRight (E := fun _ : Fin (m + 1) ↦ E) γ) :=
    ext fun x ↦ by simp [polarize_diag]
  rw [heq, ContinuousMultilinearMap.polarize_ofMultilinear]
end PolarizeOps

section PolarizeNormed
variable {𝕜 E F : Type*} {m : ℕ} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
/-- Partial evaluation `P_a(x) = polarize P (a, x, …, x)` of an `(m + 1)`-homogeneous polynomial. -/
def evalFirst (P : ContinuousHomogeneousPoly 𝕜 (m + 1) E F) (a : E) :
    ContinuousHomogeneousPoly 𝕜 m E F := ofMultilinear ((polarize P).curryLeft a)

theorem evalFirst_def (P : ContinuousHomogeneousPoly 𝕜 (m + 1) E F) (a : E) :
    P.evalFirst a = ofMultilinear ((polarize P).curryLeft a) := by rfl

@[simp, grind =] theorem evalFirst_apply (P : ContinuousHomogeneousPoly 𝕜 (m + 1) E F)
    (a x : E) : P.evalFirst a x = polarize P (Fin.cons a fun _ ↦ x) := by simp [evalFirst]

/-- Polarizing `P.evalFirst a` recovers `(polarize P).curryLeft a`. -/
theorem polarize_evalFirst (P : ContinuousHomogeneousPoly 𝕜 (m + 1) E F) (a : E) :
    polarize (P.evalFirst a) = (polarize P).curryLeft a := by
  refine (polarize_unique (fun σ ↦ ?_) fun x ↦ by simp).symm
  ext x
  have hcons : (Fin.cons (α := fun _ : Fin (m + 1) ↦ E) a fun i ↦ x (σ i)) =
      fun k ↦ Fin.cons (α := fun _ : Fin (m + 1) ↦ E) a x (liftPermSucc σ k) := by
    ext k; exact Fin.cases rfl (fun _ ↦ rfl) k
  simpa [ContinuousMultilinearMap.domDomCongr_apply, hcons] using
    DFunLike.congr_fun
      (polarize_domDomCongr P (liftPermSucc σ)) (Fin.cons a x)

/-- Norm bound `‖P.evalFirst a‖ ≤ ‖polarize P‖ * ‖a‖`. -/
theorem norm_evalFirst_le (P : ContinuousHomogeneousPoly 𝕜 (m + 1) E F) (a : E) :
    ‖P.evalFirst a‖ ≤ ‖polarize P‖ * ‖a‖ := by
  have hmid : (polarize P).curryLeft a = (polarize P).curryMid 0 a := by ext x; simp
  refine (norm_ofMultilinear_le _).trans ?_
  rw [hmid]
  exact (((polarize P).curryMid 0).le_opNorm a).trans_eq (by rw [(polarize P).norm_curryMid 0])

/-- In degree `1`, currying `polarize P` recovers `PaperLib.ContinuousHomogeneousPoly.toCLM P`. -/
theorem continuousMultilinearCurryFin1_polarize (P : ContinuousHomogeneousPoly 𝕜 1 E F) :
    continuousMultilinearCurryFin1 𝕜 E F (polarize P) = toCLM P := by
  ext x; have hsnoc : Fin.snoc (0 : Fin 0 → E) x = fun _ : Fin 1 ↦ x :=
    funext (Fin.lastCases (by simp) fun i ↦ Fin.elim0 i)
  rw [continuousMultilinearCurryFin1_apply, hsnoc, polarize_diag, toCLM_apply]
end PolarizeNormed
end PaperLib.ContinuousHomogeneousPoly

/-! ### Part 3: Operator ideals, multi-ideals, polynomial ideals, hyper-ideals, and coherence -/

namespace MultilinearIdeal
open PaperLib TauCeti

/-- Family assigning to Banach spaces `E, F` over `𝕜` a submodule of `E →L[𝕜] F`. -/
abbrev OperatorSubmoduleFamily (𝕜 : Type u) [RCLike 𝕜] :=
  ∀ (E F : Type v) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F], Submodule 𝕜 (E →L[𝕜] F)

/-- Family assigning to Banach spaces `E : Fin m → Type v` and `F` a multilinear submodule. -/
abbrev MultiSubmoduleFamily (𝕜 : Type u) [RCLike 𝕜] (m : ℕ) :=
  ∀ (E : Fin m → Type v) (F : Type v) [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    [∀ i, CompleteSpace (E i)] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F],
    Submodule 𝕜 (ContinuousMultilinearMap 𝕜 E F)

/-- Family assigning to Banach spaces `E, F` a submodule of `m`-homogeneous polynomials. -/
abbrev PolySubmoduleFamily (𝕜 : Type u) [RCLike 𝕜] (m : ℕ) :=
  ∀ (E F : Type v) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F],
    Submodule 𝕜 (ContinuousHomogeneousPoly 𝕜 m E F)

/-- Closed Banach operator ideal (Pietsch) under the uniform operator norm. -/
structure IsBanachOperatorIdeal (𝕜 : Type u) [RCLike 𝕜]
    (I : OperatorSubmoduleFamily.{u, v} 𝕜) : Prop where
  /-- Every component `I E F` is closed in the operator norm topology. -/
  isClosed : ∀ (E F : Type v) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F], IsClosed (I E F : Set (E →L[𝕜] F))
  /-- Every rank-one operator `φ.smulRight y` belongs to `I E F`. -/
  smulRight_mem : ∀ {E F : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (φ : StrongDual 𝕜 E) (y : F), φ.smulRight y ∈ I E F
  /-- Two-sided ideal stability `t ∘ T ∘ u ∈ I G H` for `T ∈ I E F`. -/
  comp_mem : ∀ {E F G H : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace 𝕜 H] [CompleteSpace H]
    {T : E →L[𝕜] F} (u : G →L[𝕜] E) (t : F →L[𝕜] H), T ∈ I E F → t.comp (T.comp u) ∈ I G H

/-- A Banach operator ideal over `𝕜` contains the identity `id : 𝕜 →L[𝕜] 𝕜`. -/
theorem IsBanachOperatorIdeal.id_mem {𝕜 : Type u} [RCLike 𝕜]
    {I : OperatorSubmoduleFamily.{u, u} 𝕜} (hI : IsBanachOperatorIdeal 𝕜 I) :
    ContinuousLinearMap.id 𝕜 𝕜 ∈ I 𝕜 𝕜 := by
  have hid : ContinuousLinearMap.id 𝕜 𝕜 = (ContinuousLinearMap.id 𝕜 𝕜).smulRight (1 : 𝕜) := by
    ext; simp
  exact hid ▸ hI.smulRight_mem _ _

/-- Closed ideal of continuous `m`-multilinear operators (Pietsch 1983, Floret and García 2003). -/
structure IsBanachMultiIdeal (𝕜 : Type u) [RCLike 𝕜] (m : ℕ)
    (M : MultiSubmoduleFamily.{u, v} 𝕜 m) : Prop where
  /-- Every component `M E F` is closed in the operator norm topology. -/
  isClosed : ∀ (E : Fin m → Type v) (F : Type v) [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace 𝕜 (E i)] [∀ i, CompleteSpace (E i)] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [CompleteSpace F], IsClosed (M E F : Set (ContinuousMultilinearMap 𝕜 E F))
  /-- Every finite-type `m`-multilinear operator belongs to `M E F`. -/
  finiteType_le : ∀ (E : Fin m → Type v) (F : Type v) [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace 𝕜 (E i)] [∀ i, CompleteSpace (E i)] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [CompleteSpace F], ContinuousMultilinearMap.finiteTypeSubmodule 𝕜 E F ≤ M E F
  /-- Multi-ideal stability `t ∘ T ∘ (u_1, …, u_m) ∈ M G H` for `T ∈ M E F`. -/
  comp_mem : ∀ {E G : Fin m → Type v} {F H : Type v} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace 𝕜 (E i)] [∀ i, CompleteSpace (E i)] [∀ i, NormedAddCommGroup (G i)]
    [∀ i, NormedSpace 𝕜 (G i)] [∀ i, CompleteSpace (G i)] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [CompleteSpace F] [NormedAddCommGroup H] [NormedSpace 𝕜 H] [CompleteSpace H]
    {T : ContinuousMultilinearMap 𝕜 E F} (u : ∀ i, G i →L[𝕜] E i) (t : F →L[𝕜] H),
    T ∈ M E F → t.compContinuousMultilinearMap (T.compContinuousLinearMap u) ∈ M G H

/-- Every elementary tensor `ofFunctionals φ y` belongs to a Banach `m`-multi-ideal. -/
theorem IsBanachMultiIdeal.ofFunctionals_mem {𝕜 : Type u} [RCLike 𝕜] {m : ℕ}
    {M : MultiSubmoduleFamily.{u, v} 𝕜 m} (hM : IsBanachMultiIdeal 𝕜 m M)
    {E : Fin m → Type v} {F : Type v} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    [∀ i, CompleteSpace (E i)] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (φ : ∀ i, StrongDual 𝕜 (E i)) (y : F) : ContinuousMultilinearMap.ofFunctionals φ y ∈ M E F :=
  hM.finiteType_le E F (ContinuousMultilinearMap.ofFunctionals_mem_finiteTypeSubmodule φ y)

/-- Every Banach `m`-multi-ideal contains `mkPiAlgebra 𝕜 (Fin m) 𝕜`. -/
theorem IsBanachMultiIdeal.mkPiAlgebra_mem {𝕜 : Type u} [RCLike 𝕜] {m : ℕ}
    {M : MultiSubmoduleFamily.{u, u} 𝕜 m} (hM : IsBanachMultiIdeal 𝕜 m M) :
    ContinuousMultilinearMap.mkPiAlgebra 𝕜 (Fin m) 𝕜 ∈ M (fun _ ↦ 𝕜) 𝕜 :=
  hM.finiteType_le _ _ (ContinuousMultilinearMap.mkPiAlgebra_mem_finiteTypeSubmodule m)

/-- A multi-ideal `M` is *symmetric* if `T ∈ M (fun _ ↦ E) F → T.symmetrize ∈ M (fun _ ↦ E) F`. -/
def IsSymmetricMultiIdeal (𝕜 : Type u) [RCLike 𝕜] (m : ℕ)
    (M : MultiSubmoduleFamily.{u, v} 𝕜 m) : Prop :=
  ∀ (E F : Type v) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    {T : ContinuousMultilinearMap 𝕜 (fun _ : Fin m ↦ E) F},
    T ∈ M (fun _ ↦ E) F → T.symmetrize ∈ M (fun _ ↦ E) F

theorem isSymmetricMultiIdeal_def (𝕜 : Type u) [RCLike 𝕜] (m : ℕ)
    (M : MultiSubmoduleFamily.{u, v} 𝕜 m) : IsSymmetricMultiIdeal 𝕜 m M ↔
      ∀ (E F : Type v) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
        [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
        {T : ContinuousMultilinearMap 𝕜 (fun _ : Fin m ↦ E) F},
        T ∈ M (fun _ ↦ E) F → T.symmetrize ∈ M (fun _ ↦ E) F := by rfl

/-- A multi-ideal `M` is *strongly symmetric* if it is invariant under `T.domDomCongr σ`. -/
def IsStronglySymmetricMultiIdeal (𝕜 : Type u) [RCLike 𝕜] (m : ℕ)
    (M : MultiSubmoduleFamily.{u, v} 𝕜 m) : Prop :=
  ∀ (E F : Type v) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    {T : ContinuousMultilinearMap 𝕜 (fun _ : Fin m ↦ E) F} (σ : Equiv.Perm (Fin m)),
    T ∈ M (fun _ ↦ E) F → T.domDomCongr σ ∈ M (fun _ ↦ E) F

theorem isStronglySymmetricMultiIdeal_def (𝕜 : Type u) [RCLike 𝕜] (m : ℕ)
    (M : MultiSubmoduleFamily.{u, v} 𝕜 m) : IsStronglySymmetricMultiIdeal 𝕜 m M ↔
      ∀ (E F : Type v) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
        [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
        {T : ContinuousMultilinearMap 𝕜 (fun _ : Fin m ↦ E) F} (σ : Equiv.Perm (Fin m)),
        T ∈ M (fun _ ↦ E) F → T.domDomCongr σ ∈ M (fun _ ↦ E) F := by rfl

/-- Every strongly symmetric multi-ideal is symmetric. -/
theorem IsStronglySymmetricMultiIdeal.isSymmetricMultiIdeal {𝕜 : Type u} [RCLike 𝕜] {m : ℕ}
    {M : MultiSubmoduleFamily.{u, v} 𝕜 m} (h : IsStronglySymmetricMultiIdeal 𝕜 m M) :
    IsSymmetricMultiIdeal 𝕜 m M := fun E F _ _ _ _ _ _ _ hT ↦
  (M (fun _ ↦ E) F).smul_mem _ <| Submodule.sum_mem _ fun σ _ ↦ h E F σ hT

/-- Closed ideal of continuous `m`-homogeneous polynomials (Floret and García 2003). -/
structure IsBanachPolyIdeal (𝕜 : Type u) [RCLike 𝕜] (m : ℕ)
    (Q : PolySubmoduleFamily.{u, v} 𝕜 m) : Prop where
  /-- Every component `Q E F` is closed in the polynomial norm topology. -/
  isClosed : ∀ (E F : Type v) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F],
    IsClosed (Q E F : Set (ContinuousHomogeneousPoly 𝕜 m E F))
  /-- Every rank-one monomial `ofFunctional m φ y` belongs to `Q E F`. -/
  ofFunctional_mem : ∀ {E F : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (φ : StrongDual 𝕜 E) (y : F), ContinuousHomogeneousPoly.ofFunctional m φ y ∈ Q E F
  /-- Polynomial ideal stability `t ∘ P ∘ u ∈ Q G H` for `P ∈ Q E F`. -/
  comp_mem : ∀ {E F G H : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace 𝕜 H] [CompleteSpace H]
    {P : ContinuousHomogeneousPoly 𝕜 m E F} (u : G →L[𝕜] E) (t : F →L[𝕜] H),
    P ∈ Q E F → PaperLib.ContinuousHomogeneousPoly.compCLM t (P.compRightCLM u) ∈ Q G H

/-- A Banach `m`-polynomial ideal contains the linear span of all rank-one monomials. -/
theorem IsBanachPolyIdeal.span_ofFunctional_le {𝕜 : Type u} [RCLike 𝕜] {m : ℕ}
    {Q : PolySubmoduleFamily.{u, v} 𝕜 m} (hQ : IsBanachPolyIdeal 𝕜 m Q) (E F : Type v)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] :
    Submodule.span 𝕜 {P | ∃ (φ : StrongDual 𝕜 E) (y : F),
      P = ContinuousHomogeneousPoly.ofFunctional m φ y} ≤ Q E F :=
  Submodule.span_le.2 fun _ ⟨φ, y, hP⟩ ↦ hP ▸ hQ.ofFunctional_mem φ y

private lemma continuous_polarize {𝕜 E F : Type*} {m : ℕ} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] :
    Continuous (ContinuousHomogeneousPoly.polarize :
      ContinuousHomogeneousPoly 𝕜 m E F → ContinuousMultilinearMap 𝕜 (fun _ : Fin m ↦ E) F) := by
  let L : ContinuousHomogeneousPoly 𝕜 m E F →ₗ[𝕜]
      ContinuousMultilinearMap 𝕜 (fun _ : Fin m ↦ E) F :=
    { toFun := ContinuousHomogeneousPoly.polarize
      map_add' := PaperLib.ContinuousHomogeneousPoly.polarize_add
      map_smul' := fun c P ↦ by
        rw [RingHom.id_apply]; exact PaperLib.ContinuousHomogeneousPoly.polarize_smul c P }
  exact (L.mkContinuous ((m : ℝ) ^ m / (m.factorial : ℝ))
    ContinuousHomogeneousPoly.norm_polarize_le).continuous

/-- **Floret–García Polarization Transfer Theorem** (Floret and García 2003): if `M` is a Banach
`m`-multi-ideal and `P ∈ Q E F ↔ P.polarize ∈ M (fun _ ↦ E) F`, then `Q` is a Banach
`m`-polynomial ideal. -/
theorem isBanachPolyIdeal_of_polarize {𝕜 : Type u} [RCLike 𝕜] {m : ℕ}
    {M : MultiSubmoduleFamily.{u, v} 𝕜 m} {Q : PolySubmoduleFamily.{u, v} 𝕜 m}
    (hM : IsBanachMultiIdeal 𝕜 m M)
    (hQ : ∀ (E F : Type v) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
      [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
      (P : ContinuousHomogeneousPoly 𝕜 m E F), P ∈ Q E F ↔ P.polarize ∈ M (fun _ ↦ E) F) :
    IsBanachPolyIdeal 𝕜 m Q where
  isClosed E F _ _ _ _ _ _ := by
    have hset : (Q E F : Set (ContinuousHomogeneousPoly 𝕜 m E F)) =
        ContinuousHomogeneousPoly.polarize ⁻¹' (M (fun _ ↦ E) F : Set _) := Set.ext (hQ E F)
    exact hset ▸ (hM.isClosed (fun _ ↦ E) F).preimage continuous_polarize
  ofFunctional_mem φ y := by
    rw [hQ]
    have hof : ContinuousHomogeneousPoly.ofFunctional m φ y =
        ContinuousHomogeneousPoly.ofMultilinear
          (ContinuousMultilinearMap.ofFunctionals (fun _ : Fin m ↦ φ) y) :=
      ContinuousHomogeneousPoly.ext fun x ↦ by simp [Finset.prod_const]
    have hsym (σ : Equiv.Perm (Fin m)) :
        (ContinuousMultilinearMap.ofFunctionals (fun _ : Fin m ↦ φ) y).domDomCongr σ =
          ContinuousMultilinearMap.ofFunctionals (fun _ : Fin m ↦ φ) y := by
      ext x; simp only [ContinuousMultilinearMap.domDomCongr_apply,
        ContinuousMultilinearMap.ofFunctionals_apply]
      rw [Equiv.prod_comp σ fun i : Fin m ↦ φ (x i)]
    rw [hof, ContinuousMultilinearMap.polarize_ofMultilinear,
      ContinuousMultilinearMap.symmetrize_eq_self hsym]
    exact hM.ofFunctionals_mem _ _
  comp_mem u t hP := by
    rw [hQ] at hP ⊢
    rw [PaperLib.ContinuousHomogeneousPoly.polarize_compCLM,
      ContinuousHomogeneousPoly.polarize_compRightCLM]
    exact hM.comp_mem (fun _ ↦ u) t hP

/-- Closed hyper-ideal of multilinear operators (Botelho and Torres 2015). -/
structure IsHyperIdeal (𝕜 : Type u) [RCLike 𝕜]
    (M : ∀ m : ℕ, MultiSubmoduleFamily.{u, v} 𝕜 m) : Prop where
  /-- Every component `M m E F` (`1 ≤ m`) is closed in the operator norm topology. -/
  isClosed : ∀ {m : ℕ} (_hm : 1 ≤ m) (E : Fin m → Type v) (F : Type v)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] [∀ i, CompleteSpace (E i)]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F],
    IsClosed (M m E F : Set (ContinuousMultilinearMap 𝕜 E F))
  /-- Every component `M m E F` (`1 ≤ m`) contains all finite-type `m`-multilinear operators. -/
  finiteType_le : ∀ {m : ℕ} (_hm : 1 ≤ m) (E : Fin m → Type v) (F : Type v)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] [∀ i, CompleteSpace (E i)]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F],
    ContinuousMultilinearMap.finiteTypeSubmodule 𝕜 E F ≤ M m E F
  /-- Hyper-ideal stability under block multilinear compositions `compMultilinearBlocks`. -/
  compBlocks_mem : ∀ {m n : ℕ} (_hm : 1 ≤ m) (_hn : 1 ≤ n) {k : Fin m → ℕ} (_hk : ∀ i, 1 ≤ k i)
    (e : Fin n ≃ Σ i : Fin m, Fin (k i)) {G : Fin n → Type v} {E : Fin m → Type v} {F H : Type v}
    [∀ r, NormedAddCommGroup (G r)] [∀ r, NormedSpace 𝕜 (G r)] [∀ r, CompleteSpace (G r)]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] [∀ i, CompleteSpace (E i)]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] [NormedAddCommGroup H]
    [NormedSpace 𝕜 H] [CompleteSpace H] (t : F →L[𝕜] H) {A : ContinuousMultilinearMap 𝕜 E F}
    (B : ∀ i : Fin m, ContinuousMultilinearMap 𝕜 (fun j : Fin (k i) ↦ G (e.symm ⟨i, j⟩)) (E i)),
    A ∈ M m E F → ContinuousMultilinearMap.compMultilinearBlocks e t A B ∈ M n G H

/-- Every hyper-ideal restricts to a Banach `m`-multi-ideal in every positive degree `1 ≤ m`. -/
theorem IsHyperIdeal.isBanachMultiIdeal {𝕜 : Type u} [RCLike 𝕜]
    {M : ∀ m : ℕ, MultiSubmoduleFamily.{u, v} 𝕜 m} (hM : IsHyperIdeal 𝕜 M) {m : ℕ} (hm : 1 ≤ m) :
    IsBanachMultiIdeal 𝕜 m (M m) where
  isClosed := hM.isClosed hm
  finiteType_le := hM.finiteType_le hm
  comp_mem {E G F H} _ _ _ _ _ _ _ _ _ _ _ _ {T} u t hT := by
    let e : Fin m ≃ Σ _ : Fin m, Fin 1 := ⟨fun i ↦ ⟨i, 0⟩, Sigma.fst, fun _ ↦ rfl,
      fun ⟨_, j⟩ ↦ Sigma.ext rfl (heq_of_eq (Subsingleton.elim 0 j))⟩
    let B (i : Fin m) : ContinuousMultilinearMap 𝕜 (fun _ : Fin 1 ↦ G i) (E i) :=
      (continuousMultilinearCurryFin1 𝕜 (G i) (E i)).symm (u i)
    have heq : t.compContinuousMultilinearMap (T.compContinuousLinearMap u) =
        ContinuousMultilinearMap.compMultilinearBlocks e t T B := by ext x; simp [B, e]
    exact heq ▸ hM.compBlocks_mem hm hm (fun _ ↦ le_rfl) e t B hT

/-- Post-composing any continuous `n`-multilinear map (`1 ≤ n`) with `u` whose `1`-multilinear
avatar lies in `M 1` produces a member of `M n`. -/
theorem IsHyperIdeal.comp_deg_one {𝕜 : Type u} [RCLike 𝕜]
    {M : ∀ m : ℕ, MultiSubmoduleFamily.{u, v} 𝕜 m} (hM : IsHyperIdeal 𝕜 M) {n : ℕ} (hn : 1 ≤ n)
    {G : Fin n → Type v} {E F : Type v} [∀ r, NormedAddCommGroup (G r)]
    [∀ r, NormedSpace 𝕜 (G r)] [∀ r, CompleteSpace (G r)] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] {u : E →L[𝕜] F}
    (hu : (continuousMultilinearCurryFin1 𝕜 E F).symm u ∈ M 1 (fun _ : Fin 1 ↦ E) F)
    (B : ContinuousMultilinearMap 𝕜 G E) : u.compContinuousMultilinearMap B ∈ M n G F := by
  let e : Fin n ≃ Σ _ : Fin 1, Fin n := ⟨fun r ↦ ⟨0, r⟩, Sigma.snd, fun _ ↦ rfl,
    fun ⟨i, _⟩ ↦ Sigma.ext (Subsingleton.elim 0 i) (heq_of_eq rfl)⟩
  have heq : u.compContinuousMultilinearMap B =
      ContinuousMultilinearMap.compMultilinearBlocks e (ContinuousLinearMap.id 𝕜 F)
        ((continuousMultilinearCurryFin1 𝕜 E F).symm u) (fun _ : Fin 1 ↦ B) := by ext x; simp [e]
  exact heq ▸ hM.compBlocks_mem le_rfl hn (fun _ ↦ hn) e (ContinuousLinearMap.id 𝕜 F)
    (fun _ ↦ B) hu

/-- Coherent and `I`-compatible pair `(M, Q)` (Pellegrino and Ribeiro 2014). -/
structure IsCoherentCompatible (𝕜 : Type u) [RCLike 𝕜]
    (I : OperatorSubmoduleFamily.{u, v} 𝕜) (M : ∀ m : ℕ, MultiSubmoduleFamily.{u, v} 𝕜 m)
    (Q : ∀ m : ℕ, PolySubmoduleFamily.{u, v} 𝕜 m) : Prop where
  /-- The base linear ideal `I` is a Banach operator ideal. -/
  operatorIdeal : IsBanachOperatorIdeal 𝕜 I
  /-- Each `M n` (`1 ≤ n`) is a Banach `n`-multi-ideal. -/
  multiIdeal : ∀ {n : ℕ}, 1 ≤ n → IsBanachMultiIdeal 𝕜 n (M n)
  /-- Each `M n` (`1 ≤ n`) is symmetric. -/
  symmetricMulti : ∀ {n : ℕ}, 1 ≤ n → IsSymmetricMultiIdeal 𝕜 n (M n)
  /-- Each `Q n` (`1 ≤ n`) is a Banach `n`-polynomial ideal. -/
  polyIdeal : ∀ {n : ℕ}, 1 ≤ n → IsBanachPolyIdeal 𝕜 n (Q n)
  /-- Degree-`1` multilinear compatibility with `I`. -/
  degOne_multi : ∀ (E F : Type v) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (T : ContinuousMultilinearMap 𝕜 (fun _ : Fin 1 ↦ E) F),
    T ∈ M 1 (fun _ ↦ E) F ↔ continuousMultilinearCurryFin1 𝕜 E F T ∈ I E F
  /-- Degree-`1` polynomial compatibility with `I`. -/
  degOne_poly : ∀ (E F : Type v) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (P : ContinuousHomogeneousPoly 𝕜 1 E F),
    P ∈ Q 1 E F ↔ PaperLib.ContinuousHomogeneousPoly.toCLM P ∈ I E F
  /-- Condition `(CH1)`: partial evaluation in any coordinate maps `M (n + 1)` into `M n`. -/
  curryMid_mem : ∀ {n : ℕ} (_hn : 1 ≤ n) {E : Fin (n + 1) → Type v} {F : Type v}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] [∀ i, CompleteSpace (E i)]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] (p : Fin (n + 1)) (a : E p)
    {T : ContinuousMultilinearMap 𝕜 E F},
    T ∈ M (n + 1) E F → T.curryMid p a ∈ M n (fun i ↦ E (p.succAbove i)) F
  /-- Condition `(CP1)`: partial evaluation `P.evalFirst a` maps `Q (n + 1)` into `Q n`. -/
  evalFirst_mem : ∀ {n : ℕ} (_hn : 1 ≤ n) {E F : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] (a : E)
    {P : ContinuousHomogeneousPoly 𝕜 (n + 1) E F}, P ∈ Q (n + 1) E F → P.evalFirst a ∈ Q n E F
  /-- Condition `(CH2)`: multiplying by a linear functional maps `M n` into `M (n + 1)`. -/
  mulLinearRight_mem : ∀ {n : ℕ} (_hn : 1 ≤ n) {E : Fin (n + 1) → Type v} {F : Type v}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] [∀ i, CompleteSpace (E i)]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    {T : ContinuousMultilinearMap 𝕜 (fun i : Fin n ↦ E i.castSucc) F}
    (γ : StrongDual 𝕜 (E (Fin.last n))),
    T ∈ M n (fun i : Fin n ↦ E i.castSucc) F → T.mulLinearRight γ ∈ M (n + 1) E F
  /-- Condition `(CP2)`: multiplying by `ofCLM γ` maps `Q n` into `Q (n + 1)`. -/
  mulScalar_ofCLM_mem : ∀ {n : ℕ} (_hn : 1 ≤ n) {E F : Type v} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    {P : ContinuousHomogeneousPoly 𝕜 n E F} (γ : StrongDual 𝕜 E),
    P ∈ Q n E F → P.mulScalar (PaperLib.ContinuousHomogeneousPoly.ofCLM γ) ∈ Q (n + 1) E F
  /-- Polarization characterization `P ∈ Q n E F ↔ P.polarize ∈ M n (fun _ ↦ E) F`. -/
  polarize_iff : ∀ {n : ℕ} (_hn : 1 ≤ n) (E F : Type v) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (P : ContinuousHomogeneousPoly 𝕜 n E F), P ∈ Q n E F ↔ P.polarize ∈ M n (fun _ ↦ E) F
  /-- Condition `(CH5)`: taking the diagonal polynomial maps `M n` into `Q n`. -/
  ofMultilinear_mem : ∀ {n : ℕ} (_hn : 1 ≤ n) {E F : Type v} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    {T : ContinuousMultilinearMap 𝕜 (fun _ : Fin n ↦ E) F},
    T ∈ M n (fun _ ↦ E) F → ContinuousHomogeneousPoly.ofMultilinear T ∈ Q n E F

/-- **Pellegrino–Ribeiro / Ribeiro–Santos–Torres Sufficiency Theorem**: multilinear conditions
`(CH1)`, `(CH2)`, symmetry, degree-`1` compatibility, and polarization define a coherent and
`I`-compatible pair `(M, Q)`. -/
theorem isCoherentCompatible_of_polarize {𝕜 : Type u} [RCLike 𝕜]
    {I : OperatorSubmoduleFamily.{u, v} 𝕜} {M : ∀ m : ℕ, MultiSubmoduleFamily.{u, v} 𝕜 m}
    {Q : ∀ m : ℕ, PolySubmoduleFamily.{u, v} 𝕜 m} (hI : IsBanachOperatorIdeal 𝕜 I)
    (hM : ∀ {n : ℕ}, 1 ≤ n → IsBanachMultiIdeal 𝕜 n (M n))
    (hsym : ∀ {n : ℕ}, 1 ≤ n → IsSymmetricMultiIdeal 𝕜 n (M n))
    (hdeg1 : ∀ (E F : Type v) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
      [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
      (T : ContinuousMultilinearMap 𝕜 (fun _ : Fin 1 ↦ E) F),
      T ∈ M 1 (fun _ ↦ E) F ↔ continuousMultilinearCurryFin1 𝕜 E F T ∈ I E F)
    (hpol : ∀ {n : ℕ} (_hn : 1 ≤ n) (E F : Type v) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
      [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
      (P : ContinuousHomogeneousPoly 𝕜 n E F), P ∈ Q n E F ↔ P.polarize ∈ M n (fun _ ↦ E) F)
    (hCH1 : ∀ {n : ℕ} (_hn : 1 ≤ n) {E : Fin (n + 1) → Type v} {F : Type v}
      [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] [∀ i, CompleteSpace (E i)]
      [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] (p : Fin (n + 1)) (a : E p)
      {T : ContinuousMultilinearMap 𝕜 E F},
      T ∈ M (n + 1) E F → T.curryMid p a ∈ M n (fun i ↦ E (p.succAbove i)) F)
    (hCH2 : ∀ {n : ℕ} (_hn : 1 ≤ n) {E : Fin (n + 1) → Type v} {F : Type v}
      [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] [∀ i, CompleteSpace (E i)]
      [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
      {T : ContinuousMultilinearMap 𝕜 (fun i : Fin n ↦ E i.castSucc) F}
      (γ : StrongDual 𝕜 (E (Fin.last n))),
      T ∈ M n (fun i : Fin n ↦ E i.castSucc) F → T.mulLinearRight γ ∈ M (n + 1) E F) :
    IsCoherentCompatible 𝕜 I M Q where
  operatorIdeal := hI; multiIdeal := hM; symmetricMulti := hsym
  polyIdeal hn := isBanachPolyIdeal_of_polarize (hM hn) (hpol hn)
  degOne_multi := hdeg1
  degOne_poly E F _ _ _ _ _ _ P := by
    rw [hpol le_rfl E F P, hdeg1 E F P.polarize,
      ContinuousHomogeneousPoly.continuousMultilinearCurryFin1_polarize]
  curryMid_mem := hCH1
  evalFirst_mem {n} hn {E F} _ _ _ _ _ _ a {P} hP := by
    rw [hpol (Nat.le_add_right_of_le hn) E F P] at hP
    rw [hpol hn E F (P.evalFirst a), ContinuousHomogeneousPoly.polarize_evalFirst]
    have hmid : P.polarize.curryLeft a = P.polarize.curryMid 0 a := by ext x; simp
    exact hmid ▸ hCH1 hn 0 a hP
  mulLinearRight_mem := hCH2
  mulScalar_ofCLM_mem {n} hn {E F} _ _ _ _ _ _ {P} γ hP := by
    rw [hpol hn E F P] at hP
    rw [hpol (Nat.le_add_right_of_le hn) E F _,
      ContinuousHomogeneousPoly.polarize_mulScalar_ofCLM]
    exact hsym (Nat.le_add_right_of_le hn) E F (hCH2 hn (E := fun _ : Fin (n + 1) ↦ E) γ hP)
  polarize_iff := hpol
  ofMultilinear_mem {n} hn {E F} _ _ _ _ _ _ {T} hT := by
    rw [hpol hn E F _, ContinuousMultilinearMap.polarize_ofMultilinear]; exact hsym hn E F hT

/-- Strong coherence and `I`-compatibility (Ribeiro, Santos, and Torres 2022). -/
structure IsStronglyCoherent (𝕜 : Type u) [RCLike 𝕜]
    (I : OperatorSubmoduleFamily.{u, v} 𝕜) (M : ∀ m : ℕ, MultiSubmoduleFamily.{u, v} 𝕜 m)
    (Q : ∀ m : ℕ, PolySubmoduleFamily.{u, v} 𝕜 m) : Prop where
  /-- Underlying coherence and `I`-compatibility. -/
  toIsCoherentCompatible : IsCoherentCompatible 𝕜 I M Q
  /-- Stability of `M` under multiplication by continuous scalar `k`-multilinear forms. -/
  mulScalarForm_mem : ∀ {m k : ℕ} (_hm : 1 ≤ m) (_hk : 1 ≤ k) {E : Fin (m + k) → Type v}
    {F : Type v} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    [∀ i, CompleteSpace (E i)] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    {T : ContinuousMultilinearMap 𝕜 (fun i : Fin m ↦ E (Fin.castAdd k i)) F}
    (R : ContinuousMultilinearMap 𝕜 (fun j : Fin k ↦ E (Fin.natAdd m j)) 𝕜),
    T ∈ M m (fun i ↦ E (Fin.castAdd k i)) F → T.mulScalarForm R ∈ M (m + k) E F
  /-- Stability of `Q` under multiplication by continuous scalar `k`-homogeneous polynomials. -/
  mulScalar_mem : ∀ {m k : ℕ} (_hm : 1 ≤ m) (_hk : 1 ≤ k) {E F : Type v} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    {P : ContinuousHomogeneousPoly 𝕜 m E F} (R : ContinuousHomogeneousPoly 𝕜 k E 𝕜),
    P ∈ Q m E F → P.mulScalar R ∈ Q (m + k) E F

/-- Polarization transfer for strong coherence. -/
theorem isStronglyCoherent_of_polarize {𝕜 : Type u} [RCLike 𝕜]
    {I : OperatorSubmoduleFamily.{u, v} 𝕜} {M : ∀ m : ℕ, MultiSubmoduleFamily.{u, v} 𝕜 m}
    {Q : ∀ m : ℕ, PolySubmoduleFamily.{u, v} 𝕜 m} (hcoh : IsCoherentCompatible 𝕜 I M Q)
    (hmul : ∀ {m k : ℕ} (_hm : 1 ≤ m) (_hk : 1 ≤ k) {E : Fin (m + k) → Type v} {F : Type v}
      [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] [∀ i, CompleteSpace (E i)]
      [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
      {T : ContinuousMultilinearMap 𝕜 (fun i : Fin m ↦ E (Fin.castAdd k i)) F}
      (R : ContinuousMultilinearMap 𝕜 (fun j : Fin k ↦ E (Fin.natAdd m j)) 𝕜),
      T ∈ M m (fun i ↦ E (Fin.castAdd k i)) F → T.mulScalarForm R ∈ M (m + k) E F) :
    IsStronglyCoherent 𝕜 I M Q where
  toIsCoherentCompatible := hcoh; mulScalarForm_mem := hmul
  mulScalar_mem {m k} hm hk {E F} _ _ _ _ _ _ {P} R hP := by
    have hmk : 1 ≤ m + k := Nat.le_add_right_of_le hm
    rw [hcoh.polarize_iff hm E F P] at hP
    rw [hcoh.polarize_iff hmk E F _, ContinuousHomogeneousPoly.polarize_mulScalar]
    exact hcoh.symmetricMulti hmk E F (hmul hm hk (E := fun _ : Fin (m + k) ↦ E) R.polarize hP)

/-! ### Part 4: Concrete Banach operator ideals, hyper-ideal, and strong-coherence benchmarks -/

/-- The full family `⊤` of all continuous linear operators between Banach spaces. -/
def topOperatorFamily (𝕜 : Type u) [RCLike 𝕜] : OperatorSubmoduleFamily.{u, v} 𝕜 :=
  fun _ _ _ _ _ _ _ _ ↦ ⊤

@[simp] theorem topOperatorFamily_apply (𝕜 : Type u) [RCLike 𝕜] (E F : Type v)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] :
    topOperatorFamily 𝕜 E F = ⊤ := by rfl

/-- The full family `⊤` of all continuous `m`-multilinear operators between Banach spaces. -/
def topMultiFamily (𝕜 : Type u) [RCLike 𝕜] (m : ℕ) : MultiSubmoduleFamily.{u, v} 𝕜 m :=
  fun _ _ _ _ _ _ _ _ ↦ ⊤

@[simp] theorem topMultiFamily_apply (𝕜 : Type u) [RCLike 𝕜] (m : ℕ)
    (E : Fin m → Type v) (F : Type v) [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    [∀ i, CompleteSpace (E i)] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] :
    topMultiFamily 𝕜 m E F = ⊤ := by rfl

/-- The full family `⊤` of all continuous `m`-homogeneous polynomials between Banach spaces. -/
def topPolyFamily (𝕜 : Type u) [RCLike 𝕜] (m : ℕ) : PolySubmoduleFamily.{u, v} 𝕜 m :=
  fun _ _ _ _ _ _ _ _ ↦ ⊤

@[simp] theorem topPolyFamily_apply (𝕜 : Type u) [RCLike 𝕜] (m : ℕ) (E F : Type v)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] :
    topPolyFamily 𝕜 m E F = ⊤ := by rfl

/-- The sequence of all continuous multilinear operators forms a Banach hyper-ideal. -/
theorem isHyperIdeal_top (𝕜 : Type u) [RCLike 𝕜] :
    IsHyperIdeal 𝕜 (fun m ↦ topMultiFamily.{u, v} 𝕜 m) :=
  ⟨fun _ _ _ _ _ _ _ _ _ ↦ isClosed_univ, fun _ _ _ _ _ _ _ _ _ ↦ le_top,
    by intros; exact Submodule.mem_top⟩

/-- The full operator, multilinear, and polynomial families `(⊤, ⊤, ⊤)` are strongly coherent. -/
theorem isStronglyCoherent_top (𝕜 : Type u) [RCLike 𝕜] :
    IsStronglyCoherent 𝕜 (topOperatorFamily.{u, v} 𝕜)
      (fun m ↦ topMultiFamily.{u, v} 𝕜 m) (fun m ↦ topPolyFamily.{u, v} 𝕜 m) :=
  isStronglyCoherent_of_polarize
    (isCoherentCompatible_of_polarize
      ⟨fun _ _ _ _ _ _ _ _ ↦ isClosed_univ, by intros; exact Submodule.mem_top,
        by intros; exact Submodule.mem_top⟩
      (fun hm ↦ (isHyperIdeal_top 𝕜).isBanachMultiIdeal hm)
      (by intro _ _ _ _ _ _ _ _ _ _ _ _; exact Submodule.mem_top)
      (fun _ _ _ _ _ _ _ _ _ ↦ by simp)
      (fun _ _ _ _ _ _ _ _ _ _ ↦ by simp)
      (by intros; exact Submodule.mem_top) (by intros; exact Submodule.mem_top))
    (by intros; exact Submodule.mem_top)

/-- The family of compact linear operators between Banach spaces over `𝕜`. -/
def compactOperatorFamily (𝕜 : Type u) [RCLike 𝕜] : OperatorSubmoduleFamily.{u, v} 𝕜 :=
  fun E F _ _ _ _ _ _ ↦ compactOperator (RingHom.id 𝕜) E F

@[simp] theorem compactOperatorFamily_apply (𝕜 : Type u) [RCLike 𝕜] (E F : Type v)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] :
    compactOperatorFamily 𝕜 E F = compactOperator (RingHom.id 𝕜) E F := by rfl

/-- Compact linear operators between Banach spaces form a Banach operator ideal. -/
theorem isBanachOperatorIdeal_compactOperator (𝕜 : Type u) [RCLike 𝕜] :
    IsBanachOperatorIdeal 𝕜 (compactOperatorFamily.{u, v} 𝕜) where
  isClosed _ _ _ _ _ _ _ _ := isClosed_setOfPred_isCompactOperator
  smulRight_mem φ y := by
    change IsCompactOperator (φ.smulRight y)
    have hfac : (φ.smulRight y : _ → _) = ((ContinuousLinearMap.id 𝕜 𝕜).smulRight y) ∘ φ := by
      ext x; simp
    exact hfac ▸ (isCompactOperator_of_locallyCompactSpace_dom φ).clm_comp
      ((ContinuousLinearMap.id 𝕜 𝕜).smulRight y)
  comp_mem u t hT := (hT.comp_clm u).clm_comp t

/-- Submodule of Dunford–Pettis (completely continuous) linear operators `E →L[𝕜] F`. -/
def dunfordPettisSubmodule (𝕜 : Type u) [RCLike 𝕜] (E F : Type v)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] :
    Submodule 𝕜 (E →L[𝕜] F) :=
  ⟨⟨⟨{T | T.IsDunfordPettis}, fun hT hS ↦ hT.add hS⟩, ContinuousLinearMap.isDunfordPettis_zero⟩,
    fun c _ hT ↦ hT.smul c⟩

@[simp, grind =] theorem mem_dunfordPettisSubmodule_iff {𝕜 : Type u} [RCLike 𝕜] {E F : Type v}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {T : E →L[𝕜] F} : T ∈ dunfordPettisSubmodule 𝕜 E F ↔ T.IsDunfordPettis := by rfl

/-- The Dunford–Pettis operators form a norm-closed submodule of `E →L[𝕜] F`. -/
theorem isClosed_dunfordPettisSubmodule {𝕜 : Type u} [RCLike 𝕜] (E F : Type v)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] :
    IsClosed (dunfordPettisSubmodule 𝕜 E F : Set (E →L[𝕜] F)) := by
  refine isClosed_of_closure_subset fun T hT ↦ ?_
  rw [SetLike.mem_coe, mem_dunfordPettisSubmodule_iff,
    ContinuousLinearMap.isDunfordPettis_iff_tendsto_zero]
  intro x hx; rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨M, hM⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : E)).1
    (Filter.Tendsto.isBounded_range_of_toWeakSpace hx)
  set B : ℝ := max M 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hx_le (n : ℕ) : ‖x n‖ ≤ B :=
    (mem_closedBall_zero_iff.1 (hM (Set.mem_range_self n))).trans (le_max_left M 1)
  obtain ⟨S, hS_mem, hTS⟩ := Metric.mem_closure_iff.1 hT (ε / (2 * B)) (by positivity)
  rw [dist_eq_norm] at hTS
  have hS0 := (ContinuousLinearMap.isDunfordPettis_iff_tendsto_zero.1 hS_mem) hx
  filter_upwards [Metric.tendsto_nhds.1 hS0 (ε / 2) (by positivity)] with n hn
  rw [dist_zero_right] at hn ⊢
  have hsub : ‖(T - S) (x n)‖ < ε / 2 := (((T - S).le_opNorm (x n)).trans
    (mul_le_mul_of_nonneg_left (hx_le n) (norm_nonneg _))).trans_lt
    ((mul_lt_mul_of_pos_right hTS hB_pos).trans_eq (by field_simp [hB_pos.ne']))
  have htri : ‖T (x n)‖ ≤ ‖(T - S) (x n)‖ + ‖S (x n)‖ := by
    simpa [sub_apply] using norm_add_le ((T - S) (x n)) (S (x n))
  linarith

/-- The family of Dunford–Pettis linear operators between Banach spaces over `𝕜`. -/
def dunfordPettisOperatorFamily (𝕜 : Type u) [RCLike 𝕜] : OperatorSubmoduleFamily.{u, v} 𝕜 :=
  fun E F _ _ _ _ _ _ ↦ dunfordPettisSubmodule 𝕜 E F

@[simp] theorem dunfordPettisOperatorFamily_apply (𝕜 : Type u) [RCLike 𝕜] (E F : Type v)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] :
    dunfordPettisOperatorFamily 𝕜 E F = dunfordPettisSubmodule 𝕜 E F := by rfl

/-- Dunford–Pettis linear operators between Banach spaces form a Banach operator ideal. -/
theorem isBanachOperatorIdeal_dunfordPettis (𝕜 : Type u) [RCLike 𝕜] :
    IsBanachOperatorIdeal 𝕜 (dunfordPettisOperatorFamily.{u, v} 𝕜) :=
  ⟨fun E F _ _ _ _ _ _ ↦ isClosed_dunfordPettisSubmodule E F,
    fun φ y ↦ ((isBanachOperatorIdeal_compactOperator 𝕜).smulRight_mem φ y).isDunfordPettis,
    fun u t hT ↦ (hT.comp_clm u).clm_comp t⟩

end MultilinearIdeal
