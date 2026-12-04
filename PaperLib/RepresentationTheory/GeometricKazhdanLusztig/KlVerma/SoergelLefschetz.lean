/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.GeometricKazhdanLusztig.KlVerma.SoergelSignature
public import TauCeti.Algebra.Module.GradedModule.Prod
public import TauCeti.Algebra.Module.GradedModule.Quotient
public import TauCeti.Algebra.Module.GradedModule.Shift

/-!
# Graded Linear Algebra for Hard Lefschetz and Hodge–Riemann Relations

This file develops the graded linear algebra underlying the Elias–Williamson Hodge theory of
Soergel bimodules on top of `SoergelSignature`:

* **Graded form spaces and Lefschetz operators**: `GradedFormSpace V`, `IsLefschetzOp`,
  `lefschetzPow`, `lefschetzForm`, `primitiveSubspace`, `SatisfiesHL`, and `SatisfiesHR`.
* **Lefschetz decomposition**: nondegeneracy of `lefschetzForm`, the orthogonal splitting
  `V_{-k} = P^{-k} ⊕ L(V_{-(k+2)})`, and the signature recurrence.
* **Continuity and inheritance of Hodge–Riemann**: constancy along continuous Hard Lefschetz paths
  (`hodgeRiemann_of_continuous_hardLefschetz`), equivariant transport, orthogonal summand
  inheritance, and signed orthogonal direct sums.
* **The perturbation lemma**: `exists_pos_hodgeRiemann_frobRight_perturb`, proving `SatisfiesHR`
  at degree `d + 1` on `V(1) ⊕ V(-1)` for sufficiently small `ε > 0` under
  `(a, b) ↦ (L₀ a + ε Q b, L₀ b + ε a)`.
-/

@[expose] public section

namespace SoergelKV

open Module TauCeti
open LinearMap (BilinForm)
open scoped Topology DirectSum

universe u v

/-! ### Graded Form Spaces, Lefschetz Operators, Hard Lefschetz, and Hodge–Riemann -/

section GradedForm

/-- A `ℤ`-grading and symmetric degree-`0` bilinear form on a real vector space `V`. -/
structure GradedFormSpace (V : Type u) [AddCommGroup V] [Module ℝ V] where
  /-- The internal `ℤ`-grading on `V`. -/
  grading : TauCeti.InternalGrading ℝ V ℤ
  /-- The symmetric degree-`0` bilinear form on `V`. -/
  form : BilinForm ℝ V
  form_symm : ∀ x y, form x y = form y x
  form_deg_zero : ∀ {p q : ℤ} {x y}, x ∈ grading.piece p → y ∈ grading.piece q →
    p + q ≠ 0 → form x y = 0

variable {V : Type u} [AddCommGroup V] [Module ℝ V]
variable {W : Type v} [AddCommGroup W] [Module ℝ W]

/-- Degree-`k` homogeneous piece of a `GradedFormSpace`. -/
abbrev GradedFormSpace.piece (g : GradedFormSpace V) (k : ℤ) : Submodule ℝ V := g.grading.piece k

/-- A degree-`+2`, `g.form`-self-adjoint endomorphism of `V`. -/
structure IsLefschetzOp (g : GradedFormSpace V) (L : V →ₗ[ℝ] V) : Prop where
  deg_two : ∀ {k : ℤ} {x : V}, x ∈ g.piece k → L x ∈ g.piece (k + 2)
  selfAdj : ∀ x y : V, g.form (L x) y = g.form x (L y)

variable {g : GradedFormSpace V} {L : V →ₗ[ℝ] V}

theorem IsLefschetzOp.pow_mem_piece (hL : IsLefschetzOp g L) (n : ℕ) {k : ℤ} {x : V}
    (hx : x ∈ g.piece k) : (L ^ n) x ∈ g.piece (k + 2 * (n : ℤ)) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    have h := hL.deg_two ih
    rwa [show k + 2 * (n : ℤ) + 2 = k + 2 * ((n + 1 : ℕ) : ℤ) by push_cast; omega] at h

theorem IsLefschetzOp.pow_selfAdj (hL : IsLefschetzOp g L) (n : ℕ) (x y : V) :
    g.form ((L ^ n) x) y = g.form x ((L ^ n) y) := by
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    calc g.form ((L ^ (n + 1)) x) y
        = g.form ((L ^ n) (L x)) y := by rw [pow_succ, mul_apply_eq_comp]
      _ = g.form (L x) ((L ^ n) y) := ih _ _
      _ = g.form x (L ((L ^ n) y)) := hL.selfAdj _ _
      _ = g.form x ((L ^ (n + 1)) y) := by rw [pow_succ', mul_apply_eq_comp]

/-- The Hard Lefschetz map `L ^ k : V_{-k} → V_k`. -/
def lefschetzPow (g : GradedFormSpace V) (L : V →ₗ[ℝ] V) (hL : IsLefschetzOp g L) (k : ℕ) :
    g.piece (-(k : ℤ)) →ₗ[ℝ] g.piece (k : ℤ) :=
  LinearMap.codRestrict (g.piece (k : ℤ)) ((L ^ k).domRestrict (g.piece (-(k : ℤ)))) fun x ↦ by
    have h := hL.pow_mem_piece k x.2
    rwa [show -(k : ℤ) + 2 * (k : ℤ) = (k : ℤ) by omega] at h

@[simp] theorem coe_lefschetzPow (hL : IsLefschetzOp g L) (k : ℕ) (x : g.piece (-(k : ℤ))) :
    (lefschetzPow g L hL k x : V) = (L ^ k) x := rfl

/-- The `k`-th Lefschetz bilinear form `F_k(x, y) := g.form ((L ^ k) x) y` on `V_{-k}`. -/
def lefschetzForm (g : GradedFormSpace V) (L : V →ₗ[ℝ] V) (k : ℕ) :
    BilinForm ℝ (g.piece (-(k : ℤ))) :=
  LinearMap.mk₂ ℝ (fun x y ↦ g.form ((L ^ k) (x : V)) (y : V))
    (fun _ _ _ ↦ by simp only [Submodule.coe_add, map_add, LinearMap.add_apply])
    (fun _ _ _ ↦ by simp only [SetLike.val_smul, map_smul, LinearMap.smul_apply])
    (fun _ _ _ ↦ by simp only [Submodule.coe_add, map_add])
    (fun _ _ _ ↦ by simp only [SetLike.val_smul, map_smul])

@[simp] theorem lefschetzForm_apply (g : GradedFormSpace V) (L : V →ₗ[ℝ] V) (k : ℕ)
    (x y : g.piece (-(k : ℤ))) :
    lefschetzForm g L k x y = g.form ((L ^ k) (x : V)) (y : V) := rfl

theorem lefschetzForm_symm (hL : IsLefschetzOp g L) (k : ℕ) (x y : g.piece (-(k : ℤ))) :
    lefschetzForm g L k x y = lefschetzForm g L k y x := by
  simp only [lefschetzForm_apply]; rw [g.form_symm, hL.pow_selfAdj k]

/-- The primitive subspace `P^{-k} := ker (L ^ (k + 1) : V_{-k} → V_{k + 2})`. -/
def primitiveSubspace (g : GradedFormSpace V) (L : V →ₗ[ℝ] V) (k : ℕ) :
    Submodule ℝ (g.piece (-(k : ℤ))) :=
  LinearMap.ker ((L ^ (k + 1)).domRestrict (g.piece (-(k : ℤ))))

@[simp] theorem mem_primitiveSubspace_iff (g : GradedFormSpace V) (L : V →ₗ[ℝ] V) (k : ℕ)
    (x : g.piece (-(k : ℤ))) :
    x ∈ primitiveSubspace g L k ↔ (L ^ (k + 1)) (x : V) = 0 := Iff.rfl

/-- Hard Lefschetz package: `g.form` nondegenerate, `IsLefschetzOp g L`, and `L^k` bijective. -/
structure SatisfiesHL (g : GradedFormSpace V) (L : V →ₗ[ℝ] V) : Prop where
  form_nondegenerate : g.form.Nondegenerate
  isLefschetz : IsLefschetzOp g L
  bijective_pow : ∀ k : ℕ, Function.Bijective (lefschetzPow g L isLefschetz k)

/-- Hodge–Riemann relations at cohomological degree `d : ℕ`. -/
structure SatisfiesHR (g : GradedFormSpace V) (d : ℕ) (L : V →ₗ[ℝ] V) : Prop where
  parity : ∀ m : ℤ, ¬ Even (m - (d : ℤ)) → g.piece m = ⊥
  hl : SatisfiesHL g L
  hr : ∀ (k : ℕ), Even ((d : ℤ) - (k : ℤ)) → ∀ x ∈ primitiveSubspace g L k, x ≠ 0 →
    0 < ((-1 : ℝ) ^ (((d : ℤ) - (k : ℤ)) / 2)) * lefschetzForm g L k x x

/-! ### Nondegenerate Graded Pairing and Lefschetz Decomposition -/

theorem eq_zero_of_form_piece_eq_zero (hnd : g.form.Nondegenerate) {m : ℤ} {x : V}
    (hx : x ∈ g.piece m) (h0 : ∀ y ∈ g.piece (-m), g.form x y = 0) : x = 0 := by
  classical
  refine hnd.1 x fun z ↦ ?_
  rw [← DirectSum.sum_support_decompose g.grading.piece z, map_sum]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  by_cases hp : p = -m
  · subst hp; exact h0 _ (DirectSum.decompose g.grading.piece z (-m)).2
  · exact g.form_deg_zero hx (DirectSum.decompose g.grading.piece z p).2 (by omega)

theorem finrank_piece_neg_eq [FiniteDimensional ℝ V] (hnd : g.form.Nondegenerate) (m : ℤ) :
    Module.finrank ℝ (g.piece (-m)) = Module.finrank ℝ (g.piece m) := by
  have hle : ∀ n : ℤ, Module.finrank ℝ (g.piece n) ≤ Module.finrank ℝ (g.piece (-n)) := fun n ↦ by
    let φ : g.piece n →ₗ[ℝ] Module.Dual ℝ (g.piece (-n)) :=
      LinearMap.mk₂ ℝ (fun x y ↦ g.form (x : V) (y : V))
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    have hinj : Function.Injective φ := (injective_iff_map_eq_zero φ).mpr fun x hx ↦ Subtype.ext <|
      eq_zero_of_form_piece_eq_zero hnd x.2 fun y hy ↦
        congrArg (fun f : Module.Dual ℝ (g.piece (-n)) ↦ f ⟨y, hy⟩) hx
    simpa [Subspace.dual_finrank_eq] using LinearMap.finrank_le_finrank_of_injective hinj
  have h1 := hle (-m); rw [neg_neg] at h1
  exact le_antisymm h1 (hle m)

theorem ker_lefschetzForm_eq_ker_lefschetzPow (hL : IsLefschetzOp g L)
    (hnd : g.form.Nondegenerate) (k : ℕ) :
    LinearMap.ker (lefschetzForm g L k) = LinearMap.ker (lefschetzPow g L hL k) := by
  ext x
  simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply, lefschetzForm_apply]
  refine ⟨fun hx ↦ Subtype.ext <|
      eq_zero_of_form_piece_eq_zero hnd (lefschetzPow g L hL k x).2 fun y hy ↦ hx ⟨y, hy⟩,
    fun hx y ↦ by have hx' : (L ^ k) (x : V) = 0 := congrArg Subtype.val hx; simp [hx']⟩

theorem lefschetzForm_nondegenerate_iff_inj (hL : IsLefschetzOp g L)
    (hnd : g.form.Nondegenerate) (k : ℕ) :
    (lefschetzForm g L k).Nondegenerate ↔ Function.Injective (lefschetzPow g L hL k) := by
  rw [← LinearMap.ker_eq_bot, ← ker_lefschetzForm_eq_ker_lefschetzPow hL hnd k]
  exact ⟨fun h ↦ h.ker_eq_bot, nondegenerate_of_ker_eq_bot (lefschetzForm_symm hL k)⟩

theorem satisfiesHL_iff_inj_pow [FiniteDimensional ℝ V] (hL : IsLefschetzOp g L)
    (hnd : g.form.Nondegenerate) :
    SatisfiesHL g L ↔ ∀ k : ℕ, Function.Injective (lefschetzPow g L hL k) :=
  ⟨fun h k ↦ (h.bijective_pow k).1, fun hinj ↦ ⟨hnd, hL, fun k ↦ ⟨hinj k,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (finrank_piece_neg_eq hnd (k : ℤ))).mp (hinj k)⟩⟩⟩

theorem satisfiesHL_iff_ker_pow_eq_bot [FiniteDimensional ℝ V] (hL : IsLefschetzOp g L)
    (hnd : g.form.Nondegenerate) :
    SatisfiesHL g L ↔ ∀ k : ℕ, LinearMap.ker (lefschetzPow g L hL k) = ⊥ := by
  rw [satisfiesHL_iff_inj_pow hL hnd]; simp only [LinearMap.ker_eq_bot]

theorem satisfiesHL_iff_nondegenerate_lefschetzForm [FiniteDimensional ℝ V]
    (hL : IsLefschetzOp g L) :
    SatisfiesHL g L ↔ g.form.Nondegenerate ∧ ∀ k : ℕ, (lefschetzForm g L k).Nondegenerate :=
  ⟨fun h ↦ ⟨h.form_nondegenerate, fun k ↦
      (lefschetzForm_nondegenerate_iff_inj hL h.form_nondegenerate k).mpr (h.bijective_pow k).1⟩,
   fun ⟨hnd, hFk⟩ ↦ (satisfiesHL_iff_inj_pow hL hnd).mpr fun k ↦
      (lefschetzForm_nondegenerate_iff_inj hL hnd k).mp (hFk k)⟩

theorem SatisfiesHL.lefschetzForm_nondegenerate [FiniteDimensional ℝ V] (hHL : SatisfiesHL g L)
    (k : ℕ) : (lefschetzForm g L k).Nondegenerate :=
  ((satisfiesHL_iff_nondegenerate_lefschetzForm hHL.isLefschetz).mp hHL).2 k

/-- The degree-raising step `L : V_{-(k + 2)} → V_{-k}`. -/
def lefschetzStepNeg (g : GradedFormSpace V) (L : V →ₗ[ℝ] V) (hL : IsLefschetzOp g L) (k : ℕ) :
    g.piece (-((k + 2 : ℕ) : ℤ)) →ₗ[ℝ] g.piece (-(k : ℤ)) :=
  LinearMap.codRestrict (g.piece (-(k : ℤ))) (L.domRestrict (g.piece (-((k + 2 : ℕ) : ℤ))))
    fun x ↦ by
      have h := hL.deg_two x.2
      rwa [show -((k + 2 : ℕ) : ℤ) + 2 = -(k : ℤ) by push_cast; omega] at h

theorem coe_lefschetzStepNeg (hL : IsLefschetzOp g L) (k : ℕ)
    (x : g.piece (-((k + 2 : ℕ) : ℤ))) : (lefschetzStepNeg g L hL k x : V) = L x := rfl

theorem lefschetzStepNeg_isometry (hL : IsLefschetzOp g L) (k : ℕ)
    (u v : g.piece (-((k + 2 : ℕ) : ℤ))) :
    lefschetzForm g L k (lefschetzStepNeg g L hL k u) (lefschetzStepNeg g L hL k v) =
      lefschetzForm g L (k + 2) u v := by
  simp only [lefschetzForm_apply, coe_lefschetzStepNeg]
  rw [← hL.selfAdj, ← mul_apply_eq_comp, ← pow_succ', ← mul_apply_eq_comp, ← pow_succ]

theorem SatisfiesHL.lefschetzStepNeg_injective [FiniteDimensional ℝ V] (hHL : SatisfiesHL g L)
    (k : ℕ) : Function.Injective (lefschetzStepNeg g L hHL.isLefschetz k) :=
  (injective_iff_map_eq_zero _).mpr fun u hu ↦
    (hHL.lefschetzForm_nondegenerate (k + 2)).1 u fun v ↦ by
      rw [← lefschetzStepNeg_isometry hHL.isLefschetz k u v, hu, map_zero, LinearMap.zero_apply]

theorem SatisfiesHL.orthogonal_range_lefschetzStepNeg (hHL : SatisfiesHL g L) (k : ℕ) :
    (lefschetzForm g L k).orthogonal (LinearMap.range (lefschetzStepNeg g L hHL.isLefschetz k)) =
      primitiveSubspace g L k := by
  ext x
  simp only [LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.mem_range, mem_primitiveSubspace_iff]
  refine ⟨fun hx ↦ ?_, fun hx y hy ↦ ?_⟩
  · have hdeg : (L ^ (k + 1)) (x : V) ∈ g.piece ((k + 2 : ℕ) : ℤ) := by
      have h := hHL.isLefschetz.pow_mem_piece (k + 1) x.2
      rwa [show -(k : ℤ) + 2 * ((k + 1 : ℕ) : ℤ) = ((k + 2 : ℕ) : ℤ) by push_cast; omega] at h
    refine eq_zero_of_form_piece_eq_zero hHL.form_nondegenerate hdeg fun u hu ↦ ?_
    have h0 := hx (lefschetzStepNeg g L hHL.isLefschetz k ⟨u, hu⟩) ⟨⟨u, hu⟩, rfl⟩
    simp only [lefschetzForm_apply, coe_lefschetzStepNeg] at h0
    rw [g.form_symm, ← hHL.isLefschetz.pow_selfAdj (k + 1), pow_succ, mul_apply_eq_comp]
    simpa [g.form_symm] using h0
  · rcases hy with ⟨u, rfl⟩
    simp only [lefschetzForm_apply, coe_lefschetzStepNeg]
    rw [← mul_apply_eq_comp, ← pow_succ, hHL.isLefschetz.pow_selfAdj (k + 1), hx, map_zero]

theorem SatisfiesHL.isCompl_primitive_range [FiniteDimensional ℝ V] (hHL : SatisfiesHL g L)
    (k : ℕ) :
    IsCompl (primitiveSubspace g L k)
      (LinearMap.range (lefschetzStepNeg g L hHL.isLefschetz k)) := by
  let I := LinearMap.range (lefschetzStepNeg g L hHL.isLefschetz k)
  let e := LinearEquiv.ofInjective (lefschetzStepNeg g L hHL.isLefschetz k)
    (hHL.lefschetzStepNeg_injective k)
  have hndI : ((lefschetzForm g L k).restrict I).Nondegenerate :=
    (nondegenerate_congr e (lefschetzStepNeg_isometry hHL.isLefschetz k)).mp
      (hHL.lefschetzForm_nondegenerate (k + 2))
  have hc := LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate
    (fun x y h ↦ by rwa [lefschetzForm_symm hHL.isLefschetz k]) hndI
  rw [hHL.orthogonal_range_lefschetzStepNeg k] at hc
  exact hc.symm

theorem SatisfiesHL.primitive_ortho_range (hHL : SatisfiesHL g L) (k : ℕ)
    {p y : g.piece (-(k : ℤ))} (hp : p ∈ primitiveSubspace g L k)
    (hy : y ∈ LinearMap.range (lefschetzStepNeg g L hHL.isLefschetz k)) :
    lefschetzForm g L k p y = 0 := by
  rw [← hHL.orthogonal_range_lefschetzStepNeg k, LinearMap.BilinForm.mem_orthogonal_iff] at hp
  rw [lefschetzForm_symm hHL.isLefschetz k]; exact hp y hy

theorem SatisfiesHL.primitive_nondegenerate [FiniteDimensional ℝ V] (hHL : SatisfiesHL g L)
    (k : ℕ) : ((lefschetzForm g L k).restrict (primitiveSubspace g L k)).Nondegenerate :=
  nondegenerate_restrict_of_isCompl_ortho (lefschetzForm_symm hHL.isLefschetz k)
    (hHL.lefschetzForm_nondegenerate k) (hHL.isCompl_primitive_range k)
    fun _ hp _ hy ↦ hHL.primitive_ortho_range k hp hy

theorem SatisfiesHL.finrank_primitive_add [FiniteDimensional ℝ V] (hHL : SatisfiesHL g L) (k : ℕ) :
    Module.finrank ℝ (primitiveSubspace g L k) +
      Module.finrank ℝ (g.piece (-((k + 2 : ℕ) : ℤ))) =
    Module.finrank ℝ (g.piece (-(k : ℤ))) := by
  have hdim := Submodule.finrank_add_eq_of_isCompl (hHL.isCompl_primitive_range k)
  have heq := (LinearEquiv.ofInjective (lefschetzStepNeg g L hHL.isLefschetz k)
    (hHL.lefschetzStepNeg_injective k)).finrank_eq
  omega

theorem SatisfiesHL.signature_lefschetzForm_eq_add [FiniteDimensional ℝ V] (hHL : SatisfiesHL g L)
    (k : ℕ) :
    signature (lefschetzForm g L k) =
      signature ((lefschetzForm g L k).restrict (primitiveSubspace g L k)) +
        signature (lefschetzForm g L (k + 2)) := by
  rw [signature_add_of_isCompl_ortho (lefschetzForm_symm hHL.isLefschetz k)
    (hHL.lefschetzForm_nondegenerate k) (hHL.isCompl_primitive_range k)
    fun _ hp _ hy ↦ hHL.primitive_ortho_range k hp hy]
  congr 1
  let e := LinearEquiv.ofInjective (lefschetzStepNeg g L hHL.isLefschetz k)
    (hHL.lefschetzStepNeg_injective k)
  exact (signature_congr e (lefschetzStepNeg_isometry hHL.isLefschetz k)).symm

/-- Integer sign `(-1) ^ n` as `ℤ`, matching `(-1 : ℝ) ^ n`. -/
def signInt (n : ℤ) : ℤ := (n.negOnePow : ℤ)

theorem signInt_cast_real (n : ℤ) : (signInt n : ℝ) = (-1 : ℝ) ^ n := by
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · simp only [signInt, Int.negOnePow_even _ ⟨k, rfl⟩, Units.val_one, Int.cast_one]
    rw [show k + k = 2 * k by omega, zpow_mul]; norm_num
  · simp only [signInt, Int.negOnePow_odd _ ⟨k, rfl⟩, Units.val_neg, Units.val_one, Int.cast_neg,
      Int.cast_one]
    rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul]; norm_num

theorem signInt_add (a b : ℤ) : signInt (a + b) = signInt a * signInt b := by
  simp only [signInt, Int.negOnePow_add, Units.val_mul]

theorem signInt_sub_one (n : ℤ) : signInt (n - 1) = -signInt n := by
  have h1 : signInt (-1) = -1 := by decide
  rw [show n - 1 = n + (-1) by omega, signInt_add, h1]; ring

theorem signInt_eq_one_or_neg_one (n : ℤ) : signInt n = 1 ∨ signInt n = -1 := by
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · left; simp [signInt, Int.negOnePow_even _ ⟨k, rfl⟩]
  · right; simp [signInt, Int.negOnePow_odd _ ⟨k, rfl⟩]

theorem SatisfiesHL.hr_at_iff_signature [FiniteDimensional ℝ V] (hHL : SatisfiesHL g L)
    (d k : ℕ) :
    (∀ x ∈ primitiveSubspace g L k, x ≠ 0 →
      0 < ((-1 : ℝ) ^ (((d : ℤ) - (k : ℤ)) / 2)) * lefschetzForm g L k x x) ↔
    signature ((lefschetzForm g L k).restrict (primitiveSubspace g L k)) =
      signInt (((d : ℤ) - (k : ℤ)) / 2) * (Module.finrank ℝ (primitiveSubspace g L k) : ℤ) := by
  let P := primitiveSubspace g L k
  let F := (lefschetzForm g L k).restrict P
  have hsymF : ∀ x y : P, F x y = F y x := fun x y ↦ lefschetzForm_symm hHL.isLefschetz k x y
  have hndF : F.Nondegenerate := hHL.primitive_nondegenerate k
  let n : ℤ := ((d : ℤ) - (k : ℤ)) / 2
  rcases signInt_eq_one_or_neg_one n with hn | hn
  · have hreal : (-1 : ℝ) ^ n = 1 := by rw [← signInt_cast_real, hn]; norm_num
    simp only [n] at hn hreal ⊢; rw [hn, one_mul, hreal]
    have hiff := (signature_eq_finrank_iff_posDef hsymF hndF).symm
    refine ⟨fun h ↦ hiff.mp fun x hx ↦ by
        have h1 := h x.1 x.2 (by simpa using hx); simpa [F] using h1,
      fun h x hx hx0 ↦ by
        have h1 := hiff.mpr h ⟨x, hx⟩ (by simpa using hx0); simpa [F] using h1⟩
  · have hreal : (-1 : ℝ) ^ n = -1 := by rw [← signInt_cast_real, hn]; norm_num
    simp only [n] at hn hreal ⊢; rw [hn, neg_one_mul, hreal]
    have hiff := (signature_eq_neg_finrank_iff_negDef hsymF hndF).symm
    refine ⟨fun h ↦ hiff.mp fun x hx ↦ by
        have h1 := h x.1 x.2 (by simpa using hx)
        change F x x < 0; change 0 < -1 * F x x at h1; linarith,
      fun h x hx hx0 ↦ by
        have h1 := hiff.mpr h ⟨x, hx⟩ (by simpa using hx0)
        change lefschetzForm g L k x x < 0 at h1; linarith⟩

/-! ### Continuity of Hodge–Riemann -/

theorem continuousOn_pow_of_continuousOn [FiniteDimensional ℝ V] {S : Set ℝ}
    {L : ℝ → (V →ₗ[ℝ] V)}
    (hcont : ∀ (φ : Module.Dual ℝ V) (x : V), ContinuousOn (fun t ↦ φ (L t x)) S) (n : ℕ) :
    ∀ (φ : Module.Dual ℝ V) (x : V), ContinuousOn (fun t ↦ φ ((L t ^ n) x)) S := by
  induction n with
  | zero => intro φ x; simpa using continuousOn_const
  | succ n ih =>
    intro φ x
    let b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V := Module.finBasis ℝ V
    have hfun : (fun t ↦ φ ((L t ^ (n + 1)) x)) =
        fun t ↦ ∑ i, b.coord i ((L t ^ n) x) * φ (L t (b i)) := by
      ext t
      rw [pow_succ', mul_apply_eq_comp, ← b.sum_repr ((L t ^ n) x), map_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Module.Basis.coord_apply]
    rw [hfun]
    exact continuousOn_finsetSum _ fun i _ ↦ (ih (b.coord i) x).mul (hcont φ (b i))

/-- **Continuity of Hodge–Riemann**: along a path `L : [0, 1] → End(V)` with continuous matrix
entries satisfying Hard Lefschetz at every `t ∈ [0, 1]`, `SatisfiesHR g d (L 0)` implies
`SatisfiesHR g d (L 1)`. -/
theorem hodgeRiemann_of_continuous_hardLefschetz [FiniteDimensional ℝ V] {g : GradedFormSpace V}
    {d : ℕ} {L : ℝ → (V →ₗ[ℝ] V)}
    (hcont : ∀ (φ : Module.Dual ℝ V) (x : V),
      ContinuousOn (fun t ↦ φ (L t x)) (Set.Icc (0 : ℝ) 1))
    (hHL : ∀ t ∈ Set.Icc (0 : ℝ) 1, SatisfiesHL g (L t))
    (hHR0 : SatisfiesHR g d (L 0)) : SatisfiesHR g d (L 1) := by
  have hHL0 := hHL 0 (by norm_num); have hHL1 := hHL 1 (by norm_num)
  have hsig_eq : ∀ k : ℕ, signature (lefschetzForm g (L 0) k) =
      signature (lefschetzForm g (L 1) k) := fun k ↦
    signature_const_of_continuous_nondegenerate (B := fun t ↦ lefschetzForm g (L t) k)
      (fun x y ↦ continuousOn_pow_of_continuousOn hcont k (g.form.flip (y : V)) (x : V))
      (fun t ht ↦ lefschetzForm_symm (hHL t ht).isLefschetz k)
      (fun t ht ↦ (hHL t ht).lefschetzForm_nondegenerate k)
  refine ⟨hHR0.parity, hHL1, fun k hk ↦ ?_⟩
  rw [hHL1.hr_at_iff_signature d k]
  have h0 := (hHL0.hr_at_iff_signature d k).mp (hHR0.hr k hk)
  have hrec0 := hHL0.signature_lefschetzForm_eq_add k
  have hrec1 := hHL1.signature_lefschetzForm_eq_add k
  have hdim0 := hHL0.finrank_primitive_add k; have hdim1 := hHL1.finrank_primitive_add k
  have hsig_k := hsig_eq k; have hsig_k2 := hsig_eq (k + 2)
  have hdim_eq : Module.finrank ℝ (primitiveSubspace g (L 1) k) =
      Module.finrank ℝ (primitiveSubspace g (L 0) k) := by omega
  rw [hdim_eq]; omega

/-- Specialization of `hodgeRiemann_of_continuous_hardLefschetz` to `(1 - t) • L₀ + t • L₁`. -/
theorem hodgeRiemann_of_segment_hardLefschetz [FiniteDimensional ℝ V] {g : GradedFormSpace V}
    {d : ℕ} {L₀ L₁ : V →ₗ[ℝ] V}
    (hHL : ∀ t ∈ Set.Icc (0 : ℝ) 1, SatisfiesHL g ((1 - t) • L₀ + t • L₁))
    (hHR0 : SatisfiesHR g d L₀) : SatisfiesHR g d L₁ := by
  have h0 : (1 - (0 : ℝ)) • L₀ + (0 : ℝ) • L₁ = L₀ := by simp
  have h1 : (1 - (1 : ℝ)) • L₀ + (1 : ℝ) • L₁ = L₁ := by simp
  have hcont : ∀ (φ : Module.Dual ℝ V) (x : V),
      ContinuousOn (fun t : ℝ ↦ φ (((1 - t) • L₀ + t • L₁) x)) (Set.Icc (0 : ℝ) 1) := by
    intro φ x
    have hfun : (fun t : ℝ ↦ φ (((1 - t) • L₀ + t • L₁) x)) =
        fun t : ℝ ↦ (1 - t) * φ (L₀ x) + t * φ (L₁ x) := by ext t; simp [smul_eq_mul]
    rw [hfun]
    exact ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).add
      (continuousOn_id.mul continuousOn_const)
  have hres := hodgeRiemann_of_continuous_hardLefschetz hcont hHL (by rwa [h0])
  rwa [h1] at hres

/-! ### Constructions, Equivariant Transport, and Orthogonal Summand Inheritance -/

/-- Rescaling the bilinear form on `g : GradedFormSpace V` by `c : ℝ`. -/
def GradedFormSpace.scaleForm (g : GradedFormSpace V) (c : ℝ) : GradedFormSpace V where
  grading := g.grading
  form := c • g.form
  form_symm x y := by simp [g.form_symm x y]
  form_deg_zero hx hy hpq := by simp [g.form_deg_zero hx hy hpq]

/-- Orthogonal direct sum of `g₁ : GradedFormSpace V` and `g₂ : GradedFormSpace W`. -/
noncomputable def GradedFormSpace.prod (g₁ : GradedFormSpace V) (g₂ : GradedFormSpace W) :
    GradedFormSpace (V × W) where
  grading := g₁.grading.prod g₂.grading
  form := prodBilinForm g₁.form g₂.form
  form_symm x y := by simp [g₁.form_symm x.1 y.1, g₂.form_symm x.2 y.2]
  form_deg_zero {p q x y} hx hy hpq := by
    rw [TauCeti.InternalGrading.prod_piece] at hx hy
    simp [g₁.form_deg_zero hx.1 hy.1 hpq, g₂.form_deg_zero hx.2 hy.2 hpq]

/-- Homogeneous submodule `U ≤ V` with the restricted grading and bilinear form. -/
noncomputable def GradedFormSpace.submodule (g : GradedFormSpace V) (U : Submodule ℝ V)
    (hU : DirectSum.SetLike.IsHomogeneous g.grading.piece U) : GradedFormSpace U where
  grading := g.grading.submodule U hU
  form := g.form.restrict U
  form_symm x y := g.form_symm x y
  form_deg_zero hx hy hpq := by
    rw [TauCeti.InternalGrading.mem_submodule_piece] at hx hy
    exact g.form_deg_zero hx hy hpq

theorem mem_prod_piece_iff (g₁ : GradedFormSpace V) (g₂ : GradedFormSpace W) (m : ℤ) (x : V × W) :
    x ∈ (g₁.prod g₂).piece m ↔ x.1 ∈ g₁.piece m ∧ x.2 ∈ g₂.piece m := by
  change x ∈ (g₁.grading.prod g₂.grading).piece m ↔ _
  rw [TauCeti.InternalGrading.prod_piece]; exact Iff.rfl

theorem isLefschetzOp_of_equiv {g₁ : GradedFormSpace V} {g₂ : GradedFormSpace W}
    {L₁ : V →ₗ[ℝ] V} {L₂ : W →ₗ[ℝ] W} (e : V ≃ₗ[ℝ] W)
    (hdeg : ∀ (k : ℤ) (x : V), e x ∈ g₂.piece k ↔ x ∈ g₁.piece k)
    (hform : ∀ x y : V, g₂.form (e x) (e y) = g₁.form x y)
    (hinter : ∀ x : V, e (L₁ x) = L₂ (e x)) :
    IsLefschetzOp g₁ L₁ ↔ IsLefschetzOp g₂ L₂ := by
  refine ⟨fun h ↦ ⟨fun {k x} hx ↦ ?_, fun x y ↦ ?_⟩, fun h ↦ ⟨fun {k x} hx ↦ ?_, fun x y ↦ ?_⟩⟩
  · obtain ⟨u, rfl⟩ := e.surjective x; rw [← hinter u, hdeg]; exact h.deg_two ((hdeg k u).mp hx)
  · obtain ⟨u, rfl⟩ := e.surjective x; obtain ⟨v, rfl⟩ := e.surjective y
    rw [← hinter u, ← hinter v, hform, hform, h.selfAdj]
  · rw [← hdeg, hinter]; exact h.deg_two ((hdeg k x).mpr hx)
  · rw [← hform, ← hform, hinter, hinter, h.selfAdj]

private theorem equiv_pow_apply {L₁ : V →ₗ[ℝ] V} {L₂ : W →ₗ[ℝ] W} (e : V ≃ₗ[ℝ] W)
    (hinter : ∀ x : V, e (L₁ x) = L₂ (e x)) (n : ℕ) (x : V) :
    e ((L₁ ^ n) x) = (L₂ ^ n) (e x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hinter, ih]

theorem satisfiesHL_of_equiv [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {g₁ : GradedFormSpace V} {g₂ : GradedFormSpace W}
    {L₁ : V →ₗ[ℝ] V} {L₂ : W →ₗ[ℝ] W} (e : V ≃ₗ[ℝ] W)
    (hdeg : ∀ (k : ℤ) (x : V), e x ∈ g₂.piece k ↔ x ∈ g₁.piece k)
    (hform : ∀ x y : V, g₂.form (e x) (e y) = g₁.form x y)
    (hinter : ∀ x : V, e (L₁ x) = L₂ (e x)) :
    SatisfiesHL g₁ L₁ ↔ SatisfiesHL g₂ L₂ := by
  let hpiece : ∀ m : ℤ, g₁.piece m ≃ₗ[ℝ] g₂.piece m := fun m ↦
    { toFun := fun x ↦ ⟨e x, (hdeg m x).mpr x.2⟩
      invFun := fun y ↦ ⟨e.symm y, (hdeg m (e.symm y)).mp (by simp [y.2])⟩
      map_add' := fun x y ↦ Subtype.ext (e.map_add x y)
      map_smul' := fun c x ↦ Subtype.ext (e.map_smul c x)
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y) }
  have hFk : ∀ (k : ℕ) (x y : g₁.piece (-(k : ℤ))),
      lefschetzForm g₂ L₂ k (hpiece _ x) (hpiece _ y) = lefschetzForm g₁ L₁ k x y := fun k x y ↦ by
    change g₂.form ((L₂ ^ k) (e x)) (e y) = g₁.form ((L₁ ^ k) x) y
    rw [← equiv_pow_apply e hinter k x, hform]
  constructor <;> intro h
  · rw [satisfiesHL_iff_nondegenerate_lefschetzForm
      ((isLefschetzOp_of_equiv e hdeg hform hinter).mp h.isLefschetz)]
    exact ⟨(nondegenerate_congr e hform).mp h.form_nondegenerate,
      fun k ↦ (nondegenerate_congr (hpiece _) (hFk k)).mp (h.lefschetzForm_nondegenerate k)⟩
  · rw [satisfiesHL_iff_nondegenerate_lefschetzForm
      ((isLefschetzOp_of_equiv e hdeg hform hinter).mpr h.isLefschetz)]
    exact ⟨(nondegenerate_congr e hform).mpr h.form_nondegenerate,
      fun k ↦ (nondegenerate_congr (hpiece _) (hFk k)).mpr (h.lefschetzForm_nondegenerate k)⟩

theorem satisfiesHR_of_equiv [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {g₁ : GradedFormSpace V} {g₂ : GradedFormSpace W} {d : ℕ}
    {L₁ : V →ₗ[ℝ] V} {L₂ : W →ₗ[ℝ] W} (e : V ≃ₗ[ℝ] W)
    (hdeg : ∀ (k : ℤ) (x : V), e x ∈ g₂.piece k ↔ x ∈ g₁.piece k)
    (hform : ∀ x y : V, g₂.form (e x) (e y) = g₁.form x y)
    (hinter : ∀ x : V, e (L₁ x) = L₂ (e x)) :
    SatisfiesHR g₁ d L₁ ↔ SatisfiesHR g₂ d L₂ := by
  have hpar : (∀ m : ℤ, ¬ Even (m - (d : ℤ)) → g₁.piece m = ⊥) ↔
      (∀ m : ℤ, ¬ Even (m - (d : ℤ)) → g₂.piece m = ⊥) := by
    refine ⟨fun h m hm ↦ (Submodule.eq_bot_iff _).mpr fun y hy ↦ ?_,
      fun h m hm ↦ (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := e.surjective y
      have hx := (hdeg m x).mp hy; rw [h m hm, Submodule.mem_bot] at hx; simp [hx]
    · have hy := (hdeg m x).mpr hx; rw [h m hm, Submodule.mem_bot] at hy
      exact e.injective (by simpa using hy)
  constructor <;> intro h
  · refine ⟨hpar.mp h.parity, (satisfiesHL_of_equiv e hdeg hform hinter).mp h.hl,
      fun k hk y hy hy0 ↦ ?_⟩
    let x : g₁.piece (-(k : ℤ)) := ⟨e.symm y, (hdeg _ _).mp (by simp [y.2])⟩
    have hx_prim : x ∈ primitiveSubspace g₁ L₁ k := by
      rw [mem_primitiveSubspace_iff]
      apply e.injective; rw [equiv_pow_apply e hinter (k + 1), map_zero]; simpa [x] using hy
    have hx0 : x ≠ 0 := fun h0 ↦ hy0 <| Subtype.ext <| by
      simpa [x] using congrArg (fun z : g₁.piece (-(k : ℤ)) ↦ e z.1) h0
    have hfeq : lefschetzForm g₂ L₂ k y y = lefschetzForm g₁ L₁ k x x := by
      simp only [lefschetzForm_apply]
      rw [show (y : W) = e (x : V) by simp [x], ← equiv_pow_apply e hinter k, hform]
    rw [hfeq]; exact h.hr k hk x hx_prim hx0
  · refine ⟨hpar.mpr h.parity, (satisfiesHL_of_equiv e hdeg hform hinter).mpr h.hl,
      fun k hk x hx hx0 ↦ ?_⟩
    let y : g₂.piece (-(k : ℤ)) := ⟨e x, (hdeg _ _).mpr x.2⟩
    have hy_prim : y ∈ primitiveSubspace g₂ L₂ k := by
      rw [mem_primitiveSubspace_iff]
      simpa [y, ← equiv_pow_apply e hinter (k + 1)] using congrArg e hx
    have hy0 : y ≠ 0 := fun h0 ↦ hx0 <| Subtype.ext <|
      e.injective (by simpa [y] using congrArg Subtype.val h0)
    have hfeq : lefschetzForm g₂ L₂ k y y = lefschetzForm g₁ L₁ k x x := by
      change g₂.form ((L₂ ^ k) (e x)) (e x) = g₁.form ((L₁ ^ k) x) x
      rw [← equiv_pow_apply e hinter k, hform]
    rw [← hfeq]; exact h.hr k hk y hy_prim hy0

theorem satisfiesHR_scaleForm_sign {g : GradedFormSpace V} {d₁ d : ℕ} {L : V →ₗ[ℝ] V}
    (hHR : SatisfiesHR g d₁ L) (heven : Even ((d : ℤ) - (d₁ : ℤ))) :
    SatisfiesHR (g.scaleForm ((-1 : ℝ) ^ (((d : ℤ) - (d₁ : ℤ)) / 2))) d L := by
  let c : ℝ := (-1 : ℝ) ^ (((d : ℤ) - (d₁ : ℤ)) / 2)
  have hL : IsLefschetzOp (g.scaleForm c) L :=
    ⟨hHR.hl.isLefschetz.deg_two, fun x y ↦ by
      change c * g.form (L x) y = c * g.form x (L y); rw [hHR.hl.isLefschetz.selfAdj]⟩
  have hHL : SatisfiesHL (g.scaleForm c) L :=
    ⟨nondegenerate_smul hHR.hl.form_nondegenerate (zpow_ne_zero _ (by norm_num)),
     hL, fun k ↦ hHR.hl.bijective_pow k⟩
  refine ⟨fun m hm ↦ hHR.parity m fun ⟨b, hb⟩ ↦ hm <| by
      obtain ⟨a, ha⟩ := heven; exact ⟨b - a, by omega⟩,
    hHL, fun k hk x hx hx0 ↦ ?_⟩
  have hk₁ : Even ((d₁ : ℤ) - (k : ℤ)) := by
    obtain ⟨a, ha⟩ := heven; obtain ⟨b, hb⟩ := hk; exact ⟨b - a, by omega⟩
  have hdiv : ((d : ℤ) - (k : ℤ)) / 2 =
      ((d : ℤ) - (d₁ : ℤ)) / 2 + ((d₁ : ℤ) - (k : ℤ)) / 2 := by
    obtain ⟨a, ha⟩ := heven; obtain ⟨b, hb⟩ := hk₁; omega
  have hsign : (-1 : ℝ) ^ (((d : ℤ) - (k : ℤ)) / 2) * c =
      (-1 : ℝ) ^ (((d₁ : ℤ) - (k : ℤ)) / 2) := by
    rw [← signInt_cast_real, ← signInt_cast_real]
    have hc' : c = (signInt (((d : ℤ) - (d₁ : ℤ)) / 2) : ℝ) := (signInt_cast_real _).symm
    rw [hc', ← Int.cast_mul, hdiv, signInt_add]
    rcases signInt_eq_one_or_neg_one (((d : ℤ) - (d₁ : ℤ)) / 2) with h | h <;> simp [h]
  change 0 < (-1 : ℝ) ^ (((d : ℤ) - (k : ℤ)) / 2) * (c * lefschetzForm g L k x x)
  rw [← mul_assoc, hsign]; exact hHR.hr k hk₁ x hx hx0

private theorem prodMap_pow_apply (L₁ : V →ₗ[ℝ] V) (L₂ : W →ₗ[ℝ] W) (n : ℕ) (x : V × W) :
    ((L₁.prodMap L₂) ^ n) x = ((L₁ ^ n) x.1, (L₂ ^ n) x.2) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
      mul_apply_eq_comp, ih]; rfl

theorem satisfiesHL_prod_iff [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {g₁ : GradedFormSpace V} {g₂ : GradedFormSpace W} {L₁ : V →ₗ[ℝ] V} {L₂ : W →ₗ[ℝ] W} :
    SatisfiesHL (g₁.prod g₂) (L₁.prodMap L₂) ↔ SatisfiesHL g₁ L₁ ∧ SatisfiesHL g₂ L₂ := by
  constructor
  · intro h
    have hnd₁ : g₁.form.Nondegenerate :=
      ⟨fun x hx ↦ congrArg Prod.fst <| h.form_nondegenerate.1 (x, 0) fun y ↦ by
          simp [GradedFormSpace.prod, hx y.1],
       fun x hx ↦ congrArg Prod.fst <| h.form_nondegenerate.2 (x, 0) fun y ↦ by
          simp [GradedFormSpace.prod, hx y.1]⟩
    have hnd₂ : g₂.form.Nondegenerate :=
      ⟨fun x hx ↦ congrArg Prod.snd <| h.form_nondegenerate.1 (0, x) fun y ↦ by
          simp [GradedFormSpace.prod, hx y.2],
       fun x hx ↦ congrArg Prod.snd <| h.form_nondegenerate.2 (0, x) fun y ↦ by
          simp [GradedFormSpace.prod, hx y.2]⟩
    have hL₁ : IsLefschetzOp g₁ L₁ :=
      ⟨fun hx ↦ ((mem_prod_piece_iff g₁ g₂ _ _).mp (h.isLefschetz.deg_two
          ((mem_prod_piece_iff g₁ g₂ _ (_, 0)).mpr ⟨hx, Submodule.zero_mem _⟩))).1,
       fun x y ↦ by simpa [GradedFormSpace.prod] using h.isLefschetz.selfAdj (x, 0) (y, 0)⟩
    have hL₂ : IsLefschetzOp g₂ L₂ :=
      ⟨fun hx ↦ ((mem_prod_piece_iff g₁ g₂ _ _).mp (h.isLefschetz.deg_two
          ((mem_prod_piece_iff g₁ g₂ _ (0, _)).mpr ⟨Submodule.zero_mem _, hx⟩))).2,
       fun x y ↦ by simpa [GradedFormSpace.prod] using h.isLefschetz.selfAdj (0, x) (0, y)⟩
    rw [satisfiesHL_iff_inj_pow hL₁ hnd₁, satisfiesHL_iff_inj_pow hL₂ hnd₂]
    refine ⟨fun k ↦ (injective_iff_map_eq_zero _).mpr fun x hx ↦ Subtype.ext ?_,
      fun k ↦ (injective_iff_map_eq_zero _).mpr fun x hx ↦ Subtype.ext ?_⟩
    · have h0 : lefschetzPow (g₁.prod g₂) (L₁.prodMap L₂) h.isLefschetz k
          ⟨(x.1, 0), (mem_prod_piece_iff g₁ g₂ _ _).mpr ⟨x.2, Submodule.zero_mem _⟩⟩ = 0 :=
        Subtype.ext <| by rw [coe_lefschetzPow, prodMap_pow_apply]
                          exact Prod.ext (congrArg Subtype.val hx) (map_zero _)
      exact congrArg (fun z : (g₁.prod g₂).piece _ ↦ z.1.1)
        ((h.bijective_pow k).1 (h0.trans (map_zero _).symm))
    · have h0 : lefschetzPow (g₁.prod g₂) (L₁.prodMap L₂) h.isLefschetz k
          ⟨(0, x.1), (mem_prod_piece_iff g₁ g₂ _ _).mpr ⟨Submodule.zero_mem _, x.2⟩⟩ = 0 :=
        Subtype.ext <| by rw [coe_lefschetzPow, prodMap_pow_apply]
                          exact Prod.ext (map_zero _) (congrArg Subtype.val hx)
      exact congrArg (fun z : (g₁.prod g₂).piece _ ↦ z.1.2)
        ((h.bijective_pow k).1 (h0.trans (map_zero _).symm))
  · rintro ⟨h₁, h₂⟩
    have hL : IsLefschetzOp (g₁.prod g₂) (L₁.prodMap L₂) :=
      ⟨fun hx ↦ (mem_prod_piece_iff g₁ g₂ _ _).mpr
          ⟨h₁.isLefschetz.deg_two ((mem_prod_piece_iff g₁ g₂ _ _).mp hx).1,
           h₂.isLefschetz.deg_two ((mem_prod_piece_iff g₁ g₂ _ _).mp hx).2⟩,
       fun x y ↦ by
         simp [GradedFormSpace.prod, h₁.isLefschetz.selfAdj, h₂.isLefschetz.selfAdj]⟩
    rw [satisfiesHL_iff_inj_pow hL
      (prodBilinForm_nondegenerate h₁.form_nondegenerate h₂.form_nondegenerate)]
    intro k; refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
    have hval := congrArg Subtype.val hx
    rw [coe_lefschetzPow, prodMap_pow_apply] at hval
    have hmem := (mem_prod_piece_iff g₁ g₂ _ _).mp x.2
    have h1 : (⟨x.1.1, hmem.1⟩ : g₁.piece (-(k : ℤ))) = 0 :=
      (h₁.bijective_pow k).1 (Subtype.ext <| by
        change (L₁ ^ k) x.1.1 = (L₁ ^ k) 0; rw [map_zero]; exact congrArg Prod.fst hval)
    have h2 : (⟨x.1.2, hmem.2⟩ : g₂.piece (-(k : ℤ))) = 0 :=
      (h₂.bijective_pow k).1 (Subtype.ext <| by
        change (L₂ ^ k) x.1.2 = (L₂ ^ k) 0; rw [map_zero]; exact congrArg Prod.snd hval)
    exact Subtype.ext (Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2))

theorem satisfiesHR_prod_iff [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {g₁ : GradedFormSpace V} {g₂ : GradedFormSpace W} {d : ℕ}
    {L₁ : V →ₗ[ℝ] V} {L₂ : W →ₗ[ℝ] W} :
    SatisfiesHR (g₁.prod g₂) d (L₁.prodMap L₂) ↔ SatisfiesHR g₁ d L₁ ∧ SatisfiesHR g₂ d L₂ := by
  constructor
  · intro h
    obtain ⟨hHL₁, hHL₂⟩ := satisfiesHL_prod_iff.mp h.hl
    refine ⟨⟨fun m hm ↦ (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_, hHL₁,
        fun k hk x hx hx0 ↦ ?_⟩,
      ⟨fun m hm ↦ (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_, hHL₂,
        fun k hk x hx hx0 ↦ ?_⟩⟩
    · have hmem : (x, (0 : W)) ∈ (g₁.prod g₂).piece m :=
        (mem_prod_piece_iff g₁ g₂ _ _).mpr ⟨hx, Submodule.zero_mem _⟩
      rw [h.parity m hm, Submodule.mem_bot] at hmem; exact congrArg Prod.fst hmem
    · let z : (g₁.prod g₂).piece (-(k : ℤ)) :=
        ⟨(x.1, 0), (mem_prod_piece_iff g₁ g₂ _ _).mpr ⟨x.2, Submodule.zero_mem _⟩⟩
      have hz_prim : z ∈ primitiveSubspace (g₁.prod g₂) (L₁.prodMap L₂) k := by
        rw [mem_primitiveSubspace_iff, prodMap_pow_apply]; exact Prod.ext hx (map_zero _)
      have hz0 : z ≠ 0 :=
        fun h0 ↦ hx0 (Subtype.ext (congrArg (fun w : (g₁.prod g₂).piece _ ↦ w.1.1) h0))
      have hgt := h.hr k hk z hz_prim hz0
      rw [lefschetzForm_apply] at hgt ⊢
      simpa [z, GradedFormSpace.prod, prodMap_pow_apply] using hgt
    · have hmem : ((0 : V), x) ∈ (g₁.prod g₂).piece m :=
        (mem_prod_piece_iff g₁ g₂ _ _).mpr ⟨Submodule.zero_mem _, hx⟩
      rw [h.parity m hm, Submodule.mem_bot] at hmem; exact congrArg Prod.snd hmem
    · let z : (g₁.prod g₂).piece (-(k : ℤ)) :=
        ⟨(0, x.1), (mem_prod_piece_iff g₁ g₂ _ _).mpr ⟨Submodule.zero_mem _, x.2⟩⟩
      have hz_prim : z ∈ primitiveSubspace (g₁.prod g₂) (L₁.prodMap L₂) k := by
        rw [mem_primitiveSubspace_iff, prodMap_pow_apply]; exact Prod.ext (map_zero _) hx
      have hz0 : z ≠ 0 :=
        fun h0 ↦ hx0 (Subtype.ext (congrArg (fun w : (g₁.prod g₂).piece _ ↦ w.1.2) h0))
      have hgt := h.hr k hk z hz_prim hz0
      rw [lefschetzForm_apply] at hgt ⊢
      simpa [z, GradedFormSpace.prod, prodMap_pow_apply] using hgt
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun m hm ↦ (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_,
      satisfiesHL_prod_iff.mpr ⟨h₁.hl, h₂.hl⟩, fun k hk x hx hx0 ↦ ?_⟩
    · have hmem := (mem_prod_piece_iff g₁ g₂ m x).mp hx
      have h1 := hmem.1; rw [h₁.parity m hm, Submodule.mem_bot] at h1
      have h2 := hmem.2; rw [h₂.parity m hm, Submodule.mem_bot] at h2
      exact Prod.ext h1 h2
    · have hmem := (mem_prod_piece_iff g₁ g₂ _ _).mp x.2
      let x₁ : g₁.piece (-(k : ℤ)) := ⟨x.1.1, hmem.1⟩
      let x₂ : g₂.piece (-(k : ℤ)) := ⟨x.1.2, hmem.2⟩
      rw [mem_primitiveSubspace_iff, prodMap_pow_apply] at hx
      have hval : lefschetzForm (g₁.prod g₂) (L₁.prodMap L₂) k x x =
          lefschetzForm g₁ L₁ k x₁ x₁ + lefschetzForm g₂ L₂ k x₂ x₂ := by
        rw [lefschetzForm_apply, lefschetzForm_apply, lefschetzForm_apply, prodMap_pow_apply]
        rfl
      rw [hval, mul_add]
      by_cases h10 : x₁ = 0
      · have h20 : x₂ ≠ 0 := fun h20 ↦ hx0 <| Subtype.ext <|
          Prod.ext (congrArg Subtype.val h10) (congrArg Subtype.val h20)
        simp only [h10, map_zero, mul_zero, zero_add]
        exact h₂.hr k hk x₂ (congrArg Prod.snd hx) h20
      · have hgt₁ := h₁.hr k hk x₁ (congrArg Prod.fst hx) h10
        by_cases h20 : x₂ = 0
        · simp only [h20, map_zero, mul_zero, add_zero]; exact hgt₁
        · linarith [h₂.hr k hk x₂ (congrArg Prod.snd hx) h20]

theorem satisfiesHR_prod_signed [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {g₁ : GradedFormSpace V} {g₂ : GradedFormSpace W} {d₁ d₂ d : ℕ}
    {L₁ : V →ₗ[ℝ] V} {L₂ : W →ₗ[ℝ] W}
    (h₁ : SatisfiesHR g₁ d₁ L₁) (h₂ : SatisfiesHR g₂ d₂ L₂)
    (he₁ : Even ((d : ℤ) - (d₁ : ℤ))) (he₂ : Even ((d : ℤ) - (d₂ : ℤ))) :
    SatisfiesHR ((g₁.scaleForm ((-1 : ℝ) ^ (((d : ℤ) - (d₁ : ℤ)) / 2))).prod
      (g₂.scaleForm ((-1 : ℝ) ^ (((d : ℤ) - (d₂ : ℤ)) / 2)))) d (L₁.prodMap L₂) :=
  satisfiesHR_prod_iff.mpr ⟨satisfiesHR_scaleForm_sign h₁ he₁, satisfiesHR_scaleForm_sign h₂ he₂⟩

/-- **Orthogonal summand inheritance**: if `V` splits as a graded `form`-orthogonal `L`-invariant
direct sum `U ⊕ W` and `SatisfiesHR g d L` holds, then `g.submodule U hU` satisfies `SatisfiesHR`
at degree `d`. -/
theorem satisfiesHR_submodule_of_isCompl [FiniteDimensional ℝ V] {g : GradedFormSpace V} {d : ℕ}
    {L : V →ₗ[ℝ] V} (hHR : SatisfiesHR g d L) {U W' : Submodule ℝ V}
    (hU : DirectSum.SetLike.IsHomogeneous g.grading.piece U)
    (hW : DirectSum.SetLike.IsHomogeneous g.grading.piece W')
    (hcompl : IsCompl U W') (hortho : ∀ u ∈ U, ∀ w ∈ W', g.form u w = 0)
    (hLU : ∀ u ∈ U, L u ∈ U) (hLW : ∀ w ∈ W', L w ∈ W') :
    SatisfiesHR (g.submodule U hU) d (L.restrict hLU) := by
  let gU := g.submodule U hU; let gW := g.submodule W' hW
  let e : (U × W') ≃ₗ[ℝ] V := Submodule.prodEquivOfIsCompl U W' hcompl
  have hdeg : ∀ (k : ℤ) (x : U × W'), e x ∈ g.piece k ↔ x ∈ (gU.prod gW).piece k := by
    intro k x; rw [mem_prod_piece_iff]
    change (x.1 : V) + (x.2 : V) ∈ g.piece k ↔
      x.1 ∈ (g.grading.submodule U hU).piece k ∧ x.2 ∈ (g.grading.submodule W' hW).piece k
    rw [TauCeti.InternalGrading.mem_submodule_piece, TauCeti.InternalGrading.mem_submodule_piece]
    refine ⟨fun hx ↦ ?_, fun ⟨h1, h2⟩ ↦ Submodule.add_mem _ h1 h2⟩
    have h0 : ∀ p, p ≠ k → (DirectSum.decompose g.grading.piece (x.1 : V) p : V) = 0 ∧
        (DirectSum.decompose g.grading.piece (x.2 : V) p : V) = 0 := fun p hp ↦ by
      have hsum : (DirectSum.decompose g.grading.piece (x.1 : V) p : V) +
          (DirectSum.decompose g.grading.piece (x.2 : V) p : V) = 0 := by
        have hdec := DirectSum.decompose_of_mem_ne g.grading.piece hx hp.symm
        rwa [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add] at hdec
      have hin : (DirectSum.decompose g.grading.piece (x.1 : V) p : V) ∈ U ⊓ W' :=
        ⟨hU p x.1.2, (eq_neg_of_add_eq_zero_left hsum) ▸ W'.neg_mem (hW p x.2.2)⟩
      rw [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hin
      exact ⟨hin, by rwa [hin, zero_add] at hsum⟩
    classical
    refine ⟨?_, ?_⟩
    · rw [← DirectSum.sum_support_decompose g.grading.piece (x.1 : V)]
      refine Submodule.sum_mem _ fun p _ ↦ ?_
      by_cases hp : p = k
      · subst hp; exact (DirectSum.decompose g.grading.piece (x.1 : V) p).2
      · rw [(h0 p hp).1]; exact Submodule.zero_mem _
    · rw [← DirectSum.sum_support_decompose g.grading.piece (x.2 : V)]
      refine Submodule.sum_mem _ fun p _ ↦ ?_
      by_cases hp : p = k
      · subst hp; exact (DirectSum.decompose g.grading.piece (x.2 : V) p).2
      · rw [(h0 p hp).2]; exact Submodule.zero_mem _
  have hform : ∀ x y : U × W', g.form (e x) (e y) = (gU.prod gW).form x y := fun x y ↦ by
    change g.form ((x.1 : V) + (x.2 : V)) ((y.1 : V) + (y.2 : V)) =
      g.form x.1 y.1 + g.form x.2 y.2
    simp only [map_add, LinearMap.add_apply, hortho x.1 x.1.2 y.2 y.2.2,
      g.form_symm x.2 y.1, hortho y.1 y.1.2 x.2 x.2.2, add_zero, zero_add]
  have hinter : ∀ x : U × W', e (((L.restrict hLU).prodMap (L.restrict hLW)) x) = L (e x) :=
    fun x ↦ by change L (x.1 : V) + L (x.2 : V) = L ((x.1 : V) + (x.2 : V)); rw [map_add]
  exact (satisfiesHR_prod_iff.mp ((satisfiesHR_of_equiv e hdeg hform hinter).mpr hHR)).1

/-! ### The Perturbation Lemma for `V(1) ⊕ V(-1)` -/

section Perturbation

/-- The shifted double space `V(1) ⊕ V(-1)` on `V × V` with hyperbolic degree-`0` form. -/
noncomputable def frobRightSpace (g : GradedFormSpace V) : GradedFormSpace (V × V) where
  grading := (g.grading.shift 1).prod (g.grading.shift (-1))
  form := hyperbolicBilinForm g.form
  form_symm x y := by
    simp only [hyperbolicBilinForm_apply, g.form_symm x.1 y.2, g.form_symm x.2 y.1, add_comm]
  form_deg_zero {p q x y} hx hy hpq := by
    rw [TauCeti.InternalGrading.prod_piece] at hx hy
    simp only [TauCeti.InternalGrading.shift_piece] at hx hy
    simp only [hyperbolicBilinForm_apply, g.form_deg_zero hx.1 hy.2 (by omega),
      g.form_deg_zero hx.2 hy.1 (by omega), add_zero]

theorem mem_frobRightSpace_piece_iff (g : GradedFormSpace V) (m : ℤ) (x : V × V) :
    x ∈ (frobRightSpace g).piece m ↔ x.1 ∈ g.piece (m + 1) ∧ x.2 ∈ g.piece (m - 1) := by
  change x ∈ ((g.grading.shift 1).prod (g.grading.shift (-1))).piece m ↔ _
  rw [TauCeti.InternalGrading.prod_piece]
  simp only [TauCeti.InternalGrading.shift_piece, sub_eq_add_neg]; exact Iff.rfl

/-- Canonical equivalence `(frobRightSpace g).piece m ≃ₗ[ℝ] g.piece (m + 1) × g.piece (m - 1)`. -/
def frobRightPieceEquiv (g : GradedFormSpace V) (m : ℤ) :
    (frobRightSpace g).piece m ≃ₗ[ℝ] g.piece (m + 1) × g.piece (m - 1) where
  toFun w := (⟨w.1.1, ((mem_frobRightSpace_piece_iff g m w.1).mp w.2).1⟩,
              ⟨w.1.2, ((mem_frobRightSpace_piece_iff g m w.1).mp w.2).2⟩)
  invFun p := ⟨(p.1.1, p.2.1), (mem_frobRightSpace_piece_iff g m (p.1.1, p.2.1)).mpr ⟨p.1.2, p.2.2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The perturbed Lefschetz operator `L_ε(a, b) = (L₀ a + ε • Q b, L₀ b + ε • a)` on `V × V`. -/
def frobRightPerturbOp (L₀ Q : V →ₗ[ℝ] V) (ε : ℝ) : V × V →ₗ[ℝ] V × V where
  toFun x := (L₀ x.1 + ε • Q x.2, L₀ x.2 + ε • x.1)
  map_add' x y := Prod.ext (by simp only [Prod.fst_add, Prod.snd_add, map_add, smul_add]; abel)
    (by simp only [Prod.fst_add, Prod.snd_add, map_add, smul_add]; abel)
  map_smul' c x := Prod.ext
    (by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, RingHom.id_apply]
        rw [smul_comm])
    (by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, RingHom.id_apply]
        rw [smul_comm])

@[simp] theorem frobRightPerturbOp_apply (L₀ Q : V →ₗ[ℝ] V) (ε : ℝ) (a b : V) :
    frobRightPerturbOp L₀ Q ε (a, b) = (L₀ a + ε • Q b, L₀ b + ε • a) := rfl

theorem isLefschetzOp_frobRightPerturbOp {g : GradedFormSpace V} {L₀ Q : V →ₗ[ℝ] V}
    (hL₀ : IsLefschetzOp g L₀)
    (hQdeg : ∀ {k : ℤ} {x : V}, x ∈ g.piece k → Q x ∈ g.piece (k + 4))
    (hQadj : ∀ x y : V, g.form (Q x) y = g.form x (Q y)) (ε : ℝ) :
    IsLefschetzOp (frobRightSpace g) (frobRightPerturbOp L₀ Q ε) := by
  refine ⟨fun {m x} hx ↦ ?_, fun x y ↦ ?_⟩
  · rw [mem_frobRightSpace_piece_iff] at hx ⊢
    refine ⟨Submodule.add_mem _ ?_ (Submodule.smul_mem _ ε ?_),
      Submodule.add_mem _ ?_ (Submodule.smul_mem _ ε ?_)⟩
    · have h := hL₀.deg_two hx.1; rwa [show m + 1 + 2 = m + 2 + 1 by omega] at h
    · have h := hQdeg hx.2; rwa [show m - 1 + 4 = m + 2 + 1 by omega] at h
    · have h := hL₀.deg_two hx.2; rwa [show m - 1 + 2 = m + 2 - 1 by omega] at h
    · have h := hx.1; rwa [show m + 1 = m + 2 - 1 by omega] at h
  · change g.form (L₀ x.1 + ε • Q x.2) y.2 + g.form (L₀ x.2 + ε • x.1) y.1 =
      g.form x.1 (L₀ y.2 + ε • y.1) + g.form x.2 (L₀ y.1 + ε • Q y.2)
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      hL₀.selfAdj, hQadj]; ring

private def perturbRem (L₀ Q : V →ₗ[ℝ] V) :
    ℕ → ℝ → (V →ₗ[ℝ] V) × (V →ₗ[ℝ] V) × (V →ₗ[ℝ] V) × (V →ₗ[ℝ] V)
  | 0, _ => (0, 0, Q, 0)
  | n + 1, ε =>
    let r := perturbRem L₀ Q n ε
    (L₀.comp r.1 + ((n + 1 : ℕ) : ℝ) • (Q.comp (L₀ ^ n)) + (ε ^ 2) • (Q.comp r.2.1),
     L₀.comp r.2.1 + r.1,
     L₀.comp r.2.2.1 + Q.comp (L₀ ^ (n + 1)) + (ε ^ 2) • (Q.comp r.2.2.2),
     L₀.comp r.2.2.2 + r.2.2.1)

private theorem frobRightPerturbOp_pow_succ_decomp (L₀ Q : V →ₗ[ℝ] V) (n : ℕ) (ε : ℝ) :
    let r := perturbRem L₀ Q n ε
    (∀ a : V, ((frobRightPerturbOp L₀ Q ε) ^ (n + 1)) (a, 0) =
      ((L₀ ^ (n + 1)) a + (ε ^ 2) • r.1 a,
       ((n + 1 : ℕ) : ℝ) • ε • (L₀ ^ n) a + (ε ^ 3) • r.2.1 a)) ∧
    (∀ b : V, ((frobRightPerturbOp L₀ Q ε) ^ (n + 1)) (0, b) =
      (ε • r.2.2.1 b, (L₀ ^ (n + 1)) b + (ε ^ 2) • r.2.2.2 b)) := by
  induction n with
  | zero =>
    refine ⟨fun a ↦ ?_, fun b ↦ ?_⟩ <;> simp [perturbRem]
  | succ n ih =>
    rcases ih with ⟨ih1, ih2⟩
    refine ⟨fun a ↦ ?_, fun b ↦ ?_⟩
    · rw [pow_succ', mul_apply_eq_comp, ih1 a, frobRightPerturbOp_apply]
      refine Prod.ext ?_ ?_
      · rw [pow_succ' L₀ (n + 1), mul_apply_eq_comp]
        simp only [perturbRem, map_add, map_smul, LinearMap.add_apply, LinearMap.comp_apply,
          LinearMap.smul_apply, smul_add, smul_smul]
        rw [show ε * (((n + 1 : ℕ) : ℝ) * ε) = ε ^ 2 * ((n + 1 : ℕ) : ℝ) by ring,
            show ε * ε ^ 3 = ε ^ 2 * ε ^ 2 by ring]; abel
      · rw [pow_succ' L₀ n, mul_apply_eq_comp]
        simp only [perturbRem, map_add, map_smul, LinearMap.add_apply, LinearMap.comp_apply,
          smul_add, smul_smul, Nat.cast_add, Nat.cast_one]
        rw [show ε * ε ^ 2 = ε ^ 3 by ring,
            show (((n : ℝ) + 1) + 1) * ε = ((n : ℝ) + 1) * ε + ε by ring, add_smul]; abel
    · rw [pow_succ', mul_apply_eq_comp, ih2 b, frobRightPerturbOp_apply]
      refine Prod.ext ?_ ?_
      · rw [pow_succ' L₀ (n + 1), mul_apply_eq_comp]
        simp only [perturbRem, map_add, map_smul, LinearMap.add_apply, LinearMap.comp_apply,
          LinearMap.smul_apply, smul_add, smul_smul]
        rw [show ε * ε ^ 2 = ε * ε ^ 2 from rfl]; abel
      · rw [pow_succ' L₀ (n + 1), mul_apply_eq_comp]
        simp only [perturbRem, map_add, map_smul, LinearMap.add_apply, LinearMap.comp_apply,
          smul_add, smul_smul]
        rw [show ε * ε = ε ^ 2 by ring]; abel

private theorem continuous_perturbRem (L₀ Q : V →ₗ[ℝ] V) (n : ℕ) :
    ∀ (φ : Module.Dual ℝ V) (x : V),
      Continuous (fun ε ↦ φ ((perturbRem L₀ Q n ε).1 x)) ∧
      Continuous (fun ε ↦ φ ((perturbRem L₀ Q n ε).2.1 x)) ∧
      Continuous (fun ε ↦ φ ((perturbRem L₀ Q n ε).2.2.1 x)) ∧
      Continuous (fun ε ↦ φ ((perturbRem L₀ Q n ε).2.2.2 x)) := by
  induction n with
  | zero =>
    intro φ x
    simp only [perturbRem]
    exact ⟨continuous_const, continuous_const, continuous_const, continuous_const⟩
  | succ n ih =>
    intro φ x
    have h1 := ih (φ.comp L₀) x; have h2 := ih (φ.comp Q) x; have h3 := ih φ x
    simp only [perturbRem, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      map_add, map_smul, smul_eq_mul]
    exact ⟨(h1.1.add continuous_const).add ((continuous_pow 2).mul h2.2.1), h1.2.1.add h3.1,
      (h1.2.2.1.add continuous_const).add ((continuous_pow 2).mul h2.2.2.2), h1.2.2.2.add h3.2.2.1⟩

private theorem frobRightPerturb_zero [FiniteDimensional ℝ V] {g : GradedFormSpace V}
    {L₀ Q : V →ₗ[ℝ] V} (hHL₀ : SatisfiesHL g L₀) (ε : ℝ) :
    (lefschetzForm (frobRightSpace g) (frobRightPerturbOp L₀ Q ε) 0).Nondegenerate ∧
      signature (lefschetzForm (frobRightSpace g) (frobRightPerturbOp L₀ Q ε) 0) = 0 := by
  let gW := frobRightSpace g
  let F₀ := lefschetzForm gW (frobRightPerturbOp L₀ Q ε) 0
  have hsym : ∀ x y : gW.piece 0, F₀ x y = F₀ y x := fun x y ↦ gW.form_symm x.1 y.1
  have hnd : F₀.Nondegenerate := by
    have hndW := hyperbolicBilinForm_nondegenerate hHL₀.form_nondegenerate
    refine nondegenerate_of_ker_eq_bot hsym ((Submodule.eq_bot_iff _).mpr fun x hx ↦ Subtype.ext ?_)
    refine eq_zero_of_form_piece_eq_zero hndW x.2 fun y hy ↦ ?_
    have h0 := congrArg (fun f : gW.piece 0 →ₗ[ℝ] ℝ ↦ f ⟨y, by simpa using hy⟩) hx
    change gW.form ((frobRightPerturbOp L₀ Q ε ^ 0) x.1) y = 0 at h0
    simpa [pow_zero] using h0
  let I : Submodule ℝ (gW.piece 0) :=
    { carrier := {x : gW.piece 0 | x.1.2 = 0}
      zero_mem' := rfl
      add_mem' := fun hx hy ↦ by change _ + _ = 0; rw [hx, hy, add_zero]
      smul_mem' := fun c _ hx ↦ by change c • _ = 0; rw [hx, smul_zero] }
  let eI : g.piece 1 ≃ₗ[ℝ] I :=
    { toFun := fun a ↦ ⟨⟨(a.1, 0), (mem_frobRightSpace_piece_iff g 0 _).mpr
        ⟨a.2, Submodule.zero_mem _⟩⟩, rfl⟩
      invFun := fun x ↦ ⟨x.1.1.1, ((mem_frobRightSpace_piece_iff g 0 _).mp x.1.2).1⟩
      map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext (Prod.ext rfl (add_zero _).symm))
      map_smul' := fun _ _ ↦ Subtype.ext (Subtype.ext (Prod.ext rfl (smul_zero _).symm))
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ Subtype.ext (Subtype.ext (Prod.ext rfl x.2.symm)) }
  have hdim : 2 * Module.finrank ℝ I = Module.finrank ℝ (gW.piece 0) := by
    rw [← eI.finrank_eq, (frobRightPieceEquiv g 0).finrank_eq, Module.finrank_prod,
      show (0 : ℤ) + 1 = 1 by omega, show (0 : ℤ) - 1 = -1 by omega,
      finrank_piece_neg_eq hHL₀.form_nondegenerate 1]
    omega
  exact ⟨hnd, signature_eq_zero_of_totally_isotropic hsym hnd
    (fun x hx ↦ by change g.form x.1.1 x.1.2 + g.form x.1.2 x.1.1 = 0; rw [hx]; simp) hdim⟩

private def perturbModelForm (g : GradedFormSpace V) (L₀ Q : V →ₗ[ℝ] V) (n : ℕ) (t : ℝ) :
    BilinForm ℝ (primitiveSubspace g L₀ n ×
      (g.piece (-((n + 2 : ℕ) : ℤ)) × g.piece (-((n + 2 : ℕ) : ℤ)))) :=
  let r := perturbRem L₀ Q n (t ^ 2)
  LinearMap.mk₂ ℝ
    (fun x y ↦
      ((n + 1 : ℕ) : ℝ) * g.form ((L₀ ^ n) (x.1.1 : V)) (y.1.1 : V)
      + g.form ((L₀ ^ (n + 2)) (x.2.1 : V)) (y.2.2 : V)
      + g.form ((L₀ ^ (n + 2)) (x.2.2 : V)) (y.2.1 : V)
      + t ^ 2 * (((n + 1 : ℕ) : ℝ) * g.form ((L₀ ^ (n + 1)) (x.2.1 : V)) (L₀ (y.2.1 : V))
          + g.form (r.2.2.1 (x.2.2 : V)) (y.2.2 : V))
      + t ^ 3 * (g.form (r.1 (x.1.1 : V)) (y.2.2 : V) + g.form (r.2.2.2 (x.2.2 : V)) (y.1.1 : V))
      + t ^ 4 * (g.form (r.2.1 (x.1.1 : V)) (y.1.1 : V)
          + g.form (r.1 (L₀ (x.2.1 : V))) (y.2.2 : V)
          + g.form (r.2.2.2 (x.2.2 : V)) (L₀ (y.2.1 : V)))
      + t ^ 5 * (g.form (r.2.1 (L₀ (x.2.1 : V))) (y.1.1 : V)
          + g.form (r.2.1 (x.1.1 : V)) (L₀ (y.2.1 : V)))
      + t ^ 6 * g.form (r.2.1 (L₀ (x.2.1 : V))) (L₀ (y.2.1 : V)))
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add,
      LinearMap.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, map_smul,
      LinearMap.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, map_smul,
      smul_eq_mul]; ring)

private theorem frobRightPerturb_succ_eventually [FiniteDimensional ℝ V] {g : GradedFormSpace V}
    {L₀ Q : V →ₗ[ℝ] V} (hHL₀ : SatisfiesHL g L₀)
    (hQdeg : ∀ {k : ℤ} {x : V}, x ∈ g.piece k → Q x ∈ g.piece (k + 4))
    (hQadj : ∀ x y : V, g.form (Q x) y = g.form x (Q y)) (n : ℕ) :
    ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ →
      (lefschetzForm (frobRightSpace g) (frobRightPerturbOp L₀ Q (t ^ 2)) (n + 1)).Nondegenerate ∧
      signature (lefschetzForm (frobRightSpace g) (frobRightPerturbOp L₀ Q (t ^ 2)) (n + 1)) =
        signature ((lefschetzForm g L₀ n).restrict (primitiveSubspace g L₀ n)) := by
  let gW := frobRightSpace g
  let E := primitiveSubspace g L₀ n ×
    (g.piece (-((n + 2 : ℕ) : ℤ)) × g.piece (-((n + 2 : ℕ) : ℤ)))
  let M : ℝ → BilinForm ℝ E := perturbModelForm g L₀ Q n
  let eDecomp : (primitiveSubspace g L₀ n × g.piece (-((n + 2 : ℕ) : ℤ))) ≃ₗ[ℝ]
      g.piece (-(n : ℤ)) :=
    (LinearEquiv.prodCongr (LinearEquiv.refl ℝ _)
      (LinearEquiv.ofInjective (lefschetzStepNeg g L₀ hHL₀.isLefschetz n)
        (hHL₀.lefschetzStepNeg_injective n))).trans
      (Submodule.prodEquivOfIsCompl _ _ (hHL₀.isCompl_primitive_range n))
  have h1 : -(n : ℤ) = -((n + 1 : ℕ) : ℤ) + 1 := by push_cast; omega
  have h2 : -((n + 2 : ℕ) : ℤ) = -((n + 1 : ℕ) : ℤ) - 1 := by push_cast; omega
  let eW : (g.piece (-(n : ℤ)) × g.piece (-((n + 2 : ℕ) : ℤ))) ≃ₗ[ℝ]
      gW.piece (-((n + 1 : ℕ) : ℤ)) :=
    (LinearEquiv.prodCongr (LinearEquiv.ofEq _ _ (congrArg g.piece h1))
      (LinearEquiv.ofEq _ _ (congrArg g.piece h2))).trans
      (frobRightPieceEquiv g (-((n + 1 : ℕ) : ℤ))).symm
  let Ψ : ∀ t : ℝ, t ≠ 0 → E ≃ₗ[ℝ] gW.piece (-((n + 1 : ℕ) : ℤ)) := fun t ht ↦
    ((LinearEquiv.prodAssoc ℝ _ _ _).symm.trans
      (LinearEquiv.prodCongr
        ((LinearEquiv.prodCongr (LinearEquiv.smulOfNeZero ℝ _ t⁻¹ (inv_ne_zero ht))
          (LinearEquiv.refl ℝ _)).trans eDecomp)
        (LinearEquiv.refl ℝ _))).trans eW
  have hΨ_val : ∀ (t : ℝ) (ht : t ≠ 0) (x : E),
      ((Ψ t ht x : gW.piece (-((n + 1 : ℕ) : ℤ))) : V × V) =
        (t⁻¹ • (x.1.1 : V) + L₀ (x.2.1 : V), (x.2.2 : V)) := fun _ _ _ ↦ rfl
  have hpull : ∀ (t : ℝ) (ht : t ≠ 0) (x y : E),
      lefschetzForm gW (frobRightPerturbOp L₀ Q (t ^ 2)) (n + 1) (Ψ t ht x) (Ψ t ht y) =
        M t x y := by
    intro t ht x y
    have hdec := frobRightPerturbOp_pow_succ_decomp L₀ Q n (t ^ 2)
    let r := perturbRem L₀ Q n (t ^ 2)
    have hpair : ∀ (a b : V),
        ((frobRightPerturbOp L₀ Q (t ^ 2)) ^ (n + 1)) (a, b) =
          ((L₀ ^ (n + 1)) a + (t ^ 2) ^ 2 • r.1 a + (t ^ 2) • r.2.2.1 b,
           ((n + 1 : ℕ) : ℝ) • (t ^ 2) • (L₀ ^ n) a + ((t ^ 2) ^ 3) • r.2.1 a +
             ((L₀ ^ (n + 1)) b + (t ^ 2) ^ 2 • r.2.2.2 b)) := fun a b ↦ by
      rw [show (a, b) = (a, (0 : V)) + ((0 : V), b) by simp, map_add, hdec.1 a, hdec.2 b]; rfl
    have hp1 : (L₀ ^ (n + 1)) (x.1.1 : V) = 0 := x.1.2
    have hp2 : (L₀ ^ (n + 1)) (y.1.1 : V) = 0 := y.1.2
    have hL := hHL₀.isLefschetz
    have hv1p2 : g.form ((L₀ ^ (n + 1)) (x.2.2 : V)) (y.1.1 : V) = 0 := by
      rw [hL.pow_selfAdj (n + 1), hp2, map_zero]
    have hp1u2 : g.form ((L₀ ^ n) (x.1.1 : V)) (L₀ (y.2.1 : V)) = 0 := by
      rw [← hL.selfAdj, ← mul_apply_eq_comp, ← pow_succ', hp1, map_zero, LinearMap.zero_apply]
    have hu1p2 : g.form ((L₀ ^ (n + 1)) (x.2.1 : V)) (y.1.1 : V) = 0 := by
      rw [hL.pow_selfAdj (n + 1), hp2, map_zero]
    have hLn1 : (L₀ ^ n) (L₀ (x.2.1 : V)) = (L₀ ^ (n + 1)) (x.2.1 : V) := by
      rw [← mul_apply_eq_comp, ← pow_succ]
    have hLn2 : (L₀ ^ (n + 1)) (L₀ (x.2.1 : V)) = (L₀ ^ (n + 2)) (x.2.1 : V) := by
      rw [← mul_apply_eq_comp, ← pow_succ]
    have hLn2v : g.form ((L₀ ^ (n + 1)) (x.2.2 : V)) (L₀ (y.2.1 : V)) =
        g.form ((L₀ ^ (n + 2)) (x.2.2 : V)) (y.2.1 : V) := by
      rw [← hL.selfAdj, ← mul_apply_eq_comp, ← pow_succ']
    simp only [lefschetzForm_apply, hΨ_val, hpair, M, perturbModelForm, LinearMap.mk₂_apply]
    change g.form ((L₀ ^ (n + 1)) (t⁻¹ • (x.1.1 : V) + L₀ (x.2.1 : V)) +
        (t ^ 2) ^ 2 • r.1 (t⁻¹ • (x.1.1 : V) + L₀ (x.2.1 : V)) + (t ^ 2) • r.2.2.1 (x.2.2 : V))
        (y.2.2 : V) +
      g.form (((n + 1 : ℕ) : ℝ) • (t ^ 2) • (L₀ ^ n) (t⁻¹ • (x.1.1 : V) + L₀ (x.2.1 : V)) +
        ((t ^ 2) ^ 3) • r.2.1 (t⁻¹ • (x.1.1 : V) + L₀ (x.2.1 : V)) +
        ((L₀ ^ (n + 1)) (x.2.2 : V) + (t ^ 2) ^ 2 • r.2.2.2 (x.2.2 : V)))
        (t⁻¹ • (y.1.1 : V) + L₀ (y.2.1 : V)) = _
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hp1, hLn1, hLn2, hLn2v, hv1p2, hp1u2, hu1p2, mul_zero, zero_add, add_zero,
      LinearMap.zero_apply, map_zero]
    field_simp [ht]; ring
  have hM0_eq : M 0 = prodBilinForm
      (((n + 1 : ℕ) : ℝ) • (lefschetzForm g L₀ n).restrict (primitiveSubspace g L₀ n))
      (hyperbolicBilinForm (lefschetzForm g L₀ (n + 2))) := by
    refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
    simp only [M, perturbModelForm, LinearMap.mk₂_apply]
    change _ = ((n + 1 : ℕ) : ℝ) * g.form ((L₀ ^ n) (x.1.1 : V)) (y.1.1 : V) +
      (g.form ((L₀ ^ (n + 2)) (x.2.1 : V)) (y.2.2 : V) +
       g.form ((L₀ ^ (n + 2)) (x.2.2 : V)) (y.2.1 : V))
    ring
  have hc_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hnd1 := nondegenerate_smul (hHL₀.primitive_nondegenerate n) hc_pos.ne'
  have hnd2 := hyperbolicBilinForm_nondegenerate (hHL₀.lefschetzForm_nondegenerate (n + 2))
  have hM0_nd : (M 0).Nondegenerate := hM0_eq ▸ prodBilinForm_nondegenerate hnd1 hnd2
  have hM0_sig : signature (M 0) =
      signature ((lefschetzForm g L₀ n).restrict (primitiveSubspace g L₀ n)) := by
    rw [hM0_eq, signature_prodBilinForm
      (fun x y ↦ by simp [lefschetzForm_symm hHL₀.isLefschetz n])
      (fun x y ↦ by simp only [hyperbolicBilinForm_apply,
        lefschetzForm_symm hHL₀.isLefschetz (n + 2), add_comm])
      hnd1 hnd2, signature_smul_pos _ hc_pos,
      signature_hyperbolicBilinForm (lefschetzForm_symm hHL₀.isLefschetz (n + 2))
        (hHL₀.lefschetzForm_nondegenerate (n + 2)), add_zero]
  have hMsym : ∀ t ∈ (Set.univ : Set ℝ), ∀ x y : E, M t x y = M t y x := fun t _ x y ↦ by
    by_cases ht : t = 0
    · subst ht; rw [hM0_eq]
      change ((n + 1 : ℕ) : ℝ) * lefschetzForm g L₀ n x.1.1 y.1.1 +
        (lefschetzForm g L₀ (n + 2) x.2.1 y.2.2 + lefschetzForm g L₀ (n + 2) x.2.2 y.2.1) =
        ((n + 1 : ℕ) : ℝ) * lefschetzForm g L₀ n y.1.1 x.1.1 +
        (lefschetzForm g L₀ (n + 2) y.2.1 x.2.2 + lefschetzForm g L₀ (n + 2) y.2.2 x.2.1)
      rw [lefschetzForm_symm hHL₀.isLefschetz n x.1.1 y.1.1,
        lefschetzForm_symm hHL₀.isLefschetz (n + 2) x.2.1 y.2.2,
        lefschetzForm_symm hHL₀.isLefschetz (n + 2) x.2.2 y.2.1]; ring
    · rw [← hpull t ht x y, ← hpull t ht y x]
      exact lefschetzForm_symm (isLefschetzOp_frobRightPerturbOp hHL₀.isLefschetz hQdeg hQadj _)
        (n + 1) _ _
  have hMcont : ∀ x y : E, ContinuousWithinAt (fun t ↦ M t x y) Set.univ 0 := fun x y ↦ by
    refine Continuous.continuousWithinAt ?_
    have hc2 : Continuous (fun t : ℝ ↦ t ^ 2) := continuous_pow 2
    have c1 := (continuous_perturbRem L₀ Q n (g.form.flip y.2.2.1) x.1.1.1).1.comp hc2
    have c2 := (continuous_perturbRem L₀ Q n (g.form.flip y.2.2.1) (L₀ x.2.1.1)).1.comp hc2
    have c3 := (continuous_perturbRem L₀ Q n (g.form.flip y.1.1.1) x.1.1.1).2.1.comp hc2
    have c4 := (continuous_perturbRem L₀ Q n (g.form.flip y.1.1.1) (L₀ x.2.1.1)).2.1.comp hc2
    have c5 := (continuous_perturbRem L₀ Q n (g.form.flip (L₀ y.2.1.1)) x.1.1.1).2.1.comp hc2
    have c6 := (continuous_perturbRem L₀ Q n (g.form.flip (L₀ y.2.1.1)) (L₀ x.2.1.1)).2.1.comp hc2
    have c7 := (continuous_perturbRem L₀ Q n (g.form.flip y.2.2.1) x.2.2.1).2.2.1.comp hc2
    have c8 := (continuous_perturbRem L₀ Q n (g.form.flip y.1.1.1) x.2.2.1).2.2.2.comp hc2
    have c9 := (continuous_perturbRem L₀ Q n (g.form.flip (L₀ y.2.1.1)) x.2.2.1).2.2.2.comp hc2
    exact (((((((continuous_const.add continuous_const).add continuous_const).add
      ((continuous_pow 2).mul (continuous_const.add c7))).add
      ((continuous_pow 3).mul (c1.add c8))).add
      ((continuous_pow 4).mul ((c3.add c2).add c9))).add
      ((continuous_pow 5).mul (c4.add c5))).add
      ((continuous_pow 6).mul c6))
  have hev := eventually_nondegenerate_and_signature_eq hMsym hMcont (Set.mem_univ 0) hM0_nd
  rw [nhdsWithin_univ, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  refine ⟨δ, hδ_pos, fun t ht0 htδ ↦ ?_⟩
  obtain ⟨hMt_nd, hMt_sig⟩ := hδ (y := t) (by simpa [Real.dist_eq, abs_of_pos ht0] using htδ)
  exact ⟨(nondegenerate_congr (Ψ t ht0.ne') (hpull t ht0.ne')).mp hMt_nd, by
    rw [← signature_congr (Ψ t ht0.ne') (hpull t ht0.ne'), hMt_sig, hM0_sig]⟩

/-- **The Perturbation Lemma**: if `(g, d, L₀)` satisfies Hodge–Riemann and `Q` is degree-`+4`
and `g.form`-self-adjoint, then there exists `ε₀ > 0` such that for all `ε ∈ (0, ε₀)`,
`frobRightSpace g` satisfies `SatisfiesHR` at degree `d + 1` for `frobRightPerturbOp L₀ Q ε`. -/
theorem exists_pos_hodgeRiemann_frobRight_perturb [FiniteDimensional ℝ V] {g : GradedFormSpace V}
    {d : ℕ} {L₀ Q : V →ₗ[ℝ] V} (hHR₀ : SatisfiesHR g d L₀)
    (hQdeg : ∀ {k : ℤ} {x : V}, x ∈ g.piece k → Q x ∈ g.piece (k + 4))
    (hQadj : ∀ x y : V, g.form (Q x) y = g.form x (Q y)) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      SatisfiesHR (frobRightSpace g) (d + 1) (frobRightPerturbOp L₀ Q ε) := by
  classical
  let gW := frobRightSpace g
  let S : Finset ℕ := (gW.grading.finite_piece_ne_bot.image Int.natAbs).toFinset
  let N : ℕ := S.sup id + 1
  have hvanish : ∀ k : ℕ, N ≤ k → gW.piece (-(k : ℤ)) = ⊥ := fun k hk ↦ by
    by_contra hne
    have hmem : k ∈ S := (Set.Finite.mem_toFinset _).mpr ⟨-(k : ℤ), hne, by simp⟩
    have hle : k ≤ S.sup id := Finset.le_sup (f := id) hmem
    omega
  choose δ hδ_pos hδ_prop using fun n ↦ frobRightPerturb_succ_eventually hHR₀.hl hQdeg hQadj n
  have hmin : ∃ t₀ > 0, ∀ n < N, t₀ ≤ δ n := by
    induction N with
    | zero => exact ⟨1, by norm_num, fun _ hn ↦ by omega⟩
    | succ M ih =>
      obtain ⟨t₀, ht₀_pos, ht₀⟩ := ih
      refine ⟨min t₀ (δ M), lt_min ht₀_pos (hδ_pos M), fun n hn ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
      · exact (min_le_left _ _).trans (ht₀ n hlt)
      · exact min_le_right _ _
  obtain ⟨t₀, ht₀_pos, ht₀_le⟩ := hmin
  refine ⟨t₀ ^ 2, sq_pos_of_pos ht₀_pos, fun ε hε ↦ ?_⟩
  let t : ℝ := Real.sqrt ε
  have ht_pos : 0 < t := Real.sqrt_pos.mpr hε.1
  have ht_sq : t ^ 2 = ε := Real.sq_sqrt hε.1.le
  have ht_lt : t < t₀ := by nlinarith [ht_pos, ht₀_pos, ht_sq, hε.2]
  have hLε := isLefschetzOp_frobRightPerturbOp hHR₀.hl.isLefschetz hQdeg hQadj ε
  have hHLε : SatisfiesHL gW (frobRightPerturbOp L₀ Q ε) :=
    (satisfiesHL_iff_nondegenerate_lefschetzForm hLε).mpr
      ⟨hyperbolicBilinForm_nondegenerate hHR₀.hl.form_nondegenerate, fun k ↦ by
        cases k with
        | zero => exact (frobRightPerturb_zero hHR₀.hl ε).1
        | succ n =>
          by_cases hn : n < N
          · rw [← ht_sq]; exact (hδ_prop n t ht_pos (lt_of_lt_of_le ht_lt (ht₀_le n hn))).1
          · have hbot := hvanish (n + 1) (by omega)
            have _ : Subsingleton (gW.piece (-((n + 1 : ℕ) : ℤ))) := by rw [hbot]; infer_instance
            exact ⟨fun x _ ↦ Subsingleton.elim x 0, fun x _ ↦ Subsingleton.elim x 0⟩⟩
  have hFk_sig_succ : ∀ n : ℕ,
      signature (lefschetzForm gW (frobRightPerturbOp L₀ Q ε) (n + 1)) =
        signature ((lefschetzForm g L₀ n).restrict (primitiveSubspace g L₀ n)) := fun n ↦ by
    by_cases hn : n < N
    · rw [← ht_sq]; exact (hδ_prop n t ht_pos (lt_of_lt_of_le ht_lt (ht₀_le n hn))).2
    · have hbotW := hvanish (n + 1) (by omega)
      have hbotV : g.piece (-(n : ℤ)) = ⊥ := (Submodule.eq_bot_iff _).mpr fun a ha ↦ by
        have hmem : (a, (0 : V)) ∈ gW.piece (-((n + 1 : ℕ) : ℤ)) :=
          (mem_frobRightSpace_piece_iff g _ _).mpr
            ⟨by rwa [show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by push_cast; omega],
             Submodule.zero_mem _⟩
        rw [hbotW, Submodule.mem_bot] at hmem; exact congrArg Prod.fst hmem
      have hdimV : Module.finrank ℝ (g.piece (-(n : ℤ))) = 0 := by rw [hbotV, finrank_bot]
      have hdimP : Module.finrank ℝ (primitiveSubspace g L₀ n) = 0 := by
        have hle := Submodule.finrank_le (primitiveSubspace g L₀ n); omega
      rw [signature_eq_zero_of_finrank_zero _ (by rw [hbotW, finrank_bot]),
        signature_eq_zero_of_finrank_zero _ hdimP]
  have hdim_W_succ : ∀ n : ℕ, Module.finrank ℝ (gW.piece (-((n + 1 : ℕ) : ℤ))) =
      Module.finrank ℝ (g.piece (-(n : ℤ))) + Module.finrank ℝ (g.piece (-((n + 2 : ℕ) : ℤ))) :=
    fun n ↦ by
      rw [(frobRightPieceEquiv g (-((n + 1 : ℕ) : ℤ))).finrank_eq, Module.finrank_prod,
        show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by push_cast; omega,
        show -((n + 1 : ℕ) : ℤ) - 1 = -((n + 2 : ℕ) : ℤ) by push_cast; omega]
  have hdim_W_zero : Module.finrank ℝ (gW.piece 0) = 2 * Module.finrank ℝ (g.piece (-1)) := by
    rw [(frobRightPieceEquiv g 0).finrank_eq, Module.finrank_prod, show (0 : ℤ) + 1 = 1 by omega,
      show (0 : ℤ) - 1 = -1 by omega, ← finrank_piece_neg_eq hHR₀.hl.form_nondegenerate 1]; omega
  have hparity : ∀ m : ℤ, ¬ Even (m - ((d + 1 : ℕ) : ℤ)) → gW.piece m = ⊥ := fun m hm ↦
    (Submodule.eq_bot_iff _).mpr fun x hx ↦ by
      rw [mem_frobRightSpace_piece_iff] at hx
      have h1 := hx.1; rw [hHR₀.parity _ (fun ⟨a, ha⟩ ↦ hm ⟨a - 1, by push_cast; omega⟩),
        Submodule.mem_bot] at h1
      have h2 := hx.2; rw [hHR₀.parity _ (fun ⟨a, ha⟩ ↦ hm ⟨a, by push_cast; omega⟩),
        Submodule.mem_bot] at h2
      exact Prod.ext h1 h2
  refine ⟨hparity, hHLε, fun k hk ↦ ?_⟩
  rw [hHLε.hr_at_iff_signature (d + 1) k]
  have hrec := hHLε.signature_lefschetzForm_eq_add k; have hdimP := hHLε.finrank_primitive_add k
  cases k with
  | zero =>
    have hsig0 := (frobRightPerturb_zero (Q := Q) hHR₀.hl ε).2; have hsig2 := hFk_sig_succ 1
    have hk1 : Even ((d : ℤ) - (1 : ℕ)) := by
      obtain ⟨a, ha⟩ := hk; exact ⟨a - 1, by push_cast at ha ⊢; omega⟩
    have hHR_1 := (hHR₀.hl.hr_at_iff_signature d 1).mp (hHR₀.hr 1 hk1)
    have hdimV1 := hHR₀.hl.finrank_primitive_add 1; have hdimW2 := hdim_W_succ 1
    have hsign_eq : signInt (((d : ℤ) - (1 : ℕ)) / 2) =
        -signInt ((((d + 1 : ℕ) : ℤ) - (0 : ℕ)) / 2) := by
      rw [show ((d : ℤ) - (1 : ℕ)) / 2 = (((d + 1 : ℕ) : ℤ) - (0 : ℕ)) / 2 - 1 by
        obtain ⟨a, ha⟩ := hk; push_cast at ha ⊢; omega, signInt_sub_one]
    have hdimP_eq : (Module.finrank ℝ (primitiveSubspace gW (frobRightPerturbOp L₀ Q ε) 0) : ℤ) =
        (Module.finrank ℝ (primitiveSubspace g L₀ 1) : ℤ) := by
      have hW0 : Module.finrank ℝ (gW.piece 0) =
          2 * Module.finrank ℝ (g.piece (-((1 : ℕ) : ℤ))) := by simpa using hdim_W_zero
      change Module.finrank ℝ (primitiveSubspace gW (frobRightPerturbOp L₀ Q ε) 0) +
        Module.finrank ℝ (gW.piece (-((1 + 1 : ℕ) : ℤ))) = Module.finrank ℝ (gW.piece 0) at hdimP
      omega
    rw [hdimP_eq]; rw [hsig0, hsig2, hHR_1, hsign_eq] at hrec; linarith
  | succ n =>
    have h3 : n + 1 + 2 = n + 2 + 1 := by omega
    rw [h3] at hrec hdimP
    have hsig_k := hFk_sig_succ n; have hsig_k2 := hFk_sig_succ (n + 2)
    have hkn : Even ((d : ℤ) - (n : ℤ)) := by
      obtain ⟨a, ha⟩ := hk; exact ⟨a, by push_cast at ha ⊢; omega⟩
    have hkn2 : Even ((d : ℤ) - ((n + 2 : ℕ) : ℤ)) := by
      obtain ⟨a, ha⟩ := hkn; exact ⟨a - 1, by push_cast; omega⟩
    have hHR_n := (hHR₀.hl.hr_at_iff_signature d n).mp (hHR₀.hr n hkn)
    have hHR_n2 := (hHR₀.hl.hr_at_iff_signature d (n + 2)).mp (hHR₀.hr (n + 2) hkn2)
    have hdimVn := hHR₀.hl.finrank_primitive_add n
    have hdimVn2 := hHR₀.hl.finrank_primitive_add (n + 2)
    have hdimWk := hdim_W_succ n; have hdimWk2 := hdim_W_succ (n + 2)
    have hsign_n : signInt (((d : ℤ) - (n : ℤ)) / 2) =
        signInt ((((d + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ)) / 2) := by congr 1; push_cast; omega
    have hsign_n2 : signInt (((d : ℤ) - ((n + 2 : ℕ) : ℤ)) / 2) =
        -signInt ((((d + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ)) / 2) := by
      rw [show ((d : ℤ) - ((n + 2 : ℕ) : ℤ)) / 2 =
          (((d + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ)) / 2 - 1 by
        obtain ⟨a, ha⟩ := hk; push_cast at ha ⊢; omega, signInt_sub_one]
    have hdimP_eq :
        (Module.finrank ℝ (primitiveSubspace gW (frobRightPerturbOp L₀ Q ε) (n + 1)) : ℤ) =
          (Module.finrank ℝ (primitiveSubspace g L₀ n) : ℤ) +
            (Module.finrank ℝ (primitiveSubspace g L₀ (n + 2)) : ℤ) := by omega
    rw [hdimP_eq]; rw [hsig_k, hHR_n, hsign_n, hsig_k2, hHR_n2, hsign_n2] at hrec; linarith

end Perturbation

end GradedForm

end SoergelKV
