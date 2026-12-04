/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.TangentPositivity.FrobeniusLift
public import PaperLib.AlgebraicGeometry.TangentPositivity.OrderedCech

/-!
# Local Simplicial Cup Product and Antisymmetrized `thetaLocal`

For a smooth `W₂`-algebra `Ã` with prime-field reduction `A = k ⊗[W₂] Ã` and a tuple of `M`
Frobenius lifts `L : Fin M → (Ã →ₐ[W₂] Ã)`, this module constructs the local simplicial cochain
cup product `alphaCup` and its antisymmetrization `thetaLocal` (for `t < p`), establishing:

- Total cocycle identity `isTotCocycle_thetaLocal`
- Degree-0 evaluation `thetaLocal_zero_single` agreeing with `liftPhi`
- Reindexing compatibility `thetaLocal_reindex`
- Naturality `thetaLocal_natural`
-/

public section

open scoped ExteriorAlgebra

universe u

namespace AlgebraicGeometry

noncomputable section

/-! ### Section 6: Local Simplicial Cup Product and `thetaLocal` -/

section LocalSimplicial

/-- Bigraded simplicial cochain with values in `FrobMod p k A (⋀[A]^q Ω[A⁄k])`. -/
abbrev SimpCochain (p : ℕ) (k A : Type u) [Field k]
    [CommRing A] [Algebra k A] (M : ℕ) : Type u :=
  ∀ (s q : ℕ), Simplex M s → FrobMod p k A (⋀[A]^q Ω[A⁄k])

variable {p : ℕ} [hp : Fact p.Prime] {k : Type u} [Field k] [CharP k p]
  {A : Type u} [CommRing A] [Algebra k A]

/-- Simplicial Čech differential on cochains with constant coefficients. -/
def simpCechDiff {G : Type u} [AddCommGroup G] {M s : ℕ}
    (u : Simplex M s → G) (σ : Simplex M (s + 1)) : G :=
  ∑ j : Fin (s + 2), (-1 : ℤ) ^ j.1 • u (σ.face j)

/-- Horizontal differential on a `SimpCochain`. -/
def simpDiffH {M : ℕ} (u : SimpCochain p k A M) : SimpCochain p k A M
  | 0, _, _ => 0
  | s + 1, q, σ => simpCechDiff (u s q) σ

/-- Vertical differential `(-1)^s d` on a `SimpCochain`. -/
def simpDiffV {M : ℕ} (u : SimpCochain p k A M) : SimpCochain p k A M
  | _, 0, _ => 0
  | s, q + 1, σ => (-1 : ℤ) ^ s • frobExtDeriv p k A q (u s q σ)

omit hp [Field k] [CharP k p] [CommRing A] [Algebra k A] in
lemma simpCechDiff_apply {G : Type u} [AddCommGroup G] {M s : ℕ}
    (u : Simplex M s → G) (σ : Simplex M (s + 1)) :
    simpCechDiff u σ = ∑ j : Fin (s + 2), (-1 : ℤ) ^ j.1 • u (σ.face j) := by rfl

omit hp [CharP k p] in
@[simp]
lemma simpDiffH_zero {M : ℕ} (u : SimpCochain p k A M) (q : ℕ) (σ : Simplex M 0) :
    simpDiffH u 0 q σ = 0 := by rfl

omit hp [CharP k p] in
@[simp]
lemma simpDiffH_succ {M : ℕ} (u : SimpCochain p k A M) (s q : ℕ) (σ : Simplex M (s + 1)) :
    simpDiffH u (s + 1) q σ = simpCechDiff (u s q) σ := by rfl

@[simp]
lemma simpDiffV_zero {M : ℕ} (u : SimpCochain p k A M) (s : ℕ) (σ : Simplex M s) :
    simpDiffV u s 0 σ = 0 := by rfl

@[simp]
lemma simpDiffV_succ {M : ℕ} (u : SimpCochain p k A M) (s q : ℕ) (σ : Simplex M s) :
    simpDiffV u s (q + 1) σ = (-1 : ℤ) ^ s • frobExtDeriv p k A q (u s q σ) := by rfl

/-- A `SimpCochain` is a total cocycle if `dh u + (-1)^s dv u = 0` in every bidegree `(s, q)`. -/
@[expose] def IsTotCocycle {M : ℕ} (u : SimpCochain p k A M) : Prop :=
  ∀ (s q : ℕ) (σ : Simplex M s), simpDiffH u s q σ + simpDiffV u s q σ = 0

/-- Wedge product of a Frobenius-twisted 1-form with a Frobenius-twisted `q`-form. -/
def frobWedge1 {q : ℕ} (φ : FrobMod p k A Ω[A⁄k]) (x : FrobMod p k A (⋀[A]^q Ω[A⁄k])) :
    FrobMod p k A (⋀[A]^(q + 1) Ω[A⁄k]) :=
  FrobMod.mk ⟨ExteriorAlgebra.ι A φ.val * x.val.1, by
    have h1 : ExteriorAlgebra.ι A φ.val ∈ ⋀[A]^1 Ω[A⁄k] := by
      have heq : ExteriorAlgebra.ι A φ.val = ExteriorAlgebra.ιMulti A 1 (fun _ ↦ φ.val) := by
        simp [ExteriorAlgebra.ιMulti_apply]
      rw [heq]; exact (exteriorPower.ιMulti A 1 (fun _ ↦ φ.val)).2
    have hm := mul_mem_exteriorPower k A h1 x.val.2
    rwa [Nat.add_comm 1 q] at hm⟩

/-- Scalar multiplication of a Frobenius-twisted `q`-form by a Frobenius-twisted function
(without raising the function to the `p`-th power). -/
def frobScalarMul {q : ℕ} (f : FrobMod p k A A) (x : FrobMod p k A (⋀[A]^q Ω[A⁄k])) :
    FrobMod p k A (⋀[A]^q Ω[A⁄k]) :=
  FrobMod.mk (f.val • x.val)

omit hp [CharP k p] in
@[simp]
lemma frobWedge1_val_coe {q : ℕ} (φ : FrobMod p k A Ω[A⁄k]) (x : FrobMod p k A (⋀[A]^q Ω[A⁄k])) :
    ((frobWedge1 φ x).val : ExteriorAlgebra A Ω[A⁄k]) =
      ExteriorAlgebra.ι A φ.val * x.val.1 := by rfl

omit hp [CharP k p] in
@[simp]
lemma frobScalarMul_val {q : ℕ} (f : FrobMod p k A A) (x : FrobMod p k A (⋀[A]^q Ω[A⁄k])) :
    (frobScalarMul f x).val = f.val • x.val := by rfl

omit hp [Field k] [CharP k p] [CommRing A] [Algebra k A] in
private lemma frobMod_zsmul_val {M : Type u} [AddCommGroup M] (z : ℤ)
    (x : FrobMod p k A M) : (z • x).val = z • x.val := rfl

omit hp [CharP k p] in
private lemma frobWedge1_add_left {q : ℕ} (φ₁ φ₂ : FrobMod p k A Ω[A⁄k])
    (x : FrobMod p k A (⋀[A]^q Ω[A⁄k])) :
    frobWedge1 (φ₁ + φ₂) x = frobWedge1 φ₁ x + frobWedge1 φ₂ x := by
  apply FrobMod.ext; apply Subtype.ext
  simp only [frobWedge1_val_coe, FrobMod.add_val, Submodule.coe_add, map_add, add_mul]

omit hp [CharP k p] in
private lemma frobWedge1_sub_left {q : ℕ} (φ₁ φ₂ : FrobMod p k A Ω[A⁄k])
    (x : FrobMod p k A (⋀[A]^q Ω[A⁄k])) :
    frobWedge1 (φ₁ - φ₂) x = frobWedge1 φ₁ x - frobWedge1 φ₂ x := by
  apply FrobMod.ext; apply Subtype.ext
  simp only [frobWedge1_val_coe, FrobMod.sub_val, AddSubgroupClass.coe_sub, map_sub, sub_mul]

omit hp [CharP k p] in
private lemma frobWedge1_add_right {q : ℕ} (φ : FrobMod p k A Ω[A⁄k])
    (x y : FrobMod p k A (⋀[A]^q Ω[A⁄k])) :
    frobWedge1 φ (x + y) = frobWedge1 φ x + frobWedge1 φ y := by
  apply FrobMod.ext; apply Subtype.ext
  simp only [frobWedge1_val_coe, FrobMod.add_val, Submodule.coe_add, mul_add]

omit hp [CharP k p] in
private lemma frobWedge1_zero_right {q : ℕ} (φ : FrobMod p k A Ω[A⁄k]) :
    frobWedge1 φ (0 : FrobMod p k A (⋀[A]^q Ω[A⁄k])) = 0 := by
  apply FrobMod.ext; apply Subtype.ext
  simp only [frobWedge1_val_coe, FrobMod.zero_val, ZeroMemClass.coe_zero, mul_zero]

private lemma frobWedge1_smul_left {q : ℕ} (a : A) (φ : FrobMod p k A Ω[A⁄k])
    (x : FrobMod p k A (⋀[A]^q Ω[A⁄k])) :
    frobWedge1 (a • φ) x = a • frobWedge1 φ x := by
  apply FrobMod.ext; apply Subtype.ext
  simp only [frobWedge1_val_coe, FrobMod.smul_val, SetLike.val_smul, map_smul, smul_mul_assoc]

private lemma frobWedge1_smul_right {q : ℕ} (a : A) (φ : FrobMod p k A Ω[A⁄k])
    (x : FrobMod p k A (⋀[A]^q Ω[A⁄k])) :
    frobWedge1 φ (a • x) = a • frobWedge1 φ x := by
  apply FrobMod.ext; apply Subtype.ext
  simp only [frobWedge1_val_coe, FrobMod.smul_val, SetLike.val_smul, mul_smul_comm]

omit hp [CharP k p] in
private lemma frobWedge1_zsmul_right {q : ℕ} (z : ℤ) (φ : FrobMod p k A Ω[A⁄k])
    (x : FrobMod p k A (⋀[A]^q Ω[A⁄k])) :
    frobWedge1 φ (z • x) = z • frobWedge1 φ x := by
  apply FrobMod.ext; apply Subtype.ext
  change ExteriorAlgebra.ι A φ.val * (z • x.val.1) = z • (ExteriorAlgebra.ι A φ.val * x.val.1)
  exact mul_smul_comm z (ExteriorAlgebra.ι A φ.val) x.val.1

omit hp [CharP k p] in
private lemma frobWedge1_sum_right {q : ℕ} {ι : Type*} (s : Finset ι)
    (φ : FrobMod p k A Ω[A⁄k]) (f : ι → FrobMod p k A (⋀[A]^q Ω[A⁄k])) :
    frobWedge1 φ (∑ i ∈ s, f i) = ∑ i ∈ s, frobWedge1 φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, frobWedge1_zero_right]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, frobWedge1_add_right, ih]

omit hp [CharP k p] in
private lemma frobScalarMul_add_left {q : ℕ} (f₁ f₂ : FrobMod p k A A)
    (x : FrobMod p k A (⋀[A]^q Ω[A⁄k])) :
    frobScalarMul (f₁ + f₂) x = frobScalarMul f₁ x + frobScalarMul f₂ x := by
  apply FrobMod.ext
  simp only [frobScalarMul_val, FrobMod.add_val, add_smul]

omit hp [CharP k p] in
private lemma frobScalarMul_add_right {q : ℕ} (f : FrobMod p k A A)
    (x y : FrobMod p k A (⋀[A]^q Ω[A⁄k])) :
    frobScalarMul f (x + y) = frobScalarMul f x + frobScalarMul f y := by
  apply FrobMod.ext
  simp only [frobScalarMul_val, FrobMod.add_val, smul_add]

omit hp [CharP k p] in
private lemma frobScalarMul_zero_right {q : ℕ} (f : FrobMod p k A A) :
    frobScalarMul f (0 : FrobMod p k A (⋀[A]^q Ω[A⁄k])) = 0 := by
  apply FrobMod.ext
  simp only [frobScalarMul_val, FrobMod.zero_val, smul_zero]

private lemma frobScalarMul_smul_left {q : ℕ} (a : A) (f : FrobMod p k A A)
    (x : FrobMod p k A (⋀[A]^q Ω[A⁄k])) :
    frobScalarMul (a • f) x = a • frobScalarMul f x := by
  apply FrobMod.ext
  simp only [frobScalarMul_val, FrobMod.smul_val, smul_eq_mul, smul_smul]

private lemma frobScalarMul_smul_right {q : ℕ} (a : A) (f : FrobMod p k A A)
    (x : FrobMod p k A (⋀[A]^q Ω[A⁄k])) :
    frobScalarMul f (a • x) = a • frobScalarMul f x := by
  apply FrobMod.ext
  rw [frobScalarMul_val, FrobMod.smul_val, FrobMod.smul_val, frobScalarMul_val, smul_comm]

omit hp [CharP k p] in
private lemma frobScalarMul_zsmul_right {q : ℕ} (z : ℤ) (f : FrobMod p k A A)
    (x : FrobMod p k A (⋀[A]^q Ω[A⁄k])) :
    frobScalarMul f (z • x) = z • frobScalarMul f x := by
  apply FrobMod.ext
  change f.val • (z • x.val) = z • (f.val • x.val)
  exact smul_comm f.val z x.val

omit hp [CharP k p] in
private lemma frobScalarMul_sum_right {q : ℕ} {ι : Type*} (s : Finset ι)
    (f : FrobMod p k A A) (g : ι → FrobMod p k A (⋀[A]^q Ω[A⁄k])) :
    frobScalarMul f (∑ i ∈ s, g i) = ∑ i ∈ s, frobScalarMul f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, frobScalarMul_zero_right]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, frobScalarMul_add_right, ih]

private lemma frobExtDeriv_frobWedge1 {q : ℕ} (φ : FrobMod p k A Ω[A⁄k])
    (hφ : extDerivAlg k A (ExteriorAlgebra.ι A φ.val) = 0)
    (x : FrobMod p k A (⋀[A]^q Ω[A⁄k])) :
    frobExtDeriv p k A (q + 1) (frobWedge1 φ x) =
      - frobWedge1 φ (frobExtDeriv p k A q x) := by
  apply FrobMod.ext; apply Subtype.ext
  rw [frobExtDeriv_val, extDeriv_coe, frobWedge1_val_coe, extDerivAlg_mul, hφ, zero_mul,
    zero_add, parityInv_ι, neg_mul, FrobMod.neg_val, Submodule.coe_neg,
    frobWedge1_val_coe, frobExtDeriv_val, extDeriv_coe]

private lemma frobExtDeriv_frobScalarMul {q : ℕ} (f : FrobMod p k A A)
    (x : FrobMod p k A (⋀[A]^q Ω[A⁄k])) :
    frobExtDeriv p k A q (frobScalarMul f x) =
      frobWedge1 (FrobMod.mk (KaehlerDifferential.D k A f.val)) x +
        frobScalarMul f (frobExtDeriv p k A q x) := by
  apply FrobMod.ext; apply Subtype.ext
  rw [frobExtDeriv_val, extDeriv_coe, frobScalarMul_val, SetLike.val_smul, extDerivAlg_smul,
    FrobMod.add_val, Submodule.coe_add, frobWedge1_val_coe, FrobMod.val_mk,
    frobScalarMul_val, SetLike.val_smul, frobExtDeriv_val, extDeriv_coe]

/-- The unit `0`-cocycle in `SimpCochain p k A M`, equal to `1` in bidegree `(0, 0)` and `0`
elsewhere. -/
def unitCochain (M : ℕ) : SimpCochain p k A M
  | 0, 0, _ => FrobMod.mk (exteriorPower.ιMulti A 0 Fin.elim0)
  | 0, _ + 1, _ => 0
  | _ + 1, _, _ => 0

lemma isTotCocycle_unitCochain (M : ℕ) :
    IsTotCocycle (unitCochain (p := p) (k := k) (A := A) M) := by
  intro s q σ
  cases s with
  | zero =>
    cases q with
    | zero => simp only [simpDiffH, simpDiffV, add_zero]
    | succ q' =>
      cases q' with
      | zero =>
        simp only [simpDiffH, simpDiffV, zero_add, pow_zero, one_zsmul, unitCochain]
        apply FrobMod.ext; apply Subtype.ext
        rw [frobExtDeriv_val, extDeriv_coe, FrobMod.val_mk, FrobMod.zero_val, ZeroMemClass.coe_zero,
          exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply, List.ofFn_zero,
          List.prod_nil, ← map_one (algebraMap A (ExteriorAlgebra A Ω[A⁄k])),
          extDerivAlg_algebraMap, Derivation.map_one_eq_zero, map_zero]
      | succ q'' =>
        simp only [simpDiffH, simpDiffV, zero_add, unitCochain, map_zero, smul_zero]
  | succ s' =>
    cases q with
    | zero =>
      cases s' with
      | zero =>
        simp only [simpDiffH, simpDiffV, add_zero, simpCechDiff, unitCochain]
        rw [Fin.sum_univ_two]
        simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul,
          add_neg_cancel]
      | succ s'' =>
        simp only [simpDiffH, simpDiffV, add_zero, simpCechDiff, unitCochain, smul_zero,
          Finset.sum_const_zero]
    | succ q' =>
      cases s' <;>
        simp only [simpDiffH, simpDiffV, simpCechDiff, unitCochain, smul_zero,
          Finset.sum_const_zero, map_zero, zero_add]

/-- Left cup product of a simplicial 1-cocycle `(φ, h)` with a `SimpCochain`. -/
def cupAlpha {M : ℕ} (φ : Fin M → FrobMod p k A Ω[A⁄k])
    (h : Fin M → Fin M → FrobMod p k A A) (u : SimpCochain p k A M) : SimpCochain p k A M
  | s, q, σ =>
    (match q with
      | 0 => 0
      | q' + 1 => (-1 : ℤ) ^ s • frobWedge1 (φ (σ.1 0)) (u s q' σ)) +
    (match s with
      | 0 => 0
      | s' + 1 => frobScalarMul (h (σ.1 0) (σ.1 1)) (u s' q (σ.face 0)))

omit hp [CharP k p] in
private lemma simpCechDiff_cupA {M s' q' : ℕ} (φ : Fin M → FrobMod p k A Ω[A⁄k])
    (u : SimpCochain p k A M) (σ : Simplex M (s' + 1)) :
    simpCechDiff (fun τ : Simplex M s' ↦
        (-1 : ℤ) ^ s' • frobWedge1 (φ (τ.1 0)) (u s' q' τ)) σ =
      (-1 : ℤ) ^ s' • frobWedge1 (φ (σ.1 1) - φ (σ.1 0)) (u s' q' (σ.face 0)) +
        (-1 : ℤ) ^ s' • frobWedge1 (φ (σ.1 0)) (simpCechDiff (u s' q') σ) := by
  rw [simpCechDiff, simpCechDiff]
  conv_lhs => rw [Fin.sum_univ_succ]
  conv_rhs => rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_succ, Simplex.face_val, Fin.succAbove_zero,
    Fin.succ_zero_eq_one]
  have hface_zero : ∀ j : Fin (s' + 1), σ.1 (j.succ.succAbove 0) = σ.1 0 := fun j ↦ by
    have hlt : (0 : Fin (s' + 1)).castSucc < j.succ := Fin.succ_pos j
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
    rfl
  rw [frobWedge1_sub_left, smul_sub, frobWedge1_add_right, smul_add, frobWedge1_sum_right,
    Finset.smul_sum]
  have hsum : ∑ j : Fin (s' + 1),
      (-1 : ℤ) ^ (j.1 + 1) • (-1 : ℤ) ^ s' •
        frobWedge1 (φ (σ.1 (j.succ.succAbove 0))) (u s' q' (σ.face j.succ)) =
      ∑ j : Fin (s' + 1),
        (-1 : ℤ) ^ s' •
          frobWedge1 (φ (σ.1 0)) ((-1 : ℤ) ^ (j.1 + 1) • u s' q' (σ.face j.succ)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hface_zero j, frobWedge1_zsmul_right, smul_comm]
  rw [hsum]
  abel

omit hp [CharP k p] in
private lemma simpCechDiff_cupB {M s'' q : ℕ} (h : Fin M → Fin M → FrobMod p k A A)
    (hcoc : ∀ i j l, h i j + h j l = h i l)
    (u : SimpCochain p k A M) (σ : Simplex M (s'' + 2)) :
    simpCechDiff (fun τ : Simplex M (s'' + 1) ↦
        frobScalarMul (h (τ.1 0) (τ.1 1)) (u s'' q (τ.face 0))) σ =
      - frobScalarMul (h (σ.1 0) (σ.1 1)) (simpCechDiff (u s'' q) (σ.face 0)) := by
  rw [simpCechDiff, simpCechDiff]
  conv_lhs => rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  conv_rhs => rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_succ, pow_add, pow_one, mul_neg_one,
    neg_smul]
  have h00 : (σ.face 0).1 0 = σ.1 1 := rfl
  have h01 : (σ.face 0).1 1 = σ.1 2 := rfl
  have h10 : (σ.face (Fin.succ 0)).1 0 = σ.1 0 := rfl
  have h11 : (σ.face (Fin.succ 0)).1 1 = σ.1 2 := rfl
  have hff1 : (σ.face (Fin.succ 0)).face 0 = (σ.face 0).face 0 := by
    ext m; simp [Simplex.face_val, Fin.succAbove]
  have hffk : ∀ j : Fin (s'' + 1),
      (σ.face j.succ.succ).face 0 = (σ.face 0).face j.succ := fun j ↦ by
    ext m
    simp only [Simplex.face_val, Fin.succAbove_zero]
    rw [Fin.succ_succAbove_succ j.succ m]
  have h0k : ∀ j : Fin (s'' + 1), (σ.face j.succ.succ).1 0 = σ.1 0 := fun j ↦ by
    have hlt : (0 : Fin (s'' + 2)).castSucc < j.succ.succ := by
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_zero, Fin.val_succ]; omega
    simp only [Simplex.face_val, Fin.succAbove_of_castSucc_lt _ _ hlt]; rfl
  have h1k : ∀ j : Fin (s'' + 1), (σ.face j.succ.succ).1 1 = σ.1 1 := fun j ↦ by
    simp only [Simplex.face_val]
    have hlt : (1 : Fin (s'' + 2)).castSucc < j.succ.succ := by
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.val_one]; omega
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; rfl
  rw [h00, h01, h10, h11, hff1]
  have hpair : frobScalarMul (h (σ.1 1) (σ.1 2)) (u s'' q ((σ.face 0).face 0)) +
      - frobScalarMul (h (σ.1 0) (σ.1 2)) (u s'' q ((σ.face 0).face 0)) =
      - frobScalarMul (h (σ.1 0) (σ.1 1)) (u s'' q ((σ.face 0).face 0)) := by
    have h12 : h (σ.1 0) (σ.1 1) + h (σ.1 1) (σ.1 2) = h (σ.1 0) (σ.1 2) := hcoc _ _ _
    rw [← h12, frobScalarMul_add_left]; abel
  rw [frobScalarMul_add_right, frobScalarMul_sum_right, neg_add, ← Finset.sum_neg_distrib]
  have htail : ∑ j : Fin (s'' + 1),
      - (- ((-1 : ℤ) ^ j.1 •
        frobScalarMul (h ((σ.face j.succ.succ).1 0) ((σ.face j.succ.succ).1 1))
          (u s'' q ((σ.face j.succ.succ).face 0)))) =
      ∑ j : Fin (s'' + 1),
        - frobScalarMul (h (σ.1 0) (σ.1 1))
            (- ((-1 : ℤ) ^ j.1 • u s'' q ((σ.face 0).face j.succ))) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hneg : ∀ y : FrobMod p k A (⋀[A]^q Ω[A⁄k]),
        frobScalarMul (h (σ.1 0) (σ.1 1)) (-y) = -frobScalarMul (h (σ.1 0) (σ.1 1)) y := fun y ↦
      FrobMod.ext (by simp only [frobScalarMul_val, FrobMod.neg_val, smul_neg])
    rw [h0k j, h1k j, hffk j, neg_neg, hneg, neg_neg, frobScalarMul_zsmul_right]
  rw [← add_assoc, hpair, htail]

lemma isTotCocycle_cupAlpha {M : ℕ} (φ : Fin M → FrobMod p k A Ω[A⁄k])
    (h : Fin M → Fin M → FrobMod p k A A)
    (hφ : ∀ i, extDerivAlg k A (ExteriorAlgebra.ι A (φ i).val) = 0)
    (hdh : ∀ i j, KaehlerDifferential.D k A (h i j).val = (φ j).val - (φ i).val)
    (hcoc : ∀ i j l, h i j + h j l = h i l)
    {u : SimpCochain p k A M} (hu : IsTotCocycle u) :
    IsTotCocycle (cupAlpha φ h u) := by
  intro s q σ
  have hdv_A : ∀ (s₀ q₀ : ℕ) (τ : Simplex M s₀),
      (-1 : ℤ) ^ s₀ • frobExtDeriv p k A (q₀ + 1)
        ((-1 : ℤ) ^ s₀ • frobWedge1 (φ (τ.1 0)) (u s₀ q₀ τ)) =
      - frobWedge1 (φ (τ.1 0)) (frobExtDeriv p k A q₀ (u s₀ q₀ τ)) := fun s₀ q₀ τ ↦ by
    rw [map_zsmul, frobExtDeriv_frobWedge1 _ (hφ _), smul_neg, smul_neg, smul_smul, ← sq,
      ← pow_mul, mul_comm s₀ 2, pow_mul, neg_one_sq, one_pow, one_zsmul]
  have hdv_B : ∀ (s₀ q₀ : ℕ) (τ : Simplex M (s₀ + 1)),
      (-1 : ℤ) ^ (s₀ + 1) • frobExtDeriv p k A q₀
        (frobScalarMul (h (τ.1 0) (τ.1 1)) (u s₀ q₀ (τ.face 0))) =
      (-1 : ℤ) ^ (s₀ + 1) • frobWedge1 (φ (τ.1 1) - φ (τ.1 0)) (u s₀ q₀ (τ.face 0)) +
        (-1 : ℤ) ^ (s₀ + 1) •
          frobScalarMul (h (τ.1 0) (τ.1 1)) (frobExtDeriv p k A q₀ (u s₀ q₀ (τ.face 0))) := by
    intro s₀ q₀ τ
    rw [frobExtDeriv_frobScalarMul, smul_add]
    congr 3
    apply FrobMod.ext
    rw [FrobMod.val_mk, FrobMod.sub_val, hdh]
  cases s with
  | zero =>
    cases q with
    | zero => simp only [simpDiffH, simpDiffV, add_zero]
    | succ q' =>
      simp only [simpDiffH, simpDiffV, zero_add, cupAlpha, add_zero]
      cases q' with
      | zero => simp only [map_zero, smul_zero]
      | succ q'' =>
        rw [hdv_A 0 q'' σ]
        have hu0 := hu 0 (q'' + 1) σ
        simp only [simpDiffH, simpDiffV, zero_add, pow_zero, one_zsmul] at hu0
        rw [hu0, frobWedge1_zero_right, neg_zero]
  | succ s' =>
    cases q with
    | zero =>
      simp only [simpDiffH, simpDiffV, add_zero]
      cases s' with
      | zero =>
        simp only [simpCechDiff, cupAlpha, add_zero, smul_zero, Finset.sum_const_zero]
      | succ s'' =>
        have hcup : cupAlpha φ h u (s'' + 1) 0 =
            fun τ : Simplex M (s'' + 1) ↦
              frobScalarMul (h (τ.1 0) (τ.1 1)) (u s'' 0 (τ.face 0)) := by
          funext τ; simp only [cupAlpha, zero_add]
        rw [hcup, simpCechDiff_cupB h hcoc u σ]
        have hu0 := hu (s'' + 1) 0 (σ.face 0)
        simp only [simpDiffH, simpDiffV, add_zero] at hu0
        rw [hu0, frobScalarMul_zero_right, neg_zero]
    | succ q' =>
      simp only [simpDiffH, simpDiffV]
      have hH : simpCechDiff (cupAlpha φ h u s' (q' + 1)) σ =
          (-1 : ℤ) ^ s' • frobWedge1 (φ (σ.1 1) - φ (σ.1 0)) (u s' q' (σ.face 0)) +
          (-1 : ℤ) ^ s' • frobWedge1 (φ (σ.1 0)) (simpCechDiff (u s' q') σ) +
          - frobScalarMul (h (σ.1 0) (σ.1 1)) (simpDiffH u s' (q' + 1) (σ.face 0)) := by
        cases s' with
        | zero =>
          have hcup : cupAlpha φ h u 0 (q' + 1) =
              fun τ : Simplex M 0 ↦ (-1 : ℤ) ^ 0 • frobWedge1 (φ (τ.1 0)) (u 0 q' τ) := by
            funext τ; simp only [cupAlpha, add_zero]
          rw [hcup, simpCechDiff_cupA, simpDiffH, frobScalarMul_zero_right, neg_zero, add_zero]
        | succ s'' =>
          have hsplit : simpCechDiff (cupAlpha φ h u (s'' + 1) (q' + 1)) σ =
              simpCechDiff (fun τ : Simplex M (s'' + 1) ↦
                (-1 : ℤ) ^ (s'' + 1) • frobWedge1 (φ (τ.1 0)) (u (s'' + 1) q' τ)) σ +
              simpCechDiff (fun τ : Simplex M (s'' + 1) ↦
                frobScalarMul (h (τ.1 0) (τ.1 1)) (u s'' (q' + 1) (τ.face 0))) σ := by
            simp only [simpCechDiff, cupAlpha, smul_add, Finset.sum_add_distrib]
          rw [hsplit, simpCechDiff_cupA, simpCechDiff_cupB h hcoc u σ, simpDiffH]
      rw [hH]
      have hterm1 : (-1 : ℤ) ^ s' • frobWedge1 (φ (σ.1 1) - φ (σ.1 0)) (u s' q' (σ.face 0)) +
          (-1 : ℤ) ^ (s' + 1) • frobWedge1 (φ (σ.1 1) - φ (σ.1 0)) (u s' q' (σ.face 0)) = 0 := by
        rw [pow_succ, mul_neg_one, neg_smul, add_neg_cancel]
      have hterm2 : - frobScalarMul (h (σ.1 0) (σ.1 1)) (simpDiffH u s' (q' + 1) (σ.face 0)) +
          (-1 : ℤ) ^ (s' + 1) •
            frobScalarMul (h (σ.1 0) (σ.1 1)) (frobExtDeriv p k A q' (u s' q' (σ.face 0))) = 0 := by
        rw [pow_succ, mul_neg_one, neg_smul, ← frobScalarMul_zsmul_right,
          ← neg_add, ← frobScalarMul_add_right]
        have hu1 := hu s' (q' + 1) (σ.face 0)
        simp only [simpDiffV] at hu1
        rw [hu1, frobScalarMul_zero_right, neg_zero]
      cases q' with
      | zero =>
        simp only [cupAlpha, zero_add]
        rw [hdv_B s' 0 σ]
        have hterm3 : (-1 : ℤ) ^ s' • frobWedge1 (φ (σ.1 0)) (simpCechDiff (u s' 0) σ) = 0 := by
          have hu2 := hu (s' + 1) 0 σ
          simp only [simpDiffH, simpDiffV, add_zero] at hu2
          rw [hu2, frobWedge1_zero_right, smul_zero]
        have hrearr :
            ((-1 : ℤ) ^ s' • frobWedge1 (φ (σ.1 1) - φ (σ.1 0)) (u s' 0 (σ.face 0)) +
              (-1 : ℤ) ^ s' • frobWedge1 (φ (σ.1 0)) (simpCechDiff (u s' 0) σ) +
              - frobScalarMul (h (σ.1 0) (σ.1 1)) (simpDiffH u s' 1 (σ.face 0))) +
            ((-1 : ℤ) ^ (s' + 1) • frobWedge1 (φ (σ.1 1) - φ (σ.1 0)) (u s' 0 (σ.face 0)) +
              (-1 : ℤ) ^ (s' + 1) •
                frobScalarMul (h (σ.1 0) (σ.1 1)) (frobExtDeriv p k A 0 (u s' 0 (σ.face 0)))) =
            ((-1 : ℤ) ^ s' • frobWedge1 (φ (σ.1 1) - φ (σ.1 0)) (u s' 0 (σ.face 0)) +
              (-1 : ℤ) ^ (s' + 1) • frobWedge1 (φ (σ.1 1) - φ (σ.1 0)) (u s' 0 (σ.face 0))) +
            (- frobScalarMul (h (σ.1 0) (σ.1 1)) (simpDiffH u s' 1 (σ.face 0)) +
              (-1 : ℤ) ^ (s' + 1) •
                frobScalarMul (h (σ.1 0) (σ.1 1)) (frobExtDeriv p k A 0 (u s' 0 (σ.face 0)))) +
            (-1 : ℤ) ^ s' • frobWedge1 (φ (σ.1 0)) (simpCechDiff (u s' 0) σ) := by abel
        rw [hrearr, hterm1, hterm2, hterm3, add_zero, add_zero]
      | succ q'' =>
        simp only [cupAlpha]
        rw [map_add, smul_add, hdv_B s' (q'' + 1) σ]
        have hterm3 : (-1 : ℤ) ^ s' • frobWedge1 (φ (σ.1 0)) (simpCechDiff (u s' (q'' + 1)) σ) +
            (-1 : ℤ) ^ (s' + 1) • frobExtDeriv p k A (q'' + 1)
              ((-1 : ℤ) ^ (s' + 1) • frobWedge1 (φ (σ.1 0)) (u (s' + 1) q'' σ)) = 0 := by
          rw [hdv_A (s' + 1) q'' σ]
          have hu2 := hu (s' + 1) (q'' + 1) σ
          simp only [simpDiffH, simpDiffV] at hu2
          have hsign : - frobWedge1 (φ (σ.1 0)) (frobExtDeriv p k A q'' (u (s' + 1) q'' σ)) =
              (-1 : ℤ) ^ s' • frobWedge1 (φ (σ.1 0))
                ((-1 : ℤ) ^ (s' + 1) • frobExtDeriv p k A q'' (u (s' + 1) q'' σ)) := by
            rw [frobWedge1_zsmul_right, smul_smul, pow_succ, mul_neg_one, mul_neg,
              ← sq, ← pow_mul, mul_comm s' 2, pow_mul, neg_one_sq,
              one_pow, neg_smul, one_zsmul]
          rw [hsign, ← smul_add, ← frobWedge1_add_right, hu2, frobWedge1_zero_right, smul_zero]
        have hrearr :
            ((-1 : ℤ) ^ s' • frobWedge1 (φ (σ.1 1) - φ (σ.1 0)) (u s' (q'' + 1) (σ.face 0)) +
              (-1 : ℤ) ^ s' • frobWedge1 (φ (σ.1 0)) (simpCechDiff (u s' (q'' + 1)) σ) +
              - frobScalarMul (h (σ.1 0) (σ.1 1)) (simpDiffH u s' (q'' + 2) (σ.face 0))) +
            ((-1 : ℤ) ^ (s' + 1) • frobExtDeriv p k A (q'' + 1)
                ((-1 : ℤ) ^ (s' + 1) • frobWedge1 (φ (σ.1 0)) (u (s' + 1) q'' σ)) +
              ((-1 : ℤ) ^ (s' + 1) •
                  frobWedge1 (φ (σ.1 1) - φ (σ.1 0)) (u s' (q'' + 1) (σ.face 0)) +
                (-1 : ℤ) ^ (s' + 1) •
                  frobScalarMul (h (σ.1 0) (σ.1 1))
                    (frobExtDeriv p k A (q'' + 1) (u s' (q'' + 1) (σ.face 0))))) =
            ((-1 : ℤ) ^ s' • frobWedge1 (φ (σ.1 1) - φ (σ.1 0)) (u s' (q'' + 1) (σ.face 0)) +
              (-1 : ℤ) ^ (s' + 1) •
                frobWedge1 (φ (σ.1 1) - φ (σ.1 0)) (u s' (q'' + 1) (σ.face 0))) +
            (- frobScalarMul (h (σ.1 0) (σ.1 1)) (simpDiffH u s' (q'' + 2) (σ.face 0)) +
              (-1 : ℤ) ^ (s' + 1) •
                frobScalarMul (h (σ.1 0) (σ.1 1))
                  (frobExtDeriv p k A (q'' + 1) (u s' (q'' + 1) (σ.face 0)))) +
            ((-1 : ℤ) ^ s' • frobWedge1 (φ (σ.1 0)) (simpCechDiff (u s' (q'' + 1)) σ) +
              (-1 : ℤ) ^ (s' + 1) • frobExtDeriv p k A (q'' + 1)
                ((-1 : ℤ) ^ (s' + 1) • frobWedge1 (φ (σ.1 0)) (u (s' + 1) q'' σ))) := by abel
        rw [hrearr, hterm1, hterm2, hterm3, add_zero, add_zero]

end LocalSimplicial

/-! ### Section 7: Iterated Cup Product `alphaCup` and Antisymmetrized `thetaLocal` -/

section ThetaLocal

variable (p : ℕ) [hp : Fact p.Prime] {k W₂ : Type u}
  [Field k] [CharP k p] [CommRing W₂] [Algebra W₂ k]
  (hW : PrimeFieldModP2Lift p k W₂)
  (Ã A : Type u) [CommRing Ã] [CommRing A]
  [Algebra W₂ Ã] [Algebra W₂ A] [Algebra k A] [Algebra Ã A]
  [IsScalarTower W₂ k A] [IsScalarTower W₂ Ã A] [Algebra.IsPushout W₂ k Ã A]
  [Algebra.Smooth W₂ Ã]

/-- Iterated cup product `α(w 0) ∪ … ∪ α(w (t-1))` associated to a tuple of `M` Frobenius lifts
`L : Fin M → (Ã →ₐ[W₂] Ã)`. -/
def alphaCup {M : ℕ} (L : Fin M → (Ã →ₐ[W₂] Ã)) (hL : ∀ i, IsFrobLift p Ã A (L i)) :
    (t : ℕ) → (Fin t → Ω[A⁄k]) → SimpCochain p k A M
  | 0, _ => unitCochain M
  | t + 1, w =>
    cupAlpha
      (fun i ↦ liftPhi1 p hW Ã A (L i) (hL i) (w 0))
      (fun i j ↦ liftHomotopy p hW Ã A (L i) (hL i) (L j) (hL j) (w 0))
      (alphaCup L hL t (w ∘ Fin.succ))

lemma isTotCocycle_alphaCup {M : ℕ} (L : Fin M → (Ã →ₐ[W₂] Ã))
    (hL : ∀ i, IsFrobLift p Ã A (L i)) (t : ℕ) (w : Fin t → Ω[A⁄k]) :
    IsTotCocycle (alphaCup p hW Ã A L hL t w) := by
  induction t with
  | zero => exact isTotCocycle_unitCochain M
  | succ t ih =>
    exact isTotCocycle_cupAlpha _ _
      (fun i ↦ extDerivOne_liftPhi1 p hW Ã A (L i) (hL i) (w 0))
      (fun i j ↦ D_liftHomotopy p hW Ã A (L i) (hL i) (L j) (hL j) (w 0))
      (fun i j l ↦ liftHomotopy_cocycle p hW Ã A (L i) (hL i) (L j) (hL j) (L l) (hL l) (w 0))
      (ih (w ∘ Fin.succ))

lemma alphaCup_eq_zero_of_ne {M : ℕ} (L : Fin M → (Ã →ₐ[W₂] Ã))
    (hL : ∀ i, IsFrobLift p Ã A (L i)) (t : ℕ) (w : Fin t → Ω[A⁄k])
    (s q : ℕ) (hsq : s + q ≠ t) (σ : Simplex M s) :
    alphaCup p hW Ã A L hL t w s q σ = 0 := by
  induction t generalizing s q with
  | zero =>
    cases s with
    | zero =>
      cases q with
      | zero => exact absurd rfl hsq
      | succ q' => rfl
    | succ s' => rfl
  | succ t ih =>
    cases s with
    | zero =>
      cases q with
      | zero => simp only [alphaCup, cupAlpha, add_zero]
      | succ q' =>
        simp only [alphaCup, cupAlpha, add_zero]
        rw [ih (w ∘ Fin.succ) 0 q' (by omega) σ, frobWedge1_zero_right, smul_zero]
    | succ s' =>
      cases q with
      | zero =>
        simp only [alphaCup, cupAlpha, zero_add]
        rw [ih (w ∘ Fin.succ) s' 0 (by omega) (σ.face 0), frobScalarMul_zero_right]
      | succ q' =>
        simp only [alphaCup, cupAlpha]
        rw [ih (w ∘ Fin.succ) (s' + 1) q' (by omega) σ, frobWedge1_zero_right, smul_zero,
          ih (w ∘ Fin.succ) s' (q' + 1) (by omega) (σ.face 0), frobScalarMul_zero_right, add_zero]

lemma alphaCup_zero_single {M : ℕ} (L : Fin M → (Ã →ₐ[W₂] Ã))
    (hL : ∀ i, IsFrobLift p Ã A (L i)) (t : ℕ) (w : Fin t → Ω[A⁄k]) (i : Fin M) :
    alphaCup p hW Ã A L hL t w 0 t (Simplex.single i) =
      liftPhi p hW Ã A (L i) (hL i) t (exteriorPower.ιMulti A t w) := by
  induction t with
  | zero =>
    apply FrobMod.ext
    rw [alphaCup, unitCochain, liftPhi_ιMulti, FrobMod.val_mk]
    congr 1; funext j; exact Fin.elim0 j
  | succ t ih =>
    apply FrobMod.ext; apply Subtype.ext
    simp only [alphaCup, cupAlpha, pow_zero, one_zsmul, add_zero, Simplex.single_val,
      frobWedge1_val_coe, ih (w ∘ Fin.succ), liftPhi_ιMulti, exteriorPower.ιMulti_apply_coe,
      ExteriorAlgebra.ιMulti_succ_apply]
    rfl

private lemma alphaCup_update_add {M : ℕ} (L : Fin M → (Ã →ₐ[W₂] Ã))
    (hL : ∀ i, IsFrobLift p Ã A (L i)) (t : ℕ) (w : Fin t → Ω[A⁄k])
    (idx : Fin t) (a b : Ω[A⁄k]) (s q : ℕ) (σ : Simplex M s) :
    alphaCup p hW Ã A L hL t (Function.update w idx (a + b)) s q σ =
      alphaCup p hW Ã A L hL t (Function.update w idx a) s q σ +
        alphaCup p hW Ã A L hL t (Function.update w idx b) s q σ := by
  induction t generalizing s q with
  | zero => exact Fin.elim0 idx
  | succ t ih =>
    cases idx using Fin.cases with
    | zero =>
      have htail : ∀ c : Ω[A⁄k], Function.update w 0 c ∘ Fin.succ = w ∘ Fin.succ := fun c ↦ by
        funext j; simp only [Function.comp_apply, Function.update_of_ne (Fin.succ_ne_zero j)]
      simp only [alphaCup, cupAlpha, Function.update_self, htail, map_add]
      cases s <;> cases q <;>
        simp only [frobWedge1_add_left, frobScalarMul_add_left, smul_add, add_zero, zero_add]
      abel
    | succ idx' =>
      have h0 : ∀ c : Ω[A⁄k], Function.update w idx'.succ c 0 = w 0 := fun c ↦
        Function.update_of_ne (Fin.succ_ne_zero idx').symm c w
      have htail : ∀ c : Ω[A⁄k],
          Function.update w idx'.succ c ∘ Fin.succ = Function.update (w ∘ Fin.succ) idx' c :=
        fun c ↦ by
          funext j
          by_cases hj : j = idx'
          · subst hj; simp only [Function.comp_apply, Function.update_self]
          · simp only [Function.comp_apply, Function.update_of_ne hj,
              Function.update_of_ne (Fin.succ_injective _ |>.ne hj)]
      simp only [alphaCup, cupAlpha, h0, htail]
      cases s <;> cases q <;>
        simp only [ih, frobWedge1_add_right, frobScalarMul_add_right, smul_add, add_zero, zero_add]
      abel

private lemma alphaCup_update_smul {M : ℕ} (L : Fin M → (Ã →ₐ[W₂] Ã))
    (hL : ∀ i, IsFrobLift p Ã A (L i)) (t : ℕ) (w : Fin t → Ω[A⁄k])
    (idx : Fin t) (r : A) (a : Ω[A⁄k]) (s q : ℕ) (σ : Simplex M s) :
    alphaCup p hW Ã A L hL t (Function.update w idx (r • a)) s q σ =
      r • alphaCup p hW Ã A L hL t (Function.update w idx a) s q σ := by
  induction t generalizing s q with
  | zero => exact Fin.elim0 idx
  | succ t ih =>
    cases idx using Fin.cases with
    | zero =>
      have htail : ∀ c : Ω[A⁄k], Function.update w 0 c ∘ Fin.succ = w ∘ Fin.succ := fun c ↦ by
        funext j; simp only [Function.comp_apply, Function.update_of_ne (Fin.succ_ne_zero j)]
      simp only [alphaCup, cupAlpha, Function.update_self, htail, map_smul]
      cases s <;> cases q <;>
        simp only [frobWedge1_smul_left, frobScalarMul_smul_left, smul_comm r ((-1 : ℤ) ^ _),
          smul_add, smul_zero, add_zero, zero_add]
    | succ idx' =>
      have h0 : ∀ c : Ω[A⁄k], Function.update w idx'.succ c 0 = w 0 := fun c ↦
        Function.update_of_ne (Fin.succ_ne_zero idx').symm c w
      have htail : ∀ c : Ω[A⁄k],
          Function.update w idx'.succ c ∘ Fin.succ = Function.update (w ∘ Fin.succ) idx' c :=
        fun c ↦ by
          funext j
          by_cases hj : j = idx'
          · subst hj; simp only [Function.comp_apply, Function.update_self]
          · simp only [Function.comp_apply, Function.update_of_ne hj,
              Function.update_of_ne (Fin.succ_injective _ |>.ne hj)]
      simp only [alphaCup, cupAlpha, h0, htail]
      cases s <;> cases q <;>
        simp only [ih, frobWedge1_smul_right, frobScalarMul_smul_right,
          smul_comm r ((-1 : ℤ) ^ _), smul_add, smul_zero, add_zero, zero_add]

lemma alphaCup_reindex {M M' : ℕ} (f : Fin M' ↪o Fin M)
    (L : Fin M → (Ã →ₐ[W₂] Ã)) (hL : ∀ i, IsFrobLift p Ã A (L i))
    (t : ℕ) (w : Fin t → Ω[A⁄k]) (s q : ℕ) (σ : Simplex M' s) :
    alphaCup p hW Ã A (L ∘ f) (fun i ↦ hL (f i)) t w s q σ =
      alphaCup p hW Ã A L hL t w s q ⟨f ∘ σ.1, f.strictMono.comp σ.2⟩ := by
  induction t generalizing s q with
  | zero =>
    cases s <;> cases q <;> rfl
  | succ t ih =>
    simp only [alphaCup, cupAlpha, Function.comp_apply]
    congr 1
    · cases q with
      | zero => rfl
      | succ q' =>
        dsimp only
        rw [ih (w ∘ Fin.succ) s q' σ]
    · cases s with
      | zero => rfl
      | succ s' =>
        dsimp only
        have hface : Simplex.face (⟨f ∘ σ.1, f.strictMono.comp σ.2⟩ : Simplex M (s' + 1)) 0 =
            (⟨f ∘ (σ.face 0).1, f.strictMono.comp (σ.face 0).2⟩ : Simplex M s') := rfl
        rw [hface, ih (w ∘ Fin.succ) s' q (σ.face 0)]
        rfl

/-- The antisymmetrized Deligne–Illusie simplicial map (for `t < p`):
`thetaLocal p hW Ã A L hL t ht s q σ : ⋀[A]^t Ω[A⁄k] →ₗ[A] FrobMod p k A (⋀[A]^q Ω[A⁄k])`. -/
def thetaLocal {M : ℕ} (L : Fin M → (Ã →ₐ[W₂] Ã)) (hL : ∀ i, IsFrobLift p Ã A (L i))
    (t : ℕ) (ht : t < p) (s q : ℕ) (σ : Simplex M s) :
    ⋀[A]^t Ω[A⁄k] →ₗ[A] FrobMod p k A (⋀[A]^q Ω[A⁄k]) :=
  let c : A := algebraMap k A (((t.factorial : ℕ) : k)⁻¹)
  exteriorPower.alternatingMapLinearEquiv
    { toFun w := c • ∑ π : Equiv.Perm (Fin t),
        (Equiv.Perm.sign π : ℤ) • alphaCup p hW Ã A L hL t (w ∘ π) s q σ
      map_update_add' w i a b := by
        rw [← smul_add, ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun π _ ↦ ?_
        rw [← smul_add]
        congr 1
        have hcomp : ∀ x : Ω[A⁄k],
            Function.update w i x ∘ π = Function.update (w ∘ π) (π.symm i) x := fun x ↦ by
          funext j
          by_cases hj : j = π.symm i
          · subst hj; simp only [Function.comp_apply, Equiv.apply_symm_apply, Function.update_self]
          · have hπj : π j ≠ i := fun h ↦ hj (π.eq_symm_apply.mpr h)
            simp only [Function.comp_apply, Function.update_of_ne hj, Function.update_of_ne hπj]
        rw [hcomp, hcomp, hcomp]
        convert alphaCup_update_add p hW Ã A L hL t (w ∘ π) (π.symm i) a b s q σ
      map_update_smul' w i r a := by
        rw [RingHom.id_apply]
        conv_rhs => rw [smul_comm r c, Finset.smul_sum]
        congr 1; refine Finset.sum_congr rfl fun π _ ↦ ?_
        conv_rhs => rw [smul_comm]
        congr 1
        have hcomp : ∀ x : Ω[A⁄k],
            Function.update w i x ∘ π = Function.update (w ∘ π) (π.symm i) x := fun x ↦ by
          funext j
          by_cases hj : j = π.symm i
          · subst hj; simp only [Function.comp_apply, Equiv.apply_symm_apply, Function.update_self]
          · have hπj : π j ≠ i := fun h ↦ hj (π.eq_symm_apply.mpr h)
            simp only [Function.comp_apply, Function.update_of_ne hj, Function.update_of_ne hπj]
        rw [hcomp, hcomp]
        convert alphaCup_update_smul p hW Ã A L hL t (w ∘ π) (π.symm i) r a s q σ
      map_eq_zero_of_eq' w i j h hij := by
        suffices hsum : (∑ π : Equiv.Perm (Fin t),
            (Equiv.Perm.sign π : ℤ) • alphaCup p hW Ã A L hL t (w ∘ π) s q σ) = 0 by
          rw [hsum, smul_zero]
        let τ : Equiv.Perm (Fin t) := Equiv.swap i j
        have hswap : ∀ π : Equiv.Perm (Fin t), w ∘ (τ * π) = w ∘ π := fun π ↦ by
          funext m
          change w (Equiv.swap i j (π m)) = w (π m)
          by_cases h1 : π m = i
          · rw [h1, Equiv.swap_apply_left, h]
          · by_cases h2' : π m = j
            · rw [h2', Equiv.swap_apply_right, h]
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2']
        have hneg : ∑ π : Equiv.Perm (Fin t),
            (Equiv.Perm.sign π : ℤ) • alphaCup p hW Ã A L hL t (w ∘ π) s q σ =
          - ∑ π : Equiv.Perm (Fin t),
            (Equiv.Perm.sign π : ℤ) • alphaCup p hW Ã A L hL t (w ∘ π) s q σ := by
          have hbij := Equiv.sum_comp (Equiv.mulLeft τ) (fun π : Equiv.Perm (Fin t) ↦
            (Equiv.Perm.sign π : ℤ) • alphaCup p hW Ã A L hL t (w ∘ π) s q σ)
          conv_lhs => rw [← hbij]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun π _ ↦ ?_
          change (Equiv.Perm.sign (τ * π) : ℤ) • alphaCup p hW Ã A L hL t (w ∘ ⇑(τ * π)) s q σ =
            - ((Equiv.Perm.sign π : ℤ) • alphaCup p hW Ã A L hL t (w ∘ ⇑π) s q σ)
          rw [map_mul, Equiv.Perm.sign_swap hij, Units.val_mul, Units.val_neg, Units.val_one,
            neg_one_mul, neg_smul, hswap π]
        have h2p : 2 < p := by
          have h2t : 2 ≤ t := by
            have := Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩
            rw [Fintype.card_fin] at this; omega
          omega
        have h2ne : (2 : k) ≠ 0 := by
          intro h20
          have hd : p ∣ 2 := (CharP.cast_eq_zero_iff k p 2).mp (by exact_mod_cast h20)
          exact absurd (Nat.le_of_dvd (by decide) hd) (by omega)
        have h2A : algebraMap k A (2 : k)⁻¹ •
            (2 • ∑ π : Equiv.Perm (Fin t),
              (Equiv.Perm.sign π : ℤ) • alphaCup p hW Ã A L hL t (w ∘ π) s q σ) = 0 := by
          have h0 : (∑ π : Equiv.Perm (Fin t),
              (Equiv.Perm.sign π : ℤ) • alphaCup p hW Ã A L hL t (w ∘ π) s q σ) +
            (∑ π : Equiv.Perm (Fin t),
              (Equiv.Perm.sign π : ℤ) • alphaCup p hW Ã A L hL t (w ∘ π) s q σ) = 0 := by
            conv_lhs => rhs; rw [hneg]
            exact add_neg_cancel _
          rw [two_smul, h0, smul_zero]
        apply FrobMod.ext
        rw [FrobMod.zero_val]
        have h2val := congrArg FrobMod.val h2A
        rw [FrobMod.smul_val, FrobMod.zero_val, ← map_pow, hW.frob_id, two_smul,
          FrobMod.add_val, ← two_smul A,
          show (2 : A) = algebraMap k A (2 : k) from (map_ofNat (algebraMap k A) 2).symm,
          smul_smul, ← map_mul, inv_mul_cancel₀ h2ne, map_one, one_smul] at h2val
        exact h2val }

@[simp]
lemma thetaLocal_ιMulti {M : ℕ} (L : Fin M → (Ã →ₐ[W₂] Ã))
    (hL : ∀ i, IsFrobLift p Ã A (L i)) (t : ℕ) (ht : t < p) (s q : ℕ) (σ : Simplex M s)
    (w : Fin t → Ω[A⁄k]) :
    thetaLocal p hW Ã A L hL t ht s q σ (exteriorPower.ιMulti A t w) =
      algebraMap k A (((t.factorial : ℕ) : k)⁻¹) •
        ∑ π : Equiv.Perm (Fin t),
          (Equiv.Perm.sign π : ℤ) • alphaCup p hW Ã A L hL t (w ∘ π) s q σ := by
  simp only [thetaLocal, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    AlternatingMap.coe_mk, MultilinearMap.coe_mk]

/-- Total cocycle identity for `thetaLocal`. -/
theorem isTotCocycle_thetaLocal {M : ℕ} (L : Fin M → (Ã →ₐ[W₂] Ã))
    (hL : ∀ i, IsFrobLift p Ã A (L i)) (t : ℕ) (ht : t < p) (ω : ⋀[A]^t Ω[A⁄k]) :
    IsTotCocycle (fun s q σ ↦ thetaLocal p hW Ã A L hL t ht s q σ ω) := by
  intro s q σ
  let fH : ⋀[A]^t Ω[A⁄k] →ₗ[A] FrobMod p k A (⋀[A]^q Ω[A⁄k]) :=
    match s with
    | 0 => 0
    | s' + 1 => ∑ j : Fin (s' + 2), (-1 : ℤ) ^ j.1 •
        thetaLocal p hW Ã A L hL t ht s' q (σ.face j)
  let fV : ⋀[A]^t Ω[A⁄k] →ₗ[A] FrobMod p k A (⋀[A]^q Ω[A⁄k]) :=
    match q with
    | 0 => 0
    | q' + 1 => (-1 : ℤ) ^ s •
        (frobExtDeriv p k A q' ∘ₗ thetaLocal p hW Ã A L hL t ht s q' σ)
  let f : ⋀[A]^t Ω[A⁄k] →ₗ[A] FrobMod p k A (⋀[A]^q Ω[A⁄k]) := fH + fV
  suffices hf : f = 0 by
    have h := LinearMap.congr_fun hf ω
    cases s <;> cases q <;>
      simpa only [f, fH, fV, simpDiffH, simpDiffV, simpCechDiff, LinearMap.add_apply,
        LinearMap.zero_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.comp_apply] using h
  apply exteriorPower.alternatingMapLinearEquiv.symm.injective
  apply AlternatingMap.ext; intro w
  change f (exteriorPower.ιMulti A t w) = 0
  have hH : fH (exteriorPower.ιMulti A t w) =
      algebraMap k A (((t.factorial : ℕ) : k)⁻¹) •
        ∑ π : Equiv.Perm (Fin t), (Equiv.Perm.sign π : ℤ) •
          simpDiffH (alphaCup p hW Ã A L hL t (w ∘ π)) s q σ := by
    cases s with
    | zero => simp only [fH, LinearMap.zero_apply, simpDiffH, smul_zero, Finset.sum_const_zero]
    | succ s' =>
      simp only [fH, LinearMap.sum_apply, LinearMap.smul_apply, thetaLocal_ιMulti,
        simpDiffH, simpCechDiff, ← smul_comm (algebraMap k A _), ← Finset.smul_sum]
      congr 1
      simp only [Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun π _ ↦ Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _
  have hV : fV (exteriorPower.ιMulti A t w) =
      algebraMap k A (((t.factorial : ℕ) : k)⁻¹) •
        ∑ π : Equiv.Perm (Fin t), (Equiv.Perm.sign π : ℤ) •
          simpDiffV (alphaCup p hW Ã A L hL t (w ∘ π)) s q σ := by
    cases q with
    | zero => simp only [fV, LinearMap.zero_apply, simpDiffV, smul_zero, Finset.sum_const_zero]
    | succ q' =>
      simp only [fV, LinearMap.smul_apply, LinearMap.comp_apply, thetaLocal_ιMulti,
        simpDiffV, map_smul, map_sum, map_zsmul, ← smul_comm (algebraMap k A _), Finset.smul_sum]
      congr 1; funext π
      rw [smul_comm ((-1 : ℤ) ^ s) ((Equiv.Perm.sign π : ℤ))]
  have hfeq : f (exteriorPower.ιMulti A t w) =
      algebraMap k A (((t.factorial : ℕ) : k)⁻¹) •
        ∑ π : Equiv.Perm (Fin t), (Equiv.Perm.sign π : ℤ) •
          (simpDiffH (alphaCup p hW Ã A L hL t (w ∘ π)) s q σ +
           simpDiffV (alphaCup p hW Ã A L hL t (w ∘ π)) s q σ) := by
    rw [show f (exteriorPower.ιMulti A t w) =
      fH (exteriorPower.ιMulti A t w) + fV (exteriorPower.ιMulti A t w) from rfl,
      hH, hV, ← smul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun π _ ↦ (smul_add _ _ _).symm
  rw [hfeq]
  have hz : ∀ π : Equiv.Perm (Fin t),
      simpDiffH (alphaCup p hW Ã A L hL t (w ∘ π)) s q σ +
        simpDiffV (alphaCup p hW Ã A L hL t (w ∘ π)) s q σ = 0 := fun π ↦
    isTotCocycle_alphaCup p hW Ã A L hL t (w ∘ π) s q σ
  simp only [hz, smul_zero, Finset.sum_const_zero, smul_zero]

lemma thetaLocal_eq_zero_of_ne {M : ℕ} (L : Fin M → (Ã →ₐ[W₂] Ã))
    (hL : ∀ i, IsFrobLift p Ã A (L i)) (t : ℕ) (ht : t < p)
    (s q : ℕ) (hsq : s + q ≠ t) (σ : Simplex M s) (ω : ⋀[A]^t Ω[A⁄k]) :
    thetaLocal p hW Ã A L hL t ht s q σ ω = 0 := by
  suffices h : thetaLocal p hW Ã A L hL t ht s q σ = 0 from LinearMap.congr_fun h ω
  apply exteriorPower.alternatingMapLinearEquiv.symm.injective
  apply AlternatingMap.ext; intro w
  change thetaLocal p hW Ã A L hL t ht s q σ (exteriorPower.ιMulti A t w) = 0
  rw [thetaLocal_ιMulti]
  simp only [alphaCup_eq_zero_of_ne p hW Ã A L hL t _ s q hsq σ, smul_zero,
    Finset.sum_const_zero, smul_zero]

/-- In Čech degree `0`, `thetaLocal` agrees with `liftPhi (L i) t`. -/
theorem thetaLocal_zero_single {M : ℕ} (L : Fin M → (Ã →ₐ[W₂] Ã))
    (hL : ∀ i, IsFrobLift p Ã A (L i)) (t : ℕ) (ht : t < p) (i : Fin M)
    (ω : ⋀[A]^t Ω[A⁄k]) :
    thetaLocal p hW Ã A L hL t ht 0 t (Simplex.single i) ω =
      liftPhi p hW Ã A (L i) (hL i) t ω := by
  suffices h : thetaLocal p hW Ã A L hL t ht 0 t (Simplex.single i) =
      liftPhi p hW Ã A (L i) (hL i) t from LinearMap.congr_fun h ω
  apply exteriorPower.alternatingMapLinearEquiv.symm.injective
  apply AlternatingMap.ext; intro w
  change thetaLocal p hW Ã A L hL t ht 0 t (Simplex.single i) (exteriorPower.ιMulti A t w) =
    liftPhi p hW Ã A (L i) (hL i) t (exteriorPower.ιMulti A t w)
  rw [thetaLocal_ιMulti]
  have hterm : ∀ π : Equiv.Perm (Fin t),
      (Equiv.Perm.sign π : ℤ) • alphaCup p hW Ã A L hL t (w ∘ π) 0 t (Simplex.single i) =
        liftPhi p hW Ã A (L i) (hL i) t (exteriorPower.ιMulti A t w) := fun π ↦ by
    rw [alphaCup_zero_single, (exteriorPower.ιMulti A t).map_perm w π,
      Units.smul_def, map_zsmul, smul_smul]
    have hsq : (Equiv.Perm.sign π : ℤ) * (Equiv.Perm.sign π : ℤ) = 1 := by
      have h := Units.val_mul (Equiv.Perm.sign π) (Equiv.Perm.sign π)
      rw [Int.units_mul_self, Units.val_one] at h
      exact h.symm
    rw [hsq, one_zsmul]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hnotdvd : ¬ p ∣ t.factorial := by
    clear w hterm ω
    induction t with
    | zero => exact Nat.not_dvd_of_pos_of_lt Nat.zero_lt_one hp.out.one_lt
    | succ t ih =>
      rw [Nat.factorial_succ]
      intro hd
      rcases hp.out.dvd_mul.mp hd with h1 | h2
      · exact absurd (Nat.le_of_dvd (Nat.succ_pos t) h1) (not_le.mpr ht)
      · exact ih (Nat.lt_of_succ_lt ht) h2
  have hfac_ne : ((t.factorial : ℕ) : k) ≠ 0 := by
    intro h0
    exact hnotdvd ((CharP.cast_eq_zero_iff k p t.factorial).mp h0)
  apply FrobMod.ext
  rw [FrobMod.smul_val, ← map_pow, hW.frob_id, ← Nat.cast_smul_eq_nsmul A,
    ← map_natCast (algebraMap k A), FrobMod.smul_val, ← map_pow, hW.frob_id,
    smul_smul, ← map_mul, inv_mul_cancel₀ hfac_ne, map_one, one_smul]

lemma thetaLocal_reindex {M M' : ℕ} (f : Fin M' ↪o Fin M)
    (L : Fin M → (Ã →ₐ[W₂] Ã)) (hL : ∀ i, IsFrobLift p Ã A (L i))
    (t : ℕ) (ht : t < p) (s q : ℕ) (σ : Simplex M' s) (ω : ⋀[A]^t Ω[A⁄k]) :
    thetaLocal p hW Ã A (L ∘ f) (fun i ↦ hL (f i)) t ht s q σ ω =
      thetaLocal p hW Ã A L hL t ht s q ⟨f ∘ σ.1, f.strictMono.comp σ.2⟩ ω := by
  suffices h : thetaLocal p hW Ã A (L ∘ f) (fun i ↦ hL (f i)) t ht s q σ =
      thetaLocal p hW Ã A L hL t ht s q ⟨f ∘ σ.1, f.strictMono.comp σ.2⟩ from
    LinearMap.congr_fun h ω
  apply exteriorPower.alternatingMapLinearEquiv.symm.injective
  apply AlternatingMap.ext; intro w
  change thetaLocal p hW Ã A (L ∘ f) (fun i ↦ hL (f i)) t ht s q σ (exteriorPower.ιMulti A t w) =
    thetaLocal p hW Ã A L hL t ht s q ⟨f ∘ σ.1, f.strictMono.comp σ.2⟩ (exteriorPower.ιMulti A t w)
  simp only [thetaLocal_ιMulti, alphaCup_reindex]

lemma alphaCup_natural {Bl B : Type u} [CommRing Bl] [CommRing B]
    [Algebra W₂ Bl] [Algebra W₂ B] [Algebra k B] [Algebra Bl B]
    [IsScalarTower W₂ k B] [IsScalarTower W₂ Bl B] [Algebra.IsPushout W₂ k Bl B]
    [Algebra.Smooth W₂ Bl]
    (j : Ã →ₐ[W₂] Bl) (j₀ : A →ₐ[k] B)
    (hj : ∀ x : Ã, j₀ (algebraMap Ã A x) = algebraMap Bl B (j x))
    {M : ℕ} (LA : Fin M → (Ã →ₐ[W₂] Ã)) (hLA : ∀ i, IsFrobLift p Ã A (LA i))
    (LB : Fin M → (Bl →ₐ[W₂] Bl)) (hLB : ∀ i, IsFrobLift p Bl B (LB i))
    (hcomm : ∀ i x, j (LA i x) = LB i (j x))
    (t : ℕ) (w : Fin t → Ω[A⁄k]) (s q : ℕ) (σ : Simplex M s) :
    extPowerMap k A j₀ q (alphaCup p hW Ã A LA hLA t w s q σ).val =
      (alphaCup p hW Bl B LB hLB t (kaehlerAlgMap j₀ ∘ w) s q σ).val := by
  induction t generalizing s q with
  | zero =>
    cases s with
    | zero =>
      cases q with
      | zero =>
        apply Subtype.ext
        simp only [alphaCup, unitCochain, FrobMod.val_mk, extPowerMap_coe,
          exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply, List.ofFn_zero,
          List.prod_nil, map_one]
      | succ q' => simp only [alphaCup, unitCochain, FrobMod.zero_val, map_zero]
    | succ s' => simp only [alphaCup, unitCochain, FrobMod.zero_val, map_zero]
  | succ t ih =>
    simp only [alphaCup, cupAlpha, FrobMod.add_val, map_add]
    congr 1
    · cases q with
      | zero => simp only [FrobMod.zero_val, map_zero]
      | succ q' =>
        rw [frobMod_zsmul_val, frobMod_zsmul_val, map_zsmul]
        congr 1
        apply Subtype.ext
        rw [extPowerMap_coe, frobWedge1_val_coe, frobWedge1_val_coe, map_mul,
          extAlgMap_ι_eq_kaehlerAlgMap,
          liftPhi1_natural p hW Ã A Bl B j j₀ hj (LA (σ.1 0)) (hLA (σ.1 0))
            (LB (σ.1 0)) (hLB (σ.1 0)) (hcomm (σ.1 0))]
        have hrec := congrArg Subtype.val (ih (w ∘ Fin.succ) s q' σ)
        rw [extPowerMap_coe] at hrec
        rw [hrec]
        rfl
    · cases s with
      | zero => simp only [FrobMod.zero_val, map_zero]
      | succ s' =>
        rw [frobScalarMul_val, frobScalarMul_val, extPowerMap_smul,
          liftHomotopy_natural p hW Ã A Bl B j j₀ hj _ _ _ _ _ _ _ _ (hcomm _) (hcomm _),
          ih (w ∘ Fin.succ) s' q (σ.face 0)]
        rfl

/-- Naturality of `thetaLocal` with respect to a morphism `(j, j₀) : (Ã, A) → (Bl, B)` commuting
with the Frobenius lifts. -/
theorem thetaLocal_natural {Bl B : Type u} [CommRing Bl] [CommRing B]
    [Algebra W₂ Bl] [Algebra W₂ B] [Algebra k B] [Algebra Bl B]
    [IsScalarTower W₂ k B] [IsScalarTower W₂ Bl B] [Algebra.IsPushout W₂ k Bl B]
    [Algebra.Smooth W₂ Bl]
    (j : Ã →ₐ[W₂] Bl) (j₀ : A →ₐ[k] B)
    (hj : ∀ x : Ã, j₀ (algebraMap Ã A x) = algebraMap Bl B (j x))
    {M : ℕ} (LA : Fin M → (Ã →ₐ[W₂] Ã)) (hLA : ∀ i, IsFrobLift p Ã A (LA i))
    (LB : Fin M → (Bl →ₐ[W₂] Bl)) (hLB : ∀ i, IsFrobLift p Bl B (LB i))
    (hcomm : ∀ i x, j (LA i x) = LB i (j x))
    (t : ℕ) (ht : t < p) (s q : ℕ) (σ : Simplex M s) (ω : ⋀[A]^t Ω[A⁄k]) :
    extPowerMap k A j₀ q (thetaLocal p hW Ã A LA hLA t ht s q σ ω).val =
      (thetaLocal p hW Bl B LB hLB t ht s q σ (extPowerMap k A j₀ t ω)).val := by
  let _ : Algebra A B := j₀.toRingHom.toAlgebra
  let _ : Module A (FrobMod p k B (⋀[B]^q Ω[B⁄k])) := Module.compHom _ j₀.toRingHom
  let L₁ : ⋀[A]^t Ω[A⁄k] →ₗ[A] FrobMod p k B (⋀[B]^q Ω[B⁄k]) :=
    { toFun x := FrobMod.mk (extPowerMap k A j₀ q (thetaLocal p hW Ã A LA hLA t ht s q σ x).val)
      map_add' x y := FrobMod.ext (by simp only [map_add, FrobMod.add_val])
      map_smul' a x := FrobMod.ext (by
        simp only [RingHom.id_apply, map_smul, FrobMod.smul_val, extPowerMap_smul, map_pow]
        rfl) }
  let L₂ : ⋀[A]^t Ω[A⁄k] →ₗ[A] FrobMod p k B (⋀[B]^q Ω[B⁄k]) :=
    { toFun x := thetaLocal p hW Bl B LB hLB t ht s q σ (extPowerMap k A j₀ t x)
      map_add' x y := by simp only [map_add]
      map_smul' a x := by
        rw [extPowerMap_smul, map_smul]
        rfl }
  suffices h : L₁ = L₂ from congrArg FrobMod.val (LinearMap.congr_fun h ω)
  apply exteriorPower.alternatingMapLinearEquiv.symm.injective
  apply AlternatingMap.ext; intro w
  apply FrobMod.ext
  change extPowerMap k A j₀ q
      (thetaLocal p hW Ã A LA hLA t ht s q σ (exteriorPower.ιMulti A t w)).val =
    (thetaLocal p hW Bl B LB hLB t ht s q σ
      (extPowerMap k A j₀ t (exteriorPower.ιMulti A t w))).val
  have hext : extPowerMap k A j₀ t (exteriorPower.ιMulti A t w) =
      exteriorPower.ιMulti B t (kaehlerAlgMap j₀ ∘ w) := by
    apply Subtype.ext
    rw [extPowerMap_coe, exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe]
    clear L₁ L₂ ht ω
    induction t with
    | zero => simp [ExteriorAlgebra.ιMulti_apply]
    | succ t iht =>
      rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply, map_mul,
        extAlgMap_ι_eq_kaehlerAlgMap, iht (Matrix.vecTail w)]
      rfl
  rw [hext, thetaLocal_ιMulti, thetaLocal_ιMulti, FrobMod.smul_val, FrobMod.smul_val,
    extPowerMap_smul, map_pow, j₀.commutes, FrobMod.sum_val, FrobMod.sum_val, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [frobMod_zsmul_val, frobMod_zsmul_val, map_zsmul,
    alphaCup_natural p hW Ã A j j₀ hj LA hLA LB hLB hcomm]
  rfl

end ThetaLocal

end

end AlgebraicGeometry
