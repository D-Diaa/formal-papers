module

public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Opposite
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Algebra.Quaternion
public import Mathlib.Algebra.Star.Module
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# $\varepsilon$-Hermitian Modules and Hermitian Witt Groups

This file develops the theory of $\varepsilon$-hermitian forms over an associative ring with
involution $(A, \sigma)$, acting on right $A$-modules (modeled as left $A^{\mathrm{op}}$-modules
via `Module Aᵐᵒᵖ M`), following Knus (*Quadratic and Hermitian Forms over Rings*, Ch. I),
Knus–Merkurjev–Rost–Tignol (*The Book of Involutions*, §4), and Scharlau (*Quadratic and
Hermitian Forms*, Ch. 7).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `HermitianForm.EpsilonHermitianForm`: an $\varepsilon$-hermitian sesquilinear form
  $h : M \times M \to A$ on a right $A$-module $M$ for $\varepsilon \in \{\pm 1\}$.
* `HermitianForm.EpsilonHermitianForm.toDual` and `IsNondegenerate`: the right-linear dual map
  $M \to \mathrm{Hom}_{A^{\mathrm{op}}}(M, A)$ and bijectivity (nondegeneracy).
* `HermitianForm.EpsilonHermitianForm.IsNondegenerate.adjoint` and `adjointStarRing`: the adjoint
  involution $\sigma_h$ on $\mathrm{End}_{A^{\mathrm{op}}}(M)$ for a nondegenerate form $h$.
* `HermitianForm.IsometryEquiv`, `orthSum`, `zeroForm`, `diagForm`, `unitForm`,
  `hyperbolicPlane`, `hyperbolicOnFree`: isometries, orthogonal sums, diagonal and hyperbolic
  forms.
* `HermitianForm.EpsilonHermitianForm.IsLagrangian`, `IsMetabolic`, and `IsHyperbolic`:
  direct-summand Lagrangian submodules ($L = L^\perp$), metabolic modules, and hyperbolic
  $\varepsilon$-hermitian modules.
-/

public section

namespace HermitianForm

universe u v w

/-! ### $\varepsilon$-Hermitian forms on right $A$-modules -/

/-- An $\varepsilon$-hermitian form on a right $A$-module `M` (modeled via `Module Aᵐᵒᵖ M`)
over a ring with involution `(A, star)` and sign `ε : ℤˣ`. It is right $A$-linear in the
second variable and satisfies `star (h u v) = (ε : ℤ) • h v u`. -/
structure EpsilonHermitianForm (A : Type u) (M : Type v) [Ring A] [StarRing A]
    [AddCommGroup M] [Module Aᵐᵒᵖ M] (ε : ℤˣ) where
  /-- The underlying pairing `M → M → A`. -/
  toFun : M → M → A
  /-- Additivity in the second argument. -/
  map_add_right' : ∀ u v₁ v₂, toFun u (v₁ + v₂) = toFun u v₁ + toFun u v₂
  /-- Right $A$-linearity in the second argument. -/
  map_smul_right' : ∀ u v (a : A), toFun u (MulOpposite.op a • v) = toFun u v * a
  /-- The $\varepsilon$-hermitian symmetry condition `star (h u v) = ε • h v u`. -/
  hermitian' : ∀ u v, star (toFun u v) = (ε : ℤ) • toFun v u

section Basic

variable {A : Type u} {M : Type v} [Ring A] [StarRing A] [AddCommGroup M] [Module Aᵐᵒᵖ M]
  {ε : ℤˣ}

instance : CoeFun (EpsilonHermitianForm A M ε) (fun _ ↦ M → M → A) :=
  ⟨EpsilonHermitianForm.toFun⟩

namespace EpsilonHermitianForm

@[simp]
theorem mk_apply (f : M → M → A) (hadd hsmul hherm) (u v : M) :
    (⟨f, hadd, hsmul, hherm⟩ : EpsilonHermitianForm A M ε) u v = f u v :=
  rfl

@[ext]
theorem ext {h₁ h₂ : EpsilonHermitianForm A M ε} (H : ∀ u v, h₁ u v = h₂ u v) : h₁ = h₂ := by
  cases h₁; cases h₂
  congr 1
  funext u v
  exact H u v

omit [StarRing A] in
private theorem units_zsmul_zsmul (ε : ℤˣ) (x : A) : (ε : ℤ) • ((ε : ℤ) • x) = x := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

@[simp]
theorem add_right (h : EpsilonHermitianForm A M ε) (u v₁ v₂ : M) :
    h u (v₁ + v₂) = h u v₁ + h u v₂ :=
  h.map_add_right' u v₁ v₂

@[simp]
theorem op_smul_right (h : EpsilonHermitianForm A M ε) (u v : M) (a : A) :
    h u (MulOpposite.op a • v) = h u v * a :=
  h.map_smul_right' u v a

theorem smul_right_op (h : EpsilonHermitianForm A M ε) (u v : M) (a : Aᵐᵒᵖ) :
    h u (a • v) = h u v * MulOpposite.unop a := by
  simpa only [MulOpposite.op_unop] using h.op_smul_right u v (MulOpposite.unop a)

theorem star_apply (h : EpsilonHermitianForm A M ε) (u v : M) :
    star (h u v) = (ε : ℤ) • h v u :=
  h.hermitian' u v

theorem apply_eq_zsmul_star (h : EpsilonHermitianForm A M ε) (u v : M) :
    h u v = (ε : ℤ) • star (h v u) := by
  rw [h.star_apply v u, units_zsmul_zsmul]

@[simp]
theorem add_left (h : EpsilonHermitianForm A M ε) (u₁ u₂ v : M) :
    h (u₁ + u₂) v = h u₁ v + h u₂ v := by
  rw [h.apply_eq_zsmul_star, h.add_right, star_add, smul_add,
    ← h.apply_eq_zsmul_star, ← h.apply_eq_zsmul_star]

@[simp]
theorem op_smul_left (h : EpsilonHermitianForm A M ε) (u v : M) (a : A) :
    h (MulOpposite.op a • u) v = star a * h u v := by
  rw [h.apply_eq_zsmul_star, h.op_smul_right, star_mul, ← mul_smul_comm,
    ← h.apply_eq_zsmul_star]

theorem smul_left_op (h : EpsilonHermitianForm A M ε) (u v : M) (a : Aᵐᵒᵖ) :
    h (a • u) v = star (MulOpposite.unop a) * h u v := by
  simpa only [MulOpposite.op_unop] using h.op_smul_left u v (MulOpposite.unop a)

@[simp]
theorem zero_right (h : EpsilonHermitianForm A M ε) (u : M) : h u 0 = 0 := by
  have h0 : h u 0 = h u 0 + h u 0 := by
    have h' := h.add_right u 0 0
    rwa [add_zero] at h'
  have h1 : h u 0 + 0 = h u 0 + h u 0 := by rw [add_zero]; exact h0
  exact (add_left_cancel h1).symm

@[simp]
theorem zero_left (h : EpsilonHermitianForm A M ε) (v : M) : h 0 v = 0 := by
  rw [h.apply_eq_zsmul_star, h.zero_right, star_zero, smul_zero]

@[simp]
theorem neg_right (h : EpsilonHermitianForm A M ε) (u v : M) : h u (-v) = -h u v := by
  apply eq_neg_of_add_eq_zero_left
  rw [← h.add_right, neg_add_cancel, h.zero_right]

@[simp]
theorem neg_left (h : EpsilonHermitianForm A M ε) (u v : M) : h (-u) v = -h u v := by
  apply eq_neg_of_add_eq_zero_left
  rw [← h.add_left, neg_add_cancel, h.zero_left]

@[simp]
theorem sub_right (h : EpsilonHermitianForm A M ε) (u v₁ v₂ : M) :
    h u (v₁ - v₂) = h u v₁ - h u v₂ := by
  rw [sub_eq_add_neg, h.add_right, h.neg_right, sub_eq_add_neg]

@[simp]
theorem sub_left (h : EpsilonHermitianForm A M ε) (u₁ u₂ v : M) :
    h (u₁ - u₂) v = h u₁ v - h u₂ v := by
  rw [sub_eq_add_neg, h.add_left, h.neg_left, sub_eq_add_neg]

@[simp]
theorem zsmul_right (h : EpsilonHermitianForm A M ε) (n : ℤ) (u v : M) :
    h u (n • v) = n • h u v := by
  let f : M →+ A := ⟨⟨h u, h.zero_right u⟩, h.add_right u⟩
  exact f.map_zsmul n v

@[simp]
theorem zsmul_left (h : EpsilonHermitianForm A M ε) (n : ℤ) (u v : M) :
    h (n • u) v = n • h u v := by
  let f : M →+ A := ⟨⟨fun x ↦ h x v, h.zero_left v⟩, fun x y ↦ h.add_left x y v⟩
  exact f.map_zsmul n u

theorem sum_right {ι : Type*} (h : EpsilonHermitianForm A M ε) (s : Finset ι)
    (u : M) (f : ι → M) : h u (∑ i ∈ s, f i) = ∑ i ∈ s, h u (f i) := by
  let g : M →+ A := ⟨⟨h u, h.zero_right u⟩, h.add_right u⟩
  exact map_sum g f s

theorem sum_left {ι : Type*} (h : EpsilonHermitianForm A M ε) (s : Finset ι)
    (f : ι → M) (v : M) : h (∑ i ∈ s, f i) v = ∑ i ∈ s, h (f i) v := by
  let g : M →+ A := ⟨⟨fun x ↦ h x v, h.zero_left v⟩, fun x y ↦ h.add_left x y v⟩
  exact map_sum g f s

/-! #### Zero and negation of an $\varepsilon$-hermitian form -/

instance : Zero (EpsilonHermitianForm A M ε) where
  zero :=
    { toFun := fun _ _ ↦ 0
      map_add_right' := fun _ _ _ ↦ (add_zero 0).symm
      map_smul_right' := fun _ _ _ ↦ (zero_mul _).symm
      hermitian' := fun _ _ ↦ by simp }

@[simp]
theorem zero_apply (u v : M) : (0 : EpsilonHermitianForm A M ε) u v = 0 :=
  rfl

instance : Neg (EpsilonHermitianForm A M ε) where
  neg h :=
    { toFun := fun u v ↦ -h u v
      map_add_right' := fun u v₁ v₂ ↦ by rw [h.add_right, neg_add]
      map_smul_right' := fun u v a ↦ by rw [h.op_smul_right, neg_mul]
      hermitian' := fun u v ↦ by rw [star_neg, h.star_apply, smul_neg] }

@[simp]
theorem neg_apply (h : EpsilonHermitianForm A M ε) (u v : M) : (-h) u v = -h u v :=
  rfl

@[simp]
theorem neg_neg_form (h : EpsilonHermitianForm A M ε) : -(-h) = h := by
  ext u v; simp

/-! #### Compatibility with a commutative base ring -/

theorem smul_right {K : Type*} [CommRing K] [Algebra K A] [Module K M]
    [IsScalarTower K Aᵐᵒᵖ M] (h : EpsilonHermitianForm A M ε) (c : K) (u v : M) :
    h u (c • v) = c • h u v := by
  have hc : c • v = MulOpposite.op (algebraMap K A c) • v := by
    rw [← MulOpposite.algebraMap_apply, algebraMap_smul]
  rw [hc, h.op_smul_right, ← Algebra.commutes, ← Algebra.smul_def]

theorem smul_left_star {K : Type*} [CommRing K] [StarRing K] [Algebra K A]
    [StarModule K A] [Module K M] [IsScalarTower K Aᵐᵒᵖ M]
    (h : EpsilonHermitianForm A M ε) (c : K) (u v : M) :
    h (c • u) v = star c • h u v := by
  have hc : c • u = MulOpposite.op (algebraMap K A c) • u := by
    rw [← MulOpposite.algebraMap_apply, algebraMap_smul]
  rw [hc, h.op_smul_left, Algebra.algebraMap_eq_smul_one, star_smul, star_one,
    smul_mul_assoc, one_mul]

theorem smul_left {K : Type*} [CommRing K] [StarRing K] [TrivialStar K] [Algebra K A]
    [StarModule K A] [Module K M] [IsScalarTower K Aᵐᵒᵖ M]
    (h : EpsilonHermitianForm A M ε) (c : K) (u v : M) :
    h (c • u) v = c • h u v := by
  rw [h.smul_left_star, star_trivial]

/-! #### Dual map and nondegeneracy -/

/-- The right $A$-linear functional `v ↦ h u v` associated to `u : M`. -/
@[expose]
def toRightLinear (h : EpsilonHermitianForm A M ε) (u : M) : M →ₗ[Aᵐᵒᵖ] A where
  toFun v := h u v
  map_add' v₁ v₂ := h.add_right u v₁ v₂
  map_smul' a v := by
    simp only [RingHom.id_apply]
    rw [h.smul_right_op u v a]
    rfl

theorem toRightLinear_def (h : EpsilonHermitianForm A M ε) (u : M) :
    h.toRightLinear u =
      { toFun := fun v ↦ h u v
        map_add' := fun v₁ v₂ ↦ h.add_right u v₁ v₂
        map_smul' := fun a v ↦ by
          simp only [RingHom.id_apply]
          rw [h.smul_right_op u v a]
          rfl } :=
  rfl

@[simp]
theorem toRightLinear_apply (h : EpsilonHermitianForm A M ε) (u v : M) :
    h.toRightLinear u v = h u v :=
  rfl

/-- The dual map `M → (M →ₗ[Aᵐᵒᵖ] A)` sending `u` to `v ↦ h u v`. -/
@[expose]
def toDual (h : EpsilonHermitianForm A M ε) : M → (M →ₗ[Aᵐᵒᵖ] A) :=
  fun u ↦ h.toRightLinear u

theorem toDual_def (h : EpsilonHermitianForm A M ε) :
    h.toDual = fun u ↦ h.toRightLinear u :=
  rfl

@[simp]
theorem toDual_apply (h : EpsilonHermitianForm A M ε) (u v : M) :
    h.toDual u v = h u v :=
  rfl

/-- An $\varepsilon$-hermitian form is nondegenerate (unimodular / nonsingular) if its dual map
`M → (M →ₗ[Aᵐᵒᵖ] A)` is bijective. -/
@[expose]
def IsNondegenerate (h : EpsilonHermitianForm A M ε) : Prop :=
  Function.Bijective h.toDual

theorem isNondegenerate_def (h : EpsilonHermitianForm A M ε) :
    h.IsNondegenerate = Function.Bijective h.toDual :=
  rfl

theorem isNondegenerate_iff (h : EpsilonHermitianForm A M ε) :
    h.IsNondegenerate ↔ Function.Bijective h.toDual :=
  Iff.rfl

end EpsilonHermitianForm

/-! #### Adjoint involution on $\mathrm{End}_{A^{\mathrm{op}}}(M)$ -/

namespace EpsilonHermitianForm.IsNondegenerate

variable {h : EpsilonHermitianForm A M ε}

/-- The bijection `M ≃ (M →ₗ[Aᵐᵒᵖ] A)` induced by a nondegenerate form. -/
@[expose]
noncomputable def toDualEquiv (hh : h.IsNondegenerate) : M ≃ (M →ₗ[Aᵐᵒᵖ] A) :=
  Equiv.ofBijective h.toDual hh

theorem toDualEquiv_def (hh : h.IsNondegenerate) :
    hh.toDualEquiv = Equiv.ofBijective h.toDual hh :=
  rfl

@[simp]
theorem toDualEquiv_apply (hh : h.IsNondegenerate) (u : M) :
    hh.toDualEquiv u = h.toDual u :=
  rfl

/-- The inverse of `h.toDual` for a nondegenerate form `h`. -/
@[expose]
noncomputable def dualInv (hh : h.IsNondegenerate) : (M →ₗ[Aᵐᵒᵖ] A) → M :=
  hh.toDualEquiv.symm

theorem dualInv_def (hh : h.IsNondegenerate) :
    hh.dualInv = hh.toDualEquiv.symm :=
  rfl

@[simp]
theorem apply_dualInv (hh : h.IsNondegenerate) (φ : M →ₗ[Aᵐᵒᵖ] A) (v : M) :
    h (hh.dualInv φ) v = φ v := by
  have h1 : h.toDual (hh.dualInv φ) = φ := hh.toDualEquiv.apply_symm_apply φ
  exact DFunLike.congr_fun h1 v

@[simp]
theorem dualInv_toDual (hh : h.IsNondegenerate) (u : M) :
    hh.dualInv (h.toDual u) = u :=
  hh.toDualEquiv.symm_apply_apply u

theorem eq_of_forall_apply_eq (hh : h.IsNondegenerate) {u₁ u₂ : M}
    (H : ∀ v, h u₁ v = h u₂ v) : u₁ = u₂ := by
  apply hh.1
  ext v
  exact H v

theorem eq_of_forall_apply_eq_right (hh : h.IsNondegenerate) {v₁ v₂ : M}
    (H : ∀ u, h u v₁ = h u v₂) : v₁ = v₂ := by
  apply hh.eq_of_forall_apply_eq
  intro u
  rw [h.apply_eq_zsmul_star v₁ u, h.apply_eq_zsmul_star v₂ u, H u]

theorem neg (hh : h.IsNondegenerate) : (-h).IsNondegenerate := by
  constructor
  · intro u₁ u₂ hu
    apply hh.eq_of_forall_apply_eq
    intro v
    have hv := DFunLike.congr_fun hu v
    simpa only [EpsilonHermitianForm.toDual_apply, EpsilonHermitianForm.neg_apply,
      neg_inj] using hv
  · intro φ
    refine ⟨hh.dualInv (-φ), ?_⟩
    ext v
    simp only [EpsilonHermitianForm.toDual_apply, EpsilonHermitianForm.neg_apply,
      hh.apply_dualInv, LinearMap.neg_apply, neg_neg]

private theorem apply_dualInv_comp (hh : h.IsNondegenerate) (f : Module.End Aᵐᵒᵖ M)
    (u v : M) : h u (hh.dualInv ((h.toRightLinear v).comp f)) = h (f u) v := by
  rw [h.apply_eq_zsmul_star, hh.apply_dualInv, LinearMap.comp_apply,
    EpsilonHermitianForm.toRightLinear_apply, ← h.apply_eq_zsmul_star]

/-- The adjoint endomorphism `σ_h(f)` of `f : Module.End Aᵐᵒᵖ M` with respect to a
nondegenerate $\varepsilon$-hermitian form `h`, characterized by
`h (f u) v = h u (hh.adjoint f v)`. -/
@[expose]
noncomputable def adjoint (hh : h.IsNondegenerate) (f : Module.End Aᵐᵒᵖ M) :
    Module.End Aᵐᵒᵖ M where
  toFun v := hh.dualInv ((h.toRightLinear v).comp f)
  map_add' v₁ v₂ := by
    apply hh.eq_of_forall_apply_eq_right
    intro u
    rw [h.add_right, apply_dualInv_comp, apply_dualInv_comp, apply_dualInv_comp, h.add_right]
  map_smul' a v := by
    simp only [RingHom.id_apply]
    apply hh.eq_of_forall_apply_eq_right
    intro u
    rw [h.smul_right_op, apply_dualInv_comp, apply_dualInv_comp, h.smul_right_op]

theorem adjoint_apply_def (hh : h.IsNondegenerate) (f : Module.End Aᵐᵒᵖ M) (v : M) :
    hh.adjoint f v = hh.dualInv ((h.toRightLinear v).comp f) :=
  rfl

theorem apply_adjoint (hh : h.IsNondegenerate) (f : Module.End Aᵐᵒᵖ M) (u v : M) :
    h u (hh.adjoint f v) = h (f u) v :=
  apply_dualInv_comp hh f u v

theorem eq_adjoint_iff (hh : h.IsNondegenerate) {f g : Module.End Aᵐᵒᵖ M} :
    g = hh.adjoint f ↔ ∀ u v, h (f u) v = h u (g v) := by
  constructor
  · rintro rfl u v
    exact (hh.apply_adjoint f u v).symm
  · intro H
    ext v
    apply hh.eq_of_forall_apply_eq_right
    intro u
    rw [hh.apply_adjoint, H u v]

@[simp]
theorem adjoint_id (hh : h.IsNondegenerate) : hh.adjoint LinearMap.id = LinearMap.id := by
  symm
  rw [hh.eq_adjoint_iff]
  intro u v
  rfl

@[simp]
theorem adjoint_one (hh : h.IsNondegenerate) : hh.adjoint 1 = 1 :=
  hh.adjoint_id

@[simp]
theorem adjoint_zero (hh : h.IsNondegenerate) : hh.adjoint 0 = 0 := by
  symm
  rw [hh.eq_adjoint_iff]
  intro u v
  simp

@[simp]
theorem adjoint_add (hh : h.IsNondegenerate) (f g : Module.End Aᵐᵒᵖ M) :
    hh.adjoint (f + g) = hh.adjoint f + hh.adjoint g := by
  symm
  rw [hh.eq_adjoint_iff]
  intro u v
  simp only [LinearMap.add_apply, EpsilonHermitianForm.add_left,
    EpsilonHermitianForm.add_right, hh.apply_adjoint]

@[simp]
theorem adjoint_comp (hh : h.IsNondegenerate) (f g : Module.End Aᵐᵒᵖ M) :
    hh.adjoint (f ∘ₗ g) = hh.adjoint g ∘ₗ hh.adjoint f := by
  symm
  rw [hh.eq_adjoint_iff]
  intro u v
  simp only [LinearMap.comp_apply, hh.apply_adjoint]

@[simp]
theorem adjoint_mul (hh : h.IsNondegenerate) (f g : Module.End Aᵐᵒᵖ M) :
    hh.adjoint (f * g) = hh.adjoint g * hh.adjoint f :=
  hh.adjoint_comp f g

@[simp]
theorem adjoint_adjoint (hh : h.IsNondegenerate) (f : Module.End Aᵐᵒᵖ M) :
    hh.adjoint (hh.adjoint f) = f := by
  symm
  rw [hh.eq_adjoint_iff]
  intro u v
  rw [h.apply_eq_zsmul_star (hh.adjoint f u) v, hh.apply_adjoint,
    ← h.apply_eq_zsmul_star]

/-- The adjoint `StarRing` structure on `Module.End Aᵐᵒᵖ M` induced by a nondegenerate
$\varepsilon$-hermitian form `h`. Provided as a named definition rather than a global instance. -/
@[expose, instance_reducible]
noncomputable def adjointStarRing (hh : h.IsNondegenerate) : StarRing (Module.End Aᵐᵒᵖ M) where
  star := hh.adjoint
  star_involutive := hh.adjoint_adjoint
  star_mul := hh.adjoint_mul
  star_add := hh.adjoint_add

theorem adjointStarRing_def (hh : h.IsNondegenerate) :
    hh.adjointStarRing =
      { star := hh.adjoint
        star_involutive := hh.adjoint_adjoint
        star_mul := hh.adjoint_mul
        star_add := hh.adjoint_add } :=
  rfl

@[simp]
theorem adjointStarRing_star (hh : h.IsNondegenerate) (f : Module.End Aᵐᵒᵖ M) :
    @Star.star _ hh.adjointStarRing.toStar f = hh.adjoint f :=
  rfl

end EpsilonHermitianForm.IsNondegenerate

end Basic

/-! ### Isometries, orthogonal sums, diagonal forms, and hyperbolic spaces -/

section Constructions

variable {A : Type u} [Ring A] [StarRing A] {ε : ℤˣ}
  {M₁ : Type v} {M₂ : Type w} {M₃ : Type*}
  [AddCommGroup M₁] [Module Aᵐᵒᵖ M₁]
  [AddCommGroup M₂] [Module Aᵐᵒᵖ M₂]
  [AddCommGroup M₃] [Module Aᵐᵒᵖ M₃]

/-- An isometry between two $\varepsilon$-hermitian right $A$-modules: an $A^{\mathrm{op}}$-linear
equivalence preserving the forms. -/
structure IsometryEquiv (h₁ : EpsilonHermitianForm A M₁ ε) (h₂ : EpsilonHermitianForm A M₂ ε)
    extends M₁ ≃ₗ[Aᵐᵒᵖ] M₂ where
  /-- Preservation of the $\varepsilon$-hermitian form. -/
  map_form' : ∀ u v, h₂ (toLinearEquiv u) (toLinearEquiv v) = h₁ u v

namespace IsometryEquiv

instance {h₁ : EpsilonHermitianForm A M₁ ε} {h₂ : EpsilonHermitianForm A M₂ ε} :
    CoeFun (IsometryEquiv h₁ h₂) (fun _ ↦ M₁ → M₂) :=
  ⟨fun e ↦ e.toLinearEquiv⟩

@[ext]
theorem ext {h₁ : EpsilonHermitianForm A M₁ ε} {h₂ : EpsilonHermitianForm A M₂ ε}
    {e₁ e₂ : IsometryEquiv h₁ h₂} (H : ∀ u, e₁ u = e₂ u) : e₁ = e₂ := by
  cases e₁; cases e₂
  congr 1
  ext u
  exact H u

@[simp]
theorem toLinearEquiv_apply {h₁ : EpsilonHermitianForm A M₁ ε} {h₂ : EpsilonHermitianForm A M₂ ε}
    (e : IsometryEquiv h₁ h₂) (u : M₁) : e.toLinearEquiv u = e u :=
  rfl

@[simp]
theorem map_form {h₁ : EpsilonHermitianForm A M₁ ε} {h₂ : EpsilonHermitianForm A M₂ ε}
    (e : IsometryEquiv h₁ h₂) (u v : M₁) : h₂ (e u) (e v) = h₁ u v :=
  e.map_form' u v

/-- The identity isometry on an $\varepsilon$-hermitian module. -/
@[expose]
def refl (h : EpsilonHermitianForm A M₁ ε) : IsometryEquiv h h where
  toLinearEquiv := LinearEquiv.refl Aᵐᵒᵖ M₁
  map_form' _ _ := rfl

@[simp]
theorem refl_apply (h : EpsilonHermitianForm A M₁ ε) (u : M₁) : refl h u = u :=
  rfl

/-- The inverse of an isometry. -/
@[expose]
def symm {h₁ : EpsilonHermitianForm A M₁ ε} {h₂ : EpsilonHermitianForm A M₂ ε}
    (e : IsometryEquiv h₁ h₂) : IsometryEquiv h₂ h₁ where
  toLinearEquiv := e.toLinearEquiv.symm
  map_form' u v := by
    have h := e.map_form' (e.toLinearEquiv.symm u) (e.toLinearEquiv.symm v)
    simpa only [LinearEquiv.apply_symm_apply] using h.symm

@[simp]
theorem symm_apply {h₁ : EpsilonHermitianForm A M₁ ε} {h₂ : EpsilonHermitianForm A M₂ ε}
    (e : IsometryEquiv h₁ h₂) (u : M₂) : e.symm u = e.toLinearEquiv.symm u :=
  rfl

theorem apply_symm_apply {h₁ : EpsilonHermitianForm A M₁ ε} {h₂ : EpsilonHermitianForm A M₂ ε}
    (e : IsometryEquiv h₁ h₂) (u : M₂) : e (e.symm u) = u :=
  e.toLinearEquiv.apply_symm_apply u

theorem symm_apply_apply {h₁ : EpsilonHermitianForm A M₁ ε} {h₂ : EpsilonHermitianForm A M₂ ε}
    (e : IsometryEquiv h₁ h₂) (u : M₁) : e.symm (e u) = u :=
  e.toLinearEquiv.symm_apply_apply u

/-- The composition of two isometries. -/
@[expose]
def trans {h₁ : EpsilonHermitianForm A M₁ ε} {h₂ : EpsilonHermitianForm A M₂ ε}
    {h₃ : EpsilonHermitianForm A M₃ ε}
    (e₁ : IsometryEquiv h₁ h₂) (e₂ : IsometryEquiv h₂ h₃) : IsometryEquiv h₁ h₃ where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_form' u v := by
    simp only [LinearEquiv.trans_apply, e₂.map_form', e₁.map_form']

@[simp]
theorem trans_apply {h₁ : EpsilonHermitianForm A M₁ ε} {h₂ : EpsilonHermitianForm A M₂ ε}
    {h₃ : EpsilonHermitianForm A M₃ ε}
    (e₁ : IsometryEquiv h₁ h₂) (e₂ : IsometryEquiv h₂ h₃) (u : M₁) :
    e₁.trans e₂ u = e₂ (e₁ u) :=
  rfl

/-- Negation functoriality on isometries. -/
@[expose]
def neg {h₁ : EpsilonHermitianForm A M₁ ε} {h₂ : EpsilonHermitianForm A M₂ ε}
    (e : IsometryEquiv h₁ h₂) : IsometryEquiv (-h₁) (-h₂) where
  toLinearEquiv := e.toLinearEquiv
  map_form' u v := by simp [e.map_form']

@[simp]
theorem neg_apply {h₁ : EpsilonHermitianForm A M₁ ε} {h₂ : EpsilonHermitianForm A M₂ ε}
    (e : IsometryEquiv h₁ h₂) (u : M₁) : e.neg u = e u :=
  rfl

theorem isNondegenerate_of_isometryEquiv {h₁ : EpsilonHermitianForm A M₁ ε}
    {h₂ : EpsilonHermitianForm A M₂ ε} (e : IsometryEquiv h₁ h₂) (hh₁ : h₁.IsNondegenerate) :
    h₂.IsNondegenerate := by
  constructor
  · intro u₁ u₂ hu
    apply e.symm.toLinearEquiv.injective
    apply hh₁.eq_of_forall_apply_eq
    intro v
    have h1 := DFunLike.congr_fun hu (e v)
    simp only [EpsilonHermitianForm.toDual_apply] at h1
    rw [← e.map_form (e.symm u₁) v, ← e.map_form (e.symm u₂) v,
      e.apply_symm_apply, e.apply_symm_apply]
    exact h1
  · intro φ
    refine ⟨e (hh₁.dualInv (φ.comp e.toLinearEquiv.toLinearMap)), ?_⟩
    ext v
    have h1 := e.map_form (hh₁.dualInv (φ.comp e.toLinearEquiv.toLinearMap)) (e.symm v)
    rw [e.apply_symm_apply] at h1
    rw [EpsilonHermitianForm.toDual_apply, h1, hh₁.apply_dualInv]
    simp

theorem isNondegenerate_iff {h₁ : EpsilonHermitianForm A M₁ ε}
    {h₂ : EpsilonHermitianForm A M₂ ε} (e : IsometryEquiv h₁ h₂) :
    h₁.IsNondegenerate ↔ h₂.IsNondegenerate :=
  ⟨e.isNondegenerate_of_isometryEquiv, e.symm.isNondegenerate_of_isometryEquiv⟩

end IsometryEquiv

/-! #### Orthogonal sum -/

namespace EpsilonHermitianForm

/-- The orthogonal sum `h₁ ⊥ h₂` on `M₁ × M₂`. -/
@[expose]
def orthSum (h₁ : EpsilonHermitianForm A M₁ ε) (h₂ : EpsilonHermitianForm A M₂ ε) :
    EpsilonHermitianForm A (M₁ × M₂) ε where
  toFun u v := h₁ u.1 v.1 + h₂ u.2 v.2
  map_add_right' u v₁ v₂ := by
    simp only [Prod.fst_add, Prod.snd_add, add_right]
    abel
  map_smul_right' u v a := by
    simp only [Prod.smul_fst, Prod.smul_snd, op_smul_right, add_mul]
  hermitian' u v := by
    simp only [star_add, star_apply, smul_add]

theorem orthSum_def (h₁ : EpsilonHermitianForm A M₁ ε) (h₂ : EpsilonHermitianForm A M₂ ε) :
    h₁.orthSum h₂ =
      { toFun := fun u v ↦ h₁ u.1 v.1 + h₂ u.2 v.2
        map_add_right' := fun u v₁ v₂ ↦ by
          simp only [Prod.fst_add, Prod.snd_add, add_right]; abel
        map_smul_right' := fun u v a ↦ by
          simp only [Prod.smul_fst, Prod.smul_snd, op_smul_right, add_mul]
        hermitian' := fun u v ↦ by simp only [star_add, star_apply, smul_add] } :=
  rfl

@[simp]
theorem orthSum_apply (h₁ : EpsilonHermitianForm A M₁ ε) (h₂ : EpsilonHermitianForm A M₂ ε)
    (u v : M₁ × M₂) : (h₁.orthSum h₂) u v = h₁ u.1 v.1 + h₂ u.2 v.2 :=
  rfl

end EpsilonHermitianForm

theorem EpsilonHermitianForm.IsNondegenerate.orthSum {h₁ : EpsilonHermitianForm A M₁ ε}
    {h₂ : EpsilonHermitianForm A M₂ ε}
    (hh₁ : h₁.IsNondegenerate) (hh₂ : h₂.IsNondegenerate) :
    (h₁.orthSum h₂).IsNondegenerate := by
  constructor
  · intro u v huv
    ext
    · apply hh₁.eq_of_forall_apply_eq
      intro w
      have hw := DFunLike.congr_fun huv (w, 0)
      simpa only [EpsilonHermitianForm.toDual_apply, EpsilonHermitianForm.orthSum_apply,
        EpsilonHermitianForm.zero_right, add_zero] using hw
    · apply hh₂.eq_of_forall_apply_eq
      intro w
      have hw := DFunLike.congr_fun huv (0, w)
      simpa only [EpsilonHermitianForm.toDual_apply, EpsilonHermitianForm.orthSum_apply,
        EpsilonHermitianForm.zero_right, zero_add] using hw
  · intro φ
    let φ₁ : M₁ →ₗ[Aᵐᵒᵖ] A := φ.comp (LinearMap.inl Aᵐᵒᵖ M₁ M₂)
    let φ₂ : M₂ →ₗ[Aᵐᵒᵖ] A := φ.comp (LinearMap.inr Aᵐᵒᵖ M₁ M₂)
    refine ⟨(hh₁.dualInv φ₁, hh₂.dualInv φ₂), ?_⟩
    refine LinearMap.ext fun ⟨v₁, v₂⟩ ↦ ?_
    simp only [EpsilonHermitianForm.toDual_apply, EpsilonHermitianForm.orthSum_apply,
      hh₁.apply_dualInv, hh₂.apply_dualInv, φ₁, φ₂, LinearMap.comp_apply,
      LinearMap.inl_apply, LinearMap.inr_apply]
    rw [← map_add]
    congr 1
    ext <;> simp

/-- Commutativity of orthogonal sum as an isometry. -/
@[expose]
def orthSumComm (h₁ : EpsilonHermitianForm A M₁ ε) (h₂ : EpsilonHermitianForm A M₂ ε) :
    IsometryEquiv (h₁.orthSum h₂) (h₂.orthSum h₁) where
  toLinearEquiv := LinearEquiv.prodComm Aᵐᵒᵖ M₁ M₂
  map_form' u v := by
    simp only [LinearEquiv.prodComm_apply, EpsilonHermitianForm.orthSum_apply, Prod.fst_swap,
      Prod.snd_swap, add_comm]

@[simp]
theorem orthSumComm_apply (h₁ : EpsilonHermitianForm A M₁ ε) (h₂ : EpsilonHermitianForm A M₂ ε)
    (u : M₁ × M₂) : orthSumComm h₁ h₂ u = (u.2, u.1) :=
  rfl

/-- Associativity of orthogonal sum as an isometry. -/
@[expose]
def orthSumAssoc (h₁ : EpsilonHermitianForm A M₁ ε) (h₂ : EpsilonHermitianForm A M₂ ε)
    (h₃ : EpsilonHermitianForm A M₃ ε) :
    IsometryEquiv ((h₁.orthSum h₂).orthSum h₃) (h₁.orthSum (h₂.orthSum h₃)) where
  toLinearEquiv :=
    { toFun := fun u ↦ (u.1.1, (u.1.2, u.2))
      invFun := fun u ↦ ((u.1, u.2.1), u.2.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_form' u v := by
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      EpsilonHermitianForm.orthSum_apply, add_assoc]

@[simp]
theorem orthSumAssoc_apply (h₁ : EpsilonHermitianForm A M₁ ε) (h₂ : EpsilonHermitianForm A M₂ ε)
    (h₃ : EpsilonHermitianForm A M₃ ε) (u : (M₁ × M₂) × M₃) :
    orthSumAssoc h₁ h₂ h₃ u = (u.1.1, (u.1.2, u.2)) :=
  rfl

/-- Congruence of orthogonal sum under isometries. -/
@[expose]
def orthSumCongr {M₁' M₂' : Type*} [AddCommGroup M₁'] [Module Aᵐᵒᵖ M₁']
    [AddCommGroup M₂'] [Module Aᵐᵒᵖ M₂']
    {h₁ : EpsilonHermitianForm A M₁ ε} {h₁' : EpsilonHermitianForm A M₁' ε}
    {h₂ : EpsilonHermitianForm A M₂ ε} {h₂' : EpsilonHermitianForm A M₂' ε}
    (e₁ : IsometryEquiv h₁ h₁') (e₂ : IsometryEquiv h₂ h₂') :
    IsometryEquiv (h₁.orthSum h₂) (h₁'.orthSum h₂') where
  toLinearEquiv := e₁.toLinearEquiv.prodCongr e₂.toLinearEquiv
  map_form' u v := by
    simp only [LinearEquiv.prodCongr_apply, EpsilonHermitianForm.orthSum_apply,
      e₁.map_form', e₂.map_form']

@[simp]
theorem orthSumCongr_apply {M₁' M₂' : Type*} [AddCommGroup M₁'] [Module Aᵐᵒᵖ M₁']
    [AddCommGroup M₂'] [Module Aᵐᵒᵖ M₂']
    {h₁ : EpsilonHermitianForm A M₁ ε} {h₁' : EpsilonHermitianForm A M₁' ε}
    {h₂ : EpsilonHermitianForm A M₂ ε} {h₂' : EpsilonHermitianForm A M₂' ε}
    (e₁ : IsometryEquiv h₁ h₁') (e₂ : IsometryEquiv h₂ h₂') (u : M₁ × M₂) :
    orthSumCongr e₁ e₂ u = (e₁ u.1, e₂ u.2) :=
  rfl

end Constructions

/-! #### Zero form -/

section ZeroForm

/-- The zero $\varepsilon$-hermitian form on the trivial right $A$-module `PUnit`. -/
@[expose]
def zeroForm (A : Type u) [Ring A] [StarRing A] (ε : ℤˣ) :
    EpsilonHermitianForm A PUnit.{v + 1} ε where
  toFun _ _ := 0
  map_add_right' _ _ _ := by simp
  map_smul_right' _ _ _ := by simp
  hermitian' _ _ := by simp

theorem zeroForm_def (A : Type u) [Ring A] [StarRing A] (ε : ℤˣ) :
    zeroForm.{u, v} A ε =
      { toFun := fun _ _ ↦ 0
        map_add_right' := fun _ _ _ ↦ by simp
        map_smul_right' := fun _ _ _ ↦ by simp
        hermitian' := fun _ _ ↦ by simp } :=
  rfl

@[simp]
theorem zeroForm_apply (A : Type u) [Ring A] [StarRing A] (ε : ℤˣ) (u v : PUnit.{v + 1}) :
    zeroForm A ε u v = 0 :=
  rfl

theorem isNondegenerate_zeroForm (A : Type u) [Ring A] [StarRing A] (ε : ℤˣ) :
    (zeroForm.{u, v} A ε).IsNondegenerate := by
  constructor
  · intro _ _ _
    exact Subsingleton.elim _ _
  · intro φ
    refine ⟨PUnit.unit, ?_⟩
    ext u
    change (0 : A) = φ u
    have hu : u = 0 := Subsingleton.elim _ _
    rw [hu, map_zero]

end ZeroForm

section OrthSumZeroAndDiag

variable {A : Type u} [Ring A] [StarRing A] {ε : ℤˣ}
  {M₁ : Type v} [AddCommGroup M₁] [Module Aᵐᵒᵖ M₁]

/-- Right-unit isometry `h ⊥ 0 ≃ h`. -/
@[expose]
def orthSumZero (h : EpsilonHermitianForm A M₁ ε) :
    IsometryEquiv (h.orthSum (zeroForm.{u, w} A ε)) h where
  toLinearEquiv :=
    { toFun := Prod.fst
      invFun := fun u ↦ (u, PUnit.unit)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_form' u v := by
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      EpsilonHermitianForm.orthSum_apply, zeroForm_apply, add_zero]

@[simp]
theorem orthSumZero_apply (h : EpsilonHermitianForm A M₁ ε) (u : M₁ × PUnit.{w + 1}) :
    orthSumZero h u = u.1 :=
  rfl

/-! #### Diagonal and unit forms -/

/-- The rank-$1$ diagonal $\varepsilon$-hermitian form `(x, y) ↦ star x * a * y` on `A` for an
$\varepsilon$-hermitian element `a : A` satisfying `star a = (ε : ℤ) • a`. -/
@[expose]
def diagForm (a : A) (ha : star a = (ε : ℤ) • a) : EpsilonHermitianForm A A ε where
  toFun x y := star x * a * y
  map_add_right' x y₁ y₂ := by rw [mul_add]
  map_smul_right' x y r := by
    simp only [op_smul_eq_mul, mul_assoc]
  hermitian' x y := by
    rw [star_mul, star_mul, star_star, ha, smul_mul_assoc, mul_smul_comm, mul_assoc]

theorem diagForm_def (a : A) (ha : star a = (ε : ℤ) • a) :
    diagForm a ha =
      { toFun := fun x y ↦ star x * a * y
        map_add_right' := fun x y₁ y₂ ↦ by rw [mul_add]
        map_smul_right' := fun x y r ↦ by
          simp only [op_smul_eq_mul, mul_assoc]
        hermitian' := fun x y ↦ by
          rw [star_mul, star_mul, star_star, ha, smul_mul_assoc, mul_smul_comm, mul_assoc] } :=
  rfl

@[simp]
theorem diagForm_apply (a : A) (ha : star a = (ε : ℤ) • a) (x y : A) :
    diagForm a ha x y = star x * a * y :=
  rfl

theorem isNondegenerate_diagForm_of_isUnit {a : A} (ha : star a = (ε : ℤ) • a) (hu : IsUnit a) :
    (diagForm a ha).IsNondegenerate := by
  constructor
  · intro x₁ x₂ hx
    have h1 := DFunLike.congr_fun hx 1
    simp only [EpsilonHermitianForm.toDual_apply, diagForm_apply, mul_one] at h1
    have h2 : star x₁ * a * ((hu.unit⁻¹ : Aˣ) : A) = star x₂ * a * ((hu.unit⁻¹ : Aˣ) : A) :=
      congrArg (· * ((hu.unit⁻¹ : Aˣ) : A)) h1
    rw [mul_assoc, mul_assoc, hu.mul_val_inv, mul_one, mul_one] at h2
    exact star_injective h2
  · intro φ
    refine ⟨star (φ 1 * ((hu.unit⁻¹ : Aˣ) : A)), ?_⟩
    refine LinearMap.ext fun y ↦ ?_
    have hy : φ y = φ 1 * y := by
      have hsmul := φ.map_smul (MulOpposite.op y) (1 : A)
      simpa only [op_smul_eq_mul, one_mul, RingHom.id_apply] using hsmul
    rw [EpsilonHermitianForm.toDual_apply, diagForm_apply, star_star, hy,
      mul_assoc (φ 1), hu.val_inv_mul, mul_one]

end OrthSumZeroAndDiag

section UnitAndHyperbolic

/-- The canonical $1$-hermitian form `h_A(x, y) = star x * y` on `A`. -/
@[expose]
def unitForm (A : Type u) [Ring A] [StarRing A] : EpsilonHermitianForm A A 1 :=
  diagForm (1 : A) (by simp)

theorem unitForm_def (A : Type u) [Ring A] [StarRing A] :
    unitForm A = diagForm (1 : A) (by simp) :=
  rfl

@[simp]
theorem unitForm_apply (A : Type u) [Ring A] [StarRing A] (x y : A) :
    unitForm A x y = star x * y := by
  simp [unitForm_def]

theorem isNondegenerate_unitForm (A : Type u) [Ring A] [StarRing A] :
    (unitForm A).IsNondegenerate :=
  isNondegenerate_diagForm_of_isUnit (by simp) isUnit_one

/-! #### Hyperbolic planes, free hyperbolic spaces, and Lagrangians -/

/-- The $\varepsilon$-hermitian hyperbolic plane on `A × A` given by
`((x₁, y₁), (x₂, y₂)) ↦ star x₁ * y₂ + ε • (star y₁ * x₂)`. -/
@[expose]
def hyperbolicPlane (A : Type u) [Ring A] [StarRing A] (ε : ℤˣ) :
    EpsilonHermitianForm A (A × A) ε where
  toFun u v := star u.1 * v.2 + (ε : ℤ) • (star u.2 * v.1)
  map_add_right' u v₁ v₂ := by
    simp only [Prod.fst_add, Prod.snd_add, mul_add, smul_add]
    abel
  map_smul_right' u v r := by
    change star u.1 * (v.2 * r) + (ε : ℤ) • (star u.2 * (v.1 * r)) =
      (star u.1 * v.2 + (ε : ℤ) • (star u.2 * v.1)) * r
    rw [add_mul, smul_mul_assoc, mul_assoc, mul_assoc]
  hermitian' u v := by
    rw [star_add, star_zsmul, star_mul, star_mul, star_star, star_star, smul_add, add_comm]
    congr 1
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

theorem hyperbolicPlane_def (A : Type u) [Ring A] [StarRing A] (ε : ℤˣ) :
    hyperbolicPlane A ε =
      { toFun := fun u v ↦ star u.1 * v.2 + (ε : ℤ) • (star u.2 * v.1)
        map_add_right' := fun u v₁ v₂ ↦ by
          simp only [Prod.fst_add, Prod.snd_add, mul_add, smul_add]; abel
        map_smul_right' := fun u v r ↦ by
          change star u.1 * (v.2 * r) + (ε : ℤ) • (star u.2 * (v.1 * r)) =
            (star u.1 * v.2 + (ε : ℤ) • (star u.2 * v.1)) * r
          rw [add_mul, smul_mul_assoc, mul_assoc, mul_assoc]
        hermitian' := fun u v ↦ by
          rw [star_add, star_zsmul, star_mul, star_mul, star_star, star_star, smul_add, add_comm]
          congr 1
          rcases Int.units_eq_one_or ε with rfl | rfl <;> simp } :=
  rfl

@[simp]
theorem hyperbolicPlane_apply (A : Type u) [Ring A] [StarRing A] (ε : ℤˣ) (u v : A × A) :
    hyperbolicPlane A ε u v = star u.1 * v.2 + (ε : ℤ) • (star u.2 * v.1) :=
  rfl

theorem isNondegenerate_hyperbolicPlane (A : Type u) [Ring A] [StarRing A] (ε : ℤˣ) :
    (hyperbolicPlane A ε).IsNondegenerate := by
  constructor
  · intro u v huv
    have h1 := DFunLike.congr_fun huv (0, 1)
    have h2 := DFunLike.congr_fun huv (1, 0)
    simp only [EpsilonHermitianForm.toDual_apply, hyperbolicPlane_apply, mul_one, mul_zero,
      smul_zero, add_zero, zero_add] at h1 h2
    ext
    · exact star_injective h1
    · have h2' : (ε : ℤ) • ((ε : ℤ) • star u.2) = (ε : ℤ) • ((ε : ℤ) • star v.2) :=
        congrArg ((ε : ℤ) • ·) h2
      rcases Int.units_eq_one_or ε with rfl | rfl
      · simp only [Units.val_one, one_zsmul] at h2'
        exact star_injective h2'
      · simp only [Units.val_neg, Units.val_one, neg_zsmul, one_zsmul, neg_neg] at h2'
        exact star_injective h2'
  · intro φ
    refine ⟨(star (φ (0, 1)), (ε : ℤ) • star (φ (1, 0))), ?_⟩
    refine LinearMap.ext fun p ↦ ?_
    rcases p with ⟨x, y⟩
    have hxy : (x, y) = MulOpposite.op x • (1, (0 : A)) + MulOpposite.op y • ((0 : A), 1) := by
      ext <;> simp
    conv_rhs => rw [hxy]
    rw [map_add, map_smul, map_smul]
    simp only [EpsilonHermitianForm.toDual_apply, hyperbolicPlane_apply, star_star, star_zsmul,
      op_smul_eq_mul, smul_mul_assoc]
    rw [add_comm]
    congr 1
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

private theorem star_finset_sum {A ι : Type*} [Ring A] [StarRing A] (s : Finset ι)
    (f : ι → A) :
    star (∑ i ∈ s, f i) = ∑ i ∈ s, star (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, star_add, ih]

/-- The $\varepsilon$-hermitian hyperbolic space on the free right $A$-module
`(Fin n → A) × (Fin n → A)` of rank $2n$. -/
@[expose]
def hyperbolicOnFree (A : Type u) [Ring A] [StarRing A] (ε : ℤˣ) (n : ℕ) :
    EpsilonHermitianForm A ((Fin n → A) × (Fin n → A)) ε where
  toFun u v := ∑ i : Fin n, (star (u.1 i) * v.2 i + (ε : ℤ) • (star (u.2 i) * v.1 i))
  map_add_right' u v₁ v₂ := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, smul_add, Finset.sum_add_distrib]
    abel
  map_smul_right' u v r := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change star (u.1 i) * (v.2 i * r) + (ε : ℤ) • (star (u.2 i) * (v.1 i * r)) =
      (star (u.1 i) * v.2 i + (ε : ℤ) • (star (u.2 i) * v.1 i)) * r
    rw [add_mul, smul_mul_assoc, mul_assoc, mul_assoc]
  hermitian' u v := by
    rw [star_finset_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [star_add, star_zsmul, star_mul, star_mul, star_star, star_star, smul_add, add_comm]
    congr 1
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

theorem hyperbolicOnFree_def (A : Type u) [Ring A] [StarRing A] (ε : ℤˣ) (n : ℕ) :
    hyperbolicOnFree A ε n =
      { toFun := fun u v ↦
          ∑ i : Fin n, (star (u.1 i) * v.2 i + (ε : ℤ) • (star (u.2 i) * v.1 i))
        map_add_right' := fun u v₁ v₂ ↦ by
          simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, smul_add,
            Finset.sum_add_distrib]
          abel
        map_smul_right' := fun u v r ↦ by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          change star (u.1 i) * (v.2 i * r) + (ε : ℤ) • (star (u.2 i) * (v.1 i * r)) =
            (star (u.1 i) * v.2 i + (ε : ℤ) • (star (u.2 i) * v.1 i)) * r
          rw [add_mul, smul_mul_assoc, mul_assoc, mul_assoc]
        hermitian' := fun u v ↦ by
          rw [star_finset_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [star_add, star_zsmul, star_mul, star_mul, star_star, star_star, smul_add, add_comm]
          congr 1
          rcases Int.units_eq_one_or ε with rfl | rfl <;> simp } :=
  rfl

@[simp]
theorem hyperbolicOnFree_apply (A : Type u) [Ring A] [StarRing A] (ε : ℤˣ) (n : ℕ)
    (u v : (Fin n → A) × (Fin n → A)) :
    hyperbolicOnFree A ε n u v =
      ∑ i : Fin n, (star (u.1 i) * v.2 i + (ε : ℤ) • (star (u.2 i) * v.1 i)) :=
  rfl

theorem isNondegenerate_hyperbolicOnFree (A : Type u) [Ring A] [StarRing A] (ε : ℤˣ) (n : ℕ) :
    (hyperbolicOnFree A ε n).IsNondegenerate := by
  classical
  constructor
  · intro u v huv
    ext i
    · have hi := DFunLike.congr_fun huv ((0 : Fin n → A), (Pi.single i (1 : A) : Fin n → A))
      simp only [EpsilonHermitianForm.toDual_apply, hyperbolicOnFree_apply, Pi.zero_apply,
        mul_zero, smul_zero, add_zero] at hi
      have hsingle : ∀ f : Fin n → A,
          ∑ j : Fin n, star (f j) * (Pi.single i (1 : A) : Fin n → A) j = star (f i) := fun f ↦ by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hsingle, hsingle] at hi
      exact star_injective hi
    · have hi := DFunLike.congr_fun huv ((Pi.single i (1 : A) : Fin n → A), (0 : Fin n → A))
      simp only [EpsilonHermitianForm.toDual_apply, hyperbolicOnFree_apply, Pi.zero_apply,
        mul_zero, zero_add] at hi
      have hsingle : ∀ f : Fin n → A,
          ∑ j : Fin n, (ε : ℤ) • (star (f j) * (Pi.single i (1 : A) : Fin n → A) j) =
            (ε : ℤ) • star (f i) := fun f ↦ by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hsingle, hsingle] at hi
      have hi' : (ε : ℤ) • ((ε : ℤ) • star (u.2 i)) = (ε : ℤ) • ((ε : ℤ) • star (v.2 i)) :=
        congrArg ((ε : ℤ) • ·) hi
      rcases Int.units_eq_one_or ε with rfl | rfl
      · simp only [Units.val_one, one_zsmul] at hi'
        exact star_injective hi'
      · simp only [Units.val_neg, Units.val_one, neg_zsmul, one_zsmul, neg_neg] at hi'
        exact star_injective hi'
  · intro φ
    refine ⟨(fun i ↦ star (φ ((0 : Fin n → A), (Pi.single i (1 : A) : Fin n → A))),
      fun i ↦ (ε : ℤ) • star (φ ((Pi.single i (1 : A) : Fin n → A), (0 : Fin n → A)))), ?_⟩
    refine LinearMap.ext fun ⟨x, y⟩ ↦ ?_
    have hxy : (x, y) = ∑ i : Fin n,
        (MulOpposite.op (x i) • ((Pi.single i (1 : A) : Fin n → A), (0 : Fin n → A)) +
         MulOpposite.op (y i) • ((0 : Fin n → A), (Pi.single i (1 : A) : Fin n → A))) := by
      refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
      · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hxy]
    rw [map_sum]
    simp only [EpsilonHermitianForm.toDual_apply, hyperbolicOnFree_apply, map_add,
      φ.map_smul, star_star, star_zsmul, op_smul_eq_mul, smul_mul_assoc]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [add_comm]
    congr 1
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

end UnitAndHyperbolic

section HyperbolicPred

variable {A : Type u} [Ring A] [StarRing A] {ε : ℤˣ}
  {M₁ : Type v} [AddCommGroup M₁] [Module Aᵐᵒᵖ M₁]

namespace EpsilonHermitianForm

/-- A submodule `L` is a Lagrangian for `h` if `L` is a direct summand of `M₁`, `h` vanishes on
`L × L`, and every vector orthogonal to `L` lies in `L` (`L = L⊥`). -/
@[expose]
def IsLagrangian (h : EpsilonHermitianForm A M₁ ε) (L : Submodule Aᵐᵒᵖ M₁) : Prop :=
  (∃ L' : Submodule Aᵐᵒᵖ M₁, IsCompl L L') ∧
    (∀ u ∈ L, ∀ v ∈ L, h u v = 0) ∧ (∀ v, (∀ u ∈ L, h u v = 0) → v ∈ L)

theorem isLagrangian_def (h : EpsilonHermitianForm A M₁ ε) (L : Submodule Aᵐᵒᵖ M₁) :
    h.IsLagrangian L =
      ((∃ L' : Submodule Aᵐᵒᵖ M₁, IsCompl L L') ∧
        (∀ u ∈ L, ∀ v ∈ L, h u v = 0) ∧ (∀ v, (∀ u ∈ L, h u v = 0) → v ∈ L)) :=
  rfl

@[simp]
theorem isLagrangian_iff (h : EpsilonHermitianForm A M₁ ε) (L : Submodule Aᵐᵒᵖ M₁) :
    h.IsLagrangian L ↔
      (∃ L' : Submodule Aᵐᵒᵖ M₁, IsCompl L L') ∧
        (∀ u ∈ L, ∀ v ∈ L, h u v = 0) ∧ (∀ v, (∀ u ∈ L, h u v = 0) → v ∈ L) :=
  Iff.rfl

/-- An $\varepsilon$-hermitian module is metabolic if it admits a direct-summand Lagrangian
$A^{\mathrm{op}}$-submodule `L = L⊥`. -/
@[expose]
def IsMetabolic (h : EpsilonHermitianForm A M₁ ε) : Prop :=
  ∃ L : Submodule Aᵐᵒᵖ M₁, h.IsLagrangian L

theorem isMetabolic_def (h : EpsilonHermitianForm A M₁ ε) :
    h.IsMetabolic = ∃ L : Submodule Aᵐᵒᵖ M₁, h.IsLagrangian L :=
  rfl

@[simp]
theorem isMetabolic_iff (h : EpsilonHermitianForm A M₁ ε) :
    h.IsMetabolic ↔ ∃ L : Submodule Aᵐᵒᵖ M₁, h.IsLagrangian L :=
  Iff.rfl

/-- An $\varepsilon$-hermitian module is hyperbolic if it decomposes as a direct sum
$M = L \oplus L'$ of two totally isotropic submodules with $L = L^\perp$ (equivalently, when $h$
is nondegenerate, $(M, h)$ is isometric to the hyperbolic space $\mathcal{H}_\varepsilon(L)$). -/
@[expose]
def IsHyperbolic (h : EpsilonHermitianForm A M₁ ε) : Prop :=
  ∃ L L' : Submodule Aᵐᵒᵖ M₁, IsCompl L L' ∧
    (∀ u ∈ L, ∀ v ∈ L, h u v = 0) ∧
    (∀ u' ∈ L', ∀ v' ∈ L', h u' v' = 0) ∧
    (∀ v, (∀ u ∈ L, h u v = 0) → v ∈ L)

theorem isHyperbolic_def (h : EpsilonHermitianForm A M₁ ε) :
    h.IsHyperbolic =
      (∃ L L' : Submodule Aᵐᵒᵖ M₁, IsCompl L L' ∧
        (∀ u ∈ L, ∀ v ∈ L, h u v = 0) ∧
        (∀ u' ∈ L', ∀ v' ∈ L', h u' v' = 0) ∧
        (∀ v, (∀ u ∈ L, h u v = 0) → v ∈ L)) :=
  rfl

@[simp]
theorem isHyperbolic_iff (h : EpsilonHermitianForm A M₁ ε) :
    h.IsHyperbolic ↔
      ∃ L L' : Submodule Aᵐᵒᵖ M₁, IsCompl L L' ∧
        (∀ u ∈ L, ∀ v ∈ L, h u v = 0) ∧
        (∀ u' ∈ L', ∀ v' ∈ L', h u' v' = 0) ∧
        (∀ v, (∀ u ∈ L, h u v = 0) → v ∈ L) :=
  Iff.rfl

theorem IsHyperbolic.isMetabolic {h : EpsilonHermitianForm A M₁ ε} (hhyp : h.IsHyperbolic) :
    h.IsMetabolic := by
  rcases hhyp with ⟨L, L', hC, hLiso, _, hLmax⟩
  exact ⟨L, ⟨L', hC⟩, hLiso, hLmax⟩

end EpsilonHermitianForm

end HyperbolicPred

theorem isMetabolic_zeroForm (A : Type u) [Ring A] [StarRing A] (ε : ℤˣ) :
    (zeroForm.{u, v} A ε).IsMetabolic := by
  refine ⟨⊤, ⟨⊥, isCompl_top_bot⟩, fun _ _ _ _ ↦ rfl, fun _ _ ↦ Submodule.mem_top⟩

theorem isHyperbolic_zeroForm (A : Type u) [Ring A] [StarRing A] (ε : ℤˣ) :
    (zeroForm.{u, v} A ε).IsHyperbolic :=
  ⟨⊤, ⊥, isCompl_top_bot, fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun _ _ ↦ Submodule.mem_top⟩

theorem isHyperbolic_hyperbolicPlane (A : Type u) [Ring A] [StarRing A] (ε : ℤˣ) :
    (hyperbolicPlane A ε).IsHyperbolic := by
  refine ⟨LinearMap.range (LinearMap.inl Aᵐᵒᵖ A A),
    LinearMap.range (LinearMap.inr Aᵐᵒᵖ A A), LinearMap.isCompl_range_inl_inr, ?_, ?_, ?_⟩
  · rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩
    simp
  · rintro _ ⟨y₁, rfl⟩ _ ⟨y₂, rfl⟩
    simp
  · rintro ⟨x, y⟩ hxy
    have h1 := hxy (1, 0) ⟨1, rfl⟩
    simp only [hyperbolicPlane_apply, star_one, one_mul, star_zero, zero_mul, smul_zero,
      add_zero] at h1
    exact ⟨x, Prod.ext rfl h1.symm⟩

theorem isMetabolic_hyperbolicPlane (A : Type u) [Ring A] [StarRing A] (ε : ℤˣ) :
    (hyperbolicPlane A ε).IsMetabolic :=
  (isHyperbolic_hyperbolicPlane A ε).isMetabolic

theorem isHyperbolic_hyperbolicOnFree (A : Type u) [Ring A] [StarRing A] (ε : ℤˣ) (n : ℕ) :
    (hyperbolicOnFree A ε n).IsHyperbolic := by
  classical
  refine ⟨LinearMap.range (LinearMap.inl Aᵐᵒᵖ (Fin n → A) (Fin n → A)),
    LinearMap.range (LinearMap.inr Aᵐᵒᵖ (Fin n → A) (Fin n → A)),
    LinearMap.isCompl_range_inl_inr, ?_, ?_, ?_⟩
  · rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩
    simp
  · rintro _ ⟨y₁, rfl⟩ _ ⟨y₂, rfl⟩
    simp
  · rintro ⟨x, y⟩ hxy
    refine ⟨x, Prod.ext rfl ?_⟩
    funext i
    have hi := hxy ((Pi.single i (1 : A) : Fin n → A), (0 : Fin n → A))
      ⟨(Pi.single i (1 : A) : Fin n → A), rfl⟩
    simp only [hyperbolicOnFree_apply, Pi.zero_apply, star_zero, zero_mul, smul_zero,
      add_zero] at hi
    rw [Finset.sum_eq_single i] at hi
    · simpa using hi.symm
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ i) h

theorem isMetabolic_hyperbolicOnFree (A : Type u) [Ring A] [StarRing A] (ε : ℤˣ) (n : ℕ) :
    (hyperbolicOnFree A ε n).IsMetabolic :=
  (isHyperbolic_hyperbolicOnFree A ε n).isMetabolic

section HyperbolicProps

variable {A : Type u} [Ring A] [StarRing A] {ε : ℤˣ}
  {M₁ : Type v} {M₂ : Type w}
  [AddCommGroup M₁] [Module Aᵐᵒᵖ M₁]
  [AddCommGroup M₂] [Module Aᵐᵒᵖ M₂]

theorem EpsilonHermitianForm.IsMetabolic.orthSum {h₁ : EpsilonHermitianForm A M₁ ε}
    {h₂ : EpsilonHermitianForm A M₂ ε}
    (hh₁ : h₁.IsMetabolic) (hh₂ : h₂.IsMetabolic) :
    (h₁.orthSum h₂).IsMetabolic := by
  rcases hh₁ with ⟨L₁, ⟨L₁', hC₁⟩, hL₁iso, hL₁max⟩
  rcases hh₂ with ⟨L₂, ⟨L₂', hC₂⟩, hL₂iso, hL₂max⟩
  refine ⟨L₁.prod L₂, ⟨L₁'.prod L₂', ?_⟩, ?_, ?_⟩
  · constructor
    · rw [disjoint_iff]
      ext ⟨x₁, x₂⟩
      simp only [Submodule.mem_inf, Submodule.mem_prod, Submodule.mem_bot, Prod.mk_eq_zero]
      constructor
      · rintro ⟨⟨hx₁, hx₂⟩, ⟨hx₁', hx₂'⟩⟩
        exact ⟨Submodule.disjoint_def.mp hC₁.disjoint x₁ hx₁ hx₁',
          Submodule.disjoint_def.mp hC₂.disjoint x₂ hx₂ hx₂'⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨⟨L₁.zero_mem, L₂.zero_mem⟩, ⟨L₁'.zero_mem, L₂'.zero_mem⟩⟩
    · rw [codisjoint_iff]
      ext ⟨x₁, x₂⟩
      simp only [Submodule.mem_sup, Submodule.mem_prod, Submodule.mem_top, iff_true]
      have hx₁ : x₁ ∈ L₁ ⊔ L₁' := hC₁.codisjoint.eq_top ▸ Submodule.mem_top
      have hx₂ : x₂ ∈ L₂ ⊔ L₂' := hC₂.codisjoint.eq_top ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp hx₁ with ⟨y₁, hy₁, z₁, hz₁, rfl⟩
      rcases Submodule.mem_sup.mp hx₂ with ⟨y₂, hy₂, z₂, hz₂, rfl⟩
      exact ⟨(y₁, y₂), ⟨hy₁, hy₂⟩, (z₁, z₂), ⟨hz₁, hz₂⟩, rfl⟩
  · intro u hu v hv
    simp only [EpsilonHermitianForm.orthSum_apply, hL₁iso u.1 hu.1 v.1 hv.1,
      hL₂iso u.2 hu.2 v.2 hv.2, add_zero]
  · rintro ⟨v₁, v₂⟩ hv
    constructor
    · apply hL₁max
      intro u₁ hu₁
      have h := hv (u₁, 0) ⟨hu₁, L₂.zero_mem⟩
      simpa only [EpsilonHermitianForm.orthSum_apply, EpsilonHermitianForm.zero_left,
        add_zero] using h
    · apply hL₂max
      intro u₂ hu₂
      have h := hv (0, u₂) ⟨L₁.zero_mem, hu₂⟩
      simpa only [EpsilonHermitianForm.orthSum_apply, EpsilonHermitianForm.zero_left,
        zero_add] using h

theorem EpsilonHermitianForm.IsHyperbolic.orthSum
    {h₁ : EpsilonHermitianForm A M₁ ε} {h₂ : EpsilonHermitianForm A M₂ ε}
    (hh₁ : h₁.IsHyperbolic) (hh₂ : h₂.IsHyperbolic) :
    (h₁.orthSum h₂).IsHyperbolic := by
  rcases hh₁ with ⟨L₁, L₁', hC₁, hL₁iso, hL₁'iso, hL₁max⟩
  rcases hh₂ with ⟨L₂, L₂', hC₂, hL₂iso, hL₂'iso, hL₂max⟩
  refine ⟨L₁.prod L₂, L₁'.prod L₂', ?_, ?_, ?_, ?_⟩
  · constructor
    · rw [disjoint_iff]
      ext ⟨x₁, x₂⟩
      simp only [Submodule.mem_inf, Submodule.mem_prod, Submodule.mem_bot, Prod.mk_eq_zero]
      constructor
      · rintro ⟨⟨hx₁, hx₂⟩, ⟨hx₁', hx₂'⟩⟩
        exact ⟨Submodule.disjoint_def.mp hC₁.disjoint x₁ hx₁ hx₁',
          Submodule.disjoint_def.mp hC₂.disjoint x₂ hx₂ hx₂'⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨⟨L₁.zero_mem, L₂.zero_mem⟩, ⟨L₁'.zero_mem, L₂'.zero_mem⟩⟩
    · rw [codisjoint_iff]
      ext ⟨x₁, x₂⟩
      simp only [Submodule.mem_sup, Submodule.mem_prod, Submodule.mem_top, iff_true]
      have hx₁ : x₁ ∈ L₁ ⊔ L₁' := hC₁.codisjoint.eq_top ▸ Submodule.mem_top
      have hx₂ : x₂ ∈ L₂ ⊔ L₂' := hC₂.codisjoint.eq_top ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp hx₁ with ⟨y₁, hy₁, z₁, hz₁, rfl⟩
      rcases Submodule.mem_sup.mp hx₂ with ⟨y₂, hy₂, z₂, hz₂, rfl⟩
      exact ⟨(y₁, y₂), ⟨hy₁, hy₂⟩, (z₁, z₂), ⟨hz₁, hz₂⟩, rfl⟩
  · intro u hu v hv
    simp only [EpsilonHermitianForm.orthSum_apply, hL₁iso u.1 hu.1 v.1 hv.1,
      hL₂iso u.2 hu.2 v.2 hv.2, add_zero]
  · intro u' hu' v' hv'
    simp only [EpsilonHermitianForm.orthSum_apply, hL₁'iso u'.1 hu'.1 v'.1 hv'.1,
      hL₂'iso u'.2 hu'.2 v'.2 hv'.2, add_zero]
  · rintro ⟨v₁, v₂⟩ hv
    constructor
    · apply hL₁max
      intro u₁ hu₁
      have h := hv (u₁, 0) ⟨hu₁, L₂.zero_mem⟩
      simpa only [EpsilonHermitianForm.orthSum_apply, EpsilonHermitianForm.zero_left,
        add_zero] using h
    · apply hL₂max
      intro u₂ hu₂
      have h := hv (0, u₂) ⟨L₁.zero_mem, hu₂⟩
      simpa only [EpsilonHermitianForm.orthSum_apply, EpsilonHermitianForm.zero_left,
        zero_add] using h

theorem EpsilonHermitianForm.IsMetabolic.of_isometryEquiv {h₁ : EpsilonHermitianForm A M₁ ε}
    {h₂ : EpsilonHermitianForm A M₂ ε} (e : IsometryEquiv h₁ h₂) (hh₁ : h₁.IsMetabolic) :
    h₂.IsMetabolic := by
  rcases hh₁ with ⟨L, ⟨L', hC⟩, hLiso, hLmax⟩
  let φ := e.toLinearEquiv
  refine ⟨L.map φ.toLinearMap, ⟨L'.map φ.toLinearMap, ?_⟩, ?_, ?_⟩
  · constructor
    · rw [disjoint_iff]
      ext y
      simp only [Submodule.mem_inf, Submodule.mem_map, LinearEquiv.coe_coe, Submodule.mem_bot]
      constructor
      · rintro ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hx12⟩⟩
        have hx : x₁ = x₂ := φ.injective hx12.symm
        subst hx
        have hx0 : x₁ = 0 := Submodule.disjoint_def.mp hC.disjoint x₁ hx₁ hx₂
        rw [hx0, map_zero]
      · rintro rfl
        exact ⟨⟨0, L.zero_mem, map_zero _⟩, ⟨0, L'.zero_mem, map_zero _⟩⟩
    · rw [codisjoint_iff]
      ext y
      simp only [Submodule.mem_sup, Submodule.mem_map, LinearEquiv.coe_coe, Submodule.mem_top,
        iff_true]
      have hx : φ.symm y ∈ L ⊔ L' := hC.codisjoint.eq_top ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, huv⟩
      refine ⟨φ u, ⟨u, hu, rfl⟩, φ v, ⟨v, hv, rfl⟩, ?_⟩
      rw [← map_add, huv, φ.apply_symm_apply]
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    exact (e.map_form u v).trans (hLiso u hu v hv)
  · intro v hv
    refine ⟨e.symm v, hLmax (e.symm v) fun u hu ↦ ?_, e.apply_symm_apply v⟩
    have h := hv (e u) ⟨u, hu, rfl⟩
    rw [← e.map_form u (e.symm v), e.apply_symm_apply]
    exact h

theorem EpsilonHermitianForm.IsHyperbolic.of_isometryEquiv
    {h₁ : EpsilonHermitianForm A M₁ ε} {h₂ : EpsilonHermitianForm A M₂ ε}
    (e : IsometryEquiv h₁ h₂) (hh₁ : h₁.IsHyperbolic) :
    h₂.IsHyperbolic := by
  rcases hh₁ with ⟨L, L', hC, hLiso, hL'iso, hLmax⟩
  let φ := e.toLinearEquiv
  refine ⟨L.map φ.toLinearMap, L'.map φ.toLinearMap, ?_, ?_, ?_, ?_⟩
  · constructor
    · rw [disjoint_iff]
      ext y
      simp only [Submodule.mem_inf, Submodule.mem_map, LinearEquiv.coe_coe, Submodule.mem_bot]
      constructor
      · rintro ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hx12⟩⟩
        have hx : x₁ = x₂ := φ.injective hx12.symm
        subst hx
        have hx0 : x₁ = 0 := Submodule.disjoint_def.mp hC.disjoint x₁ hx₁ hx₂
        rw [hx0, map_zero]
      · rintro rfl
        exact ⟨⟨0, L.zero_mem, map_zero _⟩, ⟨0, L'.zero_mem, map_zero _⟩⟩
    · rw [codisjoint_iff]
      ext y
      simp only [Submodule.mem_sup, Submodule.mem_map, LinearEquiv.coe_coe, Submodule.mem_top,
        iff_true]
      have hx : φ.symm y ∈ L ⊔ L' := hC.codisjoint.eq_top ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, huv⟩
      refine ⟨φ u, ⟨u, hu, rfl⟩, φ v, ⟨v, hv, rfl⟩, ?_⟩
      rw [← map_add, huv, φ.apply_symm_apply]
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    exact (e.map_form u v).trans (hLiso u hu v hv)
  · rintro _ ⟨u', hu', rfl⟩ _ ⟨v', hv', rfl⟩
    exact (e.map_form u' v').trans (hL'iso u' hu' v' hv')
  · intro v hv
    refine ⟨e.symm v, hLmax (e.symm v) fun u hu ↦ ?_, e.apply_symm_apply v⟩
    have h := hv (e u) ⟨u, hu, rfl⟩
    rw [← e.map_form u (e.symm v), e.apply_symm_apply]
    exact h

theorem isMetabolic_iff_of_isometryEquiv {h₁ : EpsilonHermitianForm A M₁ ε}
    {h₂ : EpsilonHermitianForm A M₂ ε} (e : IsometryEquiv h₁ h₂) :
    h₁.IsMetabolic ↔ h₂.IsMetabolic :=
  ⟨fun h ↦ h.of_isometryEquiv e, fun h ↦ h.of_isometryEquiv e.symm⟩

theorem isHyperbolic_iff_of_isometryEquiv
    {h₁ : EpsilonHermitianForm A M₁ ε} {h₂ : EpsilonHermitianForm A M₂ ε}
    (e : IsometryEquiv h₁ h₂) :
    h₁.IsHyperbolic ↔ h₂.IsHyperbolic :=
  ⟨fun h ↦ h.of_isometryEquiv e, fun h ↦ h.of_isometryEquiv e.symm⟩

theorem EpsilonHermitianForm.IsNondegenerate.isMetabolic_orthSum_neg
    {h : EpsilonHermitianForm A M₁ ε} (hh : h.IsNondegenerate) :
    (h.orthSum (-h)).IsMetabolic := by
  let diagMap : M₁ →ₗ[Aᵐᵒᵖ] M₁ × M₁ := LinearMap.id.prod LinearMap.id
  refine ⟨LinearMap.range diagMap,
    ⟨LinearMap.range (LinearMap.inl Aᵐᵒᵖ M₁ M₁), ?_⟩, ?_, ?_⟩
  · constructor
    · rw [disjoint_iff]
      ext ⟨u, v⟩
      simp only [Submodule.mem_inf, LinearMap.mem_range, LinearMap.prod_apply, LinearMap.coe_inl,
        Submodule.mem_bot, diagMap, Function.prod_apply, LinearMap.id_apply, Prod.ext_iff]
      constructor
      · rintro ⟨⟨x, rfl, rfl⟩, ⟨y, rfl, h2⟩⟩
        exact ⟨h2.symm, h2.symm⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨⟨0, rfl, rfl⟩, ⟨0, rfl, rfl⟩⟩
    · rw [codisjoint_iff]
      ext ⟨u, v⟩
      simp only [Submodule.mem_sup, LinearMap.mem_range, LinearMap.prod_apply, LinearMap.coe_inl,
        Submodule.mem_top, iff_true, diagMap, Function.prod_apply, LinearMap.id_apply,
        Prod.ext_iff]
      exact ⟨(v, v), ⟨v, rfl, rfl⟩, (u - v, 0), ⟨u - v, rfl, rfl⟩, by simp, by simp⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    simp [diagMap]
  · rintro ⟨u, v⟩ huv
    have heq : u = v := by
      apply hh.eq_of_forall_apply_eq_right
      intro x
      have hx := huv (x, x) ⟨x, rfl⟩
      simp only [EpsilonHermitianForm.orthSum_apply, EpsilonHermitianForm.neg_apply] at hx
      exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hx)
    exact ⟨u, Prod.ext rfl heq⟩

theorem EpsilonHermitianForm.IsNondegenerate.isHyperbolic_orthSum_neg [Invertible (2 : A)]
    {h : EpsilonHermitianForm A M₁ ε} (hh : h.IsNondegenerate) :
    (h.orthSum (-h)).IsHyperbolic := by
  let diagMap : M₁ →ₗ[Aᵐᵒᵖ] M₁ × M₁ := LinearMap.id.prod LinearMap.id
  let antiDiagMap : M₁ →ₗ[Aᵐᵒᵖ] M₁ × M₁ := LinearMap.id.prod (-LinearMap.id)
  refine ⟨LinearMap.range diagMap, LinearMap.range antiDiagMap, ?_, ?_, ?_, ?_⟩
  · constructor
    · rw [disjoint_iff]
      ext ⟨u, v⟩
      simp only [Submodule.mem_inf, LinearMap.mem_range, LinearMap.prod_apply, LinearMap.id_apply,
        LinearMap.neg_apply, Submodule.mem_bot, diagMap, antiDiagMap, Function.prod_apply,
        Prod.ext_iff]
      constructor
      · rintro ⟨⟨x, h1u, rfl⟩, ⟨y, rfl, h2⟩⟩
        rw [h1u] at h2
        have hy2 : (2 : Aᵐᵒᵖ) • y = 0 := by
          rw [two_smul]
          nth_rw 1 [← h2]
          exact neg_add_cancel y
        have hy0 : y = 0 := by
          calc
            y = (1 : Aᵐᵒᵖ) • y := (one_smul Aᵐᵒᵖ y).symm
            _ = (MulOpposite.op ⅟(2 : A) * (2 : Aᵐᵒᵖ)) • y := by
              rw [← MulOpposite.op_ofNat, ← MulOpposite.op_mul, mul_invOf_self,
                MulOpposite.op_one]
            _ = MulOpposite.op ⅟(2 : A) • ((2 : Aᵐᵒᵖ) • y) := mul_smul _ _ _
            _ = 0 := by rw [hy2, smul_zero]
        exact ⟨hy0, h1u.trans hy0⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨⟨0, rfl, rfl⟩, ⟨0, rfl, neg_zero⟩⟩
    · rw [codisjoint_iff]
      ext ⟨u, v⟩
      simp only [Submodule.mem_sup, LinearMap.mem_range, LinearMap.prod_apply, LinearMap.id_apply,
        LinearMap.neg_apply, Submodule.mem_top, iff_true, diagMap, antiDiagMap,
        Function.prod_apply, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
      let c : Aᵐᵒᵖ := MulOpposite.op ⅟(2 : A)
      refine ⟨(c • (u + v), c • (u + v)), ⟨c • (u + v), rfl, rfl⟩,
        (c • (u - v), -(c • (u - v))), ⟨c • (u - v), rfl, rfl⟩, ?_, ?_⟩
      · rw [← smul_add, add_add_sub_cancel, ← two_smul Aᵐᵒᵖ u, ← mul_smul,
          ← MulOpposite.op_ofNat, ← MulOpposite.op_mul, mul_invOf_self, MulOpposite.op_one,
          one_smul]
      · rw [← sub_eq_add_neg, ← smul_sub, add_sub_sub_cancel, ← two_smul Aᵐᵒᵖ v, ← mul_smul,
          ← MulOpposite.op_ofNat, ← MulOpposite.op_mul, mul_invOf_self, MulOpposite.op_one,
          one_smul]
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    simp [diagMap]
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    simp [antiDiagMap]
  · rintro ⟨u, v⟩ huv
    have heq : u = v := by
      apply hh.eq_of_forall_apply_eq_right
      intro x
      have hx := huv (x, x) ⟨x, rfl⟩
      simp only [EpsilonHermitianForm.orthSum_apply, EpsilonHermitianForm.neg_apply] at hx
      exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hx)
    exact ⟨u, Prod.ext rfl heq⟩

end HyperbolicProps

/-! ### Non-trivial positive and negative witnesses over $\mathbb{H}$ -/

section QuaternionModuleWitness

open scoped Quaternion

theorem isNondegenerate_unitForm_quaternion_module : (unitForm ℍ[ℝ]).IsNondegenerate :=
  isNondegenerate_unitForm ℍ[ℝ]

theorem not_isNondegenerate_zero_quaternion_module :
    ¬ (0 : EpsilonHermitianForm ℍ[ℝ] ℍ[ℝ] 1).IsNondegenerate := by
  rintro ⟨hinj, _⟩
  have h01 : (0 : EpsilonHermitianForm ℍ[ℝ] ℍ[ℝ] 1).toDual (0 : ℍ[ℝ]) =
      (0 : EpsilonHermitianForm ℍ[ℝ] ℍ[ℝ] 1).toDual (1 : ℍ[ℝ]) :=
    LinearMap.ext fun v ↦ by simp
  exact zero_ne_one (hinj h01)

end QuaternionModuleWitness

end HermitianForm
