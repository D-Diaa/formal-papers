module

public import PaperLib.RepresentationTheory.Invariant.Form.Pairing
public import TauCeti.LinearAlgebra.BilinearForm.Isometry
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Basic
public import TauCeti.RepresentationTheory.Semisimple

import Mathlib.RepresentationTheory.Maschke
import TauCeti.LinearAlgebra.TensorProduct.Balanced.Basis
import TauCeti.RingTheory.Semisimple.DoubleCentralizer
import TauCeti.RingTheory.SimpleModule.Isotypic

/-!
# Isotypical Decomposition and Skew-Hermitian Reduction of Symplectic Centralizers

Given `ρ : Representation k G V`, `PaperLib.Representation.EndDivRing ρ` (canonically
`(IntertwiningMap ρ ρ)ᵐᵒᵖ`) is a `DivisionRing` when `ρ` is irreducible over a field `k`,
acting on `V` on the right and on `IntertwiningMap ρ σ` on the left by `(d • u) v = u (v <• d)`.
A nondegenerate reflexive `G`-invariant form `s` on finite-dimensional `ρ` induces
`StarRing (PaperLib.Representation.EndDivRing ρ)` characterized by
`s (v <• d) v' = s v (v' <• star d)`.

For semisimple `σ : Representation k G H` supported by pairwise non-isomorphic simple `{ρ i}`,
balanced tensor evaluation `(v, u) ↦ u v` gives a `G`-equivariant equivalence
`(⨁ i, BalancedTensorProduct k (EndDivRing (ρ i)) (V i) (IntertwiningMap (ρ i) σ)) ≃ σ` and
`IntertwiningMap σ σ ≃+* ∀ i, Module.End (EndDivRing (ρ i)) (IntertwiningMap (ρ i) σ)`.
When `H` carries a `G`-invariant nondegenerate alternating form `ω` and each `V i` carries a
nondegenerate symmetric `G`-invariant form `s i`, distinct isotypical components are `ω`-orthogonal,
each `IntertwiningMap (ρ i) σ` inherits a nondegenerate skew-Hermitian form `h i` with
`ω (u v) (u' v') = s i (v <• h i u u') v'` and `h i u u' = -star (h i u' u)`, and
`Sp(H, ω)^G ≃* ∀ i, U(Hom_G(V i, H), h i)`, all proved under standard Lean axioms.

## Main definitions

* `PaperLib.Representation.EndDivRing`, `PaperLib.Representation.EndDivRing.equivMulOpposite`:
  the opposite endomorphism algebra `End_G(ρ)ᵒᵖ`, its bimodule actions, and its Schur
  `DivisionRing` structure.
* `PaperLib.Representation.IsInvariantForm.intertwiningAdjoint`,
  `PaperLib.Representation.IsInvariantForm.starRing`: the adjoint intertwiner and `StarRing`
  anti-involution induced by a nondegenerate reflexive invariant form.
* `PaperLib.Representation.isotypicalTensorRep`, `PaperLib.Representation.isotypicalEval`,
  `PaperLib.Representation.isotypicSubrep`, `PaperLib.Representation.isotypicalDecompEquiv`,
  `PaperLib.Representation.isotypicalEndRingEquiv`: balanced tensor isotypical decomposition and
  endomorphism ring product isomorphism.
* `PaperLib.Representation.inducedSkewHermitianForm`,
  `PaperLib.Representation.equivariantIsometrySubgroup`,
  `PaperLib.Representation.pairingIsometryGroup`,
  `PaperLib.Representation.equivariantIsometrySubgroupMulEquiv`: induced skew-Hermitian forms on
  multiplicity spaces and the unitary decomposition of equivariant isometry groups.

## Main results

* `PaperLib.LinearMap.BilinForm.IsRefl.isSymm_or_isAlt`: over any field, every reflexive bilinear
  form is symmetric or alternating.
* `PaperLib.Representation.IsInvariantForm.star_spec`,
  `PaperLib.Representation.IsInvariantForm.star_smul`,
  `PaperLib.Representation.IsInvariantForm.star_eq_of_spec`: characterization, `k`-linearity, and
  uniqueness of the `s`-adjoint anti-involution on `EndDivRing ρ`.
* `PaperLib.Representation.isotypicalEval_injective`,
  `PaperLib.Representation.range_isotypicalEval`: injectivity of balanced tensor evaluation and
  identification of its image with the `ρ`-isotypic subrepresentation.
* `PaperLib.Representation.isotypical_orthogonal_of_ne`,
  `PaperLib.Representation.inducedSkewHermitianForm_spec`,
  `PaperLib.Representation.inducedSkewHermitianForm_skew`,
  `PaperLib.Representation.inducedSkewHermitianForm_nondegenerate`: orthogonality of distinct
  isotypical components and skew-Hermitian nondegeneracy of the induced multiplicity forms.
* `PaperLib.Representation.exists_nontrivial_two_component_symplectic_decomposition`,
  `PaperLib.Representation.exists_nontrivial_non_selfDual_alternating_zero`: nontrivial positive
  and negative witnesses on `ℚ`-representations of `ℤˣ`.

## References

* Winfried Scharlau, *Quadratic and Hermitian Forms*, Springer, 1985,
  `doi:10.1007/978-3-642-69971-9`.
* Nicolas Bourbaki, *Algèbre. Chapitre IX*, Springer, 2007, `ISBN 978-3-540-35338-6`.
* Charles W. Curtis and Irving Reiner, *Methods of Representation Theory, Vol. I*, Wiley, 1981,
  `ISBN 0-471-18994-4`.
-/

public section

open LinearMap (BilinForm)
open scoped MonoidAlgebra RightActions

namespace PaperLib.LinearMap.BilinForm

section ReflexiveDichotomy

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

private theorem IsRefl.apply_eq_flip_of_self_ne_zero {B : BilinForm k V} (hB : B.IsRefl)
    {a : V} (ha : B a a ≠ 0) (b : V) : B a b = B b a := by
  have hw := hB.eq_zero (show B a (B a a • b - B a b • a) = 0 by
    simp only [map_sub, map_smul, smul_eq_mul, mul_comm, sub_self])
  simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at hw
  exact ((mul_eq_zero.mp (by linear_combination hw : B a a * (B b a - B a b) = 0)).resolve_left
    ha |> sub_eq_zero.mp).symm

/-- Over any field, every reflexive bilinear form is either symmetric or alternating. -/
theorem IsRefl.isSymm_or_isAlt {B : BilinForm k V} (hB : B.IsRefl) : B.IsSymm ∨ B.IsAlt := by
  by_cases halt : B.IsAlt; · exact Or.inr halt
  refine Or.inl ⟨fun y z ↦ ?_⟩
  by_cases hy : B y y ≠ 0; · exact IsRefl.apply_eq_flip_of_self_ne_zero hB hy z
  by_cases hz : B z z ≠ 0; · exact (IsRefl.apply_eq_flip_of_self_ne_zero hB hz y).symm
  have hy0 : B y y = 0 := not_not.mp hy; have hz0 : B z z = 0 := not_not.mp hz
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : V, B x₀ x₀ ≠ 0 := by
    by_contra hnone; exact halt fun x ↦ by_contra fun hx ↦ hnone ⟨x, hx⟩
  by_cases h2 : (2 : k) = 0
  · by_cases hyz : B (y + z) (y + z) = 0
    · simp only [map_add, LinearMap.add_apply, hy0, hz0, zero_add, add_zero] at hyz
      have h2b : (2 : k) * B z y = 0 := by rw [h2, zero_mul]
      linear_combination hyz - h2b
    · have hs := IsRefl.apply_eq_flip_of_self_ne_zero hB hyz y
      simp only [map_add, LinearMap.add_apply, hy0] at hs; linear_combination hs.symm
  · have hsum : B (x₀ + y) (x₀ + y) + B (x₀ - y) (x₀ - y) = 2 * B x₀ x₀ := by
      simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hy0]; ring
    have hne0 : B (x₀ + y) (x₀ + y) ≠ 0 ∨ B (x₀ - y) (x₀ - y) ≠ 0 := by
      by_contra hboth; push Not at hboth
      exact (mul_eq_zero.mp (by rw [← hsum, hboth.1, hboth.2, add_zero] :
        (2 : k) * B x₀ x₀ = 0)).elim h2 hx₀
    have hx₀z := IsRefl.apply_eq_flip_of_self_ne_zero hB hx₀ z
    rcases hne0 with hp | hm
    · have hs := IsRefl.apply_eq_flip_of_self_ne_zero hB hp z
      simp only [map_add, LinearMap.add_apply] at hs; linear_combination hs - hx₀z
    · have hs := IsRefl.apply_eq_flip_of_self_ne_zero hB hm z
      simp only [map_sub, LinearMap.sub_apply] at hs; linear_combination hx₀z - hs

end ReflexiveDichotomy

end PaperLib.LinearMap.BilinForm

namespace PaperLib.Representation

open _root_.Representation
open TauCeti.Representation

/-! ### Opposite endomorphism ring and bimodule actions -/

section EndDivRing

variable {k G V W : Type*} [CommRing k] [Monoid G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The opposite endomorphism algebra `D = End_{k[G]}(V)ᵒᵖ` of a representation `ρ`, made into a
`DivisionRing` by Schur's lemma when `ρ` is irreducible over a field `k`. -/
@[ext] structure EndDivRing (ρ : Representation k G V) where
  /-- Construct an element of `EndDivRing ρ` from a `G`-equivariant endomorphism. -/
  op ::
  /-- Underlying `G`-equivariant endomorphism of `ρ`. -/
  unop : IntertwiningMap ρ ρ

variable {ρ : Representation k G V} {σ : Representation k G W}

@[simp] theorem EndDivRing.unop_op (f : IntertwiningMap ρ ρ) : (EndDivRing.op f).unop = f := (rfl)

@[simp] theorem EndDivRing.op_unop (d : EndDivRing ρ) : EndDivRing.op d.unop = d := (rfl)

instance : Add (EndDivRing ρ) := ⟨fun d₁ d₂ ↦ EndDivRing.op (d₁.unop + d₂.unop)⟩

instance : Zero (EndDivRing ρ) := ⟨EndDivRing.op 0⟩

instance : Neg (EndDivRing ρ) := ⟨fun d ↦ EndDivRing.op (-d.unop)⟩

instance : Sub (EndDivRing ρ) := ⟨fun d₁ d₂ ↦ EndDivRing.op (d₁.unop - d₂.unop)⟩

instance : Mul (EndDivRing ρ) := ⟨fun d₁ d₂ ↦ EndDivRing.op (d₂.unop * d₁.unop)⟩

instance : One (EndDivRing ρ) := ⟨EndDivRing.op 1⟩

instance : SMul ℕ (EndDivRing ρ) := ⟨fun n d ↦ EndDivRing.op (n • d.unop)⟩

instance : SMul ℤ (EndDivRing ρ) := ⟨fun n d ↦ EndDivRing.op (n • d.unop)⟩

instance : SMul k (EndDivRing ρ) := ⟨fun c d ↦ EndDivRing.op (c • d.unop)⟩

instance : NatCast (EndDivRing ρ) := ⟨fun n ↦ EndDivRing.op (n : IntertwiningMap ρ ρ)⟩

instance : IntCast (EndDivRing ρ) := ⟨fun n ↦ EndDivRing.op (n • (1 : IntertwiningMap ρ ρ))⟩

instance : Pow (EndDivRing ρ) ℕ := ⟨fun d n ↦ EndDivRing.op (d.unop ^ n)⟩

@[simp] theorem EndDivRing.unop_zero : (0 : EndDivRing ρ).unop = 0 := (rfl)

@[simp] theorem EndDivRing.unop_one : (1 : EndDivRing ρ).unop = 1 := (rfl)

@[simp] theorem EndDivRing.unop_add (a b : EndDivRing ρ) : (a + b).unop = a.unop + b.unop := (rfl)

@[simp] theorem EndDivRing.unop_neg (a : EndDivRing ρ) : (-a).unop = -a.unop := (rfl)

@[simp] theorem EndDivRing.unop_sub (a b : EndDivRing ρ) : (a - b).unop = a.unop - b.unop := (rfl)

@[simp] theorem EndDivRing.unop_mul (a b : EndDivRing ρ) : (a * b).unop = b.unop * a.unop := (rfl)

@[simp] theorem EndDivRing.unop_smul (c : k) (a : EndDivRing ρ) : (c • a).unop = c • a.unop := (rfl)

instance : Ring (EndDivRing ρ) :=
  Function.Injective.ring (fun d : EndDivRing ρ ↦ MulOpposite.op d.unop.toLinearMap)
    (fun _ _ h ↦ EndDivRing.ext (IntertwiningMap.toLinearMap_injective _ _
      (MulOpposite.op_injective h)))
    rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun d n ↦ by
      induction n with
      | zero => rfl
      | succ n ih =>
        have h1 : (d ^ (n + 1)).unop = d.unop ^ n * d.unop := by
          change d.unop ^ (n + 1) = _; rw [pow_succ]
        rw [h1, IntertwiningMap.coe_mul]
        change MulOpposite.op d.unop.toLinearMap * MulOpposite.op (d ^ n).unop.toLinearMap = _
        rw [ih, ← pow_succ'])
    (fun n ↦ MulOpposite.unop_injective <| by
      ext v; change ((n • (1 : IntertwiningMap ρ ρ)) : V → V) v = ((n : Module.End k V) : V → V) v
      simp)
    (fun n ↦ MulOpposite.unop_injective <| by
      ext v; change ((n • (1 : IntertwiningMap ρ ρ)) : V → V) v = ((n : Module.End k V) : V → V) v
      simp)

instance : Module k (EndDivRing ρ) where
  smul := (· • ·); one_smul _ := EndDivRing.ext (one_smul k _)
  mul_smul _ _ _ := EndDivRing.ext (mul_smul _ _ _); smul_zero _ := EndDivRing.ext (smul_zero _)
  smul_add _ _ _ := EndDivRing.ext (smul_add _ _ _)
  add_smul _ _ _ := EndDivRing.ext (add_smul _ _ _); zero_smul _ := EndDivRing.ext (zero_smul k _)

instance : Algebra k (EndDivRing ρ) :=
  Algebra.ofModule (fun _ _ _ ↦ EndDivRing.ext (by ext; simp))
    (fun _ _ _ ↦ EndDivRing.ext (by ext; simp))

@[simp] theorem EndDivRing.unop_algebraMap (c : k) :
    (algebraMap k (EndDivRing ρ) c).unop = algebraMap k (IntertwiningMap ρ ρ) c := by
  simp [Algebra.algebraMap_eq_smul_one]

/-- The canonical `k`-algebra isomorphism identifying `EndDivRing ρ` with
`(IntertwiningMap ρ ρ)ᵐᵒᵖ`. -/
def EndDivRing.equivMulOpposite (ρ : Representation k G V) :
    EndDivRing ρ ≃ₐ[k] (IntertwiningMap ρ ρ)ᵐᵒᵖ where
  toFun d := MulOpposite.op d.unop; invFun x := EndDivRing.op (MulOpposite.unop x)
  left_inv _ := rfl; right_inv _ := rfl; map_mul' _ _ := rfl; map_add' _ _ := rfl
  commutes' _ := MulOpposite.unop_injective (by simp [Algebra.algebraMap_eq_smul_one])

/-- Unfolding formula for `EndDivRing.equivMulOpposite`. -/
theorem EndDivRing.equivMulOpposite_def (ρ : Representation k G V) (d : EndDivRing ρ) :
    EndDivRing.equivMulOpposite ρ d = MulOpposite.op d.unop := (rfl)

@[simp] theorem EndDivRing.equivMulOpposite_apply (d : EndDivRing ρ) :
    EndDivRing.equivMulOpposite ρ d = MulOpposite.op d.unop := (rfl)

@[simp] theorem EndDivRing.equivMulOpposite_symm_apply (x : (IntertwiningMap ρ ρ)ᵐᵒᵖ) :
    (EndDivRing.equivMulOpposite ρ).symm x = EndDivRing.op (MulOpposite.unop x) := (rfl)

/-- Right `EndDivRing ρ`-module structure on `V` (`v <• d = d.unop v`). -/
instance instModuleEndDivRingOp : Module (EndDivRing ρ)ᵐᵒᵖ V where
  smul x v := (MulOpposite.unop x).unop v; one_smul _ := rfl; mul_smul _ _ _ := rfl
  smul_zero _ := map_zero _; smul_add _ _ _ := map_add _ _ _; add_smul _ _ _ := rfl
  zero_smul v := by change (0 : IntertwiningMap ρ ρ) v = 0; simp

@[simp] theorem op_smul_endDivRing (d : EndDivRing ρ) (v : V) :
    MulOpposite.op d • v = d.unop v := (rfl)

theorem right_smul_endDivRing (v : V) (d : EndDivRing ρ) : v <• d = d.unop v := (rfl)

instance instIsScalarTowerEndDivRingOp : IsScalarTower k (EndDivRing ρ)ᵐᵒᵖ V where
  smul_assoc c x v := by
    change (c • MulOpposite.unop x).unop v = c • (MulOpposite.unop x).unop v; simp

/-- Left `EndDivRing ρ`-module structure on `IntertwiningMap ρ σ`, `(d • u) v = u (v <• d)`. -/
instance instModuleEndDivRingIntertwiningMap : Module (EndDivRing ρ) (IntertwiningMap ρ σ) where
  smul d u := u.comp d.unop; mul_smul _ _ _ := rfl
  one_smul u := by ext v; change u ((1 : IntertwiningMap ρ ρ) v) = u v; simp
  smul_zero _ := by ext v; change (0 : IntertwiningMap ρ σ) _ = 0; simp
  smul_add d u₁ u₂ := by ext v; change (u₁ + u₂) (d.unop v) = u₁ (d.unop v) + u₂ (d.unop v); simp
  add_smul d₁ d₂ u := by
    ext v; change u ((d₁.unop + d₂.unop) v) = u (d₁.unop v) + u (d₂.unop v); simp
  zero_smul u := by ext v; change u ((0 : IntertwiningMap ρ ρ) v) = 0; simp

@[simp] theorem smul_intertwiningMap_apply (d : EndDivRing ρ) (u : IntertwiningMap ρ σ) (v : V) :
    (d • u) v = u (v <• d) := (rfl)

instance instIsScalarTowerEndDivRingIntertwiningMap :
    IsScalarTower k (EndDivRing ρ) (IntertwiningMap ρ σ) := ⟨fun _ _ _ ↦ by ext; simp⟩

instance instSMulCommClassEndDivRingIntertwiningMap :
    SMulCommClass k (EndDivRing ρ) (IntertwiningMap ρ σ) := ⟨fun _ _ _ ↦ by ext; simp⟩

end EndDivRing

section SchurDivisionRing

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V}

noncomputable instance instInvEndDivRing [ρ.IsIrreducible] : Inv (EndDivRing ρ) where
  inv d := by
    classical
    exact if hd : d = 0 then 0 else EndDivRing.op ((IntertwiningMap.ofBijective d.unop
      ((IsIrreducible.bijective_or_eq_zero d.unop).resolve_right fun h0 ↦
        hd (EndDivRing.ext h0))).symm.toIntertwiningMap)

/-- **Schur's Lemma**: for an irreducible representation `ρ` over a field `k`, `EndDivRing ρ` is a
division ring. -/
noncomputable instance instDivisionRingEndDivRing [ρ.IsIrreducible] :
    DivisionRing (EndDivRing ρ) where
  exists_pair_ne := by
    have : Nontrivial V := IsIrreducible.nontrivial ‹_›
    obtain ⟨v, hv⟩ := exists_ne (0 : V); refine ⟨0, 1, fun h01 ↦ hv ?_⟩
    have h := congrArg (fun d : EndDivRing ρ ↦ v <• d) h01.symm
    change (1 : IntertwiningMap ρ ρ) v = (0 : IntertwiningMap ρ ρ) v at h; simpa using h
  mul_inv_cancel d hd := by
    classical
    apply EndDivRing.ext; ext v
    have hbij := (IsIrreducible.bijective_or_eq_zero d.unop).resolve_right
      fun h0 ↦ hd (EndDivRing.ext h0)
    have hinv : d⁻¹ = EndDivRing.op
        ((IntertwiningMap.ofBijective d.unop hbij).symm.toIntertwiningMap) := by
      change (if hd' : d = 0 then 0 else _) = _; rw [dite_eq_right_of_eq_false (eq_false hd)]
    change (d * d⁻¹).unop v = (1 : EndDivRing ρ).unop v
    rw [EndDivRing.unop_mul, hinv, EndDivRing.unop_op]
    exact (IntertwiningMap.ofBijective d.unop hbij).left_inv v
  inv_zero := by classical change (if hd : (0 : EndDivRing ρ) = 0 then 0 else _) = 0; simp
  nnqsmul := _; nnqsmul_def _ _ := rfl; qsmul := _; qsmul_def _ _ := rfl

end SchurDivisionRing

/-! ### Anti-involution on `EndDivRing ρ` from a nondegenerate reflexive invariant form -/

section StarRing

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] {ρ : Representation k G V} {s : BilinForm k V}

/-- The adjoint of `f : IntertwiningMap ρ ρ` with respect to a nondegenerate `G`-invariant form
`s` on a finite-dimensional representation `ρ`. -/
noncomputable def IsInvariantForm.intertwiningAdjoint (hs_inv : IsInvariantForm ρ s)
    (hs_nd : s.Nondegenerate) (f : IntertwiningMap ρ ρ) : IntertwiningMap ρ ρ where
  toLinearMap := s.leftAdjointOfNondegenerate hs_nd f.toLinearMap
  isIntertwining' g := LinearMap.ext fun v ↦ by
    have hinj : Function.Injective (ρ g) := fun x y hxy ↦
      sub_eq_zero.mp <| hs_nd.1 (x - y) fun w ↦ by
        rw [← hs_inv.apply g (x - y) w, map_sub, hxy, sub_self, map_zero, LinearMap.zero_apply]
    refine sub_eq_zero.mp <| hs_nd.1 _ fun w ↦ ?_
    obtain ⟨v', rfl⟩ := LinearMap.injective_iff_surjective.mp hinj w
    have hadj (x y : V) :
        s (s.leftAdjointOfNondegenerate hs_nd f.toLinearMap x) y = s x (f y) :=
      s.isAdjointPairLeftAdjointOfNondegenerate hs_nd f.toLinearMap x y
    simp only [map_sub, LinearMap.sub_apply, LinearMap.comp_apply]
    rw [hadj _ ((ρ g) v'), IntertwiningMap.isIntertwining ρ ρ f g v',
      hs_inv.apply g v (f v'), ← hadj v v', ← hs_inv.apply g _ v', sub_self]

/-- Unfolding formula for `IsInvariantForm.intertwiningAdjoint`. -/
theorem IsInvariantForm.intertwiningAdjoint_def (hs_inv : IsInvariantForm ρ s)
    (hs_nd : s.Nondegenerate) (f : IntertwiningMap ρ ρ) :
    (IsInvariantForm.intertwiningAdjoint hs_inv hs_nd f).toLinearMap =
      s.leftAdjointOfNondegenerate hs_nd f.toLinearMap := (rfl)

@[simp] theorem IsInvariantForm.apply_intertwiningAdjoint_left (hs_inv : IsInvariantForm ρ s)
    (hs_nd : s.Nondegenerate) (f : IntertwiningMap ρ ρ) (v v' : V) :
    s (IsInvariantForm.intertwiningAdjoint hs_inv hs_nd f v) v' = s v (f v') :=
  s.isAdjointPairLeftAdjointOfNondegenerate hs_nd f.toLinearMap v v'

@[simp] theorem IsInvariantForm.apply_intertwiningAdjoint_right (hs_inv : IsInvariantForm ρ s)
    (hs_nd : s.Nondegenerate) (hs_refl : s.IsRefl)
    (f : IntertwiningMap ρ ρ) (v v' : V) :
    s (f v) v' = s v (IsInvariantForm.intertwiningAdjoint hs_inv hs_nd f v') := by
  rcases PaperLib.LinearMap.BilinForm.IsRefl.isSymm_or_isAlt hs_refl with hsymm | halt
  · rw [hsymm.eq (f v) v', ← IsInvariantForm.apply_intertwiningAdjoint_left hs_inv hs_nd f v' v,
      hsymm.eq]
  · rw [← halt.neg_eq, ← IsInvariantForm.apply_intertwiningAdjoint_left hs_inv hs_nd f v' v,
      halt.neg_eq]

omit [FiniteDimensional k V] in
private theorem endDivRing_ext_left (hs_nd : s.Nondegenerate)
    {d₁ d₂ : EndDivRing ρ}
    (h : ∀ v v' : V, s (d₁.unop v) v' = s (d₂.unop v) v') : d₁ = d₂ := by
  ext v; refine sub_eq_zero.mp <| hs_nd.1 _ fun v' ↦ ?_; rw [map_sub, LinearMap.sub_apply]
  simp only [IntertwiningMap.coe_toLinearMap, h v v', sub_self]

/-- A nondegenerate reflexive `G`-invariant form `s` on finite-dimensional `ρ` equips
`EndDivRing ρ` with an anti-involution (`StarRing`) satisfying `s (v <• d) v' = s v (v' <• star d)`.
-/
@[instance_reducible]
noncomputable def IsInvariantForm.starRing (hs_inv : IsInvariantForm ρ s)
    (hs_nd : s.Nondegenerate) (hs_refl : s.IsRefl) :
    StarRing (EndDivRing ρ) where
  star d := EndDivRing.op (IsInvariantForm.intertwiningAdjoint hs_inv hs_nd d.unop)
  star_involutive d := endDivRing_ext_left hs_nd fun v v' ↦ by
    change s (IsInvariantForm.intertwiningAdjoint hs_inv hs_nd
      (IsInvariantForm.intertwiningAdjoint hs_inv hs_nd d.unop) v) v' = _
    rw [IsInvariantForm.apply_intertwiningAdjoint_left hs_inv hs_nd,
      ← IsInvariantForm.apply_intertwiningAdjoint_right hs_inv hs_nd hs_refl]
  star_mul d₁ d₂ := endDivRing_ext_left hs_nd fun v v' ↦ by
    change s (IsInvariantForm.intertwiningAdjoint hs_inv hs_nd (d₂.unop * d₁.unop) v) v' =
      s (IsInvariantForm.intertwiningAdjoint hs_inv hs_nd d₁.unop
        (IsInvariantForm.intertwiningAdjoint hs_inv hs_nd d₂.unop v)) v'
    rw [IsInvariantForm.apply_intertwiningAdjoint_left hs_inv hs_nd,
      IntertwiningMap.mul_apply,
      IsInvariantForm.apply_intertwiningAdjoint_left hs_inv hs_nd d₁.unop,
      IsInvariantForm.apply_intertwiningAdjoint_left hs_inv hs_nd d₂.unop]
  star_add d₁ d₂ := endDivRing_ext_left hs_nd fun v v' ↦ by
    change s (IsInvariantForm.intertwiningAdjoint hs_inv hs_nd (d₁.unop + d₂.unop) v) v' =
      s (IsInvariantForm.intertwiningAdjoint hs_inv hs_nd d₁.unop v +
        IsInvariantForm.intertwiningAdjoint hs_inv hs_nd d₂.unop v) v'
    rw [IsInvariantForm.apply_intertwiningAdjoint_left hs_inv hs_nd]
    change s v (d₁.unop v' + d₂.unop v') = _
    rw [map_add, ← IsInvariantForm.apply_intertwiningAdjoint_left hs_inv hs_nd d₁.unop,
      ← IsInvariantForm.apply_intertwiningAdjoint_left hs_inv hs_nd d₂.unop, map_add,
      LinearMap.add_apply]

/-- Characterization of the `s`-adjoint anti-involution: `s (v <• d) v' = s v (v' <• star d)`. -/
theorem IsInvariantForm.star_spec (hs_inv : IsInvariantForm ρ s) (hs_nd : s.Nondegenerate)
    (hs_refl : s.IsRefl) (d : EndDivRing ρ) (v v' : V) :
    let _ := IsInvariantForm.starRing hs_inv hs_nd hs_refl; s (v <• d) v' = s v (v' <• star d) :=
  IsInvariantForm.apply_intertwiningAdjoint_right hs_inv hs_nd hs_refl d.unop v v'

/-- The `s`-adjoint anti-involution commutes with base-field scalar multiplication. -/
@[simp] theorem IsInvariantForm.star_smul (hs_inv : IsInvariantForm ρ s) (hs_nd : s.Nondegenerate)
    (hs_refl : s.IsRefl) (c : k) (d : EndDivRing ρ) :
    let _ := IsInvariantForm.starRing hs_inv hs_nd hs_refl; star (c • d) = c • star d := by
  let _ := IsInvariantForm.starRing hs_inv hs_nd hs_refl; ext v
  refine sub_eq_zero.mp <| hs_nd.2 _ fun v' ↦ ?_; rw [map_sub]
  change s v' (v <• star (c • d)) - s v' (v <• (c • star d)) = 0
  rw [← IsInvariantForm.star_spec hs_inv hs_nd hs_refl (c • d) v' v]
  have h1 : s (v' <• (c • d)) v = c * s (v' <• d) v := by change s ((c • d.unop) v') v = _; simp
  have h2 : s v' (v <• (c • star d)) = c * s (v' <• d) v := by
    change s v' (c • (star d).unop v) = _
    rw [map_smul, smul_eq_mul, ← right_smul_endDivRing,
      ← IsInvariantForm.star_spec hs_inv hs_nd hs_refl d v' v]
  rw [h1, h2, sub_self]

/-- Uniqueness of the `s`-adjoint anti-involution on `EndDivRing ρ`. -/
theorem IsInvariantForm.star_eq_of_spec (hs_inv : IsInvariantForm ρ s) (hs_nd : s.Nondegenerate)
    (hs_refl : s.IsRefl) {d d' : EndDivRing ρ}
    (h : ∀ v v' : V, s (v <• d) v' = s v (v' <• d')) :
    let _ := IsInvariantForm.starRing hs_inv hs_nd hs_refl; d' = star d := by
  let _ := IsInvariantForm.starRing hs_inv hs_nd hs_refl; ext v'
  refine sub_eq_zero.mp <| hs_nd.2 _ fun v ↦ ?_; rw [map_sub]
  change s v (d'.unop v') - s v ((star d).unop v') = 0
  rw [← right_smul_endDivRing,
    ← right_smul_endDivRing, ← h v v',
    ← IsInvariantForm.star_spec hs_inv hs_nd hs_refl d v v', sub_self]

end StarRing

/-! ### Balanced tensor evaluation and the isotypical decomposition -/

open TauCeti

section IsotypicalEval

variable {k G V H : Type*} [CommRing k] [Monoid G]
  [AddCommGroup V] [Module k V] [AddCommGroup H] [Module k H]

/-- The `G`-representation on `BalancedTensorProduct k (EndDivRing ρ) V (IntertwiningMap ρ σ)`
acting via `ρ g` on `V` and trivially on `IntertwiningMap ρ σ`. -/
def isotypicalTensorRep (ρ : Representation k G V) (σ : Representation k G H) :
    Representation k G (BalancedTensorProduct k (EndDivRing ρ) V (IntertwiningMap ρ σ)) where
  toFun g := BalancedTensorProduct.map (ρ g) LinearMap.id
    (fun d v ↦ (IntertwiningMap.isIntertwining ρ ρ d.unop g v).symm) (fun _ _ ↦ rfl)
  map_one' := BalancedTensorProduct.hom_ext fun _ _ ↦ by simp
  map_mul' _ _ := BalancedTensorProduct.hom_ext fun _ _ ↦ by simp

/-- Unfolding formula for `isotypicalTensorRep`. -/
theorem isotypicalTensorRep_def (ρ : Representation k G V) (σ : Representation k G H) (g : G) :
    isotypicalTensorRep ρ σ g = BalancedTensorProduct.map (ρ g) LinearMap.id
      (fun d v ↦ (IntertwiningMap.isIntertwining ρ ρ d.unop g v).symm) (fun _ _ ↦ rfl) := (rfl)

@[simp] theorem isotypicalTensorRep_tmul (ρ : Representation k G V) (σ : Representation k G H)
    (g : G) (v : V) (u : IntertwiningMap ρ σ) :
    isotypicalTensorRep ρ σ g (BalancedTensorProduct.tmul k (EndDivRing ρ) v u) =
      BalancedTensorProduct.tmul k (EndDivRing ρ) (ρ g v) u := by simp [isotypicalTensorRep_def]

private def isotypicalEvalLM (ρ : Representation k G V) (σ : Representation k G H) :
    BalancedTensorProduct k (EndDivRing ρ) V (IntertwiningMap ρ σ) →ₗ[k] H :=
  BalancedTensorProduct.lift
    (LinearMap.mk₂ k (fun (v : V) (u : IntertwiningMap ρ σ) ↦ u v)
      (fun v₁ v₂ u ↦ map_add u v₁ v₂) (fun c v u ↦ map_smul u c v)
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)) (fun _ _ _ ↦ rfl)

private lemma isotypicalEvalLM_tmul (ρ : Representation k G V) (σ : Representation k G H)
    (v : V) (u : IntertwiningMap ρ σ) :
    isotypicalEvalLM ρ σ (BalancedTensorProduct.tmul k (EndDivRing ρ) v u) = u v :=
  BalancedTensorProduct.lift_tmul _ _ v u

/-- The canonical `G`-equivariant evaluation map
`V ⊗[EndDivRing ρ] IntertwiningMap ρ σ →ₗ[k] H` sending `v ⊗ₜ u ↦ u v`. -/
def isotypicalEval (ρ : Representation k G V) (σ : Representation k G H) :
    IntertwiningMap (isotypicalTensorRep ρ σ) σ where
  toLinearMap := isotypicalEvalLM ρ σ
  isIntertwining' g := BalancedTensorProduct.hom_ext fun v u ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, isotypicalTensorRep_tmul,
      isotypicalEvalLM_tmul, isotypicalEvalLM_tmul, IntertwiningMap.isIntertwining]

/-- Unfolding formula for `isotypicalEval`. -/
theorem isotypicalEval_def (ρ : Representation k G V) (σ : Representation k G H) :
    (isotypicalEval ρ σ).toLinearMap = BalancedTensorProduct.lift
      (LinearMap.mk₂ k (fun (v : V) (u : IntertwiningMap ρ σ) ↦ u v)
        (fun v₁ v₂ u ↦ map_add u v₁ v₂) (fun c v u ↦ map_smul u c v)
        (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)) (fun _ _ _ ↦ rfl) := (rfl)

@[simp] theorem isotypicalEval_tmul (ρ : Representation k G V) (σ : Representation k G H)
    (v : V) (u : IntertwiningMap ρ σ) :
    isotypicalEval ρ σ (BalancedTensorProduct.tmul k (EndDivRing ρ) v u) = u v :=
  isotypicalEvalLM_tmul ρ σ v u

end IsotypicalEval

section Injectivity

variable {k G V H : Type*} [Field k] [Monoid G]
  [AddCommGroup V] [Module k V] [AddCommGroup H] [Module k H]

/-- **Injectivity of balanced tensor evaluation**: for any simple representation `ρ` over a field
`k`, `V ⊗[EndDivRing ρ] IntertwiningMap ρ σ → H` is injective. -/
theorem isotypicalEval_injective (ρ : Representation k G V) (σ : Representation k G H)
    [ρ.IsIrreducible] : Function.Injective (isotypicalEval ρ σ) := by
  classical
  let b := Module.Basis.ofVectorSpace (EndDivRing ρ)ᵐᵒᵖ V
  rw [← IntertwiningMap.coe_toLinearMap, ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro z hz; rw [LinearMap.mem_ker] at hz; set f := b.balancedTensorProductEquiv (k := k) z
  have hzsum : ∑ i ∈ f.support, (f i) (b i) = 0 := by
    have hrep := b.balancedTensorProductEquiv_symm_apply (k := k) f
    simp only [f, LinearEquiv.symm_apply_apply] at hrep
    simpa [Finsupp.sum, map_sum] using (by rw [← hrep]; exact hz :
      (isotypicalEval ρ σ).toLinearMap
        (f.sum fun i u ↦ BalancedTensorProduct.tmul k (EndDivRing ρ) (b i) u) = 0)
  have hf0 : f = 0 := by
    refine Finsupp.ext fun i₀ ↦ ?_; by_contra hi₀
    have hi₀_mem : i₀ ∈ f.support := Finsupp.mem_support_iff.mpr hi₀
    have hli : LinearIndependent (Module.End k[G] ρ.asModule)
        (fun i : f.support ↦ ρ.asModuleEquiv.symm (b i)) := by
      rw [Fintype.linearIndependent_iff]; intro c hc i
      let d : f.support → (EndDivRing ρ)ᵐᵒᵖ := fun j ↦
        MulOpposite.op (EndDivRing.op ((IntertwiningMap.equivAlgEnd ρ).symm (c j)))
      have hcV : ∑ j : f.support, d j • b j = 0 := by
        apply ρ.asModuleEquiv.symm.injective; rw [map_zero, map_sum, ← hc]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj : (IntertwiningMap.equivAlgEnd ρ).symm (c j) (b j) =
            ρ.asModuleEquiv (c j (ρ.asModuleEquiv.symm (b j))) := rfl
        simp only [d, op_smul_endDivRing]; rw [hj, LinearEquiv.symm_apply_apply]; rfl
      have hd0 := (Fintype.linearIndependent_iff.mp
        (b.linearIndependent.comp Subtype.val Subtype.val_injective)) d hcV i
      exact (IntertwiningMap.equivAlgEnd ρ).symm.injective <| by
        simpa [d] using congrArg (fun x : (EndDivRing ρ)ᵐᵒᵖ ↦ (MulOpposite.unop x).unop) hd0
    have : IsSimpleModule k[G] ρ.asModule :=
      (irreducible_iff_isSimpleModule_asModule ρ).mp inferInstance
    apply hi₀; ext v
    obtain ⟨r, hr⟩ := hli.exists_smul_eq
      (fun j : f.support ↦ if j.1 = i₀ then ρ.asModuleEquiv.symm v else 0)
    have hr' : ∀ j ∈ f.support, ρ.asAlgebraHom r (b j) = if j = i₀ then v else 0 := fun j hj ↦ by
      have h := congrArg ρ.asModuleEquiv (hr ⟨j, hj⟩)
      rw [Representation.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply,
        apply_ite ρ.asModuleEquiv, LinearEquiv.apply_symm_apply, map_zero] at h
      exact h
    have hact := congrArg (σ.asAlgebraHom r) hzsum
    simp only [map_sum, map_zero, ← IntertwiningMap.apply_asAlgebraHom] at hact
    have hact' : ∑ j ∈ f.support, (f j) (if j = i₀ then v else 0) = 0 := by
      rw [← hact]; exact Finset.sum_congr rfl fun j hj ↦ by rw [hr' j hj]
    rw [Finset.sum_eq_single_of_mem i₀ hi₀_mem (fun j _ hjne ↦ by simp [hjne])] at hact'
    simpa using hact'
  apply (b.balancedTensorProductEquiv (k := k)).injective; simpa [f] using hf0

/-- The `ρ`-isotypic subrepresentation of `σ`. -/
noncomputable def isotypicSubrep (ρ : Representation k G V) (σ : Representation k G H) :
    Subrepresentation σ where
  toSubmodule := ((isotypicComponent k[G] σ.asModule ρ.asModule).restrictScalars k).map
    (σ.asModuleEquiv.toLinearMap.restrictScalars k)
  apply_mem_toSubmodule g w hw := by
    obtain ⟨y, hy, rfl⟩ := hw
    refine ⟨MonoidAlgebra.of k G g • y,
      Submodule.smul_mem (isotypicComponent k[G] σ.asModule ρ.asModule)
        (MonoidAlgebra.of k G g) hy, ?_⟩
    change σ.asModuleEquiv (MonoidAlgebra.of k G g • y) = σ g (σ.asModuleEquiv y)
    rw [Representation.asModuleEquiv_map_smul]; simp

/-- Unfolding formula for `isotypicSubrep`. -/
theorem isotypicSubrep_def (ρ : Representation k G V) (σ : Representation k G H) :
    (isotypicSubrep ρ σ).toSubmodule =
      ((isotypicComponent k[G] σ.asModule ρ.asModule).restrictScalars k).map
        (σ.asModuleEquiv.toLinearMap.restrictScalars k) := (rfl)

/-- The image of `isotypicalEval ρ σ` equals the `ρ`-isotypic subrepresentation of `σ`. -/
theorem range_isotypicalEval (ρ : Representation k G V) (σ : Representation k G H)
    [ρ.IsIrreducible] :
    LinearMap.range (isotypicalEval ρ σ).toLinearMap = (isotypicSubrep ρ σ).toSubmodule := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    induction z using BalancedTensorProduct.induction_on with
    | ht v u =>
      exact ⟨(IntertwiningMap.equivLinearMapAsModule ρ σ u) (ρ.asModuleEquiv.symm v),
        (IntertwiningMap.equivLinearMapAsModule ρ σ u).apply_mem_isotypicComponent _,
        by rw [IntertwiningMap.coe_toLinearMap, isotypicalEval_tmul]; rfl⟩
    | ha _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  · rintro _ ⟨y, hy, rfl⟩
    change y ∈ isotypicComponent k[G] σ.asModule ρ.asModule at hy
    rw [isotypicComponent, sSup_eq_iSup'] at hy
    refine Submodule.iSup_induction
      (motive := fun y ↦ ∃ z, (isotypicalEval ρ σ).toLinearMap z = σ.asModuleEquiv y)
      _ hy (fun m z hz ↦ ?_) ⟨0, by rw [map_zero, map_zero]⟩
      (fun _ _ ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ ↦ ⟨z₁ + z₂, by rw [map_add, hz₁, hz₂, map_add]⟩)
    obtain ⟨e⟩ := m.2
    let u : IntertwiningMap ρ σ :=
      (IntertwiningMap.equivLinearMapAsModule ρ σ).symm (m.1.subtype.comp e.symm.toLinearMap)
    refine ⟨BalancedTensorProduct.tmul k (EndDivRing ρ) (ρ.asModuleEquiv (e ⟨z, hz⟩)) u, ?_⟩
    rw [IntertwiningMap.coe_toLinearMap, isotypicalEval_tmul]
    change σ.asModuleEquiv (m.1.subtype (e.symm (ρ.asModuleEquiv.symm
      (ρ.asModuleEquiv (e ⟨z, hz⟩))))) = σ.asModuleEquiv z
    rw [LinearEquiv.symm_apply_apply, e.symm_apply_apply]; rfl

end Injectivity

section DirectSumDecomp

variable {k G H : Type*} [Field k] [Monoid G] [AddCommGroup H] [Module k H]
  {ι : Type*} [DecidableEq ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

private noncomputable def directSumIsotypicalEval (ρ : ∀ i, Representation k G (V i))
    (σ : Representation k G H) :
    IntertwiningMap (Representation.directSum fun i ↦ isotypicalTensorRep (ρ i) σ) σ where
  toLinearMap := DirectSum.toModule k ι H fun i ↦ (isotypicalEval (ρ i) σ).toLinearMap
  isIntertwining' g := DirectSum.linearMap_ext _ fun i ↦ BalancedTensorProduct.hom_ext fun v u ↦ by
    simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, Representation.directSum_apply,
      DirectSum.lmap_of]
    rw [← DirectSum.lof_eq_of (R := k), DirectSum.toModule_lof (R := k),
      ← DirectSum.lof_eq_of (R := k), DirectSum.toModule_lof (R := k),
      IntertwiningMap.coe_toLinearMap, isotypicalTensorRep_tmul,
      isotypicalEval_tmul, isotypicalEval_tmul, IntertwiningMap.isIntertwining]

/-- **The isotypical decomposition of a semisimple representation**: for pairwise non-isomorphic
simple `{ρ i}` covering every irreducible subrepresentation of semisimple `σ`,
`(⨁ i, V i ⊗[EndDivRing (ρ i)] IntertwiningMap (ρ i) σ) ≃ σ`. -/
noncomputable def isotypicalDecompEquiv (ρ : ∀ i, Representation k G (V i))
    (σ : Representation k G H) [∀ i, (ρ i).IsIrreducible] [σ.IsSemisimpleRepresentation]
    (hρ : ∀ i j, Nonempty ((ρ i).Equiv (ρ j)) → i = j)
    (hcover : ∀ U : Subrepresentation σ, U.toRepresentation.IsIrreducible →
      ∃ i, Nonempty ((ρ i).Equiv U.toRepresentation)) :
    (Representation.directSum fun i ↦ isotypicalTensorRep (ρ i) σ).Equiv σ := by
  refine (directSumIsotypicalEval ρ σ).ofBijective ⟨?_, ?_⟩
  · have hS : ∀ i j, Nonempty ((ρ i).asModule ≃ₗ[k[G]] (ρ j).asModule) → i = j :=
      fun i j ⟨e⟩ ↦ hρ i j ⟨TauCeti.Representation.equivOfAsModuleLinearEquiv e⟩
    have : ∀ i, IsSimpleModule k[G] (ρ i).asModule :=
      fun i ↦ (irreducible_iff_isSimpleModule_asModule (ρ i)).mp inferInstance
    have hind := TauCeti.iSupIndep_isotypicComponent k[G] σ.asModule (fun i ↦ (ρ i).asModule) hS
    have hind' : iSupIndep fun i ↦ (isotypicSubrep (ρ i) σ).toSubmodule := by
      intro i; rw [disjoint_iff, Submodule.eq_bot_iff]; rintro x ⟨⟨y, hy, rfl⟩, hxs⟩
      have hxs' : y ∈ ⨆ j, ⨆ (_ : j ≠ i), isotypicComponent k[G] σ.asModule (ρ j).asModule := by
        have hm := Submodule.iSup_induction
          (motive := fun z ↦ σ.asModuleEquiv.symm z ∈
            ⨆ j, ⨆ (_ : j ≠ i), isotypicComponent k[G] σ.asModule (ρ j).asModule) _ hxs
          (fun j z hz ↦ Submodule.iSup_induction (motive := fun w ↦ σ.asModuleEquiv.symm w ∈
            ⨆ j, ⨆ (_ : j ≠ i), isotypicComponent k[G] σ.asModule (ρ j).asModule) _ hz
            (fun hji _ ⟨y', hy', hzy⟩ ↦ by
              rw [← hzy]; change σ.asModuleEquiv.symm (σ.asModuleEquiv y') ∈ _
              rw [LinearEquiv.symm_apply_apply]
              exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hji hy'))
            (by rw [map_zero]; exact Submodule.zero_mem _)
            (fun _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb))
          (by rw [map_zero]; exact Submodule.zero_mem _)
          (fun _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
        change σ.asModuleEquiv.symm (σ.asModuleEquiv y) ∈ _ at hm
        rwa [LinearEquiv.symm_apply_apply] at hm
      have h0 : y ∈ isotypicComponent k[G] σ.asModule (ρ i).asModule ⊓
          ⨆ j, ⨆ (_ : j ≠ i), isotypicComponent k[G] σ.asModule (ρ j).asModule := ⟨hy, hxs'⟩
      rw [disjoint_iff.mp (hind i), Submodule.mem_bot] at h0; subst h0; exact map_zero _
    have heval : (directSumIsotypicalEval ρ σ).toLinearMap =
        (DFinsupp.lsum ℕ fun i ↦ (isotypicSubrep (ρ i) σ).toSubmodule.subtype) ∘ₗ
          DFinsupp.mapRange.linearMap fun i ↦
            (isotypicalEval (ρ i) σ).toLinearMap.codRestrict (isotypicSubrep (ρ i) σ).toSubmodule
              fun z ↦ (range_isotypicalEval (ρ i) σ).le (LinearMap.mem_range_self _ z) :=
      DirectSum.linearMap_ext _ fun i ↦ LinearMap.ext fun z ↦ by
        simp [directSumIsotypicalEval, DirectSum.lof_eq_of]; rfl
    change Function.Injective (directSumIsotypicalEval ρ σ).toLinearMap
    rw [heval, LinearMap.coe_comp]
    exact hind'.dfinsupp_lsum_injective.comp <|
      (DFinsupp.mapRange_injective _ fun _ ↦ map_zero _).mpr fun i x y hxy ↦
        isotypicalEval_injective (ρ i) σ (congrArg Subtype.val hxy)
  · intro w
    have hss := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule σ).mp inferInstance
    have hw : σ.asModuleEquiv.symm w ∈
        ⨆ m : {m : Submodule k[G] σ.asModule // IsSimpleModule k[G] m}, m.1 := by
      have htop : σ.asModuleEquiv.symm w ∈ (⊤ : Submodule k[G] σ.asModule) := Submodule.mem_top
      rwa [← IsSemisimpleModule.sSup_simples_eq_top k[G] σ.asModule, sSup_eq_iSup'] at htop
    have hmem : ∀ y ∈ ⨆ m : {m : Submodule k[G] σ.asModule // IsSimpleModule k[G] m}, m.1,
        ∃ z, (directSumIsotypicalEval ρ σ).toLinearMap z = σ.asModuleEquiv y := fun y hy ↦ by
      refine Submodule.iSup_induction
        (motive := fun y ↦ ∃ z, (directSumIsotypicalEval ρ σ).toLinearMap z = σ.asModuleEquiv y)
        _ hy (fun m x hx ↦ ?_) ⟨0, by rw [map_zero, map_zero]⟩
        (fun _ _ ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ ↦ ⟨z₁ + z₂, by rw [map_add, hz₁, hz₂, map_add]⟩)
      have : (Subrepresentation.ofSubmodule' m.1).toRepresentation.IsIrreducible :=
        isIrreducible_toRepresentation_of_isAtom
          (Subrepresentation.isSimpleModule_asSubmodule_iff.mp m.2)
      obtain ⟨i, ⟨e⟩⟩ := hcover (Subrepresentation.ofSubmodule' m.1) inferInstance
      let e' : (ρ i).asModule ≃ₗ[k[G]] m.1 :=
        (TauCeti.Representation.asModuleLinearEquivOfEquiv e).trans
          (Subrepresentation.ofSubmodule' m.1).asModuleEquivAsSubmodule
      let u : IntertwiningMap (ρ i) σ :=
        (IntertwiningMap.equivLinearMapAsModule (ρ i) σ).symm (m.1.subtype.comp e'.toLinearMap)
      refine ⟨DirectSum.lof k ι _ i (BalancedTensorProduct.tmul k (EndDivRing (ρ i))
        ((ρ i).asModuleEquiv (e'.symm ⟨x, hx⟩)) u), ?_⟩
      simp only [directSumIsotypicalEval, DirectSum.toModule_lof,
        IntertwiningMap.coe_toLinearMap, isotypicalEval_tmul, u,
        IntertwiningMap.equivLinearMapAsModule_symm_apply]
      change σ.asModuleEquiv (m.1.subtype (e' ((ρ i).asModuleEquiv.symm
        ((ρ i).asModuleEquiv (e'.symm ⟨x, hx⟩))))) = σ.asModuleEquiv x
      rw [LinearEquiv.symm_apply_apply, e'.apply_symm_apply]; rfl
    obtain ⟨z, hz⟩ := hmem (σ.asModuleEquiv.symm w) hw
    exact ⟨z, hz.trans (σ.asModuleEquiv.apply_symm_apply w)⟩

private noncomputable def factorMapOnDirectSum (ρ : ∀ i, Representation k G (V i))
    (σ : Representation k G H)
    (F : ∀ i, Module.End (EndDivRing (ρ i)) (IntertwiningMap (ρ i) σ)) :
    IntertwiningMap (Representation.directSum fun i ↦ isotypicalTensorRep (ρ i) σ)
      (Representation.directSum fun i ↦ isotypicalTensorRep (ρ i) σ) where
  toLinearMap := DirectSum.lmap fun i ↦ BalancedTensorProduct.map LinearMap.id
    ((F i).restrictScalars k) (fun _ _ ↦ rfl)
    (fun d u ↦ (map_smul (F i) d u : (F i).restrictScalars k (d • u) = _))
  isIntertwining' g := DirectSum.linearMap_ext _ fun i ↦ BalancedTensorProduct.hom_ext fun v u ↦ by
    simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, Representation.directSum_apply,
      DirectSum.lmap_of]
    congr 1; rw [isotypicalTensorRep_tmul]
    erw [BalancedTensorProduct.map_tmul, BalancedTensorProduct.map_tmul]
    rw [isotypicalTensorRep_tmul]; rfl

private lemma factorMapOnDirectSum_of_tmul (ρ : ∀ i, Representation k G (V i))
    (σ : Representation k G H) (F : ∀ i, Module.End (EndDivRing (ρ i)) (IntertwiningMap (ρ i) σ))
    (i : ι) (v : V i) (u : IntertwiningMap (ρ i) σ) :
    factorMapOnDirectSum ρ σ F (DirectSum.of _ i
      (BalancedTensorProduct.tmul k (EndDivRing (ρ i)) v u)) =
      DirectSum.of _ i (BalancedTensorProduct.tmul k (EndDivRing (ρ i)) v (F i u)) := by
  change (DirectSum.lmap _) (DirectSum.of _ i _) = _; rw [DirectSum.lmap_of]
  congr 1; exact BalancedTensorProduct.map_tmul _ _ _ _ _ _

end DirectSumDecomp

section DecompAPI

variable {k G H : Type*} [Field k] [Monoid G] [AddCommGroup H] [Module k H]
  {ι : Type*} [DecidableEq ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  (ρ : ∀ i, Representation k G (V i)) (σ : Representation k G H)
  [∀ i, (ρ i).IsIrreducible] [σ.IsSemisimpleRepresentation]
  (hρ : ∀ i j, Nonempty ((ρ i).Equiv (ρ j)) → i = j)
  (hcover : ∀ U : Subrepresentation σ, U.toRepresentation.IsIrreducible →
    ∃ i, Nonempty ((ρ i).Equiv U.toRepresentation))

include hρ hcover

/-- Unfolding formula for `isotypicalDecompEquiv`. -/
theorem isotypicalDecompEquiv_def :
    (isotypicalDecompEquiv ρ σ hρ hcover).toLinearMap =
      DirectSum.toModule k ι H fun i ↦ (isotypicalEval (ρ i) σ).toLinearMap := (rfl)

@[simp] theorem isotypicalDecompEquiv_of_tmul (i : ι) (v : V i) (u : IntertwiningMap (ρ i) σ) :
    isotypicalDecompEquiv ρ σ hρ hcover (DirectSum.of (fun j ↦
      BalancedTensorProduct k (EndDivRing (ρ j)) (V j) (IntertwiningMap (ρ j) σ)) i
      (BalancedTensorProduct.tmul k (EndDivRing (ρ i)) v u)) = u v := by
  change (directSumIsotypicalEval ρ σ) (DirectSum.lof k ι _ i
    (BalancedTensorProduct.tmul k (EndDivRing (ρ i)) v u)) = u v
  simp [directSumIsotypicalEval]

@[simp] theorem isotypicalDecompEquiv_symm_apply_apply (i : ι) (v : V i)
    (u : IntertwiningMap (ρ i) σ) :
    (isotypicalDecompEquiv ρ σ hρ hcover).symm (u v) = DirectSum.of (fun j ↦
      BalancedTensorProduct k (EndDivRing (ρ j)) (V j) (IntertwiningMap (ρ j) σ)) i
      (BalancedTensorProduct.tmul k (EndDivRing (ρ i)) v u) := by
  apply (isotypicalDecompEquiv ρ σ hρ hcover).injective; simp

end DecompAPI

section DecompExt

variable {k G H H' : Type*} [Field k] [Monoid G] [AddCommGroup H] [Module k H]
  [AddCommGroup H'] [Module k H'] {ι : Type*} {V : ι → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

private lemma decomp_eq_of_tmul {ρ : ∀ i, Representation k G (V i)} {σ : Representation k G H}
    [∀ i, (ρ i).IsIrreducible] [σ.IsSemisimpleRepresentation]
    (hρ : ∀ i j, Nonempty ((ρ i).Equiv (ρ j)) → i = j)
    (hcover : ∀ U : Subrepresentation σ, U.toRepresentation.IsIrreducible →
      ∃ i, Nonempty ((ρ i).Equiv U.toRepresentation))
    (f₁ f₂ : H →ₗ[k] H') (h : ∀ i v (u : IntertwiningMap (ρ i) σ), f₁ (u v) = f₂ (u v)) :
    f₁ = f₂ := by
  classical
  let E := isotypicalDecompEquiv ρ σ hρ hcover
  ext w; obtain ⟨z, rfl⟩ := E.surjective w
  induction z using DirectSum.induction_on with
  | zero => simp
  | of i x =>
    induction x using BalancedTensorProduct.induction_on with
    | ht v u =>
      change f₁ (E (DirectSum.of _ i _)) = f₂ (E (DirectSum.of _ i _))
      rw [isotypicalDecompEquiv_of_tmul]; exact h i v u
    | ha a b ha hb =>
      have ha' : f₁ (E (DirectSum.of _ i a)) = f₂ (E (DirectSum.of _ i a)) := ha
      have hb' : f₁ (E (DirectSum.of _ i b)) = f₂ (E (DirectSum.of _ i b)) := hb
      change f₁ (E (DirectSum.of _ i (a + b))) = f₂ (E (DirectSum.of _ i (a + b)))
      rw [map_add, map_add, map_add, map_add, ha', hb']
  | add _ _ ha hb => simp only [map_add] at ha hb ⊢; rw [ha, hb]

end DecompExt

section EndRingAPI

variable {k G H : Type*} [Field k] [Monoid G] [AddCommGroup H] [Module k H]
  {ι : Type*} [DecidableEq ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  (ρ : ∀ i, Representation k G (V i)) (σ : Representation k G H)
  [∀ i, (ρ i).IsIrreducible] [σ.IsSemisimpleRepresentation]
  (hρ : ∀ i j, Nonempty ((ρ i).Equiv (ρ j)) → i = j)
  (hcover : ∀ U : Subrepresentation σ, U.toRepresentation.IsIrreducible →
    ∃ i, Nonempty ((ρ i).Equiv U.toRepresentation))

include hρ hcover

/-- **Endomorphism ring decomposition**: for semisimple `σ` supported by `{ρ i}`,
`IntertwiningMap σ σ ≃+* ∀ i, Module.End (EndDivRing (ρ i)) (IntertwiningMap (ρ i) σ)`. -/
noncomputable def isotypicalEndRingEquiv :
    IntertwiningMap σ σ ≃+* ∀ i, Module.End (EndDivRing (ρ i)) (IntertwiningMap (ρ i) σ) :=
  let E := isotypicalDecompEquiv ρ σ hρ hcover
  { toFun := fun T i ↦
      { toFun := fun u ↦ T.comp u, map_add' := fun _ _ ↦ by ext v; simp,
        map_smul' := fun _ _ ↦ by ext v; simp }
    invFun := fun F ↦ E.toIntertwiningMap.comp
      ((factorMapOnDirectSum ρ σ F).comp E.symm.toIntertwiningMap)
    left_inv := fun T ↦ IntertwiningMap.ext <| decomp_eq_of_tmul hρ hcover _ _ fun i v u ↦ by
      change E (factorMapOnDirectSum ρ σ _ (E.symm (u v))) = T (u v)
      rw [isotypicalDecompEquiv_symm_apply_apply, factorMapOnDirectSum_of_tmul]
      exact isotypicalDecompEquiv_of_tmul ρ σ hρ hcover i v _
    right_inv := fun F ↦ by
      ext i u v
      change E (factorMapOnDirectSum ρ σ F (E.symm (u v))) = (F i u) v
      rw [isotypicalDecompEquiv_symm_apply_apply, factorMapOnDirectSum_of_tmul]
      exact isotypicalDecompEquiv_of_tmul ρ σ hρ hcover i v (F i u)
    map_mul' := fun _ _ ↦ by ext i u v; rfl
    map_add' := fun _ _ ↦ by ext i u v; simp }

/-- Unfolding formula for `isotypicalEndRingEquiv`. -/
theorem isotypicalEndRingEquiv_def (T : IntertwiningMap σ σ) (i : ι)
    (u : IntertwiningMap (ρ i) σ) :
    isotypicalEndRingEquiv ρ σ hρ hcover T i u = T.comp u := (rfl)

@[simp] theorem isotypicalEndRingEquiv_apply (T : IntertwiningMap σ σ) (i : ι)
    (u : IntertwiningMap (ρ i) σ) :
    isotypicalEndRingEquiv ρ σ hρ hcover T i u = T.comp u := (rfl)

@[simp] theorem isotypicalEndRingEquiv_symm_apply_apply
    (F : ∀ i, Module.End (EndDivRing (ρ i)) (IntertwiningMap (ρ i) σ))
    (i : ι) (u : IntertwiningMap (ρ i) σ) (v : V i) :
    ((isotypicalEndRingEquiv ρ σ hρ hcover).symm F) (u v) = (F i u) v :=
  congrArg (fun G ↦ (G i u) v) ((isotypicalEndRingEquiv ρ σ hρ hcover).apply_symm_apply F)

end EndRingAPI

/-! ### Symplectic decomposition, induced skew-Hermitian forms, and unitary centralizers -/

section SymplecticCentralizer

variable {k G H : Type*} [Field k] [Group G] [AddCommGroup H] [Module k H]
  {ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

/-- **Orthogonality of distinct isotypical components**: when `ρ i` and `ρ j` are non-isomorphic
and `ρ j` carries a nondegenerate `G`-invariant form `s j`, `ω (u v) (u' v') = 0`. -/
theorem isotypical_orthogonal_of_ne {ρ : ∀ i, Representation k G (V i)}
    {σ : Representation k G H} [∀ i, (ρ i).IsIrreducible] [∀ i, FiniteDimensional k (V i)]
    (hρ : ∀ i j, Nonempty ((ρ i).Equiv (ρ j)) → i = j)
    {ω : BilinForm k H} (hω : TauCeti.Representation.IsInvariantForm σ ω)
    {j : ι} {sj : BilinForm k (V j)}
    (hsj_inv : TauCeti.Representation.IsInvariantForm (ρ j) sj) (hsj_nd : sj.Nondegenerate)
    {i : ι} (hij : i ≠ j) (u : IntertwiningMap (ρ i) σ) (u' : IntertwiningMap (ρ j) σ)
    (v : V i) (v' : V j) : ω (u v) (u' v') = 0 := by
  have hpair := (isInvariantPairing_self_iff.mpr hω).compl₁₂ u u'
  have hne : IsEmpty ((ρ i).Equiv (ρ j).dual) := ⟨fun e ↦
    hij (hρ i j ⟨e.trans (hsj_inv.equivDual hsj_nd).symm⟩)⟩
  simpa using LinearMap.congr_fun₂ (hpair.eq_zero_of_isEmpty_equiv_dual hne) v v'

private theorem endDivRing_eq_of_s_eq {ρ : Representation k G H} {s : BilinForm k H}
    (hs_nd : s.Nondegenerate) {d₁ d₂ : EndDivRing ρ}
    (h : ∀ v v' : H, s (v <• d₁) v' = s (v <• d₂) v') : d₁ = d₂ := by
  ext v; refine sub_eq_zero.mp <| hs_nd.1 _ fun v' ↦ ?_; rw [map_sub, LinearMap.sub_apply]
  simp only [IntertwiningMap.coe_toLinearMap, ← right_smul_endDivRing, h, sub_self]

section InducedForm

variable {ρ : ∀ i, Representation k G (V i)} {σ : Representation k G H}
  [∀ i, FiniteDimensional k (V i)] {ω : BilinForm k H}
  (hω_inv : TauCeti.Representation.IsInvariantForm σ ω)
  {s : ∀ i, BilinForm k (V i)} (hs_inv : ∀ i, TauCeti.Representation.IsInvariantForm (ρ i) (s i))
  (hs_nd : ∀ i, (s i).Nondegenerate) (i : ι)

include hω_inv hs_inv hs_nd

/-- The induced `EndDivRing (ρ i)`-valued skew-Hermitian form on `IntertwiningMap (ρ i) σ`,
characterized by `ω (u v) (u' v') = s i (v <• h u u') v'`. -/
@[expose] noncomputable def inducedSkewHermitianForm
    (u u' : IntertwiningMap (ρ i) σ) : EndDivRing (ρ i) :=
  let B := ω.compl₁₂ u.toLinearMap u'.toLinearMap
  let f := BilinForm.symmCompOfNondegenerate B (s i) (hs_nd i)
  EndDivRing.op
    { toLinearMap := f
      isIntertwining' := fun g ↦ LinearMap.ext fun v ↦ sub_eq_zero.mp <| (hs_nd i).1 _ fun w ↦ by
        have hf : ∀ x y : V i, s i (f x) y = ω (u x) (u' y) := fun x y ↦
          BilinForm.symmCompOfNondegenerate_left_apply B (hs_nd i) y x
        rw [map_sub, LinearMap.sub_apply]; simp only [LinearMap.comp_apply]
        have h1 : s i (f (ρ i g v)) w = ω (σ g (u v)) (σ g (u' (ρ i g⁻¹ w))) := by
          conv_lhs => rw [hf, u.isIntertwining, ← (ρ i).self_inv_apply g w, u'.isIntertwining]
        have h2 : s i (ρ i g (f v)) w = ω (u v) (u' (ρ i g⁻¹ w)) := by
          conv_lhs => rw [← (ρ i).self_inv_apply g w, (hs_inv i).apply, hf]
        rw [h1, h2, hω_inv.apply, sub_self] }

/-- Unfolding formula for `inducedSkewHermitianForm`. -/
theorem inducedSkewHermitianForm_def (u u' : IntertwiningMap (ρ i) σ) :
    (inducedSkewHermitianForm hω_inv hs_inv hs_nd i u u').unop.toLinearMap =
      BilinForm.symmCompOfNondegenerate (ω.compl₁₂ u.toLinearMap u'.toLinearMap)
        (s i) (hs_nd i) := (rfl)

theorem inducedSkewHermitianForm_spec
    (u u' : IntertwiningMap (ρ i) σ) (v v' : V i) :
    s i (v <• inducedSkewHermitianForm hω_inv hs_inv hs_nd i u u') v' = ω (u v) (u' v') := by
  rw [right_smul_endDivRing, ← IntertwiningMap.coe_toLinearMap, inducedSkewHermitianForm_def]
  exact BilinForm.symmCompOfNondegenerate_left_apply _ (hs_nd i) v' v

theorem inducedSkewHermitianForm_add_left (u₁ u₂ u' : IntertwiningMap (ρ i) σ) :
    inducedSkewHermitianForm hω_inv hs_inv hs_nd i (u₁ + u₂) u' =
      inducedSkewHermitianForm hω_inv hs_inv hs_nd i u₁ u' +
        inducedSkewHermitianForm hω_inv hs_inv hs_nd i u₂ u' :=
  endDivRing_eq_of_s_eq (hs_nd i) fun v v' ↦ by
    rw [inducedSkewHermitianForm_spec]
    change ω (u₁ v + u₂ v) (u' v') = s i ((inducedSkewHermitianForm hω_inv hs_inv hs_nd i u₁ u'
      ).unop v + (inducedSkewHermitianForm hω_inv hs_inv hs_nd i u₂ u').unop v) v'
    rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, ← right_smul_endDivRing,
      ← right_smul_endDivRing, inducedSkewHermitianForm_spec, inducedSkewHermitianForm_spec]

@[simp] theorem inducedSkewHermitianForm_smul_left (d : EndDivRing (ρ i))
    (u u' : IntertwiningMap (ρ i) σ) :
    inducedSkewHermitianForm hω_inv hs_inv hs_nd i (d • u) u' =
      d * inducedSkewHermitianForm hω_inv hs_inv hs_nd i u u' :=
  endDivRing_eq_of_s_eq (hs_nd i) fun v v' ↦ by
    have hmul : v <• (d * inducedSkewHermitianForm hω_inv hs_inv hs_nd i u u') =
        (v <• d) <• inducedSkewHermitianForm hω_inv hs_inv hs_nd i u u' := by
      simp only [right_smul_endDivRing]; rfl
    rw [inducedSkewHermitianForm_spec, smul_intertwiningMap_apply, hmul,
      inducedSkewHermitianForm_spec]

/-- **Skew-Hermitian property**: for alternating `ω` and symmetric `s i`,
`h i u u' = - star (h i u' u)`. -/
theorem inducedSkewHermitianForm_skew (hω_alt : ω.IsAlt) (hs_symm : ∀ i, (s i).IsSymm)
    (u u' : IntertwiningMap (ρ i) σ) :
    let _ := IsInvariantForm.starRing (hs_inv i) (hs_nd i) (hs_symm i).isRefl
    inducedSkewHermitianForm hω_inv hs_inv hs_nd i u u' =
      -star (inducedSkewHermitianForm hω_inv hs_inv hs_nd i u' u) := by
  let _ := IsInvariantForm.starRing (hs_inv i) (hs_nd i) (hs_symm i).isRefl
  refine endDivRing_eq_of_s_eq (hs_nd i) fun v v' ↦ ?_
  have hneg : v <• (-star (inducedSkewHermitianForm hω_inv hs_inv hs_nd i u' u)) =
      -(v <• star (inducedSkewHermitianForm hω_inv hs_inv hs_nd i u' u)) := by
    simp only [right_smul_endDivRing]; rfl
  rw [inducedSkewHermitianForm_spec, hneg, map_neg, LinearMap.neg_apply,
    ← hω_alt.neg_eq (u' v') (u v), ← inducedSkewHermitianForm_spec hω_inv hs_inv hs_nd i u' u v' v,
    IsInvariantForm.star_spec (hs_inv i) (hs_nd i) (hs_symm i).isRefl, (hs_symm i).eq v' _]

theorem inducedSkewHermitianForm_add_right (u u₁' u₂' : IntertwiningMap (ρ i) σ) :
    inducedSkewHermitianForm hω_inv hs_inv hs_nd i u (u₁' + u₂') =
      inducedSkewHermitianForm hω_inv hs_inv hs_nd i u u₁' +
        inducedSkewHermitianForm hω_inv hs_inv hs_nd i u u₂' :=
  endDivRing_eq_of_s_eq (hs_nd i) fun v v' ↦ by
    rw [inducedSkewHermitianForm_spec]
    change ω (u v) (u₁' v' + u₂' v') = s i ((inducedSkewHermitianForm hω_inv hs_inv hs_nd i u u₁'
      ).unop v + (inducedSkewHermitianForm hω_inv hs_inv hs_nd i u u₂').unop v) v'
    rw [map_add, map_add, LinearMap.add_apply, ← right_smul_endDivRing, ← right_smul_endDivRing,
      inducedSkewHermitianForm_spec, inducedSkewHermitianForm_spec]

@[simp] theorem inducedSkewHermitianForm_smul_right (hs_symm : ∀ i, (s i).IsSymm)
    (d : EndDivRing (ρ i)) (u u' : IntertwiningMap (ρ i) σ) :
    let _ := IsInvariantForm.starRing (hs_inv i) (hs_nd i) (hs_symm i).isRefl
    inducedSkewHermitianForm hω_inv hs_inv hs_nd i u (d • u') =
      inducedSkewHermitianForm hω_inv hs_inv hs_nd i u u' * star d := by
  let _ := IsInvariantForm.starRing (hs_inv i) (hs_nd i) (hs_symm i).isRefl
  refine endDivRing_eq_of_s_eq (hs_nd i) fun v v' ↦ ?_
  have hmul : v <• (inducedSkewHermitianForm hω_inv hs_inv hs_nd i u u' * star d) =
      (v <• inducedSkewHermitianForm hω_inv hs_inv hs_nd i u u') <• star d := by
    simp only [right_smul_endDivRing]; rfl
  rw [inducedSkewHermitianForm_spec, smul_intertwiningMap_apply,
    ← inducedSkewHermitianForm_spec hω_inv hs_inv hs_nd i u u' v (v' <• d), hmul,
    IsInvariantForm.star_spec (hs_inv i) (hs_nd i) (hs_symm i).isRefl (star d)
      (v <• inducedSkewHermitianForm hω_inv hs_inv hs_nd i u u') v', star_star]

end InducedForm

private theorem bilin_eq_of_tmul {ρ : ∀ i, Representation k G (V i)}
    {σ : Representation k G H} [∀ i, (ρ i).IsIrreducible] [σ.IsSemisimpleRepresentation]
    (hρ : ∀ i j, Nonempty ((ρ i).Equiv (ρ j)) → i = j)
    (hcover : ∀ U : Subrepresentation σ, U.toRepresentation.IsIrreducible →
      ∃ i, Nonempty ((ρ i).Equiv U.toRepresentation)) (B₁ B₂ : BilinForm k H)
    (h : ∀ i j (vi : V i) (vj : V j)
      (ui : IntertwiningMap (ρ i) σ) (uj : IntertwiningMap (ρ j) σ),
      B₁ (ui vi) (uj vj) = B₂ (ui vi) (uj vj)) : B₁ = B₂ := by
  ext x y
  have h₁ : ∀ j vj (uj : IntertwiningMap (ρ j) σ), B₁ x (uj vj) = B₂ x (uj vj) :=
    fun j vj uj ↦ LinearMap.congr_fun
      (decomp_eq_of_tmul hρ hcover (B₁.flip (uj vj)) (B₂.flip (uj vj))
        fun i vi ui ↦ h i j vi vj ui uj) x
  exact LinearMap.congr_fun
    (decomp_eq_of_tmul hρ hcover (B₁ x) (B₂ x) fun j vj uj ↦ h₁ j vj uj) y

/-- **Nondegeneracy of the induced skew-Hermitian form**: if `h i u u' = 0` for all `u'`, then
`u = 0` (and symmetrically on the right). -/
theorem inducedSkewHermitianForm_nondegenerate {ρ : ∀ i, Representation k G (V i)}
    {σ : Representation k G H} [∀ i, (ρ i).IsIrreducible] [∀ i, FiniteDimensional k (V i)]
    [σ.IsSemisimpleRepresentation] (hρ : ∀ i j, Nonempty ((ρ i).Equiv (ρ j)) → i = j)
    (hcover : ∀ U : Subrepresentation σ, U.toRepresentation.IsIrreducible →
      ∃ i, Nonempty ((ρ i).Equiv U.toRepresentation))
    {ω : BilinForm k H} (hω_inv : TauCeti.Representation.IsInvariantForm σ ω)
    (hω_nd : ω.Nondegenerate) {s : ∀ i, BilinForm k (V i)}
    (hs_inv : ∀ i, TauCeti.Representation.IsInvariantForm (ρ i) (s i))
    (hs_nd : ∀ i, (s i).Nondegenerate) (i : ι) :
    (∀ u : IntertwiningMap (ρ i) σ, (∀ u' : IntertwiningMap (ρ i) σ,
      inducedSkewHermitianForm hω_inv hs_inv hs_nd i u u' = 0) → u = 0) ∧
    (∀ u' : IntertwiningMap (ρ i) σ, (∀ u : IntertwiningMap (ρ i) σ,
      inducedSkewHermitianForm hω_inv hs_inv hs_nd i u u' = 0) → u' = 0) := by
  refine ⟨fun u hu ↦ ?_, fun u' hu' ↦ ?_⟩
  · ext v; refine hω_nd.1 (u v) fun w ↦ ?_
    exact LinearMap.congr_fun (decomp_eq_of_tmul hρ hcover (ω (u v)) 0 fun j v' u' ↦ by
      by_cases hij : i = j
      · subst hij; rw [← inducedSkewHermitianForm_spec hω_inv hs_inv hs_nd i u u' v v', hu u',
          right_smul_endDivRing, EndDivRing.unop_zero]; simp
      · exact isotypical_orthogonal_of_ne hρ hω_inv (hs_inv j) (hs_nd j) hij u u' v v') w
  · ext v'; refine hω_nd.2 (u' v') fun w ↦ ?_
    exact LinearMap.congr_fun (decomp_eq_of_tmul hρ hcover (ω.flip (u' v')) 0 fun j v u ↦ by
      change ω (u v) (u' v') = 0
      by_cases hij : j = i
      · subst hij; rw [← inducedSkewHermitianForm_spec hω_inv hs_inv hs_nd j u u' v v', hu' u,
          right_smul_endDivRing, EndDivRing.unop_zero]; simp
      · exact isotypical_orthogonal_of_ne hρ hω_inv (hs_inv i) (hs_nd i) hij u u' v v') w

/-- The `G`-centralizer subgroup of `Aut(H, ω)`, i.e. `Sp(H, ω)^G` when `ω` is alternating and
nondegenerate. -/
def equivariantIsometrySubgroup (σ : Representation k G H) (ω : BilinForm k H) :
    Subgroup (BilinForm.isometryGroup ω) where
  carrier := {φ | IsIntertwiningMap σ σ ((φ.1 : H ≃ₗ[k] H) : H →ₗ[k] H)}
  one_mem' := ⟨fun _ _ ↦ rfl⟩
  mul_mem' {φ ψ} hφ hψ := ⟨fun g x ↦ by
    change (φ.1 : H ≃ₗ[k] H) ((ψ.1 : H ≃ₗ[k] H) (σ g x)) =
      σ g ((φ.1 : H ≃ₗ[k] H) ((ψ.1 : H ≃ₗ[k] H) x))
    exact (congrArg (φ.1 : H ≃ₗ[k] H) (hψ.isIntertwining g x)).trans
      (hφ.isIntertwining g ((ψ.1 : H ≃ₗ[k] H) x))⟩
  inv_mem' {φ} hφ := ⟨fun g x ↦ by
    change (φ.1 : H ≃ₗ[k] H).symm (σ g x) = σ g ((φ.1 : H ≃ₗ[k] H).symm x)
    apply (φ.1 : H ≃ₗ[k] H).injective
    simpa using (hφ.isIntertwining g ((φ.1 : H ≃ₗ[k] H).symm x)).symm⟩

/-- Carrier set of `equivariantIsometrySubgroup`. -/
theorem equivariantIsometrySubgroup_def (σ : Representation k G H) (ω : BilinForm k H) :
    (equivariantIsometrySubgroup σ ω : Set (BilinForm.isometryGroup ω)) =
      {φ | IsIntertwiningMap σ σ ((φ.1 : H ≃ₗ[k] H) : H →ₗ[k] H)} := (rfl)

@[simp] theorem mem_equivariantIsometrySubgroup {σ : Representation k G H} {ω : BilinForm k H}
    {φ : BilinForm.isometryGroup ω} :
    φ ∈ equivariantIsometrySubgroup σ ω ↔
      ∀ g x, (φ.1 : H ≃ₗ[k] H) (σ g x) = σ g ((φ.1 : H ≃ₗ[k] H) x) :=
  ⟨fun h ↦ h.isIntertwining, fun h ↦ ⟨h⟩⟩

/-- The unitary (isometry) group of a `D`-valued pairing `h : M → M → D` on `M ≃ₗ[D] M`. -/
def pairingIsometryGroup {D M : Type*} [Semiring D] [AddCommMonoid M] [Module D M]
    (h : M → M → D) : Subgroup (M ≃ₗ[D] M) where
  carrier := {f | ∀ u u', h (f u) (f u') = h u u'}
  one_mem' _ _ := rfl; mul_mem' {f g} hf hg u u' := (hf _ _).trans (hg u u')
  inv_mem' {f} hf u u' := by simpa using (hf (f.symm u) (f.symm u')).symm

/-- Carrier set of `pairingIsometryGroup`. -/
theorem pairingIsometryGroup_def {D M : Type*} [Semiring D] [AddCommMonoid M] [Module D M]
    (h : M → M → D) :
    (pairingIsometryGroup h : Set (M ≃ₗ[D] M)) = {f | ∀ u u', h (f u) (f u') = h u u'} := (rfl)

@[simp] theorem mem_pairingIsometryGroup {D M : Type*} [Semiring D] [AddCommMonoid M] [Module D M]
    {h : M → M → D} {f : M ≃ₗ[D] M} :
    f ∈ pairingIsometryGroup h ↔ ∀ u u', h (f u) (f u') = h u u' := (Iff.rfl)

private noncomputable def isotypicalEquivOfIsometry {ρ : ∀ i, Representation k G (V i)}
    {σ : Representation k G H} {ω : BilinForm k H}
    (φ : equivariantIsometrySubgroup σ ω) (i : ι) :
    IntertwiningMap (ρ i) σ ≃ₗ[EndDivRing (ρ i)] IntertwiningMap (ρ i) σ where
  toFun u := (((φ.1 : H ≃ₗ[k] H) : H →ₗ[k] H).intertwiningMap_of_isIntertwiningMap σ σ
    (mem_equivariantIsometrySubgroup.mp φ.2)).comp u
  invFun u := ((((φ⁻¹.1 : H ≃ₗ[k] H)) : H →ₗ[k] H).intertwiningMap_of_isIntertwiningMap σ σ
    (mem_equivariantIsometrySubgroup.mp φ⁻¹.2)).comp u
  left_inv u := by ext v; exact (φ.1.1 : H ≃ₗ[k] H).symm_apply_apply (u v)
  right_inv u := by ext v; exact (φ.1.1 : H ≃ₗ[k] H).apply_symm_apply (u v)
  map_add' _ _ := by ext v; simp
  map_smul' _ _ := by ext v; simp [RingHom.id_apply]

section MulEquiv

variable [DecidableEq ι] {ρ : ∀ i, Representation k G (V i)} (σ : Representation k G H)
  [∀ i, (ρ i).IsIrreducible] [∀ i, FiniteDimensional k (V i)] [σ.IsSemisimpleRepresentation]
  (hρ : ∀ i j, Nonempty ((ρ i).Equiv (ρ j)) → i = j)
  (hcover : ∀ U : Subrepresentation σ, U.toRepresentation.IsIrreducible →
    ∃ i, Nonempty ((ρ i).Equiv U.toRepresentation))
  {ω : BilinForm k H} (hω_inv : TauCeti.Representation.IsInvariantForm σ ω)
  {s : ∀ i, BilinForm k (V i)} (hs_inv : ∀ i, TauCeti.Representation.IsInvariantForm (ρ i) (s i))
  (hs_nd : ∀ i, (s i).Nondegenerate)

private noncomputable def isotypicalIsometryFromFactors
    (F : ∀ i, pairingIsometryGroup (inducedSkewHermitianForm hω_inv hs_inv hs_nd i)) :
    equivariantIsometrySubgroup σ ω :=
  let Φ := isotypicalEndRingEquiv ρ σ hρ hcover
  let T := Φ.symm fun i ↦ (F i).1.toLinearMap
  let Tinv := Φ.symm fun i ↦ (F i).1.symm.toLinearMap
  have hleft : Tinv * T = 1 := by rw [← map_mul, ← map_one Φ.symm]; congr 1; ext i u v; simp
  have hright : T * Tinv = 1 := by rw [← map_mul, ← map_one Φ.symm]; congr 1; ext i u v; simp
  let e := LinearEquiv.ofLinearMap T.toLinearMap Tinv.toLinearMap
    (congrArg IntertwiningMap.toLinearMap hright) (congrArg IntertwiningMap.toLinearMap hleft)
  have hiso : e ∈ BilinForm.isometryGroup ω := BilinForm.mem_isometryGroup_iff.mpr fun x y ↦
    LinearMap.congr_fun₂ (bilin_eq_of_tmul hρ hcover (ω.compl₁₂ T.toLinearMap T.toLinearMap) ω
      fun i j vi vj ui uj ↦ by
        change ω (T (ui vi)) (T (uj vj)) = ω (ui vi) (uj vj)
        rw [isotypicalEndRingEquiv_symm_apply_apply, isotypicalEndRingEquiv_symm_apply_apply]
        by_cases hij : i = j
        · subst hij
          rw [← inducedSkewHermitianForm_spec hω_inv hs_inv hs_nd i,
            ← inducedSkewHermitianForm_spec hω_inv hs_inv hs_nd i]
          exact congrArg (fun d ↦ s i (vi <• d) vj) ((mem_pairingIsometryGroup.mp (F i).2) ui uj)
        · rw [isotypical_orthogonal_of_ne hρ hω_inv (hs_inv j) (hs_nd j) hij _ _ vi vj,
            isotypical_orthogonal_of_ne hρ hω_inv (hs_inv j) (hs_nd j) hij _ _ vi vj]) x y
  ⟨⟨e, hiso⟩, mem_equivariantIsometrySubgroup.mpr fun g x ↦
    IntertwiningMap.isIntertwining σ σ T g x⟩

/-- **Symplectic centralizer decomposition**: for a semisimple representation `σ` carrying a
`G`-invariant nondegenerate alternating form `ω`, supported by pairwise non-isomorphic simple
`{ρ i}` with nondegenerate symmetric `G`-invariant forms `s i`,
`Sp(H, ω)^G ≃* ∏ i, U(Hom_G(V i, H), h i)`. -/
noncomputable def equivariantIsometrySubgroupMulEquiv :
    equivariantIsometrySubgroup σ ω ≃*
      ∀ i, pairingIsometryGroup (inducedSkewHermitianForm hω_inv hs_inv hs_nd i) where
  toFun φ i := ⟨isotypicalEquivOfIsometry φ i, fun u u' ↦
    endDivRing_eq_of_s_eq (hs_nd i) fun v v' ↦ by
      rw [inducedSkewHermitianForm_spec, inducedSkewHermitianForm_spec]
      exact (BilinForm.mem_isometryGroup_iff.mp φ.1.2) (u v) (u' v')⟩
  invFun F := isotypicalIsometryFromFactors σ hρ hcover hω_inv hs_inv hs_nd F
  left_inv φ := by
    ext x
    exact LinearMap.congr_fun (decomp_eq_of_tmul hρ hcover _ _ fun i vi ui ↦ by
      change ((isotypicalEndRingEquiv ρ σ hρ hcover).symm _) (ui vi) =
        (φ.1.1 : H ≃ₗ[k] H) (ui vi)
      rw [isotypicalEndRingEquiv_symm_apply_apply]; rfl) x
  right_inv F := by
    ext i u v
    change ((isotypicalEndRingEquiv ρ σ hρ hcover)
      ((isotypicalEndRingEquiv ρ σ hρ hcover).symm _)) i u v = (F i).1 u v
    rw [RingEquiv.apply_symm_apply]; rfl
  map_mul' _ _ := by ext i u v; rfl

/-- Unfolding formula for `equivariantIsometrySubgroupMulEquiv` on the `i`-th factor. -/
theorem equivariantIsometrySubgroupMulEquiv_apply (φ : equivariantIsometrySubgroup σ ω)
    (i : ι) (u : IntertwiningMap (ρ i) σ) (v : V i) :
    ((equivariantIsometrySubgroupMulEquiv σ hρ hcover hω_inv hs_inv hs_nd φ i :
        IntertwiningMap (ρ i) σ ≃ₗ[EndDivRing (ρ i)] IntertwiningMap (ρ i) σ) u) v =
      (φ.1.1 : H ≃ₗ[k] H) (u v) := (rfl)

@[simp] theorem equivariantIsometrySubgroupMulEquiv_symm_apply
    (F : ∀ i, pairingIsometryGroup (inducedSkewHermitianForm hω_inv hs_inv hs_nd i))
    (i : ι) (u : IntertwiningMap (ρ i) σ) (v : V i) :
    (((equivariantIsometrySubgroupMulEquiv σ hρ hcover hω_inv hs_inv hs_nd).symm F).1.1 :
        H ≃ₗ[k] H) (u v) =
      ((F i : IntertwiningMap (ρ i) σ ≃ₗ[EndDivRing (ρ i)] IntertwiningMap (ρ i) σ) u) v :=
  congrArg (fun x : pairingIsometryGroup (inducedSkewHermitianForm hω_inv hs_inv hs_nd i) ↦
    (x.1 u) v) (congrFun ((equivariantIsometrySubgroupMulEquiv σ hρ hcover hω_inv hs_inv
      hs_nd).apply_symm_apply F) i)

end MulEquiv

end SymplecticCentralizer

/-! ### Nontrivial witnesses -/

section Witnesses

private def unitsIntSignRep : Representation ℚ ℤˣ ℚ where
  toFun u := (u : ℤ) • LinearMap.id; map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [mul_smul]

private def unitsIntTwoCompSimple : Bool → Representation ℚ ℤˣ ℚ
  | false => Representation.trivial ℚ ℤˣ ℚ | true => unitsIntSignRep

private lemma isIrreducible_unitsIntTwoCompSimple (b : Bool) :
    (unitsIntTwoCompSimple b).IsIrreducible := by
  cases b <;> exact isIrreducible_of_finrank_eq_one _ (Module.finrank_self ℚ)

private lemma unitsIntTwoCompSimple_noniso (i j : Bool)
    (h : Nonempty ((unitsIntTwoCompSimple i).Equiv (unitsIntTwoCompSimple j))) : i = j := by
  obtain ⟨e⟩ := h
  have neg1 (e' : (unitsIntTwoCompSimple false).Equiv (unitsIntTwoCompSimple true)) : False := by
    have he1 : (e'.toLinearEquiv 1 : ℚ) = -(e'.toLinearEquiv 1 : ℚ) := by
      simpa [unitsIntTwoCompSimple, unitsIntSignRep] using
        LinearMap.congr_fun (e'.isIntertwining' (-1 : ℤˣ)) 1
    exact (e'.toLinearEquiv.map_ne_zero_iff.mpr one_ne_zero) (CharZero.eq_neg_self_iff.mp he1)
  cases i <;> cases j <;> first | rfl | exact (neg1 e).elim | exact (neg1 e.symm).elim

private lemma isInvariantForm_ratMulForm_twoComp (b : Bool) :
    TauCeti.Representation.IsInvariantForm (unitsIntTwoCompSimple b) (LinearMap.mul ℚ ℚ) := by
  cases b
  · exact TauCeti.Representation.isInvariantForm_trivial _
  · rw [TauCeti.Representation.isInvariantForm_iff]; intro u x y
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      simp [unitsIntTwoCompSimple, unitsIntSignRep]

private noncomputable def unitsIntFourRep : Representation ℚ ℤˣ ((ℚ × ℚ) × (ℚ × ℚ)) :=
  (Representation.trivial ℚ ℤˣ (ℚ × ℚ)).prod (unitsIntSignRep.prod unitsIntSignRep)

private noncomputable def spanEquivOfAtom {U : Subrepresentation unitsIntFourRep}
    (hU : IsAtom U) {w : (ℚ × ℚ) × (ℚ × ℚ)} (hw : w ∈ U.toSubmodule) (hw0 : w ≠ 0)
    (b : Bool) (hact : ∀ u : ℤˣ, unitsIntFourRep u w = unitsIntTwoCompSimple b u (1 : ℚ) • w) :
    (unitsIntTwoCompSimple b).Equiv U.toRepresentation :=
  let S : Subrepresentation unitsIntFourRep :=
    { toSubmodule := Submodule.span ℚ {w}
      apply_mem_toSubmodule := fun u y hy ↦ by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
        exact Submodule.mem_span_singleton.mpr ⟨c * unitsIntTwoCompSimple b u 1, by
          rw [map_smul, hact u, smul_smul, mul_comm]⟩ }
  have hSne : S ≠ ⊥ := fun hbot ↦ hw0 <| by
    simpa using (congrArg Subrepresentation.toSubmodule hbot ▸
      Submodule.mem_span_singleton_self w : w ∈ (⊥ : Subrepresentation unitsIntFourRep).toSubmodule)
  Representation.Equiv.mk
    ((LinearEquiv.toSpanNonzeroSingleton ℚ _ w hw0).trans
      (LinearEquiv.ofEq _ _ (congrArg Subrepresentation.toSubmodule
        ((hU.le_iff_eq hSne).mp (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw))))))
    fun u ↦ LinearMap.ext fun c ↦ Subtype.ext <| by
      have hsc : unitsIntTwoCompSimple b u c = c * unitsIntTwoCompSimple b u 1 := by
        simpa [smul_eq_mul, mul_comm] using map_smul (unitsIntTwoCompSimple b u) c (1 : ℚ)
      change (unitsIntTwoCompSimple b u c) • w = unitsIntFourRep u (c • w)
      rw [map_smul, hact u, smul_smul, hsc, mul_comm]

/-- Positive two-component witness: on `(ℚ × ℚ) × (ℚ × ℚ)` carrying `1⊕1 ⊕ sgn⊕sgn` under `ℤˣ`,
`StarRing` anti-involution, nontriviality & skew-symmetry of `inducedSkewHermitianForm`, and
`Sp(H, ω)^G ≃* ∏ b, U(Hom_G(V b, H), h b)` all hold nontrivially. -/
theorem exists_nontrivial_two_component_symplectic_decomposition :
    ∃ (ρ : Bool → Representation ℚ ℤˣ ℚ)
      (σ : Representation ℚ ℤˣ ((ℚ × ℚ) × (ℚ × ℚ)))
      (s : Bool → BilinForm ℚ ℚ) (ω : BilinForm ℚ ((ℚ × ℚ) × (ℚ × ℚ)))
      (hs_inv : ∀ b, TauCeti.Representation.IsInvariantForm (ρ b) (s b))
      (hs_nd : ∀ b, (s b).Nondegenerate) (hs_symm : ∀ b, (s b).IsSymm)
      (hω_inv : TauCeti.Representation.IsInvariantForm σ ω)
      (u₀ u₁ : IntertwiningMap (ρ true) σ),
      let _ := IsInvariantForm.starRing (hs_inv true) (hs_nd true) (hs_symm true).isRefl
      (∀ b, (ρ b).IsIrreducible) ∧ σ.IsSemisimpleRepresentation ∧
      ω.Nondegenerate ∧ ω.IsAlt ∧
      inducedSkewHermitianForm hω_inv hs_inv hs_nd true u₀ u₁ ≠ 0 ∧
      inducedSkewHermitianForm hω_inv hs_inv hs_nd true u₁ u₀ =
        -star (inducedSkewHermitianForm hω_inv hs_inv hs_nd true u₀ u₁) ∧
      Nonempty (equivariantIsometrySubgroup σ ω ≃*
        ∀ b : Bool, pairingIsometryGroup (inducedSkewHermitianForm hω_inv hs_inv hs_nd b)) ∧
      Nontrivial (equivariantIsometrySubgroup σ ω) := by
  let _ := isIrreducible_unitsIntTwoCompSimple
  let s : Bool → BilinForm ℚ ℚ := fun _ ↦ LinearMap.mul ℚ ℚ
  have hs_nd : ∀ b : Bool, (s b).Nondegenerate := fun _ ↦
    ⟨fun x hx ↦ by simpa [s] using hx 1, fun y hy ↦ by simpa [s] using hy 1⟩
  have hs_symm : ∀ b : Bool, (s b).IsSymm := fun _ ↦ ⟨fun x y ↦ mul_comm x y⟩
  let _ := IsInvariantForm.starRing (isInvariantForm_ratMulForm_twoComp true) (hs_nd true)
    (hs_symm true).isRefl
  let sp : BilinForm ℚ (ℚ × ℚ) := LinearMap.mk₂ ℚ (fun p q ↦ p.1 * q.2 - p.2 * q.1)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
  let ω : BilinForm ℚ ((ℚ × ℚ) × (ℚ × ℚ)) := BilinForm.prod sp sp
  have hsp_nd : sp.Nondegenerate :=
    ⟨fun p hp ↦ Prod.ext (by simpa [sp] using hp (0, 1)) (by simpa [sp] using hp (1, 0)),
     fun q hq ↦ Prod.ext (by simpa [sp] using hq (0, 1)) (by simpa [sp] using hq (1, 0))⟩
  have hω_inv : TauCeti.Representation.IsInvariantForm unitsIntFourRep ω := by
    rw [TauCeti.Representation.isInvariantForm_iff]; intro u x y
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      simp [ω, sp, unitsIntFourRep, unitsIntSignRep]
  have hω_nd : ω.Nondegenerate :=
    ⟨fun p hp ↦ Prod.ext (hsp_nd.1 p.1 fun y ↦ by simpa [ω] using hp (y, 0))
        (hsp_nd.1 p.2 fun y ↦ by simpa [ω] using hp (0, y)),
     fun q hq ↦ Prod.ext (hsp_nd.2 q.1 fun x ↦ by simpa [ω] using hq (x, 0))
        (hsp_nd.2 q.2 fun x ↦ by simpa [ω] using hq (0, x))⟩
  have hω_alt : ω.IsAlt := fun p ↦ by simp [ω, sp]; ring
  have hcover : ∀ U : Subrepresentation unitsIntFourRep, U.toRepresentation.IsIrreducible →
      ∃ b : Bool, Nonempty ((unitsIntTwoCompSimple b).Equiv U.toRepresentation) := by
    intro U hU
    obtain ⟨w, hwU, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (Submodule.nontrivial_iff_ne_bot.mp (IsIrreducible.nontrivial hU))
    have hwp : (w.1, (0, 0)) ∈ U.toSubmodule :=
      (U.toSubmodule.smul_mem_iff (by norm_num : (2 : ℚ) ≠ 0)).mp
        ((by ext <;> simp [unitsIntFourRep, unitsIntSignRep] <;> ring :
          w + unitsIntFourRep (-1 : ℤˣ) w = (2 : ℚ) • (w.1, (0, 0))) ▸
          U.toSubmodule.add_mem hwU (U.apply_mem_toSubmodule (-1 : ℤˣ) hwU))
    have hwm : ((0, 0), w.2) ∈ U.toSubmodule :=
      (U.toSubmodule.smul_mem_iff (by norm_num : (2 : ℚ) ≠ 0)).mp
        ((by ext <;> simp [unitsIntFourRep, unitsIntSignRep] <;> ring :
          w - unitsIntFourRep (-1 : ℤˣ) w = (2 : ℚ) • ((0, 0), w.2)) ▸
          U.toSubmodule.sub_mem hwU (U.apply_mem_toSubmodule (-1 : ℤˣ) hwU))
    have hU_atom : IsAtom U := by
      rw [← Subrepresentation.isSimpleModule_asSubmodule_iff]
      exact (irreducible_iff_isSimpleModule_asModule U.toRepresentation).mp hU |>.congr
        U.asModuleEquivAsSubmodule.symm
    by_cases hp0 : (w.1, ((0, 0) : ℚ × ℚ)) ≠ 0
    · exact ⟨false, ⟨spanEquivOfAtom hU_atom hwp hp0 false fun u ↦ by
        ext <;> simp [unitsIntFourRep, unitsIntTwoCompSimple]⟩⟩
    · exact ⟨true, ⟨spanEquivOfAtom hU_atom hwm (fun hm ↦ hw0 (by
        have hp' : (w.1, ((0, 0) : ℚ × ℚ)) = 0 := not_not.mp hp0; ext <;> simp_all)) true fun u ↦ by
        rcases Int.units_eq_one_or u with rfl | rfl <;>
          ext <;> simp [unitsIntFourRep, unitsIntTwoCompSimple, unitsIntSignRep]⟩⟩
  let u₀ : IntertwiningMap (unitsIntTwoCompSimple true) unitsIntFourRep :=
    { toLinearMap := (LinearMap.inr ℚ (ℚ × ℚ) (ℚ × ℚ)).comp (LinearMap.inl ℚ ℚ ℚ)
      isIntertwining' := fun _ ↦ by ext <;> simp [unitsIntFourRep, unitsIntTwoCompSimple] }
  let u₁ : IntertwiningMap (unitsIntTwoCompSimple true) unitsIntFourRep :=
    { toLinearMap := (LinearMap.inr ℚ (ℚ × ℚ) (ℚ × ℚ)).comp (LinearMap.inr ℚ ℚ ℚ)
      isIntertwining' := fun _ ↦ by ext <;> simp [unitsIntFourRep, unitsIntTwoCompSimple] }
  refine ⟨unitsIntTwoCompSimple, unitsIntFourRep, s, ω,
    isInvariantForm_ratMulForm_twoComp, hs_nd, hs_symm, hω_inv, u₀, u₁,
    isIrreducible_unitsIntTwoCompSimple, inferInstance, hω_nd, hω_alt, ?_,
    inducedSkewHermitianForm_skew hω_inv isInvariantForm_ratMulForm_twoComp hs_nd true
      hω_alt hs_symm u₁ u₀,
    ⟨equivariantIsometrySubgroupMulEquiv unitsIntFourRep unitsIntTwoCompSimple_noniso
      hcover hω_inv isInvariantForm_ratMulForm_twoComp hs_nd⟩, ?_⟩
  · intro h0
    have h1 := inducedSkewHermitianForm_spec hω_inv isInvariantForm_ratMulForm_twoComp
      hs_nd true u₀ u₁ 1 1
    rw [h0, right_smul_endDivRing, EndDivRing.unop_zero] at h1; simp [ω, sp, u₀, u₁] at h1
  · let negMap : ((ℚ × ℚ) × (ℚ × ℚ)) ≃ₗ[ℚ] ((ℚ × ℚ) × (ℚ × ℚ)) :=
      { toFun := (-·), invFun := (-·), left_inv := neg_neg, right_inv := neg_neg,
        map_add' := neg_add, map_smul' := fun c x ↦ (smul_neg c x).symm }
    refine ⟨⟨⟨⟨negMap, BilinForm.mem_isometryGroup_iff.mpr fun _ _ ↦ by simp [negMap]⟩,
      mem_equivariantIsometrySubgroup.mpr fun _ _ ↦ by simp [negMap]⟩, 1, fun h1 ↦ ?_⟩⟩
    have hpt := congrArg (fun φ : equivariantIsometrySubgroup unitsIntFourRep ω ↦
      (φ.1.1 : _ ≃ₗ[ℚ] _) ((1, 0), (0, 0))) h1
    norm_num [negMap] at hpt

/-- Negative witness: on `ℚ × ℚ` under `ℤˣ` acting by `1 ⊕ sgn`, the two non-isomorphic
self-dual simple summands force every `G`-invariant alternating form `ω` to vanish identically. -/
theorem exists_nontrivial_non_selfDual_alternating_zero :
    ∃ (ρ : Representation ℚ ℤˣ (ℚ × ℚ)),
      Function.Injective ρ ∧
      ∀ ω : BilinForm ℚ (ℚ × ℚ),
        TauCeti.Representation.IsInvariantForm ρ ω → ω.IsAlt → ω = 0 := by
  let ρ : Representation ℚ ℤˣ (ℚ × ℚ) := (Representation.trivial ℚ ℤˣ ℚ).prod unitsIntSignRep
  refine ⟨ρ, fun u₁ u₂ hu ↦ ?_, fun ω hω halt ↦ ?_⟩
  · rcases Int.units_eq_one_or u₁ with rfl | rfl <;> rcases Int.units_eq_one_or u₂ with rfl | rfl
    · rfl
    · have h0 := LinearMap.congr_fun hu (0, 1); norm_num [ρ, unitsIntSignRep] at h0
    · have h0 := LinearMap.congr_fun hu (0, 1); norm_num [ρ, unitsIntSignRep] at h0
    · rfl
  · let u₀ : IntertwiningMap (Representation.trivial ℚ ℤˣ ℚ) ρ :=
      { toLinearMap := LinearMap.inl ℚ ℚ ℚ, isIntertwining' := fun u ↦ by ext <;> simp [ρ] }
    let u₁ : IntertwiningMap unitsIntSignRep ρ :=
      { toLinearMap := LinearMap.inr ℚ ℚ ℚ
        isIntertwining' := fun u ↦ by ext <;> simp [ρ, unitsIntSignRep] }
    let _ := isIrreducible_unitsIntTwoCompSimple
    have h01 : ω (1, 0) (0, 1) = 0 :=
      isotypical_orthogonal_of_ne (ρ := unitsIntTwoCompSimple) (σ := ρ)
        unitsIntTwoCompSimple_noniso hω (isInvariantForm_ratMulForm_twoComp true)
        ⟨fun x hx ↦ by simpa using hx 1, fun y hy ↦ by simpa using hy 1⟩
        (by decide : false ≠ true) u₀ u₁ 1 1
    have h10 : ω (0, 1) (1, 0) = 0 := by rw [← halt.neg_eq, h01, neg_zero]
    apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
    rw [(by ext <;> simp : x = x.1 • (1, 0) + x.2 • (0, 1)),
      (by ext <;> simp : y = y.1 • (1, 0) + y.2 • (0, 1))]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      halt.self_eq_zero, h01, h10, mul_zero, add_zero, LinearMap.zero_apply]

end Witnesses

end PaperLib.Representation
