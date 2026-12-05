module

public import PaperLib.AlgebraicTopology.PoincareDuality.ProjectiveHomotopy
public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.RingTheory.Finiteness.Projective
public import TauCeti.Algebra.MonoidAlgebra.Augmentation
public import TauCeti.Algebra.MonoidAlgebra.CharacterTwist

import TauCeti.Algebra.Module.Projective.Schanuel

/-!
# Conjugate Duals, Twisted Augmentation Ideals, and Transpose Cokernels

Coalgebraic and cochain-level duality over group rings $R[G]$ with an orientation character
$w : G \to R^\times$, providing the module-theoretic backbone for equivariant Poincaré duality and
Turaev's fundamental-class invariant:

1. **$w$-twisted anti-involution, augmentation ideals, conjugate duals $M^\dagger$, and
   reflexivity**: the $R$-linear anti-involution $\bar{x}$ (`MonoidAlgebra.twistedInvolution`),
   twisted and untwisted augmentation ideals $I_w(G)$ and $I_R(G)$, left $R[G]$-modules $M^\dagger$
   (`MonoidAlgebra.ConjugateDual`), contravariant transpose (`MonoidAlgebra.conjugateTranspose`),
   preservation of finite generation and projectivity, projective separation, and bidual reflexivity
   (`MonoidAlgebra.conjugateBidualEquiv`).
2. **Auslander–Bridger transpose cokernels $D_w(d)$ and dual cochain quotients $F^{q+1}(C_*)$**:
   presentation invariance of $D_w(d) = P_1^\dagger / \mathrm{im}(d^\dagger)$ and contravariant
   functoriality, biproduct splitting, and chain-homotopy invariance of $F^{q+1}(C_*)$ on
   `ChainComplex (ModuleCat (MonoidAlgebra R G)) ℕ`, together with `[Nontrivial]` witnesses over
   $\mathbb{Z}[C_2]$.

## Main declarations

* `MonoidAlgebra.twistedInvolution`, `MonoidAlgebra.twistedAugmentation`,
  `MonoidAlgebra.twistedAugIdeal`, `MonoidAlgebra.untwistedAugIdeal`
* `MonoidAlgebra.ConjugateDual`, `MonoidAlgebra.conjugateTranspose`,
  `MonoidAlgebra.conjugateBidualEquiv`
* `MonoidAlgebra.twistedTransposeCokernel`, `MonoidAlgebra.dualCochainQuotient`,
  `MonoidAlgebra.dualCochainCoboundary`, `MonoidAlgebra.dualCochainQuotientMap`,
  `MonoidAlgebra.dualCochainQuotientBiprodEquiv`
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TauCeti

/-! ### 2. $w$-twisted anti-involution, augmentation ideals, conjugate duals, and reflexivity -/

noncomputable section ConjugateDualTheory

namespace MonoidAlgebra

section InvolutionAndAugmentation

variable {R G : Type*} [CommRing R] [Group G]

/-- Auxiliary multiplicative homomorphism `g ↦ op (single g⁻¹ (w g))`. -/
def twistedInvolutionMonoidHom (w : G →* Rˣ) : G →* (MonoidAlgebra R G)ᵐᵒᵖ where
  toFun g := MulOpposite.op (single g⁻¹ (w g : R))
  map_one' := by rw [inv_one, map_one, Units.val_one, ← one_def, MulOpposite.op_one]
  map_mul' g h := by
    rw [mul_inv_rev, map_mul, Units.val_mul, mul_comm (w g : R), ← single_mul_single,
      MulOpposite.op_mul]

/-- The $w$-twisted $R$-linear anti-involution $\bar{\cdot}$ on `MonoidAlgebra R G` sending
`single g r ↦ single g⁻¹ (w g * r)`. -/
def twistedInvolution (w : G →* Rˣ) : MonoidAlgebra R G ≃ₗ[R] MonoidAlgebra R G :=
  LinearEquiv.ofInvolutive
    ((MulOpposite.opLinearEquiv R).symm.toLinearMap.comp
      (lift R (MonoidAlgebra R G)ᵐᵒᵖ G (twistedInvolutionMonoidHom w)).toLinearMap)
    (by
      intro x
      have hsingle (g : G) (r : R) :
          MulOpposite.unop (lift R (MonoidAlgebra R G)ᵐᵒᵖ G (twistedInvolutionMonoidHom w)
            (single g r)) = single g⁻¹ ((w g : R) * r) := by
        rw [lift_single]
        change MulOpposite.unop (r • MulOpposite.op (single g⁻¹ (w g : R))) = _
        rw [← MulOpposite.op_smul, MulOpposite.unop_op, smul_single, smul_eq_mul, mul_comm]
      induction x using induction_linear with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | single g r =>
        change MulOpposite.unop (lift R (MonoidAlgebra R G)ᵐᵒᵖ G (twistedInvolutionMonoidHom w)
          (MulOpposite.unop (lift R (MonoidAlgebra R G)ᵐᵒᵖ G (twistedInvolutionMonoidHom w)
            (single g r)))) = single g r
        rw [hsingle, hsingle, inv_inv, ← mul_assoc, ← Units.val_mul, ← map_mul, inv_mul_cancel,
          map_one, Units.val_one, one_mul])

/-- Definitional unfolding of `MonoidAlgebra.twistedInvolution`. -/
theorem twistedInvolution_def (w : G →* Rˣ) (x : MonoidAlgebra R G) :
    twistedInvolution w x = MulOpposite.unop
      (lift R (MonoidAlgebra R G)ᵐᵒᵖ G (twistedInvolutionMonoidHom w) x) := rfl

/-- Evaluation of `MonoidAlgebra.twistedInvolution` on a basis monomial `single g r`. -/
@[simp, grind =]
theorem twistedInvolution_single (w : G →* Rˣ) (g : G) (r : R) :
    twistedInvolution w (single g r) = single g⁻¹ ((w g : R) * r) := by
  rw [twistedInvolution_def, lift_single]
  change MulOpposite.unop (r • MulOpposite.op (single g⁻¹ (w g : R))) = _
  rw [← MulOpposite.op_smul, MulOpposite.unop_op, smul_single, smul_eq_mul, mul_comm]

/-- `MonoidAlgebra.twistedInvolution` fixes the multiplicative unit `1`. -/
@[simp, grind =]
theorem twistedInvolution_one (w : G →* Rˣ) : twistedInvolution w 1 = 1 :=
  congrArg MulOpposite.unop
    (map_one (lift R (MonoidAlgebra R G)ᵐᵒᵖ G (twistedInvolutionMonoidHom w)))

/-- Anti-multiplicativity $\overline{x y} = \bar{y} \bar{x}$ of
`MonoidAlgebra.twistedInvolution`. -/
@[simp, grind =]
theorem twistedInvolution_mul (w : G →* Rˣ) (x y : MonoidAlgebra R G) :
    twistedInvolution w (x * y) = twistedInvolution w y * twistedInvolution w x :=
  congrArg MulOpposite.unop (map_mul (lift R (MonoidAlgebra R G)ᵐᵒᵖ G _) x y)

/-- Involutivity $\overline{\bar{x}} = x$ of `MonoidAlgebra.twistedInvolution`. -/
@[simp, grind =]
theorem twistedInvolution_twistedInvolution (w : G →* Rˣ) (x : MonoidAlgebra R G) :
    twistedInvolution w (twistedInvolution w x) = x :=
  (twistedInvolution w).symm_apply_apply x

/-- `MonoidAlgebra.twistedInvolution` is its own inverse linear equivalence. -/
@[simp] theorem twistedInvolution_symm (w : G →* Rˣ) :
    (twistedInvolution w).symm = twistedInvolution w := rfl

/-- The $w$-twisted augmentation `MonoidAlgebra R G →+* R` sending `single g r ↦ w g * r`. -/
def twistedAugmentation (w : G →* Rˣ) : MonoidAlgebra R G →+* R :=
  (MonoidAlgebra.augmentation R G).comp (charTwist w).toRingHom

/-- Definitional unfolding of `MonoidAlgebra.twistedAugmentation`. -/
theorem twistedAugmentation_def (w : G →* Rˣ) :
    twistedAugmentation w =
      (MonoidAlgebra.augmentation R G).comp (charTwist w).toRingHom := rfl

/-- Evaluation of `MonoidAlgebra.twistedAugmentation` on a basis monomial `single g r`. -/
@[simp, grind =]
theorem twistedAugmentation_single (w : G →* Rˣ) (g : G) (r : R) :
    twistedAugmentation w (single g r) = (w g : R) * r := by simp [twistedAugmentation_def]

/-- Untwisted augmentation after `twistedInvolution w` equals `twistedAugmentation w`. -/
@[simp, grind =]
theorem augmentation_twistedInvolution (w : G →* Rˣ) (x : MonoidAlgebra R G) :
    MonoidAlgebra.augmentation R G (twistedInvolution w x) = twistedAugmentation w x := by
  induction x using induction_linear <;> simp_all

/-- `twistedAugmentation w` after `twistedInvolution w` equals the untwisted augmentation. -/
@[simp, grind =]
theorem twistedAugmentation_twistedInvolution (w : G →* Rˣ) (x : MonoidAlgebra R G) :
    twistedAugmentation w (twistedInvolution w x) = MonoidAlgebra.augmentation R G x := by
  rw [← augmentation_twistedInvolution, twistedInvolution_twistedInvolution]

/-- The $w$-twisted augmentation ideal $I_w(G) = \ker(\varepsilon_w)$. -/
def twistedAugIdeal (w : G →* Rˣ) : Ideal (MonoidAlgebra R G) := RingHom.ker (twistedAugmentation w)

/-- Definitional unfolding of `MonoidAlgebra.twistedAugIdeal`. -/
theorem twistedAugIdeal_def (w : G →* Rˣ) :
    twistedAugIdeal w = RingHom.ker (twistedAugmentation w) := rfl

/-- Membership characterization for `MonoidAlgebra.twistedAugIdeal`. -/
@[simp, grind =] theorem mem_twistedAugIdeal_iff (w : G →* Rˣ) (x : MonoidAlgebra R G) :
    x ∈ twistedAugIdeal w ↔ twistedAugmentation w x = 0 := RingHom.mem_ker

/-- The untwisted augmentation ideal $I_R(G) = \ker(\varepsilon)$. -/
def untwistedAugIdeal (R' G' : Type*) [Ring R'] [Monoid G'] : Ideal (MonoidAlgebra R' G') :=
  RingHom.ker (MonoidAlgebra.augmentation R' G')

/-- Definitional unfolding of `MonoidAlgebra.untwistedAugIdeal`. -/
theorem untwistedAugIdeal_def (R' G' : Type*) [Ring R'] [Monoid G'] :
    untwistedAugIdeal R' G' = RingHom.ker (MonoidAlgebra.augmentation R' G') := rfl

/-- Membership characterization for `MonoidAlgebra.untwistedAugIdeal`. -/
@[simp, grind =] theorem mem_untwistedAugIdeal_iff {R' G' : Type*} [Ring R'] [Monoid G']
    (x : MonoidAlgebra R' G') :
    x ∈ untwistedAugIdeal R' G' ↔ MonoidAlgebra.augmentation R' G' x = 0 := RingHom.mem_ker

/-- `x ∈ I_w(G)` if and only if `twistedInvolution w x ∈ I_R(G)`. -/
theorem mem_twistedAugIdeal_iff_twistedInvolution_mem (w : G →* Rˣ) (x : MonoidAlgebra R G) :
    x ∈ twistedAugIdeal w ↔ twistedInvolution w x ∈ untwistedAugIdeal R G := by
  rw [mem_twistedAugIdeal_iff, mem_untwistedAugIdeal_iff, augmentation_twistedInvolution]

/-- `twistedInvolution w x` lies in `untwistedAugIdeal R G` iff `x ∈ twistedAugIdeal w`. -/
@[grind =] theorem twistedInvolution_mem_untwistedAugIdeal_iff (w : G →* Rˣ)
    (x : MonoidAlgebra R G) :
    twistedInvolution w x ∈ untwistedAugIdeal R G ↔ x ∈ twistedAugIdeal w :=
  (mem_twistedAugIdeal_iff_twistedInvolution_mem w x).symm

/-- `twistedInvolution w x` lies in `twistedAugIdeal w` iff `x ∈ untwistedAugIdeal R G`. -/
@[grind =] theorem twistedInvolution_mem_twistedAugIdeal_iff (w : G →* Rˣ)
    (x : MonoidAlgebra R G) :
    twistedInvolution w x ∈ twistedAugIdeal w ↔ x ∈ untwistedAugIdeal R G := by
  rw [mem_twistedAugIdeal_iff_twistedInvolution_mem, twistedInvolution_twistedInvolution]

end InvolutionAndAugmentation

section ConjugateDualModule

variable {R G : Type*} [CommRing R] [Group G]

/-- The $w$-twisted conjugate dual $M^\dagger = \overline{\mathrm{Hom}_{R[G]}(M, R[G])}$ of a left
`MonoidAlgebra R G`-module `M`, carrying the left action
`(u • α) m = α m * twistedInvolution w u`. -/
structure ConjugateDual (w : G →* Rˣ) (M : Type*)
    [AddCommGroup M] [Module (MonoidAlgebra R G) M] where
  /-- Underlying left `R[G]`-linear functional `M →ₗ[R[G]] R[G]`. -/
  toLinearMap : M →ₗ[MonoidAlgebra R G] MonoidAlgebra R G

namespace ConjugateDual

variable {w : G →* Rˣ} {M : Type*} [AddCommGroup M] [Module (MonoidAlgebra R G) M]

/-- Coercion of `ConjugateDual w M` to functions `M → MonoidAlgebra R G`. -/
instance : FunLike (ConjugateDual w M) M (MonoidAlgebra R G) where
  coe α := α.toLinearMap
  coe_injective | ⟨_⟩, ⟨_⟩, h => congrArg mk (LinearMap.ext (congrFun h))

/-- Extensionality for `ConjugateDual w M`: two conjugate-dual functionals agree iff they agree
pointwise. -/
@[ext] theorem ext {α β : ConjugateDual w M} (h : ∀ m, α m = β m) : α = β := DFunLike.ext α β h

/-- Evaluation of `⟨f⟩ : ConjugateDual w M` on an element `m : M`. -/
@[simp, grind =] theorem mk_apply (f : M →ₗ[MonoidAlgebra R G] MonoidAlgebra R G) (m : M) :
    (⟨f⟩ : ConjugateDual w M) m = f m := rfl

/-- Evaluating `α.toLinearMap` agrees with function coercion on `ConjugateDual w M`. -/
@[simp, grind =] theorem toLinearMap_apply (α : ConjugateDual w M) (m : M) :
    α.toLinearMap m = α m := rfl

/-- Zero functional on `ConjugateDual w M`. -/
instance : Zero (ConjugateDual w M) := ⟨⟨0⟩⟩

/-- Pointwise addition on `ConjugateDual w M`. -/
instance : Add (ConjugateDual w M) := ⟨fun α β ↦ ⟨α.toLinearMap + β.toLinearMap⟩⟩

/-- Pointwise negation on `ConjugateDual w M`. -/
instance : Neg (ConjugateDual w M) := ⟨fun α ↦ ⟨-α.toLinearMap⟩⟩

/-- Pointwise subtraction on `ConjugateDual w M`. -/
instance : Sub (ConjugateDual w M) := ⟨fun α β ↦ ⟨α.toLinearMap - β.toLinearMap⟩⟩

/-- Natural-number scalar multiplication on `ConjugateDual w M`. -/
instance : SMul ℕ (ConjugateDual w M) := ⟨fun n α ↦ ⟨n • α.toLinearMap⟩⟩

/-- Integer scalar multiplication on `ConjugateDual w M`. -/
instance : SMul ℤ (ConjugateDual w M) := ⟨fun n α ↦ ⟨n • α.toLinearMap⟩⟩

/-- Additive commutative group structure on `ConjugateDual w M` inherited from `toLinearMap`. -/
instance : AddCommGroup (ConjugateDual w M) :=
  Function.Injective.addCommGroup toLinearMap (fun ⟨_⟩ ⟨_⟩ h ↦ congrArg mk h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Evaluation of the zero functional in `ConjugateDual w M`. -/
@[simp, grind =] theorem zero_apply (m : M) : (0 : ConjugateDual w M) m = 0 := rfl

/-- Pointwise evaluation of a sum in `ConjugateDual w M`. -/
@[simp, grind =] theorem add_apply (α β : ConjugateDual w M) (m : M) :
    (α + β) m = α m + β m := rfl

/-- Pointwise evaluation of a negation in `ConjugateDual w M`. -/
@[simp, grind =] theorem neg_apply (α : ConjugateDual w M) (m : M) :
    (-α) m = -α m := LinearMap.neg_apply α.toLinearMap m

/-- Pointwise evaluation of a difference in `ConjugateDual w M`. -/
@[simp, grind =] theorem sub_apply (α β : ConjugateDual w M) (m : M) :
    (α - β) m = α m - β m := LinearMap.sub_apply α.toLinearMap β.toLinearMap m

/-- Left `R[G]`-module structure on `ConjugateDual w M` given by `(u • α) m = α m * bar u`. -/
instance : Module (MonoidAlgebra R G) (ConjugateDual w M) where
  smul u α :=
    ⟨{ toFun := fun m ↦ α m * twistedInvolution w u
       map_add' := fun x y ↦ by
         change α.toLinearMap (x + y) * _ = α.toLinearMap x * _ + α.toLinearMap y * _
         rw [α.toLinearMap.map_add, add_mul]
       map_smul' := fun a x ↦ by
         change α.toLinearMap (a • x) * _ = a * (α.toLinearMap x * _)
         rw [α.toLinearMap.map_smul, smul_eq_mul, mul_assoc] }⟩
  one_smul α := ext fun m ↦ by change α m * twistedInvolution w 1 = α m; simp
  mul_smul u v α := ext fun m ↦ by
    change α m * twistedInvolution w (u * v) = (α m * twistedInvolution w v) * twistedInvolution w u
    rw [twistedInvolution_mul, mul_assoc]
  smul_zero u := ext fun _ ↦ zero_mul _
  smul_add u α β := ext fun _ ↦ add_mul _ _ _
  add_smul u v α := ext fun m ↦ by
    change α m * twistedInvolution w (u + v) = α m * _ + α m * _; rw [map_add, mul_add]
  zero_smul α := ext fun m ↦ by
    rw [zero_apply]
    change α m * twistedInvolution w 0 = 0
    simp

/-- Evaluation of the $w$-twisted scalar action on `ConjugateDual w M`. -/
@[simp, grind =] theorem smul_apply (u : MonoidAlgebra R G) (α : ConjugateDual w M) (m : M) :
    (u • α) m = α m * twistedInvolution w u := rfl

/-- A conjugate-dual functional maps `0` to `0`. -/
@[simp, grind =] theorem map_zero (α : ConjugateDual w M) : α 0 = 0 := α.toLinearMap.map_zero

/-- A conjugate-dual functional preserves addition. -/
@[simp, grind =] theorem map_add (α : ConjugateDual w M) (x y : M) :
    α (x + y) = α x + α y := α.toLinearMap.map_add x y

/-- A conjugate-dual functional preserves negation. -/
@[simp, grind =] theorem map_neg (α : ConjugateDual w M) (x : M) :
    α (-x) = -α x := α.toLinearMap.map_neg x

/-- A conjugate-dual functional preserves subtraction. -/
@[simp, grind =] theorem map_sub (α : ConjugateDual w M) (x y : M) :
    α (x - y) = α x - α y := α.toLinearMap.map_sub x y

/-- A conjugate-dual functional is left `R[G]`-linear. -/
@[simp, grind =] theorem map_smul (α : ConjugateDual w M) (a : MonoidAlgebra R G) (x : M) :
    α (a • x) = a * α x := α.toLinearMap.map_smul a x

end ConjugateDual

section FunctorAndReflexivity

variable {w : G →* Rˣ} {L M N P : Type*}
  [AddCommGroup L] [Module (MonoidAlgebra R G) L]
  [AddCommGroup M] [Module (MonoidAlgebra R G) M]
  [AddCommGroup N] [Module (MonoidAlgebra R G) N]
  [AddCommGroup P] [Module (MonoidAlgebra R G) P]

/-- Contravariant transpose `f^\dagger : N^\dagger →ₗ[R[G]] M^\dagger` given by precomposition. -/
def conjugateTranspose (w : G →* Rˣ) (f : M →ₗ[MonoidAlgebra R G] N) :
    ConjugateDual w N →ₗ[MonoidAlgebra R G] ConjugateDual w M where
  toFun β := ⟨β.toLinearMap.comp f⟩
  map_add' _ _ := ConjugateDual.ext fun _ ↦ rfl
  map_smul' _ _ := ConjugateDual.ext fun _ ↦ rfl

/-- Definitional unfolding of `MonoidAlgebra.conjugateTranspose`. -/
theorem conjugateTranspose_def (w : G →* Rˣ) (f : M →ₗ[MonoidAlgebra R G] N)
    (β : ConjugateDual w N) : conjugateTranspose w f β = ⟨β.toLinearMap.comp f⟩ := rfl

/-- Evaluation of `conjugateTranspose w f β` on an element `m : M`. -/
@[simp, grind =] theorem conjugateTranspose_apply (w : G →* Rˣ) (f : M →ₗ[MonoidAlgebra R G] N)
    (β : ConjugateDual w N) (m : M) : conjugateTranspose w f β m = β (f m) := rfl

/-- `conjugateTranspose` preserves the identity linear map. -/
@[simp, grind =] theorem conjugateTranspose_id (w : G →* Rˣ) :
    conjugateTranspose w (LinearMap.id : M →ₗ[MonoidAlgebra R G] M) = LinearMap.id :=
  LinearMap.ext fun _ ↦ ConjugateDual.ext fun _ ↦ rfl

/-- Contravariant functoriality of `conjugateTranspose` under composition. -/
@[simp, grind =] theorem conjugateTranspose_comp (w : G →* Rˣ)
    (g : M →ₗ[MonoidAlgebra R G] N) (f : L →ₗ[MonoidAlgebra R G] M) :
    conjugateTranspose w (g.comp f) = (conjugateTranspose w f).comp (conjugateTranspose w g) :=
  LinearMap.ext fun _ ↦ ConjugateDual.ext fun _ ↦ rfl

/-- `conjugateTranspose` sends the zero map to zero. -/
@[simp, grind =] theorem conjugateTranspose_zero (w : G →* Rˣ) :
    conjugateTranspose w (0 : M →ₗ[MonoidAlgebra R G] N) = 0 :=
  LinearMap.ext fun _ ↦ ConjugateDual.ext fun _ ↦ by simp

/-- `conjugateTranspose` is additive in the linear map. -/
@[simp, grind =] theorem conjugateTranspose_add (w : G →* Rˣ) (f g : M →ₗ[MonoidAlgebra R G] N) :
    conjugateTranspose w (f + g) = conjugateTranspose w f + conjugateTranspose w g :=
  LinearMap.ext fun _ ↦ ConjugateDual.ext fun _ ↦ by simp

/-- `conjugateTranspose` preserves subtraction of linear maps. -/
@[simp, grind =] theorem conjugateTranspose_sub (w : G →* Rˣ) (f g : M →ₗ[MonoidAlgebra R G] N) :
    conjugateTranspose w (f - g) = conjugateTranspose w f - conjugateTranspose w g :=
  LinearMap.ext fun _ ↦ ConjugateDual.ext fun _ ↦ by simp

/-- Contravariant equivalence `N^\dagger ≃ₗ[R[G]] M^\dagger` induced by `e : M ≃ₗ[R[G]] N`. -/
def conjugateDualCongr (w : G →* Rˣ) (e : M ≃ₗ[MonoidAlgebra R G] N) :
    ConjugateDual w N ≃ₗ[MonoidAlgebra R G] ConjugateDual w M :=
  LinearEquiv.ofLinearMap (conjugateTranspose w e.toLinearMap)
    (conjugateTranspose w e.symm.toLinearMap)
    (LinearMap.ext fun _ ↦ ConjugateDual.ext fun _ ↦ by simp)
    (LinearMap.ext fun _ ↦ ConjugateDual.ext fun _ ↦ by simp)

/-- Forward action of `conjugateDualCongr w e`. -/
@[simp, grind =] theorem conjugateDualCongr_apply (w : G →* Rˣ) (e : M ≃ₗ[MonoidAlgebra R G] N)
    (β : ConjugateDual w N) : conjugateDualCongr w e β = conjugateTranspose w e.toLinearMap β := rfl

/-- Inverse action of `conjugateDualCongr w e`. -/
@[simp, grind =] theorem conjugateDualCongr_symm_apply (w : G →* Rˣ)
    (e : M ≃ₗ[MonoidAlgebra R G] N) (α : ConjugateDual w M) :
    (conjugateDualCongr w e).symm α = conjugateTranspose w e.symm.toLinearMap α := rfl

/-- Canonical `R[G]`-linear isomorphism `(MonoidAlgebra R G)^\dagger ≃ₗ[R[G]] MonoidAlgebra R G`
sending `α ↦ twistedInvolution w (α 1)`. -/
def conjugateDualSelfEquiv (w : G →* Rˣ) :
    ConjugateDual w (MonoidAlgebra R G) ≃ₗ[MonoidAlgebra R G] MonoidAlgebra R G where
  toFun α := twistedInvolution w (α 1)
  map_add' _ _ := by simp
  map_smul' u α := by
    change twistedInvolution w ((u • α) 1) = u * twistedInvolution w (α 1)
    rw [ConjugateDual.smul_apply, twistedInvolution_mul, twistedInvolution_twistedInvolution]
  invFun x := ⟨LinearMap.mulRight (MonoidAlgebra R G) (twistedInvolution w x)⟩
  left_inv α := ConjugateDual.ext fun u ↦ by
    change u * twistedInvolution w (twistedInvolution w (α 1)) = α u
    rw [twistedInvolution_twistedInvolution, ← ConjugateDual.map_smul, smul_eq_mul, mul_one]
  right_inv x := by
    change twistedInvolution w (1 * twistedInvolution w x) = x
    rw [one_mul, twistedInvolution_twistedInvolution]

/-- Forward evaluation of `conjugateDualSelfEquiv w`. -/
@[simp, grind =] theorem conjugateDualSelfEquiv_apply (w : G →* Rˣ)
    (α : ConjugateDual w (MonoidAlgebra R G)) :
    conjugateDualSelfEquiv w α = twistedInvolution w (α 1) := rfl

/-- Inverse evaluation of `conjugateDualSelfEquiv w`. -/
@[simp, grind =] theorem conjugateDualSelfEquiv_symm_apply (w : G →* Rˣ) (x u : MonoidAlgebra R G) :
    (conjugateDualSelfEquiv w).symm x u = u * twistedInvolution w x := rfl

/-- Natural `R[G]`-linear equivalence `(M₁ × M₂)^\dagger ≃ₗ[R[G]] M₁^\dagger × M₂^\dagger`. -/
def conjugateDualProdEquiv (w : G →* Rˣ) (M₁ M₂ : Type*)
    [AddCommGroup M₁] [Module (MonoidAlgebra R G) M₁]
    [AddCommGroup M₂] [Module (MonoidAlgebra R G) M₂] :
    ConjugateDual w (M₁ × M₂) ≃ₗ[MonoidAlgebra R G] ConjugateDual w M₁ × ConjugateDual w M₂ where
  toFun φ :=
    (conjugateTranspose w (LinearMap.inl _ M₁ M₂) φ, conjugateTranspose w (LinearMap.inr _ M₁ M₂) φ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p :=
    conjugateTranspose w (LinearMap.fst _ M₁ M₂) p.1 +
      conjugateTranspose w (LinearMap.snd _ M₁ M₂) p.2
  left_inv φ := ConjugateDual.ext fun ⟨m, n⟩ ↦ by
    change φ (m, 0) + φ (0, n) = φ (m, n); rw [← ConjugateDual.map_add]; simp
  right_inv := fun ⟨_, _⟩ ↦
    Prod.ext (ConjugateDual.ext fun _ ↦ by simp) (ConjugateDual.ext fun _ ↦ by simp)

/-- Forward evaluation of `conjugateDualProdEquiv w M N`. -/
@[simp, grind =] theorem conjugateDualProdEquiv_apply (w : G →* Rˣ) (φ : ConjugateDual w (M × N)) :
    conjugateDualProdEquiv w M N φ =
      (conjugateTranspose w (LinearMap.inl _ M N) φ,
        conjugateTranspose w (LinearMap.inr _ M N) φ) := rfl

/-- Inverse evaluation of `conjugateDualProdEquiv w M N`. -/
@[simp, grind =] theorem conjugateDualProdEquiv_symm_apply (w : G →* Rˣ)
    (p : ConjugateDual w M × ConjugateDual w N) :
    (conjugateDualProdEquiv w M N).symm p =
      conjugateTranspose w (LinearMap.fst _ M N) p.1 +
        conjugateTranspose w (LinearMap.snd _ M N) p.2 := rfl

private lemma sum_apply_conjugateDual {ι : Type*} (S : Finset ι)
    (f : ι → ConjugateDual w M) (m : M) : (∑ i ∈ S, f i) m = ∑ i ∈ S, f i m := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ConjugateDual.add_apply, ih]

/-- Natural `R[G]`-linear equivalence `(∀ i : ι, M i)^\dagger ≃ₗ[R[G]] ∀ i : ι, (M i)^\dagger`
over a finite index type `ι`. -/
def conjugateDualPiEquiv (w : G →* Rˣ) {ι : Type*} [Fintype ι]
    (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module (MonoidAlgebra R G) (M i)] :
    ConjugateDual w (∀ i, M i) ≃ₗ[MonoidAlgebra R G] ∀ i, ConjugateDual w (M i) :=
  let _ : DecidableEq ι := Classical.decEq ι
  { toFun := fun φ i ↦ conjugateTranspose w (LinearMap.single (MonoidAlgebra R G) M i) φ
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    invFun := fun ψ ↦ ∑ i, conjugateTranspose w (LinearMap.proj i) (ψ i)
    left_inv := fun φ ↦ ConjugateDual.ext fun v ↦ by
      rw [sum_apply_conjugateDual]
      change ∑ i, φ.toLinearMap (Pi.single i (v i)) = φ v
      rw [← map_sum, Finset.univ_sum_single]; rfl
    right_inv := fun ψ ↦ funext fun j ↦ ConjugateDual.ext fun m ↦ by
      rw [conjugateTranspose_apply, LinearMap.single_apply, sum_apply_conjugateDual,
        Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.single_eq_of_ne hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj }

/-- Inverse evaluation of `conjugateDualPiEquiv w M`. -/
@[simp, grind =] theorem conjugateDualPiEquiv_symm_apply (w : G →* Rˣ) {ι : Type*} [Fintype ι]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module (MonoidAlgebra R G) (M i)]
    (ψ : ∀ i, ConjugateDual w (M i)) :
    (conjugateDualPiEquiv w M).symm ψ = ∑ i, conjugateTranspose w (LinearMap.proj i) (ψ i) := rfl

/-- Forward coordinate evaluation of `conjugateDualPiEquiv w M`. -/
@[simp] theorem conjugateDualPiEquiv_apply (w : G →* Rˣ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module (MonoidAlgebra R G) (M i)]
    (φ : ConjugateDual w (∀ i, M i)) (i : ι) :
    conjugateDualPiEquiv w M φ i = conjugateTranspose w (LinearMap.single _ M i) φ := by
  change conjugateTranspose w
    (@LinearMap.single (MonoidAlgebra R G) ι _ M _ _ (Classical.decEq ι) i) φ = _
  rw [Subsingleton.elim (Classical.decEq ι) ‹DecidableEq ι›]

namespace ConjugateDual

/-- The conjugate dual of a finitely generated projective left `R[G]`-module is projective. -/
instance instModuleProjective [Module.Finite (MonoidAlgebra R G) P]
    [Module.Projective (MonoidAlgebra R G) P] :
    Module.Projective (MonoidAlgebra R G) (ConjugateDual w P) := by
  obtain ⟨k, f, s, -, -, hfs⟩ :=
    Module.Finite.exists_comp_eq_id_of_projective (MonoidAlgebra R G) P
  let eFree := (conjugateDualPiEquiv w (fun _ : Fin k ↦ MonoidAlgebra R G)).trans
    (LinearEquiv.piCongrRight fun _ ↦ conjugateDualSelfEquiv w)
  have : Module.Projective (MonoidAlgebra R G) (ConjugateDual w (Fin k → MonoidAlgebra R G)) :=
    Module.Projective.of_equiv eFree.symm
  refine Module.Projective.of_split (conjugateTranspose w f) (conjugateTranspose w s) ?_
  rw [← conjugateTranspose_comp, hfs, conjugateTranspose_id]

/-- The conjugate dual of a finitely generated projective left `R[G]`-module is finite. -/
instance instModuleFinite [Module.Finite (MonoidAlgebra R G) P]
    [Module.Projective (MonoidAlgebra R G) P] :
    Module.Finite (MonoidAlgebra R G) (ConjugateDual w P) := by
  obtain ⟨k, f, s, -, -, hfs⟩ :=
    Module.Finite.exists_comp_eq_id_of_projective (MonoidAlgebra R G) P
  let eFree := ((conjugateDualPiEquiv w (fun _ : Fin k ↦ MonoidAlgebra R G)).trans
    (LinearEquiv.piCongrRight fun _ ↦ conjugateDualSelfEquiv w)).symm
  have : Module.Finite (MonoidAlgebra R G) (ConjugateDual w (Fin k → MonoidAlgebra R G)) :=
    Module.Finite.equiv eFree
  refine Module.Finite.of_surjective (conjugateTranspose w s)
    (fun φ ↦ ⟨conjugateTranspose w f φ, ?_⟩)
  simp [← LinearMap.comp_apply, ← conjugateTranspose_comp, hfs]

end ConjugateDual

/-- On a projective left `R[G]`-module `P`, if `α p = 0` for all `α : ConjugateDual w P`, then
`p = 0`. -/
theorem ConjugateDual.eq_zero_of_forall_apply_eq_zero (w : G →* Rˣ)
    [Module.Projective (MonoidAlgebra R G) P] {p : P}
    (h : ∀ α : ConjugateDual w P, α p = 0) : p = 0 := by
  obtain ⟨s, hs⟩ := Module.projective_def.mp ‹Module.Projective (MonoidAlgebra R G) P›
  have hsp : s p = 0 := Finsupp.ext fun x ↦ h ⟨(Finsupp.lapply x).comp s⟩
  simpa [hsp] using (hs p).symm

/-- Projective separation: `p = 0` iff `α p = 0` for all `α : ConjugateDual w P`. -/
theorem ConjugateDual.eq_zero_iff_forall_apply_eq_zero (w : G →* Rˣ)
    [Module.Projective (MonoidAlgebra R G) P] (p : P) :
    p = 0 ↔ ∀ α : ConjugateDual w P, α p = 0 :=
  ⟨fun hp α ↦ hp ▸ ConjugateDual.map_zero α, ConjugateDual.eq_zero_of_forall_apply_eq_zero w⟩

/-- On a projective left `R[G]`-module `P`, `∀ α : ConjugateDual w P, α p = 0` simplifies to
`p = 0`. -/
@[simp] theorem ConjugateDual.forall_apply_eq_zero_iff (w : G →* Rˣ)
    [Module.Projective (MonoidAlgebra R G) P] (p : P) :
    (∀ α : ConjugateDual w P, α p = 0) ↔ p = 0 :=
  (ConjugateDual.eq_zero_iff_forall_apply_eq_zero w p).symm

/-- Projective detection of `I_w(G) • P`: `p` lies in the submodule spanned by `I_w(G) • P` if and
only if `α p ∈ I_w(G)` for every `α : ConjugateDual w P`. -/
theorem ConjugateDual.mem_span_twistedAugIdeal_iff (w : G →* Rˣ)
    [Module.Projective (MonoidAlgebra R G) P] (p : P) :
    p ∈ Submodule.span (MonoidAlgebra R G) {y | ∃ x ∈ twistedAugIdeal w, ∃ m : P, x • m = y} ↔
      ∀ α : ConjugateDual w P, α p ∈ twistedAugIdeal w := by
  classical
  constructor
  · intro hp α
    refine Submodule.span_induction ?_ (by simp)
      (fun u v _ _ hu hv ↦ by rw [ConjugateDual.map_add]; exact Submodule.add_mem _ hu hv)
      (fun a u _ hu ↦ by
        rw [ConjugateDual.map_smul, mem_twistedAugIdeal_iff, map_mul,
          (mem_twistedAugIdeal_iff w _).mp hu, mul_zero]) hp
    rintro _ ⟨x, hx, m, rfl⟩
    rw [ConjugateDual.map_smul, mem_twistedAugIdeal_iff, map_mul,
      (mem_twistedAugIdeal_iff w _).mp hx, zero_mul]
  · intro h
    obtain ⟨s, hs⟩ := Module.projective_def.mp ‹Module.Projective (MonoidAlgebra R G) P›
    let π := Finsupp.linearCombination (MonoidAlgebra R G) (id : P → P)
    have hsum : ∑ x ∈ (s p).support, π (Finsupp.single x (s p x)) = p := by
      rw [← map_sum]; exact (congrArg π (Finsupp.sum_single (s p))).trans (hs p)
    rw [← hsum]
    refine Submodule.sum_mem _ fun x _ ↦ ?_
    have hsingle : π (Finsupp.single x (s p x)) = (s p x) • π (Finsupp.single x 1) := by
      rw [← π.map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsingle]
    exact Submodule.subset_span ⟨s p x, h ⟨(Finsupp.lapply x).comp s⟩, π (Finsupp.single x 1), rfl⟩

/-- Canonical bidual evaluation `M₀ →ₗ[R[G]] (M₀^\dagger)^\dagger` sending
`m ↦ (α ↦ twistedInvolution w (α m))`. -/
def conjugateBidualEval (w : G →* Rˣ) (M₀ : Type*)
    [AddCommGroup M₀] [Module (MonoidAlgebra R G) M₀] :
    M₀ →ₗ[MonoidAlgebra R G] ConjugateDual w (ConjugateDual w M₀) where
  toFun m :=
    ⟨{ toFun := fun α ↦ twistedInvolution w (α m)
       map_add' := fun _ _ ↦ by simp
       map_smul' := fun u α ↦ by
         dsimp; rw [twistedInvolution_mul,
           twistedInvolution_twistedInvolution] }⟩
  map_add' m₁ m₂ := ConjugateDual.ext fun α ↦ by
    rw [ConjugateDual.add_apply]
    change twistedInvolution w (α (m₁ + m₂)) =
      twistedInvolution w (α m₁) + twistedInvolution w (α m₂)
    rw [ConjugateDual.map_add, map_add]
  map_smul' a m := ConjugateDual.ext fun α ↦ by
    rw [RingHom.id_apply, ConjugateDual.smul_apply]
    change twistedInvolution w (α (a • m)) = twistedInvolution w (α m) * twistedInvolution w a
    rw [ConjugateDual.map_smul, twistedInvolution_mul]

/-- Evaluation of `conjugateBidualEval w M m` on a conjugate-dual functional `α`. -/
@[simp, grind =] theorem conjugateBidualEval_apply (w : G →* Rˣ) (m : M) (α : ConjugateDual w M) :
    conjugateBidualEval w M m α = twistedInvolution w (α m) := rfl

/-- **Bidual Reflexivity**: for a finitely generated projective left `R[G]`-module `P₀`, canonical
evaluation `p ↦ (α ↦ twistedInvolution w (α p))` is an `R[G]`-linear isomorphism
`P₀ ≃ₗ[R[G]] (P₀^\dagger)^\dagger`. -/
def conjugateBidualEquiv (w : G →* Rˣ) (P₀ : Type*)
    [AddCommGroup P₀] [Module (MonoidAlgebra R G) P₀]
    [Module.Finite (MonoidAlgebra R G) P₀] [Module.Projective (MonoidAlgebra R G) P₀] :
    P₀ ≃ₗ[MonoidAlgebra R G] ConjugateDual w (ConjugateDual w P₀) := by
  refine LinearEquiv.ofBijective (conjugateBidualEval w P₀) ⟨fun p₁ p₂ hp ↦ ?_, ?_⟩
  · apply sub_eq_zero.mp
    refine ConjugateDual.eq_zero_of_forall_apply_eq_zero w fun α ↦ ?_
    have h0 : twistedInvolution w (α (p₁ - p₂)) = 0 := by
      simpa [conjugateBidualEval_apply, ← map_sub] using
        sub_eq_zero.mpr (congrArg (fun Ψ : ConjugateDual w (ConjugateDual w P₀) ↦ Ψ α) hp)
    simpa using congrArg (twistedInvolution w) h0
  · obtain ⟨k, f, s, -, -, hfs⟩ :=
      Module.Finite.exists_comp_eq_id_of_projective (MonoidAlgebra R G) P₀
    let F := Fin k → MonoidAlgebra R G
    have hsurjF : Function.Surjective (conjugateBidualEval w F) := fun Ψ ↦ by
      let πi (i : Fin k) : ConjugateDual w F := ⟨LinearMap.proj i⟩
      let v : F := fun i ↦ twistedInvolution w (Ψ (πi i))
      refine ⟨v, ConjugateDual.ext fun φ ↦ ?_⟩
      have hφ : φ = ∑ i : Fin k, twistedInvolution w (φ (Pi.single i 1)) • πi i := by
        refine ConjugateDual.ext fun x ↦ ?_
        rw [sum_apply_conjugateDual]
        conv_lhs => rw [← Finset.univ_sum_single x]
        change φ.toLinearMap (∑ i : Fin k, _) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hxi : Pi.single i (x i) = (x i) • Pi.single i (1 : MonoidAlgebra R G) := by
          ext j; by_cases hij : j = i
          · subst hij; simp
          · simp [Pi.single_eq_of_ne hij]
        rw [hxi, φ.toLinearMap.map_smul]; simp [πi]; rfl
      have hΨ : Ψ φ = ∑ i : Fin k, twistedInvolution w (φ (Pi.single i 1)) *
          Ψ (πi i) := by
        conv_lhs => rw [hφ]
        change Ψ.toLinearMap (∑ i : Fin k, _) = _
        rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ Ψ.toLinearMap.map_smul _ _
      have hφv : φ v = ∑ i : Fin k, v i * φ (Pi.single i 1) := by
        conv_lhs => rw [← Finset.univ_sum_single v]
        change φ.toLinearMap (∑ i : Fin k, _) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hvi : Pi.single i (v i) = (v i) • Pi.single i (1 : MonoidAlgebra R G) := by
          ext j; by_cases hij : j = i
          · subst hij; simp
          · simp [Pi.single_eq_of_ne hij]
        rw [hvi, φ.toLinearMap.map_smul]; rfl
      rw [conjugateBidualEval_apply, hΨ, hφv, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp [v, twistedInvolution_mul, twistedInvolution_twistedInvolution]
    intro Ψ
    obtain ⟨v, hv⟩ := hsurjF (conjugateTranspose w (conjugateTranspose w s) Ψ)
    refine ⟨f v, ?_⟩
    have hnat : conjugateBidualEval w P₀ (f v) =
        conjugateTranspose w (conjugateTranspose w f) (conjugateBidualEval w F v) :=
      ConjugateDual.ext fun _ ↦ rfl
    rw [hnat, hv, ← LinearMap.comp_apply, ← conjugateTranspose_comp, ← conjugateTranspose_comp,
      hfs, conjugateTranspose_id, conjugateTranspose_id, LinearMap.id_apply]

/-- Definitional unfolding of `MonoidAlgebra.conjugateBidualEquiv`. -/
theorem conjugateBidualEquiv_def (w : G →* Rˣ) [Module.Finite (MonoidAlgebra R G) P]
    [Module.Projective (MonoidAlgebra R G) P] (p : P) :
    conjugateBidualEquiv w P p = conjugateBidualEval w P p := rfl

/-- Evaluation of `conjugateBidualEquiv w P p` on a conjugate-dual functional `α`. -/
@[simp, grind =] theorem conjugateBidualEquiv_apply (w : G →* Rˣ)
    [Module.Finite (MonoidAlgebra R G) P] [Module.Projective (MonoidAlgebra R G) P]
    (p : P) (α : ConjugateDual w P) :
    conjugateBidualEquiv w P p α = twistedInvolution w (α p) := rfl

end FunctorAndReflexivity

end ConjugateDualModule

end MonoidAlgebra

end ConjugateDualTheory

/-! ### 3. Auslander–Bridger transpose cokernels and dual cochain quotients -/

noncomputable section TransposeAndDualCochain

namespace MonoidAlgebra

section TransposeCokernel

variable {R G P₁ P₀ Q₁ Q₀ M M' : Type*} [CommRing R] [Group G]
  [AddCommGroup P₁] [Module (MonoidAlgebra R G) P₁]
  [AddCommGroup P₀] [Module (MonoidAlgebra R G) P₀]
  [AddCommGroup Q₁] [Module (MonoidAlgebra R G) Q₁]
  [AddCommGroup Q₀] [Module (MonoidAlgebra R G) Q₀]
  [AddCommGroup M] [Module (MonoidAlgebra R G) M]
  [AddCommGroup M'] [Module (MonoidAlgebra R G) M']

/-- The Auslander–Bridger $w$-twisted transpose cokernel
$D_w(d) = P_1^\dagger / \mathrm{im}(d^\dagger)$ of $d : P_1 →ₗ[R[G]] P_0$. -/
abbrev twistedTransposeCokernel (w : G →* Rˣ) (d : P₁ →ₗ[MonoidAlgebra R G] P₀) : Type _ :=
  ConjugateDual w P₁ ⧸ LinearMap.range (conjugateTranspose w d)

/-- Canonical quotient map `P₁^\dagger →ₗ[R[G]] D_w(d)`. -/
def twistedTransposeCokernelMk (w : G →* Rˣ) (d : P₁ →ₗ[MonoidAlgebra R G] P₀) :
    ConjugateDual w P₁ →ₗ[MonoidAlgebra R G] twistedTransposeCokernel w d :=
  Submodule.mkQ (LinearMap.range (conjugateTranspose w d))

/-- Definitional unfolding of `MonoidAlgebra.twistedTransposeCokernelMk`. -/
theorem twistedTransposeCokernelMk_def (w : G →* Rˣ) (d : P₁ →ₗ[MonoidAlgebra R G] P₀) :
    twistedTransposeCokernelMk w d = Submodule.mkQ (LinearMap.range (conjugateTranspose w d)) := rfl

/-- `twistedTransposeCokernelMk w d` annihilates `conjugateTranspose w d ψ`. -/
@[simp, grind =] theorem twistedTransposeCokernelMk_conjugateTranspose (w : G →* Rˣ)
    (d : P₁ →ₗ[MonoidAlgebra R G] P₀) (ψ : ConjugateDual w P₀) :
    twistedTransposeCokernelMk w d (conjugateTranspose w d ψ) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr ⟨ψ, rfl⟩

/-- Contravariant map `D_w(d') →ₗ[R[G]] D_w(d)` induced by a commutative presentation square
`f₀ ∘ d = d' ∘ f₁`. -/
def twistedTransposeCokernelMap (w : G →* Rˣ)
    {d : P₁ →ₗ[MonoidAlgebra R G] P₀} {d' : Q₁ →ₗ[MonoidAlgebra R G] Q₀}
    (f₀ : P₀ →ₗ[MonoidAlgebra R G] Q₀) (f₁ : P₁ →ₗ[MonoidAlgebra R G] Q₁)
    (hf : f₀.comp d = d'.comp f₁) :
    twistedTransposeCokernel w d' →ₗ[MonoidAlgebra R G] twistedTransposeCokernel w d :=
  Submodule.liftQ (LinearMap.range (conjugateTranspose w d'))
    ((twistedTransposeCokernelMk w d).comp (conjugateTranspose w f₁)) (by
      rintro _ ⟨ψ, rfl⟩
      have h : conjugateTranspose w f₁ (conjugateTranspose w d' ψ) =
          conjugateTranspose w d (conjugateTranspose w f₀ ψ) :=
        ConjugateDual.ext fun x ↦ by
          simp only [conjugateTranspose_apply]
          exact congrArg ψ (by simpa using (LinearMap.congr_fun hf x).symm)
      rw [LinearMap.mem_ker, LinearMap.comp_apply, h,
        twistedTransposeCokernelMk_conjugateTranspose])

/-- Evaluation of `twistedTransposeCokernelMap` on a quotient class. -/
@[simp, grind =] theorem twistedTransposeCokernelMap_mk (w : G →* Rˣ)
    {d : P₁ →ₗ[MonoidAlgebra R G] P₀} {d' : Q₁ →ₗ[MonoidAlgebra R G] Q₀}
    (f₀ : P₀ →ₗ[MonoidAlgebra R G] Q₀) (f₁ : P₁ →ₗ[MonoidAlgebra R G] Q₁)
    (hf : f₀.comp d = d'.comp f₁) (α : ConjugateDual w Q₁) :
    twistedTransposeCokernelMap w f₀ f₁ hf (twistedTransposeCokernelMk w d' α) =
      twistedTransposeCokernelMk w d (conjugateTranspose w f₁ α) := rfl

/-- Linear equivalence on `twistedTransposeCokernel` induced by an isomorphism of arrows. -/
def twistedTransposeCokernelCongr (w : G →* Rˣ)
    {d : P₁ →ₗ[MonoidAlgebra R G] P₀} {d' : Q₁ →ₗ[MonoidAlgebra R G] Q₀}
    (e₀ : P₀ ≃ₗ[MonoidAlgebra R G] Q₀) (e₁ : P₁ ≃ₗ[MonoidAlgebra R G] Q₁)
    (he : e₀.toLinearMap.comp d = d'.comp e₁.toLinearMap) :
    twistedTransposeCokernel w d' ≃ₗ[MonoidAlgebra R G] twistedTransposeCokernel w d :=
  LinearEquiv.ofLinearMap
    (twistedTransposeCokernelMap w e₀.toLinearMap e₁.toLinearMap he)
    (twistedTransposeCokernelMap w e₀.symm.toLinearMap e₁.symm.toLinearMap (by
      ext x; exact e₀.injective (by simpa using LinearMap.congr_fun he.symm (e₁.symm x))))
    (Submodule.linearMap_qext _ <| LinearMap.ext fun α ↦ by
      change twistedTransposeCokernelMk w d _ = twistedTransposeCokernelMk w d α
      congr 1; exact ConjugateDual.ext fun x ↦ by simp)
    (Submodule.linearMap_qext _ <| LinearMap.ext fun β ↦ by
      change twistedTransposeCokernelMk w d' _ = twistedTransposeCokernelMk w d' β
      congr 1; exact ConjugateDual.ext fun x ↦ by simp)

/-- Forward evaluation of `twistedTransposeCokernelCongr` on a quotient class. -/
@[simp, grind =] theorem twistedTransposeCokernelCongr_mk (w : G →* Rˣ)
    {d : P₁ →ₗ[MonoidAlgebra R G] P₀} {d' : Q₁ →ₗ[MonoidAlgebra R G] Q₀}
    (e₀ : P₀ ≃ₗ[MonoidAlgebra R G] Q₀) (e₁ : P₁ ≃ₗ[MonoidAlgebra R G] Q₁)
    (he : e₀.toLinearMap.comp d = d'.comp e₁.toLinearMap) (α : ConjugateDual w Q₁) :
    twistedTransposeCokernelCongr w e₀ e₁ he (twistedTransposeCokernelMk w d' α) =
      twistedTransposeCokernelMk w d (conjugateTranspose w e₁.toLinearMap α) := rfl

/-- Inverse evaluation of `twistedTransposeCokernelCongr` on a quotient class. -/
@[simp, grind =] theorem twistedTransposeCokernelCongr_symm_mk (w : G →* Rˣ)
    {d : P₁ →ₗ[MonoidAlgebra R G] P₀} {d' : Q₁ →ₗ[MonoidAlgebra R G] Q₀}
    (e₀ : P₀ ≃ₗ[MonoidAlgebra R G] Q₀) (e₁ : P₁ ≃ₗ[MonoidAlgebra R G] Q₁)
    (he : e₀.toLinearMap.comp d = d'.comp e₁.toLinearMap) (β : ConjugateDual w P₁) :
    (twistedTransposeCokernelCongr w e₀ e₁ he).symm (twistedTransposeCokernelMk w d β) =
      twistedTransposeCokernelMk w d' (conjugateTranspose w e₁.symm.toLinearMap β) := rfl

/-- Direct-sum decomposition `D_w(d₁ × d₂) ≃ₗ[R[G]] D_w(d₁) × D_w(d₂)`. -/
def twistedTransposeCokernelProdMapEquiv (w : G →* Rˣ)
    (d₁ : P₁ →ₗ[MonoidAlgebra R G] P₀) (d₂ : Q₁ →ₗ[MonoidAlgebra R G] Q₀) :
    twistedTransposeCokernel w (d₁.prodMap d₂) ≃ₗ[MonoidAlgebra R G]
      twistedTransposeCokernel w d₁ × twistedTransposeCokernel w d₂ :=
  let inlMap := twistedTransposeCokernelMap w (d := d₁) (d' := d₁.prodMap d₂)
    (LinearMap.inl _ P₀ Q₀) (LinearMap.inl _ P₁ Q₁)
    (LinearMap.ext fun _ ↦ Prod.ext rfl (map_zero d₂).symm)
  let inrMap := twistedTransposeCokernelMap w (d := d₂) (d' := d₁.prodMap d₂)
    (LinearMap.inr _ P₀ Q₀) (LinearMap.inr _ P₁ Q₁)
    (LinearMap.ext fun _ ↦ Prod.ext (map_zero d₁).symm rfl)
  let fstMap := twistedTransposeCokernelMap w (d := d₁.prodMap d₂) (d' := d₁)
    (LinearMap.fst _ P₀ Q₀) (LinearMap.fst _ P₁ Q₁) (LinearMap.ext fun _ ↦ rfl)
  let sndMap := twistedTransposeCokernelMap w (d := d₁.prodMap d₂) (d' := d₂)
    (LinearMap.snd _ P₀ Q₀) (LinearMap.snd _ P₁ Q₁) (LinearMap.ext fun _ ↦ rfl)
  LinearEquiv.ofLinearMap (inlMap.prod inrMap) (fstMap.coprod sndMap)
    (LinearMap.ext fun ⟨x, y⟩ ↦ by
      obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨β, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      refine Prod.ext ?_ ?_
      · change inlMap (fstMap (twistedTransposeCokernelMk w d₁ α) +
            sndMap (twistedTransposeCokernelMk w d₂ β)) = twistedTransposeCokernelMk w d₁ α
        rw [map_add]
        change twistedTransposeCokernelMk w d₁ _ + twistedTransposeCokernelMk w d₁ _ = _
        rw [← map_add]; congr 1; exact ConjugateDual.ext fun p ↦ by simp
      · change inrMap (fstMap (twistedTransposeCokernelMk w d₁ α) +
            sndMap (twistedTransposeCokernelMk w d₂ β)) = twistedTransposeCokernelMk w d₂ β
        rw [map_add]
        change twistedTransposeCokernelMk w d₂ _ + twistedTransposeCokernelMk w d₂ _ = _
        rw [← map_add]; congr 1; exact ConjugateDual.ext fun q ↦ by simp)
    (Submodule.linearMap_qext _ <| LinearMap.ext fun γ ↦ by
      change fstMap (inlMap (twistedTransposeCokernelMk w _ γ)) +
          sndMap (inrMap (twistedTransposeCokernelMk w _ γ)) =
        twistedTransposeCokernelMk w _ γ
      change twistedTransposeCokernelMk w _ _ + twistedTransposeCokernelMk w _ _ = _
      rw [← map_add]; congr 1; refine ConjugateDual.ext fun ⟨p, q⟩ ↦ ?_
      simp only [ConjugateDual.add_apply, conjugateTranspose_apply, LinearMap.fst_apply,
        LinearMap.inl_apply, LinearMap.snd_apply, LinearMap.inr_apply]
      change γ (p, 0) + γ (0, q) = γ (p, q)
      rw [← ConjugateDual.map_add]; simp)

/-- Forward evaluation of `twistedTransposeCokernelProdMapEquiv` on a quotient class. -/
@[simp, grind =] theorem twistedTransposeCokernelProdMapEquiv_mk (w : G →* Rˣ)
    (d₁ : P₁ →ₗ[MonoidAlgebra R G] P₀) (d₂ : Q₁ →ₗ[MonoidAlgebra R G] Q₀)
    (γ : ConjugateDual w (P₁ × Q₁)) :
    twistedTransposeCokernelProdMapEquiv w d₁ d₂
        (twistedTransposeCokernelMk w (d₁.prodMap d₂) γ) =
      (twistedTransposeCokernelMk w d₁ (conjugateTranspose w (LinearMap.inl _ P₁ Q₁) γ),
        twistedTransposeCokernelMk w d₂ (conjugateTranspose w (LinearMap.inr _ P₁ Q₁) γ)) := rfl

/-- Inverse evaluation of `twistedTransposeCokernelProdMapEquiv`. -/
@[simp, grind =] theorem twistedTransposeCokernelProdMapEquiv_symm_apply (w : G →* Rˣ)
    (d₁ : P₁ →ₗ[MonoidAlgebra R G] P₀) (d₂ : Q₁ →ₗ[MonoidAlgebra R G] Q₀)
    (p : twistedTransposeCokernel w d₁ × twistedTransposeCokernel w d₂) :
    (twistedTransposeCokernelProdMapEquiv w d₁ d₂).symm p =
      twistedTransposeCokernelMap w (LinearMap.fst _ P₀ Q₀) (LinearMap.fst _ P₁ Q₁) rfl p.1 +
        twistedTransposeCokernelMap w (LinearMap.snd _ P₀ Q₀) (LinearMap.snd _ P₁ Q₁) rfl p.2 :=
  rfl

private lemma factorsThroughProjective_twistedTransposeCokernelMap_of_factor (w : G →* Rˣ)
    [Module.Projective (MonoidAlgebra R G) P₀]
    [Module.Finite (MonoidAlgebra R G) P₁] [Module.Projective (MonoidAlgebra R G) P₁]
    {d : P₁ →ₗ[MonoidAlgebra R G] P₀} {p : P₀ →ₗ[MonoidAlgebra R G] M}
    {d' : Q₁ →ₗ[MonoidAlgebra R G] Q₀} {q : Q₀ →ₗ[MonoidAlgebra R G] M'}
    (hp : p.comp d = 0) (hq : Function.Exact d' q) (hq_surj : Function.Surjective q)
    {u : M →ₗ[MonoidAlgebra R G] M'} (hu : PaperLib.LinearMap.FactorsThroughProjective u)
    (u₀ : P₀ →ₗ[MonoidAlgebra R G] Q₀) (u₁ : P₁ →ₗ[MonoidAlgebra R G] Q₁)
    (hu₀ : q.comp u₀ = u.comp p) (hu₁ : u₀.comp d = d'.comp u₁) :
    PaperLib.LinearMap.FactorsThroughProjective (twistedTransposeCokernelMap w u₀ u₁ hu₁) := by
  rcases (PaperLib.LinearMap.factorsThroughProjective_def u).mp hu with ⟨C, _, _, _, i, j, rfl⟩
  obtain ⟨b, hb⟩ := Module.projective_lifting_property q j hq_surj
  have hrange : LinearMap.range (u₀ - (b.comp i).comp p) ≤ LinearMap.range d' := by
    rw [← hq.linearMap_ker_eq]; rintro _ ⟨x, rfl⟩
    have h1 : q (u₀ x) = j (i (p x)) := LinearMap.congr_fun hu₀ x
    have h2 : q (b (i (p x))) = j (i (p x)) := LinearMap.congr_fun hb (i (p x))
    simp [h1, h2]
  obtain ⟨s, hs⟩ := TauCeti.exists_comp_eq_of_range_le hrange
  let t : P₁ →ₗ[MonoidAlgebra R G] Q₁ := u₁ - s.comp d
  have ht : d'.comp t = 0 := by
    ext x
    have h1 : u₀ (d x) = d' (u₁ x) := LinearMap.congr_fun hu₁ x
    have h2 : d' (s (d x)) = u₀ (d x) - b (i (p (d x))) := LinearMap.congr_fun hs (d x)
    have h3 : p (d x) = 0 := LinearMap.congr_fun hp x
    simp [t, ← h1, h2, h3]
  let h : twistedTransposeCokernel w d' →ₗ[MonoidAlgebra R G] ConjugateDual w P₁ :=
    Submodule.liftQ (LinearMap.range (conjugateTranspose w d')) (conjugateTranspose w t) (by
      rintro _ ⟨ψ, rfl⟩
      rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← conjugateTranspose_comp, ht,
        conjugateTranspose_zero, LinearMap.zero_apply])
  have heq : twistedTransposeCokernelMap w u₀ u₁ hu₁ = (twistedTransposeCokernelMk w d).comp h := by
    refine Submodule.linearMap_qext _ <| LinearMap.ext fun α ↦ ?_
    change twistedTransposeCokernelMk w d (conjugateTranspose w u₁ α) =
      twistedTransposeCokernelMk w d (conjugateTranspose w t α)
    simp [t, conjugateTranspose_sub, conjugateTranspose_comp]
  exact heq ▸
    PaperLib.LinearMap.FactorsThroughProjective.of_comp h (twistedTransposeCokernelMk w d)

/-- **Auslander–Bridger Projective Homotopy Invariance**: for exact surjective finitely generated
projective presentations `P₁ →[d] P₀ →[p] M → 0` and `Q₁ →[d'] Q₀ →[q] M' → 0`, if `M` and `M'` are
projectively homotopy equivalent over `R[G]`, then `twistedTransposeCokernel w d` and
`twistedTransposeCokernel w d'` are projectively homotopy equivalent over `R[G]`. -/
theorem isProjectiveHomotopyEquiv_twistedTransposeCokernel_of_presentations (w : G →* Rˣ)
    [Module.Finite (MonoidAlgebra R G) P₁] [Module.Projective (MonoidAlgebra R G) P₁]
    [Module.Projective (MonoidAlgebra R G) P₀]
    [Module.Finite (MonoidAlgebra R G) Q₁] [Module.Projective (MonoidAlgebra R G) Q₁]
    [Module.Projective (MonoidAlgebra R G) Q₀]
    {d : P₁ →ₗ[MonoidAlgebra R G] P₀} {p : P₀ →ₗ[MonoidAlgebra R G] M}
    {d' : Q₁ →ₗ[MonoidAlgebra R G] Q₀} {q : Q₀ →ₗ[MonoidAlgebra R G] M'}
    (hd : Function.Exact d p) (hp : Function.Surjective p)
    (hd' : Function.Exact d' q) (hq : Function.Surjective q)
    (hMM' : PaperLib.Module.IsProjectiveHomotopyEquiv (MonoidAlgebra R G) M M') :
    PaperLib.Module.IsProjectiveHomotopyEquiv (MonoidAlgebra R G)
      (twistedTransposeCokernel w d) (twistedTransposeCokernel w d') := by
  rcases (PaperLib.Module.isProjectiveHomotopyEquiv_def _ _ _).mp hMM' with ⟨f, hf⟩
  rcases (PaperLib.LinearMap.isProjectiveHomotopyEquiv_def f).mp hf with ⟨g, hgf, hfg⟩
  obtain ⟨f₀, f₁, hf₀, hf₁⟩ :=
    TauCeti.exists_lift_projective_presentation hd.linearMap_comp_eq_zero hd' hq f
  obtain ⟨g₀, g₁, hg₀, hg₁⟩ :=
    TauCeti.exists_lift_projective_presentation hd'.linearMap_comp_eq_zero hd hp g
  rw [PaperLib.Module.isProjectiveHomotopyEquiv_def]
  refine ⟨twistedTransposeCokernelMap w g₀ g₁ hg₁,
    (PaperLib.LinearMap.isProjectiveHomotopyEquiv_def _).mpr
      ⟨twistedTransposeCokernelMap w f₀ f₁ hf₁, ?_, ?_⟩⟩
  · have hsq : (LinearMap.id - g₀.comp f₀).comp d = d.comp (LinearMap.id - g₁.comp f₁) := by
      ext x
      have h1 : f₀ (d x) = d' (f₁ x) := LinearMap.congr_fun hf₁ x
      have h2 : g₀ (d' (f₁ x)) = d (g₁ (f₁ x)) := LinearMap.congr_fun hg₁ (f₁ x)
      simp [h1, h2]
    have heq : LinearMap.id -
        (twistedTransposeCokernelMap w f₀ f₁ hf₁).comp (twistedTransposeCokernelMap w g₀ g₁ hg₁) =
        twistedTransposeCokernelMap w (LinearMap.id - g₀.comp f₀)
          (LinearMap.id - g₁.comp f₁) hsq := by
      refine Submodule.linearMap_qext _ <| LinearMap.ext fun α ↦ ?_
      change twistedTransposeCokernelMk w d α -
          twistedTransposeCokernelMk w d (conjugateTranspose w f₁ (conjugateTranspose w g₁ α)) =
        twistedTransposeCokernelMk w d (conjugateTranspose w (LinearMap.id - g₁.comp f₁) α)
      simp [conjugateTranspose_sub, conjugateTranspose_comp]
    rw [heq]
    exact factorsThroughProjective_twistedTransposeCokernelMap_of_factor w
      hd.linearMap_comp_eq_zero hd hp hgf _ _
      (by
        ext x
        have h1 : p (g₀ (f₀ x)) = g (q (f₀ x)) := LinearMap.congr_fun hg₀ (f₀ x)
        have h2 : q (f₀ x) = f (p x) := LinearMap.congr_fun hf₀ x
        simp [h1, h2]) hsq
  · have hsq : (LinearMap.id - f₀.comp g₀).comp d' = d'.comp (LinearMap.id - f₁.comp g₁) := by
      ext x
      have h1 : g₀ (d' x) = d (g₁ x) := LinearMap.congr_fun hg₁ x
      have h2 : f₀ (d (g₁ x)) = d' (f₁ (g₁ x)) := LinearMap.congr_fun hf₁ (g₁ x)
      simp [h1, h2]
    have heq : LinearMap.id -
        (twistedTransposeCokernelMap w g₀ g₁ hg₁).comp (twistedTransposeCokernelMap w f₀ f₁ hf₁) =
        twistedTransposeCokernelMap w (LinearMap.id - f₀.comp g₀)
          (LinearMap.id - f₁.comp g₁) hsq := by
      refine Submodule.linearMap_qext _ <| LinearMap.ext fun β ↦ ?_
      change twistedTransposeCokernelMk w d' β -
          twistedTransposeCokernelMk w d' (conjugateTranspose w g₁ (conjugateTranspose w f₁ β)) =
        twistedTransposeCokernelMk w d' (conjugateTranspose w (LinearMap.id - f₁.comp g₁) β)
      simp [conjugateTranspose_sub, conjugateTranspose_comp]
    rw [heq]
    exact factorsThroughProjective_twistedTransposeCokernelMap_of_factor w
      hd'.linearMap_comp_eq_zero hd' hq hfg _ _
      (by
        ext x
        have h1 : q (f₀ (g₀ x)) = f (p (g₀ x)) := LinearMap.congr_fun hf₀ (g₀ x)
        have h2 : p (g₀ x) = g (q x) := LinearMap.congr_fun hg₀ x
        simp [h1, h2]) hsq

end TransposeCokernel

section DualCochainQuotient

universe u v₁ v₂

variable {R : Type v₁} {G : Type v₂} [CommRing R] [Group G]

/-- The degree-$(q+1)$ dual cochain quotient $F^{q+1}(C_*) = D_w(\partial_{q+1,q}) =
C_{q+1}^\dagger / \mathrm{im}(\delta^q)$ of `C : ChainComplex (ModuleCat (MonoidAlgebra R G)) ℕ`. -/
abbrev dualCochainQuotient (w : G →* Rˣ)
    (C : ChainComplex (ModuleCat.{u} (MonoidAlgebra R G)) ℕ) (q : ℕ) : Type (max u v₁ v₂) :=
  twistedTransposeCokernel w (C.d (q + 1) q).hom

/-- Canonical quotient map `C_{q+1}^\dagger →ₗ[R[G]] F^{q+1}(C_*)`. -/
def dualCochainQuotientMk (w : G →* Rˣ)
    (C : ChainComplex (ModuleCat.{u} (MonoidAlgebra R G)) ℕ) (q : ℕ) :
    ConjugateDual w (C.X (q + 1)) →ₗ[MonoidAlgebra R G] dualCochainQuotient w C q :=
  twistedTransposeCokernelMk w (C.d (q + 1) q).hom

/-- Definitional unfolding of `MonoidAlgebra.dualCochainQuotientMk`. -/
theorem dualCochainQuotientMk_def (w : G →* Rˣ)
    (C : ChainComplex (ModuleCat.{u} (MonoidAlgebra R G)) ℕ) (q : ℕ) :
    dualCochainQuotientMk w C q = twistedTransposeCokernelMk w (C.d (q + 1) q).hom := rfl

/-- `dualCochainQuotientMk w C q` annihilates coboundaries
`conjugateTranspose w (C.d (q + 1) q).hom ψ`. -/
@[simp, grind =] theorem dualCochainQuotientMk_conjugateTranspose_d (w : G →* Rˣ)
    (C : ChainComplex (ModuleCat.{u} (MonoidAlgebra R G)) ℕ) (q : ℕ)
    (ψ : ConjugateDual w (C.X q)) :
    dualCochainQuotientMk w C q (conjugateTranspose w (C.d (q + 1) q).hom ψ) = 0 :=
  twistedTransposeCokernelMk_conjugateTranspose w (C.d (q + 1) q).hom ψ

/-- Descending coboundary $\bar{\delta}^{q+1} : F^{q+1}(C_*) →ₗ[R[G]] C_{q+2}^\dagger$. -/
def dualCochainCoboundary (w : G →* Rˣ)
    (C : ChainComplex (ModuleCat.{u} (MonoidAlgebra R G)) ℕ) (q : ℕ) :
    dualCochainQuotient w C q →ₗ[MonoidAlgebra R G] ConjugateDual w (C.X (q + 2)) :=
  Submodule.liftQ (LinearMap.range (conjugateTranspose w (C.d (q + 1) q).hom))
    (conjugateTranspose w (C.d (q + 2) (q + 1)).hom) (by
      rintro _ ⟨ψ, rfl⟩
      have hd0 : (C.d (q + 1) q).hom.comp (C.d (q + 2) (q + 1)).hom = 0 := by
        rw [← ModuleCat.hom_comp, C.d_comp_d, ModuleCat.hom_zero]
      rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← conjugateTranspose_comp, hd0,
        conjugateTranspose_zero, LinearMap.zero_apply])

/-- Evaluation of `dualCochainCoboundary w C q` on a quotient class. -/
@[simp, grind =] theorem dualCochainCoboundary_mk (w : G →* Rˣ)
    (C : ChainComplex (ModuleCat.{u} (MonoidAlgebra R G)) ℕ) (q : ℕ)
    (α : ConjugateDual w (C.X (q + 1))) :
    dualCochainCoboundary w C q (dualCochainQuotientMk w C q α) =
      conjugateTranspose w (C.d (q + 2) (q + 1)).hom α := rfl

/-- Contravariant map `F^{q+1}(D_*) →ₗ[R[G]] F^{q+1}(C_*)` induced by a chain map `φ : C ⟶ D`. -/
def dualCochainQuotientMap (w : G →* Rˣ)
    {C D : ChainComplex (ModuleCat.{u} (MonoidAlgebra R G)) ℕ} (φ : C ⟶ D) (q : ℕ) :
    dualCochainQuotient w D q →ₗ[MonoidAlgebra R G] dualCochainQuotient w C q :=
  twistedTransposeCokernelMap w (φ.f q).hom (φ.f (q + 1)).hom (by
    rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, φ.comm])

/-- Evaluation of `dualCochainQuotientMap w φ q` on a quotient class. -/
@[simp, grind =] theorem dualCochainQuotientMap_mk (w : G →* Rˣ)
    {C D : ChainComplex (ModuleCat.{u} (MonoidAlgebra R G)) ℕ} (φ : C ⟶ D) (q : ℕ)
    (α : ConjugateDual w (D.X (q + 1))) :
    dualCochainQuotientMap w φ q (dualCochainQuotientMk w D q α) =
      dualCochainQuotientMk w C q (conjugateTranspose w (φ.f (q + 1)).hom α) := rfl

/-- `dualCochainQuotientMap` sends the identity chain map to `LinearMap.id`. -/
@[simp, grind =] theorem dualCochainQuotientMap_id (w : G →* Rˣ)
    (C : ChainComplex (ModuleCat.{u} (MonoidAlgebra R G)) ℕ) (q : ℕ) :
    dualCochainQuotientMap w (𝟙 C) q = LinearMap.id :=
  Submodule.linearMap_qext _ <| LinearMap.ext fun α ↦ by
    change dualCochainQuotientMk w C q
        (conjugateTranspose w (HomologicalComplex.Hom.f (𝟙 C) (q + 1)).hom α) =
      dualCochainQuotientMk w C q α
    simp

/-- Contravariant functoriality of `dualCochainQuotientMap` under composition of chain maps. -/
@[simp, grind =] theorem dualCochainQuotientMap_comp (w : G →* Rˣ)
    {C D E : ChainComplex (ModuleCat.{u} (MonoidAlgebra R G)) ℕ}
    (φ : C ⟶ D) (ψ : D ⟶ E) (q : ℕ) :
    dualCochainQuotientMap w (φ ≫ ψ) q =
      (dualCochainQuotientMap w φ q).comp (dualCochainQuotientMap w ψ q) :=
  Submodule.linearMap_qext _ <| LinearMap.ext fun α ↦ by
    change dualCochainQuotientMk w C q (conjugateTranspose w ((φ ≫ ψ).f (q + 1)).hom α) =
      dualCochainQuotientMk w C q
        (conjugateTranspose w (φ.f (q + 1)).hom (conjugateTranspose w (ψ.f (q + 1)).hom α))
    simp

/-- `dualCochainQuotientMap` sends the zero chain map to zero. -/
@[simp, grind =] theorem dualCochainQuotientMap_zero (w : G →* Rˣ)
    (C D : ChainComplex (ModuleCat.{u} (MonoidAlgebra R G)) ℕ) (q : ℕ) :
    dualCochainQuotientMap w (0 : C ⟶ D) q = 0 :=
  Submodule.linearMap_qext _ <| LinearMap.ext fun α ↦ by
    change dualCochainQuotientMk w C q (conjugateTranspose w 0 α) = 0; simp

/-- `dualCochainQuotientMap` is additive in the chain map. -/
@[simp, grind =] theorem dualCochainQuotientMap_add (w : G →* Rˣ)
    {C D : ChainComplex (ModuleCat.{u} (MonoidAlgebra R G)) ℕ} (φ ψ : C ⟶ D) (q : ℕ) :
    dualCochainQuotientMap w (φ + ψ) q =
      dualCochainQuotientMap w φ q + dualCochainQuotientMap w ψ q :=
  Submodule.linearMap_qext _ <| LinearMap.ext fun α ↦ by
    change dualCochainQuotientMk w C q
        (conjugateTranspose w ((φ.f (q + 1)).hom + (ψ.f (q + 1)).hom) α) =
      dualCochainQuotientMk w C q (conjugateTranspose w (φ.f (q + 1)).hom α) +
        dualCochainQuotientMk w C q (conjugateTranspose w (ψ.f (q + 1)).hom α)
    rw [conjugateTranspose_add, LinearMap.add_apply, map_add]

/-- Biproduct decomposition `F^{q+1}(C ⊞ D) ≃ₗ[R[G]] F^{q+1}(C) × F^{q+1}(D)`. -/
def dualCochainQuotientBiprodEquiv (w : G →* Rˣ)
    (C D : ChainComplex (ModuleCat.{u} (MonoidAlgebra R G)) ℕ) (q : ℕ) :
    dualCochainQuotient w (C ⊞ D) q ≃ₗ[MonoidAlgebra R G]
      dualCochainQuotient w C q × dualCochainQuotient w D q :=
  LinearEquiv.ofLinearMap
    ((dualCochainQuotientMap w biprod.inl q).prod (dualCochainQuotientMap w biprod.inr q))
    ((dualCochainQuotientMap w biprod.fst q).coprod (dualCochainQuotientMap w biprod.snd q))
    (LinearMap.ext fun ⟨x, y⟩ ↦ by
      ext <;> simp [← LinearMap.comp_apply, ← dualCochainQuotientMap_comp])
    (LinearMap.ext fun z ↦ by
      change dualCochainQuotientMap w biprod.fst q (dualCochainQuotientMap w biprod.inl q z) +
          dualCochainQuotientMap w biprod.snd q (dualCochainQuotientMap w biprod.inr q z) = z
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← dualCochainQuotientMap_comp,
        ← dualCochainQuotientMap_comp, ← LinearMap.add_apply, ← dualCochainQuotientMap_add,
        biprod.total, dualCochainQuotientMap_id, LinearMap.id_apply])

/-- Forward evaluation of `dualCochainQuotientBiprodEquiv w C D q`. -/
@[simp, grind =] theorem dualCochainQuotientBiprodEquiv_apply (w : G →* Rˣ)
    (C D : ChainComplex (ModuleCat.{u} (MonoidAlgebra R G)) ℕ) (q : ℕ)
    (z : dualCochainQuotient w (C ⊞ D) q) :
    dualCochainQuotientBiprodEquiv w C D q z =
      (dualCochainQuotientMap w biprod.inl q z, dualCochainQuotientMap w biprod.inr q z) := rfl

/-- Inverse evaluation of `dualCochainQuotientBiprodEquiv w C D q`. -/
@[simp, grind =] theorem dualCochainQuotientBiprodEquiv_symm_apply (w : G →* Rˣ)
    (C D : ChainComplex (ModuleCat.{u} (MonoidAlgebra R G)) ℕ) (q : ℕ)
    (p : dualCochainQuotient w C q × dualCochainQuotient w D q) :
    (dualCochainQuotientBiprodEquiv w C D q).symm p =
      dualCochainQuotientMap w biprod.fst q p.1 + dualCochainQuotientMap w biprod.snd q p.2 := rfl

/-- **Chain-Homotopy Invariance**: if `H : Homotopy φ ψ` and `C.X (q + 1)` is finitely generated
projective over `R[G]`, then `dualCochainQuotientMap w φ q - dualCochainQuotientMap w ψ q` factors
through the projective module `ConjugateDual w (C.X (q + 1))`. -/
theorem factorsThroughProjective_dualCochainQuotientMap_sub_of_homotopy (w : G →* Rˣ)
    {C D : ChainComplex (ModuleCat.{u} (MonoidAlgebra R G)) ℕ} {φ ψ : C ⟶ D}
    (H : Homotopy φ ψ) (q : ℕ)
    [Module.Finite (MonoidAlgebra R G) (C.X (q + 1))]
    [Module.Projective (MonoidAlgebra R G) (C.X (q + 1))] :
    PaperLib.LinearMap.FactorsThroughProjective
      (dualCochainQuotientMap w φ q - dualCochainQuotientMap w ψ q) := by
  let g : dualCochainQuotient w D q →ₗ[MonoidAlgebra R G] ConjugateDual w (C.X (q + 1)) :=
    (conjugateTranspose w (H.hom (q + 1) (q + 2)).hom).comp (dualCochainCoboundary w D q)
  have hcomm : (φ.f (q + 1)).hom - (ψ.f (q + 1)).hom =
      (H.hom q (q + 1)).hom.comp (C.d (q + 1) q).hom +
        (D.d (q + 2) (q + 1)).hom.comp (H.hom (q + 1) (q + 2)).hom := by
    have hc := H.comm (q + 1)
    rw [dNext_eq H.hom (by simp : (ComplexShape.down ℕ).Rel (q + 1) q),
      prevD_eq H.hom (by simp : (ComplexShape.down ℕ).Rel (q + 2) (q + 1))] at hc
    rw [hc, ModuleCat.hom_add, ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_comp,
      add_sub_cancel_right]
  have heq : dualCochainQuotientMap w φ q - dualCochainQuotientMap w ψ q =
      (dualCochainQuotientMk w C q).comp g := by
    refine Submodule.linearMap_qext _ <| LinearMap.ext fun α ↦ ?_
    change dualCochainQuotientMk w C q (conjugateTranspose w (φ.f (q + 1)).hom α) -
        dualCochainQuotientMk w C q (conjugateTranspose w (ψ.f (q + 1)).hom α) =
      dualCochainQuotientMk w C q
        (conjugateTranspose w (H.hom (q + 1) (q + 2)).hom (conjugateTranspose w _ α))
    rw [← map_sub, ← LinearMap.sub_apply, ← conjugateTranspose_sub, hcomm, conjugateTranspose_add,
      conjugateTranspose_comp, conjugateTranspose_comp]
    simp
  exact heq ▸
    PaperLib.LinearMap.FactorsThroughProjective.of_comp g (dualCochainQuotientMk w C q)

/-- **HomotopyEquiv Invariance**: any `HomotopyEquiv C D` between complexes with finitely generated
projective degree-`(q + 1)` modules induces a projective homotopy equivalence on `F^{q+1}`. -/
theorem isProjectiveHomotopyEquiv_dualCochainQuotientMap_of_homotopyEquiv (w : G →* Rˣ)
    {C D : ChainComplex (ModuleCat.{u} (MonoidAlgebra R G)) ℕ} (e : HomotopyEquiv C D) (q : ℕ)
    [Module.Finite (MonoidAlgebra R G) (C.X (q + 1))]
    [Module.Projective (MonoidAlgebra R G) (C.X (q + 1))]
    [Module.Finite (MonoidAlgebra R G) (D.X (q + 1))]
    [Module.Projective (MonoidAlgebra R G) (D.X (q + 1))] :
    PaperLib.LinearMap.IsProjectiveHomotopyEquiv (dualCochainQuotientMap w e.hom q) :=
  (PaperLib.LinearMap.isProjectiveHomotopyEquiv_def _).mpr
    ⟨dualCochainQuotientMap w e.inv q,
      dualCochainQuotientMap_id w D q ▸ dualCochainQuotientMap_comp w e.inv e.hom q ▸
        factorsThroughProjective_dualCochainQuotientMap_sub_of_homotopy w e.homotopyInvHomId.symm q,
      dualCochainQuotientMap_id w C q ▸ dualCochainQuotientMap_comp w e.hom e.inv q ▸
        factorsThroughProjective_dualCochainQuotientMap_sub_of_homotopy w e.homotopyHomInvId.symm q⟩

/-- Module-level corollary: `HomotopyEquiv C D` implies
`PaperLib.Module.IsProjectiveHomotopyEquiv` between `dualCochainQuotient w D q` and
`dualCochainQuotient w C q`. -/
theorem isProjectiveHomotopyEquiv_dualCochainQuotient_of_homotopyEquiv (w : G →* Rˣ)
    {C D : ChainComplex (ModuleCat.{u} (MonoidAlgebra R G)) ℕ} (e : HomotopyEquiv C D) (q : ℕ)
    [Module.Finite (MonoidAlgebra R G) (C.X (q + 1))]
    [Module.Projective (MonoidAlgebra R G) (C.X (q + 1))]
    [Module.Finite (MonoidAlgebra R G) (D.X (q + 1))]
    [Module.Projective (MonoidAlgebra R G) (D.X (q + 1))] :
    PaperLib.Module.IsProjectiveHomotopyEquiv (MonoidAlgebra R G)
      (dualCochainQuotient w D q) (dualCochainQuotient w C q) :=
  (PaperLib.Module.isProjectiveHomotopyEquiv_def _ _ _).mpr
    ⟨_, isProjectiveHomotopyEquiv_dualCochainQuotientMap_of_homotopyEquiv w e q⟩

end DualCochainQuotient

section NontrivialWitnesses

/-- Non-vacuity and separation witness for `PaperLib.Module.IsProjectiveHomotopyEquiv` and
`MonoidAlgebra.dualCochainQuotient` over `ℤ[C₂]` (`G = Multiplicative (ZMod 2)`): exhibits a chain
complex `C` with finitely generated free terms whose `F^1(C)` is `[Nontrivial]` and non-projective,
so `HomotopyEquiv.refl C` induces a projective homotopy equivalence whereas `0` does not. -/
theorem exists_nontrivial_dualCochainQuotient_homotopyEquiv_and_not_zero :
    let Λ := MonoidAlgebra ℤ (Multiplicative (ZMod 2))
    ∃ C : ChainComplex (ModuleCat.{0} Λ) ℕ,
      Nontrivial (dualCochainQuotient (1 : Multiplicative (ZMod 2) →* ℤˣ) C 0) ∧
      ¬ Module.Projective Λ (dualCochainQuotient (1 : Multiplicative (ZMod 2) →* ℤˣ) C 0) ∧
      (∀ n, Module.Free Λ (C.X n) ∧ Module.Finite Λ (C.X n) ∧ Module.Projective Λ (C.X n)) ∧
      PaperLib.LinearMap.IsProjectiveHomotopyEquiv
        (dualCochainQuotientMap (1 : Multiplicative (ZMod 2) →* ℤˣ)
          (HomotopyEquiv.refl C).hom 0) ∧
      ¬ PaperLib.LinearMap.IsProjectiveHomotopyEquiv
          (0 : dualCochainQuotient (1 : Multiplicative (ZMod 2) →* ℤˣ) C 0 →ₗ[Λ]
            dualCochainQuotient (1 : Multiplicative (ZMod 2) →* ℤˣ) C 0) := by
  let G := Multiplicative (ZMod 2)
  let Λ := MonoidAlgebra ℤ G
  let u : Λ := single (Multiplicative.ofAdd 1) 1 + 1
  let dMor : ModuleCat.of Λ Λ ⟶ ModuleCat.of Λ Λ := ModuleCat.ofHom (LinearMap.mulRight Λ u)
  let C : ChainComplex (ModuleCat.{0} Λ) ℕ := ChainComplex.of (fun _ ↦ ModuleCat.of Λ Λ)
    (fun n ↦ if n = 0 then dMor else 0) (fun n ↦ by rcases n with _ | n <;> simp)
  have hX (n : ℕ) :
      Module.Free Λ (C.X n) ∧ Module.Finite Λ (C.X n) ∧ Module.Projective Λ (C.X n) :=
    ⟨inferInstanceAs (Module.Free Λ Λ), inferInstanceAs (Module.Finite Λ Λ),
      inferInstanceAs (Module.Projective Λ Λ)⟩
  have hd0 : (C.d 1 0).hom = LinearMap.mulRight Λ u := by
    change (if (0 : ℕ) = 0 then dMor else 0).hom = _
    simp [dMor]
  have hubar : twistedInvolution (1 : G →* ℤˣ) u = u := by
    have hσ : (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ = Multiplicative.ofAdd 1 := by decide
    simp [u, hσ]
  have haug_u : MonoidAlgebra.augmentation ℤ G u = 2 := by simp [u]
  have hnot_proj : ¬ Module.Projective Λ (dualCochainQuotient (1 : G →* ℤˣ) C 0) := by
    intro hproj
    let qMap := dualCochainQuotientMk (1 : G →* ℤˣ) C 0
    have : Module.Projective Λ (dualCochainQuotient (1 : G →* ℤˣ) C 0) := hproj
    obtain ⟨s, hs⟩ := Module.projective_lifting_property qMap LinearMap.id
      (Submodule.mkQ_surjective _)
    let α₁ : ConjugateDual (1 : G →* ℤˣ) Λ := (conjugateDualSelfEquiv 1).symm 1
    let e : Λ := conjugateDualSelfEquiv 1 (s (qMap α₁))
    have hu_ann : u • qMap α₁ = 0 := by
      rw [← map_smul]; refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨α₁, ?_⟩
      refine ConjugateDual.ext fun x ↦ ?_
      rw [conjugateTranspose_apply, ConjugateDual.smul_apply,
        show (C.d 1 0).hom x = x * u from LinearMap.congr_fun hd0 x, hubar]
      change (x * u) * twistedInvolution 1 1 = (x * twistedInvolution 1 1) * u
      simp
    have hue0 : u * e = 0 := by
      have hse := s.map_smul u (qMap α₁); rw [hu_ann, map_zero] at hse
      simpa [e] using congrArg (conjugateDualSelfEquiv 1) hse.symm
    have haug_e : MonoidAlgebra.augmentation ℤ G e = 0 := by
      have h := congrArg (MonoidAlgebra.augmentation ℤ G) hue0
      rw [map_mul, haug_u, map_zero] at h; omega
    obtain ⟨ψ, hψ⟩ : s (qMap α₁) - α₁ ∈ LinearMap.range (conjugateTranspose 1 (C.d 1 0).hom) := by
      rw [← Submodule.Quotient.eq]; exact LinearMap.congr_fun hs (qMap α₁)
    have he1 : e - 1 = conjugateDualSelfEquiv 1 ψ * u := by
      have h1 := congrArg (conjugateDualSelfEquiv 1) hψ.symm
      rw [map_sub] at h1
      have hα₁ : conjugateDualSelfEquiv 1 α₁ = 1 := LinearEquiv.apply_symm_apply _ 1
      have hψu : conjugateDualSelfEquiv 1 (conjugateTranspose 1 (C.d 1 0).hom ψ) =
          conjugateDualSelfEquiv 1 ψ * u := by
        rw [conjugateDualSelfEquiv_apply, conjugateDualSelfEquiv_apply, conjugateTranspose_apply,
          show (C.d 1 0).hom (1 : Λ) = u from by simpa using LinearMap.congr_fun hd0 1,
          show (u : Λ) = u • (1 : Λ) by simp, ConjugateDual.map_smul, twistedInvolution_mul, hubar]
        simp
      rwa [hα₁, hψu] at h1
    have hpar := congrArg (MonoidAlgebra.augmentation ℤ G) he1
    rw [map_sub, map_one, map_mul, haug_e, haug_u] at hpar; omega
  have hnt : Nontrivial (dualCochainQuotient (1 : G →* ℤˣ) C 0) := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    exact hnot_proj (Module.Projective.of_split (0 : _ →ₗ[Λ] Λ) 0
      (LinearMap.ext fun _ ↦ Subsingleton.elim _ _))
  refine ⟨C, hnt, hnot_proj, hX, ?_, ?_⟩
  · have := (hX 1).2.1; have := (hX 1).2.2
    exact isProjectiveHomotopyEquiv_dualCochainQuotientMap_of_homotopyEquiv 1 (.refl C) 0
  · intro h0
    rcases (PaperLib.LinearMap.isProjectiveHomotopyEquiv_def _).mp h0 with ⟨g, h₁, _⟩
    rw [LinearMap.comp_zero, sub_zero, PaperLib.LinearMap.factorsThroughProjective_id_iff] at h₁
    exact hnot_proj h₁

end NontrivialWitnesses

end MonoidAlgebra

end TransposeAndDualCochain
