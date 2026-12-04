module

public import PaperLib.Algebra.Quandle.Symmetric.Duality
public import PaperLib.Algebra.Quandle.Subrack
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.Group
import Mathlib.Tactic.Abel

/-!
# Canonical Automorphisms, Twist Racks, GL-Racks, Legendrian Racks, and Centers

Develops `Rack.canonicalAut` ($\theta_R(x) = x \triangleright x$), kink-involutory racks, rack
twisting, GL-structures, GL-racks, Legendrian racks ($\theta_R = u^{-2}$), bundled categories and
full subcategories, direct proofs of $\mathrm{End}(\mathrm{id}_{\mathsf{Rack}}) \simeq \mathbb{Z}$
and $\mathrm{End}(\mathrm{id}_{\mathsf{SymKei}}) \simeq \mathbb{Z}/2\mathbb{Z}$, and category
isomorphisms linking Legendrian racks, racks, GL-quandles, kink-involutory racks, involutory
racks, and symmetric keis.

## Main declarations
- `Rack.canonicalAut`, `Rack.IsKinkInvolutory`, `Rack.medial_iff_act_shelfHom`, `Rack.twistRack`,
  `Rack.twistShelfEquiv`, `Rack.twistRack_twistRack`, `Rack.isInvolutory_twistRack_iff`,
  `Rack.medial_twistRack_iff`.
- `GLStructure`, `GLRack`, `GLRackHom`, `GLRackEquiv`, `GLRack.IsLegendrian`, `RackCat`,
  `SymmetricRackCat`, `GLRackCat`, and full subcategories (`InvRackCat`, `KinkInvRackCat`,
  `SymmetricKeiCat`, `LegendrianRackCat`, `GLQuandleCat`, medial variants).
- `centerRackCatMulEquiv`, `autRackCatMulEquiv`, `centerSymmetricKeiCatMulEquiv`,
  `autSymmetricKeiCatMulEquiv`, `centerInvRackCatMulEquiv`, `legendrianEquivRack`,
  `legendrianIsoRack`, `legendrianQuandleEquivKinkInvRack`, `legendrianKeiEquivInvRack`,
  `invInvGLEquivInvSymmetric`, `legendrianKeiEquivSymmetricKei`, `invRackEquivSymmetricKei`,
  `legendrianEquivGLQuandle`, `rackEquivGLQuandle`, and medial counterparts.
-/

public section
open scoped Quandles
universe u v w

/-! ### 1. Canonical Automorphism, Kink-Involutory Racks, and Mediality -/

namespace Rack
private theorem shelfEquiv_zpow_intertwine {R₁ R₂ : Type*} [Rack R₁] [Rack R₂] (f : R₁ → R₂)
    (a : R₁ ≃◃ R₁) (b : R₂ ≃◃ R₂) (h : ∀ x : R₁, f (a x) = b (f x)) (n : ℤ) (x : R₁) :
    f ((a ^ n) x) = (b ^ n) (f x) := by
  have hinv (y : R₁) : f (a⁻¹ y) = b⁻¹ (f y) :=
    b.injective <| by rw [← h, ShelfEquiv.apply_inv_self, ShelfEquiv.apply_inv_self]
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih => simp only [add_comm (k : ℤ) 1, zpow_add, zpow_one, ShelfEquiv.mul_apply, h, ih]
  | pred k ih => rw [show -(k : ℤ) - 1 = -1 + -(k : ℤ) by omega, zpow_add, zpow_neg_one,
      ShelfEquiv.mul_apply, hinv, ih, zpow_add, zpow_neg_one, ShelfEquiv.mul_apply]
/-- The canonical automorphism `θ_R : R ≃◃ R` given by `x ↦ x ◃ x`, with inverse `x ↦ x ◃⁻¹ x`. -/
def canonicalAut (R : Type*) [Rack R] : R ≃◃ R where
  toEquiv := selfApplyEquiv R
  map_act' := by change ∀ {x y : R}, (x ◃ y) ◃ (x ◃ y) = (x ◃ x) ◃ (y ◃ y); simp [← self_distrib]
/-- Evaluation of `Rack.canonicalAut R` is `x ↦ x ◃ x`. -/
@[simp, grind =] theorem canonicalAut_apply {R : Type*} [Rack R] (x : R) :
    canonicalAut R x = x ◃ x := by rfl
/-- Evaluation of `(Rack.canonicalAut R).symm` is `x ↦ x ◃⁻¹ x`. -/
@[simp, grind =] theorem canonicalAut_symm_apply {R : Type*} [Rack R] (x : R) :
    (canonicalAut R).symm x = x ◃⁻¹ x := by rfl
/-- Evaluation of `(Rack.canonicalAut R)⁻¹` is `x ↦ x ◃⁻¹ x`. -/
theorem canonicalAut_inv_apply {R : Type*} [Rack R] (x : R) :
    (canonicalAut R)⁻¹ x = x ◃⁻¹ x := by rfl
/-- Every rack homomorphism `f : R₁ →◃ R₂` intertwines the canonical automorphisms. -/
theorem canonicalAut_natural {R₁ R₂ : Type*} [Rack R₁] [Rack R₂] (f : R₁ →◃ R₂) (x : R₁) :
    f (canonicalAut R₁ x) = canonicalAut R₂ (f x) := f.map_selfApplyEquiv x
/-- Every rack homomorphism `f : R₁ →◃ R₂` intertwines all integer powers of `canonicalAut`. -/
theorem canonicalAut_zpow_natural {R₁ R₂ : Type*} [Rack R₁] [Rack R₂]
    (f : R₁ →◃ R₂) (n : ℤ) (x : R₁) :
    f ((canonicalAut R₁ ^ n) x) = (canonicalAut R₂ ^ n) (f x) :=
  shelfEquiv_zpow_intertwine f (canonicalAut R₁) (canonicalAut R₂) (canonicalAut_natural f) n x
/-- The canonical automorphism commutes with all left actions: `θ_R (x ◃ y) = x ◃ θ_R y`. -/
theorem canonicalAut_act_comm (R : Type*) [Rack R] (x y : R) :
    canonicalAut R (x ◃ y) = x ◃ canonicalAut R y := Shelf.self_distrib.symm
/-- Left-acting by `θ_R x` coincides with left-acting by `x`: `θ_R x ◃ y = x ◃ y`. -/
theorem canonicalAut_act_left (R : Type*) [Rack R] (x y : R) :
    canonicalAut R x ◃ y = x ◃ y := self_act_act_eq
/-- Every integer power of `canonicalAut R` commutes with all left actions. -/
theorem canonicalAut_zpow_act_comm (R : Type*) [Rack R] (n : ℤ) (x y : R) :
    (canonicalAut R ^ n) (x ◃ y) = x ◃ (canonicalAut R ^ n) y :=
  (shelfEquiv_zpow_intertwine (x ◃ ·) (canonicalAut R) (canonicalAut R)
    (fun z ↦ (canonicalAut_act_comm R x z).symm) n y).symm
/-- Left-acting by `(canonicalAut R ^ n) x` coincides with left-acting by `x`. -/
theorem canonicalAut_zpow_act_left (R : Type*) [Rack R] (n : ℤ) (x y : R) :
    (canonicalAut R ^ n) x ◃ y = x ◃ y := by
  have h := canonicalAut_zpow_act_comm R n x ((canonicalAut R ^ n)⁻¹ y)
  rwa [(canonicalAut R ^ n).map_act, ShelfEquiv.apply_inv_self] at h
/-- The canonical automorphism `canonicalAut R` lies in the center of `R ≃◃ R`. -/
theorem commute_canonicalAut (R : Type*) [Rack R] (φ : R ≃◃ R) : Commute φ (canonicalAut R) :=
  ShelfEquiv.ext fun x ↦ canonicalAut_natural φ.toShelfHom x
/-- A rack `Q` is a quandle (`∀ x : Q, x ◃ x = x`) iff `Rack.canonicalAut Q = 1`. -/
theorem isQuandle_iff_canonicalAut_eq_one {Q : Type*} [Rack Q] :
    (∀ x : Q, x ◃ x = x) ↔ canonicalAut Q = 1 := by rw [ShelfEquiv.ext_iff]; rfl
/-- A rack `R` is kink-involutory if `canonicalAut R ^ 2 = 1`. -/
def IsKinkInvolutory (R : Type*) [Rack R] : Prop := canonicalAut R ^ 2 = 1
/-- Definitional unfolding of `Rack.IsKinkInvolutory`. -/
theorem isKinkInvolutory_def (R : Type*) [Rack R] :
    IsKinkInvolutory R = (canonicalAut R ^ 2 = 1) := by rfl
/-- Characterization of `Rack.IsKinkInvolutory R`. -/
@[simp, grind =] theorem isKinkInvolutory_iff (R : Type*) [Rack R] :
    IsKinkInvolutory R ↔ canonicalAut R ^ 2 = 1 := Iff.rfl
/-- Elementwise characterization of `Rack.IsKinkInvolutory R`. -/
theorem isKinkInvolutory_iff_forall (R : Type*) [Rack R] :
    IsKinkInvolutory R ↔ ∀ x : R, (x ◃ x) ◃ (x ◃ x) = x := by
  simp [isKinkInvolutory_iff, sq, ShelfEquiv.ext_iff]
/-- A rack `R` is kink-involutory iff `x ◃ x = x ◃⁻¹ x` for all `x : R`. -/
theorem isKinkInvolutory_iff_act_eq_invAct (R : Type*) [Rack R] :
    IsKinkInvolutory R ↔ ∀ x : R, x ◃ x = x ◃⁻¹ x :=
  (isKinkInvolutory_iff_forall R).trans
    ⟨fun h x ↦ (left_cancel x).mp (by rw [act_invAct_eq, ← self_act_act_eq, h x]),
     fun h x ↦ by rw [self_act_act_eq, h x, act_invAct_eq]⟩
/-- Kink-involutivity is invariant under rack isomorphism. -/
theorem isKinkInvolutory_congr {R₁ R₂ : Type*} [Rack R₁] [Rack R₂] (e : R₁ ≃◃ R₂) :
    IsKinkInvolutory R₁ ↔ IsKinkInvolutory R₂ := by
  simp only [isKinkInvolutory_iff_forall]
  exact ⟨fun h y ↦ e.symm.injective <| by simpa using h (e.symm y),
    fun h x ↦ e.injective <| by simpa using h (e x)⟩
/-- Every involutory rack is kink-involutory. -/
theorem IsInvolutory.isKinkInvolutory {R : Type*} [Rack R] (h : IsInvolutory R) :
    IsKinkInvolutory R :=
  (isKinkInvolutory_iff_forall R).mpr fun x ↦ by rw [self_act_act_eq, h x x]
/-- Every rack satisfying the quandle law `∀ x, x ◃ x = x` is kink-involutory. -/
theorem isKinkInvolutory_of_quandle {Q : Type*} [Rack Q] (h : ∀ x : Q, x ◃ x = x) :
    IsKinkInvolutory Q := (isKinkInvolutory_iff_forall Q).mpr fun x ↦ by simp [h]
/-- Every quandle is kink-involutory. -/
theorem isKinkInvolutory_quandle (Q : Type*) [Quandle Q] : IsKinkInvolutory Q :=
  isKinkInvolutory_of_quandle fun _ ↦ Quandle.fix
/-- Mediality of `R` is equivalent to `(x, y) ↦ y ◃ x` being a shelf homomorphism. -/
theorem medial_iff_act_shelfHom (R : Type*) [Shelf R] :
    Shelf.Medial R ↔ ∃ f : R × R →◃ R, ∀ p : R × R, f p = p.2 ◃ p.1 :=
  ⟨fun h ↦ ⟨⟨fun p ↦ p.2 ◃ p.1, fun {p q} ↦ h.medial p.2 q.2 p.1 q.1⟩, fun _ ↦ rfl⟩,
   fun ⟨f, hf⟩ ↦ ⟨fun x y z w ↦ by simpa [hf] using f.map_act (x := (z, x)) (y := (w, y))⟩⟩

/-! ### 2. Twist Rack Construction -/

/-- Extensionality for `Rack` structures sharing the same carrier type `R`. -/
theorem rack_ext {R : Type u} {r₁ r₂ : Rack R}
    (h : ∀ x y : R, @Shelf.act R r₁.toShelf x y = @Shelf.act R r₂.toShelf x y) : r₁ = r₂ := by
  have hact : r₁.toShelf.act = r₂.toShelf.act := funext₂ h
  have hinv : r₁.invAct = r₂.invAct := funext₂ fun x y ↦
    ((r₁.right_inv x y ▸ congrArg (r₂.invAct x) (h x _)).trans (r₂.left_inv x _)).symm
  cases r₁; cases r₂; rename_i s₁ _ _ _ s₂ _ _ _; cases s₁; cases s₂
  dsimp at hact hinv; cases hact; cases hinv; rfl
section CentralAut
variable {R : Type*} [Rack R] (φ : R ≃◃ R)
private theorem act_left_of_comm_act (hφ : ∀ x y : R, φ (x ◃ y) = x ◃ φ y) (x y : R) :
    φ x ◃ y = x ◃ y := by
  have h := φ.map_act (x := x) (y := φ.symm y); rwa [hφ, φ.apply_symm_apply, eq_comm] at h
private theorem symm_comm_act_of_comm_act (hφ : ∀ x y : R, φ (x ◃ y) = x ◃ φ y) (x y : R) :
    φ.symm (x ◃ y) = x ◃ φ.symm y :=
  φ.injective <| by rw [φ.apply_symm_apply, hφ, φ.apply_symm_apply]
private theorem invAct_comm_of_comm_act (hφ : ∀ x y : R, φ (x ◃ y) = x ◃ φ y) (x y : R) :
    φ (x ◃⁻¹ y) = x ◃⁻¹ φ y := (left_cancel x).mp <| by rw [act_invAct_eq, ← hφ, act_invAct_eq]
private theorem zpow_comm_act_of_comm_act (hφ : ∀ x y : R, φ (x ◃ y) = x ◃ φ y)
    (n : ℤ) (x y : R) : (φ ^ n) (x ◃ y) = x ◃ (φ ^ n) y :=
  (shelfEquiv_zpow_intertwine (x ◃ ·) φ φ (fun z ↦ (hφ x z).symm) n y).symm
private theorem zpow_act_left_of_comm_act (hφ : ∀ x y : R, φ (x ◃ y) = x ◃ φ y)
    (n : ℤ) (x y : R) : (φ ^ n) x ◃ y = x ◃ y := by
  have h := zpow_comm_act_of_comm_act φ hφ n x ((φ ^ n)⁻¹ y)
  rwa [(φ ^ n).map_act, ShelfEquiv.apply_inv_self] at h
end CentralAut
/-- Twists a rack `(R, ◃)` by a shelf automorphism `φ : R ≃◃ R` satisfying
`∀ x y, φ (x ◃ y) = x ◃ φ y`, yielding a rack with operation `x ◃_φ y := φ (x ◃ y)`. -/
@[instance_reducible] def twistRack (R : Type u) [Rack R] (φ : R ≃◃ R)
    (hφ : ∀ x y : R, φ (x ◃ y) = x ◃ φ y) : Rack R where
  act x y := φ (x ◃ y)
  self_distrib := fun {x y z} ↦ by
    rw [act_left_of_comm_act φ hφ, ← hφ (x ◃ y), ← hφ x (y ◃ z), self_distrib]
  invAct x y := x ◃⁻¹ φ.symm y
  left_inv x y := by dsimp; rw [φ.symm_apply_apply, Rack.left_inv]
  right_inv x y := by dsimp; rw [Rack.right_inv, φ.apply_symm_apply]
/-- Forward operation of `Rack.twistRack R φ hφ`. -/
theorem twistRack_act (R : Type u) [Rack R] (φ : R ≃◃ R)
    (hφ : ∀ x y : R, φ (x ◃ y) = x ◃ φ y) (x y : R) :
    @Shelf.act R (twistRack R φ hφ).toShelf x y = φ (x ◃ y) := by rfl
/-- Inverse operation of `Rack.twistRack R φ hφ`. -/
theorem twistRack_invAct (R : Type u) [Rack R] (φ : R ≃◃ R)
    (hφ : ∀ x y : R, φ (x ◃ y) = x ◃ φ y) (x y : R) :
    @Rack.invAct R (twistRack R φ hφ) x y = x ◃⁻¹ φ.symm y := by rfl
/-- Twisting by `1 : R ≃◃ R` recovers the original rack structure. -/
theorem twistRack_one (R : Type u) [r : Rack R] :
    twistRack R (1 : R ≃◃ R) (fun _ _ ↦ rfl) = r := rack_ext fun _ _ ↦ rfl
/-- Lifts a commuting shelf automorphism `ψ : R ≃◃ R` to `twistRack R φ hφ`. -/
def twistShelfEquiv {R : Type u} [Rack R] (φ : R ≃◃ R)
    (hφ : ∀ x y : R, φ (x ◃ y) = x ◃ φ y) (ψ : R ≃◃ R) (hcomm : Commute φ ψ) :
    @ShelfEquiv R R (twistRack R φ hφ).toShelf (twistRack R φ hφ).toShelf :=
  @ShelfEquiv.mk R R (twistRack R φ hφ).toShelf (twistRack R φ hφ).toShelf ψ.toEquiv fun {x y} ↦
    by change ψ (φ (x ◃ y)) = φ (ψ x ◃ ψ y); rw [← ShelfEquiv.mul_apply, ← hcomm.eq]; simp
/-- Evaluation of `Rack.twistShelfEquiv`. -/
@[simp, grind =] theorem twistShelfEquiv_apply {R : Type u} [Rack R] (φ : R ≃◃ R)
    (hφ : ∀ x y : R, φ (x ◃ y) = x ◃ φ y) (ψ : R ≃◃ R) (hcomm : Commute φ ψ) (x : R) :
    @DFunLike.coe (@ShelfEquiv R R (twistRack R φ hφ).toShelf (twistRack R φ hφ).toShelf) R
      (fun _ ↦ R) _ (twistShelfEquiv φ hφ ψ hcomm) x = ψ x := by rfl
/-- Evaluation of `(Rack.twistShelfEquiv ...).symm`. -/
@[simp, grind =] theorem twistShelfEquiv_symm_apply {R : Type u} [Rack R] (φ : R ≃◃ R)
    (hφ : ∀ x y : R, φ (x ◃ y) = x ◃ φ y) (ψ : R ≃◃ R) (hcomm : Commute φ ψ) (x : R) :
    @DFunLike.coe (@ShelfEquiv R R (twistRack R φ hφ).toShelf (twistRack R φ hφ).toShelf) R
      (fun _ ↦ R) _ (@ShelfEquiv.symm R R (twistRack R φ hφ).toShelf
        (twistRack R φ hφ).toShelf (twistShelfEquiv φ hφ ψ hcomm)) x = ψ.symm x := by rfl
/-- Evaluation of integer powers of `Rack.twistShelfEquiv`. -/
theorem twistShelfEquiv_zpow_apply {R : Type u} [Rack R] (φ : R ≃◃ R)
    (hφ : ∀ x y : R, φ (x ◃ y) = x ◃ φ y) (ψ : R ≃◃ R) (hcomm : Commute φ ψ)
    (n : ℤ) (x : R) :
    @DFunLike.coe (@ShelfEquiv R R (twistRack R φ hφ).toShelf (twistRack R φ hφ).toShelf) R
      (fun _ ↦ R) _ (@HPow.hPow (@ShelfEquiv R R (twistRack R φ hφ).toShelf
        (twistRack R φ hφ).toShelf) ℤ _ _ (twistShelfEquiv φ hφ ψ hcomm) n) x = (ψ ^ n) x :=
  @shelfEquiv_zpow_intertwine R R (twistRack R φ hφ) _ _root_.id
    (twistShelfEquiv φ hφ ψ hcomm) ψ (fun _ ↦ rfl) n x
/-- Iterating `twistRack` by commuting centralizing automorphisms `φ`, `ψ` twists by `ψ * φ`. -/
theorem twistRack_twistRack {R : Type u} [Rack R] (φ : R ≃◃ R)
    (hφ : ∀ x y : R, φ (x ◃ y) = x ◃ φ y) (ψ : R ≃◃ R)
    (hψ : ∀ x y : R, ψ (x ◃ y) = x ◃ ψ y) (hcomm : Commute φ ψ) :
    @twistRack R (twistRack R φ hφ) (twistShelfEquiv φ hφ ψ hcomm) (fun x y ↦ by
      simp [twistShelfEquiv_apply, twistRack_act, ← ShelfEquiv.mul_apply, ← hcomm.eq, hψ]) =
      twistRack R (ψ * φ) (fun x y ↦ by simp only [ShelfEquiv.mul_apply, hφ, hψ]) :=
  rack_ext fun _ _ ↦ rfl
/-- Twisting by `φ` and then by `φ⁻¹` recovers the original rack structure. -/
theorem twistRack_twistRack_inv {R : Type u} [r : Rack R] (φ : R ≃◃ R)
    (hφ : ∀ x y : R, φ (x ◃ y) = x ◃ φ y) :
    @twistRack R (twistRack R φ hφ) (twistShelfEquiv φ hφ φ⁻¹ (Commute.refl φ).inv_right)
      (fun x y ↦ by
        rw [twistShelfEquiv_apply, twistRack_act, twistRack_act, twistShelfEquiv_apply,
          ShelfEquiv.inv_apply_self, hφ, ShelfEquiv.apply_inv_self]) = r :=
  rack_ext fun _ _ ↦ ShelfEquiv.inv_apply_self φ _
/-- The canonical automorphism of `twistRack R φ hφ` is `x ↦ φ (canonicalAut R x)`. -/
theorem canonicalAut_twistRack_apply {R : Type u} [Rack R] (φ : R ≃◃ R)
    (hφ : ∀ x y : R, φ (x ◃ y) = x ◃ φ y) (x : R) :
    @DFunLike.coe (@ShelfEquiv R R (twistRack R φ hφ).toShelf (twistRack R φ hφ).toShelf) R
      (fun _ ↦ R) _ (@canonicalAut R (twistRack R φ hφ)) x = φ (canonicalAut R x) := by rfl
/-- `twistRack R φ hφ` is involutory iff `(φ ^ 2) (x ◃ (x ◃ y)) = y` for all `x, y : R`. -/
theorem isInvolutory_twistRack_iff {R : Type u} [Rack R] (φ : R ≃◃ R)
    (hφ : ∀ x y : R, φ (x ◃ y) = x ◃ φ y) :
    @IsInvolutory R (twistRack R φ hφ) ↔ ∀ x y : R, (φ ^ 2) (x ◃ (x ◃ y)) = y :=
  (@isInvolutory_iff R (twistRack R φ hφ)).trans <| forall₂_congr fun x y ↦ by
    rw [twistRack_act, twistRack_act, ← hφ x (x ◃ y), ← ShelfEquiv.mul_apply, ← sq]
/-- When `φ ^ 2 = 1`, `twistRack R φ hφ` is involutory iff `R` is involutory. -/
theorem isInvolutory_twistRack_iff_of_sq_eq_one {R : Type u} [Rack R] (φ : R ≃◃ R)
    (hφ : ∀ x y : R, φ (x ◃ y) = x ◃ φ y) (hsq : φ ^ 2 = 1) :
    @IsInvolutory R (twistRack R φ hφ) ↔ IsInvolutory R := by
  rw [isInvolutory_twistRack_iff, hsq]; simp [isInvolutory_iff]
/-- Mediality (`Shelf.Medial`) is invariant under every rack twist `twistRack R φ hφ`. -/
theorem medial_twistRack_iff {R : Type u} [Rack R] (φ : R ≃◃ R)
    (hφ : ∀ x y : R, φ (x ◃ y) = x ◃ φ y) :
    @Shelf.Medial R (twistRack R φ hφ).toShelf ↔ Shelf.Medial R := by
  rw [@Shelf.medial_iff R (twistRack R φ hφ).toShelf, Shelf.medial_iff]
  refine ⟨fun h x y z w ↦ ?_, fun h x y z w ↦ ?_⟩
  · have h' := φ.injective (by simpa only [twistRack_act] using h x y z (φ.symm w))
    rwa [act_left_of_comm_act φ hφ, act_left_of_comm_act φ hφ, hφ, hφ, φ.apply_symm_apply] at h'
  · simp only [twistRack_act, act_left_of_comm_act φ hφ, hφ z w, hφ y w]
    exact congrArg φ (h x y z (φ w))
end Rack

/-! ### 3. GL-Structures, GL-Racks, and Legendrian Racks -/

/-- A GL-structure on a rack `R`: a rack automorphism `aut` commuting with all left actions. -/
@[ext] structure GLStructure (R : Type u) [Rack R] where
  /-- Distinguished rack automorphism. -/
  aut : R ≃◃ R
  /-- Compatibility `aut (x ◃ y) = x ◃ aut y`. -/
  comm_act : ∀ x y : R, aut (x ◃ y) = x ◃ aut y

namespace GLStructure
/-- Every rack `R` carries the canonical GL-structure given by `Rack.canonicalAut R`. -/
def canonical (R : Type u) [Rack R] : GLStructure R :=
  ⟨Rack.canonicalAut R, Rack.canonicalAut_act_comm R⟩
/-- Evaluation of `(GLStructure.canonical R).aut`. -/
@[simp, grind =] theorem canonical_aut (R : Type u) [Rack R] :
    (canonical R).aut = Rack.canonicalAut R := by rfl
section
variable {R : Type u} [Rack R]
/-- Left action invariance `s.aut x ◃ y = x ◃ y` for a `GLStructure`. -/
theorem comm_act_left (s : GLStructure R) (x y : R) : s.aut x ◃ y = x ◃ y :=
  Rack.act_left_of_comm_act s.aut s.comm_act x y
/-- Commutation of `s.aut` with the inverse rack action `◃⁻¹`. -/
theorem comm_invAct (s : GLStructure R) (x y : R) : s.aut (x ◃⁻¹ y) = x ◃⁻¹ s.aut y :=
  Rack.invAct_comm_of_comm_act s.aut s.comm_act x y
/-- Left inverse action invariance `s.aut x ◃⁻¹ y = x ◃⁻¹ y`. -/
theorem comm_invAct_left (s : GLStructure R) (x y : R) : s.aut x ◃⁻¹ y = x ◃⁻¹ y :=
  (Rack.left_cancel _).mp <| by rw [Rack.act_invAct_eq, s.comm_act_left, Rack.act_invAct_eq]
/-- Commutation of `s.aut.symm` with the left action `◃`. -/
theorem comm_act_symm (s : GLStructure R) (x y : R) : s.aut.symm (x ◃ y) = x ◃ s.aut.symm y :=
  Rack.symm_comm_act_of_comm_act s.aut s.comm_act x y
/-- Left action invariance `s.aut.symm x ◃ y = x ◃ y`. -/
theorem comm_act_left_symm (s : GLStructure R) (x y : R) : s.aut.symm x ◃ y = x ◃ y := by
  have h := s.comm_act_left (s.aut.symm x) y; rwa [s.aut.apply_symm_apply, eq_comm] at h
/-- Commutation of `(s.aut ^ n)` with all left actions `x ◃ ·`. -/
theorem comm_act_zpow (s : GLStructure R) (n : ℤ) (x y : R) :
    (s.aut ^ n) (x ◃ y) = x ◃ (s.aut ^ n) y :=
  Rack.zpow_comm_act_of_comm_act s.aut s.comm_act n x y
/-- Left action invariance `(s.aut ^ n) x ◃ y = x ◃ y`. -/
theorem comm_act_left_zpow (s : GLStructure R) (n : ℤ) (x y : R) :
    (s.aut ^ n) x ◃ y = x ◃ y := Rack.zpow_act_left_of_comm_act s.aut s.comm_act n x y
/-- Commutation of `(s.aut ^ n)` with the inverse rack action `◃⁻¹`. -/
theorem comm_invAct_zpow (s : GLStructure R) (n : ℤ) (x y : R) :
    (s.aut ^ n) (x ◃⁻¹ y) = x ◃⁻¹ (s.aut ^ n) y :=
  Rack.invAct_comm_of_comm_act (s.aut ^ n) (s.comm_act_zpow n) x y
/-- Integer power `s.pow n` of a `GLStructure`. -/
def pow (s : GLStructure R) (n : ℤ) : GLStructure R := ⟨s.aut ^ n, s.comm_act_zpow n⟩
/-- Evaluation of `(s.pow n).aut`. -/
@[simp, grind =] theorem pow_aut (s : GLStructure R) (n : ℤ) : (s.pow n).aut = s.aut ^ n := by rfl
/-- Transfers a `GLStructure` along a commuting rack twist `twistRack R φ hφ`. -/
def twist (s : GLStructure R) (φ : R ≃◃ R) (hφ : ∀ x y : R, φ (x ◃ y) = x ◃ φ y)
    (hcomm : Commute φ s.aut) : @GLStructure R (Rack.twistRack R φ hφ) :=
  @GLStructure.mk R (Rack.twistRack R φ hφ) (Rack.twistShelfEquiv φ hφ s.aut hcomm) fun x y ↦ by
    change s.aut (φ (x ◃ y)) = φ (x ◃ s.aut y)
    rw [← ShelfEquiv.mul_apply, ← hcomm.eq, ShelfEquiv.mul_apply, s.comm_act]
/-- Pointwise evaluation of `(s.twist φ hφ hcomm).aut`. -/
@[simp, grind =] theorem twist_aut_apply (s : GLStructure R) (φ : R ≃◃ R)
    (hφ : ∀ x y : R, φ (x ◃ y) = x ◃ φ y) (hcomm : Commute φ s.aut) (x : R) :
    @DFunLike.coe (@ShelfEquiv R R (Rack.twistRack R φ hφ).toShelf
      (Rack.twistRack R φ hφ).toShelf) R (fun _ ↦ R) _
      (@GLStructure.aut R (Rack.twistRack R φ hφ) (s.twist φ hφ hcomm)) x = s.aut x := by rfl
end
end GLStructure

/-- A GL-rack: a rack equipped with a distinguished `GLStructure`. -/
structure GLRack : Type (u + 1) where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Rack structure on the carrier. -/
  [rack : Rack carrier]
  /-- Distinguished GL-structure on the carrier. -/
  gl : GLStructure carrier

namespace GLRack
/-- Coercion from a `GLRack` to its underlying carrier type. -/
instance instCoeSort : CoeSort GLRack.{u} (Type u) := ⟨GLRack.carrier⟩
attribute [coe] GLRack.carrier
attribute [instance] GLRack.rack
/-- Bundles a rack `R` and a GL-structure `⟨u, hu⟩` as a `GLRack`. -/
abbrev of {R : Type u} [Rack R] (u : R ≃◃ R) (hu : ∀ x y : R, u (x ◃ y) = x ◃ u y) :
    GLRack.{u} := ⟨R, ⟨u, hu⟩⟩
/-- Evaluation of `(GLRack.of u hu).gl.aut`. -/
@[simp] theorem of_gl_aut {R : Type u} [Rack R] (u : R ≃◃ R)
    (hu : ∀ x y : R, u (x ◃ y) = x ◃ u y) : (of u hu).gl.aut = u := rfl
/-- Extensionality for `GLRack` objects sharing the same carrier type `R`. -/
theorem ext_carrier {R : Type u} {r₁ r₂ : Rack R} {g₁ : @GLStructure R r₁}
    {g₂ : @GLStructure R r₂} (hr : r₁ = r₂) (hg : ∀ x : R,
      @DFunLike.coe (@ShelfEquiv R R r₁.toShelf r₁.toShelf) R (fun _ ↦ R) _
        (@GLStructure.aut R r₁ g₁) x =
      @DFunLike.coe (@ShelfEquiv R R r₂.toShelf r₂.toShelf) R (fun _ ↦ R) _
        (@GLStructure.aut R r₂ g₂) x) :
    ({ carrier := R, rack := r₁, gl := g₁ } : GLRack.{u}) =
      { carrier := R, rack := r₂, gl := g₂ } := by
  subst hr; congr 1; exact GLStructure.ext (ShelfEquiv.ext hg)
/-- Compatibility `L.gl.aut (x ◃ y) = x ◃ L.gl.aut y`. -/
@[grind =] theorem gl_aut_act (L : GLRack.{u}) (x y : L) :
    L.gl.aut (x ◃ y) = x ◃ L.gl.aut y := L.gl.comm_act x y
/-- Left invariance `L.gl.aut x ◃ y = x ◃ y`. -/
@[simp, grind =] theorem act_gl_aut_left (L : GLRack.{u}) (x y : L) :
    L.gl.aut x ◃ y = x ◃ y := L.gl.comm_act_left x y
/-- Integer-power compatibility `(L.gl.aut ^ n) (x ◃ y) = x ◃ (L.gl.aut ^ n) y`. -/
theorem gl_aut_zpow_act (L : GLRack.{u}) (n : ℤ) (x y : L) :
    (L.gl.aut ^ n) (x ◃ y) = x ◃ (L.gl.aut ^ n) y := L.gl.comm_act_zpow n x y
/-- Left invariance `(L.gl.aut ^ n) x ◃ y = x ◃ y`. -/
theorem act_gl_aut_zpow_left (L : GLRack.{u}) (n : ℤ) (x y : L) :
    (L.gl.aut ^ n) x ◃ y = x ◃ y := L.gl.comm_act_left_zpow n x y
end GLRack

/-- Homomorphism of GL-racks: a shelf homomorphism intertwining the GL-automorphisms. -/
structure GLRackHom (L₁ : GLRack.{u}) (L₂ : GLRack.{v}) extends L₁ →◃ L₂ where
  /-- Compatibility with the distinguished GL-automorphisms. -/
  map_gl' : ∀ x : L₁, toFun (L₁.gl.aut x) = L₂.gl.aut (toFun x)

namespace GLRackHom
section Hom
variable {L₁ : GLRack.{u}} {L₂ : GLRack.{v}} {L₃ : GLRack.{w}} {L₄ : GLRack.{u}}
/-- `FunLike` instance for `GLRackHom`. -/
instance instFunLike : FunLike (GLRackHom L₁ L₂) L₁ L₂ where
  coe f := f.toFun; coe_injective f g h := by cases f; cases g; congr 1; exact ShelfHom.ext h
/-- Underlying `ShelfHom` agrees pointwise with `f`. -/
@[simp] theorem coe_toShelfHom (f : GLRackHom L₁ L₂) : ⇑f.toShelfHom = f := by rfl
/-- Two GL-rack homomorphisms are equal iff they agree pointwise. -/
@[ext] theorem ext {f g : GLRackHom L₁ L₂} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h
/-- A GL-rack homomorphism preserves `◃`. -/
@[simp, grind =] theorem map_act (f : GLRackHom L₁ L₂) (x y : L₁) : f (x ◃ y) = f x ◃ f y :=
  f.map_act'
/-- A GL-rack homomorphism preserves `◃⁻¹`. -/
@[simp, grind =] theorem map_invAct (f : GLRackHom L₁ L₂) (x y : L₁) :
    f (x ◃⁻¹ y) = f x ◃⁻¹ f y := f.toShelfHom.map_invAct x y
/-- A GL-rack homomorphism intertwines the GL-automorphisms. -/
@[simp, grind =] theorem map_gl (f : GLRackHom L₁ L₂) (x : L₁) :
    f (L₁.gl.aut x) = L₂.gl.aut (f x) := f.map_gl' x
/-- A GL-rack homomorphism intertwines all integer powers of the GL-automorphisms. -/
theorem map_gl_zpow (f : GLRackHom L₁ L₂) (n : ℤ) (x : L₁) :
    f ((L₁.gl.aut ^ n) x) = (L₂.gl.aut ^ n) (f x) :=
  Rack.shelfEquiv_zpow_intertwine f L₁.gl.aut L₂.gl.aut f.map_gl n x
/-- Identity GL-rack homomorphism. -/
def id (L : GLRack.{u}) : GLRackHom L L := ⟨ShelfHom.id L, fun _ ↦ rfl⟩
/-- Inhabited instance via `GLRackHom.id`. -/
instance instInhabited (L : GLRack.{u}) : Inhabited (GLRackHom L L) := ⟨id L⟩
/-- Evaluation of `GLRackHom.id`. -/
@[simp, grind =] theorem id_apply (L : GLRack.{u}) (x : L) : id L x = x := by rfl
/-- Composition of GL-rack homomorphisms. -/
def comp (g : GLRackHom L₂ L₃) (f : GLRackHom L₁ L₂) : GLRackHom L₁ L₃ :=
  ⟨g.toShelfHom.comp f.toShelfHom, fun x ↦ by simp⟩
/-- Evaluation of `GLRackHom.comp`. -/
@[simp, grind =] theorem comp_apply (g : GLRackHom L₂ L₃) (f : GLRackHom L₁ L₂) (x : L₁) :
    g.comp f x = g (f x) := by rfl
/-- Right identity for `GLRackHom.comp`. -/
@[simp] theorem comp_id (f : GLRackHom L₁ L₂) : f.comp (id L₁) = f := by ext x; rfl
/-- Left identity for `GLRackHom.comp`. -/
@[simp] theorem id_comp (f : GLRackHom L₁ L₂) : (id L₂).comp f = f := by ext x; rfl
/-- Associativity of `GLRackHom.comp`. -/
theorem comp_assoc (h : GLRackHom L₃ L₄) (g : GLRackHom L₂ L₃) (f : GLRackHom L₁ L₂) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext x; rfl
end Hom
end GLRackHom

/-- Isomorphism of GL-racks: a rack isomorphism intertwining the GL-automorphisms. -/
structure GLRackEquiv (L₁ : GLRack.{u}) (L₂ : GLRack.{v}) extends L₁ ≃◃ L₂, GLRackHom L₁ L₂
/-- Underlying `GLRackHom` of a `GLRackEquiv`. -/
add_decl_doc GLRackEquiv.toGLRackHom

namespace GLRackEquiv
section Equiv
variable {L₁ : GLRack.{u}} {L₂ : GLRack.{v}} {L₃ : GLRack.{w}}
/-- `EquivLike` instance for `GLRackEquiv`. -/
instance instEquivLike : EquivLike (GLRackEquiv L₁ L₂) L₁ L₂ where
  coe e := e.toFun; inv e := e.invFun; left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact ShelfEquiv.ext (congrFun h₁)
/-- Coercion to `ShelfEquiv` agrees pointwise. -/
@[simp] theorem coe_toShelfEquiv (e : GLRackEquiv L₁ L₂) : ⇑e.toShelfEquiv = e := by rfl
/-- Coercion to `GLRackHom` agrees pointwise. -/
@[simp] theorem coe_toGLRackHom (e : GLRackEquiv L₁ L₂) : ⇑e.toGLRackHom = e := by rfl
/-- Two GL-rack isomorphisms are equal iff they agree pointwise. -/
@[ext] theorem ext {e₁ e₂ : GLRackEquiv L₁ L₂} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h
/-- Preservation of `◃` by a GL-rack isomorphism. -/
@[simp, grind =] theorem map_act (e : GLRackEquiv L₁ L₂) (x y : L₁) : e (x ◃ y) = e x ◃ e y :=
  e.map_act'
/-- Preservation of `◃⁻¹` by a GL-rack isomorphism. -/
@[simp, grind =] theorem map_invAct (e : GLRackEquiv L₁ L₂) (x y : L₁) :
    e (x ◃⁻¹ y) = e x ◃⁻¹ e y := e.toShelfEquiv.map_invAct x y
/-- Preservation of the GL-automorphism by a GL-rack isomorphism. -/
@[simp, grind =] theorem map_gl (e : GLRackEquiv L₁ L₂) (x : L₁) :
    e (L₁.gl.aut x) = L₂.gl.aut (e x) := e.map_gl' x
/-- Bijectivity of a GL-rack isomorphism. -/
protected theorem bijective (e : GLRackEquiv L₁ L₂) : Function.Bijective e :=
  EquivLike.bijective e
/-- Injectivity of a GL-rack isomorphism. -/
protected theorem injective (e : GLRackEquiv L₁ L₂) : Function.Injective e :=
  EquivLike.injective e
/-- Surjectivity of a GL-rack isomorphism. -/
protected theorem surjective (e : GLRackEquiv L₁ L₂) : Function.Surjective e :=
  EquivLike.surjective e
/-- Identity GL-rack isomorphism. -/
@[refl] def refl (L : GLRack.{u}) : GLRackEquiv L L := ⟨ShelfEquiv.refl L, fun _ ↦ rfl⟩
/-- Inhabited instance via `GLRackEquiv.refl`. -/
instance instInhabited (L : GLRack.{u}) : Inhabited (GLRackEquiv L L) := ⟨refl L⟩
/-- Evaluation of `GLRackEquiv.refl`. -/
@[simp, grind =] theorem refl_apply (L : GLRack.{u}) (x : L) : refl L x = x := by rfl
/-- Inverse GL-rack isomorphism. -/
@[symm] def symm (e : GLRackEquiv L₁ L₂) : GLRackEquiv L₂ L₁ where
  toShelfEquiv := e.toShelfEquiv.symm
  map_gl' y := e.injective <| by simp [← coe_toShelfEquiv, e.toShelfEquiv.apply_symm_apply]
/-- Evaluation of `e.symm (e x) = x`. -/
@[simp, grind =] theorem symm_apply_apply (e : GLRackEquiv L₁ L₂) (x : L₁) :
    e.symm (e x) = x := e.toShelfEquiv.symm_apply_apply x
/-- Evaluation of `e (e.symm y) = y`. -/
@[simp, grind =] theorem apply_symm_apply (e : GLRackEquiv L₁ L₂) (y : L₂) :
    e (e.symm y) = y := e.toShelfEquiv.apply_symm_apply y
/-- Composition of GL-rack isomorphisms in diagram order. -/
@[trans] def trans (e₁ : GLRackEquiv L₁ L₂) (e₂ : GLRackEquiv L₂ L₃) : GLRackEquiv L₁ L₃ :=
  ⟨e₁.toShelfEquiv.trans e₂.toShelfEquiv, fun _ ↦ by simp⟩
/-- Evaluation of `e₁.trans e₂`. -/
@[simp, grind =] theorem trans_apply (e₁ : GLRackEquiv L₁ L₂) (e₂ : GLRackEquiv L₂ L₃)
    (x : L₁) : (e₁.trans e₂) x = e₂ (e₁ x) := by rfl
/-- Any bijective GL-rack homomorphism upgrades to a `GLRackEquiv`. -/
noncomputable def ofBijective (f : GLRackHom L₁ L₂) (hf : Function.Bijective f) :
    GLRackEquiv L₁ L₂ := ⟨ShelfEquiv.ofBijective f.toShelfHom hf, f.map_gl⟩
/-- Evaluation of `GLRackEquiv.ofBijective`. -/
@[simp, grind =] theorem ofBijective_apply (f : GLRackHom L₁ L₂)
    (hf : Function.Bijective f) (x : L₁) : ofBijective f hf x = f x := by rfl
/-- Automorphism group structure on `GLRackEquiv L L`. -/
instance instGroup (L : GLRack.{u}) : Group (GLRackEquiv L L) where
  mul e₁ e₂ := e₂.trans e₁; one := refl L; inv := symm
  mul_assoc _ _ _ := (by ext x; rfl); one_mul _ := (by ext x; rfl)
  mul_one _ := by ext x; rfl
  inv_mul_cancel e := ext fun x ↦ by change e.symm (e x) = x; exact e.symm_apply_apply x
/-- Evaluation of `1 : GLRackEquiv L L`. -/
@[simp, grind =] theorem one_apply (L : GLRack.{u}) (x : L) :
    (1 : GLRackEquiv L L) x = x := by rfl
/-- Evaluation of `e₁ * e₂` in `GLRackEquiv L L`. -/
@[simp, grind =] theorem mul_apply {L : GLRack.{u}} (e₁ e₂ : GLRackEquiv L L) (x : L) :
    (e₁ * e₂) x = e₁ (e₂ x) := by rfl
/-- Evaluation of `e⁻¹` in `GLRackEquiv L L`. -/
@[simp, grind =] theorem inv_apply {L : GLRack.{u}} (e : GLRackEquiv L L) (x : L) :
    e⁻¹ x = e.symm x := by rfl
end Equiv
end GLRackEquiv

namespace GLRack
/-- A GL-rack `L` is Legendrian if its canonical automorphism equals `L.gl.aut ^ (-2 : ℤ)`. -/
def IsLegendrian (L : GLRack.{u}) : Prop := Rack.canonicalAut L = L.gl.aut ^ (-2 : ℤ)
/-- Definitional unfolding of `GLRack.IsLegendrian`. -/
theorem isLegendrian_def (L : GLRack.{u}) :
    L.IsLegendrian = (Rack.canonicalAut L = L.gl.aut ^ (-2 : ℤ)) := by rfl
/-- Characterization of `GLRack.IsLegendrian`. -/
@[simp, grind =] theorem isLegendrian_iff (L : GLRack.{u}) :
    L.IsLegendrian ↔ Rack.canonicalAut L = L.gl.aut ^ (-2 : ℤ) := Iff.rfl
/-- Elementwise characterization of `GLRack.IsLegendrian`. -/
theorem isLegendrian_iff_forall (L : GLRack.{u}) :
    L.IsLegendrian ↔ ∀ x : L, x ◃ x = (L.gl.aut ^ (-2 : ℤ)) x := ShelfEquiv.ext_iff
/-- A GL-rack `L` is Legendrian iff `L.gl.aut ^ 2 * Rack.canonicalAut L = 1`. -/
theorem isLegendrian_iff_sq_mul_canonicalAut (L : GLRack.{u}) :
    L.IsLegendrian ↔ L.gl.aut ^ 2 * Rack.canonicalAut L = 1 := by
  rw [isLegendrian_iff, show L.gl.aut ^ (-2 : ℤ) = (L.gl.aut ^ 2)⁻¹ by group,
    eq_comm, inv_eq_iff_mul_eq_one]
/-- A GL-rack `L` is Legendrian iff `(L.gl.aut ^ 2) (x ◃ x) = x` for all `x : L`. -/
theorem isLegendrian_iff_sq_act_self (L : GLRack.{u}) :
    L.IsLegendrian ↔ ∀ x : L, (L.gl.aut ^ 2) (x ◃ x) = x := by
  rw [isLegendrian_iff_sq_mul_canonicalAut, ShelfEquiv.ext_iff]; simp
/-- When `L.gl.aut ^ 2 = 1`, `L.IsLegendrian` is equivalent to `L` being a quandle. -/
theorem isLegendrian_iff_quandle_of_sq_eq_one {L : GLRack.{u}} (hsq : L.gl.aut ^ 2 = 1) :
    L.IsLegendrian ↔ ∀ x : L, x ◃ x = x := by rw [isLegendrian_iff_sq_act_self, hsq]; simp
/-- A Legendrian rack is a quandle iff `L.gl.aut ^ 2 = 1`. -/
theorem isLegendrian_quandle_iff_sq_eq_one {L : GLRack.{u}} (hleg : L.IsLegendrian) :
    (∀ x : L, x ◃ x = x) ↔ L.gl.aut ^ 2 = 1 := by
  rw [Rack.isQuandle_iff_canonicalAut_eq_one, (isLegendrian_iff L).mp hleg,
    show L.gl.aut ^ (-2 : ℤ) = (L.gl.aut ^ 2)⁻¹ by group, inv_eq_one]
/-- On a GL-quandle, `L.IsLegendrian` holds iff `L.gl.aut ^ 2 = 1`. -/
theorem isLegendrian_iff_sq_eq_one_of_quandle {L : GLRack.{u}} (hq : ∀ x : L, x ◃ x = x) :
    L.IsLegendrian ↔ L.gl.aut ^ 2 = 1 := by
  rw [isLegendrian_iff_sq_mul_canonicalAut, Rack.isQuandle_iff_canonicalAut_eq_one.mp hq, mul_one]
end GLRack

/-! ### 4. Categories and Full Subcategories -/
open CategoryTheory

/-- Bundled category of racks and shelf homomorphisms. -/
structure RackCat : Type (u + 1) where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Rack structure on the carrier. -/
  [str : Rack carrier]

namespace RackCat
/-- Coercion from an object of `RackCat` to its underlying carrier type. -/
instance instCoeSort : CoeSort RackCat.{u} (Type u) := ⟨RackCat.carrier⟩
attribute [coe] RackCat.carrier
attribute [instance] RackCat.str
/-- Bundles a rack `(R, [Rack R])` as an object of `RackCat`. -/
abbrev of (R : Type u) [Rack R] : RackCat.{u} := ⟨R⟩
/-- Underlying carrier type of `RackCat.of R`. -/
theorem coe_of (R : Type u) [Rack R] : (of R : Type u) = R := rfl
/-- Large category structure on `RackCat` with shelf homomorphisms as morphisms. -/
instance instLargeCategory : LargeCategory.{u} RackCat.{u} where
  Hom R S := R →◃ S; id R := ShelfHom.id R; comp f g := g.comp f
  id_comp _ := ShelfHom.comp_id _; comp_id _ := ShelfHom.id_comp _
  assoc _ _ _ := (ShelfHom.comp_assoc _ _ _).symm
/-- `FunLike` instance on morphisms in `RackCat`. -/
instance instFunLikeHom (R S : RackCat.{u}) : FunLike (R ⟶ S) R S :=
  inferInstanceAs (FunLike (R →◃ S) R S)
/-- Identity morphism in `RackCat` as a `ShelfHom`. -/
theorem id_eq (R : RackCat.{u}) : (𝟙 R : R ⟶ R) = ShelfHom.id R := rfl
/-- Composition in `RackCat` as `ShelfHom.comp`. -/
theorem comp_eq {R S T : RackCat.{u}} (f : R ⟶ S) (g : S ⟶ T) : f ≫ g = g.comp f := rfl
/-- Evaluation of the identity morphism in `RackCat`. -/
@[simp, grind =] theorem id_apply (R : RackCat.{u}) (x : R) : (𝟙 R : R ⟶ R) x = x := rfl
/-- Evaluation of morphism composition in `RackCat`. -/
@[simp, grind =] theorem comp_apply {R S T : RackCat.{u}} (f : R ⟶ S) (g : S ⟶ T) (x : R) :
    (f ≫ g) x = g (f x) := rfl
/-- Pointwise extensionality for morphisms in `RackCat`. -/
@[ext] theorem hom_ext {R S : RackCat.{u}} {f g : R ⟶ S} (h : ∀ x : R, f x = g x) : f = g :=
  DFunLike.ext f g h
/-- Evaluates `eqToHom` between `RackCat` objects via carrier `cast`. -/
theorem eqToHom_cast {R₁ R₂ : RackCat.{u}} (h : R₁ = R₂) (x : R₁) :
    (eqToHom h) x = cast (congrArg RackCat.carrier h) x := by subst h; rfl
/-- Builds a categorical isomorphism in `RackCat` from a `ShelfEquiv`. -/
def isoOfEquiv {R S : Type u} [Rack R] [Rack S] (e : R ≃◃ S) : of R ≅ of S :=
  ⟨e.toShelfHom, e.symm.toShelfHom, hom_ext e.symm_apply_apply, hom_ext e.apply_symm_apply⟩
/-- Object property selecting involutory racks. -/
abbrev invProp : ObjectProperty RackCat.{u} := fun R ↦ Rack.IsInvolutory R
/-- Object property selecting kink-involutory racks. -/
abbrev kinkInvProp : ObjectProperty RackCat.{u} := fun R ↦ Rack.IsKinkInvolutory R
/-- Object property selecting medial racks. -/
abbrev medialProp : ObjectProperty RackCat.{u} := fun R ↦ Shelf.Medial R
/-- Object property selecting medial involutory racks. -/
abbrev medialInvProp : ObjectProperty RackCat.{u} := fun R ↦ Rack.IsInvolutory R ∧ Shelf.Medial R
/-- Object property selecting medial kink-involutory racks. -/
abbrev medialKinkInvProp : ObjectProperty RackCat.{u} :=
  fun R ↦ Rack.IsKinkInvolutory R ∧ Shelf.Medial R
end RackCat

/-- Category of involutory racks (`InvRackCat`). -/
abbrev InvRackCat : Type (u + 1) := RackCat.invProp.{u}.FullSubcategory
/-- Category of kink-involutory racks (`KinkInvRackCat`). -/
abbrev KinkInvRackCat : Type (u + 1) := RackCat.kinkInvProp.{u}.FullSubcategory
/-- Category of medial racks (`MedialRackCat`). -/
abbrev MedialRackCat : Type (u + 1) := RackCat.medialProp.{u}.FullSubcategory
/-- Category of medial involutory racks (`MedialInvRackCat`). -/
abbrev MedialInvRackCat : Type (u + 1) := RackCat.medialInvProp.{u}.FullSubcategory
/-- Category of medial kink-involutory racks (`MedialKinkInvRackCat`). -/
abbrev MedialKinkInvRackCat : Type (u + 1) := RackCat.medialKinkInvProp.{u}.FullSubcategory
/-- Category of symmetric racks (`SymmetricRackCat`). -/
abbrev SymmetricRackCat : Type (u + 1) := SymmetricRack.{u}
/-- Large category structure on `SymmetricRack` with `SymmetricRackHom` morphisms. -/
instance SymmetricRack.instLargeCategory : LargeCategory.{u} SymmetricRack.{u} where
  Hom R S := SymmetricRackHom R S; id R := SymmetricRackHom.id R; comp f g := g.comp f
  id_comp _ := SymmetricRackHom.comp_id _; comp_id _ := SymmetricRackHom.id_comp _
  assoc _ _ _ := (SymmetricRackHom.comp_assoc _ _ _).symm

namespace SymmetricRackCat
/-- `FunLike` instance on morphisms in `SymmetricRackCat`. -/
instance instFunLikeHom (R S : SymmetricRackCat.{u}) : FunLike (R ⟶ S) R S :=
  inferInstanceAs (FunLike (SymmetricRackHom R S) R S)
/-- Identity morphism in `SymmetricRackCat` as `SymmetricRackHom.id`. -/
theorem id_eq (R : SymmetricRackCat.{u}) : (𝟙 R : R ⟶ R) = SymmetricRackHom.id R := rfl
/-- Composition in `SymmetricRackCat` as `SymmetricRackHom.comp`. -/
theorem comp_eq {R S T : SymmetricRackCat.{u}} (f : R ⟶ S) (g : S ⟶ T) : f ≫ g = g.comp f := rfl
/-- Evaluation of the identity morphism in `SymmetricRackCat`. -/
@[simp, grind =] theorem id_apply (R : SymmetricRackCat.{u}) (x : R) :
    (𝟙 R : R ⟶ R) x = x := SymmetricRackHom.id_apply R x
/-- Evaluation of morphism composition in `SymmetricRackCat`. -/
@[simp, grind =] theorem comp_apply {R S T : SymmetricRackCat.{u}} (f : R ⟶ S) (g : S ⟶ T)
    (x : R) : (f ≫ g) x = g (f x) := SymmetricRackHom.comp_apply g f x
/-- Pointwise extensionality for morphisms in `SymmetricRackCat`. -/
@[ext] theorem hom_ext {R S : SymmetricRackCat.{u}} {f g : R ⟶ S} (h : ∀ x : R, f x = g x) :
    f = g := SymmetricRackHom.ext h
/-- Evaluates `eqToHom` between `SymmetricRackCat` objects via carrier `cast`. -/
theorem eqToHom_cast {R₁ R₂ : SymmetricRackCat.{u}} (h : R₁ = R₂) (x : R₁) :
    (eqToHom h) x = cast (congrArg SymmetricRack.carrier h) x := by subst h; simp
/-- Builds an isomorphism in `SymmetricRackCat` from a `SymmetricRackEquiv`. -/
def isoOfEquiv {R S : SymmetricRackCat.{u}} (e : SymmetricRackEquiv R S) : R ≅ S :=
  ⟨e.toSymmetricRackHom, e.symm.toSymmetricRackHom,
    hom_ext fun x ↦ by change (e.symm.toSymmetricRackHom.comp e.toSymmetricRackHom) x = _; simp,
    hom_ext fun x ↦ by change (e.toSymmetricRackHom.comp e.symm.toSymmetricRackHom) x = _; simp⟩
/-- Object property selecting involutory symmetric racks. -/
abbrev invProp : ObjectProperty SymmetricRackCat.{u} := fun R ↦ Rack.IsInvolutory R
/-- Object property selecting symmetric keis (involutory symmetric quandles). -/
abbrev keiProp : ObjectProperty SymmetricRackCat.{u} :=
  fun R ↦ Rack.IsInvolutory R ∧ ∀ x : R, x ◃ x = x
/-- Object property selecting medial symmetric racks. -/
abbrev medialProp : ObjectProperty SymmetricRackCat.{u} := fun R ↦ Shelf.Medial R
/-- Object property selecting medial involutory symmetric racks. -/
abbrev medialInvProp : ObjectProperty SymmetricRackCat.{u} :=
  fun R ↦ Rack.IsInvolutory R ∧ Shelf.Medial R
/-- Object property selecting medial symmetric keis. -/
abbrev medialKeiProp : ObjectProperty SymmetricRackCat.{u} :=
  fun R ↦ (Rack.IsInvolutory R ∧ ∀ x : R, x ◃ x = x) ∧ Shelf.Medial R
end SymmetricRackCat

/-- Category of involutory symmetric racks (`InvSymmetricRackCat`). -/
abbrev InvSymmetricRackCat : Type (u + 1) := SymmetricRackCat.invProp.{u}.FullSubcategory
/-- Category of symmetric keis (`SymmetricKeiCat`). -/
abbrev SymmetricKeiCat : Type (u + 1) := SymmetricRackCat.keiProp.{u}.FullSubcategory
/-- Category of medial symmetric racks (`MedialSymmetricRackCat`). -/
abbrev MedialSymmetricRackCat : Type (u + 1) := SymmetricRackCat.medialProp.{u}.FullSubcategory
/-- Category of medial involutory symmetric racks (`MedialInvSymmetricRackCat`). -/
abbrev MedialInvSymmetricRackCat : Type (u + 1) :=
  SymmetricRackCat.medialInvProp.{u}.FullSubcategory
/-- Category of medial symmetric keis (`MedialSymmetricKeiCat`). -/
abbrev MedialSymmetricKeiCat : Type (u + 1) := SymmetricRackCat.medialKeiProp.{u}.FullSubcategory
/-- Category of GL-racks (`GLRackCat`). -/
abbrev GLRackCat : Type (u + 1) := GLRack.{u}
/-- Large category structure on `GLRack` with `GLRackHom` morphisms. -/
instance GLRack.instLargeCategory : LargeCategory.{u} GLRack.{u} where
  Hom L₁ L₂ := GLRackHom L₁ L₂; id L := GLRackHom.id L; comp f g := g.comp f
  id_comp _ := GLRackHom.comp_id _; comp_id _ := GLRackHom.id_comp _
  assoc _ _ _ := (GLRackHom.comp_assoc _ _ _).symm

namespace GLRackCat
/-- `FunLike` instance on morphisms in `GLRackCat`. -/
instance instFunLikeHom (L₁ L₂ : GLRackCat.{u}) : FunLike (L₁ ⟶ L₂) L₁ L₂ :=
  inferInstanceAs (FunLike (GLRackHom L₁ L₂) L₁ L₂)
/-- Identity morphism in `GLRackCat` as `GLRackHom.id`. -/
theorem id_eq (L : GLRackCat.{u}) : (𝟙 L : L ⟶ L) = GLRackHom.id L := rfl
/-- Composition in `GLRackCat` as `GLRackHom.comp`. -/
theorem comp_eq {L₁ L₂ L₃ : GLRackCat.{u}} (f : L₁ ⟶ L₂) (g : L₂ ⟶ L₃) : f ≫ g = g.comp f := rfl
/-- Evaluation of the identity morphism in `GLRackCat`. -/
@[simp, grind =] theorem id_apply (L : GLRackCat.{u}) (x : L) :
    (𝟙 L : L ⟶ L) x = x := GLRackHom.id_apply L x
/-- Evaluation of morphism composition in `GLRackCat`. -/
@[simp, grind =] theorem comp_apply {L₁ L₂ L₃ : GLRackCat.{u}} (f : L₁ ⟶ L₂) (g : L₂ ⟶ L₃)
    (x : L₁) : (f ≫ g) x = g (f x) := GLRackHom.comp_apply g f x
/-- Pointwise extensionality for morphisms in `GLRackCat`. -/
@[ext] theorem hom_ext {L₁ L₂ : GLRackCat.{u}} {f g : L₁ ⟶ L₂} (h : ∀ x : L₁, f x = g x) :
    f = g := GLRackHom.ext h
/-- Evaluates `eqToHom` between `GLRackCat` objects via carrier `cast`. -/
theorem eqToHom_cast {L₁ L₂ : GLRackCat.{u}} (h : L₁ = L₂) (x : L₁) :
    (eqToHom h) x = cast (congrArg GLRack.carrier h) x := by subst h; simp
/-- Builds an isomorphism in `GLRackCat` from a `GLRackEquiv`. -/
def isoOfEquiv {L₁ L₂ : GLRackCat.{u}} (e : GLRackEquiv L₁ L₂) : L₁ ≅ L₂ :=
  ⟨e.toGLRackHom, e.symm.toGLRackHom,
    hom_ext fun x ↦ by change (e.symm.toGLRackHom.comp e.toGLRackHom) x = _; simp,
    hom_ext fun x ↦ by change (e.toGLRackHom.comp e.symm.toGLRackHom) x = _; simp⟩
/-- Object property selecting Legendrian racks. -/
abbrev legendrianProp : ObjectProperty GLRackCat.{u} := fun L ↦ L.IsLegendrian
/-- Object property selecting GL-quandles (`∀ x, x ◃ x = x`). -/
abbrev quandleProp : ObjectProperty GLRackCat.{u} := fun L ↦ ∀ x : L, x ◃ x = x
/-- Object property selecting Legendrian quandles. -/
abbrev legendrianQuandleProp : ObjectProperty GLRackCat.{u} :=
  fun L ↦ L.IsLegendrian ∧ ∀ x : L, x ◃ x = x
/-- Object property selecting Legendrian keis. -/
abbrev legendrianKeiProp : ObjectProperty GLRackCat.{u} :=
  fun L ↦ L.IsLegendrian ∧ Rack.IsInvolutory L ∧ ∀ x : L, x ◃ x = x
/-- Object property selecting involutory GL-racks with involutive GL-automorphism. -/
abbrev invInvProp : ObjectProperty GLRackCat.{u} := fun L ↦ Rack.IsInvolutory L ∧ L.gl.aut ^ 2 = 1
/-- Object property selecting medial GL-racks. -/
abbrev medialProp : ObjectProperty GLRackCat.{u} := fun L ↦ Shelf.Medial L
/-- Object property selecting medial Legendrian racks. -/
abbrev medialLegendrianProp : ObjectProperty GLRackCat.{u} :=
  fun L ↦ L.IsLegendrian ∧ Shelf.Medial L
/-- Object property selecting medial GL-quandles. -/
abbrev medialQuandleProp : ObjectProperty GLRackCat.{u} :=
  fun L ↦ (∀ x : L, x ◃ x = x) ∧ Shelf.Medial L
/-- Object property selecting medial Legendrian quandles. -/
abbrev medialLegendrianQuandleProp : ObjectProperty GLRackCat.{u} :=
  fun L ↦ (L.IsLegendrian ∧ ∀ x : L, x ◃ x = x) ∧ Shelf.Medial L
/-- Object property selecting medial Legendrian keis. -/
abbrev medialLegendrianKeiProp : ObjectProperty GLRackCat.{u} :=
  fun L ↦ (L.IsLegendrian ∧ Rack.IsInvolutory L ∧ ∀ x : L, x ◃ x = x) ∧ Shelf.Medial L
/-- Object property selecting medial involutory GL-racks with involutive GL-automorphism. -/
abbrev medialInvInvProp : ObjectProperty GLRackCat.{u} :=
  fun L ↦ (Rack.IsInvolutory L ∧ L.gl.aut ^ 2 = 1) ∧ Shelf.Medial L
end GLRackCat

/-- Category of Legendrian racks (`LegendrianRackCat`). -/
abbrev LegendrianRackCat : Type (u + 1) := GLRackCat.legendrianProp.{u}.FullSubcategory
/-- Category of GL-quandles (`GLQuandleCat`). -/
abbrev GLQuandleCat : Type (u + 1) := GLRackCat.quandleProp.{u}.FullSubcategory
/-- Category of Legendrian quandles (`LegendrianQuandleCat`). -/
abbrev LegendrianQuandleCat : Type (u + 1) := GLRackCat.legendrianQuandleProp.{u}.FullSubcategory
/-- Category of Legendrian keis (`LegendrianKeiCat`). -/
abbrev LegendrianKeiCat : Type (u + 1) := GLRackCat.legendrianKeiProp.{u}.FullSubcategory
/-- Category of involutory GL-racks with `u ^ 2 = 1` (`InvInvGLRackCat`). -/
abbrev InvInvGLRackCat : Type (u + 1) := GLRackCat.invInvProp.{u}.FullSubcategory
/-- Category of medial GL-racks (`MedialGLRackCat`). -/
abbrev MedialGLRackCat : Type (u + 1) := GLRackCat.medialProp.{u}.FullSubcategory
/-- Category of medial Legendrian racks (`MedialLegendrianRackCat`). -/
abbrev MedialLegendrianRackCat : Type (u + 1) :=
  GLRackCat.medialLegendrianProp.{u}.FullSubcategory
/-- Category of medial GL-quandles (`MedialGLQuandleCat`). -/
abbrev MedialGLQuandleCat : Type (u + 1) := GLRackCat.medialQuandleProp.{u}.FullSubcategory
/-- Category of medial Legendrian quandles (`MedialLegendrianQuandleCat`). -/
abbrev MedialLegendrianQuandleCat : Type (u + 1) :=
  GLRackCat.medialLegendrianQuandleProp.{u}.FullSubcategory
/-- Category of medial Legendrian keis (`MedialLegendrianKeiCat`). -/
abbrev MedialLegendrianKeiCat : Type (u + 1) :=
  GLRackCat.medialLegendrianKeiProp.{u}.FullSubcategory
/-- Category of medial involutory GL-racks with `u ^ 2 = 1` (`MedialInvInvGLRackCat`). -/
abbrev MedialInvInvGLRackCat : Type (u + 1) := GLRackCat.medialInvInvProp.{u}.FullSubcategory

/-! ### 5. Categorical Centers (Szymik's Theorem and Center of `SymmetricKeiCat`) -/

private local instance instRackULiftIntShift : Rack (ULift.{u} Rack.IntShift) where
  act x y := ⟨x.down ◃ y.down⟩; self_distrib := rfl; invAct x y := ⟨x.down ◃⁻¹ y.down⟩
  left_inv _ y := congrArg ULift.up (Rack.left_inv _ y.down)
  right_inv _ y := congrArg ULift.up (Rack.right_inv _ y.down)
private theorem canonicalAut_uliftIntShift (n k : ℤ) :
    (Rack.canonicalAut (ULift.{u} Rack.IntShift) ^ n) ⟨⟨k⟩⟩ = ⟨⟨k + n⟩⟩ := by
  induction n using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, ShelfEquiv.mul_apply, ih, Rack.canonicalAut_apply]
    exact congrArg (ULift.up ∘ Rack.IntShift.ofInt) (by dsimp only; omega)
  | pred m ih =>
    rw [show -(m : ℤ) - 1 = -1 + -(m : ℤ) by omega, zpow_add, zpow_neg_one,
      ShelfEquiv.mul_apply, ih, Rack.canonicalAut_inv_apply]
    exact congrArg (ULift.up ∘ Rack.IntShift.ofInt) (by dsimp only; omega)
private def intShiftProbeHom (R : RackCat.{u}) (x : R) :
    RackCat.of (ULift.{u} Rack.IntShift) ⟶ R where
  toFun z := (Rack.canonicalAut R ^ z.down.val) x
  map_act' {a b} := by
    change (Rack.canonicalAut R ^ (b.down.val + 1)) x =
      (Rack.canonicalAut R ^ a.down.val) x ◃ (Rack.canonicalAut R ^ b.down.val) x
    rw [Rack.canonicalAut_zpow_act_left, zpow_add, zpow_one, ShelfEquiv.mul_apply,
      Rack.canonicalAut_apply, Rack.canonicalAut_zpow_act_comm]
private theorem rackCenter_natural_eval (η : CategoryTheory.End (𝟭 RackCat.{u}))
    (R : RackCat.{u}) (x : R) : η.asHom.app R x = (Rack.canonicalAut R ^
      ((η.asHom.app (RackCat.of (ULift.{u} Rack.IntShift))) ⟨⟨0⟩⟩).down.val) x := by
  have h := congrArg (fun f : RackCat.of (ULift.{u} Rack.IntShift) ⟶ R ↦ f ⟨⟨0⟩⟩)
    (η.asHom.naturality (intShiftProbeHom R x))
  change (η.asHom.app R) ((Rack.canonicalAut R ^ (0 : ℤ)) x) = (Rack.canonicalAut R ^
    ((η.asHom.app (RackCat.of (ULift.{u} Rack.IntShift))) ⟨⟨0⟩⟩).down.val) x at h
  simpa using h
private def rackCenterNatTrans (n : ℤ) : 𝟭 RackCat.{u} ⟶ 𝟭 RackCat.{u} where
  app R := (Rack.canonicalAut R ^ n).toShelfHom
  naturality _ _ f := RackCat.hom_ext fun x ↦ (Rack.canonicalAut_zpow_natural f n x).symm
/-- **Szymik's theorem**: `End (𝟭 RackCat) ≃* Multiplicative ℤ` via `Rack.canonicalAut`. -/
def centerRackCatMulEquiv : CategoryTheory.End (𝟭 RackCat.{u}) ≃* Multiplicative ℤ where
  toFun η := Multiplicative.ofAdd
    ((η.asHom.app (RackCat.of (ULift.{u} Rack.IntShift))) ⟨⟨0⟩⟩).down.val
  invFun m := CategoryTheory.End.of (rackCenterNatTrans m.toAdd)
  left_inv η := CategoryTheory.End.ext <| NatTrans.ext <| funext fun R ↦
    RackCat.hom_ext fun x ↦ (rackCenter_natural_eval η R x).symm
  right_inv m := Multiplicative.toAdd.injective <| by
    change ((Rack.canonicalAut (ULift.{u} Rack.IntShift) ^ m.toAdd) ⟨⟨0⟩⟩).down.val = m.toAdd
    rw [canonicalAut_uliftIntShift.{u}, zero_add]
  map_mul' η₁ η₂ := Multiplicative.toAdd.injective <| by
    let obj := RackCat.of (ULift.{u} Rack.IntShift)
    change ((η₁.asHom.app obj) ((η₂.asHom.app obj) ⟨⟨0⟩⟩)).down.val =
      ((η₁.asHom.app obj) ⟨⟨0⟩⟩).down.val + ((η₂.asHom.app obj) ⟨⟨0⟩⟩).down.val
    rw [rackCenter_natural_eval η₁ obj ((η₂.asHom.app obj) ⟨⟨0⟩⟩), show η₂.asHom.app obj ⟨⟨0⟩⟩ =
      ⟨⟨(η₂.asHom.app obj ⟨⟨0⟩⟩).down.val⟩⟩ from rfl, canonicalAut_uliftIntShift.{u}, add_comm]
/-- Component evaluation of `centerRackCatMulEquiv.symm`. -/
@[grind =] theorem centerRackCatMulEquiv_symm_app (m : Multiplicative ℤ)
    (R : RackCat.{u}) (x : R) :
    (centerRackCatMulEquiv.symm m).asHom.app R x = (Rack.canonicalAut R ^ m.toAdd) x := by rfl
/-- Component evaluation of `centerRackCatMulEquiv` on every object `R : RackCat.{u}`. -/
theorem centerRackCatMulEquiv_app (η : CategoryTheory.End (𝟭 RackCat.{u}))
    (R : RackCat.{u}) (x : R) :
    η.asHom.app R x = (Rack.canonicalAut R ^ (centerRackCatMulEquiv η).toAdd) x := by
  rw [← centerRackCatMulEquiv_symm_app, centerRackCatMulEquiv.symm_apply_apply]
private def autMulEquivOfEndMulEquiv {C : Type (u + 1)} [LargeCategory.{u} C]
    {F : C ⥤ C} {G : Type*} [Group G] (e : CategoryTheory.End F ≃* G) :
    CategoryTheory.Aut F ≃* G where
  toFun α := e α.toEnd
  invFun g := CategoryTheory.Aut.of
    { hom := (e.symm g).asHom, inv := (e.symm g⁻¹).asHom
      hom_inv_id := congrArg End.asHom ((map_mul e.symm g⁻¹ g).symm.trans (by simp; rfl))
      inv_hom_id := congrArg End.asHom ((map_mul e.symm g g⁻¹).symm.trans (by simp; rfl)) }
  left_inv α := by ext R; exact congrArg (·.asHom.app R) (e.left_inv α.toEnd)
  right_inv := e.right_inv; map_mul' α₁ α₂ := map_mul e α₁.toEnd α₂.toEnd
/-- The automorphism group of `𝟭 RackCat` is multiplicatively isomorphic to `Multiplicative ℤ`. -/
def autRackCatMulEquiv : CategoryTheory.Aut (𝟭 RackCat.{u}) ≃* Multiplicative ℤ :=
  autMulEquivOfEndMulEquiv centerRackCatMulEquiv
/-- Evaluation of `autRackCatMulEquiv`. -/
@[simp, grind =] theorem autRackCatMulEquiv_apply (α : CategoryTheory.Aut (𝟭 RackCat.{u})) :
    autRackCatMulEquiv α = centerRackCatMulEquiv α.toEnd := by rfl
/-- Evaluation of `autRackCatMulEquiv.symm` on an object `R : RackCat.{u}`. -/
@[grind =] theorem autRackCatMulEquiv_symm_app (m : Multiplicative ℤ)
    (R : RackCat.{u}) (x : R) :
    (autRackCatMulEquiv.symm m).asIso.hom.app R x = (Rack.canonicalAut R ^ m.toAdd) x := by rfl
private local instance instRackULiftBool : Rack (ULift.{u} Bool) where
  act _ y := y; self_distrib := rfl; invAct _ y := y; left_inv _ _ := rfl; right_inv _ _ := rfl
private def boolSwapPerm : Equiv.Perm (ULift.{u} Bool) :=
  ⟨fun x ↦ ⟨!x.down⟩, fun x ↦ ⟨!x.down⟩, fun _ ↦ by simp, fun _ ↦ by simp⟩
private abbrev symmKeiWitness : SymmetricKeiCat.{u} :=
  ⟨@SymmetricRack.of (ULift.{u} Bool) instRackULiftBool boolSwapPerm.{u}
    (Rack.mem_good_iff.mpr <| (Rack.isGoodInvolution_iff _).mpr
      ⟨boolSwapPerm.left_inv, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩), ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩⟩
private noncomputable def symmKeiProbeHom (R : SymmetricKeiCat.{u}) (x : R.obj) :
    symmKeiWitness.{u} ⟶ R := ObjectProperty.homMk
  ⟨⟨fun z : ULift.{u} Bool ↦ if z.down then R.obj.goodInv x else x, fun {a b} ↦ by
      have hf := R.property.2; have hi := Rack.isInvolutory_iff_invAct_eq_act.mp R.property.1 x
      rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;>
        simp [hf, ← R.obj.goodInv_act, R.obj.act_goodInv_left, hi]⟩,
    fun a ↦ by rcases a with ⟨_ | _⟩ <;> simp [boolSwapPerm]⟩
private theorem goodInv_map_act_of_isInvolutory {R : SymmetricRack.{u}}
    (hR : Rack.IsInvolutory R) (x y : R) : R.goodInv (x ◃ y) = R.goodInv x ◃ R.goodInv y := by
  have h := (Rack.mem_anti_iff.mp (Rack.good_subset_anti
    (Rack.mem_good_iff.mpr R.isGood))).map_act x y
  rwa [Rack.isInvolutory_iff_invAct_eq_act.mp hR] at h
private def symmKeiGoodInvEnd (R : SymmetricKeiCat.{u}) : R ⟶ R := ObjectProperty.homMk
  ⟨⟨R.obj.goodInv, fun {_ _} ↦ goodInv_map_act_of_isInvolutory R.property.1 _ _⟩, fun _ ↦ rfl⟩
private theorem symmKeiGoodInvEnd_eval (R : SymmetricKeiCat.{u}) (x : R.obj) :
    (symmKeiGoodInvEnd R).hom x = R.obj.goodInv x :=
  congrFun (SymmetricRackHom.coe_toShelfHom (symmKeiGoodInvEnd R).hom).symm x
private def symmKeiCenterNatTrans (c : ZMod 2) :
    𝟭 SymmetricKeiCat.{u} ⟶ 𝟭 SymmetricKeiCat.{u} where
  app R := if c = 0 then 𝟙 R else symmKeiGoodInvEnd R
  naturality _ _ f := ObjectProperty.hom_ext _ <| SymmetricRackHom.ext fun x ↦ by
    rcases eq_or_ne c 0 with rfl | hc; · simp
    simp only [hc, ↓reduceIte, ObjectProperty.FullSubcategory.comp_hom, Functor.id_map]
    rw [SymmetricRackCat.comp_apply, SymmetricRackCat.comp_apply,
      symmKeiGoodInvEnd_eval, symmKeiGoodInvEnd_eval, f.hom.map_goodInv]
private theorem symmKeiCenterNatTrans_eval (c : ZMod 2) (R : SymmetricKeiCat.{u}) (x : R.obj) :
    ((symmKeiCenterNatTrans c).app R).hom x = if c = 0 then x else R.obj.goodInv x := by
  by_cases hc : c = 0 <;> simp [symmKeiCenterNatTrans, hc, symmKeiGoodInvEnd_eval]
private theorem symmKei_natural_eval (η : CategoryTheory.End (𝟭 SymmetricKeiCat.{u}))
    (R : SymmetricKeiCat.{u}) (x : R.obj) : (η.asHom.app R).hom x =
      if ((η.asHom.app symmKeiWitness.{u}).hom ⟨false⟩).down then R.obj.goodInv x else x := by
  have h := congrArg (fun f : symmKeiWitness.{u} ⟶ R ↦ f.hom ⟨false⟩)
    (η.asHom.naturality (symmKeiProbeHom R x))
  change ((η.asHom.app R).hom.comp (symmKeiProbeHom R x).hom) ⟨false⟩ =
    ((symmKeiProbeHom R x).hom.comp (η.asHom.app symmKeiWitness.{u}).hom) ⟨false⟩ at h
  rwa [SymmetricRackHom.comp_apply, SymmetricRackHom.comp_apply] at h
private abbrev symmEvalFalse (η : CategoryTheory.End (𝟭 SymmetricKeiCat.{u})) : Bool :=
  ((η.asHom.app symmKeiWitness.{u}).hom ⟨false⟩).down
/-- `End (𝟭 SymmetricKeiCat) ≃* Multiplicative (ZMod 2)`. -/
noncomputable def centerSymmetricKeiCatMulEquiv :
    CategoryTheory.End (𝟭 SymmetricKeiCat.{u}) ≃* Multiplicative (ZMod 2) where
  toFun η := Multiplicative.ofAdd (if symmEvalFalse η then 1 else 0)
  invFun m := End.of (symmKeiCenterNatTrans m.toAdd)
  left_inv η := End.ext <| NatTrans.ext <| funext fun R ↦
    ObjectProperty.hom_ext _ <| SymmetricRackHom.ext fun x ↦ by
      dsimp only; rw [symmKeiCenterNatTrans_eval, symmKei_natural_eval η R x]
      by_cases hb : symmEvalFalse η <;> simp [symmEvalFalse, hb, show (1 : ZMod 2) ≠ 0 by decide]
  right_inv m := Multiplicative.toAdd.injective <| by
    have hev : symmEvalFalse (End.of (symmKeiCenterNatTrans m.toAdd)) =
        (if m.toAdd = 0 then (false : Bool) else true) := by
      rw [symmEvalFalse, symmKeiCenterNatTrans_eval]; split_ifs <;> rfl
    change (if symmEvalFalse (End.of (symmKeiCenterNatTrans m.toAdd))
      then (1 : ZMod 2) else 0) = m.toAdd
    rw [hev]; rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) m.toAdd with h | h <;> simp [h]
  map_mul' η₁ η₂ := Multiplicative.toAdd.injective <| by
    have hev : symmEvalFalse (η₁ * η₂) = (if symmEvalFalse η₁ then
        symmKeiWitness.{u}.obj.goodInv ((η₂.asHom.app symmKeiWitness).hom ⟨false⟩) else
        (η₂.asHom.app symmKeiWitness).hom ⟨false⟩).down :=
      congrArg ULift.down <| (SymmetricRackCat.comp_apply ((η₂.asHom.app symmKeiWitness).hom)
        ((η₁.asHom.app symmKeiWitness).hom) ⟨false⟩).trans
        (symmKei_natural_eval η₁ symmKeiWitness _)
    have hsw (b : Bool) (z : ULift.{u} Bool) :
        (if b then symmKeiWitness.{u}.obj.goodInv z else z).down = xor b z.down := by
      cases b <;> rcases z with ⟨_ | _⟩ <;> rfl
    change (if symmEvalFalse (η₁ * η₂) then (1 : ZMod 2) else 0) =
      (if symmEvalFalse η₁ then 1 else 0) + (if symmEvalFalse η₂ then 1 else 0)
    rw [hev, hsw]; exact (by decide : ∀ b₁ b₂ : Bool, (if xor b₁ b₂ then (1 : ZMod 2) else 0) =
      (if b₁ then 1 else 0) + (if b₂ then 1 else 0)) (symmEvalFalse η₁) (symmEvalFalse η₂)
/-- Evaluation of `centerSymmetricKeiCatMulEquiv.symm` on an object `R : SymmetricKeiCat.{u}`. -/
@[grind =] theorem centerSymmetricKeiCatMulEquiv_symm_app (m : Multiplicative (ZMod 2))
    (R : SymmetricKeiCat.{u}) (x : R.obj) :
    ((centerSymmetricKeiCatMulEquiv.symm m).asHom.app R).hom x =
      if m.toAdd = 0 then x else R.obj.goodInv x := symmKeiCenterNatTrans_eval m.toAdd R x
/-- Component evaluation of `centerSymmetricKeiCatMulEquiv` on every `R : SymmetricKeiCat.{u}`. -/
theorem centerSymmetricKeiCatMulEquiv_app (η : CategoryTheory.End (𝟭 SymmetricKeiCat.{u}))
    (R : SymmetricKeiCat.{u}) (x : R.obj) : (η.asHom.app R).hom x =
      if (centerSymmetricKeiCatMulEquiv η).toAdd = 0 then x else R.obj.goodInv x := by
  rw [← centerSymmetricKeiCatMulEquiv_symm_app, centerSymmetricKeiCatMulEquiv.symm_apply_apply]
/-- `Aut (𝟭 SymmetricKeiCat) ≃* Multiplicative (ZMod 2)`. -/
noncomputable def autSymmetricKeiCatMulEquiv :
    CategoryTheory.Aut (𝟭 SymmetricKeiCat.{u}) ≃* Multiplicative (ZMod 2) :=
  autMulEquivOfEndMulEquiv centerSymmetricKeiCatMulEquiv

/-! ### 6. Category Equivalences and Isomorphisms -/

private structure ConcreteEval (C : Type (u + 1)) [LargeCategory.{u} C] where
  carrier : C → Type u
  eval : ∀ {X Y : C}, (X ⟶ Y) → carrier X → carrier Y
  eval_id : ∀ (X : C) (x : carrier X), eval (𝟙 X) x = x
  eval_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (x : carrier X),
    eval (f ≫ g) x = eval g (eval f x)
  hom_ext : ∀ {X Y : C} {f g : X ⟶ Y}, (∀ x : carrier X, eval f x = eval g x) → f = g
private theorem ConcreteEval.eval_eqToHom {C : Type (u + 1)} [LargeCategory.{u} C]
    (e : ConcreteEval C) {X Y : C} (h : X = Y) (x : e.carrier X) :
    e.eval (eqToHom h) x = cast (congrArg e.carrier h) x := by subst h; simp [e.eval_id]
private abbrev ConcreteEval.fullSub {C : Type (u + 1)} [LargeCategory.{u} C]
    (e : ConcreteEval C) (P : ObjectProperty C) : ConcreteEval P.FullSubcategory :=
  ⟨fun X ↦ e.carrier X.obj, fun f x ↦ e.eval f.hom x, fun X x ↦ e.eval_id X.obj x,
    fun f g x ↦ e.eval_comp f.hom g.hom x, fun h ↦ ObjectProperty.hom_ext _ (e.hom_ext h)⟩
private abbrev concreteRack : ConcreteEval RackCat.{u} :=
  ⟨fun R ↦ R, fun f x ↦ f x, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, RackCat.hom_ext⟩
private abbrev concreteSymm : ConcreteEval SymmetricRackCat.{u} :=
  ⟨fun R ↦ R, fun f x ↦ f x, SymmetricRackCat.id_apply, SymmetricRackCat.comp_apply,
    SymmetricRackCat.hom_ext⟩
private abbrev concreteGL : ConcreteEval GLRackCat.{u} :=
  ⟨fun L ↦ L, fun f x ↦ f x, GLRackCat.id_apply, GLRackCat.comp_apply, GLRackCat.hom_ext⟩
private def strictEquivOfCarrier {C D : Type (u + 1)} [LargeCategory.{u} C]
    [LargeCategory.{u} D] (eC : ConcreteEval C) (eD : ConcreteEval D) (F : C ⥤ D) (G : D ⥤ C)
    (hGF : ∀ X : C, G.obj (F.obj X) = X) (hFG : ∀ Y : D, F.obj (G.obj Y) = Y)
    (hFc : ∀ X : C, eD.carrier (F.obj X) = eC.carrier X)
    (hGc : ∀ Y : D, eC.carrier (G.obj Y) = eD.carrier Y)
    (hFmap : ∀ {X₁ X₂ : C} (f : X₁ ⟶ X₂) (x : eC.carrier X₁),
      eD.eval (F.map f) (cast (hFc X₁).symm x) = cast (hFc X₂).symm (eC.eval f x))
    (hGmap : ∀ {Y₁ Y₂ : D} (g : Y₁ ⟶ Y₂) (y : eD.carrier Y₁),
      eC.eval (G.map g) (cast (hGc Y₁).symm y) = cast (hGc Y₂).symm (eD.eval g y)) :
    (C ≌ D) × (Cat.of C ≅ Cat.of D) :=
  let hF' {X₁ X₂ : C} (f : X₁ ⟶ X₂) (z : eD.carrier (F.obj X₁)) := by
    simpa [cast_cast] using hFmap f (cast (hFc X₁) z)
  let e : C ≌ D := ⟨F, G,
    NatIso.ofComponents (fun X ↦ eqToIso (hGF X).symm) fun f ↦ by
      simpa using eC.hom_ext fun x ↦ by
        simp only [eC.eval_comp, eC.eval_eqToHom]
        rw [← cast_cast (hFc _).symm (hGc _).symm x, hGmap (F.map f) _, hFmap f x, cast_cast],
    NatIso.ofComponents (fun Y ↦ eqToIso (hFG Y)) fun g ↦ by
      simpa using eD.hom_ext fun z ↦ by
        simp only [eD.eval_comp, eD.eval_eqToHom]
        rw [hF' (G.map g) z, ← cast_cast (congrArg eD.carrier (hFG _)) (hGc _).symm z,
          hGmap g _, cast_cast, cast_cast, cast_eq],
    fun X ↦ eD.hom_ext fun z ↦ by
      simp [eD.eval_comp, eD.eval_id, eD.eval_eqToHom, hF', eC.eval_eqToHom]⟩
  ⟨e, Cat.isoOfEquiv e hGF hFG (fun _ ↦ rfl) (fun _ ↦ rfl)⟩
private abbrev GLRack.twistPow (L : GLRack.{u}) (n : ℤ) : GLRack.{u} :=
  @GLRack.mk L.carrier (@Rack.twistRack L.carrier L.rack (L.gl.aut ^ n) (L.gl.comm_act_zpow n))
    (@GLStructure.twist L.carrier L.rack L.gl (L.gl.aut ^ n) (L.gl.comm_act_zpow n)
      (Commute.zpow_left rfl n))
private theorem GLRack.twistPow_act (L : GLRack.{u}) (n : ℤ) (x y : L.carrier) :
    @Shelf.act L.carrier (L.twistPow n).rack.toShelf x y =
      (L.gl.aut ^ n) (@Shelf.act L.carrier L.rack.toShelf x y) := rfl
private theorem GLRack.twistPow_aut_zpow_apply (L : GLRack.{u}) (m n : ℤ) (x : L.carrier) :
    ((L.twistPow m).gl.aut ^ n) x = (L.gl.aut ^ n) x :=
  Rack.twistShelfEquiv_zpow_apply _ _ _ (Commute.zpow_left rfl m) n x
private theorem GLRack.twistPow_twistPow (L : GLRack.{u}) (m n : ℤ) :
    (L.twistPow m).twistPow n = L.twistPow (m + n) := by
  refine GLRack.ext_carrier (@Rack.rack_ext L.carrier _ _ fun x y ↦ ?_) fun _ ↦ rfl
  rw [GLRack.twistPow_act (L.twistPow m) n, GLRack.twistPow_aut_zpow_apply L m n,
    GLRack.twistPow_act L m, GLRack.twistPow_act L (m + n), ← ShelfEquiv.mul_apply,
    ← zpow_add, add_comm]
private theorem GLRack.twistPow_zero (L : GLRack.{u}) : L.twistPow 0 = L :=
  GLRack.ext_carrier (@Rack.rack_ext L.carrier _ _ fun x y ↦ by
    rw [GLRack.twistPow_act L 0, zpow_zero, ShelfEquiv.one_apply]) fun _ ↦ rfl
private theorem GLRack.twistPow_cancel (L : GLRack.{u}) {m n : ℤ} (h : m + n = 0) :
    (L.twistPow m).twistPow n = L := by rw [GLRack.twistPow_twistPow, h, GLRack.twistPow_zero]
private def GLRack.twistPowHom {L₁ L₂ : GLRack.{u}} (n : ℤ) (f : L₁ ⟶ L₂) :
    L₁.twistPow n ⟶ L₂.twistPow n :=
  @GLRackHom.mk (L₁.twistPow n) (L₂.twistPow n)
    (@ShelfHom.mk _ _ (L₁.twistPow n).rack.toShelf (L₂.twistPow n).rack.toShelf (fun x ↦ f x)
      fun {x y} ↦ (GLRackHom.map_gl_zpow f n (@Shelf.act L₁.carrier L₁.rack.toShelf x y)).trans
        (congrArg (L₂.gl.aut ^ n) (@GLRackHom.map_act L₁ L₂ f x y))) (GLRackHom.map_gl f)

/-! #### 6.1 Equivalence between `LegendrianRackCat` and `RackCat` -/

/-- The functor `LegendrianRackCat ⥤ RackCat` sending `(R, u)` to `twistRack R (u ^ 3)`. -/
def legendrianToRackFunctor : LegendrianRackCat.{u} ⥤ RackCat.{u} where
  obj L := { carrier := L.obj.carrier, str := (L.obj.twistPow 3).rack }
  map f := (GLRack.twistPowHom 3 f.hom).toShelfHom
  map_id _ := rfl; map_comp _ _ := rfl
private theorem canonicalAut_legendrianToRack (L : GLRack.{u}) (hL : L.IsLegendrian)
    (x : L.carrier) : @Rack.canonicalAut L.carrier (L.twistPow 3).rack x = L.gl.aut x := by
  change (L.gl.aut ^ (3 : ℤ)) (@Rack.canonicalAut L.carrier L.rack x) = L.gl.aut x
  rw [hL, ← ShelfEquiv.mul_apply, ← zpow_add]; simp
private abbrev rackToLegendrianGL (R : RackCat.{u}) : GLRack.{u} :=
  (@GLRack.mk R.carrier R.str (GLStructure.canonical R.carrier)).twistPow (-3)
private theorem rackToLegendrianGL_isLegendrian (R : RackCat.{u}) :
    (rackToLegendrianGL R).IsLegendrian :=
  (GLRack.isLegendrian_iff_forall _).mpr fun x ↦ .trans (by
    change ((Rack.canonicalAut R ^ (-3 : ℤ)) * Rack.canonicalAut R) x = _
    rw [← zpow_add_one]; rfl) (GLRack.twistPow_aut_zpow_apply _ (-3) (-2) x).symm
/-- `RackCat ⥤ LegendrianRackCat` sending `R` to `(twistRack R (θ_R ^ (-3 : ℤ)), θ_R)`. -/
def rackToLegendrianFunctor : RackCat.{u} ⥤ LegendrianRackCat.{u} where
  obj R := ⟨rackToLegendrianGL R, rackToLegendrianGL_isLegendrian R⟩
  map {R₁ R₂} f := ObjectProperty.homMk <| @GLRackHom.mk _ _ (@ShelfHom.mk R₁.carrier R₂.carrier
    (rackToLegendrianGL R₁).rack.toShelf (rackToLegendrianGL R₂).rack.toShelf (fun x ↦ f x)
    fun {x y} ↦ by
      change f ((Rack.canonicalAut R₁ ^ (-3 : ℤ)) (x ◃ y)) = _
      rw [Rack.canonicalAut_zpow_natural, f.map_act]; rfl) (Rack.canonicalAut_natural f)
  map_id _ := rfl; map_comp _ _ := rfl
/-- Object-level inverse identity `rackToLegendrianFunctor (legendrianToRackFunctor L) = L`. -/
theorem rackToLegendrian_legendrianToRack (L : LegendrianRackCat.{u}) :
    rackToLegendrianFunctor.obj (legendrianToRackFunctor.obj L) = L := by
  rcases L with ⟨L, hL⟩; apply ObjectProperty.FullSubcategory.ext
  refine GLRack.ext_carrier (@Rack.rack_ext L.carrier _ _ fun x y ↦ ?_)
    (canonicalAut_legendrianToRack L hL)
  have hc : ∀ z : L.carrier, (@Rack.canonicalAut L.carrier (L.twistPow 3).rack ^ (-3 : ℤ)) z =
      (L.gl.aut ^ (-3 : ℤ)) z := @Rack.shelfEquiv_zpow_intertwine L.carrier L.carrier
    (L.twistPow 3).rack _ _root_.id _ L.gl.aut (canonicalAut_legendrianToRack L hL) (-3)
  change (@Rack.canonicalAut L.carrier (L.twistPow 3).rack ^ (-3 : ℤ))
    ((L.gl.aut ^ (3 : ℤ)) (x ◃ y)) = x ◃ y
  rw [hc, ← ShelfEquiv.mul_apply, ← zpow_add]; simp
/-- Object-level inverse identity `legendrianToRackFunctor (rackToLegendrianFunctor R) = R`. -/
theorem legendrianToRack_rackToLegendrian (R : RackCat.{u}) :
    legendrianToRackFunctor.obj (rackToLegendrianFunctor.obj R) = R :=
  congrArg (fun L : GLRack.{u} ↦ @RackCat.mk L.carrier L.rack) <|
    GLRack.twistPow_cancel ⟨R.carrier, GLStructure.canonical R.carrier⟩ rfl
private def legendrianStrictRack := strictEquivOfCarrier
  (concreteGL.fullSub GLRackCat.legendrianProp) concreteRack legendrianToRackFunctor
  rackToLegendrianFunctor rackToLegendrian_legendrianToRack legendrianToRack_rackToLegendrian
  (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- Category equivalence `LegendrianRackCat ≌ RackCat`. -/
def legendrianEquivRack : LegendrianRackCat.{u} ≌ RackCat.{u} := legendrianStrictRack.1
/-- Category isomorphism `Cat.of LegendrianRackCat ≅ Cat.of RackCat`. -/
def legendrianIsoRack : Cat.of LegendrianRackCat.{u} ≅ Cat.of RackCat.{u} :=
  legendrianStrictRack.2

/-! #### 6.2 Subcategory Equivalences: Mediality, Legendrian Quandles, and Legendrian Keis -/

private theorem medial_legendrianToRack_iff (L : GLRack.{u}) :
    Shelf.Medial L ↔ @Shelf.Medial L.carrier (L.twistPow 3).rack.toShelf :=
  (Rack.medial_twistRack_iff (L.gl.aut ^ (3 : ℤ)) (L.gl.comm_act_zpow 3)).symm
private theorem legendrianQuandle_iff_kinkInv (L : GLRack.{u}) (hL : L.IsLegendrian) :
    (∀ x : L, x ◃ x = x) ↔ @Rack.IsKinkInvolutory L.carrier (L.twistPow 3).rack := by
  rw [GLRack.isLegendrian_quandle_iff_sq_eq_one hL, ShelfEquiv.ext_iff,
    @Rack.isKinkInvolutory_iff L.carrier (L.twistPow 3).rack,
    @ShelfEquiv.ext_iff L.carrier L.carrier (L.twistPow 3).rack.toShelf
      (L.twistPow 3).rack.toShelf]
  simp [pow_two, canonicalAut_legendrianToRack L hL]
private theorem legendrianKei_iff_inv (L : GLRack.{u}) (hL : L.IsLegendrian) :
    (Rack.IsInvolutory L ∧ ∀ x : L, x ◃ x = x) ↔
      @Rack.IsInvolutory L.carrier (L.twistPow 3).rack := by
  have hsq3 (hq : ∀ x : L, x ◃ x = x) : (L.gl.aut ^ (3 : ℤ)) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      (GLRack.isLegendrian_quandle_iff_sq_eq_one hL).mp hq, one_zpow]
  refine ⟨fun ⟨hi, hq⟩ ↦ (Rack.isInvolutory_twistRack_iff_of_sq_eq_one _
      (L.gl.comm_act_zpow 3) (hsq3 hq)).mpr hi, fun hi ↦ ?_⟩
  have hq := (legendrianQuandle_iff_kinkInv L hL).mpr
    (@Rack.IsInvolutory.isKinkInvolutory L.carrier (L.twistPow 3).rack hi)
  exact ⟨(Rack.isInvolutory_twistRack_iff_of_sq_eq_one _
    (L.gl.comm_act_zpow 3) (hsq3 hq)).mp hi, hq⟩
private def restrictLegendrian (P : ObjectProperty GLRackCat.{u})
    (hP : ∀ L, P L → L.IsLegendrian) (Q : ObjectProperty RackCat.{u})
    (hiff : ∀ L : GLRack.{u}, L.IsLegendrian →
      (P L ↔ Q (@RackCat.mk L.carrier (L.twistPow 3).rack))) :
    (P.FullSubcategory ≌ Q.FullSubcategory) ×
      (Cat.of P.FullSubcategory ≅ Cat.of Q.FullSubcategory) :=
  let liftL (L : P.FullSubcategory) : LegendrianRackCat.{u} := ⟨L.obj, hP L.obj L.property⟩
  strictEquivOfCarrier (concreteGL.fullSub P) (concreteRack.fullSub Q)
    { obj := fun L ↦ ⟨legendrianToRackFunctor.obj (liftL L),
        (hiff _ (hP _ L.property)).mp L.property⟩
      map := fun f ↦ ObjectProperty.homMk
        (legendrianToRackFunctor.map (ObjectProperty.homMk f.hom : liftL _ ⟶ liftL _))
      map_id := fun _ ↦ rfl, map_comp := fun _ _ ↦ rfl }
    { obj := fun R ↦ ⟨(rackToLegendrianFunctor.obj R.obj).obj,
        (hiff _ (rackToLegendrianFunctor.obj R.obj).property).mpr
          ((congrArg Q (legendrianToRack_rackToLegendrian R.obj)).mpr R.property)⟩
      map := fun g ↦ ObjectProperty.homMk (rackToLegendrianFunctor.map g.hom).hom
      map_id := fun _ ↦ rfl, map_comp := fun _ _ ↦ rfl }
    (fun L ↦ ObjectProperty.FullSubcategory.ext <| congrArg
      (fun x : LegendrianRackCat.{u} ↦ x.obj) (rackToLegendrian_legendrianToRack (liftL L)))
    (fun R ↦ ObjectProperty.FullSubcategory.ext (legendrianToRack_rackToLegendrian R.obj))
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
private def restrictLegPair (P : ObjectProperty GLRackCat.{u}) (Q : ObjectProperty RackCat.{u})
    (hP : ∀ L, P L → L.IsLegendrian) (hiff : ∀ L : GLRack.{u}, L.IsLegendrian →
      (P L ↔ Q (@RackCat.mk L.carrier (L.twistPow 3).rack))) :=
  (restrictLegendrian P hP Q hiff,
   restrictLegendrian (fun L ↦ P L ∧ Shelf.Medial L) (fun _ h ↦ hP _ h.1)
     (fun R ↦ Q R ∧ Shelf.Medial R) fun L hL ↦
       ⟨fun h ↦ ⟨(hiff L hL).mp h.1, (medial_legendrianToRack_iff L).mp h.2⟩,
        fun h ↦ ⟨(hiff L hL).mpr h.1, (medial_legendrianToRack_iff L).mpr h.2⟩⟩)
private def medialLegendrianStrictRack :=
  restrictLegendrian GLRackCat.medialLegendrianProp (fun _ h ↦ h.1) RackCat.medialProp
    fun L hL ↦ ⟨fun h ↦ (medial_legendrianToRack_iff L).mp h.2,
      fun h ↦ ⟨hL, (medial_legendrianToRack_iff L).mpr h⟩⟩
/-- Category equivalence `MedialLegendrianRackCat ≌ MedialRackCat`. -/
def medialLegendrianEquivMedialRack : MedialLegendrianRackCat.{u} ≌ MedialRackCat.{u} :=
  medialLegendrianStrictRack.1
/-- Category isomorphism `Cat.of MedialLegendrianRackCat ≅ Cat.of MedialRackCat`. -/
def medialLegendrianIsoMedialRack : Cat.of MedialLegendrianRackCat.{u} ≅
    Cat.of MedialRackCat.{u} := medialLegendrianStrictRack.2
private def legQuandlePair :=
  restrictLegPair GLRackCat.legendrianQuandleProp RackCat.kinkInvProp (fun _ h ↦ h.1)
    fun L hL ↦ ⟨fun h ↦ (legendrianQuandle_iff_kinkInv L hL).mp h.2,
      fun h ↦ ⟨hL, (legendrianQuandle_iff_kinkInv L hL).mpr h⟩⟩
/-- Category equivalence `LegendrianQuandleCat ≌ KinkInvRackCat`. -/
def legendrianQuandleEquivKinkInvRack : LegendrianQuandleCat.{u} ≌ KinkInvRackCat.{u} :=
  legQuandlePair.1.1
/-- Category isomorphism `Cat.of LegendrianQuandleCat ≅ Cat.of KinkInvRackCat`. -/
def legendrianQuandleIsoKinkInvRack : Cat.of LegendrianQuandleCat.{u} ≅
    Cat.of KinkInvRackCat.{u} := legQuandlePair.1.2
/-- Category equivalence `MedialLegendrianQuandleCat ≌ MedialKinkInvRackCat`. -/
def medialLegendrianQuandleEquivMedialKinkInvRack :
    MedialLegendrianQuandleCat.{u} ≌ MedialKinkInvRackCat.{u} := legQuandlePair.2.1
/-- Category isomorphism `Cat.of MedialLegendrianQuandleCat ≅ Cat.of MedialKinkInvRackCat`. -/
def medialLegendrianQuandleIsoMedialKinkInvRack : Cat.of MedialLegendrianQuandleCat.{u} ≅
    Cat.of MedialKinkInvRackCat.{u} := legQuandlePair.2.2
private def legKeiPair :=
  restrictLegPair GLRackCat.legendrianKeiProp RackCat.invProp (fun _ h ↦ h.1)
    fun L hL ↦ ⟨fun h ↦ (legendrianKei_iff_inv L hL).mp h.2,
      fun h ↦ ⟨hL, (legendrianKei_iff_inv L hL).mpr h⟩⟩
/-- Category equivalence `LegendrianKeiCat ≌ InvRackCat`. -/
def legendrianKeiEquivInvRack : LegendrianKeiCat.{u} ≌ InvRackCat.{u} := legKeiPair.1.1
/-- Category isomorphism `Cat.of LegendrianKeiCat ≅ Cat.of InvRackCat`. -/
def legendrianKeiIsoInvRack :
    Cat.of LegendrianKeiCat.{u} ≅ Cat.of InvRackCat.{u} := legKeiPair.1.2
/-- Category equivalence `MedialLegendrianKeiCat ≌ MedialInvRackCat`. -/
def medialLegendrianKeiEquivMedialInvRack : MedialLegendrianKeiCat.{u} ≌ MedialInvRackCat.{u} :=
  legKeiPair.2.1
/-- Category isomorphism `Cat.of MedialLegendrianKeiCat ≅ Cat.of MedialInvRackCat`. -/
def medialLegendrianKeiIsoMedialInvRack :
    Cat.of MedialLegendrianKeiCat.{u} ≅ Cat.of MedialInvRackCat.{u} := legKeiPair.2.2

/-! #### 6.3 Coincidence of Involutory GL-Racks and Involutory Symmetric Racks -/

private abbrev invGLObjToSymm (L : InvInvGLRackCat.{u}) : InvSymmetricRackCat.{u} :=
  ⟨@SymmetricRack.of L.obj.carrier L.obj.rack (ShelfEquiv.toPermHom L.obj.carrier L.obj.gl.aut)
    ((Rack.toPermHom_mem_good_iff_of_isInvolutory L.property.1 L.obj.gl.aut).mpr ⟨L.property.2,
      (Rack.mem_centralizer_innerAutSubgroup_iff L.obj.gl.aut).mpr L.obj.gl.comm_act⟩),
    L.property.1⟩
private abbrev symmObjToInvGL (S : InvSymmetricRackCat.{u}) : InvInvGLRackCat.{u} :=
  let u : S.obj.carrier ≃◃ S.obj.carrier :=
    { toEquiv := S.obj.goodInv
      map_act' := fun {x y} ↦ goodInv_map_act_of_isInvolutory S.property x y }
  ⟨⟨S.obj.carrier, ⟨u, S.obj.goodInv_act⟩⟩, ⟨S.property, ShelfEquiv.ext S.obj.goodInv_goodInv⟩⟩
private theorem invSymmToInvInvGL_invInvGLToInvSymm (L : InvInvGLRackCat.{u}) :
    (symmObjToInvGL (invGLObjToSymm L)).obj = L.obj := GLRack.ext_carrier rfl fun _ ↦ rfl
private theorem invInvGLToInvSymm_invSymmToInvInvGL (S : InvSymmetricRackCat.{u}) :
    (invGLObjToSymm (symmObjToInvGL S)).obj = S.obj := by
  rcases S with ⟨⟨_, _, _⟩, _⟩; dsimp [invGLObjToSymm, symmObjToInvGL]; congr 1
private def invGLMapToSymm {L₁ L₂ : InvInvGLRackCat.{u}} (f : L₁.obj ⟶ L₂.obj) :
    (invGLObjToSymm L₁).obj ⟶ (invGLObjToSymm L₂).obj :=
  ⟨⟨fun x ↦ f x, fun {_ _} ↦ f.map_act _ _⟩, fun x ↦ f.map_gl x⟩
private theorem invGLMapToSymm_apply {L₁ L₂ : InvInvGLRackCat.{u}} (f : L₁.obj ⟶ L₂.obj)
    (x : (invGLObjToSymm L₁).obj) : invGLMapToSymm f x = f x :=
  congrFun (SymmetricRackHom.toFun_eq_coe (invGLMapToSymm f)).symm x
private def symmMapToInvGL {S₁ S₂ : InvSymmetricRackCat.{u}} (g : S₁.obj ⟶ S₂.obj) :
    (symmObjToInvGL S₁).obj ⟶ (symmObjToInvGL S₂).obj :=
  ⟨⟨fun x ↦ g x, fun {_ _} ↦ g.map_act _ _⟩, fun x ↦ g.map_goodInv x⟩
private def restrictInvSymm (P : ObjectProperty GLRackCat.{u})
    (hP : ∀ L, P L → Rack.IsInvolutory L ∧ L.gl.aut ^ 2 = 1)
    (Q : ObjectProperty SymmetricRackCat.{u}) (hQ : ∀ S, Q S → Rack.IsInvolutory S)
    (hPQ : ∀ L (hL : P L), Q (invGLObjToSymm ⟨L, hP L hL⟩).obj)
    (hQP : ∀ S (hS : Q S), P (symmObjToInvGL ⟨S, hQ S hS⟩).obj) :
    (P.FullSubcategory ≌ Q.FullSubcategory) ×
      (Cat.of P.FullSubcategory ≅ Cat.of Q.FullSubcategory) :=
  let liftL (L : P.FullSubcategory) : InvInvGLRackCat.{u} := ⟨L.obj, hP _ L.property⟩
  let liftS (S : Q.FullSubcategory) : InvSymmetricRackCat.{u} := ⟨S.obj, hQ _ S.property⟩
  strictEquivOfCarrier (concreteGL.fullSub P) (concreteSymm.fullSub Q)
    { obj := fun L ↦ ⟨(invGLObjToSymm (liftL L)).obj, hPQ _ L.property⟩
      map := fun {X Y} f ↦ ObjectProperty.homMk
        (invGLMapToSymm (L₁ := liftL X) (L₂ := liftL Y) f.hom)
      map_id := fun X ↦ ObjectProperty.hom_ext _ <| SymmetricRackHom.ext fun x ↦ by
        dsimp; rw [invGLMapToSymm_apply (L₁ := liftL X), GLRackCat.id_apply,
          SymmetricRackCat.id_apply]
      map_comp := fun {X Y Z} f g ↦ ObjectProperty.hom_ext _ <| SymmetricRackHom.ext fun x ↦ by
        dsimp; rw [invGLMapToSymm_apply (L₁ := liftL X) (L₂ := liftL Z), GLRackCat.comp_apply,
          SymmetricRackCat.comp_apply, invGLMapToSymm_apply (L₁ := liftL X),
          invGLMapToSymm_apply (L₁ := liftL Y)] }
    { obj := fun S ↦ ⟨(symmObjToInvGL (liftS S)).obj, hQP _ S.property⟩
      map := fun g ↦ ObjectProperty.homMk (symmMapToInvGL g.hom)
      map_id := fun X ↦ ObjectProperty.hom_ext _ <| GLRackHom.ext fun x ↦
        SymmetricRackCat.id_apply X.obj x
      map_comp := fun f g ↦ ObjectProperty.hom_ext _ <| GLRackHom.ext fun x ↦
        SymmetricRackCat.comp_apply f.hom g.hom x }
    (fun L ↦ ObjectProperty.FullSubcategory.ext (invSymmToInvInvGL_invInvGLToInvSymm (liftL L)))
    (fun S ↦ ObjectProperty.FullSubcategory.ext (invInvGLToInvSymm_invSymmToInvInvGL (liftS S)))
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun {X₁ X₂} f _ ↦ (invGLMapToSymm_apply (L₁ := liftL X₁) (L₂ := liftL X₂) f.hom _).trans rfl)
    (fun _ _ ↦ rfl)
private def restrictInvSymmPair (P : ObjectProperty GLRackCat.{u})
    (hP : ∀ L, P L → Rack.IsInvolutory L ∧ L.gl.aut ^ 2 = 1)
    (Q : ObjectProperty SymmetricRackCat.{u}) (hQ : ∀ S, Q S → Rack.IsInvolutory S)
    (hPQ : ∀ L (hL : P L), Q (invGLObjToSymm ⟨L, hP L hL⟩).obj)
    (hQP : ∀ S (hS : Q S), P (symmObjToInvGL ⟨S, hQ S hS⟩).obj) :=
  (restrictInvSymm P hP Q hQ hPQ hQP,
   restrictInvSymm (fun L ↦ P L ∧ Shelf.Medial L) (fun _ h ↦ hP _ h.1)
     (fun S ↦ Q S ∧ Shelf.Medial S) (fun _ h ↦ hQ _ h.1)
     (fun L hL ↦ ⟨hPQ L hL.1, hL.2⟩) (fun S hS ↦ ⟨hQP S hS.1, hS.2⟩))
private def invInvSymmPair := restrictInvSymmPair GLRackCat.invInvProp (fun _ h ↦ h)
  SymmetricRackCat.invProp (fun _ h ↦ h) (fun _ hL ↦ hL.1)
  (fun S hS ↦ ⟨hS, ShelfEquiv.ext fun x ↦ S.goodInv_goodInv x⟩)
/-- Category equivalence `InvInvGLRackCat ≌ InvSymmetricRackCat`. -/
def invInvGLEquivInvSymmetric : InvInvGLRackCat.{u} ≌ InvSymmetricRackCat.{u} :=
  invInvSymmPair.1.1
/-- Category isomorphism `Cat.of InvInvGLRackCat ≅ Cat.of InvSymmetricRackCat`. -/
def invInvGLIsoInvSymmetric : Cat.of InvInvGLRackCat.{u} ≅ Cat.of InvSymmetricRackCat.{u} :=
  invInvSymmPair.1.2
/-- Category equivalence `MedialInvInvGLRackCat ≌ MedialInvSymmetricRackCat`. -/
def medialInvInvGLEquivMedialInvSymmetric :
    MedialInvInvGLRackCat.{u} ≌ MedialInvSymmetricRackCat.{u} := invInvSymmPair.2.1
/-- Category isomorphism `Cat.of MedialInvInvGLRackCat ≅ Cat.of MedialInvSymmetricRackCat`. -/
def medialInvInvGLIsoMedialInvSymmetric : Cat.of MedialInvInvGLRackCat.{u} ≅
    Cat.of MedialInvSymmetricRackCat.{u} := invInvSymmPair.2.2
private def legKeiSymmPair := restrictInvSymmPair GLRackCat.legendrianKeiProp
  (fun _ ⟨hl, hi, hq⟩ ↦ ⟨hi, (GLRack.isLegendrian_quandle_iff_sq_eq_one hl).mp hq⟩)
  SymmetricRackCat.keiProp (fun _ h ↦ h.1) (fun _ ⟨_, hi, hq⟩ ↦ ⟨hi, hq⟩)
  (fun S ⟨hi, hq⟩ ↦ ⟨(GLRack.isLegendrian_iff_sq_eq_one_of_quandle hq).mpr
    (ShelfEquiv.ext fun x ↦ S.goodInv_goodInv x), hi, hq⟩)
/-- Category equivalence `LegendrianKeiCat ≌ SymmetricKeiCat`. -/
def legendrianKeiEquivSymmetricKei : LegendrianKeiCat.{u} ≌ SymmetricKeiCat.{u} :=
  legKeiSymmPair.1.1
/-- Category isomorphism `Cat.of LegendrianKeiCat ≅ Cat.of SymmetricKeiCat`. -/
def legendrianKeiIsoSymmetricKei : Cat.of LegendrianKeiCat.{u} ≅ Cat.of SymmetricKeiCat.{u} :=
  legKeiSymmPair.1.2
/-- Category equivalence `MedialLegendrianKeiCat ≌ MedialSymmetricKeiCat`. -/
def medialLegendrianKeiEquivMedialSymmetricKei :
    MedialLegendrianKeiCat.{u} ≌ MedialSymmetricKeiCat.{u} := legKeiSymmPair.2.1
/-- Category isomorphism `Cat.of MedialLegendrianKeiCat ≅ Cat.of MedialSymmetricKeiCat`. -/
def medialLegendrianKeiIsoMedialSymmetricKei : Cat.of MedialLegendrianKeiCat.{u} ≅
    Cat.of MedialSymmetricKeiCat.{u} := legKeiSymmPair.2.2
/-- Category equivalence `InvRackCat ≌ SymmetricKeiCat`. -/
def invRackEquivSymmetricKei : InvRackCat.{u} ≌ SymmetricKeiCat.{u} :=
  legendrianKeiEquivInvRack.symm.trans legendrianKeiEquivSymmetricKei
/-- Category isomorphism `Cat.of InvRackCat ≅ Cat.of SymmetricKeiCat`. -/
def invRackIsoSymmetricKei : Cat.of InvRackCat.{u} ≅ Cat.of SymmetricKeiCat.{u} :=
  legendrianKeiIsoInvRack.symm ≪≫ legendrianKeiIsoSymmetricKei
/-- Category equivalence `MedialInvRackCat ≌ MedialSymmetricKeiCat`. -/
def medialInvRackEquivMedialSymmetricKei : MedialInvRackCat.{u} ≌ MedialSymmetricKeiCat.{u} :=
  medialLegendrianKeiEquivMedialInvRack.symm.trans medialLegendrianKeiEquivMedialSymmetricKei
/-- Category isomorphism `Cat.of MedialInvRackCat ≅ Cat.of MedialSymmetricKeiCat`. -/
def medialInvRackIsoMedialSymmetricKei :
    Cat.of MedialInvRackCat.{u} ≅ Cat.of MedialSymmetricKeiCat.{u} :=
  medialLegendrianKeiIsoMedialInvRack.symm ≪≫ medialLegendrianKeiIsoMedialSymmetricKei
private def conjEnd {A B : Type (u + 1)} [LargeCategory.{u} A] [LargeCategory.{u} B]
    (F : A ⥤ B) (G : B ⥤ A) (α : G ⋙ F ≅ 𝟭 B) (η : End (𝟭 A)) : End (𝟭 B) := End.of
  { app := fun Y ↦ α.inv.app Y ≫ F.map (η.asHom.app (G.obj Y)) ≫ α.hom.app Y
    naturality _ _ g := by
      have h1 := α.inv.naturality g; have h2 := α.hom.naturality g
      have hn := η.asHom.naturality (G.map g); dsimp at h1 h2 hn ⊢
      rw [← Category.assoc g, h1, Category.assoc, ← F.map_comp_assoc, hn, F.map_comp_assoc, h2]
      simp only [Category.assoc] }
private theorem conjEnd_left_inv {C D : Type (u + 1)} [LargeCategory.{u} C]
    [LargeCategory.{u} D] (e : C ≌ D) (η : End (𝟭 C)) :
    conjEnd e.inverse e.functor e.unitIso.symm
      (conjEnd e.functor e.inverse e.counitIso η) = η := by
  refine End.ext <| NatTrans.ext <| funext fun X ↦ ?_
  have h1 := η.asHom.naturality (e.unit.app X)
  have h2 := e.unitIso.hom.naturality (η.asHom.app X); dsimp [conjEnd] at h1 h2 ⊢
  rw [e.counitInv_app_functor, e.counit_app_functor, ← e.functor.map_comp, ← e.functor.map_comp,
    ← Category.assoc _ (η.asHom.app _), h1, Category.assoc,
    show e.unit.app X ≫ e.unitInv.app X = 𝟙 X from e.unitIso.hom_inv_id_app X,
    Category.comp_id, ← Category.assoc, ← h2, Category.assoc, e.unitIso.hom_inv_id_app]; simp
private def centerMulEquivOfEquiv {C D : Type (u + 1)} [LargeCategory.{u} C]
    [LargeCategory.{u} D] (e : C ≌ D) : End (𝟭 C) ≃* End (𝟭 D) where
  toFun := conjEnd e.functor e.inverse e.counitIso
  invFun := conjEnd e.inverse e.functor e.unitIso.symm
  left_inv := conjEnd_left_inv e
  right_inv := conjEnd_left_inv e.symm
  map_mul' η₁ η₂ := End.ext <| NatTrans.ext <| funext fun Y ↦ by
    dsimp [conjEnd]; change e.counitInv.app Y ≫ e.functor.map (η₂.asHom.app _ ≫ η₁.asHom.app _) ≫
      e.counit.app Y = _; rw [e.functor.map_comp]; simp [e.counitIso.hom_inv_id_app_assoc]
/-- `End (𝟭 InvRackCat) ≃* Multiplicative (ZMod 2)`. -/
noncomputable def centerInvRackCatMulEquiv :
    CategoryTheory.End (𝟭 InvRackCat.{u}) ≃* Multiplicative (ZMod 2) :=
  (centerMulEquivOfEquiv invRackEquivSymmetricKei).trans centerSymmetricKeiCatMulEquiv

/-! #### 6.4 Equivalence between `LegendrianRackCat` and `GLQuandleCat` -/

private theorem legendrianToGLQuandle_quandle (L : LegendrianRackCat.{u}) :
    ∀ x : (L.obj.twistPow 2), x ◃ x = x := fun x ↦ by
  change (L.obj.gl.aut ^ (2 : ℤ)) (@Shelf.act L.obj.carrier L.obj.rack.toShelf x x) = x
  simpa [zpow_natCast] using (GLRack.isLegendrian_iff_sq_act_self L.obj).mp L.property x
private theorem glQuandleToLegendrian_isLegendrian (Q : GLQuandleCat.{u}) :
    (Q.obj.twistPow (-2)).IsLegendrian := (GLRack.isLegendrian_iff_forall _).mpr fun x ↦ .trans
  (by change (Q.obj.gl.aut ^ (-2 : ℤ)) (@Shelf.act Q.obj.carrier Q.obj.rack.toShelf x x) = _
      rw [Q.property x]) (GLRack.twistPow_aut_zpow_apply Q.obj (-2) (-2) x).symm
private abbrev twistPowGLFunctor (n : ℤ) (P Q : ObjectProperty GLRackCat.{u})
    (hPQ : ∀ L : P.FullSubcategory, Q (L.obj.twistPow n)) :
    P.FullSubcategory ⥤ Q.FullSubcategory where
  obj L := ⟨L.obj.twistPow n, hPQ L⟩
  map f := ObjectProperty.homMk (GLRack.twistPowHom n f.hom)
  map_id _ := rfl; map_comp _ _ := rfl
private abbrev twistPowGLStrict (P Q : ObjectProperty GLRackCat.{u})
    (hPQ : ∀ L : P.FullSubcategory, Q (L.obj.twistPow 2))
    (hQP : ∀ L : Q.FullSubcategory, P (L.obj.twistPow (-2))) :
    (P.FullSubcategory ≌ Q.FullSubcategory) ×
      (Cat.of P.FullSubcategory ≅ Cat.of Q.FullSubcategory) :=
  strictEquivOfCarrier (concreteGL.fullSub P) (concreteGL.fullSub Q)
    (twistPowGLFunctor 2 P Q hPQ) (twistPowGLFunctor (-2) Q P hQP)
    (fun _ ↦ ObjectProperty.FullSubcategory.ext <| GLRack.twistPow_cancel _ rfl)
    (fun _ ↦ ObjectProperty.FullSubcategory.ext <| GLRack.twistPow_cancel _ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- `LegendrianRackCat ⥤ GLQuandleCat` sending `(R, u)` to `(twistRack R (u ^ 2), u)`. -/
def legendrianToGLQuandleFunctor : LegendrianRackCat.{u} ⥤ GLQuandleCat.{u} :=
  twistPowGLFunctor 2 GLRackCat.legendrianProp GLRackCat.quandleProp legendrianToGLQuandle_quandle
/-- `GLQuandleCat ⥤ LegendrianRackCat` sending `(Q, u)` to `(twistRack Q (u ^ (-2)), u)`. -/
def glQuandleToLegendrianFunctor : GLQuandleCat.{u} ⥤ LegendrianRackCat.{u} :=
  twistPowGLFunctor (-2) GLRackCat.quandleProp GLRackCat.legendrianProp
    glQuandleToLegendrian_isLegendrian
/-- Object-level identity `glQuandleToLegendrian (legendrianToGLQuandle L) = L`. -/
theorem glQuandleToLegendrian_legendrianToGLQuandle (L : LegendrianRackCat.{u}) :
    glQuandleToLegendrianFunctor.obj (legendrianToGLQuandleFunctor.obj L) = L :=
  ObjectProperty.FullSubcategory.ext <| GLRack.twistPow_cancel L.obj rfl
/-- Object-level identity `legendrianToGLQuandle (glQuandleToLegendrian Q) = Q`. -/
theorem legendrianToGLQuandle_glQuandleToLegendrian (Q : GLQuandleCat.{u}) :
    legendrianToGLQuandleFunctor.obj (glQuandleToLegendrianFunctor.obj Q) = Q :=
  ObjectProperty.FullSubcategory.ext <| GLRack.twistPow_cancel Q.obj rfl
private def legendrianStrictGLQuandle := twistPowGLStrict GLRackCat.legendrianProp
  GLRackCat.quandleProp legendrianToGLQuandle_quandle glQuandleToLegendrian_isLegendrian
/-- Category equivalence `LegendrianRackCat ≌ GLQuandleCat`. -/
def legendrianEquivGLQuandle : LegendrianRackCat.{u} ≌ GLQuandleCat.{u} :=
  legendrianStrictGLQuandle.1
/-- Category isomorphism `Cat.of LegendrianRackCat ≅ Cat.of GLQuandleCat`. -/
def legendrianIsoGLQuandle : Cat.of LegendrianRackCat.{u} ≅ Cat.of GLQuandleCat.{u} :=
  legendrianStrictGLQuandle.2
private def medialLegendrianStrictGLQuandle := twistPowGLStrict GLRackCat.medialLegendrianProp
  GLRackCat.medialQuandleProp
  (fun L ↦ ⟨legendrianToGLQuandle_quandle ⟨L.obj, L.property.1⟩,
    (Rack.medial_twistRack_iff _ (L.obj.gl.comm_act_zpow 2)).mpr L.property.2⟩)
  (fun Q ↦ ⟨glQuandleToLegendrian_isLegendrian ⟨Q.obj, Q.property.1⟩,
    (Rack.medial_twistRack_iff _ (Q.obj.gl.comm_act_zpow (-2))).mpr Q.property.2⟩)
/-- Category equivalence `MedialLegendrianRackCat ≌ MedialGLQuandleCat`. -/
def medialLegendrianEquivMedialGLQuandle :
    MedialLegendrianRackCat.{u} ≌ MedialGLQuandleCat.{u} := medialLegendrianStrictGLQuandle.1
/-- Category isomorphism `Cat.of MedialLegendrianRackCat ≅ Cat.of MedialGLQuandleCat`. -/
def medialLegendrianIsoMedialGLQuandle : Cat.of MedialLegendrianRackCat.{u} ≅
    Cat.of MedialGLQuandleCat.{u} := medialLegendrianStrictGLQuandle.2
/-- Category equivalence `RackCat ≌ GLQuandleCat`. -/
def rackEquivGLQuandle : RackCat.{u} ≌ GLQuandleCat.{u} :=
  legendrianEquivRack.symm.trans legendrianEquivGLQuandle
/-- Category isomorphism `Cat.of RackCat ≅ Cat.of GLQuandleCat`. -/
def rackIsoGLQuandle : Cat.of RackCat.{u} ≅ Cat.of GLQuandleCat.{u} :=
  legendrianIsoRack.symm ≪≫ legendrianIsoGLQuandle
/-- Category equivalence `MedialRackCat ≌ MedialGLQuandleCat`. -/
def medialRackEquivMedialGLQuandle : MedialRackCat.{u} ≌ MedialGLQuandleCat.{u} :=
  medialLegendrianEquivMedialRack.symm.trans medialLegendrianEquivMedialGLQuandle
/-- Category isomorphism `Cat.of MedialRackCat ≅ Cat.of MedialGLQuandleCat`. -/
def medialRackIsoMedialGLQuandle :
    Cat.of MedialRackCat.{u} ≅ Cat.of MedialGLQuandleCat.{u} :=
  medialLegendrianIsoMedialRack.symm ≪≫ medialLegendrianIsoMedialGLQuandle

/-! ### 7. Non-Vacuity and Separation Witnesses -/

/-- Existence of a nontrivial Legendrian rack that is not a quandle (`ZMod 3` shift). -/
theorem exists_nontrivial_legendrian_not_quandle :
    ∃ L : LegendrianRackCat.{0}, Nontrivial L.obj ∧ ¬ (∀ x : L.obj, x ◃ x = x) :=
  let r : Rack (ZMod 3) := @Rack.mk (ZMod 3) ⟨fun _ y ↦ y + 1, rfl⟩ (fun _ y ↦ y - 1)
    (fun _ y ↦ add_sub_cancel_right y 1) (fun _ y ↦ sub_add_cancel y 1)
  ⟨⟨@GLRack.mk (ZMod 3) r (@GLStructure.canonical (ZMod 3) r),
      (GLRack.isLegendrian_iff_sq_act_self _).mpr fun x ↦ by
        simp only [pow_two, ShelfEquiv.mul_apply, GLStructure.canonical_aut,
          Rack.canonicalAut_apply]
        exact (by decide : ∀ y : ZMod 3, ((y + 1) + 1) + 1 = y) x⟩,
    ⟨0, 1, by decide⟩, fun h ↦ by have h0 : (0 : ZMod 3) + 1 = 0 := h 0; simp at h0⟩
/-- Existence of a nontrivial kink-involutory medial quandle that is not involutory. -/
theorem exists_nontrivial_kinkInvolutory_not_involutory :
    ∃ R : MedialKinkInvRackCat.{0}, Nontrivial R.obj ∧ ¬ Rack.IsInvolutory R.obj :=
  let t : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩
  ⟨⟨RackCat.of (Quandle.Alexander (ZMod 5) (ZMod 5) t),
      Rack.isKinkInvolutory_quandle _, inferInstance⟩,
    @Quandle.Alexander.instNontrivial _ _ _ _ _ t ⟨0, 1, by decide⟩,
    fun h ↦ absurd (show (2 : ZMod 5) * (2 * 1) = 1 from congrArg Quandle.Alexander.val
      (h (Quandle.Alexander.ofVal 0) (Quandle.Alexander.ofVal 1))) (by decide)⟩
end
