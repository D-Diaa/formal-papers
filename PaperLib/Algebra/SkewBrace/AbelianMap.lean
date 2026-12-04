module

public import PaperLib.Algebra.SkewBrace.Opposite
public import Mathlib.GroupTheory.Commutator.Basic

/-!
# Abelian Maps, Koch Bi-Skew Braces, and Brace Blocks

This module formalizes **abelian maps** between groups, Alan Koch's construction of bi-skew braces
from abelian endomorphisms (`Koch 2021`), and the recursively defined **brace block** family
$\{\psi_n, \circ_n : n \ge 0\}$ (`Koch 2022`):

- An **abelian map** (`Group.AbelianMap G G'`) is a group homomorphism $\psi : G \to G'$ whose
  image is commutative ($\psi(x) \psi(y) = \psi(y) \psi(x)$ for all $x, y \in G$).
- Given an abelian endomorphism $\psi \in \mathrm{Ab}(G) := \mathrm{Ab}(G, G)$, the twisted
  operation $g \circ h := g \psi(g^{-1}) h \psi(g)$ defines a group structure on $G$ with inverse
  $\overline{g} = \psi(g) g^{-1} \psi(g^{-1})$ and makes `AbelianMap.BiSkew ψ` a **bi-skew brace**
  $(G, \cdot, \circ)$ with `AbelianMap.phi ψ g = g * ψ g⁻¹` a group homomorphism
  $(G, \circ) \to (G, \cdot)$.
- The recursively defined sequence $\psi_0 = 1$, $\psi_{n+1}(g) = \psi(g) \psi_n(\phi(g))$
  (`AbelianMap.iter`) consists of abelian endomorphisms of $G$ whose associated maps
  $\phi_n(g) = g \psi_n(g^{-1})$ satisfy $\phi_n = \phi^n$ (`AbelianMap.phi_iter`) and whose
  operations $g \circ_n h = g \psi_n(g^{-1}) h \psi_n(g)$ form a **brace block**: every pair
  $(G, \circ_m, \circ_n)$ is a bi-skew brace (`AbelianMap.BraceBlock.instBiSkewBrace`).

## Main declarations

- `Group.AbelianMap`, `Group.AbelianMap.comm`, `Group.AbelianMap.map_conj`,
  `Group.AbelianMap.triv`, `Group.AbelianMap.compMonoidHom`, `Group.AbelianMap.fixedSubgroup`,
  `Group.AbelianMap.IsFixedPointFree`: abelian maps between groups, fixed-point subgroup, and
  fixed-point-freeness.
- `Group.AbelianMap.phi`, `Group.AbelianMap.circleMul`, `Group.AbelianMap.circleInv`,
  `Group.AbelianMap.phi_circleMul`, `Group.AbelianMap.phi_circleInv`,
  `Group.AbelianMap.psi_circleMul`, `Group.AbelianMap.psi_circleInv`,
  `Group.AbelianMap.circleMul_eq_phi_mul`, `Group.AbelianMap.circleInv_eq_phi_inv_mul`:
  the Koch circle operation and the homomorphism $\phi : (G, \circ) \to (G, \cdot)$.
- `Group.AbelianMap.BiSkew`, `Group.AbelianMap.BiSkew.instBiSkewBrace`,
  `Group.AbelianMap.BiSkew.phiHom`,
  `Group.AbelianMap.BiSkew.injective_phiHom_of_isFixedPointFree`:
  Koch's bi-skew brace associated to $\psi \in \mathrm{Ab}(G)$.
- `Group.AbelianMap.iter`, `Group.AbelianMap.phi_iter`, `Group.AbelianMap.BraceBlock`,
  `Group.AbelianMap.BraceBlock.instBiSkewBrace`: the Koch brace block $\{\circ_n : n \ge 0\}$.
- `Group.AbelianMap.exists_nontrivial_nonabelian_biSkew`: concrete non-abelian witness on $S_3$.
-/

@[expose] public section

namespace Group

/-! ### 1. Abelian Maps Between Groups -/

/-- An **abelian map** $\psi \in \mathrm{Ab}(G, G')$ is a group homomorphism $\psi : G \to G'$
whose image is abelian, i.e., $\psi(x)\psi(y) = \psi(y)\psi(x)$ for all $x, y \in G$. -/
structure AbelianMap (G G' : Type*) [Group G] [Group G'] extends G →* G' where
  /-- Commutativity of the image of $\psi$. -/
  comm' : ∀ x y : G, toFun x * toFun y = toFun y * toFun x

namespace AbelianMap

section Basic

variable {G G' G'' : Type*} [Group G] [Group G'] [Group G'']

/-- `FunLike` instance for abelian maps. -/
instance instFunLike : FunLike (AbelianMap G G') G G' where
  coe ψ := ψ.toFun
  coe_injective f g h := by
    cases f with
    | mk f' _ =>
      cases g with
      | mk g' _ =>
        congr 1
        exact DFunLike.coe_injective h

/-- `MonoidHomClass` instance for abelian maps. -/
instance instMonoidHomClass : MonoidHomClass (AbelianMap G G') G G' where
  map_mul ψ := ψ.map_mul'
  map_one ψ := ψ.map_one'

@[ext]
theorem ext {ψ₁ ψ₂ : AbelianMap G G'} (h : ∀ x : G, ψ₁ x = ψ₂ x) : ψ₁ = ψ₂ :=
  DFunLike.ext ψ₁ ψ₂ h

@[simp, grind =]
theorem coe_toMonoidHom (ψ : AbelianMap G G') : (ψ.toMonoidHom : G → G') = ψ := rfl

variable (G G') in
/-- The trivial homomorphism $x \mapsto 1$ is an abelian map. -/
def triv : AbelianMap G G' where
  toMonoidHom := 1
  comm' _ _ := rfl

@[simp, grind =]
theorem triv_apply (x : G) : triv G G' x = 1 := rfl

/-- Any two values of an abelian map commute. -/
theorem comm (ψ : AbelianMap G G') (x y : G) : ψ x * ψ y = ψ y * ψ x :=
  ψ.comm' x y

/-- Values of an abelian map are invariant under conjugation in the domain:
$\psi(g h g^{-1}) = \psi(h)$. -/
theorem map_conj (ψ : AbelianMap G G') (g h : G) : ψ (g * h * g⁻¹) = ψ h := by
  rw [map_mul, map_mul, map_inv, ψ.comm g h, mul_assoc, mul_inv_cancel, mul_one]

/-- Conjugation of an abelian map value by another abelian map value is trivial:
$\psi(g) \psi(h) \psi(g^{-1}) = \psi(h)$. -/
theorem conj_self (ψ : AbelianMap G G') (g h : G) : ψ g * ψ h * ψ g⁻¹ = ψ h := by
  rw [ψ.comm g h, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

/-- Every commutator in the domain lies in the kernel of an abelian map:
$\psi(x y x^{-1} y^{-1}) = 1$. -/
theorem map_commutator (ψ : AbelianMap G G') (x y : G) : ψ (x * y * x⁻¹ * y⁻¹) = 1 := by
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, ψ.comm x y]
  group

/-- An abelian map satisfies $\psi(x y) = \psi(y x)$. -/
theorem map_mul_comm (ψ : AbelianMap G G') (x y : G) : ψ (x * y) = ψ (y * x) := by
  rw [map_mul, map_mul, ψ.comm]

/-- Pre-composing an abelian map with any group homomorphism yields an abelian map. -/
def compMonoidHom (ψ : AbelianMap G' G'') (f : G →* G') : AbelianMap G G'' where
  toMonoidHom := ψ.toMonoidHom.comp f
  comm' x y := ψ.comm (f x) (f y)

@[simp, grind =]
theorem compMonoidHom_apply (ψ : AbelianMap G' G'') (f : G →* G') (x : G) :
    ψ.compMonoidHom f x = ψ (f x) := rfl

/-- Post-composing an abelian map with any group homomorphism yields an abelian map. -/
def monoidHomComp (f : G' →* G'') (ψ : AbelianMap G G') : AbelianMap G G'' where
  toMonoidHom := f.comp ψ.toMonoidHom
  comm' x y := by
    change f (ψ x) * f (ψ y) = f (ψ y) * f (ψ x)
    rw [← map_mul, ψ.comm, map_mul]

@[simp, grind =]
theorem monoidHomComp_apply (f : G' →* G'') (ψ : AbelianMap G G') (x : G) :
    monoidHomComp f ψ x = f (ψ x) := rfl

/-- Every group homomorphism from an arbitrary group into a commutative group is an abelian map. -/
def ofCommGroup {H : Type*} [CommGroup H] (f : G →* H) : AbelianMap G H where
  toMonoidHom := f
  comm' x y := mul_comm (f x) (f y)

@[simp, grind =]
theorem ofCommGroup_apply {H : Type*} [CommGroup H] (f : G →* H) (x : G) :
    ofCommGroup f x = f x := rfl

/-- Every group homomorphism out of a commutative group is an abelian map. -/
def ofDomainCommGroup {A : Type*} [CommGroup A] (f : A →* G') : AbelianMap A G' where
  toMonoidHom := f
  comm' x y := by
    change f x * f y = f y * f x
    rw [← map_mul, mul_comm, map_mul]

@[simp, grind =]
theorem ofDomainCommGroup_apply {A : Type*} [CommGroup A] (f : A →* G') (x : A) :
    ofDomainCommGroup f x = f x := rfl

/-- The pointwise product of two abelian maps with commuting images is an abelian map. -/
def mulOfComm (ψ₁ ψ₂ : AbelianMap G G') (hcomm : ∀ x y : G, ψ₁ x * ψ₂ y = ψ₂ y * ψ₁ x) :
    AbelianMap G G' where
  toFun x := ψ₁ x * ψ₂ x
  map_one' := by simp only [map_one, mul_one]
  map_mul' x y := by
    rw [map_mul, map_mul, mul_assoc, ← mul_assoc (ψ₁ y) (ψ₂ x), hcomm y x,
      mul_assoc (ψ₂ x), mul_assoc]
  comm' x y := by
    calc
      ψ₁ x * ψ₂ x * (ψ₁ y * ψ₂ y) = ψ₁ x * (ψ₂ x * ψ₁ y) * ψ₂ y := by group
      _ = ψ₁ x * (ψ₁ y * ψ₂ x) * ψ₂ y := by rw [← hcomm y x]
      _ = (ψ₁ x * ψ₁ y) * (ψ₂ x * ψ₂ y) := by group
      _ = (ψ₁ y * ψ₁ x) * (ψ₂ y * ψ₂ x) := by rw [ψ₁.comm, ψ₂.comm]
      _ = ψ₁ y * (ψ₁ x * ψ₂ y) * ψ₂ x := by group
      _ = ψ₁ y * (ψ₂ y * ψ₁ x) * ψ₂ x := by rw [hcomm x y]
      _ = ψ₁ y * ψ₂ y * (ψ₁ x * ψ₂ x) := by group

@[simp, grind =]
theorem mulOfComm_apply (ψ₁ ψ₂ : AbelianMap G G')
    (hcomm : ∀ x y : G, ψ₁ x * ψ₂ y = ψ₂ y * ψ₁ x) (x : G) :
    mulOfComm ψ₁ ψ₂ hcomm x = ψ₁ x * ψ₂ x := rfl

end Basic

/-! ### 2. Koch Circle Operation, $\phi$, and Bi-Skew Braces -/

section Endomorphism

variable {G : Type*} [Group G]

/-- The **fixed-point subgroup** $\mathrm{fix}(\psi) = \{g \in G \mid \psi(g) = g\}$ of an abelian
endomorphism $\psi \in \mathrm{Ab}(G)$. -/
def fixedSubgroup (ψ : AbelianMap G G) : Subgroup G where
  carrier := {g : G | ψ g = g}
  one_mem' := map_one ψ
  mul_mem' {a b} ha hb := by change ψ (a * b) = a * b; rw [map_mul, ha, hb]
  inv_mem' {a} ha := by change ψ a⁻¹ = a⁻¹; rw [map_inv, ha]

/-- Definitional equality for the carrier of `fixedSubgroup`. -/
theorem fixedSubgroup_def (ψ : AbelianMap G G) :
    (ψ.fixedSubgroup : Set G) = {g : G | ψ g = g} := rfl

@[simp, grind =]
theorem mem_fixedSubgroup (ψ : AbelianMap G G) {g : G} : g ∈ ψ.fixedSubgroup ↔ ψ g = g := Iff.rfl

/-- An abelian endomorphism $\psi \in \mathrm{Ab}(G)$ is **fixed-point free** (Childs) if its
only fixed point is the identity: $\psi(g) = g \implies g = 1$. -/
def IsFixedPointFree (ψ : AbelianMap G G) : Prop := ∀ g : G, ψ g = g → g = 1

/-- Definitional equality for `IsFixedPointFree`. -/
theorem isFixedPointFree_def (ψ : AbelianMap G G) :
    ψ.IsFixedPointFree = (∀ g : G, ψ g = g → g = 1) := rfl

@[simp, grind =]
theorem isFixedPointFree_iff (ψ : AbelianMap G G) :
    ψ.IsFixedPointFree ↔ ψ.fixedSubgroup = ⊥ := by
  constructor
  · intro h
    ext g
    simp only [mem_fixedSubgroup, Subgroup.mem_bot]
    exact ⟨h g, fun hg ↦ hg ▸ map_one ψ⟩
  · intro h g hg
    exact Subgroup.mem_bot.mp (h ▸ (mem_fixedSubgroup ψ).mpr hg)

/-- The map $\phi(g) = g \psi(g^{-1})$ associated to an abelian endomorphism
$\psi \in \mathrm{Ab}(G)$. -/
def phi (ψ : AbelianMap G G) (g : G) : G := g * ψ g⁻¹

/-- Definitional equality for `phi`. -/
theorem phi_def (ψ : AbelianMap G G) : ψ.phi = fun g ↦ g * ψ g⁻¹ := rfl

@[simp, grind =]
theorem phi_apply (ψ : AbelianMap G G) (g : G) : ψ.phi g = g * ψ g⁻¹ := rfl

@[grind =]
theorem phi_one (ψ : AbelianMap G G) : ψ.phi 1 = 1 := by
  simp only [phi_apply, inv_one, map_one, mul_one]

/-- Characterization of the kernel of $\phi$: $\phi(g) = 1 \iff \psi(g) = g$. -/
theorem phi_eq_one_iff (ψ : AbelianMap G G) (g : G) : ψ.phi g = 1 ↔ ψ g = g := by
  rw [phi_apply, map_inv, mul_inv_eq_one, eq_comm]

/-- Decomposition $g = \phi(g) \psi(g)$. -/
theorem phi_mul_psi (ψ : AbelianMap G G) (g : G) : ψ.phi g * ψ g = g := by
  rw [phi_apply, map_inv, inv_mul_cancel_right]

/-- Alternative decomposition $g = \psi(g) \phi(g^{-1})^{-1}$. -/
theorem psi_mul_phi_inv_inv (ψ : AbelianMap G G) (g : G) : ψ g * (ψ.phi g⁻¹)⁻¹ = g := by
  rw [phi_apply, inv_inv, mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]

/-- The **Koch circle operation** $g \circ h = g \psi(g^{-1}) h \psi(g) = \phi(g) h \psi(g)$
associated to $\psi \in \mathrm{Ab}(G)$. -/
def circleMul (ψ : AbelianMap G G) (g h : G) : G := g * ψ g⁻¹ * h * ψ g

/-- Definitional equality for `circleMul`. -/
theorem circleMul_def (ψ : AbelianMap G G) :
    ψ.circleMul = fun g h ↦ g * ψ g⁻¹ * h * ψ g := rfl

@[simp, grind =]
theorem circleMul_apply (ψ : AbelianMap G G) (g h : G) :
    ψ.circleMul g h = g * ψ g⁻¹ * h * ψ g := rfl

/-- Expression of the circle operation using $\phi$: $g \circ h = \phi(g) h \psi(g)$. -/
theorem circleMul_eq_phi_mul (ψ : AbelianMap G G) (g h : G) :
    ψ.circleMul g h = ψ.phi g * h * ψ g := rfl

/-- The inverse $\overline{g} = \psi(g) g^{-1} \psi(g^{-1})$ of $g$ under `circleMul`. -/
def circleInv (ψ : AbelianMap G G) (g : G) : G := ψ g * g⁻¹ * ψ g⁻¹

/-- Definitional equality for `circleInv`. -/
theorem circleInv_def (ψ : AbelianMap G G) :
    ψ.circleInv = fun g ↦ ψ g * g⁻¹ * ψ g⁻¹ := rfl

@[simp, grind =]
theorem circleInv_apply (ψ : AbelianMap G G) (g : G) :
    ψ.circleInv g = ψ g * g⁻¹ * ψ g⁻¹ := rfl

/-- Expression of the circle inverse using $\phi$: $\overline{g} = \phi(g)^{-1} \psi(g^{-1})$. -/
theorem circleInv_eq_phi_inv_mul (ψ : AbelianMap G G) (g : G) :
    ψ.circleInv g = (ψ.phi g)⁻¹ * ψ g⁻¹ := by
  rw [circleInv_apply, phi_apply, map_inv, mul_inv_rev, inv_inv]

/-- $\psi$ maps the circle product $g \circ h$ to $\psi(g)\psi(h)$. -/
@[grind =]
theorem psi_circleMul (ψ : AbelianMap G G) (g h : G) :
    ψ (ψ.circleMul g h) = ψ g * ψ h := by
  rw [circleMul_apply, map_mul, map_mul, map_mul, map_inv, map_inv]
  calc
    ψ g * (ψ (ψ g))⁻¹ * ψ h * ψ (ψ g)
        = ψ g * ((ψ (ψ g))⁻¹ * ψ h) * ψ (ψ g) := by group
    _ = ψ g * (ψ h * (ψ (ψ g))⁻¹) * ψ (ψ g) := by
      rw [← map_inv, ψ.comm (ψ g)⁻¹ h, map_inv]
    _ = ψ g * ψ h * ((ψ (ψ g))⁻¹ * ψ (ψ g)) := by group
    _ = ψ g * ψ h := by rw [inv_mul_cancel, mul_one]

/-- $\psi$ maps the circle inverse $\overline{g}$ to $\psi(g^{-1})$. -/
@[grind =]
theorem psi_circleInv (ψ : AbelianMap G G) (g : G) :
    ψ (ψ.circleInv g) = ψ g⁻¹ := by
  rw [circleInv_apply, map_mul, map_mul, map_inv, map_inv]
  have h1 : ψ (ψ g) * (ψ g)⁻¹ = (ψ g)⁻¹ * ψ (ψ g) := by
    rw [← map_inv, ψ.comm (ψ g) g⁻¹, map_inv]
  rw [h1, mul_assoc, mul_inv_cancel, mul_one, ← map_inv]

/-- $\phi$ is a homomorphism from $(G, \circ)$ to $(G, \cdot)$:
$\phi(g \circ h) = \phi(g) \phi(h)$. -/
@[grind =]
theorem phi_circleMul (ψ : AbelianMap G G) (g h : G) :
    ψ.phi (ψ.circleMul g h) = ψ.phi g * ψ.phi h := by
  rw [phi_apply, map_inv, psi_circleMul, circleMul_eq_phi_mul, mul_inv_rev]
  have h1 : ψ g * (ψ h)⁻¹ = (ψ h)⁻¹ * ψ g := by
    rw [← map_inv, ψ.comm g h⁻¹, map_inv]
  calc
    ψ.phi g * h * ψ g * ((ψ h)⁻¹ * (ψ g)⁻¹)
        = ψ.phi g * h * (ψ g * (ψ h)⁻¹) * (ψ g)⁻¹ := by group
    _ = ψ.phi g * h * ((ψ h)⁻¹ * ψ g) * (ψ g)⁻¹ := by rw [h1]
    _ = ψ.phi g * (h * (ψ h)⁻¹) * (ψ g * (ψ g)⁻¹) := by group
    _ = ψ.phi g * (h * (ψ h)⁻¹) * 1 := by rw [mul_inv_cancel]
    _ = ψ.phi g * ψ.phi h := by rw [mul_one, ← map_inv, ← phi_apply]

/-- $\phi$ sends circle inverses to dot inverses: $\phi(\overline{g}) = \phi(g)^{-1}$. -/
@[grind =]
theorem phi_circleInv (ψ : AbelianMap G G) (g : G) :
    ψ.phi (ψ.circleInv g) = (ψ.phi g)⁻¹ := by
  rw [phi_apply, map_inv, psi_circleInv, circleInv_eq_phi_inv_mul, map_inv, inv_inv, mul_assoc,
    inv_mul_cancel, mul_one]

/-- Associativity of the Koch circle operation. -/
theorem circleMul_assoc (ψ : AbelianMap G G) (g h k : G) :
    ψ.circleMul (ψ.circleMul g h) k = ψ.circleMul g (ψ.circleMul h k) := by
  rw [circleMul_eq_phi_mul, phi_circleMul, psi_circleMul, circleMul_eq_phi_mul,
    circleMul_eq_phi_mul]
  calc
    ψ.phi g * ψ.phi h * k * (ψ g * ψ h)
        = ψ.phi g * ψ.phi h * k * (ψ h * ψ g) := by rw [ψ.comm g h]
    _ = ψ.phi g * (ψ.phi h * k * ψ h) * ψ g := by group

@[grind =]
theorem one_circleMul (ψ : AbelianMap G G) (g : G) : ψ.circleMul 1 g = g := by
  simp only [circleMul_apply, inv_one, map_one, one_mul, mul_one]

@[grind =]
theorem circleMul_one (ψ : AbelianMap G G) (g : G) : ψ.circleMul g 1 = g := by
  simp only [circleMul_apply, map_inv, mul_one, inv_mul_cancel_right]

@[grind =]
theorem circleInv_circleMul (ψ : AbelianMap G G) (g : G) : ψ.circleMul (ψ.circleInv g) g = 1 := by
  rw [circleMul_eq_phi_mul, phi_circleInv, psi_circleInv, phi_apply, map_inv, mul_inv_rev,
    inv_inv]
  group

@[grind =]
theorem circleMul_circleInv (ψ : AbelianMap G G) (g : G) : ψ.circleMul g (ψ.circleInv g) = 1 := by
  rw [circleMul_eq_phi_mul, circleInv_eq_phi_inv_mul, map_inv, ← mul_assoc, mul_inv_cancel,
    one_mul, inv_mul_cancel]

/-- Left skew-distributivity of $\circ$ over $\cdot$:
$g \circ (h k) = (g \circ h) g^{-1} (g \circ k)$. -/
theorem circleMul_mul (ψ : AbelianMap G G) (g h k : G) :
    ψ.circleMul g (h * k) = ψ.circleMul g h * g⁻¹ * ψ.circleMul g k := by
  simp only [circleMul_apply, map_inv]
  group

/-- Dual left skew-distributivity of $\cdot$ over $\circ$:
$g (h \circ k) = (g h) \circ \overline{g} \circ (g k)$. -/
theorem mul_circleMul (ψ : AbelianMap G G) (g h k : G) :
    g * ψ.circleMul h k = ψ.circleMul (ψ.circleMul (g * h) (ψ.circleInv g)) (g * k) := by
  rw [circleMul_eq_phi_mul, circleMul_eq_phi_mul, phi_circleMul, phi_circleInv, psi_circleMul,
    psi_circleInv]
  simp only [phi_apply, map_mul, map_inv, mul_inv_rev, inv_inv]
  have hc2 : ψ h * (ψ g)⁻¹ = (ψ g)⁻¹ * ψ h := by
    rw [← map_inv, ψ.comm]
  calc
    g * (h * (ψ h)⁻¹ * k * ψ h)
        = g * h * (ψ h)⁻¹ * k * (ψ g * ((ψ g)⁻¹ * ψ h)) := by group
    _ = g * h * (ψ h)⁻¹ * k * (ψ g * (ψ h * (ψ g)⁻¹)) := by rw [← hc2]
    _ = g * h * ((ψ h)⁻¹ * (ψ g)⁻¹) * (ψ g * g⁻¹) * (g * k) * (ψ g * ψ h * (ψ g)⁻¹) := by
      group

/-- Type wrapper equipping a group $G$ with Koch's **bi-skew brace** structure
$(G, \cdot, \circ)$ induced by an abelian endomorphism $\psi \in \mathrm{Ab}(G)$.
In `SkewLeftBrace` conventions, addition `+` corresponds to the original group operation $\cdot$
and multiplication `*` corresponds to the Koch circle operation $\circ$. -/
structure BiSkew (ψ : AbelianMap G G) where
  /-- Wrap an element of $G$ into `AbelianMap.BiSkew ψ`. -/
  of ::
  /-- Unwrap an element of `AbelianMap.BiSkew ψ` back to $G$. -/
  val : G

namespace BiSkew

variable {ψ : AbelianMap G G}

@[ext]
theorem ext {x y : BiSkew ψ} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

variable (ψ) in
/-- Equivalence between `AbelianMap.BiSkew ψ` and the underlying group $G$. -/
def equiv : BiSkew ψ ≃ G := ⟨val, of, fun _ ↦ rfl, fun _ ↦ rfl⟩

variable (ψ) in
/-- Definitional equality for `Group.AbelianMap.BiSkew.equiv`. -/
theorem equiv_def : equiv ψ = ⟨val, of, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =]
theorem equiv_apply (x : BiSkew ψ) : equiv ψ x = x.val := rfl

@[simp]
theorem equiv_symm_apply (g : G) : (equiv ψ).symm g = of g := rfl

@[simp]
theorem val_of (g : G) : (of g : BiSkew ψ).val = g := rfl

@[simp]
theorem of_val (x : BiSkew ψ) : of x.val = x := rfl

/-- Additive group structure on `BiSkew ψ`, corresponding to $(G, \cdot)$. -/
instance instAddGroup : AddGroup (BiSkew ψ) where
  zero := of 1
  add x y := of (x.val * y.val)
  neg x := of x.val⁻¹
  sub x y := of (x.val * y.val⁻¹)
  nsmul n x := of (x.val ^ n)
  zsmul n x := of (x.val ^ n)
  add_assoc x y z := ext (mul_assoc x.val y.val z.val)
  zero_add x := ext (one_mul x.val)
  add_zero x := ext (mul_one x.val)
  neg_add_cancel x := ext (inv_mul_cancel x.val)
  sub_eq_add_neg _ _ := rfl
  nsmul_zero x := ext (pow_zero x.val)
  nsmul_succ n x := ext (pow_succ x.val n)
  zsmul_zero' x := ext (zpow_zero x.val)
  zsmul_succ' n x := ext (by
    change x.val ^ ((n.succ : ℕ) : ℤ) = x.val ^ (n : ℤ) * x.val
    rw [zpow_natCast, zpow_natCast, pow_succ])
  zsmul_neg' n x := ext (by
    change x.val ^ Int.negSucc n = (x.val ^ ((n.succ : ℕ) : ℤ))⁻¹
    rw [zpow_natCast, zpow_negSucc])

/-- Multiplicative group structure on `BiSkew ψ`, corresponding to $(G, \circ)$. -/
instance instGroup : Group (BiSkew ψ) where
  one := of 1
  mul x y := of (ψ.circleMul x.val y.val)
  inv x := of (ψ.circleInv x.val)
  mul_assoc x y z := ext (ψ.circleMul_assoc x.val y.val z.val)
  one_mul x := ext (ψ.one_circleMul x.val)
  mul_one x := ext (ψ.circleMul_one x.val)
  inv_mul_cancel x := ext (ψ.circleInv_circleMul x.val)

@[simp, grind =]
theorem val_zero : (0 : BiSkew ψ).val = 1 := rfl

@[simp, grind =]
theorem val_add (x y : BiSkew ψ) : (x + y).val = x.val * y.val := rfl

@[simp, grind =]
theorem val_neg (x : BiSkew ψ) : (-x).val = x.val⁻¹ := rfl

@[simp, grind =]
theorem val_sub (x y : BiSkew ψ) : (x - y).val = x.val * y.val⁻¹ := rfl

@[simp, grind =]
theorem val_one : (1 : BiSkew ψ).val = 1 := rfl

@[simp, grind =]
theorem val_mul (x y : BiSkew ψ) : (x * y).val = ψ.circleMul x.val y.val := rfl

@[simp, grind =]
theorem val_inv (x : BiSkew ψ) : x⁻¹.val = ψ.circleInv x.val := rfl

/-- Koch's theorem (`Koch 2021`): for any abelian endomorphism $\psi \in \mathrm{Ab}(G)$,
$(G, \cdot, \circ)$ is a bi-skew brace. -/
instance instBiSkewBrace : BiSkewBrace (BiSkew ψ) where
  mul_add x y z := ext (by
    change ψ.circleMul x.val (y.val * z.val) =
      ψ.circleMul x.val y.val * x.val⁻¹ * ψ.circleMul x.val z.val
    exact ψ.circleMul_mul x.val y.val z.val)
  add_mul x y z := ext (by
    change x.val * ψ.circleMul y.val z.val =
      ψ.circleMul (ψ.circleMul (x.val * y.val) (ψ.circleInv x.val)) (x.val * z.val)
    exact ψ.mul_circleMul x.val y.val z.val)

variable (ψ) in
/-- The group homomorphism $\phi : (G, \circ) \to (G, \cdot)$ sending $g \mapsto g \psi(g^{-1})$. -/
def phiHom : BiSkew ψ →* G where
  toFun x := ψ.phi x.val
  map_one' := ψ.phi_one
  map_mul' x y := ψ.phi_circleMul x.val y.val

@[simp, grind =]
theorem phiHom_apply (x : BiSkew ψ) : phiHom ψ x = ψ.phi x.val := rfl

/-- Kernel of $\phi : (G, \circ) \to (G, \cdot)$ equals the fixed-point subgroup of $\psi$. -/
@[grind =]
theorem mem_ker_phiHom (x : BiSkew ψ) : x ∈ (phiHom ψ).ker ↔ x.val ∈ ψ.fixedSubgroup :=
  ψ.phi_eq_one_iff x.val

/-- The group homomorphism $\psi : (G, \circ) \to (G, \cdot)$. -/
def psiCircleHom (ψ : AbelianMap G G) : BiSkew ψ →* G where
  toFun x := ψ x.val
  map_one' := map_one ψ
  map_mul' x y := ψ.psi_circleMul x.val y.val

@[simp, grind =]
theorem psiCircleHom_apply (x : BiSkew ψ) : psiCircleHom ψ x = ψ x.val := rfl

/-- If $\psi$ is fixed-point free, then $\phi : (G, \circ) \to (G, \cdot)$ is injective. -/
theorem injective_phiHom_of_isFixedPointFree (h : ψ.IsFixedPointFree) :
    Function.Injective (phiHom ψ) := by
  rw [← MonoidHom.ker_eq_bot_iff]
  ext x
  simp only [mem_ker_phiHom, mem_fixedSubgroup, Subgroup.mem_bot]
  exact ⟨fun hx ↦ ext (h x.val hx), fun hx ↦ hx ▸ map_one ψ⟩

/-- The `SkewLeftBrace.lambdaFun` of `BiSkew ψ` is conjugation by $\psi(x)^{-1}$:
$\lambda_x(y) = \psi(x^{-1}) y \psi(x)$. -/
theorem lambdaFun_val (x y : BiSkew ψ) :
    (SkewLeftBrace.lambdaFun x y).val = ψ x.val⁻¹ * y.val * ψ x.val := by
  rw [SkewLeftBrace.lambdaFun_apply, val_add, val_neg, val_mul, circleMul_apply, map_inv]
  group

/-- The `SkewLeftBrace.lambdaFun` of the swapped brace `BiSkewBrace.Swap (BiSkew ψ)` is
$\gamma_\circ(x)[y] = [\psi(x), \phi(y)] y$. -/
theorem swap_lambdaFun_val (x y : BiSkew ψ) :
    (SkewLeftBrace.lambdaFun (BiSkewBrace.Swap.of x) (BiSkewBrace.Swap.of y)).val.val =
      ψ x.val * ψ.phi y.val * (ψ x.val)⁻¹ * (ψ.phi y.val)⁻¹ * y.val := by
  change ψ.circleMul (ψ.circleInv x.val) (x.val * y.val) =
    ψ x.val * ψ.phi y.val * (ψ x.val)⁻¹ * (ψ.phi y.val)⁻¹ * y.val
  rw [circleMul_eq_phi_mul, phi_circleInv, psi_circleInv, phi_apply, phi_apply,
    map_inv, map_inv, mul_inv_rev, inv_inv, mul_inv_rev, inv_inv]
  have hcomm : (ψ x.val)⁻¹ * (ψ y.val) = ψ y.val * (ψ x.val)⁻¹ := by
    rw [← map_inv, ψ.comm x.val⁻¹ y.val, map_inv]
  calc
    ψ x.val * x.val⁻¹ * (x.val * y.val) * (ψ x.val)⁻¹
        = ψ x.val * y.val * (ψ x.val)⁻¹ := by group
    _ = ψ x.val * (y.val * 1) * (ψ x.val)⁻¹ := by rw [mul_one]
    _ = ψ x.val * (y.val * ((ψ y.val)⁻¹ * ψ y.val)) * (ψ x.val)⁻¹ := by rw [inv_mul_cancel]
    _ = ψ x.val * y.val * (ψ y.val)⁻¹ * (ψ y.val * (ψ x.val)⁻¹) := by group
    _ = ψ x.val * y.val * (ψ y.val)⁻¹ * ((ψ x.val)⁻¹ * ψ y.val) := by rw [← hcomm]
    _ = ψ x.val * (y.val * (ψ y.val)⁻¹) * (ψ x.val)⁻¹ * (ψ y.val * y.val⁻¹) * y.val := by group

/-- Multiplicative conjugation in $(G, \circ)$:
$x \circ y \circ \overline{x} = [\phi(x), \phi(y)] y$. -/
theorem mul_conj_val (x y : BiSkew ψ) :
    (x * y * x⁻¹).val =
      ψ.phi x.val * ψ.phi y.val * (ψ.phi x.val)⁻¹ * (ψ.phi y.val)⁻¹ * y.val := by
  change ψ.circleMul (ψ.circleMul x.val y.val) (ψ.circleInv x.val) =
    ψ.phi x.val * ψ.phi y.val * (ψ.phi x.val)⁻¹ * (ψ.phi y.val)⁻¹ * y.val
  rw [circleMul_eq_phi_mul, phi_circleMul, psi_circleMul, circleInv_eq_phi_inv_mul]
  calc
    ψ.phi x.val * ψ.phi y.val * ((ψ.phi x.val)⁻¹ * ψ x.val⁻¹) * (ψ x.val * ψ y.val)
        = ψ.phi x.val * ψ.phi y.val * (ψ.phi x.val)⁻¹ * (ψ x.val⁻¹ * ψ x.val) * ψ y.val := by
      group
    _ = ψ.phi x.val * ψ.phi y.val * (ψ.phi x.val)⁻¹ * ψ y.val := by
      rw [map_inv, inv_mul_cancel, mul_one]
    _ = ψ.phi x.val * ψ.phi y.val * (ψ.phi x.val)⁻¹ * (ψ.phi y.val)⁻¹ *
          (ψ.phi y.val * ψ y.val) := by group
    _ = ψ.phi x.val * ψ.phi y.val * (ψ.phi x.val)⁻¹ * (ψ.phi y.val)⁻¹ * y.val := by
      rw [phi_mul_psi]

/-- If $G$ is commutative, then `BiSkew ψ` is a trivial skew left brace ($g \circ h = g h$). -/
theorem isTrivial_of_comm {A : Type*} [CommGroup A] (ψ : AbelianMap A A) :
    SkewLeftBrace.IsTrivial (BiSkew ψ) := by
  intro x y
  apply ext
  change ψ.circleMul x.val y.val = x.val * y.val
  rw [circleMul_apply, map_inv]
  rw [mul_assoc x.val, mul_comm (ψ x.val)⁻¹ y.val, ← mul_assoc, mul_assoc (x.val * y.val),
    inv_mul_cancel, mul_one]

/-- `Nontrivial` instance transferred from $G$. -/
instance instNontrivial [Nontrivial G] : Nontrivial (BiSkew ψ) :=
  (equiv ψ).symm.injective.nontrivial

/-- `Fintype` instance transferred from $G$. -/
instance instFintype [Fintype G] : Fintype (BiSkew ψ) :=
  Fintype.ofEquiv G (equiv ψ).symm

/-- `Finite` instance transferred from $G$. -/
instance instFinite [Finite G] : Finite (BiSkew ψ) :=
  Finite.of_equiv G (equiv ψ).symm

end BiSkew

/-! ### 3. Koch Brace Blocks $\{\psi_n, \circ_n : n \ge 0\}$ -/

/-- Step function for `iter` together with its commutativity against $\psi$. -/
def iterAux (ψ : AbelianMap G G) :
    ℕ → { f : AbelianMap G G // ∀ a b : G, ψ a * f b = f b * ψ a }
  | 0 => ⟨triv G G, fun _ _ ↦ by simp only [triv_apply, mul_one, one_mul]⟩
  | n + 1 =>
    let prev := iterAux ψ n
    let fprev := prev.1
    let hcomm := prev.2
    have hphi : ∀ g h : G, fprev (ψ.phi (g * h)) = fprev (ψ.phi g) * fprev (ψ.phi h) := by
      intro g h
      have hcomm_f : ∀ x y : G, fprev (x * y) = fprev (y * x) := fprev.map_mul_comm
      have hψgh : ψ (g * h)⁻¹ = ψ h⁻¹ * ψ g⁻¹ := by
        rw [mul_inv_rev, map_mul]
      calc
        fprev (ψ.phi (g * h))
            = fprev (g * h * (ψ h⁻¹ * ψ g⁻¹)) := by rw [phi_apply, hψgh]
        _ = fprev (g * (h * ψ h⁻¹) * ψ g⁻¹) := by group
        _ = fprev (ψ g⁻¹ * (g * (h * ψ h⁻¹))) := hcomm_f _ _
        _ = fprev (ψ g⁻¹ * g * ψ.phi h) := by rw [phi_apply]; group
        _ = fprev (ψ g⁻¹ * g) * fprev (ψ.phi h) := map_mul fprev _ _
        _ = fprev (g * ψ g⁻¹) * fprev (ψ.phi h) := by rw [hcomm_f (ψ g⁻¹) g]
        _ = fprev (ψ.phi g) * fprev (ψ.phi h) := rfl
    let fn : AbelianMap G G :=
      { toFun := fun g ↦ ψ g * fprev (ψ.phi g)
        map_one' := by simp only [map_one, phi_one, mul_one]
        map_mul' := fun g h ↦ by
          rw [map_mul, hphi g h]
          calc
            ψ g * ψ h * (fprev (ψ.phi g) * fprev (ψ.phi h))
                = ψ g * (ψ h * fprev (ψ.phi g)) * fprev (ψ.phi h) := by group
            _ = ψ g * (fprev (ψ.phi g) * ψ h) * fprev (ψ.phi h) := by rw [hcomm h (ψ.phi g)]
            _ = ψ g * fprev (ψ.phi g) * (ψ h * fprev (ψ.phi h)) := by group
        comm' := fun g h ↦ by
          calc
            ψ g * fprev (ψ.phi g) * (ψ h * fprev (ψ.phi h))
                = ψ g * (fprev (ψ.phi g) * ψ h) * fprev (ψ.phi h) := by group
            _ = ψ g * (ψ h * fprev (ψ.phi g)) * fprev (ψ.phi h) := by rw [← hcomm h (ψ.phi g)]
            _ = (ψ g * ψ h) * (fprev (ψ.phi g) * fprev (ψ.phi h)) := by group
            _ = (ψ h * ψ g) * (fprev (ψ.phi h) * fprev (ψ.phi g)) := by
              rw [ψ.comm, fprev.comm]
            _ = ψ h * (ψ g * fprev (ψ.phi h)) * fprev (ψ.phi g) := by group
            _ = ψ h * (fprev (ψ.phi h) * ψ g) * fprev (ψ.phi g) := by rw [hcomm g (ψ.phi h)]
            _ = ψ h * fprev (ψ.phi h) * (ψ g * fprev (ψ.phi g)) := by group }
    ⟨fn, fun a b ↦ by
      change ψ a * (ψ b * fprev (ψ.phi b)) = ψ b * fprev (ψ.phi b) * ψ a
      rw [← mul_assoc, ψ.comm a b, mul_assoc, hcomm a (ψ.phi b), ← mul_assoc]⟩

/-- Recursive sequence of abelian endomorphisms $\psi_n \in \mathrm{Ab}(G)$ (`Koch 2022`):
$\psi_0(g) = 1$ and $\psi_{n+1}(g) = \psi(g) \psi_n(\phi(g))$. -/
def iter (ψ : AbelianMap G G) (n : ℕ) : AbelianMap G G := (iterAux ψ n).1

@[simp, grind =]
theorem iter_zero (ψ : AbelianMap G G) : ψ.iter 0 = triv G G := rfl

@[simp, grind =]
theorem iter_succ_apply (ψ : AbelianMap G G) (n : ℕ) (g : G) :
    ψ.iter (n + 1) g = ψ g * ψ.iter n (ψ.phi g) := rfl

@[simp, grind =]
theorem iter_one (ψ : AbelianMap G G) : ψ.iter 1 = ψ := by
  ext g
  simp only [iter_succ_apply, iter_zero, triv_apply, mul_one]

private theorem comm_iter (ψ : AbelianMap G G) (n : ℕ) (a b : G) :
    ψ a * ψ.iter n b = ψ.iter n b * ψ a :=
  (iterAux ψ n).2 a b

/-- All values of `ψ.iter m` and `ψ.iter n` commute with each other. -/
theorem iter_comm_iter (ψ : AbelianMap G G) (m n : ℕ) (x y : G) :
    ψ.iter m x * ψ.iter n y = ψ.iter n y * ψ.iter m x := by
  induction m generalizing x with
  | zero => simp only [iter_zero, triv_apply, one_mul, mul_one]
  | succ m ihm =>
    rw [iter_succ_apply, mul_assoc, ihm (ψ.phi x), ← mul_assoc, ψ.comm_iter n x y, mul_assoc]

/-- For every $n \ge 0$, the $\phi$-map of $\psi_n$ equals the $n$-fold iterate $\phi^n$ of
$\phi$. -/
theorem phi_iter (ψ : AbelianMap G G) (n : ℕ) (g : G) :
    (ψ.iter n).phi g = ψ.phi^[n] g := by
  induction n generalizing g with
  | zero =>
    simp only [iter_zero, phi_apply, triv_apply, mul_one, Function.iterate_zero, id_eq]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ← ih (ψ.phi g), phi_apply, iter_succ_apply]
    have h1 : ψ.iter k (ψ.phi g⁻¹) = ψ.iter k (ψ.phi g)⁻¹ := by
      rw [phi_apply, phi_apply, mul_inv_rev, ← map_inv, inv_inv, (ψ.iter k).map_mul_comm]
    rw [h1, ← mul_assoc, ← phi_apply, ← phi_apply]

/-- Explicit closed form $\phi(\phi(g)) = \phi(g)$ for an idempotent abelian map $\psi$. -/
theorem phi_phi_of_idempotent (ψ : AbelianMap G G) (hidem : ∀ g : G, ψ (ψ g) = ψ g) (g : G) :
    ψ.phi (ψ.phi g) = ψ.phi g := by
  rw [phi_apply, phi_apply, map_inv, mul_inv_rev, inv_inv, map_mul, map_inv, hidem,
    mul_inv_cancel, mul_one]

/-- For an idempotent abelian map $\psi$, $\phi^n = \phi$ for all $n \ge 1$. -/
theorem phi_iterate_of_idempotent (ψ : AbelianMap G G) (hidem : ∀ g : G, ψ (ψ g) = ψ g)
    {n : ℕ} (hn : 1 ≤ n) (g : G) :
    ψ.phi^[n] g = ψ.phi g := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, Function.iterate_succ_apply', ih,
      phi_phi_of_idempotent ψ hidem]

/-- Commutation relation between $\psi_m$ and $\circ_n$:
$\psi_m(g \circ_n h) = \psi_m(g) \psi_m(h)$. -/
theorem iter_circleMul (ψ : AbelianMap G G) (m n : ℕ) (g h : G) :
    ψ.iter m ((ψ.iter n).circleMul g h) = ψ.iter m g * ψ.iter m h := by
  rw [circleMul_apply, map_mul, map_mul, map_mul, map_inv, map_inv]
  calc
    ψ.iter m g * (ψ.iter m (ψ.iter n g))⁻¹ * ψ.iter m h * ψ.iter m (ψ.iter n g)
        = ψ.iter m g * ((ψ.iter m (ψ.iter n g))⁻¹ * ψ.iter m h) *
            ψ.iter m (ψ.iter n g) := by group
    _ = ψ.iter m g * (ψ.iter m h * (ψ.iter m (ψ.iter n g))⁻¹) *
          ψ.iter m (ψ.iter n g) := by
      rw [← map_inv, (ψ.iter m).comm (ψ.iter n g)⁻¹ h, map_inv]
    _ = ψ.iter m g * ψ.iter m h := by group

/-- Left skew-distributivity between any two operations $\circ_m$ and $\circ_n$ in the Koch brace
block: $g \circ_n (h \circ_m k) = (g \circ_n h) \circ_m \overline{g}^{(m)} \circ_m (g \circ_n k)$.
-/
theorem circleMul_braceBlock (ψ : AbelianMap G G) (m n : ℕ) (g h k : G) :
    (ψ.iter n).circleMul g ((ψ.iter m).circleMul h k) =
      (ψ.iter m).circleMul
        ((ψ.iter m).circleMul ((ψ.iter n).circleMul g h) ((ψ.iter m).circleInv g))
        ((ψ.iter n).circleMul g k) := by
  set ψm := ψ.iter m
  set ψn := ψ.iter n
  have hcm : ∀ x y : G, ψm x * ψn y = ψn y * ψm x := ψ.iter_comm_iter m n
  have hm_n : ∀ x y : G, ψm (ψn.circleMul x y) = ψm x * ψm y := ψ.iter_circleMul m n
  have hcm_inv : ∀ x y : G, ψn y * (ψm x)⁻¹ = (ψm x)⁻¹ * ψn y := by
    intro x y; rw [← map_inv]; exact (hcm x⁻¹ y).symm
  have hphi_prod : ψm.phi (ψn.circleMul g h) * ψm.phi (ψm.circleInv g) =
      g * (ψn g)⁻¹ * h * (ψm h)⁻¹ * ψn g * g⁻¹ := by
    rw [phi_circleInv, phi_apply, phi_apply, map_inv, hm_n, mul_inv_rev, map_inv,
      mul_inv_rev, inv_inv]
    have hcg : ψn.circleMul g h = g * (ψn g)⁻¹ * h * ψn g := by
      rw [circleMul_apply, map_inv]
    rw [hcg]
    calc
      g * (ψn g)⁻¹ * h * ψn g * ((ψm h)⁻¹ * (ψm g)⁻¹) * (ψm g * g⁻¹)
          = g * (ψn g)⁻¹ * h * (ψn g * (ψm h)⁻¹) * ((ψm g)⁻¹ * ψm g) * g⁻¹ := by group
      _ = g * (ψn g)⁻¹ * h * ((ψm h)⁻¹ * ψn g) * 1 * g⁻¹ := by
        rw [hcm_inv h g, inv_mul_cancel]
      _ = g * (ψn g)⁻¹ * h * (ψm h)⁻¹ * ψn g * g⁻¹ := by group
  have hpsi_prod : ψm (ψn.circleMul g h) * ψm (ψm.circleInv g) = ψm h := by
    rw [hm_n, psi_circleInv, map_inv, ψm.comm g h, mul_assoc, mul_inv_cancel, mul_one]
  rw [circleMul_eq_phi_mul (ψ := ψm), circleMul_eq_phi_mul (ψ := ψm), phi_circleMul,
    psi_circleMul, hphi_prod, hpsi_prod]
  rw [circleMul_apply (ψ := ψn), circleMul_apply (ψ := ψn)]
  change g * ψn g⁻¹ * (h * ψm h⁻¹ * k * ψm h) * ψn g =
    g * (ψn g)⁻¹ * h * (ψm h)⁻¹ * ψn g * g⁻¹ * (g * ψn g⁻¹ * k * ψn g) * ψm h
  rw [map_inv, map_inv]
  calc
    g * (ψn g)⁻¹ * (h * (ψm h)⁻¹ * k * ψm h) * ψn g
        = g * (ψn g)⁻¹ * h * (ψm h)⁻¹ * k * (ψm h * ψn g) := by group
    _ = g * (ψn g)⁻¹ * h * (ψm h)⁻¹ * k * (ψn g * ψm h) := by rw [hcm h g]
    _ = g * (ψn g)⁻¹ * h * (ψm h)⁻¹ * ψn g * g⁻¹ * (g * (ψn g)⁻¹ * k * ψn g) * ψm h := by
      group

/-- Type wrapper equipping a group $G$ with the bi-skew brace $(G, \circ_m, \circ_n)$ from the
Koch brace block of $\psi \in \mathrm{Ab}(G)$. Addition corresponds to $\circ_m$ and
multiplication corresponds to $\circ_n$. -/
structure BraceBlock (ψ : AbelianMap G G) (m n : ℕ) where
  /-- Wrap an element of $G$ into `AbelianMap.BraceBlock ψ m n`. -/
  of ::
  /-- Unwrap an element of `AbelianMap.BraceBlock ψ m n` back to $G$. -/
  val : G

namespace BraceBlock

variable {ψ : AbelianMap G G} {m n : ℕ}

@[ext]
theorem ext {x y : BraceBlock ψ m n} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

variable (ψ m n) in
/-- Equivalence between `BraceBlock ψ m n` and $G$. -/
def equiv : BraceBlock ψ m n ≃ G := ⟨val, of, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =]
theorem equiv_apply (x : BraceBlock ψ m n) : equiv ψ m n x = x.val := rfl

@[simp]
theorem equiv_symm_apply (g : G) : (equiv ψ m n).symm g = of g := rfl

@[simp]
theorem val_of (g : G) : (of g : BraceBlock ψ m n).val = g := rfl

@[simp]
theorem of_val (x : BraceBlock ψ m n) : of x.val = x := rfl

/-- Multiplicative group structure on `BraceBlock ψ m n`, corresponding to $(G, \circ_n)$. -/
instance instGroup : Group (BraceBlock ψ m n) where
  one := of 1
  mul x y := of ((ψ.iter n).circleMul x.val y.val)
  inv x := of ((ψ.iter n).circleInv x.val)
  mul_assoc x y z := ext ((ψ.iter n).circleMul_assoc x.val y.val z.val)
  one_mul x := ext ((ψ.iter n).one_circleMul x.val)
  mul_one x := ext ((ψ.iter n).circleMul_one x.val)
  inv_mul_cancel x := ext ((ψ.iter n).circleInv_circleMul x.val)

/-- Additive group structure on `BraceBlock ψ m n`, corresponding to $(G, \circ_m)$. -/
instance instAddGroup : AddGroup (BraceBlock ψ m n) :=
  let _ : Group (BiSkew (ψ.iter m)) := BiSkew.instGroup
  { zero := of 1
    add x y := of ((ψ.iter m).circleMul x.val y.val)
    neg x := of ((ψ.iter m).circleInv x.val)
    sub x y := of ((ψ.iter m).circleMul x.val ((ψ.iter m).circleInv y.val))
    nsmul k x := of ((BiSkew.of x.val : BiSkew (ψ.iter m)) ^ k).val
    zsmul k x := of ((BiSkew.of x.val : BiSkew (ψ.iter m)) ^ k).val
    add_assoc x y z := ext ((ψ.iter m).circleMul_assoc x.val y.val z.val)
    zero_add x := ext ((ψ.iter m).one_circleMul x.val)
    add_zero x := ext ((ψ.iter m).circleMul_one x.val)
    neg_add_cancel x := ext ((ψ.iter m).circleInv_circleMul x.val)
    sub_eq_add_neg _ _ := rfl
    nsmul_zero x := ext (congrArg BiSkew.val (pow_zero (BiSkew.of x.val : BiSkew (ψ.iter m))))
    nsmul_succ k x := ext (congrArg BiSkew.val (pow_succ (BiSkew.of x.val : BiSkew (ψ.iter m)) k))
    zsmul_zero' x := ext (congrArg BiSkew.val (zpow_zero (BiSkew.of x.val : BiSkew (ψ.iter m))))
    zsmul_succ' k x := ext (by
      have h := congrArg BiSkew.val
        (show (BiSkew.of x.val : BiSkew (ψ.iter m)) ^ ((k.succ : ℕ) : ℤ) =
            (BiSkew.of x.val : BiSkew (ψ.iter m)) ^ (k : ℤ) * BiSkew.of x.val by
          rw [zpow_natCast, zpow_natCast, pow_succ])
      exact h)
    zsmul_neg' k x := ext (congrArg BiSkew.val
      (zpow_negSucc (BiSkew.of x.val : BiSkew (ψ.iter m)) k)) }

@[simp, grind =]
theorem val_zero : (0 : BraceBlock ψ m n).val = 1 := rfl

@[simp, grind =]
theorem val_add (x y : BraceBlock ψ m n) :
    (x + y).val = (ψ.iter m).circleMul x.val y.val := rfl

@[simp, grind =]
theorem val_neg (x : BraceBlock ψ m n) : (-x).val = (ψ.iter m).circleInv x.val := rfl

@[simp, grind =]
theorem val_one : (1 : BraceBlock ψ m n).val = 1 := rfl

@[simp, grind =]
theorem val_mul (x y : BraceBlock ψ m n) :
    (x * y).val = (ψ.iter n).circleMul x.val y.val := rfl

@[simp, grind =]
theorem val_inv (x : BraceBlock ψ m n) : x⁻¹.val = (ψ.iter n).circleInv x.val := rfl

/-- Koch's brace block theorem (`Koch 2022`): for all $m, n \ge 0$, $(G, \circ_m, \circ_n)$ is a
bi-skew brace. -/
instance instBiSkewBrace : BiSkewBrace (BraceBlock ψ m n) where
  mul_add x y z := ext (by
    change (ψ.iter n).circleMul x.val ((ψ.iter m).circleMul y.val z.val) =
      (ψ.iter m).circleMul
        ((ψ.iter m).circleMul ((ψ.iter n).circleMul x.val y.val) ((ψ.iter m).circleInv x.val))
        ((ψ.iter n).circleMul x.val z.val)
    exact ψ.circleMul_braceBlock m n x.val y.val z.val)
  add_mul x y z := ext (by
    change (ψ.iter m).circleMul x.val ((ψ.iter n).circleMul y.val z.val) =
      (ψ.iter n).circleMul
        ((ψ.iter n).circleMul ((ψ.iter m).circleMul x.val y.val) ((ψ.iter n).circleInv x.val))
        ((ψ.iter m).circleMul x.val z.val)
    exact ψ.circleMul_braceBlock n m x.val y.val z.val)

end BraceBlock

/-! ### 4. Concrete Non-Abelian Witness -/

/-- There exists a non-abelian group $G$ and an abelian endomorphism $\psi \in \mathrm{Ab}(G)$
yielding a nontrivial non-trivial bi-skew brace `BiSkew ψ` (witnessed on $S_3$ via the sign
homomorphism into $\langle (0\,1) \rangle$). -/
theorem exists_nontrivial_nonabelian_biSkew :
    ∃ (G : Type) (_ : Group G) (ψ : AbelianMap G G),
      Nontrivial G ∧ ¬ SkewLeftBrace.IsTrivial (BiSkew ψ) := by
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have hτ2 : τ * τ = 1 := Equiv.swap_mul_self 0 1
  let ψHom : Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3) :=
    { toFun := fun σ ↦ if Equiv.Perm.sign σ = 1 then 1 else τ
      map_one' := by simp
      map_mul' := fun σ₁ σ₂ ↦ by
        rw [map_mul]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ₁) with h1 | h1 <;>
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ₂) with h2 | h2 <;>
        simp [h1, h2, hτ2] }
  let ψ : AbelianMap (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3)) :=
    { toMonoidHom := ψHom
      comm' := fun σ₁ σ₂ ↦ by
        change ψHom σ₁ * ψHom σ₂ = ψHom σ₂ * ψHom σ₁
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ₁) with h1 | h1 <;>
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ₂) with h2 | h2 <;>
        simp [ψHom, h1, h2] }
  refine ⟨Equiv.Perm (Fin 3), inferInstance, ψ, inferInstance, ?_⟩
  intro htriv
  have h := congrArg BiSkew.val
    (htriv (BiSkew.of τ) (BiSkew.of (Equiv.swap (1 : Fin 3) 2)))
  change τ * ψ τ⁻¹ * Equiv.swap 1 2 * ψ τ = τ * Equiv.swap 1 2 at h
  have hτsign : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)
  have hψτ : ψ τ = τ := by
    change ψHom τ = τ
    simp [ψHom, hτsign]
  have hτinv : τ⁻¹ = τ := by
    rw [inv_eq_iff_mul_eq_one]; exact hτ2
  rw [hτinv, hψτ, hτ2, one_mul] at h
  have h0 := congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) h
  revert h0
  decide

end Endomorphism

end AbelianMap

end Group
