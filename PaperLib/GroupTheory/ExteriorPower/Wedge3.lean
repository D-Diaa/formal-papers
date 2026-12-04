module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-!
# Multiplicative Third Exterior Powers of Commutative Groups

This module constructs the universal alternating multiplicative third exterior power $\Lambda^3 G$
(`Wedge3 G`) of a commutative group $G$, its unit-group specialization `UnitWedge3 A` for a
commutative monoid $A$, and its canonical additive group isomorphism with the third
$\mathbb{Z}$-module exterior power $\bigwedge^3_{\mathbb{Z}} G_{\mathrm{add}}$ of the underlying
additive group `Additive G`:
1. **Alternating multiplicatively trilinear maps**: the predicate `IsAlternatingMulTrilinear` on
   ternary maps $f : G \to G \to G \to M$ into an additive commutative group $M$, together with
   slotwise identity, inversion, transposition, and integer-power consequences.
2. **Universal quotient and triple exterior product**: the relation set `wedge3RelSet`, relation
   subgroup `wedge3RelSubgroup`, quotient group `Wedge3 G`, pure triple wedge `Wedge3.wedge3`
   (`wedge3`), universal lift `Wedge3.lift`, extensionality `Wedge3.hom_ext`, and universal
   equivalence `Wedge3.liftEquiv`.
3. **Functoriality and cyclic vanishing**: functorial pushforwards `Wedge3.map`, `Wedge3.mapEquiv`,
   and `mapWedge3`, preservation of surjectivity `Wedge3.map_surjective`, and vanishing of
   `Wedge3 G` whenever $G$ is cyclic (`wedge3_eq_zero_of_isCyclic`,
   `Wedge3.subsingleton_of_isCyclic`).
4. **Determinant witnesses and exterior-power isomorphism**: the $3 \times 3$ integer determinant
   witness `detMulTrilinearWitness` proving nontriviality of `Wedge3 (Multiplicative (ℤ × ℤ × ℤ))`,
   the correspondence `IsAlternatingMulTrilinear.toAlternatingMap` /
   `isAlternatingMulTrilinear_of_alternatingMap`, and the natural additive isomorphism
   `Wedge3.equivExteriorPower : Wedge3 G ≃+ ⋀[ℤ]^3 (Additive G)`.

## Main declarations

- `IsAlternatingMulTrilinear`, `isAlternatingMulTrilinear_def`, `isAlternatingMulTrilinear_iff`:
  alternating multiplicatively trilinear ternary maps and slotwise algebraic consequences.
- `wedge3RelSet`, `wedge3RelSubgroup`, `Wedge3`, `Wedge3.mkHom`, `UnitWedge3`, `Wedge3.wedge3`:
  construction of $\Lambda^3 G$, $\Lambda^3 A^\times$, and pure triple exterior products.
- `Wedge3.lift`, `Wedge3.hom_ext`, `Wedge3.hom_eq_iff`, `Wedge3.lift_unique`, `Wedge3.liftEquiv`:
  universal property and extensionality of $\Lambda^3 G$.
- `Wedge3.map`, `Wedge3.map_surjective`, `Wedge3.mapEquiv`, `mapWedge3`,
  `wedge3_eq_zero_of_isCyclic`, `Wedge3.subsingleton_of_isCyclic`: functoriality and cyclic
  vanishing.
- `detMulTrilinearWitness`, `wedge3_basis_ne_zero`, `Wedge3.instNontrivialIntProd`,
  `IsAlternatingMulTrilinear.toAlternatingMap`, `isAlternatingMulTrilinear_of_alternatingMap`,
  `Wedge3.equivExteriorPower`, `Wedge3.equivExteriorPower_map`: nontriviality witnesses and natural
  isomorphism with $\bigwedge^3_{\mathbb{Z}} G_{\mathrm{add}}$.
-/

@[expose] public section

section IsAlternatingMulTrilinear

variable {G : Type*} [CommGroup G] {M : Type*} [AddCommGroup M]

/-- For a commutative group $G$ and an additive commutative group $M$, a ternary map
$f : G \to G \to G \to M$ is alternating multiplicatively trilinear if it is a homomorphism in each
argument and vanishes whenever any two arguments coincide. -/
def IsAlternatingMulTrilinear (f : G → G → G → M) : Prop :=
  (∀ u₁ u₂ v w, f (u₁ * u₂) v w = f u₁ v w + f u₂ v w) ∧
  (∀ u v₁ v₂ w, f u (v₁ * v₂) w = f u v₁ w + f u v₂ w) ∧
  (∀ u v w₁ w₂, f u v (w₁ * w₂) = f u v w₁ + f u v w₂) ∧
  (∀ u w, f u u w = 0) ∧ (∀ u v, f u v v = 0) ∧ (∀ u v, f u v u = 0)

/-- Definitional unfolding equation for `IsAlternatingMulTrilinear`. -/
lemma isAlternatingMulTrilinear_def (f : G → G → G → M) :
    IsAlternatingMulTrilinear f =
      ((∀ u₁ u₂ v w, f (u₁ * u₂) v w = f u₁ v w + f u₂ v w) ∧
       (∀ u v₁ v₂ w, f u (v₁ * v₂) w = f u v₁ w + f u v₂ w) ∧
       (∀ u v w₁ w₂, f u v (w₁ * w₂) = f u v w₁ + f u v w₂) ∧
       (∀ u w, f u u w = 0) ∧ (∀ u v, f u v v = 0) ∧ (∀ u v, f u v u = 0)) :=
  rfl

/-- Logical equivalence characterizing `IsAlternatingMulTrilinear` on $f : G \to G \to G \to M$. -/
@[simp, grind =] theorem isAlternatingMulTrilinear_iff {f : G → G → G → M} :
    IsAlternatingMulTrilinear f ↔
      (∀ u₁ u₂ v w, f (u₁ * u₂) v w = f u₁ v w + f u₂ v w) ∧
      (∀ u v₁ v₂ w, f u (v₁ * v₂) w = f u v₁ w + f u v₂ w) ∧
      (∀ u v w₁ w₂, f u v (w₁ * w₂) = f u v w₁ + f u v w₂) ∧
      (∀ u w, f u u w = 0) ∧ (∀ u v, f u v v = 0) ∧ (∀ u v, f u v u = 0) :=
  Iff.rfl

private def homOfMapMul (g : G → M) (hg : ∀ x y, g (x * y) = g x + g y) : Additive G →+ M :=
  AddMonoidHom.mk' (fun a ↦ g (Additive.toMul a)) fun _ _ ↦ hg _ _

private lemma map_swap_of_bilinear (g : G → G → M)
    (hmul₁ : ∀ x₁ x₂ y, g (x₁ * x₂) y = g x₁ y + g x₂ y)
    (hmul₂ : ∀ x y₁ y₂, g x (y₁ * y₂) = g x y₁ + g x y₂)
    (hself : ∀ x, g x x = 0) (x y : G) :
    g x y = -g y x := by
  refine eq_neg_of_add_eq_zero_left ?_
  have h := hself (x * y)
  rw [hmul₁, hmul₂, hmul₂, hself, hself, zero_add, add_zero] at h
  exact h

namespace IsAlternatingMulTrilinear

/-- Multiplicativity in the first argument of an alternating multiplicatively trilinear map. -/
theorem map_mul_left {f : G → G → G → M} (hf : IsAlternatingMulTrilinear f) (u₁ u₂ v w : G) :
    f (u₁ * u₂) v w = f u₁ v w + f u₂ v w :=
  hf.1 u₁ u₂ v w

/-- Multiplicativity in the middle argument of an alternating multiplicatively trilinear map. -/
theorem map_mul_mid {f : G → G → G → M} (hf : IsAlternatingMulTrilinear f) (u v₁ v₂ w : G) :
    f u (v₁ * v₂) w = f u v₁ w + f u v₂ w :=
  hf.2.1 u v₁ v₂ w

/-- Multiplicativity in the third argument of an alternating multiplicatively trilinear map. -/
theorem map_mul_right {f : G → G → G → M} (hf : IsAlternatingMulTrilinear f) (u v w₁ w₂ : G) :
    f u v (w₁ * w₂) = f u v w₁ + f u v w₂ :=
  hf.2.2.1 u v w₁ w₂

/-- Vanishing of an alternating multiplicatively trilinear map when the first two arguments
coincide. -/
theorem map_self_12 {f : G → G → G → M} (hf : IsAlternatingMulTrilinear f) (u w : G) :
    f u u w = 0 :=
  hf.2.2.2.1 u w

/-- Vanishing of an alternating multiplicatively trilinear map when the last two arguments
coincide. -/
theorem map_self_23 {f : G → G → G → M} (hf : IsAlternatingMulTrilinear f) (u v : G) :
    f u v v = 0 :=
  hf.2.2.2.2.1 u v

/-- Vanishing of an alternating multiplicatively trilinear map when the first and third arguments
coincide. -/
theorem map_self_13 {f : G → G → G → M} (hf : IsAlternatingMulTrilinear f) (u v : G) :
    f u v u = 0 :=
  hf.2.2.2.2.2 u v

/-- An alternating multiplicatively trilinear map vanishes when its first argument is $1$. -/
theorem map_one_left {f : G → G → G → M} (hf : IsAlternatingMulTrilinear f) (v w : G) :
    f 1 v w = 0 :=
  map_zero (homOfMapMul (fun x ↦ f x v w) fun u₁ u₂ ↦ hf.map_mul_left u₁ u₂ v w)

/-- An alternating multiplicatively trilinear map vanishes when its middle argument is $1$. -/
theorem map_one_mid {f : G → G → G → M} (hf : IsAlternatingMulTrilinear f) (u w : G) :
    f u 1 w = 0 :=
  map_zero (homOfMapMul (fun x ↦ f u x w) fun v₁ v₂ ↦ hf.map_mul_mid u v₁ v₂ w)

/-- An alternating multiplicatively trilinear map vanishes when its third argument is $1$. -/
theorem map_one_right {f : G → G → G → M} (hf : IsAlternatingMulTrilinear f) (u v : G) :
    f u v 1 = 0 :=
  map_zero (homOfMapMul (fun x ↦ f u v x) fun w₁ w₂ ↦ hf.map_mul_right u v w₁ w₂)

/-- Inversion in the first argument negates an alternating multiplicatively trilinear map. -/
theorem map_inv_left {f : G → G → G → M} (hf : IsAlternatingMulTrilinear f) (u v w : G) :
    f u⁻¹ v w = -f u v w :=
  map_neg (homOfMapMul (fun x ↦ f x v w) fun u₁ u₂ ↦ hf.map_mul_left u₁ u₂ v w)
    (Additive.ofMul u)

/-- Inversion in the middle argument negates an alternating multiplicatively trilinear map. -/
theorem map_inv_mid {f : G → G → G → M} (hf : IsAlternatingMulTrilinear f) (u v w : G) :
    f u v⁻¹ w = -f u v w :=
  map_neg (homOfMapMul (fun x ↦ f u x w) fun v₁ v₂ ↦ hf.map_mul_mid u v₁ v₂ w)
    (Additive.ofMul v)

/-- Inversion in the third argument negates an alternating multiplicatively trilinear map. -/
theorem map_inv_right {f : G → G → G → M} (hf : IsAlternatingMulTrilinear f) (u v w : G) :
    f u v w⁻¹ = -f u v w :=
  map_neg (homOfMapMul (fun x ↦ f u v x) fun w₁ w₂ ↦ hf.map_mul_right u v w₁ w₂)
    (Additive.ofMul w)

/-- Swapping the first two arguments negates an alternating multiplicatively trilinear map. -/
theorem map_swap_12 {f : G → G → G → M} (hf : IsAlternatingMulTrilinear f) (u v w : G) :
    f u v w = -f v u w :=
  map_swap_of_bilinear (fun x y ↦ f x y w) (fun x₁ x₂ y ↦ hf.map_mul_left x₁ x₂ y w)
    (fun x y₁ y₂ ↦ hf.map_mul_mid x y₁ y₂ w) (fun x ↦ hf.map_self_12 x w) u v

/-- Swapping the last two arguments negates an alternating multiplicatively trilinear map. -/
theorem map_swap_23 {f : G → G → G → M} (hf : IsAlternatingMulTrilinear f) (u v w : G) :
    f u v w = -f u w v :=
  map_swap_of_bilinear (fun x y ↦ f u x y) (fun x₁ x₂ y ↦ hf.map_mul_mid u x₁ x₂ y)
    (fun x y₁ y₂ ↦ hf.map_mul_right u x y₁ y₂) (fun x ↦ hf.map_self_23 u x) v w

/-- Swapping the first and third arguments negates an alternating multiplicatively trilinear
map. -/
theorem map_swap_13 {f : G → G → G → M} (hf : IsAlternatingMulTrilinear f) (u v w : G) :
    f u v w = -f w v u :=
  map_swap_of_bilinear (fun x y ↦ f x v y) (fun x₁ x₂ y ↦ hf.map_mul_left x₁ x₂ v y)
    (fun x y₁ y₂ ↦ hf.map_mul_right x v y₁ y₂) (fun x ↦ hf.map_self_13 x v) u w

/-- Integer exponentiation in the first argument pulls out as $\mathbb{Z}$-scalar multiplication
for an alternating multiplicatively trilinear map. -/
theorem map_zpow_left {f : G → G → G → M} (hf : IsAlternatingMulTrilinear f) (u v w : G)
    (n : ℤ) : f (u ^ n) v w = n • f u v w :=
  map_zsmul (homOfMapMul (fun x ↦ f x v w) fun u₁ u₂ ↦ hf.map_mul_left u₁ u₂ v w) n
    (Additive.ofMul u)

/-- Integer exponentiation in the middle argument pulls out as $\mathbb{Z}$-scalar multiplication
for an alternating multiplicatively trilinear map. -/
theorem map_zpow_mid {f : G → G → G → M} (hf : IsAlternatingMulTrilinear f) (u v w : G)
    (n : ℤ) : f u (v ^ n) w = n • f u v w :=
  map_zsmul (homOfMapMul (fun x ↦ f u x w) fun v₁ v₂ ↦ hf.map_mul_mid u v₁ v₂ w) n
    (Additive.ofMul v)

/-- Integer exponentiation in the third argument pulls out as $\mathbb{Z}$-scalar multiplication
for an alternating multiplicatively trilinear map. -/
theorem map_zpow_right {f : G → G → G → M} (hf : IsAlternatingMulTrilinear f) (u v w : G)
    (n : ℤ) : f u v (w ^ n) = n • f u v w :=
  map_zsmul (homOfMapMul (fun x ↦ f u v x) fun w₁ w₂ ↦ hf.map_mul_right u v w₁ w₂) n
    (Additive.ofMul w)

end IsAlternatingMulTrilinear

end IsAlternatingMulTrilinear

section Wedge3Construction

/-- Generating relation set in $\mathbb{Z}[G \times G \times G]$ for the third exterior power
$\Lambda^3 G$ of a commutative group $G$. -/
def wedge3RelSet (G : Type*) [CommGroup G] : Set (FreeAbelianGroup (G × G × G)) :=
  {x | (∃ u₁ u₂ v w : G, x = FreeAbelianGroup.of (u₁ * u₂, v, w) -
        FreeAbelianGroup.of (u₁, v, w) - FreeAbelianGroup.of (u₂, v, w)) ∨
      (∃ u v₁ v₂ w : G, x = FreeAbelianGroup.of (u, v₁ * v₂, w) -
        FreeAbelianGroup.of (u, v₁, w) - FreeAbelianGroup.of (u, v₂, w)) ∨
      (∃ u v w₁ w₂ : G, x = FreeAbelianGroup.of (u, v, w₁ * w₂) -
        FreeAbelianGroup.of (u, v, w₁) - FreeAbelianGroup.of (u, v, w₂)) ∨
      (∃ u w : G, x = FreeAbelianGroup.of (u, u, w)) ∨
      (∃ u v : G, x = FreeAbelianGroup.of (u, v, v)) ∨
      (∃ u v : G, x = FreeAbelianGroup.of (u, v, u))}

/-- Definitional unfolding equation for `wedge3RelSet`. -/
lemma wedge3RelSet_def (G : Type*) [CommGroup G] :
    wedge3RelSet G =
      {x | (∃ u₁ u₂ v w : G, x = FreeAbelianGroup.of (u₁ * u₂, v, w) -
            FreeAbelianGroup.of (u₁, v, w) - FreeAbelianGroup.of (u₂, v, w)) ∨
          (∃ u v₁ v₂ w : G, x = FreeAbelianGroup.of (u, v₁ * v₂, w) -
            FreeAbelianGroup.of (u, v₁, w) - FreeAbelianGroup.of (u, v₂, w)) ∨
          (∃ u v w₁ w₂ : G, x = FreeAbelianGroup.of (u, v, w₁ * w₂) -
            FreeAbelianGroup.of (u, v, w₁) - FreeAbelianGroup.of (u, v, w₂)) ∨
          (∃ u w : G, x = FreeAbelianGroup.of (u, u, w)) ∨
          (∃ u v : G, x = FreeAbelianGroup.of (u, v, v)) ∨
          (∃ u v : G, x = FreeAbelianGroup.of (u, v, u))} :=
  rfl

/-- Defining relation subgroup of $\mathbb{Z}[G \times G \times G]$ for the third exterior power
$\Lambda^3 G$. -/
def wedge3RelSubgroup (G : Type*) [CommGroup G] : AddSubgroup (FreeAbelianGroup (G × G × G)) :=
  AddSubgroup.closure (wedge3RelSet G)

/-- Definitional unfolding equation for `wedge3RelSubgroup`. -/
lemma wedge3RelSubgroup_def (G : Type*) [CommGroup G] :
    wedge3RelSubgroup G = AddSubgroup.closure (wedge3RelSet G) :=
  rfl

/-- The multiplicative third exterior power $\Lambda^3 G$ of a commutative group $G$, constructed
as the quotient of $\mathbb{Z}[G \times G \times G]$ by trilinearity and repeated-entry
relations. -/
def Wedge3 (G : Type*) [CommGroup G] : Type _ :=
  FreeAbelianGroup (G × G × G) ⧸ wedge3RelSubgroup G
deriving AddCommGroup

/-- The third exterior power $\Lambda^3 A^\times$ of the unit group of a commutative monoid $A$. -/
abbrev UnitWedge3 (A : Type*) [CommMonoid A] : Type _ := Wedge3 Aˣ

variable {G : Type*} [CommGroup G]

/-- Canonical additive quotient projection $\mathbb{Z}[G \times G \times G] \to+ \Lambda^3 G$. -/
def Wedge3.mkHom : FreeAbelianGroup (G × G × G) →+ Wedge3 G where
  toFun := QuotientAddGroup.mk
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Definitional evaluation of `Wedge3.mkHom`. -/
lemma Wedge3.mkHom_def (x : FreeAbelianGroup (G × G × G)) :
    Wedge3.mkHom x = QuotientAddGroup.mk x :=
  rfl

/-- A formal linear combination of triples in $G \times G \times G$ projects to zero in
$\Lambda^3 G$ if and only if it lies in `wedge3RelSubgroup G`. -/
lemma Wedge3.mkHom_eq_zero_iff (x : FreeAbelianGroup (G × G × G)) :
    Wedge3.mkHom x = 0 ↔ x ∈ wedge3RelSubgroup G :=
  QuotientAddGroup.eq_zero_iff x

namespace Wedge3

/-- The pure triple exterior product $u \wedge v \wedge w \in \Lambda^3 G$ of $u, v, w \in G$. -/
def wedge3 (u v w : G) : Wedge3 G := QuotientAddGroup.mk (FreeAbelianGroup.of (u, v, w))

end Wedge3

export Wedge3 (wedge3)

/-- Definitional unfolding of `wedge3 u v w` as a quotient class in $\Lambda^3 G$. -/
lemma wedge3_def (u v w : G) :
    wedge3 u v w = QuotientAddGroup.mk (FreeAbelianGroup.of (u, v, w)) :=
  rfl

/-- Expression of `wedge3 u v w` via the canonical additive projection `Wedge3.mkHom`. -/
lemma wedge3_eq_mkHom (u v w : G) :
    wedge3 u v w = Wedge3.mkHom (FreeAbelianGroup.of (u, v, w)) :=
  rfl

/-- The canonical quotient projection $\mathbb{Z}[G \times G \times G] \to+ \Lambda^3 G$ sends a
formal generator $(u, v, w)$ to the pure triple wedge $u \wedge v \wedge w$. -/
@[simp, grind =] theorem Wedge3.mkHom_of (p : G × G × G) :
    Wedge3.mkHom (FreeAbelianGroup.of p) = wedge3 p.1 p.2.1 p.2.2 :=
  rfl

private lemma wedge3_add_of_mem_relSet {a b c : G × G × G}
    (h : FreeAbelianGroup.of a - FreeAbelianGroup.of b - FreeAbelianGroup.of c ∈ wedge3RelSet G) :
    Wedge3.mkHom (FreeAbelianGroup.of a) =
      Wedge3.mkHom (FreeAbelianGroup.of b) + Wedge3.mkHom (FreeAbelianGroup.of c) := by
  rw [← sub_eq_zero, ← map_add, ← map_sub, Wedge3.mkHom_eq_zero_iff, ← sub_sub]
  exact AddSubgroup.subset_closure h

/-- Multiplicativity in the first argument of $\Lambda^3 G$:
$(u_1 u_2) \wedge v \wedge w = u_1 \wedge v \wedge w + u_2 \wedge v \wedge w$. -/
@[simp, grind =] theorem wedge3_mul_left (u₁ u₂ v w : G) :
    wedge3 (u₁ * u₂) v w = wedge3 u₁ v w + wedge3 u₂ v w :=
  wedge3_add_of_mem_relSet (Or.inl ⟨u₁, u₂, v, w, rfl⟩)

/-- Multiplicativity in the middle argument of $\Lambda^3 G$:
$u \wedge (v_1 v_2) \wedge w = u \wedge v_1 \wedge w + u \wedge v_2 \wedge w$. -/
@[simp, grind =] theorem wedge3_mul_mid (u v₁ v₂ w : G) :
    wedge3 u (v₁ * v₂) w = wedge3 u v₁ w + wedge3 u v₂ w :=
  wedge3_add_of_mem_relSet (Or.inr (Or.inl ⟨u, v₁, v₂, w, rfl⟩))

/-- Multiplicativity in the third argument of $\Lambda^3 G$:
$u \wedge v \wedge (w_1 w_2) = u \wedge v \wedge w_1 + u \wedge v \wedge w_2$. -/
@[simp, grind =] theorem wedge3_mul_right (u v w₁ w₂ : G) :
    wedge3 u v (w₁ * w₂) = wedge3 u v w₁ + wedge3 u v w₂ :=
  wedge3_add_of_mem_relSet (Or.inr (Or.inr (Or.inl ⟨u, v, w₁, w₂, rfl⟩)))

/-- Vanishing of the triple exterior product when the first two arguments coincide:
$u \wedge u \wedge w = 0$. -/
@[simp, grind =] theorem wedge3_self_12 (u w : G) : wedge3 u u w = 0 :=
  (Wedge3.mkHom_eq_zero_iff _).2
    (AddSubgroup.subset_closure (Or.inr (Or.inr (Or.inr (Or.inl ⟨u, w, rfl⟩)))))

/-- Vanishing of the triple exterior product when the last two arguments coincide:
$u \wedge v \wedge v = 0$. -/
@[simp, grind =] theorem wedge3_self_23 (u v : G) : wedge3 u v v = 0 :=
  (Wedge3.mkHom_eq_zero_iff _).2
    (AddSubgroup.subset_closure (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨u, v, rfl⟩))))))

/-- Vanishing of the triple exterior product when the first and third arguments coincide:
$u \wedge v \wedge u = 0$. -/
@[simp, grind =] theorem wedge3_self_13 (u v : G) : wedge3 u v u = 0 :=
  (Wedge3.mkHom_eq_zero_iff _).2
    (AddSubgroup.subset_closure (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, v, rfl⟩))))))

/-- The canonical triple exterior product $(u, v, w) \mapsto u \wedge v \wedge w$ into
$\Lambda^3 G$ is alternating multiplicatively trilinear. -/
theorem isAlternatingMulTrilinear_wedge3 : IsAlternatingMulTrilinear (wedge3 (G := G)) :=
  ⟨wedge3_mul_left, wedge3_mul_mid, wedge3_mul_right, wedge3_self_12, wedge3_self_23,
    wedge3_self_13⟩

/-- Vanishing of the triple exterior product when the first argument equals $1$:
$1 \wedge v \wedge w = 0$. -/
@[simp, grind =] theorem wedge3_one_left (v w : G) : wedge3 (1 : G) v w = 0 :=
  isAlternatingMulTrilinear_wedge3.map_one_left v w

/-- Vanishing of the triple exterior product when the middle argument equals $1$:
$u \wedge 1 \wedge w = 0$. -/
@[simp, grind =] theorem wedge3_one_mid (u w : G) : wedge3 u (1 : G) w = 0 :=
  isAlternatingMulTrilinear_wedge3.map_one_mid u w

/-- Vanishing of the triple exterior product when the third argument equals $1$:
$u \wedge v \wedge 1 = 0$. -/
@[simp, grind =] theorem wedge3_one_right (u v : G) : wedge3 u v (1 : G) = 0 :=
  isAlternatingMulTrilinear_wedge3.map_one_right u v

/-- Inversion in the first argument of $\Lambda^3 G$:
$u^{-1} \wedge v \wedge w = -(u \wedge v \wedge w)$. -/
@[simp, grind =] theorem wedge3_inv_left (u v w : G) : wedge3 u⁻¹ v w = -wedge3 u v w :=
  isAlternatingMulTrilinear_wedge3.map_inv_left u v w

/-- Inversion in the middle argument of $\Lambda^3 G$:
$u \wedge v^{-1} \wedge w = -(u \wedge v \wedge w)$. -/
@[simp, grind =] theorem wedge3_inv_mid (u v w : G) : wedge3 u v⁻¹ w = -wedge3 u v w :=
  isAlternatingMulTrilinear_wedge3.map_inv_mid u v w

/-- Inversion in the third argument of $\Lambda^3 G$:
$u \wedge v \wedge w^{-1} = -(u \wedge v \wedge w)$. -/
@[simp, grind =] theorem wedge3_inv_right (u v w : G) : wedge3 u v w⁻¹ = -wedge3 u v w :=
  isAlternatingMulTrilinear_wedge3.map_inv_right u v w

/-- Transposition of the first two arguments in $\Lambda^3 G$ negates the exterior product. -/
theorem wedge3_swap_12 (u v w : G) : wedge3 u v w = -wedge3 v u w :=
  isAlternatingMulTrilinear_wedge3.map_swap_12 u v w

/-- Transposition of the last two arguments in $\Lambda^3 G$ negates the exterior product. -/
theorem wedge3_swap_23 (u v w : G) : wedge3 u v w = -wedge3 u w v :=
  isAlternatingMulTrilinear_wedge3.map_swap_23 u v w

/-- Transposition of the first and third arguments in $\Lambda^3 G$ negates the exterior product. -/
theorem wedge3_swap_13 (u v w : G) : wedge3 u v w = -wedge3 w v u :=
  isAlternatingMulTrilinear_wedge3.map_swap_13 u v w

/-- Integer exponentiation in the first argument of $\Lambda^3 G$:
$(u^n) \wedge v \wedge w = n \cdot (u \wedge v \wedge w)$. -/
@[simp, grind =] theorem wedge3_zpow_left (u v w : G) (n : ℤ) :
    wedge3 (u ^ n) v w = n • wedge3 u v w :=
  isAlternatingMulTrilinear_wedge3.map_zpow_left u v w n

/-- Integer exponentiation in the middle argument of $\Lambda^3 G$:
$u \wedge (v^n) \wedge w = n \cdot (u \wedge v \wedge w)$. -/
@[simp, grind =] theorem wedge3_zpow_mid (u v w : G) (n : ℤ) :
    wedge3 u (v ^ n) w = n • wedge3 u v w :=
  isAlternatingMulTrilinear_wedge3.map_zpow_mid u v w n

/-- Integer exponentiation in the third argument of $\Lambda^3 G$:
$u \wedge v \wedge (w^n) = n \cdot (u \wedge v \wedge w)$. -/
@[simp, grind =] theorem wedge3_zpow_right (u v w : G) (n : ℤ) :
    wedge3 u v (w ^ n) = n • wedge3 u v w :=
  isAlternatingMulTrilinear_wedge3.map_zpow_right u v w n

end Wedge3Construction

section UniversalProperty

variable {G : Type*} [CommGroup G] {M : Type*} [AddCommGroup M]

/-- Universal lifting property of $\Lambda^3 G$: any alternating multiplicatively trilinear map
$f : G \to G \to G \to M$ descends to an additive homomorphism $\Lambda^3 G \to+ M$. -/
def Wedge3.lift (f : G → G → G → M) (hf : IsAlternatingMulTrilinear f) : Wedge3 G →+ M :=
  QuotientAddGroup.lift (wedge3RelSubgroup G)
    (FreeAbelianGroup.lift fun p : G × G × G ↦ f p.1 p.2.1 p.2.2)
    ((AddSubgroup.closure_le _).2 (by
      rcases hf with ⟨hmul₁, hmul₂, hmul₃, hself₁₂, hself₂₃, hself₁₃⟩
      rintro y (⟨u₁, u₂, v, w, rfl⟩ | ⟨u, v₁, v₂, w, rfl⟩ | ⟨u, v, w₁, w₂, rfl⟩ |
          ⟨u, w, rfl⟩ | ⟨u, v, rfl⟩ | ⟨u, v, rfl⟩)
      · simp [AddMonoidHom.mem_ker, hmul₁ u₁ u₂ v w]
      · simp [AddMonoidHom.mem_ker, hmul₂ u v₁ v₂ w]
      · simp [AddMonoidHom.mem_ker, hmul₃ u v w₁ w₂]
      · simp [AddMonoidHom.mem_ker, hself₁₂ u w]
      · simp [AddMonoidHom.mem_ker, hself₂₃ u v]
      · simp [AddMonoidHom.mem_ker, hself₁₃ u v]))

/-- The universal lift of an alternating multiplicatively trilinear map $f$ evaluates to
$f(u, v, w)$ on a pure triple wedge $u \wedge v \wedge w$. -/
@[simp, grind =] theorem Wedge3.lift_wedge3 (f : G → G → G → M) (hf : IsAlternatingMulTrilinear f)
    (u v w : G) : Wedge3.lift f hf (wedge3 u v w) = f u v w :=
  (QuotientAddGroup.lift_mk' (wedge3RelSubgroup G) _ (FreeAbelianGroup.of (u, v, w))).trans
    (FreeAbelianGroup.lift_apply_of (fun p : G × G × G ↦ f p.1 p.2.1 p.2.2) (u, v, w))

/-- Two additive homomorphisms out of $\Lambda^3 G$ are equal if they agree on all pure triple
wedges. -/
@[ext] theorem Wedge3.hom_ext {φ ψ : Wedge3 G →+ M}
    (h : ∀ u v w : G, φ (wedge3 u v w) = ψ (wedge3 u v w)) : φ = ψ := by
  apply QuotientAddGroup.addMonoidHom_ext
  ext ⟨u, v, w⟩
  exact h u v w

/-- Two additive homomorphisms out of $\Lambda^3 G$ are equal if and only if they agree on all
pure triple wedges. -/
theorem Wedge3.hom_eq_iff {φ ψ : Wedge3 G →+ M} :
    φ = ψ ↔ ∀ u v w : G, φ (wedge3 u v w) = ψ (wedge3 u v w) :=
  ⟨fun h u v w ↦ by rw [h], Wedge3.hom_ext⟩

/-- Uniqueness in the universal property of $\Lambda^3 G$: any additive homomorphism
$\varphi : \Lambda^3 G \to+ M$ satisfying $\varphi(u \wedge v \wedge w) = f(u, v, w)$ equals
`Wedge3.lift f hf`. -/
theorem Wedge3.lift_unique {f : G → G → G → M} (hf : IsAlternatingMulTrilinear f)
    {φ : Wedge3 G →+ M} (hφ : ∀ u v w : G, φ (wedge3 u v w) = f u v w) :
    φ = Wedge3.lift f hf :=
  Wedge3.hom_ext fun u v w ↦ (hφ u v w).trans (Wedge3.lift_wedge3 f hf u v w).symm

/-- Universal property of $\Lambda^3 G$ as an equivalence between additive homomorphisms
$\Lambda^3 G \to+ M$ and alternating multiplicatively trilinear maps $G \to G \to G \to M$. -/
def Wedge3.liftEquiv : (Wedge3 G →+ M) ≃ {f : G → G → G → M // IsAlternatingMulTrilinear f} where
  toFun φ := ⟨fun u v w ↦ φ (wedge3 u v w),
    ⟨fun u₁ u₂ v w ↦ (congrArg φ (wedge3_mul_left u₁ u₂ v w)).trans (map_add φ _ _),
      fun u v₁ v₂ w ↦ (congrArg φ (wedge3_mul_mid u v₁ v₂ w)).trans (map_add φ _ _),
      fun u v w₁ w₂ ↦ (congrArg φ (wedge3_mul_right u v w₁ w₂)).trans (map_add φ _ _),
      fun u w ↦ (congrArg φ (wedge3_self_12 u w)).trans (map_zero φ),
      fun u v ↦ (congrArg φ (wedge3_self_23 u v)).trans (map_zero φ),
      fun u v ↦ (congrArg φ (wedge3_self_13 u v)).trans (map_zero φ)⟩⟩
  invFun f := Wedge3.lift f.1 f.2
  left_inv _ := (Wedge3.lift_unique _ fun _ _ _ ↦ rfl).symm
  right_inv f := Subtype.ext <| funext fun u ↦ funext fun v ↦ funext fun w ↦
    Wedge3.lift_wedge3 f.1 f.2 u v w

/-- Underlying ternary map associated to $\varphi : \Lambda^3 G \to+ M$ under `Wedge3.liftEquiv`. -/
@[grind =] theorem Wedge3.liftEquiv_apply_coe (φ : Wedge3 G →+ M) :
    (Wedge3.liftEquiv φ : G → G → G → M) = fun u v w ↦ φ (wedge3 u v w) :=
  rfl

/-- Evaluation of `Wedge3.liftEquiv` on $\varphi : \Lambda^3 G \to+ M$ and $u, v, w \in G$. -/
@[simp, grind =] theorem Wedge3.liftEquiv_apply (φ : Wedge3 G →+ M) (u v w : G) :
    (Wedge3.liftEquiv φ : G → G → G → M) u v w = φ (wedge3 u v w) :=
  rfl

/-- Inverse of `Wedge3.liftEquiv` is given by `Wedge3.lift`. -/
@[simp, grind =] theorem Wedge3.liftEquiv_symm_apply
    (f : {f : G → G → G → M // IsAlternatingMulTrilinear f}) :
    Wedge3.liftEquiv.symm f = Wedge3.lift f.1 f.2 :=
  rfl

end UniversalProperty

section Functoriality

variable {G H K : Type*} [CommGroup G] [CommGroup H] [CommGroup K]

/-- Functorial pushforward $\Lambda^3 \varphi : \Lambda^3 G \to+ \Lambda^3 H$ induced by a group
homomorphism $\varphi : G \to* H$. -/
def Wedge3.map (φ : G →* H) : Wedge3 G →+ Wedge3 H :=
  Wedge3.lift (fun u v w ↦ wedge3 (φ u) (φ v) (φ w))
    ⟨fun u₁ u₂ v w ↦ by simp [map_mul], fun u v₁ v₂ w ↦ by simp [map_mul],
      fun u v w₁ w₂ ↦ by simp [map_mul], fun u w ↦ by simp, fun u v ↦ by simp, fun u v ↦ by simp⟩

/-- The functorial pushforward `Wedge3.map φ` maps $u \wedge v \wedge w$ to
$\varphi(u) \wedge \varphi(v) \wedge \varphi(w)$. -/
@[simp, grind =] theorem Wedge3.map_wedge3 (φ : G →* H) (u v w : G) :
    Wedge3.map φ (wedge3 u v w) = wedge3 (φ u) (φ v) (φ w) :=
  rfl

/-- Functoriality of $\Lambda^3$ preserves the identity group homomorphism. -/
@[simp] theorem Wedge3.map_id : Wedge3.map (MonoidHom.id G) = AddMonoidHom.id (Wedge3 G) := by
  ext u v w
  simp

/-- Functoriality of $\Lambda^3$ preserves composition of group homomorphisms. -/
theorem Wedge3.map_comp (ψ : H →* K) (φ : G →* H) :
    Wedge3.map (ψ.comp φ) = (Wedge3.map ψ).comp (Wedge3.map φ) := by
  ext u v w
  simp

/-- A surjective group homomorphism $\varphi : G \to* H$ induces a surjective additive homomorphism
$\Lambda^3 \varphi : \Lambda^3 G \to+ \Lambda^3 H$. -/
theorem Wedge3.map_surjective {φ : G →* H} (hφ : Function.Surjective φ) :
    Function.Surjective (Wedge3.map φ) := by
  rw [← AddMonoidHom.range_eq_top, eq_top_iff]
  rintro y -
  have hmk : Function.Surjective (Wedge3.mkHom (G := H)) := QuotientAddGroup.mk_surjective
  obtain ⟨z, rfl⟩ := hmk y
  refine FreeAbelianGroup.induction_on z (zero_mem _) ?_ ?_ (fun _ _ ihx ihy ↦ by
    rw [map_add]; exact add_mem ihx ihy)
  · rintro ⟨u, v, w⟩
    obtain ⟨u', rfl⟩ := hφ u
    obtain ⟨v', rfl⟩ := hφ v
    obtain ⟨w', rfl⟩ := hφ w
    exact ⟨wedge3 u' v' w', rfl⟩
  · rintro ⟨u, v, w⟩ ih
    rw [map_neg]
    exact neg_mem ih

/-- Additive group equivalence $\Lambda^3 G \simeq+ \Lambda^3 H$ induced by a multiplicative group
isomorphism $e : G \simeq* H$. -/
def Wedge3.mapEquiv (e : G ≃* H) : Wedge3 G ≃+ Wedge3 H :=
  AddMonoidHom.toAddEquiv (Wedge3.map e.toMonoidHom) (Wedge3.map e.symm.toMonoidHom)
    (by rw [← Wedge3.map_comp]; simp) (by rw [← Wedge3.map_comp]; simp)

/-- Forward action of `Wedge3.mapEquiv e` agrees with `Wedge3.map e.toMonoidHom`. -/
@[simp, grind =] theorem Wedge3.mapEquiv_apply (e : G ≃* H) (x : Wedge3 G) :
    Wedge3.mapEquiv e x = Wedge3.map e.toMonoidHom x :=
  rfl

/-- Inverse action of `Wedge3.mapEquiv e` agrees with `Wedge3.map e.symm.toMonoidHom`. -/
@[grind =] theorem Wedge3.mapEquiv_symm_apply (e : G ≃* H) (y : Wedge3 H) :
    (Wedge3.mapEquiv e).symm y = Wedge3.map e.symm.toMonoidHom y :=
  rfl

/-- The identity group isomorphism induces the identity additive equivalence on $\Lambda^3 G$. -/
@[simp] theorem Wedge3.mapEquiv_refl :
    Wedge3.mapEquiv (MulEquiv.refl G) = AddEquiv.refl (Wedge3 G) := by
  ext x
  simp

/-- Symmetry compatibility of `Wedge3.mapEquiv` with `MulEquiv.symm`. -/
@[simp] theorem Wedge3.mapEquiv_symm (e : G ≃* H) :
    (Wedge3.mapEquiv e).symm = Wedge3.mapEquiv e.symm :=
  rfl

/-- Composition compatibility of `Wedge3.mapEquiv` across multiplicative group equivalences. -/
theorem Wedge3.mapEquiv_trans (e₁ : G ≃* H) (e₂ : H ≃* K) :
    Wedge3.mapEquiv (e₁.trans e₂) = (Wedge3.mapEquiv e₁).trans (Wedge3.mapEquiv e₂) := by
  ext x
  simp only [Wedge3.mapEquiv_apply, AddEquiv.trans_apply]
  exact DFunLike.congr_fun (Wedge3.map_comp e₂.toMonoidHom e₁.toMonoidHom) x

end Functoriality

section UnitFunctoriality

/-- Functorial pushforward $\Lambda^3 A^\times \to+ \Lambda^3 B^\times$ induced by a semiring
homomorphism $f : A \to+* B$ between commutative semirings. -/
def mapWedge3 {A B : Type*} [CommSemiring A] [CommSemiring B] (f : A →+* B) :
    UnitWedge3 A →+ UnitWedge3 B :=
  Wedge3.map (Units.map f.toMonoidHom)

/-- Definitional unfolding equation for `mapWedge3`. -/
lemma mapWedge3_def {A B : Type*} [CommSemiring A] [CommSemiring B] (f : A →+* B) :
    mapWedge3 f = Wedge3.map (Units.map f.toMonoidHom) :=
  rfl

/-- Action of `mapWedge3 f` on a pure triple wedge $u \wedge v \wedge w \in \Lambda^3 A^\times$. -/
@[simp, grind =] theorem mapWedge3_wedge3 {A B : Type*} [CommSemiring A] [CommSemiring B]
    (f : A →+* B) (u v w : Aˣ) :
    mapWedge3 f (wedge3 u v w) =
      wedge3 (Units.map f.toMonoidHom u) (Units.map f.toMonoidHom v)
        (Units.map f.toMonoidHom w) :=
  rfl

/-- Functoriality of $\Lambda^3 A^\times$ preserves the identity semiring homomorphism. -/
@[simp] theorem mapWedge3_id {A : Type*} [CommSemiring A] :
    mapWedge3 (RingHom.id A) = AddMonoidHom.id (UnitWedge3 A) := by
  ext u v w
  simp

/-- Functoriality of $\Lambda^3 A^\times$ preserves composition of semiring homomorphisms. -/
theorem mapWedge3_comp {A B C : Type*} [CommSemiring A] [CommSemiring B] [CommSemiring C]
    (g : B →+* C) (f : A →+* B) :
    mapWedge3 (g.comp f) = (mapWedge3 g).comp (mapWedge3 f) := by
  ext u v w
  rfl

end UnitFunctoriality

section Cyclic

variable {G : Type*} [CommGroup G] [IsCyclic G]

/-- Every pure triple wedge $u \wedge v \wedge w$ in $\Lambda^3 G$ vanishes when $G$ is cyclic. -/
theorem wedge3_eq_zero_of_isCyclic (u v w : G) : wedge3 u v w = 0 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
  obtain ⟨b, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg v)
  obtain ⟨c, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg w)
  simp

/-- The multiplicative third exterior power $\Lambda^3 G$ of a cyclic commutative group $G$ is
trivial. -/
theorem Wedge3.subsingleton_of_isCyclic : Subsingleton (Wedge3 G) := by
  have hid : AddMonoidHom.id (Wedge3 G) = 0 := by
    ext u v w
    simp [wedge3_eq_zero_of_isCyclic]
  exact ⟨fun x y ↦ (DFunLike.congr_fun hid x).trans (DFunLike.congr_fun hid y).symm⟩

end Cyclic

section DeterminantWitness

/-- Explicit $3 \times 3$ integer determinant map on the multiplicative group of $\mathbb{Z}^3$. -/
def detMulTrilinearWitness (u v w : Multiplicative (ℤ × ℤ × ℤ)) : ℤ :=
  let a := Multiplicative.toAdd u
  let b := Multiplicative.toAdd v
  let c := Multiplicative.toAdd w
  a.1 * (b.2.1 * c.2.2 - b.2.2 * c.2.1) - a.2.1 * (b.1 * c.2.2 - b.2.2 * c.1) +
    a.2.2 * (b.1 * c.2.1 - b.2.1 * c.1)

/-- Definitional unfolding equation for `detMulTrilinearWitness`. -/
lemma detMulTrilinearWitness_def (u v w : Multiplicative (ℤ × ℤ × ℤ)) :
    detMulTrilinearWitness u v w =
      (Multiplicative.toAdd u).1 *
          ((Multiplicative.toAdd v).2.1 * (Multiplicative.toAdd w).2.2 -
            (Multiplicative.toAdd v).2.2 * (Multiplicative.toAdd w).2.1) -
        (Multiplicative.toAdd u).2.1 *
          ((Multiplicative.toAdd v).1 * (Multiplicative.toAdd w).2.2 -
            (Multiplicative.toAdd v).2.2 * (Multiplicative.toAdd w).1) +
        (Multiplicative.toAdd u).2.2 *
          ((Multiplicative.toAdd v).1 * (Multiplicative.toAdd w).2.1 -
            (Multiplicative.toAdd v).2.1 * (Multiplicative.toAdd w).1) :=
  rfl

/-- The $3 \times 3$ integer determinant on the multiplicative group of $\mathbb{Z}^3$ is
alternating multiplicatively trilinear. -/
theorem isAlternatingMulTrilinear_detMulTrilinearWitness :
    IsAlternatingMulTrilinear detMulTrilinearWitness :=
  ⟨fun _ _ _ _ ↦ by
      simp only [detMulTrilinearWitness, toAdd_mul, Prod.fst_add, Prod.snd_add]; ring,
    fun _ _ _ _ ↦ by
      simp only [detMulTrilinearWitness, toAdd_mul, Prod.fst_add, Prod.snd_add]; ring,
    fun _ _ _ _ ↦ by
      simp only [detMulTrilinearWitness, toAdd_mul, Prod.fst_add, Prod.snd_add]; ring,
    fun _ _ ↦ by simp only [detMulTrilinearWitness]; ring,
    fun _ _ ↦ by simp only [detMulTrilinearWitness]; ring,
    fun _ _ ↦ by simp only [detMulTrilinearWitness]; ring⟩

/-- The $3 \times 3$ integer determinant evaluates to $1$ on the standard basis triple of
$\mathbb{Z}^3$. -/
@[simp] theorem detMulTrilinearWitness_basis :
    detMulTrilinearWitness (Multiplicative.ofAdd (1, 0, 0)) (Multiplicative.ofAdd (0, 1, 0))
      (Multiplicative.ofAdd (0, 0, 1)) = 1 := by
  decide

/-- Non-vacuity witness: there exists an alternating multiplicatively trilinear map on the
multiplicative group of $\mathbb{Z}^3$. -/
theorem exists_isAlternatingMulTrilinear :
    ∃ f : Multiplicative (ℤ × ℤ × ℤ) → Multiplicative (ℤ × ℤ × ℤ) →
      Multiplicative (ℤ × ℤ × ℤ) → ℤ,
      IsAlternatingMulTrilinear f :=
  ⟨detMulTrilinearWitness, isAlternatingMulTrilinear_detMulTrilinearWitness⟩

/-- The constant map $\Gamma_3^3 \to \mathbb{Z}$ with value $1$ on the multiplicative group of
$\mathbb{Z}^3$ is not alternating multiplicatively trilinear. -/
theorem not_isAlternatingMulTrilinear_const_one :
    ¬ IsAlternatingMulTrilinear (fun (_ _ _ : Multiplicative (ℤ × ℤ × ℤ)) ↦ (1 : ℤ)) :=
  fun h ↦ one_ne_zero (h.map_self_12 1 1)

/-- Non-tautology witness: the constant map $1$ on the multiplicative group of $\mathbb{Z}^3$ is
not alternating multiplicatively trilinear. -/
theorem exists_not_isAlternatingMulTrilinear :
    ∃ f : Multiplicative (ℤ × ℤ × ℤ) → Multiplicative (ℤ × ℤ × ℤ) →
      Multiplicative (ℤ × ℤ × ℤ) → ℤ,
      ¬ IsAlternatingMulTrilinear f :=
  ⟨fun _ _ _ ↦ 1, not_isAlternatingMulTrilinear_const_one⟩

/-- The standard basis pure triple wedge $e_1 \wedge e_2 \wedge e_3$ in $\Lambda^3(\mathbb{Z}^3)$
is nonzero. -/
theorem wedge3_basis_ne_zero :
    wedge3 (Multiplicative.ofAdd ((1, 0, 0) : ℤ × ℤ × ℤ)) (Multiplicative.ofAdd (0, 1, 0))
      (Multiplicative.ofAdd (0, 0, 1)) ≠ 0 := by
  intro h
  have h1 : Wedge3.lift detMulTrilinearWitness isAlternatingMulTrilinear_detMulTrilinearWitness
      (wedge3 (Multiplicative.ofAdd (1, 0, 0)) (Multiplicative.ofAdd (0, 1, 0))
        (Multiplicative.ofAdd (0, 0, 1))) = 0 := by
    rw [h, map_zero]
  rw [Wedge3.lift_wedge3, detMulTrilinearWitness_basis] at h1
  exact one_ne_zero h1

/-- The third multiplicative exterior power $\Lambda^3(\mathbb{Z}^3)$ is a nontrivial abelian
group. -/
instance Wedge3.instNontrivialIntProd : Nontrivial (Wedge3 (Multiplicative (ℤ × ℤ × ℤ))) :=
  ⟨⟨_, 0, wedge3_basis_ne_zero⟩⟩

end DeterminantWitness

section ExteriorPowerIso

section AlternatingBridge

variable {G : Type*} [CommGroup G] {M : Type*} [AddCommGroup M]

private lemma update_fin3_0 {α : Type*} (a b c x : α) :
    Function.update ![a, b, c] 0 x = ![x, b, c] := by
  ext i; fin_cases i <;> rfl

private lemma update_fin3_1 {α : Type*} (a b c x : α) :
    Function.update ![a, b, c] 1 x = ![a, x, c] := by
  ext i; fin_cases i <;> rfl

private lemma update_fin3_2 {α : Type*} (a b c x : α) :
    Function.update ![a, b, c] 2 x = ![a, b, x] := by
  ext i; fin_cases i <;> rfl

private lemma map_update_add_aux [DecidableEq (Fin 3)] {f : G → G → G → M}
    (hf : IsAlternatingMulTrilinear f) (v : Fin 3 → Additive G) (i : Fin 3)
    (x y : Additive G) :
    f (Additive.toMul (Function.update v i (x + y) 0))
      (Additive.toMul (Function.update v i (x + y) 1))
      (Additive.toMul (Function.update v i (x + y) 2)) =
    f (Additive.toMul (Function.update v i x 0))
      (Additive.toMul (Function.update v i x 1))
      (Additive.toMul (Function.update v i x 2)) +
    f (Additive.toMul (Function.update v i y 0))
      (Additive.toMul (Function.update v i y 1))
      (Additive.toMul (Function.update v i y 2)) := by
  fin_cases i
  · simp only [Fin.zero_eta, Function.update_self,
      Function.update_of_ne (by omega : (1 : Fin 3) ≠ 0),
      Function.update_of_ne (by omega : (2 : Fin 3) ≠ 0), toMul_add]
    exact hf.map_mul_left _ _ _ _
  · simp only [Fin.mk_one, Function.update_self,
      Function.update_of_ne (by omega : (0 : Fin 3) ≠ 1),
      Function.update_of_ne (by omega : (2 : Fin 3) ≠ 1), toMul_add]
    exact hf.map_mul_mid _ _ _ _
  · simp only [Fin.reduceFinMk, Function.update_self,
      Function.update_of_ne (by omega : (0 : Fin 3) ≠ 2),
      Function.update_of_ne (by omega : (1 : Fin 3) ≠ 2), toMul_add]
    exact hf.map_mul_right _ _ _ _

/-- Convert an alternating multiplicatively trilinear map $f : G \to G \to G \to M$ into a
$\mathbb{Z}$-linear alternating map on $(\mathrm{Additive}\;G)^3$. -/
def IsAlternatingMulTrilinear.toAlternatingMap {f : G → G → G → M}
    (hf : IsAlternatingMulTrilinear f) : Additive G [⋀^Fin 3]→ₗ[ℤ] M where
  toFun v := f (Additive.toMul (v 0)) (Additive.toMul (v 1)) (Additive.toMul (v 2))
  map_update_add' v i x y := by exact map_update_add_aux hf v i x y
  map_update_smul' v i c x := by
    exact map_zsmul
      (AddMonoidHom.mk'
        (fun a ↦ f (Additive.toMul (Function.update v i a 0))
          (Additive.toMul (Function.update v i a 1))
          (Additive.toMul (Function.update v i a 2)))
        (map_update_add_aux hf v i))
      c x
  map_eq_zero_of_eq' v i j hv hij := by
    fin_cases i <;> fin_cases j <;> try contradiction
    · dsimp at hv; rw [hv]; exact hf.map_self_12 _ _
    · dsimp at hv; rw [hv]; exact hf.map_self_13 _ _
    · dsimp at hv; rw [← hv]; exact hf.map_self_12 _ _
    · dsimp at hv; rw [hv]; exact hf.map_self_23 _ _
    · dsimp at hv; rw [← hv]; exact hf.map_self_13 _ _
    · dsimp at hv; rw [← hv]; exact hf.map_self_23 _ _

/-- Applying `hf.toAlternatingMap` evaluates $f$ on the multiplicative components of a triple in
$(\mathrm{Additive}\;G)^3$. -/
@[simp, grind =] theorem IsAlternatingMulTrilinear.toAlternatingMap_apply {f : G → G → G → M}
    (hf : IsAlternatingMulTrilinear f) (v : Fin 3 → Additive G) :
    hf.toAlternatingMap v =
      f (Additive.toMul (v 0)) (Additive.toMul (v 1)) (Additive.toMul (v 2)) :=
  rfl

/-- Any $\mathbb{Z}$-linear alternating map on $(\mathrm{Additive}\;G)^3$ defines an alternating
multiplicatively trilinear map $G \to G \to G \to M$. -/
theorem isAlternatingMulTrilinear_of_alternatingMap (F : Additive G [⋀^Fin 3]→ₗ[ℤ] M) :
    IsAlternatingMulTrilinear
      (fun u v w : G ↦ F ![Additive.ofMul u, Additive.ofMul v, Additive.ofMul w]) := by
  refine ⟨fun u₁ u₂ v w ↦ ?_, fun u v₁ v₂ w ↦ ?_, fun u v w₁ w₂ ↦ ?_,
    fun u w ↦ ?_, fun u v ↦ ?_, fun u v ↦ ?_⟩
  · have h := F.map_update_add ![Additive.ofMul u₁, Additive.ofMul v, Additive.ofMul w] 0
      (Additive.ofMul u₁) (Additive.ofMul u₂)
    simp only [update_fin3_0, ← ofMul_mul] at h
    exact h
  · have h := F.map_update_add ![Additive.ofMul u, Additive.ofMul v₁, Additive.ofMul w] 1
      (Additive.ofMul v₁) (Additive.ofMul v₂)
    simp only [update_fin3_1, ← ofMul_mul] at h
    exact h
  · have h := F.map_update_add ![Additive.ofMul u, Additive.ofMul v, Additive.ofMul w₁] 2
      (Additive.ofMul w₁) (Additive.ofMul w₂)
    simp only [update_fin3_2, ← ofMul_mul] at h
    exact h
  · exact F.map_eq_zero_of_eq ![Additive.ofMul u, Additive.ofMul u, Additive.ofMul w]
      (i := 0) (j := 1) rfl (by decide)
  · exact F.map_eq_zero_of_eq ![Additive.ofMul u, Additive.ofMul v, Additive.ofMul v]
      (i := 1) (j := 2) rfl (by decide)
  · exact F.map_eq_zero_of_eq ![Additive.ofMul u, Additive.ofMul v, Additive.ofMul u]
      (i := 0) (j := 2) rfl (by decide)

end AlternatingBridge

/-- Canonical additive group isomorphism
$\Lambda^3 G \simeq+ \bigwedge^3_{\mathbb{Z}} \mathrm{Additive}(G)$ between the multiplicative
third exterior power of a commutative group $G$ and the third $\mathbb{Z}$-module exterior power
of its underlying additive group. -/
noncomputable def Wedge3.equivExteriorPower (G : Type*) [CommGroup G] :
    Wedge3 G ≃+ ⋀[ℤ]^3 (Additive G) :=
  AddMonoidHom.toAddEquiv
    (Wedge3.lift
      (fun u v w ↦ exteriorPower.ιMulti ℤ 3 ![Additive.ofMul u, Additive.ofMul v, Additive.ofMul w])
      (isAlternatingMulTrilinear_of_alternatingMap (exteriorPower.ιMulti ℤ 3)))
    (exteriorPower.alternatingMapLinearEquiv
      (isAlternatingMulTrilinear_wedge3 (G := G)).toAlternatingMap).toAddMonoidHom
    (Wedge3.hom_ext fun u v w ↦ by simp)
    (by
      let f₁ : Wedge3 G →+ ⋀[ℤ]^3 (Additive G) := Wedge3.lift
        (fun u v w ↦
          exteriorPower.ιMulti ℤ 3 ![Additive.ofMul u, Additive.ofMul v, Additive.ofMul w])
        (isAlternatingMulTrilinear_of_alternatingMap (exteriorPower.ιMulti ℤ 3))
      let f₂ : ⋀[ℤ]^3 (Additive G) →+ Wedge3 G := (exteriorPower.alternatingMapLinearEquiv
        (isAlternatingMulTrilinear_wedge3 (G := G)).toAlternatingMap).toAddMonoidHom
      have hlin : (f₁.comp f₂).toIntLinearMap = LinearMap.id :=
        exteriorPower.linearMap_ext <| AlternatingMap.ext fun m ↦ by
          have hm : ![m 0, m 1, m 2] = m := by ext i; fin_cases i <;> rfl
          simp [f₁, f₂, hm]
      exact AddMonoidHom.ext fun y ↦ DFunLike.congr_fun hlin y)

variable {G H : Type*} [CommGroup G] [CommGroup H]

/-- Forward action of `Wedge3.equivExteriorPower G` on a pure triple wedge
$u \wedge v \wedge w \in \Lambda^3 G$. -/
@[simp, grind =] theorem Wedge3.equivExteriorPower_apply_wedge3 (u v w : G) :
    Wedge3.equivExteriorPower G (wedge3 u v w) =
      exteriorPower.ιMulti ℤ 3 ![Additive.ofMul u, Additive.ofMul v, Additive.ofMul w] :=
  Wedge3.lift_wedge3
    (fun u v w ↦ exteriorPower.ιMulti ℤ 3 ![Additive.ofMul u, Additive.ofMul v, Additive.ofMul w])
    (isAlternatingMulTrilinear_of_alternatingMap (exteriorPower.ιMulti ℤ 3)) u v w

/-- Inverse action of `Wedge3.equivExteriorPower G` on a pure exterior-power generator
`exteriorPower.ιMulti ℤ 3 m`. -/
@[simp, grind =] theorem Wedge3.equivExteriorPower_symm_apply_ιMulti (m : Fin 3 → Additive G) :
    (Wedge3.equivExteriorPower G).symm (exteriorPower.ιMulti ℤ 3 m) =
      wedge3 (Additive.toMul (m 0)) (Additive.toMul (m 1)) (Additive.toMul (m 2)) := by
  rw [AddEquiv.symm_apply_eq, Wedge3.equivExteriorPower_apply_wedge3]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- Naturality of `Wedge3.equivExteriorPower` with respect to a group homomorphism
$\varphi : G \to* H$. -/
theorem Wedge3.equivExteriorPower_map (φ : G →* H) (x : Wedge3 G) :
    Wedge3.equivExteriorPower H (Wedge3.map φ x) =
      exteriorPower.map 3 (MonoidHom.toAdditive φ).toIntLinearMap
        (Wedge3.equivExteriorPower G x) := by
  let lhs : Wedge3 G →+ ⋀[ℤ]^3 (Additive H) :=
    (Wedge3.equivExteriorPower H).toAddMonoidHom.comp (Wedge3.map φ)
  let rhs : Wedge3 G →+ ⋀[ℤ]^3 (Additive H) :=
    (exteriorPower.map 3 (MonoidHom.toAdditive φ).toIntLinearMap).toAddMonoidHom.comp
      (Wedge3.equivExteriorPower G).toAddMonoidHom
  have hhom : lhs = rhs := by
    ext u v w
    simp only [lhs, rhs, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      Wedge3.map_wedge3, Wedge3.equivExteriorPower_apply_wedge3, LinearMap.toAddMonoidHom_coe,
      exteriorPower.map_apply_ιMulti]
    congr 1
  exact DFunLike.congr_fun hhom x

end ExteriorPowerIso
