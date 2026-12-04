module

public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.SemidirectProduct

import Mathlib.Tactic.Group

/-!
# Mapping Tori of Group Endomorphisms and Free-by-Cyclic Semidirect Products

This module develops the semidirect-product and group-presentation models of mapping tori of group
endomorphisms and automorphisms, together with their universal property and canonical isomorphisms:
- `FreeByCyclic`: the external semidirect product $F \rtimes_\psi \mathbb{Z}$ associated to a group
  $F$ and an automorphism $\psi : F \simeq^* F$, where $n \in \mathbb{Z}$ acts on $F$ on the left
  by $\psi^{-n}$ so that right conjugation by `FreeByCyclic.t` applies $\psi$.
- `FreeByCyclic.mulEquivSymm`: the canonical inverse-automorphism symmetry isomorphism
  $F \rtimes_\psi \mathbb{Z} \simeq^* F \rtimes_{\psi^{-1}} \mathbb{Z}$ fixing $\mathrm{inl}(f)$
  and sending $t_\psi \mapsto t_{\psi^{-1}}^{-1}$.
- `groupMappingTorusRels`, `GroupMappingTorus`: the relator set and presented group
  $M(\varphi) = \langle F, t \mid t^{-1} f t = \varphi(f) \rangle$ of any group endomorphism
  $\varphi : F \to^* F$, equipped with `GroupMappingTorus.lift`, `GroupMappingTorus.lift_unique`,
  `GroupMappingTorus.degreeHom`, and `GroupMappingTorus.hom_ext`.
- `groupMappingTorusMulEquivFreeByCyclic`: the canonical group isomorphism
  $M(\psi) \simeq^* F \rtimes_\psi \mathbb{Z}$ when $\varphi = \psi$ is an automorphism.

## Main declarations

- `FreeByCyclic`, `FreeByCyclic.t`, `FreeByCyclic.t_ne_one`, `FreeByCyclic.instNontrivial`: the
  semidirect product $F \rtimes_\psi \mathbb{Z}$, its stable letter $t_\psi = (1, 1)$, and its
  nontriviality.
- `FreeByCyclic.mulEquivSymm`: the symmetry isomorphism
  $F \rtimes_\psi \mathbb{Z} \simeq^* F \rtimes_{\psi^{-1}} \mathbb{Z}$.
- `groupMappingTorusRels`, `GroupMappingTorus`, `GroupMappingTorus.inl`, `GroupMappingTorus.t`,
  `GroupMappingTorus.degreeHom`, `GroupMappingTorus.t_ne_one`, `GroupMappingTorus.instNontrivial`:
  the mapping torus presentation $M(\varphi)$, its base homomorphism, stable letter, degree
  homomorphism onto `Multiplicative ℤ`, and nontriviality.
- `GroupMappingTorus.lift`, `GroupMappingTorus.lift_unique`, `GroupMappingTorus.existsUnique_lift`,
  `GroupMappingTorus.hom_ext`: the universal property and homomorphism extensionality principle of
  `GroupMappingTorus`.
- `GroupMappingTorus.toFreeByCyclic`, `GroupMappingTorus.ofFreeByCyclic`,
  `groupMappingTorusMulEquivFreeByCyclic`: the mutually inverse homomorphisms and group isomorphism
  $M(\psi) \simeq^* F \rtimes_\psi \mathbb{Z}$.
-/

@[expose] public section

section MappingTorus

variable {F : Type*} [Group F]

variable (F) in
/-- The semidirect product $F \rtimes_\psi \mathbb{Z}$ associated to a group $F$ and an
automorphism $\psi : F \simeq^* F$, where $1 \in \mathbb{Z}$ acts on $F$ by left conjugation via
$\psi^{-1}$ so that right conjugation $t_\psi^{-1} \mathrm{inl}(f) t_\psi$ applies $\psi(f)$. -/
abbrev FreeByCyclic (ψ : F ≃* F) : Type _ :=
  F ⋊[zpowersHom (MulAut F) ψ⁻¹] Multiplicative ℤ

namespace FreeByCyclic

/-- The semidirect product `FreeByCyclic F ψ` is nontrivial for every group `F` and automorphism
`ψ`, since the infinite cyclic factor `Multiplicative ℤ` embeds injectively. -/
instance instNontrivial (ψ : F ≃* F) : Nontrivial (FreeByCyclic F ψ) :=
  SemidirectProduct.inr_injective.nontrivial

/-- The stable letter $t_\psi = (1, 1)$ in `FreeByCyclic F ψ`. -/
def t (ψ : F ≃* F) : FreeByCyclic F ψ :=
  SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ))

/-- Definitional unfolding of `FreeByCyclic.t` as `SemidirectProduct.inr` at $1 \in \mathbb{Z}$. -/
theorem t_def (ψ : F ≃* F) : t ψ = SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) := rfl

/-- The base-group component of the stable letter `FreeByCyclic.t` is `1`. -/
@[simp, grind =]
theorem left_t (ψ : F ≃* F) : (t ψ).left = 1 := rfl

/-- The cyclic-factor component of `FreeByCyclic.t` is `Multiplicative.ofAdd 1`. -/
@[simp, grind =]
theorem right_t (ψ : F ≃* F) : (t ψ).right = Multiplicative.ofAdd 1 := rfl

/-- Raising `FreeByCyclic.t` to an integer power $n$ gives
`SemidirectProduct.inr (Multiplicative.ofAdd n)`. -/
theorem t_zpow (ψ : F ≃* F) (n : ℤ) :
    (t ψ) ^ n = SemidirectProduct.inr (Multiplicative.ofAdd n) := by
  rw [t_def, ← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]

/-- The right-factor projection `SemidirectProduct.rightHom` sends `FreeByCyclic.t` to
`Multiplicative.ofAdd 1`. -/
@[simp, grind =]
theorem rightHom_t (ψ : F ≃* F) :
    SemidirectProduct.rightHom (t ψ) = Multiplicative.ofAdd (1 : ℤ) := rfl

/-- The right-factor projection `SemidirectProduct.rightHom` sends $(t_\psi)^n$ to
`Multiplicative.ofAdd n` for every $n \in \mathbb{Z}$. -/
theorem rightHom_t_zpow (ψ : F ≃* F) (n : ℤ) :
    SemidirectProduct.rightHom ((t ψ) ^ n) = Multiplicative.ofAdd n := by
  rw [t_zpow, SemidirectProduct.rightHom_inr]

/-- The stable letter `FreeByCyclic.t` is non-identity in `FreeByCyclic F ψ`. -/
theorem t_ne_one (ψ : F ≃* F) : t ψ ≠ 1 := by
  intro h
  have h1 := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.rightHom) h
  simp at h1

/-- Right conjugation of `SemidirectProduct.inl f` by `FreeByCyclic.t` applies $\psi$. -/
@[simp, grind =]
theorem t_inv_mul_inl_mul_t (ψ : F ≃* F) (f : F) :
    (t ψ)⁻¹ * SemidirectProduct.inl f * t ψ =
      (SemidirectProduct.inl (ψ f) : FreeByCyclic F ψ) := by
  rw [t_def, ← map_inv, ← SemidirectProduct.inl_aut_inv, zpowersHom_apply, toAdd_ofAdd, zpow_one,
    inv_inv]

/-- Right conjugation of `SemidirectProduct.inl f` by $t_\psi^n$ applies $\psi^n$. -/
theorem t_zpow_inv_mul_inl_mul_t_zpow (ψ : F ≃* F) (n : ℤ) (f : F) :
    (t ψ) ^ (-n) * SemidirectProduct.inl f * (t ψ) ^ n =
      (SemidirectProduct.inl ((ψ ^ n) f) : FreeByCyclic F ψ) := by
  rw [zpow_neg, t_zpow, ← map_inv, ← SemidirectProduct.inl_aut_inv, zpowersHom_apply, toAdd_ofAdd,
    inv_zpow, inv_inv]

/-- Every element $x \in F \rtimes_\psi \mathbb{Z}$ decomposes canonically as
$\mathrm{inl}(x.\mathrm{left}) \cdot t_\psi^{\mathrm{toAdd}(x.\mathrm{right})}$. -/
theorem eq_inl_mul_t_zpow (ψ : F ≃* F) (x : FreeByCyclic F ψ) :
    SemidirectProduct.inl x.left * (t ψ) ^ (Multiplicative.toAdd x.right) = x := by
  rw [t_zpow, ofAdd_toAdd]
  exact SemidirectProduct.inl_left_mul_inr_right x

/-- The canonical inverse-automorphism symmetry isomorphism between `FreeByCyclic F ψ` and
`FreeByCyclic F ψ.symm` fixing $\mathrm{inl}(f)$ and sending $t_\psi \mapsto t_{\psi^{-1}}^{-1}$. -/
def mulEquivSymm (ψ : F ≃* F) : FreeByCyclic F ψ ≃* FreeByCyclic F ψ.symm :=
  SemidirectProduct.congr (MulEquiv.refl F) (MulEquiv.inv (Multiplicative ℤ)) (fun g ↦ by
    obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective g
    ext f
    simp [zpowersHom])

/-- Definitional unfolding of `FreeByCyclic.mulEquivSymm` via `SemidirectProduct.congr`. -/
theorem mulEquivSymm_def (ψ : F ≃* F) :
    mulEquivSymm ψ =
      SemidirectProduct.congr (MulEquiv.refl F) (MulEquiv.inv (Multiplicative ℤ)) (fun g ↦ by
        obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective g
        ext f
        simp [zpowersHom]) := rfl

/-- `FreeByCyclic.mulEquivSymm` fixes embedded base elements `SemidirectProduct.inl f`. -/
@[simp, grind =]
theorem mulEquivSymm_inl (ψ : F ≃* F) (f : F) :
    mulEquivSymm ψ (SemidirectProduct.inl f) =
      (SemidirectProduct.inl f : FreeByCyclic F ψ.symm) := rfl

/-- `FreeByCyclic.mulEquivSymm` sends `FreeByCyclic.t ψ` to `(t ψ.symm)⁻¹`. -/
@[simp, grind =]
theorem mulEquivSymm_t (ψ : F ≃* F) : mulEquivSymm ψ (t ψ) = (t ψ.symm)⁻¹ := by
  rw [t_def, t_def, ← map_inv]
  rfl

/-- The inverse of `FreeByCyclic.mulEquivSymm` fixes `SemidirectProduct.inl f`. -/
@[simp, grind =]
theorem mulEquivSymm_symm_inl (ψ : F ≃* F) (f : F) :
    (mulEquivSymm ψ).symm (SemidirectProduct.inl (φ := zpowersHom (MulAut F) ψ) f) =
      (SemidirectProduct.inl f : FreeByCyclic F ψ) := rfl

/-- The inverse of `FreeByCyclic.mulEquivSymm` sends `FreeByCyclic.t ψ.symm` to `(t ψ)⁻¹`. -/
@[simp, grind =]
theorem mulEquivSymm_symm_t (ψ : F ≃* F) : (mulEquivSymm ψ).symm (t ψ.symm) = (t ψ)⁻¹ := by
  apply (mulEquivSymm ψ).injective
  rw [MulEquiv.apply_symm_apply, map_inv, mulEquivSymm_t, inv_inv]

end FreeByCyclic

variable (F) in
/-- The relator set in `FreeGroup (F ⊕ Unit)` presenting the mapping torus of an endomorphism
$\varphi : F \to^* F$, consisting of the multiplication-table relators of $F$ together with the
conjugation relators $t^{-1} f t = \varphi(f)$. -/
def groupMappingTorusRels (φ : F →* F) : Set (FreeGroup (F ⊕ Unit)) :=
  {r | ∃ f₁ f₂ : F,
      r = FreeGroup.of (Sum.inl f₁) * FreeGroup.of (Sum.inl f₂) *
        (FreeGroup.of (Sum.inl (f₁ * f₂)))⁻¹} ∪
    {r | ∃ f : F,
      r = (FreeGroup.of (Sum.inr ()))⁻¹ * FreeGroup.of (Sum.inl f) *
        FreeGroup.of (Sum.inr ()) * (FreeGroup.of (Sum.inl (φ f)))⁻¹}

variable (F) in
/-- Definitional unfolding of `groupMappingTorusRels`. -/
theorem groupMappingTorusRels_def (φ : F →* F) :
    groupMappingTorusRels F φ =
      {r | ∃ f₁ f₂ : F,
          r = FreeGroup.of (Sum.inl f₁) * FreeGroup.of (Sum.inl f₂) *
            (FreeGroup.of (Sum.inl (f₁ * f₂)))⁻¹} ∪
        {r | ∃ f : F,
          r = (FreeGroup.of (Sum.inr ()))⁻¹ * FreeGroup.of (Sum.inl f) *
            FreeGroup.of (Sum.inr ()) * (FreeGroup.of (Sum.inl (φ f)))⁻¹} := rfl

/-- Membership characterization for `groupMappingTorusRels`. -/
@[simp, grind =]
theorem mem_groupMappingTorusRels_iff (φ : F →* F) (r : FreeGroup (F ⊕ Unit)) :
    r ∈ groupMappingTorusRels F φ ↔
      (∃ f₁ f₂ : F,
        r = FreeGroup.of (Sum.inl f₁) * FreeGroup.of (Sum.inl f₂) *
          (FreeGroup.of (Sum.inl (f₁ * f₂)))⁻¹) ∨
      (∃ f : F,
        r = (FreeGroup.of (Sum.inr ()))⁻¹ * FreeGroup.of (Sum.inl f) *
          FreeGroup.of (Sum.inr ()) * (FreeGroup.of (Sum.inl (φ f)))⁻¹) := Iff.rfl

variable (F) in
/-- The mapping torus group $M(\varphi) = \langle F, t \mid t^{-1} f t = \varphi(f) \rangle$ of a
group endomorphism $\varphi : F \to^* F$. -/
abbrev GroupMappingTorus (φ : F →* F) : Type _ :=
  PresentedGroup (groupMappingTorusRels F φ)

namespace GroupMappingTorus

/-- The canonical group homomorphism $F \to^* M(\varphi)$ embedding the base group $F$ into
`GroupMappingTorus F φ`. -/
def inl (φ : F →* F) : F →* GroupMappingTorus F φ where
  toFun f := PresentedGroup.of (Sum.inl f)
  map_one' := by
    have h : FreeGroup.of (Sum.inl (1 : F)) * FreeGroup.of (Sum.inl (1 : F)) *
        (FreeGroup.of (Sum.inl ((1 : F) * 1)))⁻¹ ∈ groupMappingTorusRels F φ := Or.inl ⟨1, 1, rfl⟩
    have h1 := PresentedGroup.one_of_mem h
    rw [map_mul, map_mul, map_inv, mul_one] at h1
    have h2 : PresentedGroup.of (rels := groupMappingTorusRels F φ) (Sum.inl (1 : F)) *
        PresentedGroup.of (Sum.inl (1 : F)) = PresentedGroup.of (Sum.inl (1 : F)) * 1 := by
      rw [mul_one]
      exact mul_inv_eq_one.mp h1
    exact mul_left_cancel h2
  map_mul' f₁ f₂ := by
    have h : FreeGroup.of (Sum.inl f₁) * FreeGroup.of (Sum.inl f₂) *
        (FreeGroup.of (Sum.inl (f₁ * f₂)))⁻¹ ∈ groupMappingTorusRels F φ := Or.inl ⟨f₁, f₂, rfl⟩
    have h1 := PresentedGroup.one_of_mem h
    rw [map_mul, map_mul, map_inv] at h1
    exact (mul_inv_eq_one.mp h1).symm

/-- Definitional unfolding of the underlying function of `GroupMappingTorus.inl`. -/
theorem inl_def (φ : F →* F) : ⇑(inl φ) = fun f ↦ PresentedGroup.of (Sum.inl f) := rfl

/-- Evaluating `GroupMappingTorus.inl` on $f \in F$ gives `PresentedGroup.of (Sum.inl f)`. -/
theorem inl_apply (φ : F →* F) (f : F) : inl φ f = PresentedGroup.of (Sum.inl f) := rfl

/-- The stable letter $t_\varphi$ in `GroupMappingTorus F φ`. -/
def t (φ : F →* F) : GroupMappingTorus F φ := PresentedGroup.of (Sum.inr ())

/-- Definitional unfolding of `GroupMappingTorus.t` as `PresentedGroup.of (Sum.inr ())`. -/
theorem t_def (φ : F →* F) : t φ = PresentedGroup.of (Sum.inr ()) := rfl

/-- Right conjugation of `GroupMappingTorus.inl f` by `GroupMappingTorus.t` yields
`inl φ (φ f)`. -/
@[simp, grind =]
theorem t_inv_mul_inl_mul_t (φ : F →* F) (f : F) :
    (t φ)⁻¹ * inl φ f * t φ = inl φ (φ f) := by
  have h : (FreeGroup.of (Sum.inr ()))⁻¹ * FreeGroup.of (Sum.inl f) *
      FreeGroup.of (Sum.inr ()) * (FreeGroup.of (Sum.inl (φ f)))⁻¹ ∈ groupMappingTorusRels F φ :=
    Or.inr ⟨f, rfl⟩
  have h1 := PresentedGroup.one_of_mem h
  rw [map_mul, map_mul, map_mul, map_inv, map_inv] at h1
  exact mul_inv_eq_one.mp h1

/-- For an automorphism $\psi : F \simeq^* F$, left conjugation of `inl (ψ : F →* F) f` by
`GroupMappingTorus.t` equals `inl (ψ : F →* F) (ψ⁻¹ f)`. -/
theorem inl_inv_apply (ψ : F ≃* F) (f : F) :
    inl ψ.toMonoidHom (ψ⁻¹ f) =
      t ψ.toMonoidHom * inl ψ.toMonoidHom f * (t ψ.toMonoidHom)⁻¹ := by
  have h1 := t_inv_mul_inl_mul_t ψ.toMonoidHom (ψ⁻¹ f)
  have h2 : ψ.toMonoidHom (ψ⁻¹ f) = f := ψ.apply_symm_apply f
  rw [h2] at h1
  rw [← h1]
  group

/-- For an automorphism $\psi : F \simeq^* F$, left conjugation of `inl (ψ : F →* F) f` by
$t^n$ equals `inl (ψ : F →* F) ((ψ⁻¹ ^ n) f)`. -/
theorem inl_zpow_inv_apply (ψ : F ≃* F) (n : ℤ) (f : F) :
    inl ψ.toMonoidHom ((ψ⁻¹ ^ n) f) =
      (t ψ.toMonoidHom) ^ n * inl ψ.toMonoidHom f * ((t ψ.toMonoidHom) ^ n)⁻¹ := by
  induction n using Int.induction_on generalizing f with
  | zero => rw [zpow_zero, zpow_zero, inv_one, one_mul, mul_one, MulAut.one_apply]
  | succ k ih =>
    rw [zpow_add_one, MulAut.mul_apply, ih (ψ⁻¹ f), inl_inv_apply, zpow_add_one]
    group
  | pred k ih =>
    have h1 : inl ψ.toMonoidHom (ψ f) =
        (t ψ.toMonoidHom)⁻¹ * inl ψ.toMonoidHom f * t ψ.toMonoidHom :=
      (t_inv_mul_inl_mul_t ψ.toMonoidHom f).symm
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, inv_inv, MulAut.mul_apply, ih (ψ f), h1,
      zpow_add, zpow_neg_one]
    group

/-- Universal property lift of a group homomorphism $i : F \to^* G$ and an element $u \in G$
satisfying $u^{-1} i(f) u = i(\varphi(f))$ for all $f \in F$ to `GroupMappingTorus F φ`. -/
def lift {G : Type*} [Group G] (φ : F →* F) (i : F →* G) (u : G)
    (h : ∀ f : F, u⁻¹ * i f * u = i (φ f)) : GroupMappingTorus F φ →* G :=
  PresentedGroup.toGroup (f := Sum.elim i (Function.const Unit u)) (by
    rintro r (⟨f₁, f₂, rfl⟩ | ⟨f, rfl⟩)
    · simp [mul_inv_cancel]
    · simp [h f])

/-- Definitional unfolding of `GroupMappingTorus.lift` via `PresentedGroup.toGroup`. -/
theorem lift_def {G : Type*} [Group G] (φ : F →* F) (i : F →* G) (u : G)
    (h : ∀ f : F, u⁻¹ * i f * u = i (φ f)) :
    lift φ i u h =
      PresentedGroup.toGroup (f := Sum.elim i (Function.const Unit u)) (by
        rintro r (⟨f₁, f₂, rfl⟩ | ⟨f, rfl⟩)
        · simp [mul_inv_cancel]
        · simp [h f]) := rfl

/-- Evaluating `GroupMappingTorus.lift` on `GroupMappingTorus.inl f` gives $i(f)$. -/
@[simp, grind =]
theorem lift_inl {G : Type*} [Group G] (φ : F →* F) (i : F →* G) (u : G)
    (h : ∀ f : F, u⁻¹ * i f * u = i (φ f)) (f : F) :
    lift φ i u h (inl φ f) = i f := by
  rw [inl_apply, lift_def]
  simp

/-- Evaluating `GroupMappingTorus.lift` on `GroupMappingTorus.t` gives $u$. -/
@[simp, grind =]
theorem lift_t {G : Type*} [Group G] (φ : F →* F) (i : F →* G) (u : G)
    (h : ∀ f : F, u⁻¹ * i f * u = i (φ f)) :
    lift φ i u h (t φ) = u := by
  rw [t_def, lift_def]
  simp

/-- Two group homomorphisms out of `GroupMappingTorus F φ` are equal if they agree on
`GroupMappingTorus.inl f` for all $f \in F$ and on `GroupMappingTorus.t φ`. -/
@[ext]
theorem hom_ext {G : Type*} [Group G] {φ : F →* F} {g₁ g₂ : GroupMappingTorus F φ →* G}
    (hinl : ∀ f : F, g₁ (inl φ f) = g₂ (inl φ f))
    (ht : g₁ (t φ) = g₂ (t φ)) : g₁ = g₂ :=
  PresentedGroup.ext fun x ↦ by
    rcases x with f | ⟨⟩
    · exact hinl f
    · exact ht

/-- Uniqueness in the universal property of `GroupMappingTorus F φ`: any group homomorphism
agreeing with $i$ on `GroupMappingTorus.inl` and sending `GroupMappingTorus.t` to $u$ equals
`GroupMappingTorus.lift φ i u h`. -/
theorem lift_unique {G : Type*} [Group G] {φ : F →* F} {i : F →* G} {u : G}
    (h : ∀ f : F, u⁻¹ * i f * u = i (φ f)) {g : GroupMappingTorus F φ →* G}
    (hinl : ∀ f : F, g (inl φ f) = i f) (ht : g (t φ) = u) :
    g = lift φ i u h :=
  hom_ext (fun f ↦ (hinl f).trans (lift_inl φ i u h f).symm) (ht.trans (lift_t φ i u h).symm)

/-- Existence and uniqueness of the universal-property lift out of `GroupMappingTorus F φ`. -/
theorem existsUnique_lift {G : Type*} [Group G] (φ : F →* F) (i : F →* G) (u : G)
    (h : ∀ f : F, u⁻¹ * i f * u = i (φ f)) :
    ∃! g : GroupMappingTorus F φ →* G, (∀ f : F, g (inl φ f) = i f) ∧ g (t φ) = u :=
  ⟨lift φ i u h, ⟨lift_inl φ i u h, lift_t φ i u h⟩,
    fun g ⟨hinl, ht⟩ ↦ lift_unique (g := g) h hinl ht⟩

/-- The canonical degree homomorphism `GroupMappingTorus F φ →* Multiplicative ℤ` trivial on
`GroupMappingTorus.inl` and sending `GroupMappingTorus.t φ` to `Multiplicative.ofAdd 1`. -/
def degreeHom (φ : F →* F) : GroupMappingTorus F φ →* Multiplicative ℤ :=
  lift φ 1 (Multiplicative.ofAdd (1 : ℤ)) (fun f ↦ by simp [MonoidHom.one_apply f])

/-- Definitional unfolding of `GroupMappingTorus.degreeHom` via `GroupMappingTorus.lift`. -/
theorem degreeHom_def (φ : F →* F) :
    degreeHom φ =
      lift φ 1 (Multiplicative.ofAdd (1 : ℤ)) (fun f ↦ by simp [MonoidHom.one_apply f]) := rfl

/-- `GroupMappingTorus.degreeHom` sends every embedded base element `GroupMappingTorus.inl f` to
`1`. -/
@[simp, grind =]
theorem degreeHom_inl (φ : F →* F) (f : F) :
    degreeHom φ (inl φ f) = 1 :=
  lift_inl φ 1 (Multiplicative.ofAdd (1 : ℤ)) _ f

/-- `GroupMappingTorus.degreeHom` sends `GroupMappingTorus.t φ` to `Multiplicative.ofAdd 1`. -/
@[simp, grind =]
theorem degreeHom_t (φ : F →* F) :
    degreeHom φ (t φ) = Multiplicative.ofAdd (1 : ℤ) :=
  lift_t φ 1 (Multiplicative.ofAdd (1 : ℤ)) _

/-- `GroupMappingTorus.degreeHom` sends $(t_\varphi)^n$ to `Multiplicative.ofAdd n` for every
$n \in \mathbb{Z}$. -/
theorem degreeHom_t_zpow (φ : F →* F) (n : ℤ) :
    degreeHom φ ((t φ) ^ n) = Multiplicative.ofAdd n := by
  rw [map_zpow, degreeHom_t, ← ofAdd_zsmul, smul_eq_mul, mul_one]

/-- `GroupMappingTorus.degreeHom` is surjective onto `Multiplicative ℤ`. -/
theorem degreeHom_surjective (φ : F →* F) :
    Function.Surjective (degreeHom φ) :=
  fun g ↦ ⟨(t φ) ^ (Multiplicative.toAdd g), by rw [degreeHom_t_zpow, ofAdd_toAdd]⟩

/-- `GroupMappingTorus.degreeHom` is the unique homomorphism to `Multiplicative ℤ` killing
`GroupMappingTorus.inl` and sending `GroupMappingTorus.t φ` to `Multiplicative.ofAdd 1`. -/
theorem degreeHom_unique (φ : F →* F) {g : GroupMappingTorus F φ →* Multiplicative ℤ}
    (hinl : ∀ f : F, g (inl φ f) = 1) (ht : g (t φ) = Multiplicative.ofAdd 1) :
    g = degreeHom φ :=
  lift_unique _ hinl ht

/-- The stable letter `GroupMappingTorus.t φ` is non-identity in `GroupMappingTorus F φ`. -/
theorem t_ne_one (φ : F →* F) : t φ ≠ 1 := by
  intro h
  have h1 := congrArg (Multiplicative.toAdd ∘ degreeHom φ) h
  simp at h1

/-- The presented mapping torus `GroupMappingTorus F φ` is nontrivial for every group `F` and
endomorphism `φ`, witnessed by `GroupMappingTorus.t_ne_one`. -/
instance instNontrivial (φ : F →* F) : Nontrivial (GroupMappingTorus F φ) :=
  ⟨⟨t φ, 1, t_ne_one φ⟩⟩

/-- The canonical group homomorphism from `GroupMappingTorus` to `FreeByCyclic` for an
automorphism $\psi : F \simeq^* F$. -/
def toFreeByCyclic (ψ : F ≃* F) : GroupMappingTorus F (ψ : F →* F) →* FreeByCyclic F ψ :=
  lift (ψ : F →* F) SemidirectProduct.inl (FreeByCyclic.t ψ)
    (FreeByCyclic.t_inv_mul_inl_mul_t ψ)

/-- Definitional unfolding of `GroupMappingTorus.toFreeByCyclic` via `GroupMappingTorus.lift`. -/
theorem toFreeByCyclic_def (ψ : F ≃* F) :
    toFreeByCyclic ψ =
      lift (ψ : F →* F) SemidirectProduct.inl (FreeByCyclic.t ψ)
        (FreeByCyclic.t_inv_mul_inl_mul_t ψ) := rfl

/-- `GroupMappingTorus.toFreeByCyclic` maps `GroupMappingTorus.inl` to `SemidirectProduct.inl`. -/
@[simp, grind =]
theorem toFreeByCyclic_inl (ψ : F ≃* F) (f : F) :
    toFreeByCyclic ψ (inl (ψ : F →* F) f) = (SemidirectProduct.inl f : FreeByCyclic F ψ) :=
  lift_inl (ψ : F →* F) SemidirectProduct.inl (FreeByCyclic.t ψ)
    (FreeByCyclic.t_inv_mul_inl_mul_t ψ) f

/-- `GroupMappingTorus.toFreeByCyclic` maps `GroupMappingTorus.t` to `FreeByCyclic.t`. -/
@[simp, grind =]
theorem toFreeByCyclic_t (ψ : F ≃* F) :
    toFreeByCyclic ψ (t (ψ : F →* F)) = FreeByCyclic.t ψ :=
  lift_t (ψ : F →* F) SemidirectProduct.inl (FreeByCyclic.t ψ)
    (FreeByCyclic.t_inv_mul_inl_mul_t ψ)

/-- The canonical group homomorphism from `FreeByCyclic` to `GroupMappingTorus` for an
automorphism $\psi : F \simeq^* F$. -/
def ofFreeByCyclic (ψ : F ≃* F) : FreeByCyclic F ψ →* GroupMappingTorus F (ψ : F →* F) :=
  SemidirectProduct.lift (inl (ψ : F →* F))
    (zpowersHom (GroupMappingTorus F (ψ : F →* F)) (t (ψ : F →* F)))
    (fun g ↦ by
      obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective g
      refine MonoidHom.ext fun f ↦ ?_
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        zpowersHom_apply]
      exact inl_zpow_inv_apply ψ n f)

/-- Definitional unfolding of `GroupMappingTorus.ofFreeByCyclic` via `SemidirectProduct.lift`. -/
theorem ofFreeByCyclic_def (ψ : F ≃* F) :
    ofFreeByCyclic ψ =
      SemidirectProduct.lift (inl (ψ : F →* F))
        (zpowersHom (GroupMappingTorus F (ψ : F →* F)) (t (ψ : F →* F)))
        (fun g ↦ by
          obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective g
          refine MonoidHom.ext fun f ↦ ?_
          simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
            zpowersHom_apply]
          exact inl_zpow_inv_apply ψ n f) := rfl

/-- `GroupMappingTorus.ofFreeByCyclic` maps `SemidirectProduct.inl` to `GroupMappingTorus.inl`. -/
@[simp, grind =]
theorem ofFreeByCyclic_inl (ψ : F ≃* F) (f : F) :
    ofFreeByCyclic ψ (SemidirectProduct.inl f) = inl (ψ : F →* F) f := by
  rw [ofFreeByCyclic_def, SemidirectProduct.lift_inl]

/-- `GroupMappingTorus.ofFreeByCyclic` maps `SemidirectProduct.inr (Multiplicative.ofAdd n)` to
$t^n$. -/
@[simp, grind =]
theorem ofFreeByCyclic_inr_ofAdd (ψ : F ≃* F) (n : ℤ) :
    ofFreeByCyclic ψ (SemidirectProduct.inr (Multiplicative.ofAdd n)) = (t (ψ : F →* F)) ^ n := by
  rw [ofFreeByCyclic_def, SemidirectProduct.lift_inr, zpowersHom_apply, toAdd_ofAdd]

/-- `GroupMappingTorus.ofFreeByCyclic` maps `FreeByCyclic.t` to `GroupMappingTorus.t`. -/
@[simp, grind =]
theorem ofFreeByCyclic_t (ψ : F ≃* F) :
    ofFreeByCyclic ψ (FreeByCyclic.t ψ) = t (ψ : F →* F) := by
  rw [FreeByCyclic.t_def, ofFreeByCyclic_inr_ofAdd, zpow_one]

end GroupMappingTorus

/-- The canonical group isomorphism between `GroupMappingTorus F (ψ : F →* F)` and
`FreeByCyclic F ψ` for an automorphism $\psi : F \simeq^* F$. -/
def groupMappingTorusMulEquivFreeByCyclic (ψ : F ≃* F) :
    GroupMappingTorus F (ψ : F →* F) ≃* FreeByCyclic F ψ :=
  MonoidHom.toMulEquiv
    (GroupMappingTorus.toFreeByCyclic ψ)
    (GroupMappingTorus.ofFreeByCyclic ψ)
    (GroupMappingTorus.hom_ext (fun f ↦ by simp) (by simp))
    (SemidirectProduct.hom_ext
      (MonoidHom.ext fun f ↦
        (congrArg (GroupMappingTorus.toFreeByCyclic ψ)
          (GroupMappingTorus.ofFreeByCyclic_inl ψ f)).trans
          (GroupMappingTorus.toFreeByCyclic_inl ψ f))
      (MonoidHom.ext fun g ↦ by
        obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective g
        have h1 := GroupMappingTorus.ofFreeByCyclic_inr_ofAdd ψ n
        have h2 : GroupMappingTorus.toFreeByCyclic ψ ((GroupMappingTorus.t (ψ : F →* F)) ^ n) =
            (SemidirectProduct.inr (Multiplicative.ofAdd n) : FreeByCyclic F ψ) := by
          rw [map_zpow, GroupMappingTorus.toFreeByCyclic_t, FreeByCyclic.t_zpow]
        exact (congrArg (GroupMappingTorus.toFreeByCyclic ψ) h1).trans h2))

/-- Definitional unfolding of `groupMappingTorusMulEquivFreeByCyclic` via `MonoidHom.toMulEquiv`. -/
theorem groupMappingTorusMulEquivFreeByCyclic_def (ψ : F ≃* F) :
    groupMappingTorusMulEquivFreeByCyclic ψ =
      MonoidHom.toMulEquiv
        (GroupMappingTorus.toFreeByCyclic ψ)
        (GroupMappingTorus.ofFreeByCyclic ψ)
        (GroupMappingTorus.hom_ext (fun f ↦ by simp) (by simp))
        (SemidirectProduct.hom_ext
          (MonoidHom.ext fun f ↦
            (congrArg (GroupMappingTorus.toFreeByCyclic ψ)
              (GroupMappingTorus.ofFreeByCyclic_inl ψ f)).trans
              (GroupMappingTorus.toFreeByCyclic_inl ψ f))
          (MonoidHom.ext fun g ↦ by
            obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective g
            have h1 := GroupMappingTorus.ofFreeByCyclic_inr_ofAdd ψ n
            have h2 : GroupMappingTorus.toFreeByCyclic ψ ((GroupMappingTorus.t (ψ : F →* F)) ^ n) =
                (SemidirectProduct.inr (Multiplicative.ofAdd n) : FreeByCyclic F ψ) := by
              rw [map_zpow, GroupMappingTorus.toFreeByCyclic_t, FreeByCyclic.t_zpow]
            exact (congrArg (GroupMappingTorus.toFreeByCyclic ψ) h1).trans h2)) := rfl

/-- `groupMappingTorusMulEquivFreeByCyclic` maps `GroupMappingTorus.inl` to
`SemidirectProduct.inl`. -/
@[simp, grind =]
theorem groupMappingTorusMulEquivFreeByCyclic_inl (ψ : F ≃* F) (f : F) :
    groupMappingTorusMulEquivFreeByCyclic ψ (GroupMappingTorus.inl (ψ : F →* F) f) =
      (SemidirectProduct.inl f : FreeByCyclic F ψ) :=
  GroupMappingTorus.toFreeByCyclic_inl ψ f

/-- `groupMappingTorusMulEquivFreeByCyclic` maps `GroupMappingTorus.t` to `FreeByCyclic.t`. -/
@[simp, grind =]
theorem groupMappingTorusMulEquivFreeByCyclic_t (ψ : F ≃* F) :
    groupMappingTorusMulEquivFreeByCyclic ψ (GroupMappingTorus.t (ψ : F →* F)) =
      FreeByCyclic.t ψ :=
  GroupMappingTorus.toFreeByCyclic_t ψ

/-- The inverse of `groupMappingTorusMulEquivFreeByCyclic` maps `SemidirectProduct.inl` to
`GroupMappingTorus.inl`. -/
@[simp, grind =]
theorem groupMappingTorusMulEquivFreeByCyclic_symm_inl (ψ : F ≃* F) (f : F) :
    (groupMappingTorusMulEquivFreeByCyclic ψ).symm (SemidirectProduct.inl f) =
      GroupMappingTorus.inl (ψ : F →* F) f :=
  GroupMappingTorus.ofFreeByCyclic_inl ψ f

/-- The inverse of `groupMappingTorusMulEquivFreeByCyclic` maps
`SemidirectProduct.inr (Multiplicative.ofAdd n)` to $t^n$. -/
@[simp, grind =]
theorem groupMappingTorusMulEquivFreeByCyclic_symm_inr_ofAdd (ψ : F ≃* F) (n : ℤ) :
    (groupMappingTorusMulEquivFreeByCyclic ψ).symm
      (SemidirectProduct.inr (Multiplicative.ofAdd n)) =
      (GroupMappingTorus.t (ψ : F →* F)) ^ n :=
  GroupMappingTorus.ofFreeByCyclic_inr_ofAdd ψ n

/-- The inverse of `groupMappingTorusMulEquivFreeByCyclic` maps `FreeByCyclic.t` to
`GroupMappingTorus.t`. -/
@[simp, grind =]
theorem groupMappingTorusMulEquivFreeByCyclic_symm_t (ψ : F ≃* F) :
    (groupMappingTorusMulEquivFreeByCyclic ψ).symm (FreeByCyclic.t ψ) =
      GroupMappingTorus.t (ψ : F →* F) :=
  GroupMappingTorus.ofFreeByCyclic_t ψ

end MappingTorus
