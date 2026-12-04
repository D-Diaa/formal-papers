module

public import TauCeti.LowDimTopology.Heegaard.Domain

/-!
# Disjoint Sum and Pointed Connected Sum Definitions for Heegaard Region Systems

This module defines disjoint sums of finite Heegaard intersection systems
(`TauCeti.HeegaardIntersectionSystem.disjointSum`) and disjoint sums and pointed connected sums of
pointed Heegaard region incidence systems (`TauCeti.HeegaardRegionSystem.disjointSum` and
`TauCeti.HeegaardRegionSystem.connectedSum`), together with the quotient basepoint and region
carriers (`ConnectedSumBasepoint`, `ConnectedSumRegion`), merged Euler-characteristic assignment
(`connectedSumChi`), and generator product equivalences.

## Main declarations

- `TauCeti.HeegaardIntersectionSystem.disjointSum`,
  `TauCeti.HeegaardIntersectionSystem.disjointSumGeneratorEquiv`,
  `TauCeti.HeegaardIntersectionSystem.card_generator_disjointSum`: disjoint sum of intersection
  systems, generator product equivalence, and generator count multiplication.
- `TauCeti.HeegaardRegionSystem.ConnectedSumBasepoint`,
  `TauCeti.HeegaardRegionSystem.connectedSumBasepointMk`,
  `TauCeti.HeegaardRegionSystem.instNontrivialConnectedSumBasepoint`: quotient basepoint carrier
  identifying a chosen pair of basepoints and its algebraic/cardinality instances.
- `TauCeti.HeegaardRegionSystem.disjointSum`,
  `TauCeti.HeegaardRegionSystem.disjointSumGeneratorEquiv`,
  `TauCeti.HeegaardRegionSystem.ConnectedSumRegion`,
  `TauCeti.HeegaardRegionSystem.connectedSumRegionMk`,
  `TauCeti.HeegaardRegionSystem.connectedSum`,
  `TauCeti.HeegaardRegionSystem.connectedSumGeneratorEquiv`,
  `TauCeti.HeegaardRegionSystem.connectedSumChi`: disjoint sum and pointed connected sum of
  Heegaard region systems, quotient region carrier, generator equivalences, and merged Euler
  assignment.
-/

@[expose] public section

namespace TauCeti.HeegaardIntersectionSystem

section DisjointSum

variable {n₁ n₂ : ℕ} {Point₁ Point₂ : Type*}
  (D₁ : HeegaardIntersectionSystem n₁ Point₁) (D₂ : HeegaardIntersectionSystem n₂ Point₂)

/-- Disjoint sum of two finite Heegaard intersection systems `D₁` and `D₂`: takes `Point₁ ⊕ Point₂`
and embeds curve indices into `Fin (n₁ + n₂)` via `Fin.castAdd n₂` and `Fin.natAdd n₁`. -/
def disjointSum : HeegaardIntersectionSystem (n₁ + n₂) (Point₁ ⊕ Point₂) where
  pointFintype := @instFintypeSum Point₁ Point₂ D₁.pointFintype D₂.pointFintype
  alpha := Sum.elim (fun p₁ ↦ Fin.castAdd n₂ (D₁.alpha p₁)) (fun p₂ ↦ Fin.natAdd n₁ (D₂.alpha p₂))
  beta := Sum.elim (fun p₁ ↦ Fin.castAdd n₂ (D₁.beta p₁)) (fun p₂ ↦ Fin.natAdd n₁ (D₂.beta p₂))

/-- Defining formula for `TauCeti.HeegaardIntersectionSystem.disjointSum`. -/
theorem disjointSum_def :
    D₁.disjointSum D₂ =
      { pointFintype := @instFintypeSum Point₁ Point₂ D₁.pointFintype D₂.pointFintype
        alpha := Sum.elim (fun p₁ ↦ Fin.castAdd n₂ (D₁.alpha p₁))
          (fun p₂ ↦ Fin.natAdd n₁ (D₂.alpha p₂))
        beta := Sum.elim (fun p₁ ↦ Fin.castAdd n₂ (D₁.beta p₁))
          (fun p₂ ↦ Fin.natAdd n₁ (D₂.beta p₂)) } := rfl

/-- Left points in `D₁.disjointSum D₂` map to left `α`-curve indices via `Fin.castAdd n₂`. -/
@[simp, grind =] theorem disjointSum_alpha_inl (p₁ : Point₁) :
    (D₁.disjointSum D₂).alpha (Sum.inl p₁) = Fin.castAdd n₂ (D₁.alpha p₁) := rfl

/-- Right points in `D₁.disjointSum D₂` map to right `α`-curve indices via `Fin.natAdd n₁`. -/
@[simp, grind =] theorem disjointSum_alpha_inr (p₂ : Point₂) :
    (D₁.disjointSum D₂).alpha (Sum.inr p₂) = Fin.natAdd n₁ (D₂.alpha p₂) := rfl

/-- Left points in `D₁.disjointSum D₂` map to left `β`-curve indices via `Fin.castAdd n₂`. -/
@[simp, grind =] theorem disjointSum_beta_inl (p₁ : Point₁) :
    (D₁.disjointSum D₂).beta (Sum.inl p₁) = Fin.castAdd n₂ (D₁.beta p₁) := rfl

/-- Right points in `D₁.disjointSum D₂` map to right `β`-curve indices via `Fin.natAdd n₁`. -/
@[simp, grind =] theorem disjointSum_beta_inr (p₂ : Point₂) :
    (D₁.disjointSum D₂).beta (Sum.inr p₂) = Fin.natAdd n₁ (D₂.beta p₂) := rfl

/-- Extract the `Point₁` chosen by a generator of `D₁.disjointSum D₂` on `Fin.castAdd n₂ i`. -/
def disjointSumPointLeft (g : (D₁.disjointSum D₂).Generator) (i : Fin n₁) : Point₁ :=
  match hp : (g.2 (Fin.castAdd n₂ i) : Point₁ ⊕ Point₂) with
  | Sum.inl p₁ => p₁
  | Sum.inr p₂ => False.elim <| by
      have hv := congrArg Fin.val (hp ▸ (D₁.disjointSum D₂).alpha_coe g (Fin.castAdd n₂ i))
      simp only [disjointSum_alpha_inr, Fin.val_natAdd, Fin.val_castAdd] at hv; omega

/-- Extract the `Point₂` chosen by a generator of `D₁.disjointSum D₂` on `Fin.natAdd n₁ j`. -/
def disjointSumPointRight (g : (D₁.disjointSum D₂).Generator) (j : Fin n₂) : Point₂ :=
  match hp : (g.2 (Fin.natAdd n₁ j) : Point₁ ⊕ Point₂) with
  | Sum.inr p₂ => p₂
  | Sum.inl p₁ => False.elim <| by
      have hv := congrArg Fin.val (hp ▸ (D₁.disjointSum D₂).alpha_coe g (Fin.natAdd n₁ j))
      simp only [disjointSum_alpha_inl, Fin.val_castAdd, Fin.val_natAdd] at hv; omega

/-- Embedding `disjointSumPointLeft` via `Sum.inl` recovers the point of `g` at
`Fin.castAdd n₂ i`. -/
@[simp, grind =] theorem inl_disjointSumPointLeft (g : (D₁.disjointSum D₂).Generator) (i : Fin n₁) :
    (Sum.inl (D₁.disjointSumPointLeft D₂ g i) : Point₁ ⊕ Point₂) = g.2 (Fin.castAdd n₂ i) := by
  dsimp only [disjointSumPointLeft]; split
  · rename_i p₁ hp; exact hp.symm
  · rename_i p₂ hp
    have hv := congrArg Fin.val (hp ▸ (D₁.disjointSum D₂).alpha_coe g (Fin.castAdd n₂ i))
    simp only [disjointSum_alpha_inr, Fin.val_natAdd, Fin.val_castAdd] at hv; omega

/-- Embedding `disjointSumPointRight` via `Sum.inr` recovers the point of `g` at
`Fin.natAdd n₁ j`. -/
@[simp, grind =] theorem inr_disjointSumPointRight (g : (D₁.disjointSum D₂).Generator)
    (j : Fin n₂) :
    (Sum.inr (D₁.disjointSumPointRight D₂ g j) : Point₁ ⊕ Point₂) = g.2 (Fin.natAdd n₁ j) := by
  dsimp only [disjointSumPointRight]; split
  · rename_i p₂ hp; exact hp.symm
  · rename_i p₁ hp
    have hv := congrArg Fin.val (hp ▸ (D₁.disjointSum D₂).alpha_coe g (Fin.natAdd n₁ j))
    simp only [disjointSum_alpha_inl, Fin.val_castAdd, Fin.val_natAdd] at hv; omega

/-- The left point extracted from a generator of `D₁.disjointSum D₂` lies on the `i`-th `α`-curve
of `D₁`. -/
theorem alpha_disjointSumPointLeft (g : (D₁.disjointSum D₂).Generator) (i : Fin n₁) :
    D₁.alpha (D₁.disjointSumPointLeft D₂ g i) = i := by
  have hα := (D₁.disjointSum D₂).alpha_coe g (Fin.castAdd n₂ i)
  rw [← D₁.inl_disjointSumPointLeft D₂ g i, disjointSum_alpha_inl] at hα
  exact Fin.castAdd_injective n₁ n₂ hα

/-- The right point extracted from a generator of `D₁.disjointSum D₂` lies on the `j`-th `α`-curve
of `D₂`. -/
theorem alpha_disjointSumPointRight (g : (D₁.disjointSum D₂).Generator) (j : Fin n₂) :
    D₂.alpha (D₁.disjointSumPointRight D₂ g j) = j := by
  have hα := (D₁.disjointSum D₂).alpha_coe g (Fin.natAdd n₁ j)
  rw [← D₁.inr_disjointSumPointRight D₂ g j, disjointSum_alpha_inr] at hα
  exact Fin.natAdd_injective n₂ n₁ hα

/-- Composing `D₁.beta` with `disjointSumPointLeft` gives a bijection of `Fin n₁`. -/
theorem bijective_beta_disjointSumPointLeft (g : (D₁.disjointSum D₂).Generator) :
    Function.Bijective (D₁.beta ∘ D₁.disjointSumPointLeft D₂ g) :=
  Finite.injective_iff_bijective.mp fun i₁ i₂ h ↦ by
    have hβ₁ := (D₁.disjointSum D₂).beta_coe g (Fin.castAdd n₂ i₁)
    have hβ₂ := (D₁.disjointSum D₂).beta_coe g (Fin.castAdd n₂ i₂)
    rw [← D₁.inl_disjointSumPointLeft D₂ g i₁, disjointSum_beta_inl] at hβ₁
    rw [← D₁.inl_disjointSumPointLeft D₂ g i₂, disjointSum_beta_inl] at hβ₂
    exact Fin.castAdd_injective n₁ n₂
      (g.1.injective (hβ₁.symm.trans ((congrArg (Fin.castAdd n₂) h).trans hβ₂)))

/-- Composing `D₂.beta` with `disjointSumPointRight` gives a bijection of `Fin n₂`. -/
theorem bijective_beta_disjointSumPointRight (g : (D₁.disjointSum D₂).Generator) :
    Function.Bijective (D₂.beta ∘ D₁.disjointSumPointRight D₂ g) :=
  Finite.injective_iff_bijective.mp fun j₁ j₂ h ↦ by
    have hβ₁ := (D₁.disjointSum D₂).beta_coe g (Fin.natAdd n₁ j₁)
    have hβ₂ := (D₁.disjointSum D₂).beta_coe g (Fin.natAdd n₁ j₂)
    rw [← D₁.inr_disjointSumPointRight D₂ g j₁, disjointSum_beta_inr] at hβ₁
    rw [← D₁.inr_disjointSumPointRight D₂ g j₂, disjointSum_beta_inr] at hβ₂
    exact Fin.natAdd_injective n₂ n₁
      (g.1.injective (hβ₁.symm.trans ((congrArg (Fin.natAdd n₁) h).trans hβ₂)))

/-- Combine generators `x₁` of `D₁` and `x₂` of `D₂` into a generator of `D₁.disjointSum D₂`. -/
def disjointSumGeneratorMk (x : D₁.Generator × D₂.Generator) : (D₁.disjointSum D₂).Generator :=
  (D₁.disjointSum D₂).generatorOf (finSumFinEquiv.permCongr (x.1.1.sumCongr x.2.1))
    (fun k ↦ match finSumFinEquiv.symm k with
      | Sum.inl i => Sum.inl (D₁.point x.1 i)
      | Sum.inr j => Sum.inr (D₂.point x.2 j))
    (fun k ↦ by obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k <;> simp)
    (fun k ↦ by obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k <;> simp)

/-- Explicit bijection between generators of `D₁.disjointSum D₂` and
`D₁.Generator × D₂.Generator`. -/
noncomputable def disjointSumGeneratorEquiv :
    (D₁.disjointSum D₂).Generator ≃ D₁.Generator × D₂.Generator where
  toFun g :=
    (D₁.generatorOfPointChoice (D₁.disjointSumPointLeft D₂ g)
      (D₁.alpha_disjointSumPointLeft D₂ g) (D₁.bijective_beta_disjointSumPointLeft D₂ g),
     D₂.generatorOfPointChoice (D₁.disjointSumPointRight D₂ g)
      (D₁.alpha_disjointSumPointRight D₂ g) (D₁.bijective_beta_disjointSumPointRight D₂ g))
  invFun := D₁.disjointSumGeneratorMk D₂
  left_inv g := Generator.ext (D₁.disjointSum D₂) fun k ↦ by
    obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k <;> simp [disjointSumGeneratorMk]
  right_inv := fun ⟨x₁, x₂⟩ ↦ Prod.ext
    (Generator.ext D₁ fun i ↦ by
      simp only [generatorOfPointChoice_val]; apply @Sum.inl_injective Point₁ Point₂
      rw [D₁.inl_disjointSumPointLeft D₂]; simp [disjointSumGeneratorMk])
    (Generator.ext D₂ fun j ↦ by
      simp only [generatorOfPointChoice_val]; apply @Sum.inr_injective Point₁ Point₂
      rw [D₁.inr_disjointSumPointRight D₂]; simp [disjointSumGeneratorMk])

/-- On a left index `Fin.castAdd n₂ i`, the underlying intersection point of
`(disjointSumGeneratorEquiv).symm x` is `Sum.inl (x.1.2 i)`. -/
@[simp, grind =] theorem val_disjointSumGeneratorEquiv_symm_castAdd
    (x : D₁.Generator × D₂.Generator) (i : Fin n₁) :
    (((D₁.disjointSumGeneratorEquiv D₂).symm x).2 (Fin.castAdd n₂ i) : Point₁ ⊕ Point₂) =
      Sum.inl (x.1.2 i : Point₁) := by
  change ((D₁.disjointSumGeneratorMk D₂ x).2 (finSumFinEquiv (Sum.inl i)) : Point₁ ⊕ Point₂) = _
  simp [disjointSumGeneratorMk]

/-- On a right index `Fin.natAdd n₁ j`, the underlying intersection point of
`(disjointSumGeneratorEquiv).symm x` is `Sum.inr (x.2.2 j)`. -/
@[simp, grind =] theorem val_disjointSumGeneratorEquiv_symm_natAdd
    (x : D₁.Generator × D₂.Generator) (j : Fin n₂) :
    (((D₁.disjointSumGeneratorEquiv D₂).symm x).2 (Fin.natAdd n₁ j) : Point₁ ⊕ Point₂) =
      Sum.inr (x.2.2 j : Point₂) := by
  change ((D₁.disjointSumGeneratorMk D₂ x).2 (finSumFinEquiv (Sum.inr j)) : Point₁ ⊕ Point₂) = _
  simp [disjointSumGeneratorMk]

/-- On a left curve `Fin.castAdd n₂ i`, `disjointSumGeneratorEquiv.symm x` chooses
`Sum.inl (D₁.point x.1 i)`. -/
@[grind =] theorem point_disjointSumGeneratorEquiv_symm_castAdd
    (x : D₁.Generator × D₂.Generator) (i : Fin n₁) :
    (D₁.disjointSum D₂).point ((D₁.disjointSumGeneratorEquiv D₂).symm x) (Fin.castAdd n₂ i) =
      Sum.inl (D₁.point x.1 i) := by simp

/-- On a right curve `Fin.natAdd n₁ j`, `disjointSumGeneratorEquiv.symm x` chooses
`Sum.inr (D₂.point x.2 j)`. -/
@[grind =] theorem point_disjointSumGeneratorEquiv_symm_natAdd
    (x : D₁.Generator × D₂.Generator) (j : Fin n₂) :
    (D₁.disjointSum D₂).point ((D₁.disjointSumGeneratorEquiv D₂).symm x) (Fin.natAdd n₁ j) =
      Sum.inr (D₂.point x.2 j) := by simp

/-- The `0`-chain of `(disjointSumGeneratorEquiv).symm (x₁, x₂)` splits as `Sum.elim`. -/
@[simp, grind =] theorem generatorChain_disjointSumGeneratorEquiv_symm
    (x₁ : D₁.Generator) (x₂ : D₂.Generator) :
    (D₁.disjointSum D₂).generatorChain ((D₁.disjointSumGeneratorEquiv D₂).symm (x₁, x₂)) =
      Sum.elim (D₁.generatorChain x₁) (D₂.generatorChain x₂) := by
  classical
  ext (p₁ | p₂)
  · rw [generatorChain_apply, Sum.elim_inl, generatorChain_apply, disjointSum_alpha_inl,
      point_disjointSumGeneratorEquiv_symm_castAdd]; simp
  · rw [generatorChain_apply, Sum.elim_inr, generatorChain_apply, disjointSum_alpha_inr,
      point_disjointSumGeneratorEquiv_symm_natAdd]; simp

/-- The generator count of `D₁.disjointSum D₂` is the product of the factor generator counts. -/
theorem card_generator_disjointSum :
    Fintype.card (D₁.disjointSum D₂).Generator =
      Fintype.card D₁.Generator * Fintype.card D₂.Generator := by
  rw [Fintype.card_congr (D₁.disjointSumGeneratorEquiv D₂), Fintype.card_prod]

end DisjointSum

end TauCeti.HeegaardIntersectionSystem

namespace TauCeti.HeegaardRegionSystem

/-! ### Disjoint sum and pointed connected sum of Heegaard region systems -/

section ConnectedSumBasepoint

variable {Basepoint₁ Basepoint₂ : Type*}

/-- Setoid on `Basepoint₁ ⊕ Basepoint₂` identifying `Sum.inl z₁` with `Sum.inr z₂`. -/
def connectedSumBasepointSetoid (z₁ : Basepoint₁) (z₂ : Basepoint₂) :
    Setoid (Basepoint₁ ⊕ Basepoint₂) where
  r a b := a = b ∨ (a = Sum.inl z₁ ∧ b = Sum.inr z₂) ∨ (a = Sum.inr z₂ ∧ b = Sum.inl z₁)
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro _ _ (rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        exacts [Or.inl rfl, Or.inr (Or.inr ⟨h2, h1⟩), Or.inr (Or.inl ⟨h2, h1⟩)]
      trans := by
        rintro _ _ _ (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (rfl | ⟨h3, rfl⟩ | ⟨h3, rfl⟩) <;> simp_all }

/-- Decidable equivalence relation instance on `connectedSumBasepointSetoid`. -/
instance instDecidableRelConnectedSumBasepointSetoid [DecidableEq Basepoint₁]
    [DecidableEq Basepoint₂] (z₁ : Basepoint₁) (z₂ : Basepoint₂) :
    DecidableRel (connectedSumBasepointSetoid z₁ z₂).r := fun a b ↦
  inferInstanceAs (Decidable (a = b ∨
    (a = Sum.inl z₁ ∧ b = Sum.inr z₂) ∨ (a = Sum.inr z₂ ∧ b = Sum.inl z₁)))

/-- Basepoint carrier `(Basepoint₁ ⊕ Basepoint₂) / (Sum.inl z₁ ~ Sum.inr z₂)` of the pointed
connected sum at `z₁` and `z₂`. -/
def ConnectedSumBasepoint (z₁ : Basepoint₁) (z₂ : Basepoint₂) : Type _ :=
  Quotient (connectedSumBasepointSetoid z₁ z₂)

/-- Decidable equality instance on `ConnectedSumBasepoint`. -/
instance instDecidableEqConnectedSumBasepoint [DecidableEq Basepoint₁] [DecidableEq Basepoint₂]
    (z₁ : Basepoint₁) (z₂ : Basepoint₂) : DecidableEq (ConnectedSumBasepoint z₁ z₂) :=
  inferInstanceAs (DecidableEq (Quotient (connectedSumBasepointSetoid z₁ z₂)))

/-- Finite basepoint instance on `ConnectedSumBasepoint`. -/
instance instFintypeConnectedSumBasepoint [Fintype Basepoint₁] [Fintype Basepoint₂]
    [DecidableEq Basepoint₁] [DecidableEq Basepoint₂] (z₁ : Basepoint₁) (z₂ : Basepoint₂) :
    Fintype (ConnectedSumBasepoint z₁ z₂) :=
  inferInstanceAs (Fintype (Quotient (connectedSumBasepointSetoid z₁ z₂)))

/-- Quotient map from `Basepoint₁ ⊕ Basepoint₂` onto `ConnectedSumBasepoint z₁ z₂`. -/
def connectedSumBasepointMk (z₁ : Basepoint₁) (z₂ : Basepoint₂) (b : Basepoint₁ ⊕ Basepoint₂) :
    ConnectedSumBasepoint z₁ z₂ :=
  Quotient.mk (connectedSumBasepointSetoid z₁ z₂) b

/-- Nonemptiness instance on `ConnectedSumBasepoint z₁ z₂` witnessed by the merged basepoint. -/
instance instNonemptyConnectedSumBasepoint (z₁ : Basepoint₁) (z₂ : Basepoint₂) :
    Nonempty (ConnectedSumBasepoint z₁ z₂) :=
  ⟨connectedSumBasepointMk z₁ z₂ (Sum.inl z₁)⟩

/-- In `ConnectedSumBasepoint z₁ z₂`, the right basepoint `Sum.inr z₂` equals `Sum.inl z₁`. -/
@[simp, grind =] theorem connectedSumBasepointMk_inr (z₁ : Basepoint₁) (z₂ : Basepoint₂) :
    connectedSumBasepointMk z₁ z₂ (Sum.inr z₂) = connectedSumBasepointMk z₁ z₂ (Sum.inl z₁) :=
  Quotient.sound (Or.inr (Or.inr ⟨rfl, rfl⟩))

/-- Two sum basepoints have equal images in `ConnectedSumBasepoint` iff they are equal or form the
identified basepoint pair `(Sum.inl z₁, Sum.inr z₂)`. -/
theorem connectedSumBasepointMk_eq_iff {z₁ : Basepoint₁} {z₂ : Basepoint₂}
    {a b : Basepoint₁ ⊕ Basepoint₂} :
    connectedSumBasepointMk z₁ z₂ a = connectedSumBasepointMk z₁ z₂ b ↔
      a = b ∨ (a = Sum.inl z₁ ∧ b = Sum.inr z₂) ∨ (a = Sum.inr z₂ ∧ b = Sum.inl z₁) :=
  Quotient.eq

/-- Subsingleton instance on `ConnectedSumBasepoint z₁ z₂` when both factor basepoint carriers are
subsingletons. -/
instance instSubsingletonConnectedSumBasepoint [Subsingleton Basepoint₁] [Subsingleton Basepoint₂]
    (z₁ : Basepoint₁) (z₂ : Basepoint₂) : Subsingleton (ConnectedSumBasepoint z₁ z₂) :=
  ⟨fun a b ↦ Quotient.inductionOn₂ a b fun x y ↦ by
    change connectedSumBasepointMk z₁ z₂ x = connectedSumBasepointMk z₁ z₂ y
    rcases x with x₁ | x₂ <;> rcases y with y₁ | y₂
    · rw [Subsingleton.elim x₁ y₁]
    · rw [Subsingleton.elim x₁ z₁, Subsingleton.elim y₂ z₂, connectedSumBasepointMk_inr]
    · rw [Subsingleton.elim x₂ z₂, Subsingleton.elim y₁ z₁, connectedSumBasepointMk_inr]
    · rw [Subsingleton.elim x₂ y₂]⟩

/-- Nontriviality instance on `ConnectedSumBasepoint z₁ z₂` whenever `Basepoint₁` is nontrivial. -/
instance instNontrivialConnectedSumBasepoint [Nontrivial Basepoint₁] (z₁ : Basepoint₁)
    (z₂ : Basepoint₂) : Nontrivial (ConnectedSumBasepoint z₁ z₂) := by
  obtain ⟨b₁, b₁', hb⟩ := exists_pair_ne Basepoint₁
  refine ⟨connectedSumBasepointMk z₁ z₂ (Sum.inl b₁),
    connectedSumBasepointMk z₁ z₂ (Sum.inl b₁'), fun heq ↦ ?_⟩
  rcases connectedSumBasepointMk_eq_iff.mp heq with h | ⟨_, h⟩ | ⟨h, _⟩
  · exact hb (Sum.inl.inj h)
  · exact Sum.inr_ne_inl h.symm
  · exact Sum.inl_ne_inr h

end ConnectedSumBasepoint

section DisjointAndConnectedSumDef

variable {n₁ n₂ : ℕ} {Point₁ Point₂ Region₁ Region₂ Basepoint₁ Basepoint₂ : Type*}
  (H₁ : HeegaardRegionSystem n₁ Point₁ Region₁ Basepoint₁)
  (H₂ : HeegaardRegionSystem n₂ Point₂ Region₂ Basepoint₂)

/-- Lift fiberwise single-cycle permutations along `Equiv.sumCongr`. -/
private theorem sumCongr_isCycleOn_disjointSum {σ₁ : Equiv.Perm Point₁} {σ₂ : Equiv.Perm Point₂}
    {f₁ : Point₁ → Fin n₁} {f₂ : Point₂ → Fin n₂}
    (hσ₁ : ∀ i : Fin n₁, σ₁.IsCycleOn {p₁ | f₁ p₁ = i})
    (hσ₂ : ∀ j : Fin n₂, σ₂.IsCycleOn {p₂ | f₂ p₂ = j}) (k : Fin (n₁ + n₂)) :
    Equiv.Perm.IsCycleOn (σ₁.sumCongr σ₂)
      {p : Point₁ ⊕ Point₂ |
        Sum.elim (fun p₁ ↦ Fin.castAdd n₂ (f₁ p₁)) (fun p₂ ↦ Fin.natAdd n₁ (f₂ p₂)) p = k} := by
  obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k
  · have hset : {p : Point₁ ⊕ Point₂ |
        Sum.elim (fun p₁ ↦ Fin.castAdd n₂ (f₁ p₁)) (fun p₂ ↦ Fin.natAdd n₁ (f₂ p₂)) p =
          finSumFinEquiv (Sum.inl i)} = Sum.inl '' {p₁ : Point₁ | f₁ p₁ = i} := by
      ext (p₁ | p₂)
      · simp
      · simp only [Sum.elim_inr, finSumFinEquiv_apply_left, Set.mem_ofPred_eq, Set.mem_image,
          reduceCtorEq, and_false, exists_false, iff_false]
        intro h; have hv := congrArg Fin.val h; simp at hv; omega
    rw [hset]; refine ⟨⟨?_, (σ₁.sumCongr σ₂).injective.injOn, ?_⟩, ?_⟩
    · rintro _ ⟨p₁, hp₁, rfl⟩; exact ⟨σ₁ p₁, (hσ₁ i).1.mapsTo hp₁, rfl⟩
    · rintro _ ⟨p₁, hp₁, rfl⟩
      obtain ⟨q₁, hq₁, rfl⟩ := (hσ₁ i).1.surjOn hp₁; exact ⟨Sum.inl q₁, ⟨q₁, hq₁, rfl⟩, rfl⟩
    · rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨q₁, hq₁, rfl⟩
      exact ((hσ₁ i).2 hp₁ hq₁).map (g := Sum.inl) fun _ ↦ rfl
  · have hset : {p : Point₁ ⊕ Point₂ |
        Sum.elim (fun p₁ ↦ Fin.castAdd n₂ (f₁ p₁)) (fun p₂ ↦ Fin.natAdd n₁ (f₂ p₂)) p =
          finSumFinEquiv (Sum.inr j)} = Sum.inr '' {p₂ : Point₂ | f₂ p₂ = j} := by
      ext (p₁ | p₂)
      · simp only [Sum.elim_inl, finSumFinEquiv_apply_right, Set.mem_ofPred_eq, Set.mem_image,
          reduceCtorEq, and_false, exists_false, iff_false]
        intro h; have hv := congrArg Fin.val h; simp at hv; omega
      · simp
    rw [hset]; refine ⟨⟨?_, (σ₁.sumCongr σ₂).injective.injOn, ?_⟩, ?_⟩
    · rintro _ ⟨p₂, hp₂, rfl⟩; exact ⟨σ₂ p₂, (hσ₂ j).1.mapsTo hp₂, rfl⟩
    · rintro _ ⟨p₂, hp₂, rfl⟩
      obtain ⟨q₂, hq₂, rfl⟩ := (hσ₂ j).1.surjOn hp₂; exact ⟨Sum.inr q₂, ⟨q₂, hq₂, rfl⟩, rfl⟩
    · rintro _ ⟨p₂, hp₂, rfl⟩ _ ⟨q₂, hq₂, rfl⟩
      exact ((hσ₂ j).2 hp₂ hq₂).map (g := Sum.inr) fun _ ↦ rfl

/-- Disjoint sum of two pointed Heegaard region incidence systems with nonempty intersection-point
sets, forming the coproduct on curves, points, regions, and basepoints. -/
def disjointSum [Nonempty Point₁] [Nonempty Point₂] :
    HeegaardRegionSystem (n₁ + n₂) (Point₁ ⊕ Point₂) (Region₁ ⊕ Region₂)
      (Basepoint₁ ⊕ Basepoint₂) where
  toHeegaardIntersectionSystem :=
    H₁.toHeegaardIntersectionSystem.disjointSum H₂.toHeegaardIntersectionSystem
  alphaNext := H₁.alphaNext.sumCongr H₂.alphaNext
  alphaNext_isCycleOn := by
    exact sumCongr_isCycleOn_disjointSum H₁.alphaNext_isCycleOn H₂.alphaNext_isCycleOn
  betaNext := H₁.betaNext.sumCongr H₂.betaNext
  betaNext_isCycleOn := by
    exact sumCongr_isCycleOn_disjointSum H₁.betaNext_isCycleOn H₂.betaNext_isCycleOn
  alphaLeft := Sum.map H₁.alphaLeft H₂.alphaLeft
  alphaRight := Sum.map H₁.alphaRight H₂.alphaRight
  betaLeft := Sum.map H₁.betaLeft H₂.betaLeft
  betaRight := Sum.map H₁.betaRight H₂.betaRight
  regionNonempty := H₁.regionNonempty.map Sum.inl
  crossingCompatible := fun p ↦ match p with
    | Sum.inl p₁ => (H₁.crossingCompatible p₁).imp
        (fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨congrArg Sum.inl h₁, congrArg Sum.inl h₂,
          congrArg Sum.inl h₃, congrArg Sum.inl h₄⟩)
        (fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨congrArg Sum.inl h₁, congrArg Sum.inl h₂,
          congrArg Sum.inl h₃, congrArg Sum.inl h₄⟩)
    | Sum.inr p₂ => (H₂.crossingCompatible p₂).imp
        (fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨congrArg Sum.inr h₁, congrArg Sum.inr h₂,
          congrArg Sum.inr h₃, congrArg Sum.inr h₄⟩)
        (fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨congrArg Sum.inr h₁, congrArg Sum.inr h₂,
          congrArg Sum.inr h₃, congrArg Sum.inr h₄⟩)
  regionCovered := fun r ↦ Or.inl <| match r with
    | Sum.inl r₁ => (H₁.regionCovered r₁).elim
        (fun ⟨p₁, hp₁⟩ ↦ ⟨Sum.inl p₁, hp₁.imp (congrArg Sum.inl)
          (Or.imp (congrArg Sum.inl) (Or.imp (congrArg Sum.inl) (congrArg Sum.inl)))⟩)
        (fun ⟨hempty, _⟩ ↦ (not_isEmpty_of_nonempty Point₁ hempty).elim)
    | Sum.inr r₂ => (H₂.regionCovered r₂).elim
        (fun ⟨p₂, hp₂⟩ ↦ ⟨Sum.inr p₂, hp₂.imp (congrArg Sum.inr)
          (Or.imp (congrArg Sum.inr) (Or.imp (congrArg Sum.inr) (congrArg Sum.inr)))⟩)
        (fun ⟨hempty, _⟩ ↦ (not_isEmpty_of_nonempty Point₂ hempty).elim)
  basepoint := Sum.map H₁.basepoint H₂.basepoint

/-- Explicit bijection between generators of `H₁.disjointSum H₂` and
`H₁.Generator × H₂.Generator`. -/
noncomputable abbrev disjointSumGeneratorEquiv [Nonempty Point₁] [Nonempty Point₂] :
    (H₁.disjointSum H₂).Generator ≃ H₁.Generator × H₂.Generator :=
  H₁.toHeegaardIntersectionSystem.disjointSumGeneratorEquiv H₂.toHeegaardIntersectionSystem

section DisjointSumSimp

variable [Nonempty Point₁] [Nonempty Point₂]

/-- Left successor along an `α`-curve in `H₁.disjointSum H₂`. -/
@[simp, grind =] theorem disjointSum_alphaNext_inl (p₁ : Point₁) :
    (H₁.disjointSum H₂).alphaNext (Sum.inl p₁) = Sum.inl (H₁.alphaNext p₁) := rfl

/-- Right successor along an `α`-curve in `H₁.disjointSum H₂`. -/
@[simp, grind =] theorem disjointSum_alphaNext_inr (p₂ : Point₂) :
    (H₁.disjointSum H₂).alphaNext (Sum.inr p₂) = Sum.inr (H₂.alphaNext p₂) := rfl

/-- Left predecessor along an `α`-curve in `H₁.disjointSum H₂`. -/
@[simp, grind =] theorem disjointSum_alphaNext_symm_inl (p₁ : Point₁) :
    (H₁.disjointSum H₂).alphaNext.symm (Sum.inl p₁) = Sum.inl (H₁.alphaNext.symm p₁) := rfl

/-- Right predecessor along an `α`-curve in `H₁.disjointSum H₂`. -/
@[simp, grind =] theorem disjointSum_alphaNext_symm_inr (p₂ : Point₂) :
    (H₁.disjointSum H₂).alphaNext.symm (Sum.inr p₂) = Sum.inr (H₂.alphaNext.symm p₂) := rfl

/-- Left successor along a `β`-curve in `H₁.disjointSum H₂`. -/
@[simp, grind =] theorem disjointSum_betaNext_inl (p₁ : Point₁) :
    (H₁.disjointSum H₂).betaNext (Sum.inl p₁) = Sum.inl (H₁.betaNext p₁) := rfl

/-- Right successor along a `β`-curve in `H₁.disjointSum H₂`. -/
@[simp, grind =] theorem disjointSum_betaNext_inr (p₂ : Point₂) :
    (H₁.disjointSum H₂).betaNext (Sum.inr p₂) = Sum.inr (H₂.betaNext p₂) := rfl

/-- Left predecessor along a `β`-curve in `H₁.disjointSum H₂`. -/
@[simp, grind =] theorem disjointSum_betaNext_symm_inl (p₁ : Point₁) :
    (H₁.disjointSum H₂).betaNext.symm (Sum.inl p₁) = Sum.inl (H₁.betaNext.symm p₁) := rfl

/-- Right predecessor along a `β`-curve in `H₁.disjointSum H₂`. -/
@[simp, grind =] theorem disjointSum_betaNext_symm_inr (p₂ : Point₂) :
    (H₁.disjointSum H₂).betaNext.symm (Sum.inr p₂) = Sum.inr (H₂.betaNext.symm p₂) := rfl

/-- Left region on the left side of an `α`-arc in `H₁.disjointSum H₂`. -/
@[simp, grind =] theorem disjointSum_alphaLeft_inl (p₁ : Point₁) :
    (H₁.disjointSum H₂).alphaLeft (Sum.inl p₁) = Sum.inl (H₁.alphaLeft p₁) := rfl

/-- Right region on the left side of an `α`-arc in `H₁.disjointSum H₂`. -/
@[simp, grind =] theorem disjointSum_alphaLeft_inr (p₂ : Point₂) :
    (H₁.disjointSum H₂).alphaLeft (Sum.inr p₂) = Sum.inr (H₂.alphaLeft p₂) := rfl

/-- Left region on the right side of an `α`-arc in `H₁.disjointSum H₂`. -/
@[simp, grind =] theorem disjointSum_alphaRight_inl (p₁ : Point₁) :
    (H₁.disjointSum H₂).alphaRight (Sum.inl p₁) = Sum.inl (H₁.alphaRight p₁) := rfl

/-- Right region on the right side of an `α`-arc in `H₁.disjointSum H₂`. -/
@[simp, grind =] theorem disjointSum_alphaRight_inr (p₂ : Point₂) :
    (H₁.disjointSum H₂).alphaRight (Sum.inr p₂) = Sum.inr (H₂.alphaRight p₂) := rfl

/-- Left region on the left side of a `β`-arc in `H₁.disjointSum H₂`. -/
@[simp, grind =] theorem disjointSum_betaLeft_inl (p₁ : Point₁) :
    (H₁.disjointSum H₂).betaLeft (Sum.inl p₁) = Sum.inl (H₁.betaLeft p₁) := rfl

/-- Right region on the left side of a `β`-arc in `H₁.disjointSum H₂`. -/
@[simp, grind =] theorem disjointSum_betaLeft_inr (p₂ : Point₂) :
    (H₁.disjointSum H₂).betaLeft (Sum.inr p₂) = Sum.inr (H₂.betaLeft p₂) := rfl

/-- Left region on the right side of a `β`-arc in `H₁.disjointSum H₂`. -/
@[simp, grind =] theorem disjointSum_betaRight_inl (p₁ : Point₁) :
    (H₁.disjointSum H₂).betaRight (Sum.inl p₁) = Sum.inl (H₁.betaRight p₁) := rfl

/-- Right region on the right side of a `β`-arc in `H₁.disjointSum H₂`. -/
@[simp, grind =] theorem disjointSum_betaRight_inr (p₂ : Point₂) :
    (H₁.disjointSum H₂).betaRight (Sum.inr p₂) = Sum.inr (H₂.betaRight p₂) := rfl

/-- Left basepoint region in `H₁.disjointSum H₂`. -/
@[simp, grind =] theorem disjointSum_basepoint_inl (z₁ : Basepoint₁) :
    (H₁.disjointSum H₂).basepoint (Sum.inl z₁) = Sum.inl (H₁.basepoint z₁) := rfl

/-- Right basepoint region in `H₁.disjointSum H₂`. -/
@[simp, grind =] theorem disjointSum_basepoint_inr (z₂ : Basepoint₂) :
    (H₁.disjointSum H₂).basepoint (Sum.inr z₂) = Sum.inr (H₂.basepoint z₂) := rfl

end DisjointSumSimp

/-- Setoid on `Region₁ ⊕ Region₂` identifying `Sum.inl (H₁.basepoint z₁)` with
`Sum.inr (H₂.basepoint z₂)`. -/
def connectedSumSetoid (z₁ : Basepoint₁) (z₂ : Basepoint₂) : Setoid (Region₁ ⊕ Region₂) :=
  connectedSumBasepointSetoid (H₁.basepoint z₁) (H₂.basepoint z₂)

/-- Decidable equivalence relation instance on `connectedSumSetoid`. -/
instance instDecidableRelConnectedSumSetoid [DecidableEq Region₁] [DecidableEq Region₂]
    (z₁ : Basepoint₁) (z₂ : Basepoint₂) :
    DecidableRel (H₁.connectedSumSetoid H₂ z₁ z₂).r :=
  instDecidableRelConnectedSumBasepointSetoid (H₁.basepoint z₁) (H₂.basepoint z₂)

/-- Region carrier of the pointed connected sum `H₁ #_{(z₁, z₂)} H₂`, identifying the basepoint
regions `Sum.inl (H₁.basepoint z₁)` and `Sum.inr (H₂.basepoint z₂)`. -/
def ConnectedSumRegion (z₁ : Basepoint₁) (z₂ : Basepoint₂) : Type _ :=
  Quotient (H₁.connectedSumSetoid H₂ z₁ z₂)

/-- Decidable equality instance on `ConnectedSumRegion`. -/
instance instDecidableEqConnectedSumRegion [DecidableEq Region₁] [DecidableEq Region₂]
    (z₁ : Basepoint₁) (z₂ : Basepoint₂) : DecidableEq (H₁.ConnectedSumRegion H₂ z₁ z₂) :=
  inferInstanceAs (DecidableEq (Quotient (H₁.connectedSumSetoid H₂ z₁ z₂)))

/-- Finite region instance on `ConnectedSumRegion`. -/
instance instFintypeConnectedSumRegion [Fintype Region₁] [Fintype Region₂]
    [DecidableEq Region₁] [DecidableEq Region₂] (z₁ : Basepoint₁) (z₂ : Basepoint₂) :
    Fintype (H₁.ConnectedSumRegion H₂ z₁ z₂) :=
  inferInstanceAs (Fintype (Quotient (H₁.connectedSumSetoid H₂ z₁ z₂)))

/-- Quotient map from `Region₁ ⊕ Region₂` onto `H₁.ConnectedSumRegion H₂ z₁ z₂`. -/
def connectedSumRegionMk (z₁ : Basepoint₁) (z₂ : Basepoint₂) (r : Region₁ ⊕ Region₂) :
    H₁.ConnectedSumRegion H₂ z₁ z₂ :=
  Quotient.mk (H₁.connectedSumSetoid H₂ z₁ z₂) r

/-- In `H₁.ConnectedSumRegion H₂ z₁ z₂`, the right basepoint region `Sum.inr (H₂.basepoint z₂)`
equals `Sum.inl (H₁.basepoint z₁)`. -/
@[simp, grind =] theorem connectedSumRegionMk_inr_basepoint (z₁ : Basepoint₁) (z₂ : Basepoint₂) :
    H₁.connectedSumRegionMk H₂ z₁ z₂ (Sum.inr (H₂.basepoint z₂)) =
      H₁.connectedSumRegionMk H₂ z₁ z₂ (Sum.inl (H₁.basepoint z₁)) :=
  Quotient.sound (Or.inr (Or.inr ⟨rfl, rfl⟩))

/-- Two sum regions have equal images in `ConnectedSumRegion` iff they are equal or form the
identified pair of basepoint regions. -/
theorem connectedSumRegionMk_eq_iff {z₁ : Basepoint₁} {z₂ : Basepoint₂}
    {a b : Region₁ ⊕ Region₂} :
    H₁.connectedSumRegionMk H₂ z₁ z₂ a = H₁.connectedSumRegionMk H₂ z₁ z₂ b ↔
      a = b ∨ (a = Sum.inl (H₁.basepoint z₁) ∧ b = Sum.inr (H₂.basepoint z₂)) ∨
        (a = Sum.inr (H₂.basepoint z₂) ∧ b = Sum.inl (H₁.basepoint z₁)) := Quotient.eq

/-- Pointed connected sum `H₁ #_{(z₁, z₂)} H₂` of two Heegaard region systems at chosen basepoints
`z₁` and `z₂`, merging `H₁.basepoint z₁` with `H₂.basepoint z₂` and `Sum.inl z₁` with
`Sum.inr z₂` on `ConnectedSumBasepoint z₁ z₂`. -/
def connectedSum [Nonempty Point₁] [Nonempty Point₂] (z₁ : Basepoint₁) (z₂ : Basepoint₂) :
    HeegaardRegionSystem (n₁ + n₂) (Point₁ ⊕ Point₂) (H₁.ConnectedSumRegion H₂ z₁ z₂)
      (ConnectedSumBasepoint z₁ z₂) where
  toHeegaardIntersectionSystem :=
    H₁.toHeegaardIntersectionSystem.disjointSum H₂.toHeegaardIntersectionSystem
  alphaNext := H₁.alphaNext.sumCongr H₂.alphaNext
  alphaNext_isCycleOn := by
    exact sumCongr_isCycleOn_disjointSum H₁.alphaNext_isCycleOn H₂.alphaNext_isCycleOn
  betaNext := H₁.betaNext.sumCongr H₂.betaNext
  betaNext_isCycleOn := by
    exact sumCongr_isCycleOn_disjointSum H₁.betaNext_isCycleOn H₂.betaNext_isCycleOn
  alphaLeft p := H₁.connectedSumRegionMk H₂ z₁ z₂ ((H₁.disjointSum H₂).alphaLeft p)
  alphaRight p := H₁.connectedSumRegionMk H₂ z₁ z₂ ((H₁.disjointSum H₂).alphaRight p)
  betaLeft p := H₁.connectedSumRegionMk H₂ z₁ z₂ ((H₁.disjointSum H₂).betaLeft p)
  betaRight p := H₁.connectedSumRegionMk H₂ z₁ z₂ ((H₁.disjointSum H₂).betaRight p)
  regionNonempty := ⟨H₁.connectedSumRegionMk H₂ z₁ z₂
    (Sum.inl (Classical.choice H₁.regionNonempty))⟩
  crossingCompatible p := ((H₁.disjointSum H₂).crossingCompatible p).imp
    (fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨congrArg _ h₁, congrArg _ h₂, congrArg _ h₃, congrArg _ h₄⟩)
    (fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨congrArg _ h₁, congrArg _ h₂, congrArg _ h₃, congrArg _ h₄⟩)
  regionCovered q := Or.inl <| Quotient.inductionOn q fun r ↦
    ((H₁.disjointSum H₂).regionCovered r).elim
      (fun ⟨p, hp⟩ ↦ ⟨p, hp.imp (congrArg _)
        (Or.imp (congrArg _) (Or.imp (congrArg _) (congrArg _)))⟩)
      (fun ⟨hempty, _⟩ ↦ (not_isEmpty_of_nonempty (Point₁ ⊕ Point₂) hempty).elim)
  basepoint := Quotient.lift
    (fun b ↦ H₁.connectedSumRegionMk H₂ z₁ z₂ ((H₁.disjointSum H₂).basepoint b))
    (by rintro a b (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp)

/-- Explicit bijection between generators of `H₁.connectedSum H₂ z₁ z₂` and
`H₁.Generator × H₂.Generator`. -/
noncomputable abbrev connectedSumGeneratorEquiv [Nonempty Point₁] [Nonempty Point₂]
    (z₁ : Basepoint₁) (z₂ : Basepoint₂) :
    (H₁.connectedSum H₂ z₁ z₂).Generator ≃ H₁.Generator × H₂.Generator :=
  H₁.toHeegaardIntersectionSystem.disjointSumGeneratorEquiv H₂.toHeegaardIntersectionSystem

/-- Basepoint evaluation on `H₁.connectedSum H₂ z₁ z₂` descends from `H₁.disjointSum H₂`. -/
@[simp, grind =] theorem connectedSum_basepoint_mk [Nonempty Point₁] [Nonempty Point₂]
    (z₁ : Basepoint₁) (z₂ : Basepoint₂) (b : Basepoint₁ ⊕ Basepoint₂) :
    (H₁.connectedSum H₂ z₁ z₂).basepoint (connectedSumBasepointMk z₁ z₂ b) =
      H₁.connectedSumRegionMk H₂ z₁ z₂ ((H₁.disjointSum H₂).basepoint b) := rfl

/-- Region Euler-characteristic function on `H₁.ConnectedSumRegion H₂ z₁ z₂`: assigns
`χ₁ (H₁.basepoint z₁) + χ₂ (H₂.basepoint z₂) - 2` to the merged basepoint region and preserves all
other region Euler characteristics. -/
def connectedSumChi [DecidableEq Region₁] [DecidableEq Region₂]
    (χ₁ : Region₁ → ℤ) (χ₂ : Region₂ → ℤ) (z₁ : Basepoint₁) (z₂ : Basepoint₂) :
    H₁.ConnectedSumRegion H₂ z₁ z₂ → ℤ :=
  Quotient.lift
    (fun r ↦ if r = Sum.inl (H₁.basepoint z₁) ∨ r = Sum.inr (H₂.basepoint z₂) then
        χ₁ (H₁.basepoint z₁) + χ₂ (H₂.basepoint z₂) - 2
      else Sum.elim χ₁ χ₂ r)
    (by rintro a b (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp)

/-- Value of `connectedSumChi` on the merged basepoint region. -/
@[simp, grind =] theorem connectedSumChi_basepoint [DecidableEq Region₁] [DecidableEq Region₂]
    (χ₁ : Region₁ → ℤ) (χ₂ : Region₂ → ℤ) (z₁ : Basepoint₁) (z₂ : Basepoint₂) :
    H₁.connectedSumChi H₂ χ₁ χ₂ z₁ z₂
      (H₁.connectedSumRegionMk H₂ z₁ z₂ (Sum.inl (H₁.basepoint z₁))) =
      χ₁ (H₁.basepoint z₁) + χ₂ (H₂.basepoint z₂) - 2 := by
  change (if _ then _ else _) = _; simp

/-- Value of `connectedSumChi` on a non-basepoint left region `r₁ ≠ H₁.basepoint z₁`. -/
@[simp, grind =] theorem connectedSumChi_inl_of_ne [DecidableEq Region₁] [DecidableEq Region₂]
    (χ₁ : Region₁ → ℤ) (χ₂ : Region₂ → ℤ) {z₁ : Basepoint₁} (z₂ : Basepoint₂) {r₁ : Region₁}
    (hne : r₁ ≠ H₁.basepoint z₁) :
    H₁.connectedSumChi H₂ χ₁ χ₂ z₁ z₂ (H₁.connectedSumRegionMk H₂ z₁ z₂ (Sum.inl r₁)) =
      χ₁ r₁ := by
  change (if _ then _ else _) = _; simp [hne]

/-- Value of `connectedSumChi` on a non-basepoint right region `r₂ ≠ H₂.basepoint z₂`. -/
@[simp, grind =] theorem connectedSumChi_inr_of_ne [DecidableEq Region₁] [DecidableEq Region₂]
    (χ₁ : Region₁ → ℤ) (χ₂ : Region₂ → ℤ) (z₁ : Basepoint₁) {z₂ : Basepoint₂} {r₂ : Region₂}
    (hne : r₂ ≠ H₂.basepoint z₂) :
    H₁.connectedSumChi H₂ χ₁ χ₂ z₁ z₂ (H₁.connectedSumRegionMk H₂ z₁ z₂ (Sum.inr r₂)) =
      χ₂ r₂ := by
  change (if _ then _ else _) = _; simp [hne]

end DisjointAndConnectedSumDef

end TauCeti.HeegaardRegionSystem

end
