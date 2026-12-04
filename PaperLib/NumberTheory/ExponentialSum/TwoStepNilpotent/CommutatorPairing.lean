module

public import PaperLib.NumberTheory.ExponentialSum.TwoStepNilpotent.Basic

/-!
# Alternating Commutator Pairings and Radical Structure

In a two-step nilpotent group $G$, the commutator subgroup $[G, G]$ lies inside the center
$Z(G)$, making $[G, G]$, $Z(G)$, the central quotient $G / Z(G)$, and the abelianization
$G^{\mathrm{ab}} = G / [G, G]$ commutative groups. Writing these commutative pieces additively
turns the group commutator bracket $(x, y) \mapsto [x, y]$ into canonical alternating
$\mathbb{Z}$-bilinear (bi-additive) pairings
$B_{\mathrm{cent}} : (G / Z(G)) \times (G / Z(G)) \to [G, G]$ and
$B_{\mathrm{ab}} : G^{\mathrm{ab}} \times G^{\mathrm{ab}} \to [G, G]$ (together with their
compositions into $Z(G)$), related by the canonical surjection
$G^{\mathrm{ab}} \twoheadrightarrow G / Z(G)$.

We prove that $B_{\mathrm{cent}}$ is non-degenerate on both sides (trivial left and right
radicals, so $G / Z(G)$ embeds into $\mathrm{Hom}_{\mathbb{Z}}(G / Z(G), [G, G])$), whereas the
left and right radicals of $B_{\mathrm{ab}}$ both equal the image of $Z(G)$ in $G^{\mathrm{ab}}$,
inducing an explicit additive group isomorphism
$G^{\mathrm{ab}} / \ker(B_{\mathrm{ab}}) \simeq_+ G / Z(G)$. Finally, we record nontrivial
abelian and non-abelian witnesses showing that $B_{\mathrm{ab}}$ vanishes on commutative groups
such as `Multiplicative ℤ` and is nonzero on `TauCeti.HeisenbergGroup ℤ`. All results in this
module are proved under standard Lean axioms.

## Main declarations

- `PaperLib.Group.IsTwoStepNilpotent.instIsMulCommutativeCommutator`,
  `PaperLib.Group.IsTwoStepNilpotent.instCommGroupCommutator`,
  `PaperLib.Group.IsTwoStepNilpotent.instCommGroupQuotientCenter`,
  `PaperLib.Group.IsTwoStepNilpotent.instCommGroupCenter`: commutative group structures on
  $[G, G]$, $G / Z(G)$, and $Z(G)$ for two-step nilpotent $G$.
- `PaperLib.Group.IsTwoStepNilpotent.commutatorSubgroupElement`,
  `PaperLib.Group.IsTwoStepNilpotent.commutatorToCenterHom`,
  `PaperLib.Group.IsTwoStepNilpotent.commutatorToCenterAddHom`,
  `PaperLib.Group.IsTwoStepNilpotent.abelianizationToQuotientCenter`,
  `PaperLib.Group.IsTwoStepNilpotent.commutatorSubgroupMap`: bundled commutator elements in
  $[G, G]$, canonical inclusion $[G, G] \hookrightarrow Z(G)$, canonical quotient map
  $G^{\mathrm{ab}} \twoheadrightarrow G / Z(G)$, and functorial map $[G, G] \to [H, H]$.
- `PaperLib.Group.IsTwoStepNilpotent.centerCommutatorPairing`,
  `PaperLib.Group.IsTwoStepNilpotent.centerToCenterCommutatorPairing`,
  `PaperLib.Group.IsTwoStepNilpotent.abelianizationCommutatorPairing`,
  `PaperLib.Group.IsTwoStepNilpotent.abelianizationToCenterCommutatorPairing`: alternating
  bi-additive commutator pairings on $G / Z(G)$ and $G^{\mathrm{ab}}$ valued in $[G, G]$ and
  $Z(G)$, with evaluation, alternating/skew-symmetric laws, factorization, and functoriality.
- `PaperLib.Group.IsTwoStepNilpotent.forall_centerCommutatorPairing_eq_zero_iff`,
  `PaperLib.Group.IsTwoStepNilpotent.forall_centerCommutatorPairing_left_eq_zero_iff`,
  `PaperLib.Group.IsTwoStepNilpotent.centerCommutatorPairing_injective`,
  `PaperLib.Group.IsTwoStepNilpotent.centerCommutatorPairing_flip_injective`,
  `PaperLib.Group.IsTwoStepNilpotent.forall_abelianizationCommutatorPairing_of_eq_zero_iff`,
  `PaperLib.Group.IsTwoStepNilpotent.ker_abelianizationCommutatorPairing`,
  `PaperLib.Group.IsTwoStepNilpotent.quotientKerAbelianizationCommutatorPairingAddEquiv`:
  non-degeneracy on $G / Z(G)$, exact radical on $G^{\mathrm{ab}}$, and induced isomorphism
  with $G / Z(G)$.
- `PaperLib.Group.IsTwoStepNilpotent.abelianizationCommutatorPairing_eq_zero_of_isMulCommutative`,
  `PaperLib.Group.IsTwoStepNilpotent.abelianizationCommutatorPairing_mul_int_eq_zero`,
  `PaperLib.Group.IsTwoStepNilpotent.abelianizationCommutatorPairing_heisenberg_int_ne_zero`:
  nontrivial vanishing and non-vanishing witnesses for the commutator pairing.

## References

- Derek J. S. Robinson, *A Course in the Theory of Groups*, Springer, 1996,
  DOI `10.1007/978-1-4419-8594-1`.
- Robert B. Warfield, *Nilpotent Groups*, Springer, 1976, DOI `10.1007/bfb0080152`.
- Reinhold Baer, *Groups with Abelian Central Quotient Group*, Transactions of the American
  Mathematical Society (1938), DOI `10.1090/s0002-9947-1938-1501972-1`.
- Reinhold Baer, *Groups with preassigned central and central quotient group*, Transactions of the
  American Mathematical Society (1938), DOI `10.1090/s0002-9947-1938-1501973-3`.
-/

public section

namespace PaperLib

open scoped commutatorElement

namespace Group.IsTwoStepNilpotent

/-! ### 1. Commutative Derived Subgroup and Alternating Bilinear Pairings -/

section CommutativeInstances

variable {G : Type*} [Group G] [Group.IsTwoStepNilpotent G]

/-- In a two-step nilpotent group $G$, the commutator subgroup $[G, G]$ has commutative
multiplication since $[G, G] \le Z(G)$. -/
scoped instance instIsMulCommutativeCommutator : IsMulCommutative (commutator G) :=
  ⟨⟨fun a b ↦ Subtype.ext (Subgroup.mem_center_iff.mp
    (Group.IsTwoStepNilpotent.commutator_le_center b.2) a.1)⟩⟩

/-- In a two-step nilpotent group $G$, the commutator subgroup $[G, G]$ is a `CommGroup`. -/
scoped instance instCommGroupCommutator : CommGroup (commutator G) :=
  { (inferInstance : Group (commutator G)) with mul_comm := mul_comm' }

/-- In a two-step nilpotent group $G$, the central quotient $G / Z(G)$ is a `CommGroup`. -/
scoped instance instCommGroupQuotientCenter : CommGroup (G ⧸ Subgroup.center G) :=
  { (inferInstance : Group (G ⧸ Subgroup.center G)) with mul_comm := mul_comm' }

end CommutativeInstances

/-- The center $Z(G)$ of any group $G$ is a `CommGroup`. -/
scoped instance instCommGroupCenter {G : Type*} [Group G] : CommGroup (Subgroup.center G) :=
  { (inferInstance : Group (Subgroup.center G)) with mul_comm := mul_comm' }

private theorem abelianization_of_surjective {G : Type*} [Group G] :
    Function.Surjective (_root_.Group.Abelianization.of : G →* _root_.Group.Abelianization G) :=
  _root_.Group.Abelianization.surjective_of G

section BundledCommutatorElements

/-- The commutator $[x, y]$ of two elements $x, y \in G$, bundled as an element of the commutator
subgroup `commutator G`. -/
def commutatorSubgroupElement {G : Type*} [Group G] (x y : G) : commutator G :=
  ⟨⁅x, y⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)⟩

/-- Explicit definition of `PaperLib.Group.IsTwoStepNilpotent.commutatorSubgroupElement`. -/
theorem commutatorSubgroupElement_def {G : Type*} [Group G] (x y : G) :
    commutatorSubgroupElement x y =
      ⟨⁅x, y⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)⟩ := by
  rfl

/-- Coercing `commutatorSubgroupElement x y` to $G$ recovers `⁅x, y⁆`. -/
@[simp, grind =]
theorem coe_commutatorSubgroupElement {G : Type*} [Group G] (x y : G) :
    ((commutatorSubgroupElement x y : commutator G) : G) = ⁅x, y⁆ := by rfl

/-- In any group $G$, the bundled self-commutator `commutatorSubgroupElement x x` equals $1$. -/
@[simp]
theorem commutatorSubgroupElement_self_eq_one {G : Type*} [Group G] (x : G) :
    commutatorSubgroupElement x x = 1 :=
  Subtype.ext (commutatorElement_self x)

/-- In any group $G$, `commutatorSubgroupElement 1 y` equals $1$. -/
@[simp]
theorem commutatorSubgroupElement_one_left {G : Type*} [Group G] (y : G) :
    commutatorSubgroupElement 1 y = 1 :=
  Subtype.ext (commutatorElement_one_left y)

/-- In any group $G$, `commutatorSubgroupElement x 1` equals $1$. -/
@[simp]
theorem commutatorSubgroupElement_one_right {G : Type*} [Group G] (x : G) :
    commutatorSubgroupElement x 1 = 1 :=
  Subtype.ext (commutatorElement_one_right x)

/-- Skew-symmetry of `commutatorSubgroupElement`: $[y, x] = [x, y]^{-1}$ in `commutator G`. -/
theorem commutatorSubgroupElement_swap_eq_inv {G : Type*} [Group G] (x y : G) :
    commutatorSubgroupElement y x = (commutatorSubgroupElement x y)⁻¹ :=
  Subtype.ext (commutatorElement_inv x y).symm

section TwoStep

variable {G : Type*} [Group G] [Group.IsTwoStepNilpotent G]

/-- Left multiplicativity of `commutatorSubgroupElement` in a two-step nilpotent group. -/
theorem commutatorSubgroupElement_mul_left (x₁ x₂ y : G) :
    commutatorSubgroupElement (x₁ * x₂) y =
      commutatorSubgroupElement x₁ y * commutatorSubgroupElement x₂ y :=
  Subtype.ext (commutatorElement_mul_left x₁ x₂ y)

/-- Right multiplicativity of `commutatorSubgroupElement` in a two-step nilpotent group. -/
theorem commutatorSubgroupElement_mul_right (x y₁ y₂ : G) :
    commutatorSubgroupElement x (y₁ * y₂) =
      commutatorSubgroupElement x y₁ * commutatorSubgroupElement x y₂ :=
  Subtype.ext (commutatorElement_mul_right x y₁ y₂)

/-- Left inversion for `commutatorSubgroupElement` in a two-step nilpotent group. -/
@[simp]
theorem commutatorSubgroupElement_inv_left (x y : G) :
    commutatorSubgroupElement x⁻¹ y = (commutatorSubgroupElement x y)⁻¹ :=
  Subtype.ext (commutatorElement_inv_left x y)

/-- Right inversion for `commutatorSubgroupElement` in a two-step nilpotent group. -/
@[simp]
theorem commutatorSubgroupElement_inv_right (x y : G) :
    commutatorSubgroupElement x y⁻¹ = (commutatorSubgroupElement x y)⁻¹ :=
  Subtype.ext (commutatorElement_inv_right x y)

end TwoStep

/-- The canonical subgroup inclusion $[G, G] \hookrightarrow Z(G)$ for a two-step nilpotent
group $G$. -/
def commutatorToCenterHom (G : Type*) [Group G] [Group.IsTwoStepNilpotent G] :
    commutator G →* Subgroup.center G :=
  Subgroup.inclusion Group.IsTwoStepNilpotent.commutator_le_center

/-- Explicit definition of `PaperLib.Group.IsTwoStepNilpotent.commutatorToCenterHom`. -/
theorem commutatorToCenterHom_def (G : Type*) [Group G] [Group.IsTwoStepNilpotent G] :
    commutatorToCenterHom G = Subgroup.inclusion Group.IsTwoStepNilpotent.commutator_le_center := by
  rfl

/-- Coercing `commutatorToCenterHom G c` to $G$ recovers `(c : G)`. -/
@[simp, grind =]
theorem coe_commutatorToCenterHom {G : Type*} [Group G] [Group.IsTwoStepNilpotent G]
    (c : commutator G) : ((commutatorToCenterHom G c : Subgroup.center G) : G) = (c : G) := by rfl

/-- `commutatorToCenterHom G` is injective. -/
theorem commutatorToCenterHom_injective (G : Type*) [Group G] [Group.IsTwoStepNilpotent G] :
    Function.Injective (commutatorToCenterHom G) :=
  Subgroup.inclusion_injective Group.IsTwoStepNilpotent.commutator_le_center

/-- Additive form of the canonical inclusion $[G, G] \hookrightarrow Z(G)$ for a two-step
nilpotent group $G$. -/
def commutatorToCenterAddHom (G : Type*) [Group G] [Group.IsTwoStepNilpotent G] :
    Additive (commutator G) →+ Additive (Subgroup.center G) :=
  MonoidHom.toAdditive (commutatorToCenterHom G)

/-- Explicit definition of `PaperLib.Group.IsTwoStepNilpotent.commutatorToCenterAddHom`. -/
theorem commutatorToCenterAddHom_def (G : Type*) [Group G] [Group.IsTwoStepNilpotent G] :
    commutatorToCenterAddHom G = MonoidHom.toAdditive (commutatorToCenterHom G) := by rfl

/-- Applying `commutatorToCenterAddHom G` to `Additive.ofMul c` gives
`Additive.ofMul (commutatorToCenterHom G c)`. -/
@[simp, grind =]
theorem commutatorToCenterAddHom_ofMul {G : Type*} [Group G] [Group.IsTwoStepNilpotent G]
    (c : commutator G) :
    commutatorToCenterAddHom G (Additive.ofMul c) = Additive.ofMul (commutatorToCenterHom G c) := by
  rfl

/-- `commutatorToCenterAddHom G` is injective. -/
theorem commutatorToCenterAddHom_injective (G : Type*) [Group G] [Group.IsTwoStepNilpotent G] :
    Function.Injective (commutatorToCenterAddHom G) := by
  intro a b hab
  obtain ⟨c₁, rfl⟩ := Additive.ofMul.surjective a
  obtain ⟨c₂, rfl⟩ := Additive.ofMul.surjective b
  exact congrArg Additive.ofMul
    (commutatorToCenterHom_injective G (Additive.ofMul.injective hab))

/-- The canonical group homomorphism $[G, G] \to [H, H]$ induced by any group homomorphism
$f : G \to H$. -/
def commutatorSubgroupMap {G H : Type*} [Group G] [Group H] (f : G →* H) :
    commutator G →* commutator H where
  toFun c := ⟨f c.1, by
    have hc : f c.1 ∈ (commutator G).map f := Subgroup.mem_map_of_mem f c.2
    rw [map_commutator_eq] at hc
    exact Subgroup.commutator_mono le_top le_top hc⟩
  map_one' := Subtype.ext (map_one f)
  map_mul' a b := Subtype.ext (map_mul f a.1 b.1)

/-- Explicit definition of `PaperLib.Group.IsTwoStepNilpotent.commutatorSubgroupMap`. -/
theorem commutatorSubgroupMap_def {G H : Type*} [Group G] [Group H] (f : G →* H) :
    (commutatorSubgroupMap f : commutator G → commutator H) =
      fun c ↦ ⟨f c.1, by
        have hc : f c.1 ∈ (commutator G).map f := Subgroup.mem_map_of_mem f c.2
        rw [map_commutator_eq] at hc
        exact Subgroup.commutator_mono le_top le_top hc⟩ := by rfl

/-- Coercing `commutatorSubgroupMap f c` to $H$ evaluates $f$ on `(c : G)`. -/
@[simp, grind =]
theorem coe_commutatorSubgroupMap {G H : Type*} [Group G] [Group H] (f : G →* H)
    (c : commutator G) : ((commutatorSubgroupMap f c : commutator H) : H) = f (c : G) := by rfl

/-- `commutatorSubgroupMap f` sends `commutatorSubgroupElement x y` to
`commutatorSubgroupElement (f x) (f y)`. -/
@[simp, grind =]
theorem commutatorSubgroupMap_commutatorSubgroupElement {G H : Type*} [Group G] [Group H]
    (f : G →* H) (x y : G) :
    commutatorSubgroupMap f (commutatorSubgroupElement x y) =
      commutatorSubgroupElement (f x) (f y) :=
  Subtype.ext (map_commutatorElement f x y)

/-- `commutatorSubgroupMap` preserves the identity homomorphism. -/
@[simp]
theorem commutatorSubgroupMap_id (G : Type*) [Group G] :
    commutatorSubgroupMap (MonoidHom.id G) = MonoidHom.id (commutator G) := by ext c; rfl

/-- `commutatorSubgroupMap` preserves composition of group homomorphisms. -/
@[simp]
theorem commutatorSubgroupMap_comp {G H K : Type*} [Group G] [Group H] [Group K]
    (g : H →* K) (f : G →* H) :
    commutatorSubgroupMap (g.comp f) =
      (commutatorSubgroupMap g).comp (commutatorSubgroupMap f) := by ext c; rfl

end BundledCommutatorElements

section CommutatorPairings

private def centerQuotientRightHom (G : Type*) [Group G] [Group.IsTwoStepNilpotent G] (x : G) :
    G ⧸ Subgroup.center G →* commutator G :=
  QuotientGroup.lift (Subgroup.center G)
    { toFun := fun y ↦ commutatorSubgroupElement x y
      map_one' := commutatorSubgroupElement_one_right x
      map_mul' := fun y₁ y₂ ↦ commutatorSubgroupElement_mul_right x y₁ y₂ }
    (fun z hz ↦ by
      rw [MonoidHom.mem_ker, Subtype.ext_iff]
      exact commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hz x))

private def centerQuotientBihom (G : Type*) [Group G] [Group.IsTwoStepNilpotent G] :
    G ⧸ Subgroup.center G →* G ⧸ Subgroup.center G →* commutator G :=
  QuotientGroup.lift (Subgroup.center G)
    { toFun := centerQuotientRightHom G
      map_one' := MonoidHom.ext fun v ↦ by
        induction v using QuotientGroup.induction_on with
        | H y => exact commutatorSubgroupElement_one_left y
      map_mul' := fun x₁ x₂ ↦ MonoidHom.ext fun v ↦ by
        induction v using QuotientGroup.induction_on with
        | H y => exact commutatorSubgroupElement_mul_left x₁ x₂ y }
    (fun z hz ↦ by
      rw [MonoidHom.mem_ker]
      refine MonoidHom.ext fun v ↦ ?_
      induction v using QuotientGroup.induction_on with
      | H y =>
        exact Subtype.ext
          (commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hz y).symm))

/-- The canonical alternating $\mathbb{Z}$-bilinear (bi-additive) commutator pairing
$B_{\mathrm{cent}} : (G / Z(G)) \times (G / Z(G)) \to [G, G]$ on the central quotient of a
two-step nilpotent group $G$, written additively via `Additive`. -/
def centerCommutatorPairing (G : Type*) [Group G] [Group.IsTwoStepNilpotent G] :
    Additive (G ⧸ Subgroup.center G) →+
      Additive (G ⧸ Subgroup.center G) →+ Additive (commutator G) where
  toFun u := MonoidHom.toAdditive (centerQuotientBihom G (Additive.toMul u))
  map_zero' := AddMonoidHom.ext fun v ↦ by
    change Additive.ofMul (centerQuotientBihom G 1 (Additive.toMul v)) = 0
    simp
  map_add' u₁ u₂ := AddMonoidHom.ext fun v ↦ by
    change Additive.ofMul (centerQuotientBihom G (Additive.toMul u₁ * Additive.toMul u₂)
      (Additive.toMul v)) =
      Additive.ofMul (centerQuotientBihom G (Additive.toMul u₁) (Additive.toMul v)) +
      Additive.ofMul (centerQuotientBihom G (Additive.toMul u₂) (Additive.toMul v))
    rw [map_mul, MonoidHom.mul_apply, ofMul_mul]

/-- Evaluation of `centerCommutatorPairing G` on central coset representatives $x, y \in G$. -/
@[simp, grind =]
theorem centerCommutatorPairing_mk {G : Type*} [Group G] [Group.IsTwoStepNilpotent G] (x y : G) :
    centerCommutatorPairing G
      (Additive.ofMul (x : G ⧸ Subgroup.center G))
      (Additive.ofMul (y : G ⧸ Subgroup.center G)) =
      Additive.ofMul (commutatorSubgroupElement x y) := by rfl

/-- The central quotient commutator pairing valued in `Additive (Subgroup.center G)`, obtained by
composing `centerCommutatorPairing G` with the inclusion $[G, G] \hookrightarrow Z(G)$. -/
def centerToCenterCommutatorPairing (G : Type*) [Group G] [Group.IsTwoStepNilpotent G] :
    Additive (G ⧸ Subgroup.center G) →+
      Additive (G ⧸ Subgroup.center G) →+ Additive (Subgroup.center G) where
  toFun u := (commutatorToCenterAddHom G).comp (centerCommutatorPairing G u)
  map_zero' := by ext v; simp
  map_add' u₁ u₂ := by ext v; simp

/-- Explicit formula for
`PaperLib.Group.IsTwoStepNilpotent.centerToCenterCommutatorPairing`. -/
theorem centerToCenterCommutatorPairing_def {G : Type*} [Group G] [Group.IsTwoStepNilpotent G]
    (u v : Additive (G ⧸ Subgroup.center G)) :
    centerToCenterCommutatorPairing G u v =
      commutatorToCenterAddHom G (centerCommutatorPairing G u v) := by rfl

/-- Evaluation of `centerToCenterCommutatorPairing G` on central coset representatives
$x, y \in G$. -/
@[simp, grind =]
theorem centerToCenterCommutatorPairing_mk {G : Type*} [Group G] [Group.IsTwoStepNilpotent G]
    (x y : G) :
    centerToCenterCommutatorPairing G
      (Additive.ofMul (x : G ⧸ Subgroup.center G))
      (Additive.ofMul (y : G ⧸ Subgroup.center G)) =
      Additive.ofMul ⟨⁅x, y⁆, commutatorElement_mem_center x y⟩ := by rfl

/-- The canonical surjective homomorphism $q : G^{\mathrm{ab}} \twoheadrightarrow G / Z(G)$ for a
two-step nilpotent group $G$. -/
def abelianizationToQuotientCenter (G : Type*) [Group G] [Group.IsTwoStepNilpotent G] :
    _root_.Group.Abelianization G →* G ⧸ Subgroup.center G :=
  _root_.Group.Abelianization.lift (QuotientGroup.mk' (Subgroup.center G))

/-- Explicit definition of
`PaperLib.Group.IsTwoStepNilpotent.abelianizationToQuotientCenter`. -/
theorem abelianizationToQuotientCenter_def (G : Type*) [Group G] [Group.IsTwoStepNilpotent G] :
    abelianizationToQuotientCenter G =
      _root_.Group.Abelianization.lift (QuotientGroup.mk' (Subgroup.center G)) := by rfl

/-- Evaluating `abelianizationToQuotientCenter G` on `_root_.Group.Abelianization.of x`
yields the central coset of $x$. -/
@[simp, grind =]
theorem abelianizationToQuotientCenter_of {G : Type*} [Group G] [Group.IsTwoStepNilpotent G]
    (x : G) :
    abelianizationToQuotientCenter G (_root_.Group.Abelianization.of x) =
      (x : G ⧸ Subgroup.center G) := by rfl

/-- `abelianizationToQuotientCenter G` is surjective. -/
theorem abelianizationToQuotientCenter_surjective (G : Type*) [Group G]
    [Group.IsTwoStepNilpotent G] :
    Function.Surjective (abelianizationToQuotientCenter G) := by
  intro q
  induction q using QuotientGroup.induction_on with
  | H x => exact ⟨_root_.Group.Abelianization.of x, rfl⟩

/-- The canonical alternating $\mathbb{Z}$-bilinear (bi-additive) commutator pairing
$B_{\mathrm{ab}} : G^{\mathrm{ab}} \times G^{\mathrm{ab}} \to [G, G]$ on the abelianization of a
two-step nilpotent group $G$, written additively via `Additive`. -/
def abelianizationCommutatorPairing (G : Type*) [Group G] [Group.IsTwoStepNilpotent G] :
    Additive (_root_.Group.Abelianization G) →+
      Additive (_root_.Group.Abelianization G) →+ Additive (commutator G) where
  toFun u := (centerCommutatorPairing G
    (MonoidHom.toAdditive (abelianizationToQuotientCenter G) u)).comp
    (MonoidHom.toAdditive (abelianizationToQuotientCenter G))
  map_zero' := by ext v; simp
  map_add' u₁ u₂ := by ext v; simp

/-- Explicit factorization definition of `abelianizationCommutatorPairing G` through
`abelianizationToQuotientCenter G` and `centerCommutatorPairing G`. -/
theorem abelianizationCommutatorPairing_def {G : Type*} [Group G] [Group.IsTwoStepNilpotent G]
    (u v : Additive (_root_.Group.Abelianization G)) :
    abelianizationCommutatorPairing G u v =
      centerCommutatorPairing G
        (MonoidHom.toAdditive (abelianizationToQuotientCenter G) u)
        (MonoidHom.toAdditive (abelianizationToQuotientCenter G) v) := by rfl

/-- Evaluation of `abelianizationCommutatorPairing G` on abelianization classes of $x, y \in G$. -/
@[simp, grind =]
theorem abelianizationCommutatorPairing_of {G : Type*} [Group G] [Group.IsTwoStepNilpotent G]
    (x y : G) :
    abelianizationCommutatorPairing G
      (Additive.ofMul (_root_.Group.Abelianization.of x))
      (Additive.ofMul (_root_.Group.Abelianization.of y)) =
      Additive.ofMul (commutatorSubgroupElement x y) := by rfl

/-- The abelianization commutator pairing valued in `Additive (Subgroup.center G)`, obtained by
composing `abelianizationCommutatorPairing G` with $[G, G] \hookrightarrow Z(G)$. -/
def abelianizationToCenterCommutatorPairing (G : Type*) [Group G] [Group.IsTwoStepNilpotent G] :
    Additive (_root_.Group.Abelianization G) →+
      Additive (_root_.Group.Abelianization G) →+ Additive (Subgroup.center G) where
  toFun u := (commutatorToCenterAddHom G).comp (abelianizationCommutatorPairing G u)
  map_zero' := by ext v; simp
  map_add' u₁ u₂ := by ext v; simp

/-- Explicit formula for
`PaperLib.Group.IsTwoStepNilpotent.abelianizationToCenterCommutatorPairing`. -/
theorem abelianizationToCenterCommutatorPairing_def {G : Type*} [Group G]
    [Group.IsTwoStepNilpotent G] (u v : Additive (_root_.Group.Abelianization G)) :
    abelianizationToCenterCommutatorPairing G u v =
      commutatorToCenterAddHom G (abelianizationCommutatorPairing G u v) := by rfl

/-- Evaluation of `abelianizationToCenterCommutatorPairing G` on abelianization classes of
$x, y \in G$. -/
@[simp, grind =]
theorem abelianizationToCenterCommutatorPairing_of {G : Type*} [Group G]
    [Group.IsTwoStepNilpotent G] (x y : G) :
    abelianizationToCenterCommutatorPairing G
      (Additive.ofMul (_root_.Group.Abelianization.of x))
      (Additive.ofMul (_root_.Group.Abelianization.of y)) =
      Additive.ofMul ⟨⁅x, y⁆, commutatorElement_mem_center x y⟩ := by rfl

section PairingLaws

variable {G : Type*} [Group G] [Group.IsTwoStepNilpotent G]

/-- `centerCommutatorPairing G` is alternating: $B_{\mathrm{cent}}(u, u) = 0$. -/
@[simp]
theorem centerCommutatorPairing_self (u : Additive (G ⧸ Subgroup.center G)) :
    centerCommutatorPairing G u u = 0 := by
  obtain ⟨q, rfl⟩ := Additive.ofMul.surjective u
  induction q using QuotientGroup.induction_on with
  | H x => rw [centerCommutatorPairing_mk, commutatorSubgroupElement_self_eq_one, ofMul_one]

/-- `centerCommutatorPairing G` is skew-symmetric:
$B_{\mathrm{cent}}(v, u) = - B_{\mathrm{cent}}(u, v)$. -/
theorem centerCommutatorPairing_swap (u v : Additive (G ⧸ Subgroup.center G)) :
    centerCommutatorPairing G v u = - centerCommutatorPairing G u v := by
  obtain ⟨q₁, rfl⟩ := Additive.ofMul.surjective u
  obtain ⟨q₂, rfl⟩ := Additive.ofMul.surjective v
  induction q₁ using QuotientGroup.induction_on with
  | H x =>
    induction q₂ using QuotientGroup.induction_on with
    | H y =>
      rw [centerCommutatorPairing_mk, centerCommutatorPairing_mk,
        commutatorSubgroupElement_swap_eq_inv, ofMul_inv]

/-- `abelianizationCommutatorPairing G` factors through `abelianizationToQuotientCenter G` and
`centerCommutatorPairing G`. -/
theorem abelianizationCommutatorPairing_eq_centerCommutatorPairing
    (u v : Additive (_root_.Group.Abelianization G)) :
    abelianizationCommutatorPairing G u v =
      centerCommutatorPairing G
        (MonoidHom.toAdditive (abelianizationToQuotientCenter G) u)
        (MonoidHom.toAdditive (abelianizationToQuotientCenter G) v) := by rfl

/-- `abelianizationCommutatorPairing G` is alternating: $B_{\mathrm{ab}}(u, u) = 0$. -/
@[simp]
theorem abelianizationCommutatorPairing_self (u : Additive (_root_.Group.Abelianization G)) :
    abelianizationCommutatorPairing G u u = 0 := by
  rw [abelianizationCommutatorPairing_eq_centerCommutatorPairing, centerCommutatorPairing_self]

/-- `abelianizationCommutatorPairing G` is skew-symmetric:
$B_{\mathrm{ab}}(v, u) = - B_{\mathrm{ab}}(u, v)$. -/
theorem abelianizationCommutatorPairing_swap (u v : Additive (_root_.Group.Abelianization G)) :
    abelianizationCommutatorPairing G v u = - abelianizationCommutatorPairing G u v := by
  rw [abelianizationCommutatorPairing_eq_centerCommutatorPairing,
    abelianizationCommutatorPairing_eq_centerCommutatorPairing, centerCommutatorPairing_swap]

end PairingLaws

/-- Functoriality of `abelianizationCommutatorPairing` under any group homomorphism $f : G \to H$
between two-step nilpotent groups. -/
theorem map_abelianizationCommutatorPairing {G H : Type*} [Group G] [Group H]
    [Group.IsTwoStepNilpotent G] [Group.IsTwoStepNilpotent H] (f : G →* H)
    (u v : Additive (_root_.Group.Abelianization G)) :
    abelianizationCommutatorPairing H
      (MonoidHom.toAdditive (_root_.Group.Abelianization.map f) u)
      (MonoidHom.toAdditive (_root_.Group.Abelianization.map f) v) =
      MonoidHom.toAdditive (commutatorSubgroupMap f)
        (abelianizationCommutatorPairing G u v) := by
  obtain ⟨q₁, rfl⟩ := Additive.ofMul.surjective u
  obtain ⟨q₂, rfl⟩ := Additive.ofMul.surjective v
  obtain ⟨x, rfl⟩ := abelianization_of_surjective q₁
  obtain ⟨y, rfl⟩ := abelianization_of_surjective q₂
  rw [MonoidHom.toAdditive_apply_apply, MonoidHom.toAdditive_apply_apply,
    toMul_ofMul, toMul_ofMul, _root_.Group.Abelianization.map_of,
    _root_.Group.Abelianization.map_of,
    abelianizationCommutatorPairing_of, abelianizationCommutatorPairing_of,
    MonoidHom.toAdditive_apply_apply, toMul_ofMul,
    commutatorSubgroupMap_commutatorSubgroupElement]

/-- Functoriality of `centerCommutatorPairing` under a group homomorphism $f : G \to H$ between
two-step nilpotent groups satisfying $f(Z(G)) \le Z(H)$. -/
theorem map_centerCommutatorPairing {G H : Type*} [Group G] [Group H]
    [Group.IsTwoStepNilpotent G] [Group.IsTwoStepNilpotent H] (f : G →* H)
    (hf : Subgroup.center G ≤ (Subgroup.center H).comap f)
    (u v : Additive (G ⧸ Subgroup.center G)) :
    centerCommutatorPairing H
      (MonoidHom.toAdditive (QuotientGroup.map (Subgroup.center G) (Subgroup.center H) f hf) u)
      (MonoidHom.toAdditive (QuotientGroup.map (Subgroup.center G) (Subgroup.center H) f hf) v) =
      MonoidHom.toAdditive (commutatorSubgroupMap f)
        (centerCommutatorPairing G u v) := by
  obtain ⟨q₁, rfl⟩ := Additive.ofMul.surjective u
  obtain ⟨q₂, rfl⟩ := Additive.ofMul.surjective v
  induction q₁ using QuotientGroup.induction_on with
  | H x =>
    induction q₂ using QuotientGroup.induction_on with
    | H y =>
      rw [MonoidHom.toAdditive_apply_apply, MonoidHom.toAdditive_apply_apply,
        toMul_ofMul, toMul_ofMul, QuotientGroup.map_mk, QuotientGroup.map_mk,
        centerCommutatorPairing_mk, centerCommutatorPairing_mk,
        MonoidHom.toAdditive_apply_apply, toMul_ofMul,
        commutatorSubgroupMap_commutatorSubgroupElement]

/-- Functoriality of `centerCommutatorPairing` under any surjective group homomorphism
$f : G \twoheadrightarrow H$ between two-step nilpotent groups. -/
theorem map_centerCommutatorPairing_of_surjective {G H : Type*} [Group G] [Group H]
    [Group.IsTwoStepNilpotent G] [Group.IsTwoStepNilpotent H] (f : G →* H)
    (hf : Function.Surjective f) (u v : Additive (G ⧸ Subgroup.center G)) :
    centerCommutatorPairing H
      (MonoidHom.toAdditive (QuotientGroup.map (Subgroup.center G) (Subgroup.center H) f
        (Subgroup.map_le_iff_le_comap.mp (Subgroup.map_center_le_center hf))) u)
      (MonoidHom.toAdditive (QuotientGroup.map (Subgroup.center G) (Subgroup.center H) f
        (Subgroup.map_le_iff_le_comap.mp (Subgroup.map_center_le_center hf))) v) =
      MonoidHom.toAdditive (commutatorSubgroupMap f)
        (centerCommutatorPairing G u v) :=
  map_centerCommutatorPairing f
    (Subgroup.map_le_iff_le_comap.mp (Subgroup.map_center_le_center hf)) u v

end CommutatorPairings

/-! ### 2. Non-Degeneracy on $G / Z(G)$ and Exact Radical on $G^{\mathrm{ab}}$ -/

section RadicalAndNonDegeneracy

section PointwiseRadicals

variable {G : Type*} [Group G] [Group.IsTwoStepNilpotent G]

/-- Left non-degeneracy of `centerCommutatorPairing`: $B_{\mathrm{cent}}(u, v) = 0$ for all
$v \in G / Z(G)$ if and only if $u = 0$. -/
theorem forall_centerCommutatorPairing_eq_zero_iff (u : Additive (G ⧸ Subgroup.center G)) :
    (∀ v, centerCommutatorPairing G u v = 0) ↔ u = 0 := by
  refine ⟨fun hu ↦ ?_, fun hu v ↦ by simp [hu]⟩
  obtain ⟨q, rfl⟩ := Additive.ofMul.surjective u
  induction q using QuotientGroup.induction_on with
  | H x =>
    have hcenter : x ∈ Subgroup.center G := by
      rw [Subgroup.mem_center_iff]
      intro y
      have hy := hu (Additive.ofMul (y : G ⧸ Subgroup.center G))
      rw [centerCommutatorPairing_mk] at hy
      have hcomm : ⁅x, y⁆ = 1 := congrArg Subtype.val (Additive.ofMul.injective hy)
      exact (commutatorElement_eq_one_iff_mul_comm.mp hcomm).symm
    exact congrArg Additive.ofMul ((QuotientGroup.eq_one_iff x).mpr hcenter)

/-- Right non-degeneracy of `centerCommutatorPairing`: $B_{\mathrm{cent}}(u, v) = 0$ for all
$u \in G / Z(G)$ if and only if $v = 0$. -/
theorem forall_centerCommutatorPairing_left_eq_zero_iff (v : Additive (G ⧸ Subgroup.center G)) :
    (∀ u, centerCommutatorPairing G u v = 0) ↔ v = 0 := by
  rw [← forall_centerCommutatorPairing_eq_zero_iff (G := G) v]
  refine forall_congr' fun u ↦ ?_
  rw [centerCommutatorPairing_swap v u, neg_eq_zero]

/-- An abelianization class $\pi_{\mathrm{ab}}(x)$ lies in the left radical of
`abelianizationCommutatorPairing G` if and only if $x \in Z(G)$. -/
theorem forall_abelianizationCommutatorPairing_of_eq_zero_iff (x : G) :
    (∀ v, abelianizationCommutatorPairing G
      (Additive.ofMul (_root_.Group.Abelianization.of x)) v = 0) ↔
      x ∈ Subgroup.center G := by
  refine ⟨fun hv ↦ ?_, fun hx v ↦ ?_⟩
  · rw [Subgroup.mem_center_iff]
    intro y
    have hy := hv (Additive.ofMul (_root_.Group.Abelianization.of y))
    rw [abelianizationCommutatorPairing_of] at hy
    have hcomm : ⁅x, y⁆ = 1 := congrArg Subtype.val (Additive.ofMul.injective hy)
    exact (commutatorElement_eq_one_iff_mul_comm.mp hcomm).symm
  · obtain ⟨q, rfl⟩ := Additive.ofMul.surjective v
    obtain ⟨y, rfl⟩ := abelianization_of_surjective q
    rw [abelianizationCommutatorPairing_of]
    have hcomm : ⁅x, y⁆ = 1 :=
      commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hx y).symm
    exact congrArg Additive.ofMul (Subtype.ext hcomm)

/-- An abelianization class $\pi_{\mathrm{ab}}(x)$ lies in the right radical of
`abelianizationCommutatorPairing G` if and only if $x \in Z(G)$. -/
theorem forall_abelianizationCommutatorPairing_of_right_eq_zero_iff (x : G) :
    (∀ u, abelianizationCommutatorPairing G u
      (Additive.ofMul (_root_.Group.Abelianization.of x)) = 0) ↔
      x ∈ Subgroup.center G := by
  rw [← forall_abelianizationCommutatorPairing_of_eq_zero_iff (G := G) x]
  refine forall_congr' fun u ↦ ?_
  rw [abelianizationCommutatorPairing_swap _ u, neg_eq_zero]

end PointwiseRadicals

/-- Left adjoint injectivity: $u \mapsto B_{\mathrm{cent}}(u, -)$ embeds $G / Z(G)$ into
$\mathrm{Hom}_{\mathbb{Z}}(G / Z(G), [G, G])$. -/
theorem centerCommutatorPairing_injective (G : Type*) [Group G] [Group.IsTwoStepNilpotent G] :
    Function.Injective (centerCommutatorPairing G) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  exact (forall_centerCommutatorPairing_eq_zero_iff u).mp fun v ↦ DFunLike.congr_fun hu v

/-- Right adjoint injectivity: $v \mapsto B_{\mathrm{cent}}(-, v)$ embeds $G / Z(G)$ into
$\mathrm{Hom}_{\mathbb{Z}}(G / Z(G), [G, G])$. -/
theorem centerCommutatorPairing_flip_injective (G : Type*) [Group G]
    [Group.IsTwoStepNilpotent G] :
    Function.Injective (centerCommutatorPairing G).flip := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  exact (forall_centerCommutatorPairing_left_eq_zero_iff v).mp fun u ↦ DFunLike.congr_fun hv u

/-- Multiplicative radical characterization: the kernel of
$q : G^{\mathrm{ab}} \twoheadrightarrow G / Z(G)$ equals the image of $Z(G)$ in
$G^{\mathrm{ab}}$. -/
theorem ker_abelianizationToQuotientCenter (G : Type*) [Group G] [Group.IsTwoStepNilpotent G] :
    (abelianizationToQuotientCenter G).ker =
      (Subgroup.center G).map _root_.Group.Abelianization.of := by
  ext u
  obtain ⟨x, rfl⟩ := abelianization_of_surjective u
  rw [MonoidHom.mem_ker, abelianizationToQuotientCenter_of,
    QuotientGroup.eq_one_iff, Subgroup.mem_map]
  refine ⟨fun hx ↦ ⟨x, hx, rfl⟩, ?_⟩
  rintro ⟨z, hz, hzx⟩
  have hxinv : z⁻¹ * x ∈ commutator G := by
    rw [← _root_.Group.Abelianization.ker_of, MonoidHom.mem_ker, map_mul, map_inv, hzx,
      inv_mul_cancel]
  have hmem : z * (z⁻¹ * x) ∈ Subgroup.center G :=
    (Subgroup.center G).mul_mem hz (Group.IsTwoStepNilpotent.commutator_le_center hxinv)
  simpa using hmem

/-- The left radical `(abelianizationCommutatorPairing G).ker` equals the kernel of the additive
projection $G^{\mathrm{ab}} \twoheadrightarrow G / Z(G)$. -/
theorem ker_abelianizationCommutatorPairing_eq_ker_toQuotientCenter (G : Type*) [Group G]
    [Group.IsTwoStepNilpotent G] :
    (abelianizationCommutatorPairing G).ker =
      (MonoidHom.toAdditive (abelianizationToQuotientCenter G)).ker := by
  ext u
  obtain ⟨q, rfl⟩ := Additive.ofMul.surjective u
  obtain ⟨x, rfl⟩ := abelianization_of_surjective q
  rw [AddMonoidHom.mem_ker, DFunLike.ext_iff]
  simp only [AddMonoidHom.zero_apply, AddMonoidHom.mem_ker, MonoidHom.toAdditive_apply_apply,
    toMul_ofMul]
  rw [forall_abelianizationCommutatorPairing_of_eq_zero_iff, abelianizationToQuotientCenter_of]
  exact ⟨fun hx ↦ congrArg Additive.ofMul ((QuotientGroup.eq_one_iff x).mpr hx),
    fun hx ↦ (QuotientGroup.eq_one_iff x).mp (Additive.ofMul.injective hx)⟩

/-- Exact left radical of `abelianizationCommutatorPairing`: its kernel is the image of $Z(G)$ in
`Additive (_root_.Group.Abelianization G)`. -/
theorem ker_abelianizationCommutatorPairing (G : Type*) [Group G] [Group.IsTwoStepNilpotent G] :
    (abelianizationCommutatorPairing G).ker =
      AddSubgroup.map (MonoidHom.toAdditive _root_.Group.Abelianization.of)
        (Subgroup.center G).toAddSubgroup := by
  ext u
  obtain ⟨q, rfl⟩ := Additive.ofMul.surjective u
  obtain ⟨x, rfl⟩ := abelianization_of_surjective q
  rw [AddMonoidHom.mem_ker, DFunLike.ext_iff]
  simp only [AddMonoidHom.zero_apply]
  rw [forall_abelianizationCommutatorPairing_of_eq_zero_iff, AddSubgroup.mem_map]
  refine ⟨fun hx ↦ ⟨Additive.ofMul x, hx, rfl⟩, ?_⟩
  rintro ⟨w, hw, hwx⟩
  obtain ⟨z, rfl⟩ := Additive.ofMul.surjective w
  have hzx : _root_.Group.Abelianization.of z = _root_.Group.Abelianization.of x :=
    Additive.ofMul.injective hwx
  have hxinv : z⁻¹ * x ∈ commutator G := by
    rw [← _root_.Group.Abelianization.ker_of, MonoidHom.mem_ker, map_mul, map_inv, hzx,
      inv_mul_cancel]
  have hmem : z * (z⁻¹ * x) ∈ Subgroup.center G :=
    (Subgroup.center G).mul_mem hw (Group.IsTwoStepNilpotent.commutator_le_center hxinv)
  simpa using hmem

/-- Exact right radical of `abelianizationCommutatorPairing`: the kernel of its flip equals its
left radical, namely the image of $Z(G)$ in `Additive (_root_.Group.Abelianization G)`. -/
theorem ker_abelianizationCommutatorPairing_flip (G : Type*) [Group G]
    [Group.IsTwoStepNilpotent G] :
    (abelianizationCommutatorPairing G).flip.ker = (abelianizationCommutatorPairing G).ker := by
  ext u
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, DFunLike.ext_iff, DFunLike.ext_iff]
  refine forall_congr' fun v ↦ ?_
  simp only [AddMonoidHom.flip_apply, AddMonoidHom.zero_apply,
    abelianizationCommutatorPairing_swap u v, neg_eq_zero]

private def quotientCenterToQuotientKerHom (G : Type*) [Group G] [Group.IsTwoStepNilpotent G] :
    G ⧸ Subgroup.center G →*
      Multiplicative
        (Additive (_root_.Group.Abelianization G) ⧸ (abelianizationCommutatorPairing G).ker) :=
  QuotientGroup.lift (Subgroup.center G)
    { toFun := fun g ↦ Multiplicative.ofAdd
        (QuotientAddGroup.mk' (abelianizationCommutatorPairing G).ker
          (Additive.ofMul (_root_.Group.Abelianization.of g)))
      map_one' := by
        change Multiplicative.ofAdd
          (QuotientAddGroup.mk' (abelianizationCommutatorPairing G).ker
            (Additive.ofMul (_root_.Group.Abelianization.of (1 : G)))) = 1
        simp
      map_mul' := fun x y ↦ by
        change Multiplicative.ofAdd
          (QuotientAddGroup.mk' (abelianizationCommutatorPairing G).ker
            (Additive.ofMul (_root_.Group.Abelianization.of (x * y)))) =
          Multiplicative.ofAdd
            (QuotientAddGroup.mk' (abelianizationCommutatorPairing G).ker
              (Additive.ofMul (_root_.Group.Abelianization.of x))) *
          Multiplicative.ofAdd
            (QuotientAddGroup.mk' (abelianizationCommutatorPairing G).ker
              (Additive.ofMul (_root_.Group.Abelianization.of y)))
        rw [map_mul, ofMul_mul, map_add, ofAdd_add] }
    (fun z hz ↦ by
      rw [MonoidHom.mem_ker]
      change Multiplicative.ofAdd
        (QuotientAddGroup.mk' (abelianizationCommutatorPairing G).ker
          (Additive.ofMul (_root_.Group.Abelianization.of z))) = 1
      have hmem : Additive.ofMul (_root_.Group.Abelianization.of z) ∈
          (abelianizationCommutatorPairing G).ker := by
        rw [ker_abelianizationCommutatorPairing]
        exact ⟨Additive.ofMul z, hz, rfl⟩
      have hzero : QuotientAddGroup.mk' (abelianizationCommutatorPairing G).ker
          (Additive.ofMul (_root_.Group.Abelianization.of z)) = 0 := by
        rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
        exact hmem
      rw [hzero]
      rfl)

/-- Quotienting `Additive (_root_.Group.Abelianization G)` by
`(abelianizationCommutatorPairing G).ker` is canonically and constructively isomorphic to
`Additive (G ⧸ Subgroup.center G)`. -/
def quotientKerAbelianizationCommutatorPairingAddEquiv (G : Type*) [Group G]
    [Group.IsTwoStepNilpotent G] :
    Additive (_root_.Group.Abelianization G) ⧸ (abelianizationCommutatorPairing G).ker ≃+
      Additive (G ⧸ Subgroup.center G) where
  __ := QuotientAddGroup.lift (abelianizationCommutatorPairing G).ker
    (MonoidHom.toAdditive (abelianizationToQuotientCenter G))
    (ker_abelianizationCommutatorPairing_eq_ker_toQuotientCenter G).le
  invFun w := Multiplicative.toAdd (quotientCenterToQuotientKerHom G (Additive.toMul w))
  left_inv q := by
    induction q using QuotientAddGroup.induction_on with
    | H u =>
      obtain ⟨a, rfl⟩ := Additive.ofMul.surjective u
      obtain ⟨x, rfl⟩ := abelianization_of_surjective a
      rfl
  right_inv w := by
    obtain ⟨q, rfl⟩ := Additive.ofMul.surjective w
    induction q using QuotientGroup.induction_on with
    | H x => rfl

/-- Evaluating `quotientKerAbelianizationCommutatorPairingAddEquiv G` on a coset representative
applies `abelianizationToQuotientCenter G` additively. -/
@[simp, grind =]
theorem quotientKerAbelianizationCommutatorPairingAddEquiv_mk {G : Type*} [Group G]
    [Group.IsTwoStepNilpotent G] (u : Additive (_root_.Group.Abelianization G)) :
    quotientKerAbelianizationCommutatorPairingAddEquiv G
      (u : Additive (_root_.Group.Abelianization G) ⧸
        (abelianizationCommutatorPairing G).ker) =
      MonoidHom.toAdditive (abelianizationToQuotientCenter G) u := by rfl

/-- Evaluating the inverse of `quotientKerAbelianizationCommutatorPairingAddEquiv G` on a central
coset lifts through `_root_.Group.Abelianization.of`. -/
@[simp, grind =]
theorem quotientKerAbelianizationCommutatorPairingAddEquiv_symm_mk {G : Type*} [Group G]
    [Group.IsTwoStepNilpotent G] (x : G) :
    (quotientKerAbelianizationCommutatorPairingAddEquiv G).symm
      (Additive.ofMul (x : G ⧸ Subgroup.center G)) =
      ((Additive.ofMul (_root_.Group.Abelianization.of x) :
          Additive (_root_.Group.Abelianization G)) :
        Additive (_root_.Group.Abelianization G) ⧸
          (abelianizationCommutatorPairing G).ker) := by rfl

end RadicalAndNonDegeneracy

/-! ### 3. Nontrivial Abelian and Non-Abelian Pairing Witnesses -/

section PairingWitnesses

/-- On any commutative group $G$, `abelianizationCommutatorPairing G` is identically zero. -/
@[simp]
theorem abelianizationCommutatorPairing_eq_zero_of_isMulCommutative (G : Type*) [Group G]
    [IsMulCommutative G] :
    abelianizationCommutatorPairing G = 0 := by
  refine AddMonoidHom.ext fun u ↦ AddMonoidHom.ext fun v ↦ ?_
  obtain ⟨q₁, rfl⟩ := Additive.ofMul.surjective u
  obtain ⟨q₂, rfl⟩ := Additive.ofMul.surjective v
  obtain ⟨x, rfl⟩ := abelianization_of_surjective q₁
  obtain ⟨y, rfl⟩ := abelianization_of_surjective q₂
  rw [abelianizationCommutatorPairing_of, AddMonoidHom.zero_apply, AddMonoidHom.zero_apply]
  have hcomm : ⁅x, y⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm' x y)
  exact congrArg Additive.ofMul (Subtype.ext hcomm)

/-- Nontrivial abelian witness: on `Multiplicative ℤ`, the commutator pairing vanishes
identically. -/
theorem abelianizationCommutatorPairing_mul_int_eq_zero :
    Nontrivial (Multiplicative ℤ) ∧
      abelianizationCommutatorPairing (Multiplicative ℤ) = 0 :=
  ⟨inferInstance, abelianizationCommutatorPairing_eq_zero_of_isMulCommutative (Multiplicative ℤ)⟩

/-- Nontrivial non-abelian witness: on `TauCeti.HeisenbergGroup ℤ`, the commutator pairing is
nonzero. -/
theorem abelianizationCommutatorPairing_heisenberg_int_ne_zero :
    Nontrivial (TauCeti.HeisenbergGroup ℤ) ∧
      abelianizationCommutatorPairing (TauCeti.HeisenbergGroup ℤ) ≠ 0 := by
  refine ⟨⟨⟨1, 0, 0⟩, 1, fun h ↦ one_ne_zero (congrArg TauCeti.HeisenbergGroup.x h)⟩, fun h ↦ ?_⟩
  have hval := DFunLike.congr_fun
    (DFunLike.congr_fun h
      (Additive.ofMul (_root_.Group.Abelianization.of (⟨1, 0, 0⟩ : TauCeti.HeisenbergGroup ℤ))))
    (Additive.ofMul (_root_.Group.Abelianization.of (⟨0, 1, 0⟩ : TauCeti.HeisenbergGroup ℤ)))
  rw [abelianizationCommutatorPairing_of, AddMonoidHom.zero_apply, AddMonoidHom.zero_apply] at hval
  have hz := congrArg (fun g : TauCeti.HeisenbergGroup ℤ ↦ g.z)
    (congrArg Subtype.val (Additive.ofMul.injective hval))
  simp [TauCeti.HeisenbergGroup.commutatorElement_eq] at hz

end PairingWitnesses

end Group.IsTwoStepNilpotent

end PaperLib
