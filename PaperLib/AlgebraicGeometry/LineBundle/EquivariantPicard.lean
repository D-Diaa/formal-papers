module

public import PaperLib.AlgebraicGeometry.Scheme.GroupAction.InvariantOpen
public import PaperLib.AlgebraicGeometry.LineBundle.Linearization
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality

import PaperLib.AlgebraicGeometry.Picard.Affine
import TauCeti.AlgebraicGeometry.LineBundle.Endomorphisms

/-!
# The Equivariant Picard Group, Cocycle Twists, and the $H^1$ Exact Sequence

Let $X$ be a scheme equipped with a left group action $\sigma \colon G \to \mathrm{Aut}(X)$ by
scheme automorphisms. Isomorphism classes of $G$-linearized invertible sheaves on $(X, \sigma)$
form a commutative group $\mathrm{Pic}^G(X)$ under tensor product and dualization, contravariantly
functorial along $G$-equivariant scheme morphisms.

While forgetting the $G$-linearization defines a group homomorphism
$\mathrm{forget}_G \colon \mathrm{Pic}^G(X) \to \mathrm{Pic}(X)$ landing inside the $G$-invariant
Picard subgroup $\mathrm{Pic}(X)^G$ (with $g \cdot [\mathcal{L}] = [\sigma(g^{-1})^* \mathcal{L}]$),
the kernel of $\mathrm{forget}_G$ consists of nontrivial $G$-linearizations on the structure sheaf
$\mathcal{O}_X$. Scaling the canonical $G$-linearization on $\mathcal{O}_X$ by multiplicative
$1$-cocycles $c \in Z^1\bigl(G, \Gamma(X, \mathcal{O}_X)^\times\bigr)$ yields an injective
connecting homomorphism $\delta_G \colon H^1\bigl(G, \Gamma(X, \mathcal{O}_X)^\times\bigr)
\hookrightarrow \mathrm{Pic}^G(X)$ fitting into the exact sequence
\[
  1 \;\longrightarrow\; H^1\bigl(G, \Gamma(X, \mathcal{O}_X)^\times\bigr)
  \;\xrightarrow{\;\delta_G\;}\; \mathrm{Pic}^G(X)
  \;\xrightarrow{\;\mathrm{forget}_G\;}\; \mathrm{Pic}(X)^G.
\]
As a domain-authentic non-vacuity witness, under the reflection action $X \mapsto -X$ of
$\mathbb{Z}/2\mathbb{Z}$ on $\mathrm{Spec}\,\mathbb{Q}[X]$, the sign character twist gives a
nontrivial class in $\mathrm{Pic}^{\mathbb{Z}/2\mathbb{Z}}(\mathrm{Spec}\,\mathbb{Q}[X])$ even
though $\mathrm{Pic}(\mathrm{Spec}\,\mathbb{Q}[X])$ is trivial.

## Main declarations

* `groupCohomology.MulOneCocycle`, `groupCohomology.mulOneCoboundarySubgroup`,
  `groupCohomology.MulH1`, `groupCohomology.mulH1AddEquivH1`: universe-polymorphic multiplicative
  $1$-cocycles, $1$-coboundaries, and $H^1(G, M)$, bridged to Mathlib's `groupCohomology.H1`.
* `AlgebraicGeometry.Scheme.globalUnitsMulDistribMulAction`,
  `AlgebraicGeometry.Scheme.sectionsUnitsMulDistribMulAction`: multiplicative $G$-actions on global
  and $G$-invariant local regular units via $g \cdot u = (\sigma(g^{-1}))^\sharp(u)$.
* `TauCeti.AlgebraicGeometry.EquivariantPicard`,
  `TauCeti.AlgebraicGeometry.EquivariantPicard.instCommGroup`,
  `TauCeti.AlgebraicGeometry.EquivariantPicard.pullbackHom`: the commutative equivariant Picard
  group $\mathrm{Pic}^G(X)$ and contravariant equivariant pullback homomorphism.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.Linearization.ofCocycle`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.Linearization.toCocycle`,
  `TauCeti.AlgebraicGeometry.LinearizedInvertibleSheaf.ofCocycle`,
  `TauCeti.AlgebraicGeometry.LinearizedInvertibleSheaf.ofCharacter`,
  `TauCeti.AlgebraicGeometry.LinearizedInvertibleSheaf.ofCharacterOfIsTrivial`,
  `TauCeti.AlgebraicGeometry.LinearizedInvertibleSheaf.nonempty_iso_ofCocycle_iff`: $1$-cocycle and
  character twists $\mathcal{O}_X(c)$ of $\mathcal{O}_X$ and coboundary classification of their
  equivariant isomorphisms.
* `TauCeti.AlgebraicGeometry.LineBundleClass.mulDistribMulAction`,
  `TauCeti.AlgebraicGeometry.EquivariantPicard.forgetHom`,
  `TauCeti.AlgebraicGeometry.EquivariantPicard.forgetHom_mem_fixedPoints`,
  `TauCeti.AlgebraicGeometry.EquivariantPicard.fixedPicardSubgroup`,
  `TauCeti.AlgebraicGeometry.EquivariantPicard.forgetToFixedHom`,
  `TauCeti.AlgebraicGeometry.EquivariantPicard.cocycleH1Hom`,
  `TauCeti.AlgebraicGeometry.EquivariantPicard.cocycleH1Hom_injective`,
  `TauCeti.AlgebraicGeometry.EquivariantPicard.range_cocycleH1Hom_eq_ker_forgetHom`,
  `TauCeti.AlgebraicGeometry.EquivariantPicard.mulExact_cocycleH1Hom_forgetHom`,
  `TauCeti.AlgebraicGeometry.EquivariantPicard.mulExact_cocycleH1Hom_forgetToFixedHom`,
  `TauCeti.AlgebraicGeometry.EquivariantPicard.nontrivial_reflectionRat`: the exact sequence of the
  equivariant Picard group and reflection witnesses on $\mathrm{Spec}\,\mathbb{Q}[X]$.
-/

public section

open CategoryTheory MonoidalCategory Functor.OplaxMonoidal Opposite TopologicalSpace
open AlgebraicGeometry TauCeti.AlgebraicGeometry

/-! ### Multiplicative $1$-Cocycles, $1$-Coboundaries, and $H^1(G, M)$ -/

namespace groupCohomology

section MulOneCocycle

universe v u
variable (G : Type v) (M : Type u) [Group G] [CommGroup M] [MulDistribMulAction G M]

/-- Bundled multiplicative $1$-cocycles $Z^1(G, M)$ for a group $G$ acting by multiplicative
automorphisms on a commutative group $M$, satisfying $c(g h) = c(g) \cdot (g \cdot c(h))$. -/
@[ext] structure MulOneCocycle where
  /-- Underlying map $G \to M$. -/
  toFun : G → M
  /-- Inhomogeneous multiplicative $1$-cocycle identity $c(g h) = g \cdot c(h) * c(g)$. -/
  map_mul_cocycle' : IsMulCocycle₁ toFun

variable {G M}

/-- `FunLike` coercion from `MulOneCocycle G M` to functions `G → M`. -/
instance instFunLikeMulOneCocycle : FunLike (MulOneCocycle G M) G M :=
  ⟨MulOneCocycle.toFun, fun f g h ↦ by cases f; cases g; congr⟩

/-- Coercion of `⟨f, hf⟩ : MulOneCocycle G M` to a function `G → M`. -/
@[simp, grind =] theorem MulOneCocycle.coe_mk (f : G → M) (hf : IsMulCocycle₁ f) :
    ((⟨f, hf⟩ : MulOneCocycle G M) : G → M) = f := rfl

/-- Every `c : MulOneCocycle G M` satisfies `IsMulCocycle₁ c`. -/
theorem MulOneCocycle.isMulCocycle₁ (c : MulOneCocycle G M) : IsMulCocycle₁ (c : G → M) :=
  c.map_mul_cocycle'

/-- Multiplicative $1$-cocycle law $c(g h) = c(g) \cdot (g \cdot c(h))$. -/
theorem MulOneCocycle.map_mul (c : MulOneCocycle G M) (g h : G) :
    c (g * h) = c g * g • c h := by rw [c.isMulCocycle₁ g h, mul_comm]

/-- Every multiplicative $1$-cocycle maps `1` to `1`. -/
@[simp, grind =] theorem MulOneCocycle.map_one (c : MulOneCocycle G M) : c 1 = 1 :=
  map_one_of_isMulCocycle₁ c.isMulCocycle₁

/-- Inverse identity $g \cdot c(g^{-1}) = c(g)^{-1}$ for a multiplicative $1$-cocycle. -/
theorem MulOneCocycle.smul_map_inv (c : MulOneCocycle G M) (g : G) :
    g • c g⁻¹ = (c g)⁻¹ := map_inv_of_isMulCocycle₁ c.isMulCocycle₁ g

/-- Pointwise commutative group structure on $Z^1(G, M)$. -/
instance instCommGroupMulOneCocycle : CommGroup (MulOneCocycle G M) where
  mul c₁ c₂ := ⟨fun g ↦ c₁ g * c₂ g, fun g h ↦ by
    simp only [c₁.isMulCocycle₁ g h, c₂.isMulCocycle₁ g h, smul_mul']; ac_rfl⟩
  one := ⟨fun _ ↦ 1, fun _ _ ↦ by simp⟩
  inv c := ⟨fun g ↦ (c g)⁻¹, fun g h ↦ by
    simp only [c.isMulCocycle₁ g h, smul_inv', mul_inv_rev, mul_comm]⟩
  div c₁ c₂ := ⟨fun g ↦ c₁ g / c₂ g, fun g h ↦ by
    simp only [c₁.isMulCocycle₁ g h, c₂.isMulCocycle₁ g h, smul_div', div_mul_div_comm]⟩
  mul_assoc _ _ _ := DFunLike.ext _ _ fun _ ↦ mul_assoc _ _ _
  one_mul _ := DFunLike.ext _ _ fun _ ↦ one_mul _
  mul_one _ := DFunLike.ext _ _ fun _ ↦ mul_one _
  inv_mul_cancel _ := DFunLike.ext _ _ fun _ ↦ inv_mul_cancel _
  div_eq_mul_inv _ _ := DFunLike.ext _ _ fun _ ↦ div_eq_mul_inv _ _
  mul_comm _ _ := DFunLike.ext _ _ fun _ ↦ mul_comm _ _

/-- Evaluation of the trivial $1$-cocycle `1 : MulOneCocycle G M` at `g`. -/
@[simp, grind =] theorem MulOneCocycle.one_apply (g : G) : (1 : MulOneCocycle G M) g = 1 := rfl

/-- Evaluation of the pointwise product `c₁ * c₂` of $1$-cocycles at `g`. -/
@[simp, grind =] theorem MulOneCocycle.mul_apply (c₁ c₂ : MulOneCocycle G M) (g : G) :
    (c₁ * c₂) g = c₁ g * c₂ g := rfl

/-- Evaluation of the pointwise inverse `c⁻¹` of a $1$-cocycle at `g`. -/
@[simp, grind =] theorem MulOneCocycle.inv_apply (c : MulOneCocycle G M) (g : G) :
    c⁻¹ g = (c g)⁻¹ := rfl

/-- Evaluation of the pointwise quotient `c₁ / c₂` of $1$-cocycles at `g`. -/
@[simp, grind =] theorem MulOneCocycle.div_apply (c₁ c₂ : MulOneCocycle G M) (g : G) :
    (c₁ / c₂) g = c₁ g / c₂ g := rfl

/-- A group homomorphism $\chi \colon G \to M$ with $G$-invariant values defines a $1$-cocycle. -/
def MulOneCocycle.ofMonoidHom (χ : G →* M) (hχ : ∀ g h : G, g • χ h = χ h) :
    MulOneCocycle G M := ⟨χ, fun g h ↦ by rw [_root_.map_mul, hχ g h, mul_comm]⟩

/-- Underlying function of `MulOneCocycle.ofMonoidHom χ hχ`. -/
theorem MulOneCocycle.ofMonoidHom_def (χ : G →* M) (hχ : ∀ g h : G, g • χ h = χ h) :
    (MulOneCocycle.ofMonoidHom χ hχ : G → M) = χ := by rfl

/-- Evaluation of `MulOneCocycle.ofMonoidHom χ hχ` at `g`. -/
@[simp, grind =]
theorem MulOneCocycle.ofMonoidHom_apply (χ : G →* M) (hχ : ∀ g h : G, g • χ h = χ h) (g : G) :
    MulOneCocycle.ofMonoidHom χ hχ g = χ g := by rfl

variable (G M) in
/-- Principal $1$-coboundary homomorphism $M \to Z^1(G, M)$ sending $m$ to
$g \mapsto (g \cdot m)/m$. -/
def mulOneCoboundaryHom : M →* MulOneCocycle G M where
  toFun m := ⟨fun g ↦ g • m / m, fun g h ↦ by
    dsimp only; rw [mul_smul, smul_div', div_mul_div_cancel]⟩
  map_one' := DFunLike.ext _ _ fun _ ↦ by simp
  map_mul' m₁ m₂ := DFunLike.ext _ _ fun g ↦ by
    change (g • (m₁ * m₂)) / (m₁ * m₂) = (g • m₁ / m₁) * (g • m₂ / m₂)
    rw [smul_mul', mul_div_mul_comm]

/-- Underlying function of the principal $1$-coboundary `mulOneCoboundaryHom G M m`. -/
theorem mulOneCoboundaryHom_def (m : M) :
    (mulOneCoboundaryHom G M m : G → M) = fun g ↦ g • m / m := by rfl

/-- Evaluation of the principal $1$-coboundary `mulOneCoboundaryHom G M m` at `g`. -/
@[simp, grind =] theorem mulOneCoboundaryHom_apply (m : M) (g : G) :
    mulOneCoboundaryHom G M m g = g • m / m := by rfl

variable (G M) in
/-- Subgroup $B^1(G, M) \le Z^1(G, M)$ of multiplicative $1$-coboundaries. -/
def mulOneCoboundarySubgroup : Subgroup (MulOneCocycle G M) := (mulOneCoboundaryHom G M).range

/-- Definitional formula for `mulOneCoboundarySubgroup G M` as the range of
`mulOneCoboundaryHom G M`. -/
theorem mulOneCoboundarySubgroup_def :
    mulOneCoboundarySubgroup G M = (mulOneCoboundaryHom G M).range := by rfl

/-- A $1$-cocycle belongs to `mulOneCoboundarySubgroup G M` iff its underlying map is a
multiplicative $1$-coboundary `IsMulCoboundary₁`. -/
@[simp, grind =] theorem mem_mulOneCoboundarySubgroup_iff {c : MulOneCocycle G M} :
    c ∈ mulOneCoboundarySubgroup G M ↔ IsMulCoboundary₁ (c : G → M) := by
  rw [mulOneCoboundarySubgroup_def]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, fun g ↦ by rw [← hm, mulOneCoboundaryHom_apply]⟩,
    fun ⟨m, hm⟩ ↦ ⟨m, DFunLike.ext _ _ fun g ↦ (mulOneCoboundaryHom_apply m g).trans (hm g)⟩⟩

variable (G M) in
/-- Universe-polymorphic multiplicative first group cohomology
$H^1(G, M) = Z^1(G, M) / B^1(G, M)$. -/
abbrev MulH1 : Type (max u v) := MulOneCocycle G M ⧸ mulOneCoboundarySubgroup G M

variable (G M) in
/-- Quotient homomorphism $Z^1(G, M) \to H^1(G, M)$. -/
def MulH1.mk : MulOneCocycle G M →* MulH1 G M :=
  QuotientGroup.mk' (mulOneCoboundarySubgroup G M)

/-- Definitional formula for `MulH1.mk G M` as `QuotientGroup.mk'`. -/
theorem MulH1.mk_def : MulH1.mk G M = QuotientGroup.mk' (mulOneCoboundarySubgroup G M) := by rfl

/-- Surjectivity of `MulH1.mk G M`. -/
theorem MulH1.mk_surjective : Function.Surjective (MulH1.mk G M) := QuotientGroup.mk'_surjective _

/-- A $1$-cocycle represents the trivial class in `MulH1 G M` iff it is a multiplicative
$1$-coboundary. -/
@[simp, grind =] theorem MulH1.mk_eq_one_iff {c : MulOneCocycle G M} :
    MulH1.mk G M c = 1 ↔ IsMulCoboundary₁ (c : G → M) :=
  (QuotientGroup.eq_one_iff c).trans mem_mulOneCoboundarySubgroup_iff

/-- Two $1$-cocycles define equal classes in `MulH1 G M` iff their ratio is a $1$-coboundary. -/
theorem MulH1.mk_eq_mk_iff {c₁ c₂ : MulOneCocycle G M} :
    MulH1.mk G M c₁ = MulH1.mk G M c₂ ↔
      IsMulCoboundary₁ ((c₁ / c₂ : MulOneCocycle G M) : G → M) := by
  rw [← div_eq_one, ← map_div, MulH1.mk_eq_one_iff]

end MulOneCocycle

section MulH1Bridge

variable (G M : Type) [Group G] [CommGroup M] [MulDistribMulAction G M]

private noncomputable def mulOneCocycleToH1Hom :
    MulOneCocycle G M →* Multiplicative (H1 (Rep.ofMulDistribMulAction G M)) where
  toFun c := Multiplicative.ofAdd
    (H1π (Rep.ofMulDistribMulAction G M) (cocyclesOfIsMulCocycle₁ c.isMulCocycle₁))
  map_one' := by
    have h0 : cocyclesOfIsMulCocycle₁ (1 : MulOneCocycle G M).isMulCocycle₁ = 0 := by
      ext g; change Additive.ofMul ((1 : MulOneCocycle G M) g) = 0; simp
    rw [h0, map_zero, ofAdd_zero]
  map_mul' c₁ c₂ := by
    have hm : cocyclesOfIsMulCocycle₁ (c₁ * c₂).isMulCocycle₁ =
        cocyclesOfIsMulCocycle₁ c₁.isMulCocycle₁ + cocyclesOfIsMulCocycle₁ c₂.isMulCocycle₁ := by
      ext g
      change Additive.ofMul ((c₁ * c₂) g) = Additive.ofMul (c₁ g) + Additive.ofMul (c₂ g)
      rw [MulOneCocycle.mul_apply, ofMul_mul]
    rw [hm, map_add, ofAdd_add]

private noncomputable def mulH1MulEquiv :
    MulH1 G M ≃* Multiplicative (H1 (Rep.ofMulDistribMulAction G M)) :=
  MulEquiv.ofBijective
    (QuotientGroup.lift (mulOneCoboundarySubgroup G M) (mulOneCocycleToH1Hom G M) fun _ hc ↦
      congrArg Multiplicative.ofAdd ((H1π_eq_zero_iff _).mpr
        (coboundariesOfIsMulCoboundary₁ (mem_mulOneCoboundarySubgroup_iff.mp hc)).2))
    ⟨(injective_iff_map_eq_one _).mpr fun q ↦ QuotientGroup.induction_on q fun c hq ↦ by
        obtain ⟨x, hx⟩ := (H1π_eq_zero_iff (cocyclesOfIsMulCocycle₁ c.isMulCocycle₁)).mp
          (Multiplicative.ofAdd.injective hq)
        exact (QuotientGroup.eq_one_iff c).mpr
          (mem_mulOneCoboundarySubgroup_iff.mpr ⟨Additive.toMul x, fun g ↦ congrFun hx g⟩),
      fun y ↦ by
        rw [← ofAdd_toAdd y]
        refine H1_induction_on y.toAdd fun c ↦
          ⟨MulH1.mk G M ⟨fun g ↦ Additive.toMul (c g),
            isMulCocycle₁_of_mem_cocycles₁ (M := M) c c.2⟩,
            congrArg Multiplicative.ofAdd <| congrArg (H1π _) (by ext; rfl)⟩⟩

/-- Canonical additive isomorphism identifying `Additive (MulH1 G M)` with Mathlib's
`groupCohomology.H1 (Rep.ofMulDistribMulAction G M)` when `G` and `M` share universe `0`. -/
noncomputable def mulH1AddEquivH1 :
    Additive (MulH1 G M) ≃+ H1 (Rep.ofMulDistribMulAction G M) where
  toFun x := ((mulH1MulEquiv G M) x.toMul).toAdd
  invFun y := Additive.ofMul ((mulH1MulEquiv G M).symm (Multiplicative.ofAdd y))
  left_inv x := congrArg Additive.ofMul ((mulH1MulEquiv G M).symm_apply_apply x.toMul)
  right_inv y := congrArg Multiplicative.toAdd
    ((mulH1MulEquiv G M).apply_symm_apply (Multiplicative.ofAdd y))
  map_add' x₁ x₂ := congrArg Multiplicative.toAdd
    ((mulH1MulEquiv G M).map_mul x₁.toMul x₂.toMul)

/-- Action of `mulH1AddEquivH1 G M` on the class of a multiplicative $1$-cocycle `c`. -/
@[simp, grind =] theorem mulH1AddEquivH1_apply_mk (c : MulOneCocycle G M) :
    mulH1AddEquivH1 G M (Additive.ofMul (MulH1.mk G M c)) =
      H1π (Rep.ofMulDistribMulAction G M) (cocyclesOfIsMulCocycle₁ c.isMulCocycle₁) := by rfl

/-- Action of `(mulH1AddEquivH1 G M).symm` on the Mathlib cohomology class `H1π _ x`. -/
@[simp, grind =] theorem mulH1AddEquivH1_symm_apply_H1π
    (x : cocycles₁ (Rep.ofMulDistribMulAction G M)) :
    (mulH1AddEquivH1 G M).symm (H1π (Rep.ofMulDistribMulAction G M) x) =
      Additive.ofMul (MulH1.mk G M
        ⟨fun g ↦ Additive.toMul (x g), isMulCocycle₁_of_mem_cocycles₁ (M := M) x x.2⟩) := by
  apply (mulH1AddEquivH1 G M).injective
  rw [AddEquiv.apply_symm_apply, mulH1AddEquivH1_apply_mk]
  exact congrArg (H1π _) (by ext; rfl)

end MulH1Bridge

end groupCohomology

/-! ### Group Actions on Regular Units -/

namespace AlgebraicGeometry.Scheme

section GlobalUnitsAction

universe u v
variable {X : Scheme.{u}} {G : Type v} [Group G] (σ : G →* Aut X)

/-- Multiplicative `G`-action on global regular units $\Gamma(X, \mathcal{O}_X)^\times$ via
$g \cdot u = (\sigma(g^{-1}))^\sharp(u)$, induced by `Scheme.globalSectionsMulSemiringAction σ`. -/
@[instance_reducible]
noncomputable def globalUnitsMulDistribMulAction : MulDistribMulAction G Γ(X, ⊤)ˣ :=
  let _ := Scheme.globalSectionsMulSemiringAction σ
  Units.mulDistribMulActionRight

/-- Coercion formula for `Scheme.globalUnitsMulDistribMulAction`. -/
theorem globalUnitsMulDistribMulAction_smul_val (g : G) (u : Γ(X, ⊤)ˣ) :
    let _ := Scheme.globalUnitsMulDistribMulAction σ
    ((g • u : Γ(X, ⊤)ˣ) : Γ(X, ⊤)) = (σ g⁻¹).asIso.hom.appTop u := by
  let _ := Scheme.globalSectionsMulSemiringAction σ
  exact (Units.coe_smul (M := G) (N := Γ(X, ⊤)) g u).trans
    (Scheme.globalSectionsMulSemiringAction_smul_def σ g u)

/-- Multiplicative `G`-action on local regular units $\Gamma(U, \mathcal{O}_X)^\times$ over a
$G$-invariant open $U \subseteq X$. -/
@[instance_reducible]
noncomputable def sectionsUnitsMulDistribMulAction {U : X.Opens} (hU : U.IsInvariant σ) :
    MulDistribMulAction G Γ(X, U)ˣ :=
  let _ := Scheme.sectionsMulSemiringAction σ hU
  Units.mulDistribMulActionRight

/-- Coercion formula for `Scheme.sectionsUnitsMulDistribMulAction`. -/
theorem sectionsUnitsMulDistribMulAction_smul_val {U : X.Opens} (hU : U.IsInvariant σ)
    (g : G) (u : Γ(X, U)ˣ) :
    let _ := Scheme.sectionsUnitsMulDistribMulAction σ hU
    ((g • u : Γ(X, U)ˣ) : Γ(X, U)) =
      ((σ g⁻¹).asIso.hom.appLE U U (hU.preimage_eq g⁻¹).ge).hom u := by
  let _ := Scheme.sectionsMulSemiringAction σ hU
  exact (Units.coe_smul (M := G) (N := Γ(X, U)) g u).trans
    (Scheme.sectionsMulSemiringAction_smul_def hU g u)

end GlobalUnitsAction

end AlgebraicGeometry.Scheme

/-! ### The Equivariant Picard Group $\mathrm{Pic}^G(X)$ -/

namespace TauCeti.AlgebraicGeometry

section EquivariantPicardGroup

universe u v
variable {X Y : Scheme.{u}} {G : Type v} [Group G]

/-- The **equivariant Picard group** $\mathrm{Pic}^G(X)$ of isomorphism classes of $G$-linearized
invertible sheaves on $(X, \sigma)$. -/
abbrev EquivariantPicard (σ : G →* Aut X) : Type (max (u + 1) v) :=
  Skeleton (LinearizedInvertibleSheaf σ)

namespace EquivariantPicard

variable {σ : G →* Aut X}

/-- Isomorphism class $[(\mathcal{L}, \Phi)] \in \mathrm{Pic}^G(X)$. -/
def mk (L : LinearizedInvertibleSheaf σ) : EquivariantPicard σ := toSkeleton L

/-- Definitional formula for `EquivariantPicard.mk L`. -/
theorem mk_def (L : LinearizedInvertibleSheaf σ) : mk L = toSkeleton L := by rfl

/-- Surjectivity of `EquivariantPicard.mk`. -/
theorem mk_surjective :
    Function.Surjective (mk : LinearizedInvertibleSheaf σ → EquivariantPicard σ) :=
  fun a ↦ Quotient.inductionOn a fun L ↦ ⟨L, rfl⟩

/-- Two $G$-linearized invertible sheaves represent the same class in $\mathrm{Pic}^G(X)$ iff they
are equivariantly isomorphic. -/
@[simp, grind =] theorem mk_eq_mk_iff {L M : LinearizedInvertibleSheaf σ} :
    mk L = mk M ↔ Nonempty (L ≅ M) :=
  Quotient.eq (r := isIsomorphicSetoid (LinearizedInvertibleSheaf σ))

/-- Identity element `1 = [trivial σ]` of `EquivariantPicard σ`. -/
noncomputable instance instOne : One (EquivariantPicard σ) :=
  ⟨mk (LinearizedInvertibleSheaf.trivial σ)⟩

/-- The canonical trivial $G$-linearized invertible sheaf represents `1` in $\mathrm{Pic}^G(X)$. -/
@[simp, grind =] theorem mk_trivial : mk (LinearizedInvertibleSheaf.trivial σ) = 1 := rfl

/-- The canonical unit $G$-linearized invertible sheaf represents `1` in $\mathrm{Pic}^G(X)$. -/
@[simp, grind =] theorem mk_unit : mk (LinearizedInvertibleSheaf.unit σ) = 1 :=
  mk_eq_mk_iff.mpr ⟨(LinearizedInvertibleSheaf.trivialIsoUnit σ).symm⟩

/-- Multiplication on `EquivariantPicard σ` induced by tensor product. -/
noncomputable instance instMul : Mul (EquivariantPicard σ) where
  mul := Quotient.map₂ LinearizedInvertibleSheaf.tensorProduct fun _ L' ⟨eL⟩ K K' ⟨eK⟩ ↦
    ⟨LinearizedInvertibleSheaf.tensorProductCongrLeft K eL ≪≫
      LinearizedInvertibleSheaf.tensorProductComm L' K ≪≫
      LinearizedInvertibleSheaf.tensorProductCongrLeft L' eK ≪≫
      LinearizedInvertibleSheaf.tensorProductComm K' L'⟩

/-- Multiplication in $\mathrm{Pic}^G(X)$ corresponds to tensor product of $G$-linearized
invertible sheaves. -/
@[simp, grind =] theorem mk_tensorProduct (L K : LinearizedInvertibleSheaf σ) :
    mk (L.tensorProduct K) = mk L * mk K := by rfl

/-- Inversion on `EquivariantPicard σ` induced by dualization. -/
noncomputable instance instInv : Inv (EquivariantPicard σ) where
  inv := Quotient.map LinearizedInvertibleSheaf.dual fun L M ⟨e⟩ ↦
    ⟨(LinearizedInvertibleSheaf.tensorTrivialLeftIso L.dual).symm ≪≫
      LinearizedInvertibleSheaf.tensorProductCongrLeft L.dual
        (LinearizedInvertibleSheaf.tensorProductComm M.dual M ≪≫
          LinearizedInvertibleSheaf.tensorDualIso M).symm ≪≫
      LinearizedInvertibleSheaf.tensorProductAssoc M.dual M L.dual ≪≫
      (LinearizedInvertibleSheaf.tensorProductComm (M.tensorProduct L.dual) M.dual).symm ≪≫
      LinearizedInvertibleSheaf.tensorProductCongrLeft M.dual
        (LinearizedInvertibleSheaf.tensorProductCongrLeft L.dual e.symm ≪≫
          LinearizedInvertibleSheaf.tensorDualIso L) ≪≫
      LinearizedInvertibleSheaf.tensorTrivialLeftIso M.dual⟩

/-- Inversion in $\mathrm{Pic}^G(X)$ corresponds to dualization of $G$-linearized invertible
sheaves. -/
@[simp, grind =] theorem inv_mk (L : LinearizedInvertibleSheaf σ) : (mk L)⁻¹ = mk L.dual := by rfl

/-- Tensor product and dualization make $\mathrm{Pic}^G(X)$ a commutative group. -/
noncomputable instance instCommGroup : CommGroup (EquivariantPicard σ) where
  mul_assoc a b c := by
    obtain ⟨L, rfl⟩ := mk_surjective a; obtain ⟨K, rfl⟩ := mk_surjective b
    obtain ⟨M, rfl⟩ := mk_surjective c
    simpa only [← mk_tensorProduct] using
      mk_eq_mk_iff.mpr ⟨LinearizedInvertibleSheaf.tensorProductAssoc L K M⟩
  one_mul a := by
    obtain ⟨L, rfl⟩ := mk_surjective a
    simpa only [← mk_trivial, ← mk_tensorProduct] using
      mk_eq_mk_iff.mpr ⟨LinearizedInvertibleSheaf.tensorTrivialLeftIso L⟩
  mul_one a := by
    obtain ⟨L, rfl⟩ := mk_surjective a
    simpa only [← mk_trivial, ← mk_tensorProduct] using mk_eq_mk_iff.mpr
      ⟨LinearizedInvertibleSheaf.tensorProductComm L _ ≪≫
        LinearizedInvertibleSheaf.tensorTrivialLeftIso L⟩
  inv_mul_cancel a := by
    obtain ⟨L, rfl⟩ := mk_surjective a
    simpa only [inv_mk, ← mk_tensorProduct, ← mk_trivial] using mk_eq_mk_iff.mpr
      ⟨LinearizedInvertibleSheaf.tensorProductComm L.dual L ≪≫
        LinearizedInvertibleSheaf.tensorDualIso L⟩
  mul_comm a b := by
    obtain ⟨L, rfl⟩ := mk_surjective a; obtain ⟨K, rfl⟩ := mk_surjective b
    simpa only [← mk_tensorProduct] using
      mk_eq_mk_iff.mpr ⟨LinearizedInvertibleSheaf.tensorProductComm L K⟩

/-- Contravariant group homomorphism $\mathrm{Pic}^G(X) \to \mathrm{Pic}^G(Y)$ induced by a
$G$-equivariant scheme morphism $f \colon Y \to X$. -/
noncomputable def pullbackHom {σY : G →* Aut Y} (f : Y ⟶ X)
    (hf : ∀ g : G, (σY g).asIso.hom ≫ f = f ≫ (σ g).asIso.hom) :
    EquivariantPicard σ →* EquivariantPicard σY :=
  MonoidHom.mk'
    (Quotient.map (LinearizedInvertibleSheaf.pullback f hf) fun L M ⟨e⟩ ↦
      ⟨eqToIso (LinearizedInvertibleSheaf.pullbackFunctor_obj f hf L).symm ≪≫
        (LinearizedInvertibleSheaf.pullbackFunctor f hf).mapIso e ≪≫
        eqToIso (LinearizedInvertibleSheaf.pullbackFunctor_obj f hf M)⟩)
    fun a b ↦ by
      obtain ⟨L, rfl⟩ := mk_surjective a; obtain ⟨K, rfl⟩ := mk_surjective b
      exact mk_eq_mk_iff.mpr ⟨LinearizedInvertibleSheaf.pullbackTensorIso f hf L K⟩

/-- Evaluation of `pullbackHom f hf` on the class `mk L` of a $G$-linearized invertible sheaf. -/
@[simp, grind =] theorem pullbackHom_mk {σY : G →* Aut Y} (f : Y ⟶ X)
    (hf : ∀ g : G, (σY g).asIso.hom ≫ f = f ≫ (σ g).asIso.hom)
    (L : LinearizedInvertibleSheaf σ) :
    pullbackHom f hf (mk L) = mk (L.pullback f hf) := by rfl

end EquivariantPicard

end EquivariantPicardGroup

/-! ### Multiplicative $1$-Cocycle and Character Twists of $\mathcal{O}_X$ -/

section CocycleTwists

universe u v
variable {X : Scheme.{u}} {G : Type v} [Group G]

private lemma leftUnitor_hom_eq_rightUnitor_hom {C : Type*} [Category* C] [MonoidalCategory C] :
    (λ_ (𝟙_ C)).hom = (ρ_ (𝟙_ C)).hom := by
  apply (whiskerLeft_iff _ _).mp
  rw [← triangle_assoc_comp_right, ← cancel_epi (α_ _ _ _).hom, Iso.hom_inv_id_assoc,
    ← rightUnitor_tensor_hom, ← cancel_mono (ρ_ (𝟙_ C)).hom, rightUnitor_naturality]

private lemma tensorHom_comp_leftUnitor_unit {C : Type*} [Category* C] [MonoidalCategory C]
    (f g : 𝟙_ C ⟶ 𝟙_ C) :
    (f ⊗ₘ g) ≫ (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom ≫ f ≫ g := by
  rw [tensorHom_def_assoc, leftUnitor_naturality, leftUnitor_hom_eq_rightUnitor_hom,
    rightUnitor_naturality_assoc]

/-- $G$-linearization on $\mathcal{O}_X$ obtained by twisting the canonical unit linearization by a
multiplicative $1$-cocycle $c \in Z^1\bigl(G, \Gamma(X, \mathcal{O}_X)^\times\bigr)$, with
$\Phi_g = \tau_g \gg c(g^{-1})$ so that $\Phi_{g^{-1}} = c(g) \cdot \tau_{g^{-1}}$. -/
noncomputable def InvertibleSheaf.Linearization.ofCocycle (σ : G →* Aut X)
    (c : let _ := Scheme.globalUnitsMulDistribMulAction σ
      groupCohomology.MulOneCocycle G Γ(X, ⊤)ˣ) :
    InvertibleSheaf.Linearization σ ⟨𝟙_ X.Modules, inferInstance⟩ where
  iso g := Scheme.Modules.pullbackObjUnitIso (σ g).asIso.hom ≪≫
    (Scheme.Modules.unitsGlobalSectionsMulEquivAut (𝟙_ X.Modules) (c g⁻¹)).asIso
  iso_one := by
    let _ := Scheme.globalUnitsMulDistribMulAction σ
    dsimp only [Iso.trans_hom]
    rw [Scheme.Modules.unitsGlobalSectionsMulEquivAut_apply_hom, inv_one, c.map_one, Units.val_one,
      Scheme.Modules.globalSectionsSmul_one, Category.comp_id]
    exact (Scheme.Modules.Linearization.unit_iso_hom (σ := σ) 1).symm.trans
      (Scheme.Modules.Linearization.unit σ).iso_one
  iso_mul g h := by
    let _ := Scheme.globalUnitsMulDistribMulAction σ
    dsimp only [Iso.trans_hom]
    simp only [Scheme.Modules.unitsGlobalSectionsMulEquivAut_apply_hom, Functor.map_comp,
      Scheme.Modules.pullback_map_globalSectionsSmul, Category.assoc]
    have hunit := (Scheme.Modules.Linearization.unit σ).iso_mul g h
    simp only [Scheme.Modules.Linearization.unit_iso_hom] at hunit
    rw [Scheme.Modules.globalSectionsSmul_naturality_assoc, ← Scheme.Modules.globalSectionsSmul_mul,
      reassoc_of% hunit]; congr 1
    rw [mul_inv_rev, c.map_mul h⁻¹ g⁻¹]
    have hsmul := Scheme.globalUnitsMulDistribMulAction_smul_val σ h⁻¹ (c g⁻¹)
    rw [inv_inv] at hsmul; rw [Units.val_mul, hsmul, mul_comm]

/-- Forward component morphism of the cocycle-twisted $G$-linearization
`InvertibleSheaf.Linearization.ofCocycle σ c` at `g`. -/
@[simp, grind =] theorem InvertibleSheaf.Linearization.ofCocycle_iso_hom (σ : G →* Aut X)
    (c : let _ := Scheme.globalUnitsMulDistribMulAction σ
      groupCohomology.MulOneCocycle G Γ(X, ⊤)ˣ) (g : G) :
    ((InvertibleSheaf.Linearization.ofCocycle σ c).iso g).hom =
      (Scheme.Modules.pullbackObjUnitIso (σ g).asIso.hom).hom ≫
        (𝟙_ X.Modules).globalSectionsSmul (c g⁻¹) := by
  dsimp only [ofCocycle, Iso.trans_hom]
  rw [Scheme.Modules.unitsGlobalSectionsMulEquivAut_apply_hom]

/-- Twisting by the trivial $1$-cocycle recovers the canonical unit $G$-linearization on
$\mathcal{O}_X$. -/
@[simp] theorem InvertibleSheaf.Linearization.ofCocycle_one (σ : G →* Aut X) :
    let _ := Scheme.globalUnitsMulDistribMulAction σ
    InvertibleSheaf.Linearization.ofCocycle σ 1 = Scheme.Modules.Linearization.unit σ := by
  let _ := Scheme.globalUnitsMulDistribMulAction σ
  refine Scheme.Modules.Linearization.ext_hom fun g ↦ ?_
  rw [ofCocycle_iso_hom, Scheme.Modules.Linearization.unit_iso_hom,
    groupCohomology.MulOneCocycle.one_apply, Units.val_one,
    Scheme.Modules.globalSectionsSmul_one, Category.comp_id]

/-- The $G$-linearized invertible sheaf $\mathcal{O}_X(c)$ obtained by twisting $\mathcal{O}_X$ by
a multiplicative $1$-cocycle $c \in Z^1\bigl(G, \Gamma(X, \mathcal{O}_X)^\times\bigr)$. -/
@[expose] noncomputable def LinearizedInvertibleSheaf.ofCocycle (σ : G →* Aut X)
    (c : let _ := Scheme.globalUnitsMulDistribMulAction σ
      groupCohomology.MulOneCocycle G Γ(X, ⊤)ˣ) :
    LinearizedInvertibleSheaf σ :=
  ⟨⟨𝟙_ X.Modules, inferInstance⟩, InvertibleSheaf.Linearization.ofCocycle σ c⟩

/-- Definitional formula for `LinearizedInvertibleSheaf.ofCocycle σ c`. -/
theorem LinearizedInvertibleSheaf.ofCocycle_def (σ : G →* Aut X)
    (c : let _ := Scheme.globalUnitsMulDistribMulAction σ
      groupCohomology.MulOneCocycle G Γ(X, ⊤)ˣ) :
    ofCocycle σ c =
      ⟨⟨𝟙_ X.Modules, inferInstance⟩, InvertibleSheaf.Linearization.ofCocycle σ c⟩ := rfl

/-- Underlying invertible sheaf of `LinearizedInvertibleSheaf.ofCocycle σ c`. -/
@[simp, grind =] theorem LinearizedInvertibleSheaf.ofCocycle_sheaf (σ : G →* Aut X)
    (c : let _ := Scheme.globalUnitsMulDistribMulAction σ
      groupCohomology.MulOneCocycle G Γ(X, ⊤)ˣ) :
    (ofCocycle σ c).sheaf = ⟨𝟙_ X.Modules, inferInstance⟩ := rfl

/-- Underlying $G$-linearization of `LinearizedInvertibleSheaf.ofCocycle σ c`. -/
@[simp, grind =] theorem LinearizedInvertibleSheaf.ofCocycle_linearization (σ : G →* Aut X)
    (c : let _ := Scheme.globalUnitsMulDistribMulAction σ
      groupCohomology.MulOneCocycle G Γ(X, ⊤)ˣ) :
    (ofCocycle σ c).linearization = InvertibleSheaf.Linearization.ofCocycle σ c := rfl

/-- The trivial $1$-cocycle twist `ofCocycle σ 1` coincides with `LinearizedInvertibleSheaf.unit σ`.
-/
@[simp] theorem LinearizedInvertibleSheaf.ofCocycle_one (σ : G →* Aut X) :
    let _ := Scheme.globalUnitsMulDistribMulAction σ
    LinearizedInvertibleSheaf.ofCocycle σ 1 = LinearizedInvertibleSheaf.unit σ := by
  let _ := Scheme.globalUnitsMulDistribMulAction σ
  rw [ofCocycle_def, unit_def, InvertibleSheaf.Linearization.ofCocycle_one]

/-- Character-twisted trivial $G$-linearized invertible sheaf $\mathcal{O}_X(\chi)$ attached to a
group homomorphism $\chi \colon G \to \Gamma(X, \mathcal{O}_X)^\times$ with $G$-invariant values. -/
noncomputable def LinearizedInvertibleSheaf.ofCharacter (σ : G →* Aut X) (χ : G →* Γ(X, ⊤)ˣ)
    (hχ : let _ := Scheme.globalUnitsMulDistribMulAction σ; ∀ g h : G, g • χ h = χ h) :
    LinearizedInvertibleSheaf σ :=
  let _ := Scheme.globalUnitsMulDistribMulAction σ
  ofCocycle σ (groupCohomology.MulOneCocycle.ofMonoidHom χ hχ)

/-- Definitional formula for `LinearizedInvertibleSheaf.ofCharacter σ χ hχ` via `ofCocycle`. -/
theorem LinearizedInvertibleSheaf.ofCharacter_def (σ : G →* Aut X) (χ : G →* Γ(X, ⊤)ˣ)
    (hχ : let _ := Scheme.globalUnitsMulDistribMulAction σ; ∀ g h : G, g • χ h = χ h) :
    let _ := Scheme.globalUnitsMulDistribMulAction σ
    ofCharacter σ χ hχ = ofCocycle σ (groupCohomology.MulOneCocycle.ofMonoidHom χ hχ) := by rfl

/-- Specialization of `ofCharacter` when $G$ acts trivially on $\Gamma(X, \mathcal{O}_X)^\times$. -/
noncomputable def LinearizedInvertibleSheaf.ofCharacterOfIsTrivial (σ : G →* Aut X)
    (htriv : let _ := Scheme.globalUnitsMulDistribMulAction σ; ∀ (g : G) (u : Γ(X, ⊤)ˣ), g • u = u)
    (χ : G →* Γ(X, ⊤)ˣ) : LinearizedInvertibleSheaf σ :=
  ofCharacter σ χ fun g h ↦ htriv g (χ h)

/-- Definitional formula for `LinearizedInvertibleSheaf.ofCharacterOfIsTrivial σ htriv χ`. -/
theorem LinearizedInvertibleSheaf.ofCharacterOfIsTrivial_def (σ : G →* Aut X)
    (htriv : let _ := Scheme.globalUnitsMulDistribMulAction σ; ∀ (g : G) (u : Γ(X, ⊤)ˣ), g • u = u)
    (χ : G →* Γ(X, ⊤)ˣ) :
    ofCharacterOfIsTrivial σ htriv χ = ofCharacter σ χ (fun g h ↦ htriv g (χ h)) := by rfl

/-- Equivariant isomorphism $\mathcal{O}_X(c_1) \otimes \mathcal{O}_X(c_2) \cong
\mathcal{O}_X(c_1 c_2)$ along the left unitor $\mathcal{O}_X \otimes \mathcal{O}_X \cong
\mathcal{O}_X$. -/
noncomputable def LinearizedInvertibleSheaf.ofCocycleMulIso (σ : G →* Aut X)
    (c₁ c₂ : let _ := Scheme.globalUnitsMulDistribMulAction σ
      groupCohomology.MulOneCocycle G Γ(X, ⊤)ˣ) :
    (ofCocycle σ c₁).tensorProduct (ofCocycle σ c₂) ≅
      ofCocycle σ (let _ := Scheme.globalUnitsMulDistribMulAction σ; c₁ * c₂) := by
  let _ := Scheme.globalUnitsMulDistribMulAction σ
  let U0 : InvertibleSheaf X := ⟨𝟙_ X.Modules, inferInstance⟩
  let iT := InvertibleSheaf.tensorProductObjIso U0 U0
  have hL : (ofCocycle σ c₁).tensorProduct (ofCocycle σ c₂) =
      ⟨InvertibleSheaf.tensorProduct U0 U0,
        (InvertibleSheaf.Linearization.ofCocycle σ c₁).tensorProduct
          (InvertibleSheaf.Linearization.ofCocycle σ c₂)⟩ := by
    rw [tensorProduct_def]; rfl
  let eMid : (⟨InvertibleSheaf.tensorProduct U0 U0,
      (InvertibleSheaf.Linearization.ofCocycle σ c₁).tensorProduct
        (InvertibleSheaf.Linearization.ofCocycle σ c₂)⟩ : LinearizedInvertibleSheaf σ) ≅
      ⟨U0, InvertibleSheaf.Linearization.ofCocycle σ (c₁ * c₂)⟩ := by
    refine isoMk (iT ≪≫ λ_ (𝟙_ X.Modules)) fun g ↦ ?_
    dsimp only [Iso.trans_hom]
    simp only [InvertibleSheaf.Linearization.tensorProduct_iso_hom,
      InvertibleSheaf.Linearization.ofCocycle_iso_hom, Functor.map_comp, Category.assoc]
    rw [reassoc_of% iT.inv_hom_id]; congr 1
    rw [← reassoc_of% (tensorHom_comp_tensorHom
        (Scheme.Modules.pullbackObjUnitIso (σ g).asIso.hom).hom
        (Scheme.Modules.pullbackObjUnitIso (σ g).asIso.hom).hom
        ((𝟙_ X.Modules).globalSectionsSmul (c₁ g⁻¹))
        ((𝟙_ X.Modules).globalSectionsSmul (c₂ g⁻¹))),
      tensorHom_comp_leftUnitor_unit, ← Scheme.Modules.globalSectionsSmul_mul,
      mul_comm (c₂ g⁻¹ : Γ(X, ⊤)), ← Units.val_mul, ← groupCohomology.MulOneCocycle.mul_apply,
      ← Scheme.Modules.pullback_η, tensorHom_def_assoc, leftUnitor_naturality_assoc,
      Functor.OplaxMonoidal.left_unitality_hom_assoc]
  exact eqToIso hL ≪≫ eMid ≪≫ eqToIso (ofCocycle_def σ (c₁ * c₂)).symm

private noncomputable def unitLinearizationScalar (σ : G →* Aut X)
    (Φ : InvertibleSheaf.Linearization σ ⟨𝟙_ X.Modules, inferInstance⟩) (g : G) : Γ(X, ⊤)ˣ :=
  (Scheme.Modules.unitsGlobalSectionsMulEquivAut (𝟙_ X.Modules)).symm
    (Aut.of ((Scheme.Modules.pullbackObjUnitIso (σ g⁻¹).asIso.hom).symm ≪≫ Φ.iso g⁻¹))

private lemma unitLinearizationScalar_spec (σ : G →* Aut X)
    (Φ : InvertibleSheaf.Linearization σ ⟨𝟙_ X.Modules, inferInstance⟩) (g : G) :
    (Φ.iso g).hom =
      (Scheme.Modules.pullbackObjUnitIso (σ g).asIso.hom).hom ≫
        (𝟙_ X.Modules).globalSectionsSmul (unitLinearizationScalar σ Φ g⁻¹) := by
  have ha := congrArg (fun x : Aut (𝟙_ X.Modules) ↦ x.asIso.hom)
    ((Scheme.Modules.unitsGlobalSectionsMulEquivAut (𝟙_ X.Modules)).apply_symm_apply
      (Aut.of ((Scheme.Modules.pullbackObjUnitIso (σ g).asIso.hom).symm ≪≫ Φ.iso g)))
  rw [Scheme.Modules.unitsGlobalSectionsMulEquivAut_apply_hom] at ha
  dsimp only [unitLinearizationScalar]; rw [inv_inv, ha]
  change _ = (Scheme.Modules.pullbackObjUnitIso (σ g).asIso.hom).hom ≫
    ((Scheme.Modules.pullbackObjUnitIso (σ g).asIso.hom).inv ≫ (Φ.iso g).hom)
  rw [Iso.hom_inv_id_assoc]

private lemma eq_of_globalSectionsSmul_eq {M : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M] {r s : Γ(X, ⊤)}
    (h : M.globalSectionsSmul r = M.globalSectionsSmul s) : r = s :=
  Scheme.Modules.globalSectionsAction_injective M
    (by rw [Scheme.Modules.globalSectionsAction_apply,
      Scheme.Modules.globalSectionsAction_apply, h])

/-- Every $G$-linearization on $\mathcal{O}_X$ extracts a multiplicative $1$-cocycle
$c_\Phi \in Z^1\bigl(G, \Gamma(X, \mathcal{O}_X)^\times\bigr)$ via
$\Phi_{g^{-1}} = \tau_{g^{-1}} \gg c_\Phi(g)$. -/
noncomputable def InvertibleSheaf.Linearization.toCocycle (σ : G →* Aut X)
    (Φ : InvertibleSheaf.Linearization σ ⟨𝟙_ X.Modules, inferInstance⟩) :
    let _ := Scheme.globalUnitsMulDistribMulAction σ
    groupCohomology.MulOneCocycle G Γ(X, ⊤)ˣ :=
  let _ := Scheme.globalUnitsMulDistribMulAction σ
  { toFun := unitLinearizationScalar σ Φ
    map_mul_cocycle' g h := by
      have hmul := Φ.iso_mul h⁻¹ g⁻¹
      rw [unitLinearizationScalar_spec σ Φ (h⁻¹ * g⁻¹),
        unitLinearizationScalar_spec σ Φ h⁻¹, unitLinearizationScalar_spec σ Φ g⁻¹] at hmul
      simp only [inv_inv, mul_inv_rev, Functor.map_comp,
        Scheme.Modules.pullback_map_globalSectionsSmul, Category.assoc] at hmul
      have hunit := (Scheme.Modules.Linearization.unit σ).iso_mul h⁻¹ g⁻¹
      simp only [Scheme.Modules.Linearization.unit_iso_hom] at hunit
      rw [Scheme.Modules.globalSectionsSmul_naturality_assoc,
        ← Scheme.Modules.globalSectionsSmul_mul, reassoc_of% hunit.symm] at hmul
      have hsmul : (𝟙_ X.Modules).globalSectionsSmul (unitLinearizationScalar σ Φ (g * h)) =
          (𝟙_ X.Modules).globalSectionsSmul
            ((unitLinearizationScalar σ Φ g : Γ(X, ⊤)) *
              (σ g⁻¹).asIso.hom.appTop (unitLinearizationScalar σ Φ h)) := by
        simpa only [Iso.inv_hom_id_assoc] using
          congrArg ((Scheme.Modules.pullbackObjUnitIso (σ (h⁻¹ * g⁻¹)).asIso.hom).inv ≫ ·) hmul
      have hval := eq_of_globalSectionsSmul_eq hsmul
      ext
      rw [Units.val_mul, Scheme.globalUnitsMulDistribMulAction_smul_val σ g, hval, mul_comm] }

/-- Reconstructing `ofCocycle σ (toCocycle σ Φ)` recovers `Φ` on $\mathcal{O}_X$. -/
@[simp] theorem InvertibleSheaf.Linearization.ofCocycle_toCocycle (σ : G →* Aut X)
    (Φ : InvertibleSheaf.Linearization σ ⟨𝟙_ X.Modules, inferInstance⟩) :
    ofCocycle σ (toCocycle σ Φ) = Φ :=
  Scheme.Modules.Linearization.ext_hom fun g ↦
    (ofCocycle_iso_hom σ (toCocycle σ Φ) g).trans (unitLinearizationScalar_spec σ Φ g).symm

/-- Extracting `toCocycle σ (ofCocycle σ c)` recovers the cocycle `c`. -/
@[simp] theorem InvertibleSheaf.Linearization.toCocycle_ofCocycle (σ : G →* Aut X)
    (c : let _ := Scheme.globalUnitsMulDistribMulAction σ
      groupCohomology.MulOneCocycle G Γ(X, ⊤)ˣ) :
    let _ := Scheme.globalUnitsMulDistribMulAction σ
    toCocycle σ (ofCocycle σ c) = c := by
  let _ := Scheme.globalUnitsMulDistribMulAction σ
  ext g
  have hspec := (unitLinearizationScalar_spec σ (ofCocycle σ c) g⁻¹).symm.trans
    (ofCocycle_iso_hom σ c g⁻¹)
  rw [inv_inv] at hspec
  have hsmul : (𝟙_ X.Modules).globalSectionsSmul (unitLinearizationScalar σ (ofCocycle σ c) g) =
      (𝟙_ X.Modules).globalSectionsSmul (c g) := by
    simpa only [Iso.inv_hom_id_assoc] using
      congrArg ((Scheme.Modules.pullbackObjUnitIso (σ g⁻¹).asIso.hom).inv ≫ ·) hspec
  exact eq_of_globalSectionsSmul_eq hsmul

/-- Two cocycle-twisted bundles $\mathcal{O}_X(c_1)$ and $\mathcal{O}_X(c_2)$ are equivariantly
isomorphic iff $c_1 / c_2$ is a $1$-coboundary in
$B^1\bigl(G, \Gamma(X, \mathcal{O}_X)^\times\bigr)$. -/
theorem LinearizedInvertibleSheaf.nonempty_iso_ofCocycle_iff (σ : G →* Aut X)
    (c₁ c₂ : let _ := Scheme.globalUnitsMulDistribMulAction σ
      groupCohomology.MulOneCocycle G Γ(X, ⊤)ˣ) :
    let _ := Scheme.globalUnitsMulDistribMulAction σ
    Nonempty (ofCocycle σ c₁ ≅ ofCocycle σ c₂) ↔
      groupCohomology.IsMulCoboundary₁
        ((c₁ / c₂ : groupCohomology.MulOneCocycle G Γ(X, ⊤)ˣ) : G → Γ(X, ⊤)ˣ) := by
  let _ := Scheme.globalUnitsMulDistribMulAction σ
  constructor
  · rintro ⟨e⟩
    let eAut : Aut (𝟙_ X.Modules) :=
      Aut.of ⟨e.hom.hom, e.inv.hom, congrArg Hom.hom e.hom_inv_id, congrArg Hom.hom e.inv_hom_id⟩
    let u : Γ(X, ⊤)ˣ := (Scheme.Modules.unitsGlobalSectionsMulEquivAut (𝟙_ X.Modules)).symm eAut
    have hu : e.hom.hom = (𝟙_ X.Modules).globalSectionsSmul u := by
      have ha := congrArg (fun x : Aut (𝟙_ X.Modules) ↦ x.asIso.hom)
        ((Scheme.Modules.unitsGlobalSectionsMulEquivAut (𝟙_ X.Modules)).apply_symm_apply eAut)
      rw [Scheme.Modules.unitsGlobalSectionsMulEquivAut_apply_hom] at ha; exact ha.symm
    refine ⟨u, fun g ↦ ?_⟩
    have hc := e.hom.comm g⁻¹
    dsimp only [ofCocycle] at hc
    rw [InvertibleSheaf.Linearization.ofCocycle_iso_hom,
      InvertibleSheaf.Linearization.ofCocycle_iso_hom, inv_inv, hu,
      Scheme.Modules.pullback_map_globalSectionsSmul, Category.assoc,
      Scheme.Modules.globalSectionsSmul_naturality_assoc,
      ← Scheme.Modules.globalSectionsSmul_mul, ← Scheme.Modules.globalSectionsSmul_mul] at hc
    have hval := eq_of_globalSectionsSmul_eq
      (by simpa only [Iso.inv_hom_id_assoc] using
        congrArg ((Scheme.Modules.pullbackObjUnitIso (σ g⁻¹).asIso.hom).inv ≫ ·) hc)
    have hunit : u * c₁ g = c₂ g * g • u := by
      ext; rw [Units.val_mul, Units.val_mul, Scheme.globalUnitsMulDistribMulAction_smul_val σ g u]
      exact hval
    rw [groupCohomology.MulOneCocycle.div_apply, div_eq_div_iff_mul_eq_mul,
      mul_comm (g • u) (c₂ g), ← hunit, mul_comm]
  · rintro ⟨u, hu⟩
    let eObj : (𝟙_ X.Modules : X.Modules) ≅ 𝟙_ X.Modules :=
      (Scheme.Modules.unitsGlobalSectionsMulEquivAut (𝟙_ X.Modules) u).asIso
    refine ⟨isoMk eObj fun g ↦ ?_⟩
    dsimp only [ofCocycle, eObj]
    rw [InvertibleSheaf.Linearization.ofCocycle_iso_hom,
      InvertibleSheaf.Linearization.ofCocycle_iso_hom,
      Scheme.Modules.unitsGlobalSectionsMulEquivAut_apply_hom,
      Scheme.Modules.pullback_map_globalSectionsSmul, Category.assoc,
      Scheme.Modules.globalSectionsSmul_naturality_assoc,
      ← Scheme.Modules.globalSectionsSmul_mul, ← Scheme.Modules.globalSectionsSmul_mul]; congr 2
    have hu' := hu g⁻¹; rw [groupCohomology.MulOneCocycle.div_apply] at hu'
    have hunit : u * c₁ g⁻¹ = c₂ g⁻¹ * g⁻¹ • u := by
      calc u * c₁ g⁻¹ = u * (c₁ g⁻¹ / c₂ g⁻¹ * c₂ g⁻¹) := by rw [div_mul_cancel]
        _ = u * (g⁻¹ • u / u * c₂ g⁻¹) := by rw [hu']
        _ = c₂ g⁻¹ * (g⁻¹ • u / u * u) := by ac_rfl
        _ = c₂ g⁻¹ * g⁻¹ • u := by rw [div_mul_cancel]
    have hval := congrArg (Units.val : Γ(X, ⊤)ˣ → Γ(X, ⊤)) hunit
    have hsmul := Scheme.globalUnitsMulDistribMulAction_smul_val σ g⁻¹ u
    rw [inv_inv] at hsmul; simpa only [Units.val_mul, hsmul] using hval

end CocycleTwists

/-! ### Exact Sequence of the Equivariant Picard Group -/

section ExactSequence

universe u v
variable {X : Scheme.{u}} {G : Type v} [Group G] (σ : G →* Aut X)

/-- Multiplicative left $G$-action on $\mathrm{Pic}(X)$ via $g \cdot a = \sigma(g^{-1})^*(a)$. -/
@[instance_reducible]
noncomputable def LineBundleClass.mulDistribMulAction :
    MulDistribMulAction G (LineBundleClass X) where
  smul g a := LineBundleClass.pullback (σ g⁻¹).asIso.hom a
  one_smul a := by
    change LineBundleClass.pullback (σ 1⁻¹).asIso.hom a = a
    have h1 : (σ 1⁻¹).asIso.hom = 𝟙 X := by rw [inv_one, map_one, Aut.one_asIso]; rfl
    rw [h1, LineBundleClass.pullback_id]
  mul_smul g h a := by
    change LineBundleClass.pullback (σ (g * h)⁻¹).asIso.hom a =
      LineBundleClass.pullback (σ g⁻¹).asIso.hom (LineBundleClass.pullback (σ h⁻¹).asIso.hom a)
    have hm : (σ (g * h)⁻¹).asIso.hom = (σ g⁻¹).asIso.hom ≫ (σ h⁻¹).asIso.hom := by
      rw [mul_inv_rev, map_mul, Aut.mul_asIso]; rfl
    rw [LineBundleClass.pullback_comp, hm]
  smul_one g := LineBundleClass.pullback_one (σ g⁻¹).asIso.hom
  smul_mul g a b := LineBundleClass.pullback_mul (σ g⁻¹).asIso.hom a b

/-- Explicit action formula for `LineBundleClass.mulDistribMulAction`. -/
theorem LineBundleClass.mulDistribMulAction_smul_def (g : G) (a : LineBundleClass X) :
    let _ := LineBundleClass.mulDistribMulAction σ
    g • a = LineBundleClass.pullback (σ g⁻¹).asIso.hom a := by rfl

namespace EquivariantPicard

/-- Group homomorphism $\mathrm{forget}_G \colon \mathrm{Pic}^G(X) \to \mathrm{Pic}(X)$ forgetting
the $G$-linearization. -/
noncomputable def forgetHom : EquivariantPicard σ →* LineBundleClass X :=
  MonoidHom.mk'
    (Quotient.lift (fun L : LinearizedInvertibleSheaf σ ↦ LineBundleClass.mk L.sheaf)
      fun _ _ ⟨e⟩ ↦ LineBundleClass.mk_eq_mk_iff.mpr
        ⟨{ hom := e.hom.hom
           inv := e.inv.hom
           hom_inv_id := congrArg LinearizedInvertibleSheaf.Hom.hom e.hom_inv_id
           inv_hom_id := congrArg LinearizedInvertibleSheaf.Hom.hom e.inv_hom_id }⟩)
    fun a b ↦ by
      obtain ⟨L, rfl⟩ := mk_surjective a; obtain ⟨K, rfl⟩ := mk_surjective b
      change LineBundleClass.mk (L.tensorProduct K).sheaf =
        LineBundleClass.mk L.sheaf * LineBundleClass.mk K.sheaf
      rw [LinearizedInvertibleSheaf.tensorProduct_sheaf, LineBundleClass.mk_tensorProduct]

/-- Evaluation of `forgetHom σ` on the class `mk L` of a $G$-linearized invertible sheaf. -/
@[simp, grind =] theorem forgetHom_mk (L : LinearizedInvertibleSheaf σ) :
    forgetHom σ (mk L) = LineBundleClass.mk L.sheaf := by rfl

/-- Every class in the image of `forgetHom σ` is $G$-invariant in $\mathrm{Pic}(X)^G$. -/
theorem forgetHom_mem_fixedPoints (a : EquivariantPicard σ) :
    let _ := LineBundleClass.mulDistribMulAction σ
    forgetHom σ a ∈ MulAction.fixedPoints G (LineBundleClass X) := by
  dsimp only; let _ := LineBundleClass.mulDistribMulAction σ
  obtain ⟨L, rfl⟩ := mk_surjective a; intro g
  change LineBundleClass.pullback (σ g⁻¹).asIso.hom (LineBundleClass.mk L.sheaf) =
    LineBundleClass.mk L.sheaf
  rw [LineBundleClass.pullback_mk]
  exact LineBundleClass.mk_eq_mk_iff.mpr ⟨L.linearization.iso g⁻¹⟩

/-- Subgroup $\mathrm{Pic}(X)^G \le \mathrm{Pic}(X)$ of $G$-invariant Picard classes. -/
noncomputable def fixedPicardSubgroup : Subgroup (LineBundleClass X) :=
  let _ := LineBundleClass.mulDistribMulAction σ
  { carrier := MulAction.fixedPoints G (LineBundleClass X)
    one_mem' g := smul_one g
    mul_mem' ha hb g := by rw [smul_mul', ha g, hb g]
    inv_mem' ha g := by rw [smul_inv', ha g] }

/-- Carrier set of `fixedPicardSubgroup σ` as `MulAction.fixedPoints G (LineBundleClass X)`. -/
theorem fixedPicardSubgroup_def :
    let _ := LineBundleClass.mulDistribMulAction σ
    (fixedPicardSubgroup σ : Set (LineBundleClass X)) =
      MulAction.fixedPoints G (LineBundleClass X) := by rfl

/-- A Picard class lies in `fixedPicardSubgroup σ` iff it is fixed by every `g : G`. -/
@[simp] theorem mem_fixedPicardSubgroup_iff {a : LineBundleClass X} :
    let _ := LineBundleClass.mulDistribMulAction σ
    a ∈ fixedPicardSubgroup σ ↔ ∀ g : G, g • a = a := Iff.rfl

/-- Corestricted forgetful homomorphism $\mathrm{Pic}^G(X) \to \mathrm{Pic}(X)^G$. -/
noncomputable def forgetToFixedHom : EquivariantPicard σ →* fixedPicardSubgroup σ :=
  (forgetHom σ).codRestrict (fixedPicardSubgroup σ) fun a ↦
    (mem_fixedPicardSubgroup_iff σ).mpr (forgetHom_mem_fixedPoints σ a)

/-- Definitional formula for `forgetToFixedHom σ` as the codomain restriction of `forgetHom σ`. -/
theorem forgetToFixedHom_def :
    forgetToFixedHom σ = (forgetHom σ).codRestrict (fixedPicardSubgroup σ)
      (fun a ↦ (mem_fixedPicardSubgroup_iff σ).mpr (forgetHom_mem_fixedPoints σ a)) := by rfl

/-- Coercion of `forgetToFixedHom σ a` to `LineBundleClass X` agrees with `forgetHom σ a`. -/
@[simp, grind =] theorem forgetToFixedHom_val (a : EquivariantPicard σ) :
    (forgetToFixedHom σ a : LineBundleClass X) = forgetHom σ a := by rfl

/-- Group homomorphism $Z^1\bigl(G, \Gamma(X, \mathcal{O}_X)^\times\bigr) \to \mathrm{Pic}^G(X)$
sending $c$ to $[\mathcal{O}_X(c)]$. -/
noncomputable def cocycleToEquivariantPicardHom :
    let _ := Scheme.globalUnitsMulDistribMulAction σ
    groupCohomology.MulOneCocycle G Γ(X, ⊤)ˣ →* EquivariantPicard σ :=
  let _ := Scheme.globalUnitsMulDistribMulAction σ
  { toFun c := mk (LinearizedInvertibleSheaf.ofCocycle σ c)
    map_one' := by rw [LinearizedInvertibleSheaf.ofCocycle_one, mk_unit]
    map_mul' c₁ c₂ :=
      (mk_eq_mk_iff.mpr ⟨(LinearizedInvertibleSheaf.ofCocycleMulIso σ c₁ c₂).symm⟩).trans
        (mk_tensorProduct _ _) }

/-- Evaluation of `cocycleToEquivariantPicardHom σ` on a multiplicative $1$-cocycle `c`. -/
@[simp] theorem cocycleToEquivariantPicardHom_apply
    (c : let _ := Scheme.globalUnitsMulDistribMulAction σ
      groupCohomology.MulOneCocycle G Γ(X, ⊤)ˣ) :
    let _ := Scheme.globalUnitsMulDistribMulAction σ
    cocycleToEquivariantPicardHom σ c = mk (LinearizedInvertibleSheaf.ofCocycle σ c) := by rfl

/-- Connecting homomorphism $\delta_G \colon H^1\bigl(G, \Gamma(X, \mathcal{O}_X)^\times\bigr) \to
\mathrm{Pic}^G(X)$ induced by twisting the canonical linearization on $\mathcal{O}_X$. -/
noncomputable def cocycleH1Hom :
    let _ := Scheme.globalUnitsMulDistribMulAction σ
    groupCohomology.MulH1 G Γ(X, ⊤)ˣ →* EquivariantPicard σ :=
  let _ := Scheme.globalUnitsMulDistribMulAction σ
  QuotientGroup.lift (groupCohomology.mulOneCoboundarySubgroup G Γ(X, ⊤)ˣ)
    (cocycleToEquivariantPicardHom σ) fun c hc ↦ by
      change mk (LinearizedInvertibleSheaf.ofCocycle σ c) = 1
      rw [← map_one (cocycleToEquivariantPicardHom σ)]
      change mk (LinearizedInvertibleSheaf.ofCocycle σ c) =
        mk (LinearizedInvertibleSheaf.ofCocycle σ 1)
      rw [mk_eq_mk_iff]
      exact (LinearizedInvertibleSheaf.nonempty_iso_ofCocycle_iff σ c 1).mpr
        (by rw [div_one]; exact groupCohomology.mem_mulOneCoboundarySubgroup_iff.mp hc)

/-- Evaluation of `cocycleH1Hom σ` on a $1$-cocycle class `[c]`. -/
@[simp] theorem cocycleH1Hom_mk
    (c : let _ := Scheme.globalUnitsMulDistribMulAction σ
      groupCohomology.MulOneCocycle G Γ(X, ⊤)ˣ) :
    let _ := Scheme.globalUnitsMulDistribMulAction σ
    cocycleH1Hom σ (groupCohomology.MulH1.mk G Γ(X, ⊤)ˣ c) =
      mk (LinearizedInvertibleSheaf.ofCocycle σ c) := by rfl

/-- Injectivity of $\delta_G \colon H^1\bigl(G, \Gamma(X, \mathcal{O}_X)^\times\bigr)
\hookrightarrow \mathrm{Pic}^G(X)$. -/
theorem cocycleH1Hom_injective :
    let _ := Scheme.globalUnitsMulDistribMulAction σ
    Function.Injective (cocycleH1Hom σ) := by
  dsimp only; let _ := Scheme.globalUnitsMulDistribMulAction σ
  refine (injective_iff_map_eq_one _).mpr fun q ↦ QuotientGroup.induction_on q fun c hq ↦ ?_
  change cocycleH1Hom σ (groupCohomology.MulH1.mk G Γ(X, ⊤)ˣ c) = 1 at hq
  rw [cocycleH1Hom_mk, ← map_one (cocycleToEquivariantPicardHom σ)] at hq
  change mk (LinearizedInvertibleSheaf.ofCocycle σ c) =
    mk (LinearizedInvertibleSheaf.ofCocycle σ 1) at hq
  have hcob := (LinearizedInvertibleSheaf.nonempty_iso_ofCocycle_iff σ c 1).mp (mk_eq_mk_iff.mp hq)
  rw [div_one] at hcob
  exact (groupCohomology.MulH1.mk_eq_one_iff (G := G) (M := Γ(X, ⊤)ˣ)).mpr hcob

/-- Exactness of $1 \to H^1(G, \Gamma(X, \mathcal{O}_X)^\times) \to \mathrm{Pic}^G(X) \to
\mathrm{Pic}(X)$: the image of `cocycleH1Hom σ` equals the kernel of `forgetHom σ`. -/
theorem range_cocycleH1Hom_eq_ker_forgetHom :
    let _ := Scheme.globalUnitsMulDistribMulAction σ
    (cocycleH1Hom σ).range = (forgetHom σ).ker := by
  dsimp only; let _ := Scheme.globalUnitsMulDistribMulAction σ
  ext a; rw [MonoidHom.mem_range, MonoidHom.mem_ker]
  constructor
  · rintro ⟨q, rfl⟩
    refine QuotientGroup.induction_on q fun c ↦ ?_
    change forgetHom σ (cocycleH1Hom σ (groupCohomology.MulH1.mk G Γ(X, ⊤)ˣ c)) = 1
    rw [cocycleH1Hom_mk, forgetHom_mk, LineBundleClass.mk_eq_one_iff]
    exact ⟨Iso.refl (𝟙_ X.Modules)⟩
  · obtain ⟨L, rfl⟩ := mk_surjective a
    rw [forgetHom_mk, LineBundleClass.mk_eq_one_iff]
    rintro ⟨e⟩
    let Φ₀ : InvertibleSheaf.Linearization σ ⟨𝟙_ X.Modules, inferInstance⟩ :=
      L.linearization.ofIso e
    refine ⟨groupCohomology.MulH1.mk G Γ(X, ⊤)ˣ
      (InvertibleSheaf.Linearization.toCocycle σ Φ₀), ?_⟩
    rw [cocycleH1Hom_mk]
    have hΦ₀ : LinearizedInvertibleSheaf.ofCocycle σ
        (InvertibleSheaf.Linearization.toCocycle σ Φ₀) = ⟨_, Φ₀⟩ :=
      congrArg (LinearizedInvertibleSheaf.mk _)
        (InvertibleSheaf.Linearization.ofCocycle_toCocycle σ Φ₀)
    rw [hΦ₀, mk_eq_mk_iff]
    refine ⟨(LinearizedInvertibleSheaf.isoMk e fun g ↦ ?_).symm⟩
    simp only [Φ₀, Scheme.Modules.Linearization.ofIso_iso_hom,
      ← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]

/-- `Function.MulExact` formulation of exactness at `EquivariantPicard σ` for `forgetHom σ`. -/
theorem mulExact_cocycleH1Hom_forgetHom :
    let _ := Scheme.globalUnitsMulDistribMulAction σ
    Function.MulExact (cocycleH1Hom σ) (forgetHom σ) := by
  dsimp only; let _ := Scheme.globalUnitsMulDistribMulAction σ
  intro a; exact SetLike.ext_iff.mp (range_cocycleH1Hom_eq_ker_forgetHom σ).symm a

/-- `Function.MulExact` formulation of exactness for
$1 \to H^1(G, \Gamma(X, \mathcal{O}_X)^\times) \to \mathrm{Pic}^G(X) \to \mathrm{Pic}(X)^G$. -/
theorem mulExact_cocycleH1Hom_forgetToFixedHom :
    let _ := Scheme.globalUnitsMulDistribMulAction σ
    Function.MulExact (cocycleH1Hom σ) (forgetToFixedHom σ) := by
  dsimp only; let _ := Scheme.globalUnitsMulDistribMulAction σ
  intro a
  rw [Subtype.ext_iff, forgetToFixedHom_val, Subgroup.coe_one]
  exact mulExact_cocycleH1Hom_forgetHom σ a

end EquivariantPicard

end ExactSequence

/-! ### Domain-Authentic Reflection Witnesses on $\mathrm{Spec}\,\mathbb{Q}[X]$ -/

section ReflectionWitnesses

open Polynomial

/-- Sign homomorphism $\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z}) \to
\Gamma(X, \mathcal{O}_X)^\times$ sending the generator to $-1$. -/
noncomputable def zmodTwoSignUnitHom (X : Scheme) :
    Multiplicative (ZMod 2) →* Γ(X, ⊤)ˣ where
  toFun g := if g.toAdd = 0 then 1 else -1
  map_one' := rfl
  map_mul' g h := by
    have h11 : (1 : ZMod 2) + 1 = 0 := rfl; have h10 : (1 : ZMod 2) ≠ 0 := by decide
    change (if g.toAdd + h.toAdd = 0 then (1 : Γ(X, ⊤)ˣ) else -1) =
      (if g.toAdd = 0 then 1 else -1) * (if h.toAdd = 0 then 1 else -1)
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) g.toAdd with hg | hg <;>
      rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) h.toAdd with hh | hh <;>
      rw [hg, hh] <;> simp [h11, h10]

/-- Explicit formula for `zmodTwoSignUnitHom X g`. -/
theorem zmodTwoSignUnitHom_def (X : Scheme) (g : Multiplicative (ZMod 2)) :
    zmodTwoSignUnitHom X g = if g.toAdd = 0 then 1 else -1 := by rfl

/-- Under the reflection action $X \mapsto -X$ of $\mathbb{Z}/2\mathbb{Z}$ on
$\mathrm{Spec}\,\mathbb{Q}[X]$, every global unit in
$\Gamma(\mathrm{Spec}\,\mathbb{Q}[X], \top)^\times \cong \mathbb{Q}^\times$ is fixed. -/
theorem globalUnits_reflectionRat_fixed
    (g : Multiplicative (ZMod 2)) (u : Γ(Spec (.of (Polynomial ℚ)), ⊤)ˣ) :
    let _ := PaperLib.AlgebraicGeometry.reflectionRatMulSemiringAction
    let σ := TauCeti.AffineInvariantQuotient.specAction (Polynomial ℚ) (Multiplicative (ZMod 2))
    let _ := Scheme.globalUnitsMulDistribMulAction σ
    g • u = u := by
  dsimp only
  let _ := PaperLib.AlgebraicGeometry.reflectionRatMulSemiringAction
  let σ := TauCeti.AffineInvariantQuotient.specAction (Polynomial ℚ) (Multiplicative (ZMod 2))
  let _ := Scheme.globalUnitsMulDistribMulAction σ
  ext; rw [Scheme.globalUnitsMulDistribMulAction_smul_val]
  let e : Γ(Spec (.of (Polynomial ℚ)), ⊤) ≃+* Polynomial ℚ :=
    (Scheme.ΓSpecIso (.of (Polynomial ℚ))).commRingCatIsoToRingEquiv
  apply e.injective
  obtain ⟨q, _, hq⟩ := Polynomial.isUnit_iff.mp (u.isUnit.map e)
  have hhom : (σ g⁻¹).asIso.hom =
      Spec.map (CommRingCat.ofHom
        (MulSemiringAction.toRingHom (Multiplicative (ZMod 2)) (Polynomial ℚ) g)) := by
    rw [TauCeti.AffineInvariantQuotient.specAction_asIso_hom, inv_inv,
      TauCeti.AffineInvariantQuotient.specComap_def]
  have hnat : (Scheme.ΓSpecIso (.of (Polynomial ℚ))).inv ≫
      (σ g⁻¹).asIso.hom.appTop ≫ (Scheme.ΓSpecIso (.of (Polynomial ℚ))).hom =
      CommRingCat.ofHom
        (MulSemiringAction.toRingHom (Multiplicative (ZMod 2)) (Polynomial ℚ) g) := by
    rw [hhom, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  have happ :=
    congrArg (fun φ : CommRingCat.of (Polynomial ℚ) ⟶ .of (Polynomial ℚ) ↦ φ (e u)) hnat
  have heu : (Scheme.ΓSpecIso (.of (Polynomial ℚ))).inv (e u) =
      (u : Γ(Spec (.of (Polynomial ℚ)), ⊤)) := e.symm_apply_apply u
  change e ((σ g⁻¹).asIso.hom.appTop ((Scheme.ΓSpecIso (.of (Polynomial ℚ))).inv (e u))) =
    g • e u at happ
  rw [heu] at happ
  rw [happ, ← hq, PaperLib.AlgebraicGeometry.reflectionRatMulSemiringAction_smul_def,
    Polynomial.C_comp]

/-- Domain-authentic non-vacuity witness: on $\mathrm{Spec}\,\mathbb{Q}[X]$ with the reflection
action $X \mapsto -X$ of $\mathbb{Z}/2\mathbb{Z}$, the sign-character twist of $\mathcal{O}_X$ has
nontrivial class in $\ker(\mathrm{forget}_G) \le \mathrm{Pic}^G(\mathrm{Spec}\,\mathbb{Q}[X])$,
even though $\mathrm{Pic}(\mathrm{Spec}\,\mathbb{Q}[X])$ is subsingleton. -/
theorem EquivariantPicard.nontrivial_reflectionRat :
    let _ := PaperLib.AlgebraicGeometry.reflectionRatMulSemiringAction
    let σ := TauCeti.AffineInvariantQuotient.specAction (Polynomial ℚ) (Multiplicative (ZMod 2))
    Nontrivial (EquivariantPicard σ) ∧
      Subsingleton (LineBundleClass (Spec (.of (Polynomial ℚ)))) := by
  dsimp only
  let _ := PaperLib.AlgebraicGeometry.reflectionRatMulSemiringAction
  let σ := TauCeti.AffineInvariantQuotient.specAction (Polynomial ℚ) (Multiplicative (ZMod 2))
  let _ := Scheme.globalUnitsMulDistribMulAction σ
  refine ⟨⟨⟨mk (LinearizedInvertibleSheaf.ofCharacterOfIsTrivial σ
    globalUnits_reflectionRat_fixed (zmodTwoSignUnitHom _)), 1, ?_⟩⟩, inferInstance⟩
  intro h1
  let c := groupCohomology.MulOneCocycle.ofMonoidHom
    (zmodTwoSignUnitHom (Spec (.of (Polynomial ℚ)))) fun g _ ↦ globalUnits_reflectionRat_fixed g _
  have hmk : cocycleH1Hom σ (groupCohomology.MulH1.mk _ _ c) = 1 := h1
  have hcob := (groupCohomology.MulH1.mk_eq_one_iff (c := c)).mp
    (cocycleH1Hom_injective σ (hmk.trans (map_one _).symm))
  obtain ⟨u, hu⟩ := hcob
  have hu1 := hu (Multiplicative.ofAdd (1 : ZMod 2))
  rw [globalUnits_reflectionRat_fixed, div_self'] at hu1
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hc1 : c (Multiplicative.ofAdd (1 : ZMod 2)) = -1 := by
    change zmodTwoSignUnitHom _ (Multiplicative.ofAdd (1 : ZMod 2)) = -1
    rw [zmodTwoSignUnitHom_def, toAdd_ofAdd]; simp [h10]
  rw [hc1] at hu1
  let e : Γ(Spec (.of (Polynomial ℚ)), ⊤) ≃+* Polynomial ℚ :=
    (Scheme.ΓSpecIso (.of (Polynomial ℚ))).commRingCatIsoToRingEquiv
  have heq : e (-1 : Γ(Spec (.of (Polynomial ℚ)), ⊤)) = e 1 :=
    congrArg (fun v : Γ(Spec (.of (Polynomial ℚ)), ⊤)ˣ ↦ e v) hu1.symm
  rw [map_neg, map_one] at heq
  have h0 := congrArg (fun p : Polynomial ℚ ↦ p.coeff 0) heq
  norm_num at h0

end ReflectionWitnesses

end TauCeti.AlgebraicGeometry
