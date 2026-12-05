module

public import PaperLib.AlgebraicGeometry.LineBundle.EquivariantPicard
public import Mathlib.AlgebraicGeometry.Pullbacks
public import TauCeti.AlgebraicGeometry.LineBundle.Endomorphisms

import TauCeti.AlgebraicGeometry.Modules.InternalHom.GlobalSections
import TauCeti.AlgebraicGeometry.Modules.Pullback.Identity

/-!
# Dolgachev's Obstruction, the 4-Term Equivariant Picard Exact Sequence, and Box Products

Let $X$ be a scheme with a left group action $\sigma \colon G \to \mathrm{Aut}(X)$. Extending
`PaperLib.AlgebraicGeometry.LineBundle.EquivariantPicard`, each $G$-invariant class
$[\mathcal{L}] \in \mathrm{Pic}(X)^G$ admits isomorphisms
$\varphi_g \colon \sigma(g)^* \mathcal{L} \xrightarrow{\sim} \mathcal{L}$ whose failure to form
a $G$-linearization defines a multiplicative $2$-cocycle in
$Z^2\bigl(G, \Gamma(X, \mathcal{O}_X)^\times\bigr)$. Its cohomology class yields a contravariantly
natural homomorphism
$\mathrm{obs}_G \colon \mathrm{Pic}(X)^G \to H^2\bigl(G, \Gamma(X, \mathcal{O}_X)^\times\bigr)$
fitting into Dolgachev's 4-term exact sequence
\[
  1 \;\longrightarrow\; H^1\bigl(G, \Gamma(X, \mathcal{O}_X)^\times\bigr)
  \;\xrightarrow{\;\delta_G\;}\; \mathrm{Pic}^G(X)
  \;\xrightarrow{\;\mathrm{forget}_G\;}\; \mathrm{Pic}(X)^G
  \;\xrightarrow{\;\mathrm{obs}_G\;}\; H^2\bigl(G, \Gamma(X, \mathcal{O}_X)^\times\bigr).
\]
On a fiber product $X \times_S Y$ with the diagonal $G$-action, the obstruction of an external box
product $\mathcal{L}_1 \boxtimes \mathcal{L}_2 = p_1^* \mathcal{L}_1 \otimes p_2^* \mathcal{L}_2$
splits as $p_1^* \mathrm{obs}_G(\mathcal{L}_1) \cdot p_2^* \mathrm{obs}_G(\mathcal{L}_2)$,
giving Dolgachev's partner-existence criterion and the $H^1$-torsor of linearizations.

## Main declarations

* `groupCohomology.MulTwoCocycle`, `groupCohomology.mulTwoCoboundaryHom`,
  `groupCohomology.mulTwoCoboundarySubgroup`, `groupCohomology.MulH2`, `groupCohomology.MulH2.map`,
  `groupCohomology.mulH2AddEquivH2`, `groupCohomology.nontrivial_mulH2_zmodTwo_ratUnits`
* `AlgebraicGeometry.Scheme.Modules.globalSectionsSmul_tensorHom`,
  `AlgebraicGeometry.Scheme.globalUnitsPullbackHom`,
  `AlgebraicGeometry.Scheme.globalUnitsH2PullbackHom`,
  `AlgebraicGeometry.Scheme.diagonalAction`,
  `AlgebraicGeometry.Scheme.overDiagonalAction`
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.obstructionCocycle`,
  `TauCeti.AlgebraicGeometry.EquivariantPicard.dolgachevObstruction`,
  `TauCeti.AlgebraicGeometry.EquivariantPicard.range_forgetToFixedHom_eq_ker_dolgachevObstruction`,
  `TauCeti.AlgebraicGeometry.EquivariantPicard.mulExact_forgetToFixedHom_dolgachevObstruction`,
  `TauCeti.AlgebraicGeometry.EquivariantPicard.dolgachevExactSequence`,
  `TauCeti.AlgebraicGeometry.EquivariantPicard.fixedPicardPullbackHom`,
  `TauCeti.AlgebraicGeometry.EquivariantPicard.pullback_mem_fixedPicardSubgroup_of_equivariant`,
  `TauCeti.AlgebraicGeometry.EquivariantPicard.dolgachevObstruction_pullback`
* `TauCeti.AlgebraicGeometry.LineBundleClass.boxProdHom`,
  `TauCeti.AlgebraicGeometry.EquivariantPicard.fixedPicardBoxProdHom`,
  `TauCeti.AlgebraicGeometry.EquivariantPicard.boxProdHom`,
  `TauCeti.AlgebraicGeometry.EquivariantPicard.dolgachevObstruction_boxProd`,
  `TauCeti.AlgebraicGeometry.EquivariantPicard.mem_range_forgetToFixedHom_boxProd_iff`,
  `TauCeti.AlgebraicGeometry.EquivariantPicard.exists_partner_boxProd_linearizable`,
  `TauCeti.AlgebraicGeometry.EquivariantPicard.exists_partner_boxProd_linearizable_of_surjective`,
  `TauCeti.AlgebraicGeometry.EquivariantPicard.forgetToFixedHom_mul_cocycleH1Hom`,
  `TauCeti.AlgebraicGeometry.EquivariantPicard.forgetToFixedHom_mul_ofCharacter`,
  `TauCeti.AlgebraicGeometry.EquivariantPicard.nontrivial_mulH2_specRat`,
  `TauCeti.AlgebraicGeometry.EquivariantPicard.existsUnique_cocycleH1_mul_eq_of_forgetToFixedHom_eq`
-/

public section

open CategoryTheory Limits MonoidalCategory Functor.OplaxMonoidal Opposite TopologicalSpace
open AlgebraicGeometry TauCeti.AlgebraicGeometry

/-! ### Multiplicative $2$-Cocycles, $2$-Coboundaries, and $H^2(G, M)$ -/

namespace groupCohomology

section MulTwoCocycle

universe v u w z
variable (G : Type v) (M : Type u) [Group G] [CommGroup M] [MulDistribMulAction G M]

/-- Bundled multiplicative $2$-cocycles $Z^2(G, M)$ satisfying
$c(g h, j) c(g, h) = (g \cdot c(h, j)) c(g, h j)$. -/
@[ext] structure MulTwoCocycle where
  /-- Underlying map $G \times G \to M$. -/
  toFun : G × G → M
  /-- Inhomogeneous multiplicative $2$-cocycle identity. -/
  map_mul_cocycle' : IsMulCocycle₂ toFun

variable {G M}

/-- `FunLike` coercion from `MulTwoCocycle G M` to functions `G × G → M`. -/
instance instFunLikeMulTwoCocycle : FunLike (MulTwoCocycle G M) (G × G) M :=
  ⟨MulTwoCocycle.toFun, fun f g h ↦ by cases f; cases g; congr⟩

/-- Coercing a constructed `MulTwoCocycle` recovers its underlying function `G × G → M`. -/
@[simp, grind =] theorem MulTwoCocycle.coe_mk (f : G × G → M) (hf : IsMulCocycle₂ f) :
    ((⟨f, hf⟩ : MulTwoCocycle G M) : G × G → M) = f := rfl

/-- Every `c : MulTwoCocycle G M` satisfies `IsMulCocycle₂ c`. -/
theorem MulTwoCocycle.isMulCocycle₂ (c : MulTwoCocycle G M) : IsMulCocycle₂ (c : G × G → M) :=
  c.map_mul_cocycle'

/-- Multiplicative $2$-cocycle identity $c(g h, j) c(g, h) = (g \cdot c(h, j)) c(g, h j)$. -/
theorem MulTwoCocycle.map_mul_left (c : MulTwoCocycle G M) (g h j : G) :
    c (g * h, j) * c (g, h) = g • c (h, j) * c (g, h * j) := c.isMulCocycle₂ g h j

/-- Left identity normalization $c(1, g) = c(1, 1)$ for a multiplicative $2$-cocycle. -/
theorem MulTwoCocycle.map_one_left (c : MulTwoCocycle G M) (g : G) : c (1, g) = c (1, 1) :=
  map_one_fst_of_isMulCocycle₂ c.isMulCocycle₂ g

/-- Right identity normalization $c(g, 1) = g \cdot c(1, 1)$ for a multiplicative $2$-cocycle. -/
theorem MulTwoCocycle.map_one_right (c : MulTwoCocycle G M) (g : G) : c (g, 1) = g • c (1, 1) :=
  map_one_snd_of_isMulCocycle₂ c.isMulCocycle₂ g

/-- Pointwise commutative group structure on $Z^2(G, M)$. -/
instance instCommGroupMulTwoCocycle : CommGroup (MulTwoCocycle G M) where
  mul c₁ c₂ := ⟨fun p ↦ c₁ p * c₂ p, fun g h j ↦ by
    dsimp only; rw [mul_mul_mul_comm, c₁.isMulCocycle₂ g h j, c₂.isMulCocycle₂ g h j,
      smul_mul']; ac_rfl⟩
  one := ⟨fun _ ↦ 1, fun _ _ _ ↦ by simp⟩
  inv c := ⟨fun p ↦ (c p)⁻¹, fun g h j ↦ by
    dsimp only; rw [smul_inv', ← mul_inv, ← mul_inv, c.isMulCocycle₂ g h j]⟩
  div c₁ c₂ := ⟨fun p ↦ c₁ p / c₂ p, fun g h j ↦ by
    dsimp only; rw [smul_div', div_mul_div_comm, div_mul_div_comm, c₁.isMulCocycle₂ g h j,
      c₂.isMulCocycle₂ g h j]⟩
  mul_assoc _ _ _ := DFunLike.ext _ _ fun _ ↦ mul_assoc _ _ _
  one_mul _ := DFunLike.ext _ _ fun _ ↦ one_mul _
  mul_one _ := DFunLike.ext _ _ fun _ ↦ mul_one _
  inv_mul_cancel _ := DFunLike.ext _ _ fun _ ↦ inv_mul_cancel _
  div_eq_mul_inv _ _ := DFunLike.ext _ _ fun _ ↦ div_eq_mul_inv _ _
  mul_comm _ _ := DFunLike.ext _ _ fun _ ↦ mul_comm _ _

/-- The identity multiplicative $2$-cocycle evaluates to `1` everywhere. -/
@[simp, grind =] theorem MulTwoCocycle.one_apply (p : G × G) : (1 : MulTwoCocycle G M) p = 1 := rfl

/-- Pointwise evaluation of the product of two multiplicative $2$-cocycles. -/
@[simp, grind =] theorem MulTwoCocycle.mul_apply (c₁ c₂ : MulTwoCocycle G M) (p : G × G) :
    (c₁ * c₂) p = c₁ p * c₂ p := rfl

/-- Pointwise evaluation of the inverse of a multiplicative $2$-cocycle. -/
@[simp, grind =] theorem MulTwoCocycle.inv_apply (c : MulTwoCocycle G M) (p : G × G) :
    c⁻¹ p = (c p)⁻¹ := rfl

/-- Pointwise evaluation of the quotient of two multiplicative $2$-cocycles. -/
@[simp, grind =] theorem MulTwoCocycle.div_apply (c₁ c₂ : MulTwoCocycle G M) (p : G × G) :
    (c₁ / c₂) p = c₁ p / c₂ p := rfl

variable (G M) in
/-- Principal $2$-coboundary homomorphism $(G \to M) \to Z^2(G, M)$ sending $x$ to
$(g, h) \mapsto (g \cdot x(h)) / x(g h) \cdot x(g)$. -/
def mulTwoCoboundaryHom : (G → M) →* MulTwoCocycle G M where
  toFun x :=
    { toFun p := p.1 • x p.2 / x (p.1 * p.2) * x p.1
      map_mul_cocycle' g h j := by
        dsimp only
        simp only [mul_smul, smul_mul', smul_inv', div_eq_mul_inv, mul_assoc]
        have h1 : x (g * h) * (g • x h * ((x (g * h))⁻¹ * x g)) = g • x h * x g := by
          calc x (g * h) * (g • x h * ((x (g * h))⁻¹ * x g))
              = g • x h * x g * (x (g * h) * (x (g * h))⁻¹) := by ac_rfl
            _ = g • x h * x g := by rw [mul_inv_cancel, mul_one]
        have h2 : (g • x (h * j))⁻¹ * (g • x h * (g • x (h * j) * ((x (g * (h * j)))⁻¹ * x g))) =
            (x (g * (h * j)))⁻¹ * (g • x h * x g) := by
          calc (g • x (h * j))⁻¹ * (g • x h * (g • x (h * j) * ((x (g * (h * j)))⁻¹ * x g)))
              = (x (g * (h * j)))⁻¹ * (g • x h * x g) * ((g • x (h * j))⁻¹ * g • x (h * j)) := by
                ac_rfl
            _ = (x (g * (h * j)))⁻¹ * (g • x h * x g) := by rw [inv_mul_cancel, mul_one]
        rw [h1, h2] }
  map_one' := DFunLike.ext _ _ fun _ ↦ by simp
  map_mul' x y := DFunLike.ext _ _ fun p ↦ by
    change p.1 • (x p.2 * y p.2) / (x (p.1 * p.2) * y (p.1 * p.2)) * (x p.1 * y p.1) =
      (p.1 • x p.2 / x (p.1 * p.2) * x p.1) * (p.1 • y p.2 / y (p.1 * p.2) * y p.1)
    rw [smul_mul', div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ac_rfl

/-- Definitional unfolding of `mulTwoCoboundaryHom G M` as a function `G × G → M`. -/
theorem mulTwoCoboundaryHom_def (x : G → M) :
    (mulTwoCoboundaryHom G M x : G × G → M) = fun p ↦ p.1 • x p.2 / x (p.1 * p.2) * x p.1 := by rfl

/-- Pointwise formula for the principal $2$-coboundary `mulTwoCoboundaryHom G M x (g, h)`. -/
@[simp, grind =] theorem mulTwoCoboundaryHom_apply (x : G → M) (g h : G) :
    mulTwoCoboundaryHom G M x (g, h) = g • x h / x (g * h) * x g := by rfl

variable (G M) in
/-- Subgroup $B^2(G, M) \le Z^2(G, M)$ of multiplicative $2$-coboundaries. -/
def mulTwoCoboundarySubgroup : Subgroup (MulTwoCocycle G M) := (mulTwoCoboundaryHom G M).range

/-- Definitional equality identifying `mulTwoCoboundarySubgroup G M` with the range of $d^1$. -/
theorem mulTwoCoboundarySubgroup_def :
    mulTwoCoboundarySubgroup G M = (mulTwoCoboundaryHom G M).range := by rfl

/-- A $2$-cocycle lies in `mulTwoCoboundarySubgroup G M` iff it satisfies `IsMulCoboundary₂`. -/
@[simp, grind =] theorem mem_mulTwoCoboundarySubgroup_iff {c : MulTwoCocycle G M} :
    c ∈ mulTwoCoboundarySubgroup G M ↔ IsMulCoboundary₂ (c : G × G → M) := by
  rw [mulTwoCoboundarySubgroup_def]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, fun g h ↦ by rw [← hx, mulTwoCoboundaryHom_apply]⟩,
    fun ⟨x, hx⟩ ↦ ⟨x, DFunLike.ext _ _ fun ⟨g, h⟩ ↦
      (mulTwoCoboundaryHom_apply x g h).trans (hx g h)⟩⟩

variable (G M) in
/-- Universe-polymorphic multiplicative second group cohomology
$H^2(G, M) = Z^2(G, M) / B^2(G, M)$. -/
abbrev MulH2 : Type (max u v) := MulTwoCocycle G M ⧸ mulTwoCoboundarySubgroup G M

variable (G M) in
/-- Quotient homomorphism $Z^2(G, M) \to H^2(G, M)$. -/
def MulH2.mk : MulTwoCocycle G M →* MulH2 G M := QuotientGroup.mk' (mulTwoCoboundarySubgroup G M)

/-- Definitional unfolding of `MulH2.mk G M` as `QuotientGroup.mk'`. -/
theorem MulH2.mk_def : MulH2.mk G M = QuotientGroup.mk' (mulTwoCoboundarySubgroup G M) := by rfl

/-- Surjectivity of `MulH2.mk G M`. -/
theorem MulH2.mk_surjective : Function.Surjective (MulH2.mk G M) := QuotientGroup.mk'_surjective _

/-- A $2$-cocycle maps to `1` in `MulH2 G M` iff it is a multiplicative $2$-coboundary. -/
@[simp, grind =] theorem MulH2.mk_eq_one_iff {c : MulTwoCocycle G M} :
    MulH2.mk G M c = 1 ↔ IsMulCoboundary₂ (c : G × G → M) :=
  (QuotientGroup.eq_one_iff c).trans mem_mulTwoCoboundarySubgroup_iff

/-- Two $2$-cocycles define equal classes in `MulH2 G M` iff their ratio is a $2$-coboundary. -/
theorem MulH2.mk_eq_mk_iff {c₁ c₂ : MulTwoCocycle G M} :
    MulH2.mk G M c₁ = MulH2.mk G M c₂ ↔
      IsMulCoboundary₂ ((c₁ / c₂ : MulTwoCocycle G M) : G × G → M) := by
  rw [← div_eq_one, ← map_div, MulH2.mk_eq_one_iff]

section Functoriality

variable {M₁ : Type u} {M₂ : Type w} {M₃ : Type z}
variable [CommGroup M₁] [CommGroup M₂] [CommGroup M₃]
variable [MulDistribMulAction G M₁] [MulDistribMulAction G M₂] [MulDistribMulAction G M₃]

/-- Pushforward of multiplicative $2$-cocycles along a $G$-equivariant homomorphism. -/
def MulTwoCocycle.map (f : M₁ →* M₂) (hf : ∀ (g : G) (m : M₁), f (g • m) = g • f m) :
    MulTwoCocycle G M₁ →* MulTwoCocycle G M₂ where
  toFun c := ⟨fun p ↦ f (c p), fun g h j ↦ by
    dsimp only; rw [← map_mul, c.isMulCocycle₂ g h j, map_mul, hf g]⟩
  map_one' := DFunLike.ext _ _ fun _ ↦ map_one f
  map_mul' _ _ := DFunLike.ext _ _ fun _ ↦ map_mul f _ _

/-- Pointwise evaluation of `MulTwoCocycle.map f hf c`. -/
@[simp, grind =] theorem MulTwoCocycle.map_apply (f : M₁ →* M₂)
    (hf : ∀ (g : G) (m : M₁), f (g • m) = g • f m) (c : MulTwoCocycle G M₁) (p : G × G) :
    MulTwoCocycle.map f hf c p = f (c p) := by rfl

/-- Induced homomorphism $H^2(G, M_1) \to H^2(G, M_2)$ along a $G$-equivariant homomorphism. -/
def MulH2.map (f : M₁ →* M₂) (hf : ∀ (g : G) (m : M₁), f (g • m) = g • f m) :
    MulH2 G M₁ →* MulH2 G M₂ :=
  QuotientGroup.lift (mulTwoCoboundarySubgroup G M₁)
    ((MulH2.mk G M₂).comp (MulTwoCocycle.map f hf)) fun c hc ↦ by
      obtain ⟨x, hx⟩ := mem_mulTwoCoboundarySubgroup_iff.mp hc
      refine (MulH2.mk_eq_one_iff (G := G) (M := M₂)).mpr ⟨fun g ↦ f (x g), fun g h ↦ ?_⟩
      change g • f (x h) / f (x (g * h)) * f (x g) = f (c (g, h))
      rw [← hf g, ← map_div, ← map_mul, hx g h]

/-- Evaluation of `MulH2.map f hf` on a $2$-cocycle class `MulH2.mk G M₁ c`. -/
@[simp, grind =] theorem MulH2.map_mk (f : M₁ →* M₂)
    (hf : ∀ (g : G) (m : M₁), f (g • m) = g • f m) (c : MulTwoCocycle G M₁) :
    MulH2.map f hf (MulH2.mk G M₁ c) = MulH2.mk G M₂ (MulTwoCocycle.map f hf c) := by rfl

/-- Functoriality of `MulH2.map` on the identity homomorphism `MonoidHom.id M₁`. -/
@[simp] theorem MulH2.map_id :
    MulH2.map (G := G) (MonoidHom.id M₁) (fun _ _ ↦ rfl) = MonoidHom.id (MulH2 G M₁) := by
  ext c; rfl

/-- Functoriality of `MulH2.map` with respect to composition. -/
theorem MulH2.map_comp (f : M₁ →* M₂) (hf : ∀ (g : G) (m : M₁), f (g • m) = g • f m)
    (e : M₂ →* M₃) (he : ∀ (g : G) (m : M₂), e (g • m) = g • e m) :
    (MulH2.map e he).comp (MulH2.map f hf) =
      MulH2.map (e.comp f) (fun g m ↦ by simp [hf g m, he g]) := by
  ext c; rfl

end Functoriality

end MulTwoCocycle

section MulH2Bridge

variable (G M : Type) [Group G] [CommGroup M] [MulDistribMulAction G M]

private noncomputable def mulTwoCocycleToH2Hom :
    MulTwoCocycle G M →* Multiplicative (H2 (Rep.ofMulDistribMulAction G M)) where
  toFun c := Multiplicative.ofAdd
    (H2π (Rep.ofMulDistribMulAction G M) (cocyclesOfIsMulCocycle₂ c.isMulCocycle₂))
  map_one' := by
    have h0 : cocyclesOfIsMulCocycle₂ (1 : MulTwoCocycle G M).isMulCocycle₂ = 0 := by
      ext g h; change Additive.ofMul ((1 : MulTwoCocycle G M) (g, h)) = 0; simp
    rw [h0, map_zero, ofAdd_zero]
  map_mul' c₁ c₂ := by
    have hm : cocyclesOfIsMulCocycle₂ (c₁ * c₂).isMulCocycle₂ =
        cocyclesOfIsMulCocycle₂ c₁.isMulCocycle₂ + cocyclesOfIsMulCocycle₂ c₂.isMulCocycle₂ := by
      ext g h
      change Additive.ofMul ((c₁ * c₂) (g, h)) =
        Additive.ofMul (c₁ (g, h)) + Additive.ofMul (c₂ (g, h))
      rw [MulTwoCocycle.mul_apply, ofMul_mul]
    rw [hm, map_add, ofAdd_add]

private noncomputable def mulH2MulEquiv :
    MulH2 G M ≃* Multiplicative (H2 (Rep.ofMulDistribMulAction G M)) :=
  MulEquiv.ofBijective
    (QuotientGroup.lift (mulTwoCoboundarySubgroup G M) (mulTwoCocycleToH2Hom G M) fun _ hc ↦
      congrArg Multiplicative.ofAdd ((H2π_eq_zero_iff _).mpr
        (coboundariesOfIsMulCoboundary₂ (mem_mulTwoCoboundarySubgroup_iff.mp hc)).2))
    ⟨(injective_iff_map_eq_one _).mpr fun q ↦ QuotientGroup.induction_on q fun c hq ↦ by
        obtain ⟨x, hx⟩ := (H2π_eq_zero_iff (cocyclesOfIsMulCocycle₂ c.isMulCocycle₂)).mp
          (Multiplicative.ofAdd.injective hq)
        exact (QuotientGroup.eq_one_iff c).mpr
          (mem_mulTwoCoboundarySubgroup_iff.mpr
            ⟨fun g ↦ Additive.toMul (x g), fun g h ↦ congrFun hx (g, h)⟩),
      fun y ↦ by
        rw [← ofAdd_toAdd y]
        refine H2_induction_on y.toAdd fun c ↦
          ⟨MulH2.mk G M ⟨fun p ↦ Additive.toMul (c p),
            isMulCocycle₂_of_mem_cocycles₂ (M := M) c c.2⟩,
            congrArg Multiplicative.ofAdd <| congrArg (H2π _) (by ext; rfl)⟩⟩

/-- Canonical additive isomorphism identifying `Additive (MulH2 G M)` with Mathlib's
`groupCohomology.H2 (Rep.ofMulDistribMulAction G M)` when `G` and `M` share universe `0`. -/
noncomputable def mulH2AddEquivH2 :
    Additive (MulH2 G M) ≃+ H2 (Rep.ofMulDistribMulAction G M) where
  toFun x := ((mulH2MulEquiv G M) x.toMul).toAdd
  invFun y := Additive.ofMul ((mulH2MulEquiv G M).symm (Multiplicative.ofAdd y))
  left_inv x := congrArg Additive.ofMul ((mulH2MulEquiv G M).symm_apply_apply x.toMul)
  right_inv y := congrArg Multiplicative.toAdd
    ((mulH2MulEquiv G M).apply_symm_apply (Multiplicative.ofAdd y))
  map_add' x₁ x₂ := congrArg Multiplicative.toAdd
    ((mulH2MulEquiv G M).map_mul x₁.toMul x₂.toMul)

/-- Evaluation of `mulH2AddEquivH2 G M` on the class of a multiplicative $2$-cocycle `c`. -/
@[simp, grind =] theorem mulH2AddEquivH2_apply_mk (c : MulTwoCocycle G M) :
    mulH2AddEquivH2 G M (Additive.ofMul (MulH2.mk G M c)) =
      H2π (Rep.ofMulDistribMulAction G M) (cocyclesOfIsMulCocycle₂ c.isMulCocycle₂) := by rfl

/-- Evaluation of `(mulH2AddEquivH2 G M).symm` on an additive $2$-cocycle class `H2π _ x`. -/
@[simp, grind =] theorem mulH2AddEquivH2_symm_apply_H2π
    (x : cocycles₂ (Rep.ofMulDistribMulAction G M)) :
    (mulH2AddEquivH2 G M).symm (H2π (Rep.ofMulDistribMulAction G M) x) =
      Additive.ofMul (MulH2.mk G M
        ⟨fun p ↦ Additive.toMul (x p), isMulCocycle₂_of_mem_cocycles₂ (M := M) x x.2⟩) := by
  apply (mulH2AddEquivH2 G M).injective
  rw [AddEquiv.apply_symm_apply, mulH2AddEquivH2_apply_mk]
  exact congrArg (H2π _) (by ext; rfl)

end MulH2Bridge

section NontrivialWitness

universe v u

/-- Trivial multiplicative action of any group $G$ on a commutative group $M$. -/
@[instance_reducible]
def trivialMulDistribMulAction (G : Type v) (M : Type u) [Group G] [CommGroup M] :
    MulDistribMulAction G M where
  smul _ m := m; one_smul _ := rfl; mul_smul _ _ _ := rfl; smul_one _ := rfl; smul_mul _ _ _ := rfl

/-- Domain-authentic non-vacuity witness: $H^2(\mathbb{Z}/2\mathbb{Z}, \mathbb{Q}^\times)$ is
nontrivial (with trivial action), witnessed by the $(-1)$-cocycle since $-1$ is not a square in
$\mathbb{Q}^\times$. -/
theorem nontrivial_mulH2_zmodTwo_ratUnits :
    let _ := trivialMulDistribMulAction (Multiplicative (ZMod 2)) ℚˣ
    Nontrivial (MulH2 (Multiplicative (ZMod 2)) ℚˣ) := by
  dsimp only; let _ := trivialMulDistribMulAction (Multiplicative (ZMod 2)) ℚˣ
  let c : MulTwoCocycle (Multiplicative (ZMod 2)) ℚˣ :=
    { toFun p := if p.1.toAdd = 1 ∧ p.2.toAdd = 1 then -1 else 1
      map_mul_cocycle' g h j := by
        change (if (g.toAdd + h.toAdd = 1 ∧ j.toAdd = 1) then (-1 : ℚˣ) else 1) *
            (if (g.toAdd = 1 ∧ h.toAdd = 1) then -1 else 1) =
          (if (h.toAdd = 1 ∧ j.toAdd = 1) then -1 else 1) *
            (if (g.toAdd = 1 ∧ h.toAdd + j.toAdd = 1) then -1 else 1)
        rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) g.toAdd with hg | hg <;>
          rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) h.toAdd with hh | hh <;>
          rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) j.toAdd with hj | hj <;>
          simp [hg, hh, hj] }
  refine ⟨⟨MulH2.mk _ _ c, 1, fun h1 ↦ ?_⟩⟩
  obtain ⟨x, hx⟩ := (MulH2.mk_eq_one_iff (c := c)).mp h1
  have hx0 : x 1 = 1 := by
    have h00 := hx 1 1; change x 1 / x (1 * 1) * x 1 = c (1, 1) at h00
    have hc00 : c (1, 1) = 1 := by
      change (if (0 : ZMod 2) = 1 ∧ (0 : ZMod 2) = 1 then (-1 : ℚˣ) else 1) = 1; simp
    simpa [hc00] using h00
  let s : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have h11 := hx s s; change x s / x (s * s) * x s = c (s, s) at h11
  have hss : s * s = 1 := by
    change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = Multiplicative.ofAdd 0; rfl
  have hcss : c (s, s) = -1 := by
    change (if (1 : ZMod 2) = 1 ∧ (1 : ZMod 2) = 1 then (-1 : ℚˣ) else 1) = -1; simp
  rw [hss, hx0, div_one, hcss] at h11
  have hq : (x s : ℚ) * (x s : ℚ) = -1 := by simpa using congrArg (Units.val : ℚˣ → ℚ) h11
  linarith [mul_self_nonneg (x s : ℚ)]

end NontrivialWitness

end groupCohomology

/-! ### Global Unit Scaling on Tensor Products, Pullback on $H^2$, and Diagonal Actions -/

namespace AlgebraicGeometry.Scheme

section TensorGlobalUnits

universe u
variable {X : Scheme.{u}}

/-- Tensoring global-function scalings on two $\mathcal{O}_X$-modules equals global-function
scaling by the product on their tensor product. -/
theorem Modules.globalSectionsSmul_tensorHom (M N : X.Modules) (r s : Γ(X, ⊤)) :
    M.globalSectionsSmul r ⊗ₘ N.globalSectionsSmul s = (M ⊗ N).globalSectionsSmul (r * s) := by
  have hL : M ◁ N.globalSectionsSmul s = (M ⊗ N).globalSectionsSmul s := by
    apply MonoidalClosed.curry_injective
    rw [← Category.comp_id (M ◁ N.globalSectionsSmul s), MonoidalClosed.curry_natural_left,
      Scheme.Modules.globalSectionsSmul_naturality, ← Scheme.Modules.ihom_map_globalSectionsSmul,
      ← MonoidalClosed.curry_natural_right, Category.id_comp]
  have hR : M.globalSectionsSmul r ▷ N = (M ⊗ N).globalSectionsSmul r := by
    apply MonoidalClosed.curry_injective
    rw [← Category.comp_id (M.globalSectionsSmul r ▷ N), ← MonoidalClosed.curry_pre_app,
      Scheme.Modules.pre_globalSectionsSmul, ← MonoidalClosed.curry_natural_right, Category.id_comp]
  rw [tensorHom_def, hR, hL, ← Scheme.Modules.globalSectionsSmul_mul, mul_comm]

end TensorGlobalUnits

section GlobalUnitsPullback

universe u v
variable {X Y : Scheme.{u}} {G : Type v} [Group G]

/-- Pullback homomorphism $\Gamma(X, \mathcal{O}_X)^\times \to \Gamma(Y, \mathcal{O}_Y)^\times$
on global regular units induced by $f \colon Y \to X$. -/
noncomputable def globalUnitsPullbackHom (f : Y ⟶ X) : Γ(X, ⊤)ˣ →* Γ(Y, ⊤)ˣ :=
  Units.map f.appTop.hom.toMonoidHom

/-- Definitional unfolding of `globalUnitsPullbackHom f` via `Units.map`. -/
theorem globalUnitsPullbackHom_def (f : Y ⟶ X) :
    globalUnitsPullbackHom f = Units.map f.appTop.hom.toMonoidHom := by rfl

/-- Underlying global regular function of `globalUnitsPullbackHom f u`. -/
@[simp, grind =] theorem globalUnitsPullbackHom_val (f : Y ⟶ X) (u : Γ(X, ⊤)ˣ) :
    ((globalUnitsPullbackHom f u : Γ(Y, ⊤)ˣ) : Γ(Y, ⊤)) = f.appTop u := by rfl

/-- Equivariance of `globalUnitsPullbackHom f` for a $G$-equivariant morphism $f \colon Y \to X$.
-/
theorem globalUnitsPullbackHom_smul {σ : G →* Aut X} {σY : G →* Aut Y} (f : Y ⟶ X)
    (hf : ∀ g : G, (σY g).asIso.hom ≫ f = f ≫ (σ g).asIso.hom) (g : G) (u : Γ(X, ⊤)ˣ) :
    let _ := Scheme.globalUnitsMulDistribMulAction σ
    let _ := Scheme.globalUnitsMulDistribMulAction σY
    globalUnitsPullbackHom f (g • u) = g • globalUnitsPullbackHom f u := by
  dsimp only; let _ := Scheme.globalUnitsMulDistribMulAction σ
  let _ := Scheme.globalUnitsMulDistribMulAction σY
  ext; rw [globalUnitsPullbackHom_val, Scheme.globalUnitsMulDistribMulAction_smul_val,
    Scheme.globalUnitsMulDistribMulAction_smul_val, globalUnitsPullbackHom_val]
  have htop := congrArg Scheme.Hom.appTop (hf g⁻¹)
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at htop
  exact (ConcreteCategory.congr_hom htop u).symm

/-- Contravariant homomorphism $H^2(G, \Gamma(X, \mathcal{O}_X)^\times) \to
H^2(G, \Gamma(Y, \mathcal{O}_Y)^\times)$ induced by a $G$-equivariant morphism $f \colon Y \to X$.
-/
noncomputable def globalUnitsH2PullbackHom {σ : G →* Aut X} {σY : G →* Aut Y} (f : Y ⟶ X)
    (hf : ∀ g : G, (σY g).asIso.hom ≫ f = f ≫ (σ g).asIso.hom) :
    let _ := Scheme.globalUnitsMulDistribMulAction σ
    let _ := Scheme.globalUnitsMulDistribMulAction σY
    groupCohomology.MulH2 G Γ(X, ⊤)ˣ →* groupCohomology.MulH2 G Γ(Y, ⊤)ˣ :=
  let _ := Scheme.globalUnitsMulDistribMulAction σ
  let _ := Scheme.globalUnitsMulDistribMulAction σY
  groupCohomology.MulH2.map (globalUnitsPullbackHom f) (globalUnitsPullbackHom_smul f hf)

/-- Evaluation of `globalUnitsH2PullbackHom f hf` on a $2$-cocycle class in $H^2$. -/
@[simp] theorem globalUnitsH2PullbackHom_mk {σ : G →* Aut X} {σY : G →* Aut Y}
    (f : Y ⟶ X) (hf : ∀ g : G, (σY g).asIso.hom ≫ f = f ≫ (σ g).asIso.hom)
    (c : let _ := Scheme.globalUnitsMulDistribMulAction σ
      groupCohomology.MulTwoCocycle G Γ(X, ⊤)ˣ) :
    let _ := Scheme.globalUnitsMulDistribMulAction σ
    let _ := Scheme.globalUnitsMulDistribMulAction σY
    globalUnitsH2PullbackHom f hf (groupCohomology.MulH2.mk G Γ(X, ⊤)ˣ c) =
      groupCohomology.MulH2.mk G Γ(Y, ⊤)ˣ
        (groupCohomology.MulTwoCocycle.map (globalUnitsPullbackHom f)
          (globalUnitsPullbackHom_smul f hf) c) := by rfl

end GlobalUnitsPullback

section DiagonalAction

universe u v
variable {S X Y : Scheme.{u}} {G : Type v} [Group G]

/-- **Canonical diagonal group action on a scheme fiber product**: given actions `σX : G →* Aut X`
and `σY : G →* Aut Y` preserving `f : X ⟶ S` and `d : Y ⟶ S`, `diagonalAction` is the induced
diagonal action `G →* Aut (Limits.pullback f d)` on the fiber product `X ×_S Y`. -/
noncomputable def diagonalAction {f : X ⟶ S} {d : Y ⟶ S}
    (σX : G →* Aut X) (σY : G →* Aut Y)
    (hσX : ∀ g : G, (σX g).asIso.hom ≫ f = f)
    (hσY : ∀ g : G, (σY g).asIso.hom ≫ d = d) :
    G →* Aut (Limits.pullback f d) where
  toFun g := Aut.of
    { hom := Limits.pullback.map f d f d
        (σX g).asIso.hom (σY g).asIso.hom (𝟙 S) (by simp [hσX g]) (by simp [hσY g])
      inv := Limits.pullback.map f d f d
        (σX g).asIso.inv (σY g).asIso.inv (𝟙 S)
        (by rw [Category.comp_id, ← cancel_epi (σX g).asIso.hom, Iso.hom_inv_id_assoc, hσX g])
        (by rw [Category.comp_id, ← cancel_epi (σY g).asIso.hom, Iso.hom_inv_id_assoc, hσY g])
      hom_inv_id := by apply Limits.pullback.hom_ext <;> simp
      inv_hom_id := by apply Limits.pullback.hom_ext <;> simp }
  map_one' := by
    apply Aut.ext; apply Iso.ext; apply Limits.pullback.hom_ext <;> simp
  map_mul' g h := by
    apply Aut.ext; apply Iso.ext; apply Limits.pullback.hom_ext <;> simp

/-- First-projection equivariance of `Scheme.diagonalAction`. -/
@[reassoc (attr := simp)]
theorem diagonalAction_comp_fst {f : X ⟶ S} {d : Y ⟶ S}
    (σX : G →* Aut X) (σY : G →* Aut Y)
    (hσX : ∀ g : G, (σX g).asIso.hom ≫ f = f)
    (hσY : ∀ g : G, (σY g).asIso.hom ≫ d = d) (g : G) :
    (diagonalAction σX σY hσX hσY g).asIso.hom ≫ Limits.pullback.fst f d =
      Limits.pullback.fst f d ≫ (σX g).asIso.hom := by
  dsimp only [diagonalAction]; exact Limits.pullback.lift_fst _ _ _

/-- Second-projection equivariance of `Scheme.diagonalAction`. -/
@[reassoc (attr := simp)]
theorem diagonalAction_comp_snd {f : X ⟶ S} {d : Y ⟶ S}
    (σX : G →* Aut X) (σY : G →* Aut Y)
    (hσX : ∀ g : G, (σX g).asIso.hom ≫ f = f)
    (hσY : ∀ g : G, (σY g).asIso.hom ≫ d = d) (g : G) :
    (diagonalAction σX σY hσX hσY g).asIso.hom ≫ Limits.pullback.snd f d =
      Limits.pullback.snd f d ≫ (σY g).asIso.hom := by
  dsimp only [diagonalAction]; exact Limits.pullback.lift_snd _ _ _

variable [Scheme.Over X S] [Scheme.Over Y S]
variable (σX : G →* Aut X) (σY : G →* Aut Y)
variable (hσX : ∀ g : G, (σX g).asIso.hom ≫ (X ↘ S) = (X ↘ S))
variable (hσY : ∀ g : G, (σY g).asIso.hom ≫ (Y ↘ S) = (Y ↘ S))

/-- Specialization of `Scheme.diagonalAction` to `Scheme.Over` structure morphisms `X ↘ S` and
`Y ↘ S`. -/
noncomputable abbrev overDiagonalAction : G →* Aut (Limits.pullback (X ↘ S) (Y ↘ S)) :=
  diagonalAction σX σY hσX hσY

/-- The first projection $X \times_S Y \to X$ is $G$-equivariant for `overDiagonalAction`. -/
theorem overDiagonalAction_comp_fst (g : G) :
    (overDiagonalAction σX σY hσX hσY g).asIso.hom ≫ Limits.pullback.fst (X ↘ S) (Y ↘ S) =
      Limits.pullback.fst (X ↘ S) (Y ↘ S) ≫ (σX g).asIso.hom :=
  diagonalAction_comp_fst σX σY hσX hσY g

/-- The second projection $X \times_S Y \to Y$ is $G$-equivariant for `overDiagonalAction`. -/
theorem overDiagonalAction_comp_snd (g : G) :
    (overDiagonalAction σX σY hσX hσY g).asIso.hom ≫ Limits.pullback.snd (X ↘ S) (Y ↘ S) =
      Limits.pullback.snd (X ↘ S) (Y ↘ S) ≫ (σY g).asIso.hom :=
  diagonalAction_comp_snd σX σY hσX hσY g

end DiagonalAction

end AlgebraicGeometry.Scheme

/-! ### Dolgachev's Obstruction Homomorphism and the 4-Term Exact Sequence -/

namespace TauCeti.AlgebraicGeometry

section DolgachevObstruction

universe u v
variable {X Y : Scheme.{u}} {G : Type v} [Group G]

private lemma pullbackCongr_hom_app_eqToHom {Z W : Scheme.{u}} {f g : Z ⟶ W} (h : f = g)
    (M : W.Modules) : (Scheme.Modules.pullbackCongr h).hom.app M = eqToHom (by rw [h]) := by
  subst h; simp [Scheme.Modules.pullbackCongr]

private noncomputable def pullbackMulIso (σ : G →* Aut X) (M : X.Modules) (a b : G) :
    (Scheme.Modules.pullback (σ (a * b)).asIso.hom).obj M ≅
      (Scheme.Modules.pullback (σ b).asIso.hom).obj
        ((Scheme.Modules.pullback (σ a).asIso.hom).obj M) :=
  (Scheme.Modules.pullbackCongr
    (by rw [map_mul, Aut.mul_asIso]; rfl :
      (σ (a * b)).asIso.hom = (σ b).asIso.hom ≫ (σ a).asIso.hom)).app M ≪≫
    ((Scheme.Modules.pullbackComp (σ b).asIso.hom (σ a).asIso.hom).app M).symm

private lemma pullbackMulIso_naturality (σ : G →* Aut X) {M N : X.Modules} (f : M ⟶ N) (a b : G) :
    (pullbackMulIso σ M a b).hom ≫
        (Scheme.Modules.pullback (σ b).asIso.hom).map
          ((Scheme.Modules.pullback (σ a).asIso.hom).map f) =
      (Scheme.Modules.pullback (σ (a * b)).asIso.hom).map f ≫ (pullbackMulIso σ N a b).hom := by
  dsimp only [pullbackMulIso, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv]
  have h1 := (Scheme.Modules.pullbackComp (σ b).asIso.hom (σ a).asIso.hom).inv.naturality f
  dsimp only [Functor.comp_map] at h1
  have h2 := (Scheme.Modules.pullbackCongr
    (by rw [map_mul, Aut.mul_asIso]; rfl :
      (σ (a * b)).asIso.hom = (σ b).asIso.hom ≫ (σ a).asIso.hom)).hom.naturality f
  rw [Category.assoc, ← h1, ← reassoc_of% h2]

private lemma pullbackMulIso_assoc (σ : G →* Aut X) (M : X.Modules) (a b c : G) :
    (pullbackMulIso σ M (a * b) c).hom ≫
        (Scheme.Modules.pullback (σ c).asIso.hom).map (pullbackMulIso σ M a b).hom =
      (Scheme.Modules.pullbackCongr
        (by rw [mul_assoc] : (σ ((a * b) * c)).asIso.hom = (σ (a * (b * c))).asIso.hom)).hom.app M ≫
        (pullbackMulIso σ M a (b * c)).hom ≫
        (pullbackMulIso σ ((Scheme.Modules.pullback (σ a).asIso.hom).obj M) b c).hom := by
  have hab : (σ (a * b)).asIso.hom = (σ b).asIso.hom ≫ (σ a).asIso.hom := by
    rw [map_mul, Aut.mul_asIso]; rfl
  have hbc : (σ (b * c)).asIso.hom = (σ c).asIso.hom ≫ (σ b).asIso.hom := by
    rw [map_mul, Aut.mul_asIso]; rfl
  dsimp only [pullbackMulIso, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv]
  simp only [Functor.map_comp, Category.assoc]
  rw [Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app_assoc
        (σ c).asIso.hom hab M,
    Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app
      (σ c).asIso.hom (σ b).asIso.hom (σ a).asIso.hom M]
  have hcongr_comp : ∀ {f g : X ⟶ X} (p : f = g),
      eqToHom (by rw [p]) ≫ (Scheme.Modules.pullbackComp g (σ a).asIso.hom).inv.app M =
        (Scheme.Modules.pullbackComp f (σ a).asIso.hom).inv.app M ≫ eqToHom (by rw [p]) :=
    fun p ↦ by subst p; simp
  simp only [pullbackCongr_hom_app_eqToHom, eqToHom_trans_assoc]
  rw [← reassoc_of% (hcongr_comp hbc)]
  simp only [eqToHom_trans_assoc]

private lemma pullbackMulIso_one_one (σ : G →* Aut X) (M : X.Modules) :
    (pullbackMulIso σ M 1 1).hom ≫
        (Scheme.Modules.pullback (σ 1).asIso.hom).map
          ((Scheme.Modules.pullbackCongr
              (by rw [map_one, Aut.one_asIso]; rfl : (σ 1).asIso.hom = 𝟙 X)).hom.app M ≫
            (Scheme.Modules.pullbackId X).hom.app M) =
      (Scheme.Modules.pullbackCongr (by rw [mul_one])).hom.app M := by
  have h1 : (σ 1).asIso.hom = 𝟙 X := by rw [map_one, Aut.one_asIso]; rfl
  dsimp only [pullbackMulIso, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv]
  simp only [Functor.map_comp, Category.assoc]
  rw [Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app_assoc
        (σ 1).asIso.hom h1 M,
    Scheme.Modules.pseudofunctor_left_unitality_app]
  simp only [pullbackCongr_hom_app_eqToHom, eqToHom_trans]

private lemma eq_of_globalSectionsSmul_eq' {M : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M] {r s : Γ(X, ⊤)}
    (h : M.globalSectionsSmul r = M.globalSectionsSmul s) : r = s :=
  Scheme.Modules.globalSectionsAction_injective M
    (by rw [Scheme.Modules.globalSectionsAction_apply,
      Scheme.Modules.globalSectionsAction_apply, h])

private noncomputable def discrepancyScalar (σ : G →* Aut X) (L : InvertibleSheaf X)
    (φ : ∀ g : G, (Scheme.Modules.pullback (σ g).asIso.hom).obj L.obj ≅ L.obj) (a b : G) :
    Γ(X, ⊤)ˣ :=
  (Scheme.Modules.unitsGlobalSectionsMulEquivAut L.obj).symm
    (Aut.of ((φ (a * b)).symm ≪≫ pullbackMulIso σ L.obj a b ≪≫
      (Scheme.Modules.pullback (σ b).asIso.hom).mapIso (φ a) ≪≫ φ b))

private lemma discrepancyScalar_spec (σ : G →* Aut X) (L : InvertibleSheaf X)
    (φ : ∀ g : G, (Scheme.Modules.pullback (σ g).asIso.hom).obj L.obj ≅ L.obj) (a b : G) :
    (pullbackMulIso σ L.obj a b).hom ≫
        (Scheme.Modules.pullback (σ b).asIso.hom).map (φ a).hom ≫ (φ b).hom =
      (φ (a * b)).hom ≫ L.obj.globalSectionsSmul (discrepancyScalar σ L φ a b) := by
  have ha := Scheme.Modules.globalSectionsSmul_unitsGlobalSectionsMulEquivAut_symm L.obj
    (Aut.of ((φ (a * b)).symm ≪≫ pullbackMulIso σ L.obj a b ≪≫
      (Scheme.Modules.pullback (σ b).asIso.hom).mapIso (φ a) ≪≫ φ b))
  dsimp only [discrepancyScalar]; rw [ha]
  change _ = (φ (a * b)).hom ≫ ((φ (a * b)).inv ≫ (pullbackMulIso σ L.obj a b).hom ≫
    (Scheme.Modules.pullback (σ b).asIso.hom).map (φ a).hom ≫ (φ b).hom)
  rw [Iso.hom_inv_id_assoc]

private lemma discrepancyScalar_eq_of_spec (σ : G →* Aut X) (L : InvertibleSheaf X)
    (φ : ∀ g : G, (Scheme.Modules.pullback (σ g).asIso.hom).obj L.obj ≅ L.obj)
    (a b : G) (u : Γ(X, ⊤)ˣ)
    (h : (pullbackMulIso σ L.obj a b).hom ≫
        (Scheme.Modules.pullback (σ b).asIso.hom).map (φ a).hom ≫ (φ b).hom =
      (φ (a * b)).hom ≫ L.obj.globalSectionsSmul u) :
    discrepancyScalar σ L φ a b = u := by
  ext; exact eq_of_globalSectionsSmul_eq' ((cancel_epi (φ (a * b)).hom).mp
    ((discrepancyScalar_spec σ L φ a b).symm.trans h))

private lemma pullbackCongr_comp_iso (σ : G →* Aut X) {M : X.Modules}
    (φ : ∀ g : G, (Scheme.Modules.pullback (σ g).asIso.hom).obj M ≅ M) {g₁ g₂ : G} (hg : g₁ = g₂) :
    (Scheme.Modules.pullbackCongr (by rw [hg])).hom.app M ≫ (φ g₂).hom = (φ g₁).hom := by
  subst hg; simp [Scheme.Modules.pullbackCongr]

/-- The multiplicative $2$-cocycle in $Z^2\bigl(G, \Gamma(X, \mathcal{O}_X)^\times\bigr)$
measuring the failure of a family of isomorphisms
$\varphi_g \colon \sigma(g)^* \mathcal{L} \xrightarrow{\sim} \mathcal{L}$ to form a
$G$-linearization on an invertible sheaf $\mathcal{L}$. -/
noncomputable def InvertibleSheaf.obstructionCocycle (σ : G →* Aut X) (L : InvertibleSheaf X)
    (φ : ∀ g : G, (Scheme.Modules.pullback (σ g).asIso.hom).obj L.obj ≅ L.obj) :
    let _ := Scheme.globalUnitsMulDistribMulAction σ
    groupCohomology.MulTwoCocycle G Γ(X, ⊤)ˣ :=
  let _ := Scheme.globalUnitsMulDistribMulAction σ
  { toFun p := discrepancyScalar σ L φ p.2⁻¹ p.1⁻¹
    map_mul_cocycle' g h j := by
      dsimp only; let a := j⁻¹; let b := h⁻¹; let c := g⁻¹
      have hLHS : ((pullbackMulIso σ L.obj (a * b) c).hom ≫
          (Scheme.Modules.pullback (σ c).asIso.hom).map (pullbackMulIso σ L.obj a b).hom) ≫
          (Scheme.Modules.pullback (σ c).asIso.hom).map
            ((Scheme.Modules.pullback (σ b).asIso.hom).map (φ a).hom ≫ (φ b).hom) ≫ (φ c).hom =
          (φ ((a * b) * c)).hom ≫ L.obj.globalSectionsSmul
            ((discrepancyScalar σ L φ (a * b) c : Γ(X, ⊤)) *
              (σ c).asIso.hom.appTop (discrepancyScalar σ L φ a b)) := by
        simp only [Category.assoc, ← Functor.map_comp_assoc, discrepancyScalar_spec σ L φ a b]
        rw [Functor.map_comp_assoc, Scheme.Modules.pullback_map_globalSectionsSmul,
          Scheme.Modules.globalSectionsSmul_naturality,
          reassoc_of% (discrepancyScalar_spec σ L φ (a * b) c),
          ← Scheme.Modules.globalSectionsSmul_mul, mul_comm]
      have hRHS : ((Scheme.Modules.pullbackCongr
            (by rw [mul_assoc] : (σ ((a * b) * c)).asIso.hom = (σ (a * (b * c))).asIso.hom)).hom.app
              L.obj ≫ (pullbackMulIso σ L.obj a (b * c)).hom ≫
          (pullbackMulIso σ ((Scheme.Modules.pullback (σ a).asIso.hom).obj L.obj) b c).hom) ≫
          (Scheme.Modules.pullback (σ c).asIso.hom).map
            ((Scheme.Modules.pullback (σ b).asIso.hom).map (φ a).hom ≫ (φ b).hom) ≫ (φ c).hom =
          (φ ((a * b) * c)).hom ≫ L.obj.globalSectionsSmul
            ((discrepancyScalar σ L φ a (b * c) : Γ(X, ⊤)) * discrepancyScalar σ L φ b c) := by
        simp only [Functor.map_comp, Category.assoc]
        rw [reassoc_of% (pullbackMulIso_naturality σ (φ a).hom b c),
          discrepancyScalar_spec σ L φ b c, reassoc_of% (discrepancyScalar_spec σ L φ a (b * c)),
          reassoc_of% (pullbackCongr_comp_iso σ φ (mul_assoc a b c)),
          ← Scheme.Modules.globalSectionsSmul_mul, mul_comm]
      have hval := eq_of_globalSectionsSmul_eq' ((cancel_epi (φ ((a * b) * c)).hom).mp
        (hLHS.symm.trans ((congrArg (· ≫ _) (pullbackMulIso_assoc σ L.obj a b c)).trans hRHS)))
      ext; rw [Units.val_mul, Units.val_mul, Scheme.globalUnitsMulDistribMulAction_smul_val σ g,
        mul_inv_rev g h, mul_inv_rev h j, mul_comm ((σ g⁻¹).asIso.hom.appTop _)]
      exact hval.symm }

private lemma obstructionCocycle_apply (σ : G →* Aut X) (L : InvertibleSheaf X)
    (φ : ∀ g : G, (Scheme.Modules.pullback (σ g).asIso.hom).obj L.obj ≅ L.obj) (g h : G) :
    let _ := Scheme.globalUnitsMulDistribMulAction σ
    InvertibleSheaf.obstructionCocycle σ L φ (g, h) = discrepancyScalar σ L φ h⁻¹ g⁻¹ := rfl

/-- Scaling $\varphi_g$ by $x(g^{-1}) \in \Gamma(X, \mathcal{O}_X)^\times$ multiplies the
obstruction $2$-cocycle by the $2$-coboundary of $x$. -/
theorem InvertibleSheaf.obstructionCocycle_scale (σ : G →* Aut X) (L : InvertibleSheaf X)
    (φ : ∀ g : G, (Scheme.Modules.pullback (σ g).asIso.hom).obj L.obj ≅ L.obj)
    (x : G → Γ(X, ⊤)ˣ) :
    let _ := Scheme.globalUnitsMulDistribMulAction σ
    obstructionCocycle σ L (fun g ↦
      φ g ≪≫ (Scheme.Modules.unitsGlobalSectionsMulEquivAut L.obj (x g⁻¹)).asIso) =
      obstructionCocycle σ L φ * groupCohomology.mulTwoCoboundaryHom G Γ(X, ⊤)ˣ x := by
  dsimp only; let _ := Scheme.globalUnitsMulDistribMulAction σ
  let φ' : ∀ g : G, (Scheme.Modules.pullback (σ g).asIso.hom).obj L.obj ≅ L.obj :=
    fun g ↦ φ g ≪≫ (Scheme.Modules.unitsGlobalSectionsMulEquivAut L.obj (x g⁻¹)).asIso
  refine DFunLike.ext _ _ fun ⟨g, h⟩ ↦ ?_
  rw [obstructionCocycle_apply, groupCohomology.MulTwoCocycle.mul_apply, obstructionCocycle_apply,
    groupCohomology.mulTwoCoboundaryHom_apply]
  refine discrepancyScalar_eq_of_spec σ L φ' h⁻¹ g⁻¹ _ ?_
  dsimp only [φ', Iso.trans_hom]
  simp only [Scheme.Modules.unitsGlobalSectionsMulEquivAut_apply_hom, Functor.map_comp,
    Scheme.Modules.pullback_map_globalSectionsSmul, Category.assoc]
  rw [Scheme.Modules.globalSectionsSmul_naturality_assoc,
    reassoc_of% (discrepancyScalar_spec σ L φ h⁻¹ g⁻¹),
    ← Scheme.Modules.globalSectionsSmul_mul, ← Scheme.Modules.globalSectionsSmul_mul,
    ← Scheme.Modules.globalSectionsSmul_mul]
  congr 1; congr 1
  rw [inv_inv, inv_inv, ← mul_inv_rev, inv_inv, Units.val_mul]
  have hunit : x (g * h) * (discrepancyScalar σ L φ h⁻¹ g⁻¹ * (g • x h / x (g * h) * x g)) =
      discrepancyScalar σ L φ h⁻¹ g⁻¹ * g • x h * x g := by
    rw [div_eq_mul_inv]
    calc x (g * h) * (discrepancyScalar σ L φ h⁻¹ g⁻¹ * (g • x h * (x (g * h))⁻¹ * x g))
        = discrepancyScalar σ L φ h⁻¹ g⁻¹ * g • x h * x g * (x (g * h) * (x (g * h))⁻¹) := by
          ac_rfl
      _ = discrepancyScalar σ L φ h⁻¹ g⁻¹ * g • x h * x g := by rw [mul_inv_cancel, mul_one]
  have hprod := congrArg (Units.val : Γ(X, ⊤)ˣ → Γ(X, ⊤)) hunit
  simp only [Units.val_mul, Scheme.globalUnitsMulDistribMulAction_smul_val σ g (x h)] at hprod
  rw [mul_comm _ (x (g * h) : Γ(X, ⊤)), Units.val_mul (g • x h / x (g * h)), hprod]; ring

/-- Changing $\varphi$ on a fixed invertible sheaf leaves the cohomology class of
`obstructionCocycle` invariant in $H^2(G, \Gamma(X, \mathcal{O}_X)^\times)$. -/
theorem InvertibleSheaf.mk_obstructionCocycle_eq_of_same_sheaf (σ : G →* Aut X)
    (L : InvertibleSheaf X)
    (φ₁ φ₂ : ∀ g : G, (Scheme.Modules.pullback (σ g).asIso.hom).obj L.obj ≅ L.obj) :
    let _ := Scheme.globalUnitsMulDistribMulAction σ
    groupCohomology.MulH2.mk G Γ(X, ⊤)ˣ (obstructionCocycle σ L φ₁) =
      groupCohomology.MulH2.mk G Γ(X, ⊤)ˣ (obstructionCocycle σ L φ₂) := by
  dsimp only; let _ := Scheme.globalUnitsMulDistribMulAction σ
  let x : G → Γ(X, ⊤)ˣ := fun g ↦
    (Scheme.Modules.unitsGlobalSectionsMulEquivAut L.obj).symm (Aut.of ((φ₁ g⁻¹).symm ≪≫ φ₂ g⁻¹))
  have hφ₂ : φ₂ = fun g ↦
      φ₁ g ≪≫ (Scheme.Modules.unitsGlobalSectionsMulEquivAut L.obj (x g⁻¹)).asIso := by
    funext g; apply Iso.ext; dsimp only [Iso.trans_hom, x]
    rw [inv_inv, Scheme.Modules.unitsGlobalSectionsMulEquivAut_apply_hom,
      Scheme.Modules.globalSectionsSmul_unitsGlobalSectionsMulEquivAut_symm]
    change (φ₂ g).hom = (φ₁ g).hom ≫ ((φ₁ g).inv ≫ (φ₂ g).hom); rw [Iso.hom_inv_id_assoc]
  have hcob : groupCohomology.MulH2.mk G Γ(X, ⊤)ˣ
      (groupCohomology.mulTwoCoboundaryHom G Γ(X, ⊤)ˣ x) = 1 :=
    (groupCohomology.MulH2.mk_eq_one_iff (G := G) (M := Γ(X, ⊤)ˣ)).mpr ⟨x, fun _ _ ↦ rfl⟩
  rw [hφ₂, obstructionCocycle_scale, map_mul, hcob, mul_one]

/-- Transporting $\varphi$ along an isomorphism $e \colon \mathcal{L} \cong \mathcal{K}$ leaves the
obstruction $2$-cocycle unchanged. -/
theorem InvertibleSheaf.obstructionCocycle_ofIso (σ : G →* Aut X) {L K : InvertibleSheaf X}
    (e : L.obj ≅ K.obj)
    (φ : ∀ g : G, (Scheme.Modules.pullback (σ g).asIso.hom).obj L.obj ≅ L.obj) :
    let _ := Scheme.globalUnitsMulDistribMulAction σ
    obstructionCocycle σ K
        (fun g ↦ (Scheme.Modules.pullback (σ g).asIso.hom).mapIso e.symm ≪≫ φ g ≪≫ e) =
      obstructionCocycle σ L φ := by
  dsimp only; let _ := Scheme.globalUnitsMulDistribMulAction σ
  refine DFunLike.ext _ _ fun ⟨g, h⟩ ↦ ?_
  rw [obstructionCocycle_apply, obstructionCocycle_apply]
  refine discrepancyScalar_eq_of_spec σ K _ h⁻¹ g⁻¹ _ ?_
  dsimp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  simp only [Functor.map_comp, Category.assoc]
  have hcE : (Scheme.Modules.pullback (σ g⁻¹).asIso.hom).map e.hom ≫
      (Scheme.Modules.pullback (σ g⁻¹).asIso.hom).map e.inv = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  rw [reassoc_of% (pullbackMulIso_naturality σ e.inv h⁻¹ g⁻¹), reassoc_of% hcE,
    reassoc_of% (discrepancyScalar_spec σ L φ h⁻¹ g⁻¹),
    Scheme.Modules.globalSectionsSmul_naturality]

/-- The obstruction $2$-cocycle of a tensor product family on $\mathcal{L} \otimes \mathcal{K}$ is
the pointwise product of the obstruction $2$-cocycles of $\mathcal{L}$ and $\mathcal{K}$. -/
theorem InvertibleSheaf.obstructionCocycle_tensorProduct (σ : G →* Aut X)
    (L K : InvertibleSheaf X)
    (φL : ∀ g : G, (Scheme.Modules.pullback (σ g).asIso.hom).obj L.obj ≅ L.obj)
    (φK : ∀ g : G, (Scheme.Modules.pullback (σ g).asIso.hom).obj K.obj ≅ K.obj) :
    let _ := Scheme.globalUnitsMulDistribMulAction σ
    obstructionCocycle σ (L.tensorProduct K) (fun g ↦
      (Scheme.Modules.pullback (σ g).asIso.hom).mapIso (InvertibleSheaf.tensorProductObjIso L K) ≪≫
        asIso (δ (Scheme.Modules.pullback (σ g).asIso.hom) L.obj K.obj) ≪≫
        (φL g ⊗ᵢ φK g) ≪≫ (InvertibleSheaf.tensorProductObjIso L K).symm) =
      obstructionCocycle σ L φL * obstructionCocycle σ K φK := by
  dsimp only; let _ := Scheme.globalUnitsMulDistribMulAction σ
  let iT := InvertibleSheaf.tensorProductObjIso L K
  refine DFunLike.ext _ _ fun ⟨g, h⟩ ↦ ?_
  rw [obstructionCocycle_apply, groupCohomology.MulTwoCocycle.mul_apply, obstructionCocycle_apply,
    obstructionCocycle_apply]
  refine discrepancyScalar_eq_of_spec σ (L.tensorProduct K) _ h⁻¹ g⁻¹ _ ?_
  dsimp only [Iso.trans_hom, Functor.mapIso_hom, asIso_hom, tensorIso_hom, Iso.symm_hom]
  have hm : (σ (h⁻¹ * g⁻¹)).asIso.hom = (σ g⁻¹).asIso.hom ≫ (σ h⁻¹).asIso.hom := by
    rw [map_mul, Aut.mul_asIso]; rfl
  simp only [Functor.map_comp, Category.assoc]
  have hcT : (Scheme.Modules.pullback (σ g⁻¹).asIso.hom).map (L.tensorProductObjIso K).inv ≫
      (Scheme.Modules.pullback (σ g⁻¹).asIso.hom).map (L.tensorProductObjIso K).hom = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  rw [reassoc_of% (pullbackMulIso_naturality σ (L.tensorProductObjIso K).hom h⁻¹ g⁻¹),
    reassoc_of% hcT, ← Scheme.Modules.globalSectionsSmul_naturality iT.inv,
    Units.val_mul, ← Scheme.Modules.globalSectionsSmul_tensorHom]
  congr 1; simp only [← Category.assoc]; congr 1; simp only [Category.assoc]
  dsimp only [pullbackMulIso, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv]
  rw [tensorHom_comp_tensorHom,
    ← discrepancyScalar_spec σ L φL h⁻¹ g⁻¹, ← discrepancyScalar_spec σ K φK h⁻¹ g⁻¹]
  dsimp only [pullbackMulIso, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv]
  simp only [Category.assoc]
  rw [← tensorHom_comp_tensorHom,
    ← Scheme.Modules.pullbackCongr_hom_app_comp_δ_assoc _ hm L.obj K.obj,
    Scheme.Modules.pullback_comp_δ]
  simp only [Category.assoc]; congr 3
  have hcancel :
      ((Scheme.Modules.pullbackComp (σ g⁻¹).asIso.hom (σ h⁻¹).asIso.hom).hom.app L.obj ⊗ₘ
          (Scheme.Modules.pullbackComp (σ g⁻¹).asIso.hom (σ h⁻¹).asIso.hom).hom.app K.obj) ≫
        (((Scheme.Modules.pullbackComp (σ g⁻¹).asIso.hom (σ h⁻¹).asIso.hom).inv.app L.obj ≫
            (Scheme.Modules.pullback (σ g⁻¹).asIso.hom).map (φL h⁻¹).hom ≫ (φL g⁻¹).hom) ⊗ₘ
          ((Scheme.Modules.pullbackComp (σ g⁻¹).asIso.hom (σ h⁻¹).asIso.hom).inv.app K.obj ≫
            (Scheme.Modules.pullback (σ g⁻¹).asIso.hom).map (φK h⁻¹).hom ≫ (φK g⁻¹).hom)) =
      ((Scheme.Modules.pullback (σ g⁻¹).asIso.hom).map (φL h⁻¹).hom ⊗ₘ
          (Scheme.Modules.pullback (σ g⁻¹).asIso.hom).map (φK h⁻¹).hom) ≫
        ((φL g⁻¹).hom ⊗ₘ (φK g⁻¹).hom) := by
    rw [tensorHom_comp_tensorHom, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app_assoc,
      ← tensorHom_comp_tensorHom]
  rw [hcancel,
    reassoc_of% (δ_natural (Scheme.Modules.pullback (σ g⁻¹).asIso.hom) (φL h⁻¹).hom (φK h⁻¹).hom)]

/-- The obstruction $2$-cocycle of a pullback family along a $G$-equivariant morphism
$f \colon Y \to X$ is the pushforward along $f^\sharp$. -/
theorem InvertibleSheaf.obstructionCocycle_pullback {σ : G →* Aut X} {σY : G →* Aut Y}
    (f : Y ⟶ X) (hf : ∀ g : G, (σY g).asIso.hom ≫ f = f ≫ (σ g).asIso.hom)
    (L : InvertibleSheaf X)
    (φ : ∀ g : G, (Scheme.Modules.pullback (σ g).asIso.hom).obj L.obj ≅ L.obj) :
    let _ := Scheme.globalUnitsMulDistribMulAction σ
    let _ := Scheme.globalUnitsMulDistribMulAction σY
    obstructionCocycle σY ((InvertibleSheaf.pullback f).obj L) (fun g ↦
      (Scheme.Modules.pullback (σY g).asIso.hom).mapIso
          (eqToIso (InvertibleSheaf.pullback_obj_obj f L)) ≪≫
        (Scheme.Modules.pullbackComp (σY g).asIso.hom f).app L.obj ≪≫
        (Scheme.Modules.pullbackCongr (hf g)).app L.obj ≪≫
        ((Scheme.Modules.pullbackComp f (σ g).asIso.hom).app L.obj).symm ≪≫
        (Scheme.Modules.pullback f).mapIso (φ g) ≪≫
        (eqToIso (InvertibleSheaf.pullback_obj_obj f L)).symm) =
      groupCohomology.MulTwoCocycle.map (Scheme.globalUnitsPullbackHom f)
        (Scheme.globalUnitsPullbackHom_smul f hf) (obstructionCocycle σ L φ) := by
  dsimp only; let _ := Scheme.globalUnitsMulDistribMulAction σ
  let _ := Scheme.globalUnitsMulDistribMulAction σY
  let fL : InvertibleSheaf Y := ⟨(Scheme.Modules.pullback f).obj L.obj, inferInstance⟩
  let φf : ∀ g : G, (Scheme.Modules.pullback (σY g).asIso.hom).obj fL.obj ≅ fL.obj :=
    fun g ↦ (Scheme.Modules.pullbackComp (σY g).asIso.hom f).app L.obj ≪≫
      (Scheme.Modules.pullbackCongr (hf g)).app L.obj ≪≫
      ((Scheme.Modules.pullbackComp f (σ g).asIso.hom).app L.obj).symm ≪≫
      (Scheme.Modules.pullback f).mapIso (φ g)
  have hIso : (fun g ↦ (Scheme.Modules.pullback (σY g).asIso.hom).mapIso
        (eqToIso (InvertibleSheaf.pullback_obj_obj f L)) ≪≫
      (Scheme.Modules.pullbackComp (σY g).asIso.hom f).app L.obj ≪≫
      (Scheme.Modules.pullbackCongr (hf g)).app L.obj ≪≫
      ((Scheme.Modules.pullbackComp f (σ g).asIso.hom).app L.obj).symm ≪≫
      (Scheme.Modules.pullback f).mapIso (φ g) ≪≫
      (eqToIso (InvertibleSheaf.pullback_obj_obj f L)).symm) =
      (fun g ↦ (Scheme.Modules.pullback (σY g).asIso.hom).mapIso
          (eqToIso (InvertibleSheaf.pullback_obj_obj f L)).symm.symm ≪≫
        φf g ≪≫ (eqToIso (InvertibleSheaf.pullback_obj_obj f L)).symm) :=
    funext fun _ ↦ Iso.ext (by simp [φf])
  rw [hIso, obstructionCocycle_ofIso σY (eqToIso (InvertibleSheaf.pullback_obj_obj f L)).symm φf]
  refine DFunLike.ext _ _ fun ⟨g, h⟩ ↦ ?_
  rw [obstructionCocycle_apply, groupCohomology.MulTwoCocycle.map_apply, obstructionCocycle_apply]
  refine discrepancyScalar_eq_of_spec σY fL φf h⁻¹ g⁻¹ _ ?_
  dsimp only [fL, φf, pullbackMulIso, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv,
    Functor.mapIso_hom]
  have hmX : (σ (h⁻¹ * g⁻¹)).asIso.hom = (σ g⁻¹).asIso.hom ≫ (σ h⁻¹).asIso.hom := by
    rw [map_mul, Aut.mul_asIso]; rfl
  have hmY : (σY (h⁻¹ * g⁻¹)).asIso.hom = (σY g⁻¹).asIso.hom ≫ (σY h⁻¹).asIso.hom := by
    rw [map_mul, Aut.mul_asIso]; rfl
  rw [Scheme.globalUnitsPullbackHom_val, ← Scheme.Modules.pullback_map_globalSectionsSmul]
  simp only [Category.assoc]
  rw [← Functor.map_comp, ← discrepancyScalar_spec σ L φ h⁻¹ g⁻¹]
  dsimp only [pullbackMulIso, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv]
  simp only [Functor.map_comp, Category.assoc]
  have hn1 := (Scheme.Modules.pullbackComp f (σ g⁻¹).asIso.hom).inv.naturality (φ h⁻¹).hom
  dsimp only [Functor.comp_map] at hn1
  have hn2 := (Scheme.Modules.pullbackCongr (hf g⁻¹)).hom.naturality (φ h⁻¹).hom
  have hn3 := (Scheme.Modules.pullbackComp (σY g⁻¹).asIso.hom f).hom.naturality (φ h⁻¹).hom
  dsimp only [Functor.comp_map] at hn3
  rw [reassoc_of% hn3, reassoc_of% hn2, reassoc_of% hn1]
  simp only [← Category.assoc]; congr 2; simp only [Category.assoc]
  rw [Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app_assoc
        (σY g⁻¹).asIso.hom (σY h⁻¹).asIso.hom f L.obj,
    Scheme.Modules.pullbackCongr_hom_app_comp_pullbackComp_hom_app_assoc hmY f L.obj]
  congr 1
  rw [Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app_assoc
        (σY g⁻¹).asIso.hom (hf h⁻¹) L.obj,
    Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app_assoc
      (σY g⁻¹).asIso.hom f (σ h⁻¹).asIso.hom L.obj,
    Iso.inv_hom_id_app_assoc,
    Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app_assoc f hmX L.obj,
    Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app
      f (σ g⁻¹).asIso.hom (σ h⁻¹).asIso.hom L.obj]
  simp only [pullbackCongr_hom_app_eqToHom, eqToHom_trans_assoc]
  have heq : ∀ {a b : Y ⟶ X} (p : a = b),
      eqToHom (by rw [p]) ≫ (Scheme.Modules.pullbackComp b (σ h⁻¹).asIso.hom).inv.app L.obj =
      (Scheme.Modules.pullbackComp a (σ h⁻¹).asIso.hom).inv.app L.obj ≫ eqToHom (by rw [p]) :=
    fun p ↦ by subst p; simp
  rw [← reassoc_of% (heq (hf g⁻¹))]; simp

/-- If `Φ` is a $G$-linearization on `L`, its obstruction $2$-cocycle is identically `1`. -/
theorem InvertibleSheaf.obstructionCocycle_of_linearization (σ : G →* Aut X)
    (L : InvertibleSheaf X) (Φ : InvertibleSheaf.Linearization σ L) :
    let _ := Scheme.globalUnitsMulDistribMulAction σ
    obstructionCocycle σ L Φ.iso = 1 := by
  dsimp only; let _ := Scheme.globalUnitsMulDistribMulAction σ
  refine DFunLike.ext _ _ fun ⟨g, h⟩ ↦ ?_
  rw [obstructionCocycle_apply, groupCohomology.MulTwoCocycle.one_apply]
  refine discrepancyScalar_eq_of_spec σ L Φ.iso h⁻¹ g⁻¹ 1 ?_
  rw [Units.val_one, Scheme.Modules.globalSectionsSmul_one, Category.comp_id]
  exact (Φ.iso_mul h⁻¹ g⁻¹).symm

/-- A family of isomorphisms $\varphi_g \colon \sigma(g)^* \mathcal{L} \cong \mathcal{L}$ whose
obstruction $2$-cocycle is `1` automatically satisfies identity normalization and defines a
$G$-linearization on $\mathcal{L}$. -/
noncomputable def InvertibleSheaf.linearizationOfObstructionCocycleEqOne (σ : G →* Aut X)
    (L : InvertibleSheaf X)
    (φ : ∀ g : G, (Scheme.Modules.pullback (σ g).asIso.hom).obj L.obj ≅ L.obj)
    (h1 : let _ := Scheme.globalUnitsMulDistribMulAction σ
      obstructionCocycle σ L φ = 1) :
    InvertibleSheaf.Linearization σ L where
  iso := φ
  iso_mul a b := by
    let _ := Scheme.globalUnitsMulDistribMulAction σ; dsimp only at h1
    have hμ : discrepancyScalar σ L φ a b = 1 := by
      have h := DFunLike.congr_fun h1 (b⁻¹, a⁻¹)
      rw [obstructionCocycle_apply, groupCohomology.MulTwoCocycle.one_apply, inv_inv, inv_inv] at h
      exact h
    have hsp := discrepancyScalar_spec σ L φ a b
    rw [hμ, Units.val_one, Scheme.Modules.globalSectionsSmul_one, Category.comp_id] at hsp
    exact hsp.symm
  iso_one := by
    let _ := Scheme.globalUnitsMulDistribMulAction σ; dsimp only at h1
    have hμ : discrepancyScalar σ L φ 1 1 = 1 := by
      have h := DFunLike.congr_fun h1 (1, 1)
      rw [obstructionCocycle_apply, groupCohomology.MulTwoCocycle.one_apply, inv_one] at h
      exact h
    have hsp := discrepancyScalar_spec σ L φ 1 1
    rw [hμ, Units.val_one, Scheme.Modules.globalSectionsSmul_one, Category.comp_id] at hsp
    have hsp' : (pullbackMulIso σ L.obj 1 1).hom ≫
        (Scheme.Modules.pullback (σ 1).asIso.hom).map (φ 1).hom =
        (Scheme.Modules.pullbackCongr (by rw [mul_one])).hom.app L.obj := by
      rw [← cancel_mono (φ 1).hom, Category.assoc, hsp,
        pullbackCongr_comp_iso σ φ (mul_one (1 : G))]
    have hmap := (cancel_epi (pullbackMulIso σ L.obj 1 1).hom).mp
      (hsp'.trans (pullbackMulIso_one_one σ L.obj).symm)
    let eId : Scheme.Modules.pullback (σ 1).asIso.hom ≅ 𝟭 X.Modules :=
      Scheme.Modules.pullbackCongr (by rw [map_one, Aut.one_asIso]; rfl) ≪≫
        Scheme.Modules.pullbackId X
    have hnat1 := eId.hom.naturality (φ 1).hom
    have hnat2 := eId.hom.naturality
      ((Scheme.Modules.pullbackCongr
          (by rw [map_one, Aut.one_asIso]; rfl : (σ 1).asIso.hom = 𝟙 X)).hom.app L.obj ≫
        (Scheme.Modules.pullbackId X).hom.app L.obj)
    dsimp only [Functor.id_map] at hnat1 hnat2
    exact (cancel_epi (eId.hom.app _)).mp (hnat1.symm.trans ((congrArg (· ≫ _) hmap).trans hnat2))

namespace EquivariantPicard

private lemma exists_iso_of_mem_fixedPicardSubgroup (σ : G →* Aut X) {L : InvertibleSheaf X}
    (hL : LineBundleClass.mk L ∈ fixedPicardSubgroup σ) (g : G) :
    Nonempty ((Scheme.Modules.pullback (σ g).asIso.hom).obj L.obj ≅ L.obj) := by
  let _ := LineBundleClass.mulDistribMulAction σ
  have hg := (mem_fixedPicardSubgroup_iff σ).mp hL g⁻¹
  rw [LineBundleClass.mulDistribMulAction_smul_def, inv_inv, LineBundleClass.pullback_mk,
    LineBundleClass.mk_eq_mk_iff] at hg
  obtain ⟨e⟩ := hg
  exact ⟨(eqToIso (InvertibleSheaf.pullback_obj_obj (σ g).asIso.hom L)).symm ≪≫ e⟩

private noncomputable def dolgachevObstructionFun (σ : G →* Aut X)
    (a : fixedPicardSubgroup σ) :
    let _ := Scheme.globalUnitsMulDistribMulAction σ
    groupCohomology.MulH2 G Γ(X, ⊤)ˣ :=
  let _ := Scheme.globalUnitsMulDistribMulAction σ
  let L : InvertibleSheaf X := Classical.choose (LineBundleClass.mk_surjective a.1)
  have hL : LineBundleClass.mk L = a.1 := Classical.choose_spec (LineBundleClass.mk_surjective a.1)
  let φ : ∀ g : G, (Scheme.Modules.pullback (σ g).asIso.hom).obj L.obj ≅ L.obj :=
    fun g ↦ Classical.choice (exists_iso_of_mem_fixedPicardSubgroup σ (hL.symm ▸ a.2) g)
  groupCohomology.MulH2.mk G Γ(X, ⊤)ˣ (InvertibleSheaf.obstructionCocycle σ L φ)

private lemma dolgachevObstructionFun_mk (σ : G →* Aut X) (L : InvertibleSheaf X)
    (φ : ∀ g : G, (Scheme.Modules.pullback (σ g).asIso.hom).obj L.obj ≅ L.obj)
    (hL : LineBundleClass.mk L ∈ fixedPicardSubgroup σ) :
    let _ := Scheme.globalUnitsMulDistribMulAction σ
    dolgachevObstructionFun σ ⟨LineBundleClass.mk L, hL⟩ =
      groupCohomology.MulH2.mk G Γ(X, ⊤)ˣ (InvertibleSheaf.obstructionCocycle σ L φ) := by
  dsimp only [dolgachevObstructionFun]; let _ := Scheme.globalUnitsMulDistribMulAction σ
  let L' : InvertibleSheaf X :=
    Classical.choose (LineBundleClass.mk_surjective (LineBundleClass.mk L))
  have hL' : LineBundleClass.mk L' = LineBundleClass.mk L :=
    Classical.choose_spec (LineBundleClass.mk_surjective (LineBundleClass.mk L))
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hL'
  let φ' : ∀ g : G, (Scheme.Modules.pullback (σ g).asIso.hom).obj L'.obj ≅ L'.obj :=
    fun g ↦ Classical.choice (exists_iso_of_mem_fixedPicardSubgroup σ (hL'.symm ▸ hL) g)
  rw [← InvertibleSheaf.obstructionCocycle_ofIso σ e φ']
  exact InvertibleSheaf.mk_obstructionCocycle_eq_of_same_sheaf σ L _ φ

/-- **Dolgachev's obstruction homomorphism**
$\mathrm{obs}_G \colon \mathrm{Pic}(X)^G \to H^2\bigl(G, \Gamma(X, \mathcal{O}_X)^\times\bigr)$.
-/
noncomputable def dolgachevObstruction (σ : G →* Aut X) :
    let _ := Scheme.globalUnitsMulDistribMulAction σ
    fixedPicardSubgroup σ →* groupCohomology.MulH2 G Γ(X, ⊤)ˣ :=
  let _ := Scheme.globalUnitsMulDistribMulAction σ
  MonoidHom.mk' (dolgachevObstructionFun σ) fun a b ↦ by
    obtain ⟨L, hL⟩ := LineBundleClass.mk_surjective a.1
    obtain ⟨K, hK⟩ := LineBundleClass.mk_surjective b.1
    have ha : a = ⟨LineBundleClass.mk L, hL.symm ▸ a.2⟩ := Subtype.ext hL.symm
    have hb : b = ⟨LineBundleClass.mk K, hK.symm ▸ b.2⟩ := Subtype.ext hK.symm
    have hLK : LineBundleClass.mk (L.tensorProduct K) = (a * b).1 := by
      change _ = a.1 * b.1; rw [LineBundleClass.mk_tensorProduct, hL, hK]
    have hab : a * b = ⟨LineBundleClass.mk (L.tensorProduct K), hLK.symm ▸ (a * b).2⟩ :=
      Subtype.ext hLK.symm
    let φL : ∀ g : G, (Scheme.Modules.pullback (σ g).asIso.hom).obj L.obj ≅ L.obj :=
      fun g ↦ Classical.choice (exists_iso_of_mem_fixedPicardSubgroup σ (hL.symm ▸ a.2) g)
    let φK : ∀ g : G, (Scheme.Modules.pullback (σ g).asIso.hom).obj K.obj ≅ K.obj :=
      fun g ↦ Classical.choice (exists_iso_of_mem_fixedPicardSubgroup σ (hK.symm ▸ b.2) g)
    rw [hab, dolgachevObstructionFun_mk σ (L.tensorProduct K) (fun g ↦
        (Scheme.Modules.pullback (σ g).asIso.hom).mapIso
            (InvertibleSheaf.tensorProductObjIso L K) ≪≫
          asIso (δ (Scheme.Modules.pullback (σ g).asIso.hom) L.obj K.obj) ≪≫
          (φL g ⊗ᵢ φK g) ≪≫ (InvertibleSheaf.tensorProductObjIso L K).symm),
      InvertibleSheaf.obstructionCocycle_tensorProduct, map_mul,
      ← dolgachevObstructionFun_mk σ L φL (hL.symm ▸ a.2),
      ← dolgachevObstructionFun_mk σ K φK (hK.symm ▸ b.2), ← ha, ← hb]

/-- Evaluation of `dolgachevObstruction σ` on any representative `(L, φ)`. -/
theorem dolgachevObstruction_mk (σ : G →* Aut X) (L : InvertibleSheaf X)
    (φ : ∀ g : G, (Scheme.Modules.pullback (σ g).asIso.hom).obj L.obj ≅ L.obj)
    (hL : LineBundleClass.mk L ∈ fixedPicardSubgroup σ) :
    let _ := Scheme.globalUnitsMulDistribMulAction σ
    dolgachevObstruction σ ⟨LineBundleClass.mk L, hL⟩ =
      groupCohomology.MulH2.mk G Γ(X, ⊤)ˣ (InvertibleSheaf.obstructionCocycle σ L φ) :=
  dolgachevObstructionFun_mk σ L φ hL

/-- **Dolgachev's exactness theorem**: `(forgetToFixedHom σ).range = (dolgachevObstruction σ).ker`.
-/
theorem range_forgetToFixedHom_eq_ker_dolgachevObstruction (σ : G →* Aut X) :
    let _ := Scheme.globalUnitsMulDistribMulAction σ
    (forgetToFixedHom σ).range = (dolgachevObstruction σ).ker := by
  dsimp only; let _ := Scheme.globalUnitsMulDistribMulAction σ
  ext a; rw [MonoidHom.mem_range, MonoidHom.mem_ker]
  constructor
  · rintro ⟨E, rfl⟩
    obtain ⟨L, rfl⟩ := mk_surjective E
    have hval : (forgetToFixedHom σ (mk L) : LineBundleClass X) = LineBundleClass.mk L.sheaf := by
      rw [forgetToFixedHom_val, forgetHom_mk]
    have hE : forgetToFixedHom σ (mk L) =
        ⟨LineBundleClass.mk L.sheaf, hval ▸ (forgetToFixedHom σ (mk L)).2⟩ := Subtype.ext hval
    rw [hE, dolgachevObstruction_mk σ L.sheaf L.linearization.iso,
      InvertibleSheaf.obstructionCocycle_of_linearization, map_one]
  · intro hobs
    obtain ⟨L, hL⟩ := LineBundleClass.mk_surjective a.1
    have ha : a = ⟨LineBundleClass.mk L, hL.symm ▸ a.2⟩ := Subtype.ext hL.symm
    let φ : ∀ g : G, (Scheme.Modules.pullback (σ g).asIso.hom).obj L.obj ≅ L.obj :=
      fun g ↦ Classical.choice (exists_iso_of_mem_fixedPicardSubgroup σ (hL.symm ▸ a.2) g)
    rw [ha, dolgachevObstruction_mk σ L φ, groupCohomology.MulH2.mk_eq_one_iff] at hobs
    obtain ⟨x, hx⟩ := hobs
    let φ' : ∀ g : G, (Scheme.Modules.pullback (σ g).asIso.hom).obj L.obj ≅ L.obj :=
      fun g ↦ φ g ≪≫ (Scheme.Modules.unitsGlobalSectionsMulEquivAut L.obj (x g⁻¹)⁻¹).asIso
    have hφ' : InvertibleSheaf.obstructionCocycle σ L φ' = 1 := by
      rw [InvertibleSheaf.obstructionCocycle_scale σ L φ (fun g ↦ (x g)⁻¹)]
      refine DFunLike.ext _ _ fun ⟨g, h⟩ ↦ ?_
      change InvertibleSheaf.obstructionCocycle σ L φ (g, h) *
        (g • (x h)⁻¹ / (x (g * h))⁻¹ * (x g)⁻¹) = 1
      rw [← hx g h, smul_inv', div_eq_mul_inv, div_eq_mul_inv, inv_inv]
      calc g • x h * (x (g * h))⁻¹ * x g * ((g • x h)⁻¹ * x (g * h) * (x g)⁻¹)
          = (g • x h * (g • x h)⁻¹) * ((x (g * h))⁻¹ * x (g * h)) * (x g * (x g)⁻¹) := by ac_rfl
        _ = 1 := by simp
    refine ⟨mk ⟨L, InvertibleSheaf.linearizationOfObstructionCocycleEqOne σ L φ' hφ'⟩,
      Subtype.ext ?_⟩
    rw [forgetToFixedHom_val, forgetHom_mk]; exact hL

/-- `Function.MulExact` formulation of exactness at `fixedPicardSubgroup σ`. -/
theorem mulExact_forgetToFixedHom_dolgachevObstruction (σ : G →* Aut X) :
    let _ := Scheme.globalUnitsMulDistribMulAction σ
    Function.MulExact (forgetToFixedHom σ) (dolgachevObstruction σ) := by
  dsimp only; let _ := Scheme.globalUnitsMulDistribMulAction σ
  intro a; exact SetLike.ext_iff.mp (range_forgetToFixedHom_eq_ker_dolgachevObstruction σ).symm a

/-- **Dolgachev's 4-term exact sequence**
$1 \to H^1(G, \Gamma(X, \mathcal{O}_X)^\times) \to \mathrm{Pic}^G(X) \to \mathrm{Pic}(X)^G \to
H^2(G, \Gamma(X, \mathcal{O}_X)^\times)$. -/
theorem dolgachevExactSequence (σ : G →* Aut X) :
    let _ := Scheme.globalUnitsMulDistribMulAction σ
    Function.Injective (cocycleH1Hom σ) ∧
      Function.MulExact (cocycleH1Hom σ) (forgetToFixedHom σ) ∧
      Function.MulExact (forgetToFixedHom σ) (dolgachevObstruction σ) :=
  ⟨cocycleH1Hom_injective σ,
    mulExact_cocycleH1Hom_forgetToFixedHom σ,
    mulExact_forgetToFixedHom_dolgachevObstruction σ⟩

/-- Contravariant pullback homomorphism $\mathrm{Pic}(X)^G \to \mathrm{Pic}(Y)^G$ induced by a
$G$-equivariant scheme morphism $f \colon Y \to X$. -/
noncomputable def fixedPicardPullbackHom {σ : G →* Aut X} {σY : G →* Aut Y} (f : Y ⟶ X)
    (hf : ∀ g : G, (σY g).asIso.hom ≫ f = f ≫ (σ g).asIso.hom) :
    fixedPicardSubgroup σ →* fixedPicardSubgroup σY :=
  ((LineBundleClass.pullbackHom f).comp (fixedPicardSubgroup σ).subtype).codRestrict
    (fixedPicardSubgroup σY) fun a ↦ by
      let _ := LineBundleClass.mulDistribMulAction σ
      let _ := LineBundleClass.mulDistribMulAction σY
      refine (mem_fixedPicardSubgroup_iff σY).mpr fun g ↦ ?_
      rw [LineBundleClass.mulDistribMulAction_smul_def, MonoidHom.comp_apply,
        Subgroup.coe_subtype, LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_comp,
        hf g⁻¹, ← LineBundleClass.pullback_comp]
      have ha := (mem_fixedPicardSubgroup_iff σ).mp a.2 g
      rw [LineBundleClass.mulDistribMulAction_smul_def] at ha; rw [ha]

/-- Underlying Picard class of `fixedPicardPullbackHom f hf a`. -/
@[simp, grind =] theorem fixedPicardPullbackHom_val {σ : G →* Aut X} {σY : G →* Aut Y}
    (f : Y ⟶ X) (hf : ∀ g : G, (σY g).asIso.hom ≫ f = f ≫ (σ g).asIso.hom)
    (a : fixedPicardSubgroup σ) :
    (fixedPicardPullbackHom f hf a : LineBundleClass Y) = LineBundleClass.pullback f a.1 :=
  LineBundleClass.pullbackHom_apply f a.1

/-- Pulling back an $H$-invariant line bundle class along a $\varphi$-equivariant morphism
$f \colon Y \to X$ yields a $G$-invariant line bundle class on $Y$. -/
theorem pullback_mem_fixedPicardSubgroup_of_equivariant {H : Type*} [Group H]
    (φ : G →* H) {σY : G →* Aut Y} {σX : H →* Aut X} (f : Y ⟶ X)
    (hf : ∀ g : G, (σY g).asIso.hom ≫ f = f ≫ (σX (φ g)).asIso.hom)
    {c : LineBundleClass X} (hc : c ∈ fixedPicardSubgroup σX) :
    LineBundleClass.pullback f c ∈ fixedPicardSubgroup σY := by
  let _ := LineBundleClass.mulDistribMulAction σY
  let _ := LineBundleClass.mulDistribMulAction σX
  refine (mem_fixedPicardSubgroup_iff σY).mpr fun g ↦ ?_
  rw [LineBundleClass.mulDistribMulAction_smul_def, LineBundleClass.pullback_comp, hf g⁻¹,
    ← LineBundleClass.pullback_comp, map_inv]
  have hcg := (mem_fixedPicardSubgroup_iff σX).mp hc (φ g)
  rw [LineBundleClass.mulDistribMulAction_smul_def] at hcg
  rw [hcg]

/-- Contravariant naturality of Dolgachev's obstruction along any $G$-equivariant morphism. -/
theorem dolgachevObstruction_pullback {σ : G →* Aut X} {σY : G →* Aut Y} (f : Y ⟶ X)
    (hf : ∀ g : G, (σY g).asIso.hom ≫ f = f ≫ (σ g).asIso.hom) (a : fixedPicardSubgroup σ) :
    let _ := Scheme.globalUnitsMulDistribMulAction σ
    let _ := Scheme.globalUnitsMulDistribMulAction σY
    dolgachevObstruction σY (fixedPicardPullbackHom f hf a) =
      Scheme.globalUnitsH2PullbackHom f hf (dolgachevObstruction σ a) := by
  dsimp only; let _ := Scheme.globalUnitsMulDistribMulAction σ
  let _ := Scheme.globalUnitsMulDistribMulAction σY
  obtain ⟨L, hL⟩ := LineBundleClass.mk_surjective a.1
  have ha : a = ⟨LineBundleClass.mk L, hL.symm ▸ a.2⟩ := Subtype.ext hL.symm
  let φ : ∀ g : G, (Scheme.Modules.pullback (σ g).asIso.hom).obj L.obj ≅ L.obj :=
    fun g ↦ Classical.choice (exists_iso_of_mem_fixedPicardSubgroup σ (hL.symm ▸ a.2) g)
  have hfL : (fixedPicardPullbackHom f hf a : LineBundleClass Y) =
      LineBundleClass.mk ((InvertibleSheaf.pullback f).obj L) := by
    rw [fixedPicardPullbackHom_val, ← hL, LineBundleClass.pullback_mk]
  have hfa : fixedPicardPullbackHom f hf a =
      ⟨LineBundleClass.mk ((InvertibleSheaf.pullback f).obj L),
        hfL ▸ (fixedPicardPullbackHom f hf a).2⟩ := Subtype.ext hfL
  rw [hfa, dolgachevObstruction_mk σY ((InvertibleSheaf.pullback f).obj L) (fun g ↦
      (Scheme.Modules.pullback (σY g).asIso.hom).mapIso
          (eqToIso (InvertibleSheaf.pullback_obj_obj f L)) ≪≫
        (Scheme.Modules.pullbackComp (σY g).asIso.hom f).app L.obj ≪≫
        (Scheme.Modules.pullbackCongr (hf g)).app L.obj ≪≫
        ((Scheme.Modules.pullbackComp f (σ g).asIso.hom).app L.obj).symm ≪≫
        (Scheme.Modules.pullback f).mapIso (φ g) ≪≫
        (eqToIso (InvertibleSheaf.pullback_obj_obj f L)).symm),
    InvertibleSheaf.obstructionCocycle_pullback f hf L φ,
    ← Scheme.globalUnitsH2PullbackHom_mk f hf, ← dolgachevObstruction_mk σ L φ (hL.symm ▸ a.2),
    ← ha]

end EquivariantPicard

end DolgachevObstruction

/-! ### External Box Products, Obstruction Multiplicativity, and Dolgachev Partner Existence -/

section BoxProducts

universe u v

/-- External box product homomorphism
$\boxtimes \colon \mathrm{Pic}(X) \times \mathrm{Pic}(Y) \to \mathrm{Pic}(X \times_S Y)$. -/
noncomputable def LineBundleClass.boxProdHom (X Y S : Scheme.{u})
    [Scheme.Over X S] [Scheme.Over Y S] :
    LineBundleClass X × LineBundleClass Y →*
      LineBundleClass (Limits.pullback (X ↘ S) (Y ↘ S)) where
  toFun p := LineBundleClass.pullback (Limits.pullback.fst (X ↘ S) (Y ↘ S)) p.1 *
    LineBundleClass.pullback (Limits.pullback.snd (X ↘ S) (Y ↘ S)) p.2
  map_one' := by simp
  map_mul' p q := by simp only [Prod.fst_mul, Prod.snd_mul, LineBundleClass.pullback_mul]; ac_rfl

/-- Evaluation of the external box product `LineBundleClass.boxProdHom X Y S (a, b)`. -/
@[simp, grind =] theorem LineBundleClass.boxProdHom_apply {X Y S : Scheme.{u}}
    [Scheme.Over X S] [Scheme.Over Y S] (a : LineBundleClass X) (b : LineBundleClass Y) :
    LineBundleClass.boxProdHom X Y S (a, b) =
      LineBundleClass.pullback (Limits.pullback.fst (X ↘ S) (Y ↘ S)) a *
        LineBundleClass.pullback (Limits.pullback.snd (X ↘ S) (Y ↘ S)) b := by rfl

namespace EquivariantPicard

variable {X : Scheme.{u}} {G : Type v} [Group G]

section DiagonalBox

variable {S Y : Scheme.{u}} [Scheme.Over X S] [Scheme.Over Y S]
variable (σX : G →* Aut X) (σY : G →* Aut Y)
variable (hσX : ∀ g : G, (σX g).asIso.hom ≫ (X ↘ S) = (X ↘ S))
variable (hσY : ∀ g : G, (σY g).asIso.hom ≫ (Y ↘ S) = (Y ↘ S))

/-- External box product on $G$-invariant Picard subgroups
$\mathrm{Pic}(X)^G \times \mathrm{Pic}(Y)^G \to \mathrm{Pic}(X \times_S Y)^G$. -/
noncomputable def fixedPicardBoxProdHom :
    fixedPicardSubgroup σX × fixedPicardSubgroup σY →*
      fixedPicardSubgroup (Scheme.overDiagonalAction σX σY hσX hσY) where
  toFun p :=
    fixedPicardPullbackHom (Limits.pullback.fst (X ↘ S) (Y ↘ S))
        (Scheme.overDiagonalAction_comp_fst σX σY hσX hσY) p.1 *
      fixedPicardPullbackHom (Limits.pullback.snd (X ↘ S) (Y ↘ S))
        (Scheme.overDiagonalAction_comp_snd σX σY hσX hσY) p.2
  map_one' := by simp
  map_mul' p q := by simp only [Prod.fst_mul, Prod.snd_mul, map_mul]; ac_rfl

/-- Underlying Picard class of `fixedPicardBoxProdHom σX σY hσX hσY (a, b)`. -/
@[simp, grind =] theorem fixedPicardBoxProdHom_apply_val
    (a : fixedPicardSubgroup σX) (b : fixedPicardSubgroup σY) :
    (fixedPicardBoxProdHom σX σY hσX hσY (a, b) :
        LineBundleClass (Limits.pullback (X ↘ S) (Y ↘ S))) =
      LineBundleClass.boxProdHom X Y S (a.1, b.1) := by
  simp only [fixedPicardBoxProdHom, MonoidHom.coe_mk, OneHom.coe_mk, Subgroup.coe_mul,
    fixedPicardPullbackHom_val, LineBundleClass.boxProdHom_apply]

/-- External box product on equivariant Picard groups
$\mathrm{Pic}^G(X) \times \mathrm{Pic}^G(Y) \to \mathrm{Pic}^G(X \times_S Y)$. -/
noncomputable def boxProdHom :
    EquivariantPicard σX × EquivariantPicard σY →*
      EquivariantPicard (Scheme.overDiagonalAction σX σY hσX hσY) where
  toFun p :=
    pullbackHom (Limits.pullback.fst (X ↘ S) (Y ↘ S))
        (Scheme.overDiagonalAction_comp_fst σX σY hσX hσY) p.1 *
      pullbackHom (Limits.pullback.snd (X ↘ S) (Y ↘ S))
        (Scheme.overDiagonalAction_comp_snd σX σY hσX hσY) p.2
  map_one' := by simp
  map_mul' p q := by simp only [Prod.fst_mul, Prod.snd_mul, map_mul]; ac_rfl

/-- Evaluation of the equivariant box product `boxProdHom σX σY hσX hσY (a, b)`. -/
@[simp, grind =] theorem boxProdHom_apply
    (a : EquivariantPicard σX) (b : EquivariantPicard σY) :
    boxProdHom σX σY hσX hσY (a, b) =
      pullbackHom (Limits.pullback.fst (X ↘ S) (Y ↘ S))
          (Scheme.overDiagonalAction_comp_fst σX σY hσX hσY) a *
        pullbackHom (Limits.pullback.snd (X ↘ S) (Y ↘ S))
          (Scheme.overDiagonalAction_comp_snd σX σY hσX hσY) b := by rfl

/-- Forgetting $G$-linearizations intertwines `EquivariantPicard.boxProdHom` and
`fixedPicardBoxProdHom`. -/
theorem forgetToFixedHom_boxProdHom (a : EquivariantPicard σX) (b : EquivariantPicard σY) :
    forgetToFixedHom (Scheme.overDiagonalAction σX σY hσX hσY) (boxProdHom σX σY hσX hσY (a, b)) =
      fixedPicardBoxProdHom σX σY hσX hσY (forgetToFixedHom σX a, forgetToFixedHom σY b) := by
  obtain ⟨L, rfl⟩ := mk_surjective a; obtain ⟨K, rfl⟩ := mk_surjective b
  apply Subtype.ext
  rw [forgetToFixedHom_val, boxProdHom_apply, map_mul, pullbackHom_mk, pullbackHom_mk,
    forgetHom_mk, forgetHom_mk, fixedPicardBoxProdHom_apply_val, LineBundleClass.boxProdHom_apply,
    forgetToFixedHom_val, forgetToFixedHom_val, forgetHom_mk, forgetHom_mk,
    LineBundleClass.pullback_mk, LineBundleClass.pullback_mk]
  rfl

/-- **Obstruction multiplicativity on external box products**:
$\mathrm{obs}_G(a \boxtimes b) = p_1^* \mathrm{obs}_G(a) \cdot p_2^* \mathrm{obs}_G(b)$. -/
theorem dolgachevObstruction_boxProd (a : fixedPicardSubgroup σX) (b : fixedPicardSubgroup σY) :
    let _ := Scheme.globalUnitsMulDistribMulAction σX
    let _ := Scheme.globalUnitsMulDistribMulAction σY
    let _ := Scheme.globalUnitsMulDistribMulAction (Scheme.overDiagonalAction σX σY hσX hσY)
    dolgachevObstruction (Scheme.overDiagonalAction σX σY hσX hσY)
        (fixedPicardBoxProdHom σX σY hσX hσY (a, b)) =
      Scheme.globalUnitsH2PullbackHom (Limits.pullback.fst (X ↘ S) (Y ↘ S))
          (Scheme.overDiagonalAction_comp_fst σX σY hσX hσY) (dolgachevObstruction σX a) *
        Scheme.globalUnitsH2PullbackHom (Limits.pullback.snd (X ↘ S) (Y ↘ S))
          (Scheme.overDiagonalAction_comp_snd σX σY hσX hσY) (dolgachevObstruction σY b) := by
  dsimp only
  let _ := Scheme.globalUnitsMulDistribMulAction σX
  let _ := Scheme.globalUnitsMulDistribMulAction σY
  let _ := Scheme.globalUnitsMulDistribMulAction (Scheme.overDiagonalAction σX σY hσX hσY)
  change dolgachevObstruction _
      (fixedPicardPullbackHom (Limits.pullback.fst (X ↘ S) (Y ↘ S))
          (Scheme.overDiagonalAction_comp_fst σX σY hσX hσY) a *
        fixedPicardPullbackHom (Limits.pullback.snd (X ↘ S) (Y ↘ S))
          (Scheme.overDiagonalAction_comp_snd σX σY hσX hσY) b) = _
  rw [map_mul, dolgachevObstruction_pullback, dolgachevObstruction_pullback]

/-- Exact linearizability criterion for an external box product: $a \boxtimes b$ admits a
$G$-linearization iff the pulled-back Dolgachev obstructions of $a$ and $b$ cancel. -/
theorem mem_range_forgetToFixedHom_boxProd_iff
    (a : fixedPicardSubgroup σX) (b : fixedPicardSubgroup σY) :
    let _ := Scheme.globalUnitsMulDistribMulAction σX
    let _ := Scheme.globalUnitsMulDistribMulAction σY
    let _ := Scheme.globalUnitsMulDistribMulAction (Scheme.overDiagonalAction σX σY hσX hσY)
    fixedPicardBoxProdHom σX σY hσX hσY (a, b) ∈
        (forgetToFixedHom (Scheme.overDiagonalAction σX σY hσX hσY)).range ↔
      Scheme.globalUnitsH2PullbackHom (Limits.pullback.fst (X ↘ S) (Y ↘ S))
          (Scheme.overDiagonalAction_comp_fst σX σY hσX hσY) (dolgachevObstruction σX a) *
        Scheme.globalUnitsH2PullbackHom (Limits.pullback.snd (X ↘ S) (Y ↘ S))
          (Scheme.overDiagonalAction_comp_snd σX σY hσX hσY) (dolgachevObstruction σY b) = 1 := by
  dsimp only; let _ := Scheme.globalUnitsMulDistribMulAction σX
  let _ := Scheme.globalUnitsMulDistribMulAction σY
  let _ := Scheme.globalUnitsMulDistribMulAction (Scheme.overDiagonalAction σX σY hσX hσY)
  rw [range_forgetToFixedHom_eq_ker_dolgachevObstruction, MonoidHom.mem_ker,
    dolgachevObstruction_boxProd]

/-- **Dolgachev partner linearizability**: if $b_0 \in \mathrm{Pic}(Y)^G$ matches the pulled-back
obstruction of $a \in \mathrm{Pic}(X)^G$, then $a \boxtimes b_0^{-1}$ admits a $G$-linearization.
-/
theorem exists_partner_boxProd_linearizable (a : fixedPicardSubgroup σX)
    (hmatch : let _ := Scheme.globalUnitsMulDistribMulAction σX
      let _ := Scheme.globalUnitsMulDistribMulAction σY
      let _ := Scheme.globalUnitsMulDistribMulAction (Scheme.overDiagonalAction σX σY hσX hσY)
      ∃ b₀ : fixedPicardSubgroup σY,
        Scheme.globalUnitsH2PullbackHom (Limits.pullback.snd (X ↘ S) (Y ↘ S))
            (Scheme.overDiagonalAction_comp_snd σX σY hσX hσY) (dolgachevObstruction σY b₀) =
          Scheme.globalUnitsH2PullbackHom (Limits.pullback.fst (X ↘ S) (Y ↘ S))
            (Scheme.overDiagonalAction_comp_fst σX σY hσX hσY) (dolgachevObstruction σX a)) :
    ∃ b : fixedPicardSubgroup σY, ∃ E : EquivariantPicard (Scheme.overDiagonalAction σX σY hσX hσY),
      forgetToFixedHom (Scheme.overDiagonalAction σX σY hσX hσY) E =
        fixedPicardBoxProdHom σX σY hσX hσY (a, b) := by
  let _ := Scheme.globalUnitsMulDistribMulAction σX
  let _ := Scheme.globalUnitsMulDistribMulAction σY
  let _ := Scheme.globalUnitsMulDistribMulAction (Scheme.overDiagonalAction σX σY hσX hσY)
  obtain ⟨b₀, hb₀⟩ := hmatch
  exact ⟨b₀⁻¹, (mem_range_forgetToFixedHom_boxProd_iff σX σY hσX hσY a b₀⁻¹).mpr
    (by rw [map_inv, map_inv, hb₀, mul_inv_cancel])⟩

/-- **Dolgachev partner existence under surjective obstruction on the second factor**: if
$p_2^* \circ \mathrm{obs}_G \colon \mathrm{Pic}(Y)^G \to H^2(G, \Gamma(X \times_S Y,
\mathcal{O})^\times)$ is surjective, every $a \in \mathrm{Pic}(X)^G$ admits a partner
$b \in \mathrm{Pic}(Y)^G$ with $a \boxtimes b$ linearizable. -/
theorem exists_partner_boxProd_linearizable_of_surjective
    (hsurj : let _ := Scheme.globalUnitsMulDistribMulAction σY
      let _ := Scheme.globalUnitsMulDistribMulAction (Scheme.overDiagonalAction σX σY hσX hσY)
      Function.Surjective
        ((Scheme.globalUnitsH2PullbackHom (Limits.pullback.snd (X ↘ S) (Y ↘ S))
            (Scheme.overDiagonalAction_comp_snd σX σY hσX hσY)).comp (dolgachevObstruction σY)))
    (a : fixedPicardSubgroup σX) :
    ∃ b : fixedPicardSubgroup σY, ∃ E : EquivariantPicard (Scheme.overDiagonalAction σX σY hσX hσY),
      forgetToFixedHom (Scheme.overDiagonalAction σX σY hσX hσY) E =
        fixedPicardBoxProdHom σX σY hσX hσY (a, b) := by
  let _ := Scheme.globalUnitsMulDistribMulAction σX
  let _ := Scheme.globalUnitsMulDistribMulAction σY
  let _ := Scheme.globalUnitsMulDistribMulAction (Scheme.overDiagonalAction σX σY hσX hσY)
  exact exists_partner_boxProd_linearizable σX σY hσX hσY a (hsurj _)

end DiagonalBox

/-- Twisting an equivariant Picard class by any $1$-cocycle class preserves its underlying class in
$\mathrm{Pic}(X)^G$. -/
@[simp] theorem forgetToFixedHom_mul_cocycleH1Hom (σ : G →* Aut X) (E : EquivariantPicard σ)
    (c : let _ := Scheme.globalUnitsMulDistribMulAction σ
      groupCohomology.MulH1 G Γ(X, ⊤)ˣ) :
    let _ := Scheme.globalUnitsMulDistribMulAction σ
    forgetToFixedHom σ (E * cocycleH1Hom σ c) = forgetToFixedHom σ E := by
  dsimp only; let _ := Scheme.globalUnitsMulDistribMulAction σ
  have hc : forgetToFixedHom σ (cocycleH1Hom σ c) = 1 :=
    (mulExact_cocycleH1Hom_forgetToFixedHom σ _).mpr ⟨c, rfl⟩
  rw [map_mul, hc, mul_one]

/-- Twisting an equivariant Picard class by a $G$-invariant character preserves its underlying
class in $\mathrm{Pic}(X)^G$. -/
theorem forgetToFixedHom_mul_ofCharacter (σ : G →* Aut X) (E : EquivariantPicard σ)
    (χ : G →* Γ(X, ⊤)ˣ)
    (hχ : let _ := Scheme.globalUnitsMulDistribMulAction σ; ∀ g h : G, g • χ h = χ h) :
    forgetToFixedHom σ (E * mk (LinearizedInvertibleSheaf.ofCharacter σ χ hχ)) =
      forgetToFixedHom σ E := by
  let _ := Scheme.globalUnitsMulDistribMulAction σ
  rw [LinearizedInvertibleSheaf.ofCharacter_def, ← cocycleH1Hom_mk]
  exact forgetToFixedHom_mul_cocycleH1Hom σ E _

/-- Any two $G$-linearizations on the same underlying $G$-invariant Picard class differ by a
unique $1$-cocycle class in $H^1\bigl(G, \Gamma(X, \mathcal{O}_X)^\times\bigr)$. -/
theorem existsUnique_cocycleH1_mul_eq_of_forgetToFixedHom_eq (σ : G →* Aut X)
    {E₁ E₂ : EquivariantPicard σ} (h : forgetToFixedHom σ E₁ = forgetToFixedHom σ E₂) :
    let _ := Scheme.globalUnitsMulDistribMulAction σ
    ∃! c : groupCohomology.MulH1 G Γ(X, ⊤)ˣ, E₁ * cocycleH1Hom σ c = E₂ := by
  dsimp only; let _ := Scheme.globalUnitsMulDistribMulAction σ
  have hker : forgetToFixedHom σ (E₂ * E₁⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
  obtain ⟨c, hc⟩ := (mulExact_cocycleH1Hom_forgetToFixedHom σ _).mp hker
  have hEq : E₁ * cocycleH1Hom σ c = E₂ := by
    rw [hc, mul_comm E₁, mul_assoc, inv_mul_cancel, mul_one]
  exact ⟨c, hEq, fun c' hc' ↦ cocycleH1Hom_injective σ (mul_left_cancel (hc'.trans hEq.symm))⟩

/-- Scheme-level non-vacuity witness: for the trivial $\mathbb{Z}/2\mathbb{Z}$-action on
$\mathrm{Spec}\,\mathbb{Q}$, the obstruction target
$H^2\bigl(\mathbb{Z}/2\mathbb{Z}, \Gamma(\mathrm{Spec}\,\mathbb{Q}, \mathcal{O})^\times\bigr)$
is nontrivial. -/
theorem nontrivial_mulH2_specRat :
    let σ : Multiplicative (ZMod 2) →* Aut (Spec (.of ℚ)) := 1
    let _ := Scheme.globalUnitsMulDistribMulAction σ
    Nontrivial (groupCohomology.MulH2 (Multiplicative (ZMod 2)) Γ(Spec (.of ℚ), ⊤)ˣ) := by
  dsimp only; let σ : Multiplicative (ZMod 2) →* Aut (Spec (.of ℚ)) := 1
  let _ := Scheme.globalUnitsMulDistribMulAction σ
  let _ := groupCohomology.trivialMulDistribMulAction (Multiplicative (ZMod 2)) ℚˣ
  let e : ℚˣ ≃* Γ(Spec (.of ℚ), ⊤)ˣ :=
    Units.mapEquiv (Scheme.ΓSpecIso (.of ℚ)).commRingCatIsoToRingEquiv.symm.toMulEquiv
  have htriv : ∀ (g : Multiplicative (ZMod 2)) (u : Γ(Spec (.of ℚ), ⊤)ˣ), g • u = u := fun g u ↦ by
    ext; rw [Scheme.globalUnitsMulDistribMulAction_smul_val]
    have h1 : (σ g⁻¹).asIso.hom = 𝟙 (Spec (.of ℚ)) := rfl; rw [h1]; simp
  let f := groupCohomology.MulH2.map e.toMonoidHom fun g u ↦ (htriv g (e u)).symm
  let fInv := groupCohomology.MulH2.map e.symm.toMonoidHom fun g u ↦ by rw [htriv g u]; rfl
  have hf_inj : Function.Injective f := Function.LeftInverse.injective (g := fInv) fun q ↦ by
    refine QuotientGroup.induction_on q fun c ↦ ?_
    change groupCohomology.MulH2.mk _ _ _ = groupCohomology.MulH2.mk _ _ c
    congr 1; exact DFunLike.ext _ _ fun p ↦ e.symm_apply_apply (c p)
  obtain ⟨x, y, hxy⟩ := groupCohomology.nontrivial_mulH2_zmodTwo_ratUnits
  exact ⟨⟨f x, f y, fun h ↦ hxy (hf_inj h)⟩⟩

end EquivariantPicard

end BoxProducts

end TauCeti.AlgebraicGeometry
