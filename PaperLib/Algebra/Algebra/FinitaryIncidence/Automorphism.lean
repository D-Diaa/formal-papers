module

public import PaperLib.Algebra.Algebra.FinitaryIncidence.Idempotents

/-!
# Automorphism and Anti-Isomorphism Decompositions and Unique Bimodule Extensions

Let $(X, \le)$ and $(Y, \le)$ be arbitrary partially ordered sets and let $K$ be a commutative
semiring or field. Following Khripchenko and Brusamarello--Fornaroli--Santulo, this file develops
the structural classification of algebra isomorphisms and anti-isomorphisms of the finitary
incidence algebra `FinitaryIncidenceAlgebra K X` and their unique extensions to the full incidence
space `IncidenceAlgebra K X` and the Nagata idealization $D(X, K) = FI(X, K) \oplus I(X, K)$:

1. **Poset-induced algebra isomorphisms and anti-isomorphisms**: every poset isomorphism
   $\alpha : X \simeq_o Y$ induces `mapOrderIso` and `mapOrderAlgEquiv` ($\widehat{\alpha}$), and
   every poset anti-isomorphism $\mu : X \simeq_o Y^{\mathrm{op}}$ induces `mapAntiOrderAlgEquiv`
   ($\rho_\mu$), respecting matrix units, composition, conjugation, poset reconstruction, and
   involutions.
2. **Multiplicative cocycles and automorphisms**: multiplicative cocycles (`IsMultCocycle`) induce
   entrywise automorphisms `multAut` forming a subgroup `multAutSubgroup` of
   `FinitaryIncidenceAlgebra K X ≃ₐ[K] FinitaryIncidenceAlgebra K X`, which lies inside
   `AlgEquiv.innerSubgroup` whenever $X$ admits an element comparable to every vertex.
3. **Khripchenko--Brusamarello--Fornaroli--Santulo factorization**: over any field $K$, every
   $K$-algebra isomorphism $\eta : FI(X, K) \simeq_K FI(Y, K)$ factors as
   $\Psi_u \circ M_\sigma \circ \widehat{\alpha_\eta}$ (`exists_factorization_algEquiv`), and
   dually every $K$-algebra anti-isomorphism $\rho : FI(X, K) \simeq_K FI(Y, K)^{\mathrm{op}}$
   factors as $\Psi_u \circ M_\sigma \circ \rho_{\lambda_\rho}$
   (`exists_factorization_antiAlgEquiv`, `exists_factorization_antiAut`).
4. **Unique (anti-)semilinear bimodule extensions and idealization lifts**: every $K$-algebra
   isomorphism $\eta$ (resp. anti-isomorphism $\rho$) over a field $K$ extends to a *unique*
   $\eta$-semilinear (resp. $\rho$-anti-semilinear) bijection `extendBimoduleEquiv η`
   ($\overline{\eta}$) (resp. `extendAntiBimoduleEquiv ρ`, $\overline{\rho}$) from $I(X, K)$ to
   $I(Y, K)$, preserving Kronecker $\delta$, composition, inverses, and involutions, and bundling
   into canonical $D(X, K)$ lifts `liftAut` and `liftAntiAut`.

## Main declarations

- Poset-induced maps: `FinitaryIncidenceAlgebra.mapOrderIso`,
  `FinitaryIncidenceAlgebra.mapOrderAlgEquiv`, `FinitaryIncidenceAlgebra.mapAntiOrderAlgEquiv`,
  `FinitaryIncidenceAlgebra.mapOrderAlgEquiv_conj_mapAntiOrderAlgEquiv`,
  `FinitaryIncidenceAlgebra.isInvolution_mapAntiOrderAlgEquiv`.
- Multiplicative cocycles and automorphisms: `FinitaryIncidenceAlgebra.IsMultCocycle`,
  `FinitaryIncidenceAlgebra.multAut`, `FinitaryIncidenceAlgebra.multAutSubgroup`,
  `FinitaryIncidenceAlgebra.multAutSubgroup_le_innerSubgroup_of_exists_comparable`.
- Khripchenko / BFS factorization:
  `FinitaryIncidenceAlgebra.exists_multAut_trans_conj_of_inducedOrderIso_eq_refl`,
  `FinitaryIncidenceAlgebra.exists_factorization_algEquiv`,
  `FinitaryIncidenceAlgebra.exists_factorization_antiAlgEquiv`,
  `FinitaryIncidenceAlgebra.exists_factorization_antiAut`.
- Unique bimodule extensions and idealization lifts:
  `FinitaryIncidenceAlgebra.eq_id_of_isSemilinear_id`,
  `FinitaryIncidenceAlgebra.extendMapOrderLinearEquiv`,
  `FinitaryIncidenceAlgebra.extendMapAntiOrderLinearEquiv`,
  `FinitaryIncidenceAlgebra.extendMultAutLinearEquiv`,
  `FinitaryIncidenceAlgebra.extendBimoduleEquiv`,
  `FinitaryIncidenceAlgebra.extendAntiBimoduleEquiv`,
  `FinitaryIncidenceAlgebra.eq_extendBimoduleEquiv_of_isSemilinear`,
  `FinitaryIncidenceAlgebra.eq_extendAntiBimoduleEquiv_of_isAntiSemilinear`,
  `FinitaryIncidenceAlgebra.liftAut`, `FinitaryIncidenceAlgebra.liftAntiAut`.
-/

public section
open Function Set
namespace PaperLib.FinitaryIncidenceAlgebra

/-! ### 1. Poset-Induced Algebra Isomorphisms and Anti-Isomorphisms
(`\label{thm:alg-fi-automorphism-decomposition}`(a)) -/

section MapOrderIso

private def mapOrderElem {K X Y : Type*} [Zero K] [PartialOrder X] [PartialOrder Y]
    (α : X ≃o Y) (f : FinitaryIncidenceAlgebra K X) : FinitaryIncidenceAlgebra K Y where
  toFun y₁ y₂ := f (α.symm y₁) (α.symm y₂)
  eq_zero_of_not_le' _ _ hy := f.apply_eq_zero_of_not_le (mt α.symm.le_iff_le.mp hy)
  finite_offDiagSupport' y₁ y₂ := by
    refine ((f.finite_offDiagSupport (α.symm y₁) (α.symm y₂)).image (Prod.map α α)).subset ?_
    rintro ⟨u, v⟩ ⟨hy₁u, huv, hvy₂, hne⟩
    exact ⟨(α.symm u, α.symm v),
      ⟨α.symm.le_iff_le.mpr hy₁u, α.symm.lt_iff_lt.mpr huv, α.symm.le_iff_le.mpr hvy₂, hne⟩,
      Prod.ext (α.apply_symm_apply u) (α.apply_symm_apply v)⟩

/-- Ring isomorphism $FI(X, K) \simeq_{+\ast} FI(Y, K)$ induced by an order isomorphism
$\alpha : X \simeq_o Y$, sending $f \mapsto ((y_1, y_2) \mapsto f(\alpha^{-1}(y_1),
\alpha^{-1}(y_2)))$. -/
noncomputable def mapOrderIso (K : Type*) [Semiring K] {X Y : Type*} [PartialOrder X]
    [PartialOrder Y] (α : X ≃o Y) :
    FinitaryIncidenceAlgebra K X ≃+* FinitaryIncidenceAlgebra K Y where
  toFun := mapOrderElem α
  invFun := mapOrderElem α.symm
  left_inv f := ext fun _ _ _ ↦ by simp [mapOrderElem]
  right_inv g := ext fun _ _ _ ↦ by simp [mapOrderElem]
  map_mul' f g := ext fun y₁ y₂ _ ↦ by
    simp only [mapOrderElem, mk_apply, mul_apply]; exact (finsum_comp_equiv α.symm.toEquiv).symm
  map_add' _ _ := rfl

theorem mapOrderIso_def (K : Type*) [Semiring K] {X Y : Type*} [PartialOrder X] [PartialOrder Y]
    (α : X ≃o Y) (f : FinitaryIncidenceAlgebra K X) (y₁ y₂ : Y) :
    mapOrderIso K α f y₁ y₂ = f (α.symm y₁) (α.symm y₂) := (rfl)
@[simp, grind =] theorem mapOrderIso_apply {K X Y : Type*} [Semiring K] [PartialOrder X]
    [PartialOrder Y] (α : X ≃o Y) (f : FinitaryIncidenceAlgebra K X) (y₁ y₂ : Y) :
    mapOrderIso K α f y₁ y₂ = f (α.symm y₁) (α.symm y₂) := (rfl)
@[simp] theorem mapOrderIso_symm (K : Type*) [Semiring K] {X Y : Type*} [PartialOrder X]
    [PartialOrder Y] (α : X ≃o Y) : (mapOrderIso K α).symm = mapOrderIso K α.symm := (rfl)

section CommSemiringMap
variable (K : Type*) [CommSemiring K] {X Y Z : Type*} [PartialOrder X] [PartialOrder Y]
  [PartialOrder Z]

/-- $K$-algebra isomorphism $\widehat{\alpha} : FI(X, K) \simeq_K FI(Y, K)$ induced by an order
isomorphism $\alpha : X \simeq_o Y$. -/
noncomputable def mapOrderAlgEquiv (α : X ≃o Y) :
    FinitaryIncidenceAlgebra K X ≃ₐ[K] FinitaryIncidenceAlgebra K Y where
  __ := mapOrderIso K α
  commutes' c := ext fun y₁ y₂ _ ↦ by
    classical simp [mapOrderIso_apply, algebraMap_eq_diag, diag_apply]

theorem mapOrderAlgEquiv_def (α : X ≃o Y) (f : FinitaryIncidenceAlgebra K X) (y₁ y₂ : Y) :
    mapOrderAlgEquiv K α f y₁ y₂ = f (α.symm y₁) (α.symm y₂) := (rfl)
variable {K} in
@[simp, grind =] theorem mapOrderAlgEquiv_apply (α : X ≃o Y) (f : FinitaryIncidenceAlgebra K X)
    (y₁ y₂ : Y) : mapOrderAlgEquiv K α f y₁ y₂ = f (α.symm y₁) (α.symm y₂) := (rfl)
@[simp] theorem mapOrderAlgEquiv_symm (α : X ≃o Y) :
    (mapOrderAlgEquiv K α).symm = mapOrderAlgEquiv K α.symm := (rfl)
@[simp] theorem mapOrderAlgEquiv_refl :
    mapOrderAlgEquiv K (OrderIso.refl X) = AlgEquiv.refl := by ext f x₁ x₂ _; rfl

/-- `mapOrderAlgEquiv` is covariant: $\widehat{\beta \circ \alpha} = \widehat{\beta} \circ
\widehat{\alpha}$. -/
theorem mapOrderAlgEquiv_trans (α : X ≃o Y) (β : Y ≃o Z) :
    mapOrderAlgEquiv K (α.trans β) = (mapOrderAlgEquiv K α).trans (mapOrderAlgEquiv K β) := by
  ext f z₁ z₂ _; rfl
@[simp] theorem mapOrderAlgEquiv_diag (α : X ≃o Y) (d : X → K) :
    mapOrderAlgEquiv K α (diag d) = diag (d ∘ α.symm) := by
  ext y₁ y₂ _; classical simp [diag_apply]
@[simp] theorem mapOrderAlgEquiv_single (α : X ≃o Y) (x₁ x₂ : X) (r : K) :
    mapOrderAlgEquiv K α (single x₁ x₂ r) = single (α x₁) (α x₂) r := by
  ext y₁ y₂ _; classical simp only [mapOrderAlgEquiv_apply, single_apply]
  have hiff : (x₁ ≤ x₂ ∧ α.symm y₁ = x₁ ∧ α.symm y₂ = x₂) ↔
      (α x₁ ≤ α x₂ ∧ y₁ = α x₁ ∧ y₂ = α x₂) := by
    rw [← α.le_iff_le]; exact and_congr_right' (and_congr α.symm_apply_eq α.symm_apply_eq)
  by_cases hp : α x₁ ≤ α x₂ ∧ y₁ = α x₁ ∧ y₂ = α x₂
  · rw [ite_eq_left (hiff.mpr hp), ite_eq_left hp]
  · rw [ite_eq_right (mt hiff.mp hp), ite_eq_right hp]
@[simp] theorem mapOrderAlgEquiv_stdUnit (α : X ≃o Y) (x₁ x₂ : X) :
    mapOrderAlgEquiv K α (stdUnit x₁ x₂) = stdUnit (α x₁) (α x₂) :=
  mapOrderAlgEquiv_single K α x₁ x₂ 1
theorem mapOrderAlgEquiv_vertexIdem (α : X ≃o Y) (x : X) :
    mapOrderAlgEquiv K α (vertexIdem x) = vertexIdem (α x) :=
  mapOrderAlgEquiv_stdUnit K α x x

private def mapAntiOrderElem (μ : X ≃o Yᵒᵈ) (f : FinitaryIncidenceAlgebra K X) :
    FinitaryIncidenceAlgebra K Y where
  toFun y₁ y₂ := f (μ.symm (OrderDual.toDual y₂)) (μ.symm (OrderDual.toDual y₁))
  eq_zero_of_not_le' _ _ hy :=
    f.apply_eq_zero_of_not_le fun hle ↦ hy (μ.symm.le_iff_le.mp hle)
  finite_offDiagSupport' y₁ y₂ := by
    let φ : X × X → Y × Y := fun p ↦ (OrderDual.ofDual (μ p.2), OrderDual.ofDual (μ p.1))
    refine ((f.finite_offDiagSupport (μ.symm (OrderDual.toDual y₂))
      (μ.symm (OrderDual.toDual y₁))).image φ).subset ?_
    rintro ⟨u, v⟩ ⟨hy₁u, huv, hvy₂, hne⟩
    exact ⟨(μ.symm (OrderDual.toDual v), μ.symm (OrderDual.toDual u)),
      ⟨μ.symm.le_iff_le.mpr hvy₂, μ.symm.lt_iff_lt.mpr huv, μ.symm.le_iff_le.mpr hy₁u, hne⟩,
      Prod.ext (by simp [φ]) (by simp [φ])⟩

/-- $K$-algebra anti-isomorphism $\rho_\mu : FI(X, K) \simeq_K FI(Y, K)^{\mathrm{op}}$ induced by a
poset anti-isomorphism $\mu : X \simeq_o Y^{\mathrm{op}}$. -/
noncomputable def mapAntiOrderAlgEquiv (μ : X ≃o Yᵒᵈ) :
    FinitaryIncidenceAlgebra K X ≃ₐ[K] (FinitaryIncidenceAlgebra K Y)ᵐᵒᵖ where
  toFun f := MulOpposite.op (mapAntiOrderElem K μ f)
  invFun g := mapAntiOrderElem K (OrderIso.antiSymm μ) g.unop
  left_inv f := ext fun x₁ x₂ _ ↦ by
    change f (μ.symm (OrderDual.toDual ((OrderIso.antiSymm μ).symm (OrderDual.toDual x₁))))
      (μ.symm (OrderDual.toDual ((OrderIso.antiSymm μ).symm (OrderDual.toDual x₂)))) = f x₁ x₂; simp
  right_inv g := MulOpposite.unop_injective <| ext fun y₁ y₂ _ ↦ by
    change g.unop ((OrderIso.antiSymm μ).symm (OrderDual.toDual (μ.symm (OrderDual.toDual y₁))))
      ((OrderIso.antiSymm μ).symm (OrderDual.toDual (μ.symm (OrderDual.toDual y₂)))) =
      g.unop y₁ y₂; simp
  map_mul' f g := MulOpposite.unop_injective <| ext fun y₁ y₂ _ ↦ by
    simp only [MulOpposite.unop_op, MulOpposite.unop_mul, mapAntiOrderElem, mk_apply, mul_apply]
    let e : Y ≃ X := OrderDual.toDual.trans μ.symm.toEquiv
    have hreindex := finsum_comp_equiv e
      (f := fun z ↦ g z (μ.symm (OrderDual.toDual y₁)) * f (μ.symm (OrderDual.toDual y₂)) z)
    change (∑ᶠ z : X, f (μ.symm (OrderDual.toDual y₂)) z * g z (μ.symm (OrderDual.toDual y₁))) =
      ∑ᶠ w : Y, g (e w) (μ.symm (OrderDual.toDual y₁)) * f (μ.symm (OrderDual.toDual y₂)) (e w)
    rw [hreindex]; exact finsum_congr fun _ ↦ mul_comm _ _
  map_add' _ _ := rfl
  commutes' c := MulOpposite.unop_injective <| ext fun y₁ y₂ _ ↦ by
    classical simp [MulOpposite.unop_op, MulOpposite.algebraMap_apply, mapAntiOrderElem, mk_apply,
      algebraMap_eq_diag, diag_apply, eq_comm]

theorem mapAntiOrderAlgEquiv_def (μ : X ≃o Yᵒᵈ) (f : FinitaryIncidenceAlgebra K X) (y₁ y₂ : Y) :
    (mapAntiOrderAlgEquiv K μ f).unop y₁ y₂ =
      f (μ.symm (OrderDual.toDual y₂)) (μ.symm (OrderDual.toDual y₁)) := (rfl)
variable {K} in
@[simp, grind =] theorem unop_mapAntiOrderAlgEquiv_apply (μ : X ≃o Yᵒᵈ)
    (f : FinitaryIncidenceAlgebra K X) (y₁ y₂ : Y) :
    (mapAntiOrderAlgEquiv K μ f).unop y₁ y₂ =
      f (μ.symm (OrderDual.toDual y₂)) (μ.symm (OrderDual.toDual y₁)) := (rfl)
variable {K} in
@[simp, grind =] theorem mapAntiOrderAlgEquiv_symm_op_apply (μ : X ≃o Yᵒᵈ)
    (g : FinitaryIncidenceAlgebra K Y) (x₁ x₂ : X) :
    (mapAntiOrderAlgEquiv K μ).symm (MulOpposite.op g) x₁ x₂ =
      g (OrderDual.ofDual (μ x₂)) (OrderDual.ofDual (μ x₁)) := by
  change g ((OrderIso.antiSymm μ).symm (OrderDual.toDual x₂))
    ((OrderIso.antiSymm μ).symm (OrderDual.toDual x₁)) = _; simp
@[simp] theorem mapAntiOrderAlgEquiv_antiSymm (μ : X ≃o Yᵒᵈ) :
    AlgEquiv.antiSymm (mapAntiOrderAlgEquiv K μ) =
      mapAntiOrderAlgEquiv K (OrderIso.antiSymm μ) := by
  ext g; apply MulOpposite.unop_injective; ext x₁ x₂ _; simp [AlgEquiv.antiSymm_apply]
@[simp] theorem unop_mapAntiOrderAlgEquiv_diag (μ : X ≃o Yᵒᵈ) (d : X → K) :
    (mapAntiOrderAlgEquiv K μ (diag d)).unop =
      diag fun y ↦ d (μ.symm (OrderDual.toDual y)) := by
  ext y₁ y₂ _; classical simp only [unop_mapAntiOrderAlgEquiv_apply, diag_apply]
  by_cases h : y₁ = y₂
  · subst h; simp
  · have hne : μ.symm (OrderDual.toDual y₂) ≠ μ.symm (OrderDual.toDual y₁) := fun heq ↦
      h (OrderDual.toDual.injective (μ.symm.injective heq)).symm
    simp [h, hne]
@[simp] theorem unop_mapAntiOrderAlgEquiv_single (μ : X ≃o Yᵒᵈ) (x₁ x₂ : X) (r : K) :
    (mapAntiOrderAlgEquiv K μ (single x₁ x₂ r)).unop =
      single (OrderDual.ofDual (μ x₂)) (OrderDual.ofDual (μ x₁)) r := by
  ext y₁ y₂ _; classical simp only [unop_mapAntiOrderAlgEquiv_apply, single_apply]
  have hiff : (x₁ ≤ x₂ ∧ μ.symm (OrderDual.toDual y₂) = x₁ ∧
      μ.symm (OrderDual.toDual y₁) = x₂) ↔
      (OrderDual.ofDual (μ x₂) ≤ OrderDual.ofDual (μ x₁) ∧
        y₁ = OrderDual.ofDual (μ x₂) ∧ y₂ = OrderDual.ofDual (μ x₁)) := by
    refine and_congr μ.le_iff_le.symm ?_; rw [μ.symm_apply_eq, μ.symm_apply_eq, and_comm]; rfl
  by_cases hp : OrderDual.ofDual (μ x₂) ≤ OrderDual.ofDual (μ x₁) ∧
      y₁ = OrderDual.ofDual (μ x₂) ∧ y₂ = OrderDual.ofDual (μ x₁)
  · rw [ite_eq_left (hiff.mpr hp), ite_eq_left hp]
  · rw [ite_eq_right (mt hiff.mp hp), ite_eq_right hp]
@[simp] theorem unop_mapAntiOrderAlgEquiv_stdUnit (μ : X ≃o Yᵒᵈ) (x₁ x₂ : X) :
    (mapAntiOrderAlgEquiv K μ (stdUnit x₁ x₂)).unop =
      stdUnit (OrderDual.ofDual (μ x₂)) (OrderDual.ofDual (μ x₁)) :=
  unop_mapAntiOrderAlgEquiv_single K μ x₁ x₂ 1
theorem unop_mapAntiOrderAlgEquiv_vertexIdem (μ : X ≃o Yᵒᵈ) (x : X) :
    (mapAntiOrderAlgEquiv K μ (vertexIdem x)).unop = vertexIdem (OrderDual.ofDual (μ x)) :=
  unop_mapAntiOrderAlgEquiv_stdUnit K μ x x
/-- Composing two poset-induced anti-isomorphisms yields `mapOrderAlgEquiv` of `antiCompAnti`. -/
theorem mapAntiOrderAlgEquiv_antiCompAnti (μ₁ : X ≃o Yᵒᵈ) (μ₂ : Y ≃o Zᵒᵈ) :
    AlgEquiv.antiCompAnti (mapAntiOrderAlgEquiv K μ₁) (mapAntiOrderAlgEquiv K μ₂) =
      mapOrderAlgEquiv K (OrderIso.antiCompAnti μ₁ μ₂) := by
  ext f z₁ z₂ _; simp [AlgEquiv.antiCompAnti_apply]
/-- Precomposing `mapAntiOrderAlgEquiv K μ` with `mapOrderAlgEquiv K α` yields `isoCompAnti`. -/
theorem mapOrderAlgEquiv_trans_mapAntiOrderAlgEquiv (α : X ≃o Y) (μ : Y ≃o Zᵒᵈ) :
    (mapOrderAlgEquiv K α).trans (mapAntiOrderAlgEquiv K μ) =
      mapAntiOrderAlgEquiv K (OrderIso.isoCompAnti α μ) := by
  ext f; apply MulOpposite.unop_injective; ext z₁ z₂ _; simp
/-- Postcomposing `mapAntiOrderAlgEquiv K μ` with `AlgEquiv.op (mapOrderAlgEquiv K β)` yields
`antiCompIso`. -/
theorem mapAntiOrderAlgEquiv_trans_op_mapOrderAlgEquiv (μ : X ≃o Yᵒᵈ) (β : Y ≃o Z) :
    (mapAntiOrderAlgEquiv K μ).trans (AlgEquiv.op (mapOrderAlgEquiv K β)) =
      mapAntiOrderAlgEquiv K (OrderIso.antiCompIso μ β) := by
  ext f; apply MulOpposite.unop_injective; ext z₁ z₂ _; simp
/-- Conjugating a poset-induced anti-automorphism `mapAntiOrderAlgEquiv K μ` by
`mapOrderAlgEquiv K α` transports `μ` along `α` (`α ∘ μ ∘ α⁻¹`). -/
theorem mapOrderAlgEquiv_conj_mapAntiOrderAlgEquiv (α : X ≃o Y) (μ : X ≃o Xᵒᵈ) :
    (mapOrderAlgEquiv K α.symm).trans
      ((mapAntiOrderAlgEquiv K μ).trans (AlgEquiv.op (mapOrderAlgEquiv K α))) =
        mapAntiOrderAlgEquiv K (OrderIso.antiCompIso (OrderIso.isoCompAnti α.symm μ) α) := by
  ext f; apply MulOpposite.unop_injective; ext z₁ z₂ _; simp
variable {K} in
/-- Every poset involution $\mu : X \simeq_o X^{\mathrm{op}}$ induces an involutive $K$-algebra
anti-automorphism $\rho_\mu$. -/
theorem isInvolution_mapAntiOrderAlgEquiv {μ : X ≃o Xᵒᵈ} (hμ : Order.IsPosetInvolution μ) :
    AlgEquiv.IsInvolution (mapAntiOrderAlgEquiv K μ) := by
  rw [AlgEquiv.isInvolution_iff]; intro f; ext x₁ x₂ _; simp [hμ.symm_toDual]
end CommSemiringMap
/-- Round-trip: `inducedOrderIso` recovers `α` from `mapOrderAlgEquiv K α`. -/
@[simp] theorem inducedOrderIso_mapOrderAlgEquiv {K X Y : Type*} [Field K] [PartialOrder X]
    [PartialOrder Y] (α : X ≃o Y) : inducedOrderIso (mapOrderAlgEquiv K α) = α := by
  ext x; exact (eq_inducedOrderIso_of_conj (mapOrderAlgEquiv K α)
    ⟨1, by rw [mapOrderAlgEquiv_vertexIdem, Units.val_one, inv_one, Units.val_one, one_mul,
      mul_one]⟩).symm
/-- Round-trip: `inducedAntiOrderIso` recovers `μ` from `mapAntiOrderAlgEquiv K μ`. -/
@[simp] theorem inducedAntiOrderIso_mapAntiOrderAlgEquiv {K X Y : Type*} [Field K] [PartialOrder X]
    [PartialOrder Y] (μ : X ≃o Yᵒᵈ) : inducedAntiOrderIso (mapAntiOrderAlgEquiv K μ) = μ := by
  ext x
  have h := eq_inducedAntiOrderIso_of_conj (mapAntiOrderAlgEquiv K μ) (x := x) (y := μ x)
    ⟨1, by rw [unop_mapAntiOrderAlgEquiv_vertexIdem, Units.val_one, inv_one, Units.val_one,
      one_mul, mul_one]⟩
  exact congrArg OrderDual.ofDual h.symm
end MapOrderIso

/-! ### 2. Multiplicative Cocycles and Automorphisms
(`\label{thm:alg-fi-automorphism-decomposition}`(b)) -/

section MultCocycle
/-- A *multiplicative cocycle* on `(X, ≤)` valued in `M` satisfies `σ x z = σ x y * σ y z` whenever
`x ≤ y` and `y ≤ z`. -/
def IsMultCocycle {M X : Type*} [Monoid M] [LE X] (σ : X → X → M) : Prop :=
  ∀ ⦃x y z : X⦄, x ≤ y → y ≤ z → σ x z = σ x y * σ y z
theorem isMultCocycle_def {M X : Type*} [Monoid M] [LE X] (σ : X → X → M) :
    IsMultCocycle σ = ∀ ⦃x y z : X⦄, x ≤ y → y ≤ z → σ x z = σ x y * σ y z := (rfl)
@[grind =] theorem isMultCocycle_iff {M X : Type*} [Monoid M] [LE X] {σ : X → X → M} :
    IsMultCocycle σ ↔ ∀ ⦃x y z : X⦄, x ≤ y → y ≤ z → σ x z = σ x y * σ y z := .rfl
/-- Any multiplicative cocycle valued in a cancellative monoid (in particular `Kˣ`) satisfies
`σ x x = 1`. -/
theorem IsMultCocycle.apply_self {G X : Type*} [CancelMonoid G] [Preorder X]
    {σ : X → X → G} (hσ : IsMultCocycle σ) (x : X) : σ x x = 1 :=
  mul_left_cancel ((hσ le_rfl le_rfl).symm.trans (mul_one (σ x x)).symm)
theorem isMultCocycle_one {M X : Type*} [Monoid M] [LE X] :
    IsMultCocycle (1 : X → X → M) := fun _ _ _ _ _ ↦ (mul_one 1).symm
theorem IsMultCocycle.mul {M X : Type*} [CommMonoid M] [LE X] {σ₁ σ₂ : X → X → M}
    (h₁ : IsMultCocycle σ₁) (h₂ : IsMultCocycle σ₂) : IsMultCocycle (σ₁ * σ₂) :=
  fun _ _ _ hxy hyz ↦ by simp only [Pi.mul_apply, h₁ hxy hyz, h₂ hxy hyz, mul_mul_mul_comm]
theorem IsMultCocycle.inv {G X : Type*} [CommGroup G] [LE X] {σ : X → X → G}
    (hσ : IsMultCocycle σ) : IsMultCocycle σ⁻¹ := fun _ _ _ hxy hyz ↦ by
  simp only [Pi.inv_apply, hσ hxy hyz, mul_inv]
/-- Every multiplicative coboundary `(x, y) ↦ c x * (c y)⁻¹` is a multiplicative cocycle. -/
theorem isMultCocycle_coboundary {G X : Type*} [Group G] [LE X] (c : X → G) :
    IsMultCocycle (fun x y ↦ c x * (c y)⁻¹) := fun _ _ _ _ _ ↦ by simp [mul_assoc]
end MultCocycle

section MultAut
variable {K X : Type*} [CommSemiring K] [PartialOrder X]
private def multAutElem (σ : X → X → K) (f : FinitaryIncidenceAlgebra K X) :
    FinitaryIncidenceAlgebra K X where
  toFun x y := σ x y * f x y
  eq_zero_of_not_le' x y hxy := by rw [f.apply_eq_zero_of_not_le hxy, mul_zero]
  finite_offDiagSupport' x y :=
    (f.finite_offDiagSupport x y).subset fun _ hp ↦
      ⟨hp.1, hp.2.1, hp.2.2.1, right_ne_zero_of_mul hp.2.2.2⟩
/-- Multiplicative $K$-algebra automorphism $M_\sigma : FI(X, K) \simeq_K FI(X, K)$ associated to a
multiplicative cocycle $\sigma : X \to X \to K^\times$, acting entrywise via
$M_\sigma(f)(x, y) = \sigma(x, y) f(x, y)$. -/
noncomputable def multAut (σ : X → X → Kˣ) (hσ : IsMultCocycle σ) :
    FinitaryIncidenceAlgebra K X ≃ₐ[K] FinitaryIncidenceAlgebra K X where
  toFun := multAutElem fun x y ↦ (σ x y : K)
  invFun := multAutElem fun x y ↦ (↑(σ x y)⁻¹ : K)
  left_inv f := ext fun x y _ ↦ by
    change (↑(σ x y)⁻¹ : K) * ((σ x y : K) * f x y) = f x y
    rw [← mul_assoc, Units.inv_mul, one_mul]
  right_inv f := ext fun x y _ ↦ by
    change (σ x y : K) * ((↑(σ x y)⁻¹ : K) * f x y) = f x y
    rw [← mul_assoc, Units.mul_inv, one_mul]
  map_mul' f g := ext fun x y _ ↦ by
    change (σ x y : K) * (∑ᶠ z : X, f x z * g z y) =
      ∑ᶠ z : X, ((σ x z : K) * f x z) * ((σ z y : K) * g z y)
    rw [mul_finsum' _ (σ x y : K) (finite_support_mul f g x y)]
    refine finsum_congr fun z ↦ ?_
    by_cases hfxz : f x z = 0; · simp [hfxz]
    by_cases hgzy : g z y = 0; · simp [hgzy]
    rw [hσ (f.le_of_ne_zero hfxz) (g.le_of_ne_zero hgzy), Units.val_mul, mul_mul_mul_comm]
  map_add' f g := ext fun x y _ ↦ mul_add (σ x y : K) (f x y) (g x y)
  commutes' c := ext fun x y _ ↦ by
    change (σ x y : K) * algebraMap K (FinitaryIncidenceAlgebra K X) c x y =
      algebraMap K (FinitaryIncidenceAlgebra K X) c x y
    by_cases h : x = y
    · subst h; simp [hσ.apply_self x]
    · rw [algebraMap_apply_of_ne _ h, mul_zero]

section MultAutFixed
variable (σ : X → X → Kˣ) (hσ : IsMultCocycle σ)

theorem multAut_def (f : FinitaryIncidenceAlgebra K X) (x y : X) :
    multAut σ hσ f x y = (σ x y : K) * f x y := (rfl)
@[simp, grind =] theorem multAut_apply (f : FinitaryIncidenceAlgebra K X) (x y : X) :
    multAut σ hσ f x y = (σ x y : K) * f x y := (rfl)
@[simp] theorem multAut_symm : (multAut σ hσ).symm = multAut σ⁻¹ hσ.inv := by ext f x y _; rfl
@[simp] theorem multAut_diag (d : X → K) : multAut σ hσ (diag d) = diag d := by
  ext x y _; by_cases h : x = y
  · subst h; simp [hσ.apply_self x]
  · rw [multAut_apply, diag_apply_of_ne _ h, mul_zero]
@[simp] theorem multAut_single (x y : X) (r : K) :
    multAut σ hσ (single x y r) = single x y ((σ x y : K) * r) := by
  ext u v _; classical simp only [multAut_apply, single_apply]
  split_ifs with h
  · rw [h.2.1, h.2.2]
  · rw [mul_zero]
theorem multAut_stdUnit (x y : X) : multAut σ hσ (stdUnit x y) = (σ x y : K) • stdUnit x y := by
  rw [stdUnit_def, multAut_single, mul_one, ← stdUnit_def, smul_stdUnit_eq_single]
theorem multAut_vertexIdem (x : X) : multAut σ hσ (vertexIdem x) = vertexIdem x := by
  rw [multAut_stdUnit, hσ.apply_self x, Units.val_one, one_smul]
end MultAutFixed

@[simp] theorem multAut_one :
    multAut (1 : X → X → Kˣ) isMultCocycle_one = AlgEquiv.refl := by ext f x y _; simp
theorem multAut_mul {σ₁ σ₂ : X → X → Kˣ} (h₁ : IsMultCocycle σ₁) (h₂ : IsMultCocycle σ₂) :
    multAut (σ₁ * σ₂) (h₁.mul h₂) = (multAut σ₂ h₂).trans (multAut σ₁ h₁) := by
  ext f x y _; simp [mul_assoc]

variable (K X) in
/-- Subgroup of multiplicative cocycle automorphisms inside
`FinitaryIncidenceAlgebra K X ≃ₐ[K] FinitaryIncidenceAlgebra K X`. -/
def multAutSubgroup :
    Subgroup (FinitaryIncidenceAlgebra K X ≃ₐ[K] FinitaryIncidenceAlgebra K X) where
  carrier := {φ | ∃ (σ : X → X → Kˣ) (hσ : IsMultCocycle σ), φ = multAut σ hσ}
  one_mem' := ⟨1, isMultCocycle_one, multAut_one.symm⟩
  mul_mem' := by
    rintro _ _ ⟨σ₁, h₁, rfl⟩ ⟨σ₂, h₂, rfl⟩; exact ⟨σ₁ * σ₂, h₁.mul h₂, (multAut_mul h₁ h₂).symm⟩
  inv_mem' := by rintro _ ⟨σ, hσ, rfl⟩; exact ⟨σ⁻¹, hσ.inv, multAut_symm σ hσ⟩
variable (K X) in
theorem multAutSubgroup_def :
    (multAutSubgroup K X : Set (FinitaryIncidenceAlgebra K X ≃ₐ[K] FinitaryIncidenceAlgebra K X)) =
      {φ | ∃ (σ : X → X → Kˣ) (hσ : IsMultCocycle σ), φ = multAut σ hσ} := (rfl)
@[grind =] theorem mem_multAutSubgroup_iff
    {φ : FinitaryIncidenceAlgebra K X ≃ₐ[K] FinitaryIncidenceAlgebra K X} :
    φ ∈ multAutSubgroup K X ↔ ∃ (σ : X → X → Kˣ) (hσ : IsMultCocycle σ), φ = multAut σ hσ := .rfl
theorem multAut_mem_multAutSubgroup (σ : X → X → Kˣ) (hσ : IsMultCocycle σ) :
    multAut σ hσ ∈ multAutSubgroup K X := ⟨σ, hσ, rfl⟩

/-- When `X` contains an element `x₀` comparable to every element of `X`, every multiplicative
automorphism `multAut σ hσ` is implemented by conjugation with a diagonal unit `diagUnits c`. -/
theorem exists_diagUnits_conj_eq_multAut_of_exists_comparable
    (hcomp : ∃ x₀ : X, ∀ x : X, x ≤ x₀ ∨ x₀ ≤ x) (σ : X → X → Kˣ) (hσ : IsMultCocycle σ) :
    ∃ c : X → Kˣ, multAut σ hσ = AlgEquiv.conj (K := K) (diagUnits c) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hcomp
  let c : X → Kˣ := fun x ↦ if x ≤ x₀ then σ x x₀ else (σ x₀ x)⁻¹
  have hc_cob : ∀ {x y : X}, x ≤ y → c x * (c y)⁻¹ = σ x y := fun {x y} hxy ↦ by
    by_cases hy : y ≤ x₀
    · simp only [c, hxy.trans hy, hy, ↓reduceIte, hσ hxy hy, mul_inv_cancel_right]
    · have hx₀y := (hx₀ y).resolve_left hy
      by_cases hx : x ≤ x₀
      · simp only [c, hx, hy, ↓reduceIte, inv_inv, hσ hx hx₀y]
      · simp only [c, hx, hy, ↓reduceIte, inv_inv, hσ ((hx₀ x).resolve_left hx) hxy,
          inv_mul_cancel_left]
  refine ⟨c, AlgEquiv.ext fun f ↦ ext fun x y hxy ↦ ?_⟩
  rw [multAut_apply, AlgEquiv.conj_apply, val_diagUnits, val_inv_diagUnits, mul_diag_apply,
    diag_mul_apply, ← hc_cob hxy, Units.val_mul, mul_right_comm]

/-- **All-comparable innerness of multiplicative automorphisms**: if `X` admits an element
comparable to every vertex of `X`, then `multAutSubgroup K X ≤ AlgEquiv.innerSubgroup K _`. -/
theorem multAutSubgroup_le_innerSubgroup_of_exists_comparable
    (hcomp : ∃ x₀ : X, ∀ x : X, x ≤ x₀ ∨ x₀ ≤ x) :
    multAutSubgroup K X ≤ AlgEquiv.innerSubgroup K (FinitaryIncidenceAlgebra K X) := by
  intro φ hφ; rcases mem_multAutSubgroup_iff.mp hφ with ⟨σ, hσ, rfl⟩
  obtain ⟨c, hc⟩ := exists_diagUnits_conj_eq_multAut_of_exists_comparable hcomp σ hσ
  exact AlgEquiv.mem_innerSubgroup_iff.mpr ⟨diagUnits c, hc.symm⟩
end MultAut

@[simp] theorem inducedOrderIso_multAut {K X : Type*} [Field K] [PartialOrder X]
    (σ : X → X → Kˣ) (hσ : IsMultCocycle σ) :
    inducedOrderIso (multAut σ hσ) = OrderIso.refl X := by
  ext x; exact (eq_inducedOrderIso_of_conj (multAut σ hσ)
    ⟨1, by rw [multAut_vertexIdem, Units.val_one, inv_one, Units.val_one, one_mul,
      mul_one]; rfl⟩).symm

/-! ### 3. Khripchenko--Brusamarello--Fornaroli--Santulo Factorization
(`\label{thm:alg-fi-automorphism-decomposition}`(c)) -/
section Factorization

private theorem exists_maximal_finset {Y : Type*} [PartialOrder Y] :
    ∀ (s : Finset Y), s.Nonempty → ∃ a ∈ s, ∀ b ∈ s, a ≤ b → a = b := by
  classical
  intro s; induction s using Finset.induction_on with
  | empty => intro h; exact absurd h Finset.not_nonempty_empty
  | insert c s _ ih =>
    intro _; rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨c, Finset.mem_singleton_self c, fun _ hb _ ↦ (Finset.mem_singleton.mp hb).symm⟩
    · obtain ⟨m, hms, hmax⟩ := ih hs
      by_cases hmc : m ≤ c
      · refine ⟨c, Finset.mem_insert_self c s, fun b hb hcb ↦ ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hbs
        · rfl
        · exact le_antisymm hcb (hmax b hbs (hmc.trans hcb) ▸ hmc)
      · refine ⟨m, Finset.mem_insert_of_mem hms, fun b hb hmb ↦ ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hbs
        · exact absurd hmb hmc
        · exact hmax b hbs hmb

variable {K X Y : Type*} [Field K] [PartialOrder X] [PartialOrder Y]

private theorem sep_subset_diag_of_inducedOrderIso_eq_refl
    (θ : FinitaryIncidenceAlgebra K Y ≃ₐ[K] FinitaryIncidenceAlgebra K Y)
    (hθ : inducedOrderIso θ = OrderIso.refl Y) (x y : Y) (A : Set Y) [DecidablePred (· ∈ A)]
    {a b : Y} (hxa : x ≤ a) (hby : b ≤ y)
    (hfb : θ (vertexIdem b) a b ≠ 0) (hiff : a ∈ A ↔ b ∉ A) :
    ∃ z : Y, a < z ∧ z ≤ b ∧
      (a, z) ∈ (θ (diag fun w ↦ if w ∈ A then 1 else 0)).offDiagSupport x y ∧
      θ (vertexIdem b) z b ≠ 0 := by
  classical
  let f : Y → FinitaryIncidenceAlgebra K Y := fun w ↦ θ (vertexIdem w)
  have hf_diag : ∀ w z : Y, f w z z = if z = w then 1 else 0 := fun w z ↦ by
    obtain ⟨v, hv⟩ := exists_unit_map_vertexIdem_eq θ w
    rw [hθ] at hv; change θ (vertexIdem w) z z = _
    rw [hv, conj_units_apply_self_of_comm, stdUnit_apply]; simp
  let dA : FinitaryIncidenceAlgebra K Y := diag fun w ↦ if w ∈ A then 1 else 0
  let hA : FinitaryIncidenceAlgebra K Y := θ dA
  have hhA_mul : ∀ w : Y, hA * f w = if w ∈ A then f w else 0 := fun w ↦ by
    have hd : dA * vertexIdem w = if w ∈ A then vertexIdem w else 0 := by
      by_cases hw : w ∈ A
      · ext u v _; simp only [dA, hw, ↓reduceIte, diag_mul_apply, stdUnit_apply]
        split_ifs with h₁ h₂ h₂
        · rw [one_mul]
        · rw [one_mul]
        · exfalso; exact h₁ (h₂.2.1 ▸ hw)
        · rw [zero_mul]
      · ext u v _; simp only [dA, hw, ↓reduceIte, diag_mul_apply, stdUnit_apply, zero_apply]
        split_ifs with h₁ h₂
        · exfalso; exact hw (h₂.2.1 ▸ h₁)
        · rw [mul_zero]
        · rw [zero_mul]
        · rw [zero_mul]
    simpa [hA, f, apply_ite θ] using congrArg θ hd
  have hhA_diag : ∀ z : Y, hA z z = if z ∈ A then 1 else 0 := fun z ↦ by
    have hz := congrArg (fun g : FinitaryIncidenceAlgebra K Y ↦ g z z) (hhA_mul z)
    rw [mul_apply_self, hf_diag z z, ite_eq_left rfl, mul_one] at hz
    rw [hz]; by_cases h : z ∈ A <;> simp [h, hf_diag z z]
  by_contra! hall
  have hsum_single : (hA * f b) a b = (if a ∈ A then 1 else 0) * f b a b := by
    rw [mul_apply, finsum_eq_single _ a, hhA_diag a]; intro z hza
    by_cases haz : a ≤ z
    · by_cases hzb : z ≤ b
      · have haz_lt : a < z := lt_of_le_of_ne haz hza.symm
        by_cases hhz : hA a z = 0
        · rw [hhz, zero_mul]
        · rw [hall z haz_lt hzb ⟨hxa, haz_lt, hzb.trans hby, hhz⟩, mul_zero]
      · rw [apply_eq_zero_of_not_le hzb (f b), mul_zero]
    · rw [apply_eq_zero_of_not_le haz hA, zero_mul]
  have hRHS : (hA * f b) a b = (if b ∈ A then 1 else 0) * f b a b := by
    rw [hhA_mul b]; split_ifs <;> simp
  have heq := hsum_single.symm.trans hRHS
  by_cases ha : a ∈ A
  · have hb : b ∉ A := hiff.mp ha
    simp only [ha, hb, ↓reduceIte, one_mul, zero_mul] at heq; exact hfb heq
  · have hb : b ∈ A := not_not.mp (mt hiff.mpr ha)
    simp only [ha, hb, ↓reduceIte, one_mul, zero_mul] at heq; exact hfb heq.symm

private theorem not_infinite_offDiag_of_infinite_fst {S : Set (Y × Y)}
    (hS : ∀ ⦃a b : Y⦄, (a, b) ∈ S → a < b)
    (hsep : ∀ (A : Set Y) [DecidablePred (· ∈ A)], ∃ F : Set Y, F.Finite ∧
      ∀ ⦃a b : Y⦄, (a, b) ∈ S → (a ∈ A ↔ b ∉ A) → a ∈ F) :
    ¬ (Prod.fst '' S).Infinite := by
  classical
  intro hA₀_inf
  let A₀ : Set Y := Prod.fst '' S
  let bWit : Y → Y := fun a ↦ if ha : a ∈ A₀ then ha.choose.2 else a
  have hbWit : ∀ {a : Y}, a ∈ A₀ → (a, bWit a) ∈ S := fun {a} ha ↦ by
    simp only [bWit, ha, ↓reduceDIte]
    have hspec := ha.choose_spec
    exact (Prod.ext hspec.2.symm rfl : (a, ha.choose.2) = ha.choose).symm ▸ hspec.1
  let pick : Finset Y → Finset Y → Y := fun P Q ↦
    ((hA₀_inf.sdiff (P ∪ Q).finite_toSet).nonempty).choose
  have hpick_spec : ∀ P Q : Finset Y, pick P Q ∈ A₀ ∧ pick P Q ∉ P ∧ pick P Q ∉ Q := fun P Q ↦ by
    have h := ((hA₀_inf.sdiff (P ∪ Q).finite_toSet).nonempty).choose_spec
    exact ⟨h.1, fun hp ↦ h.2 (Finset.mem_coe.mpr (Finset.mem_union_left Q hp)),
      fun hq ↦ h.2 (Finset.mem_coe.mpr (Finset.mem_union_right P hq))⟩
  let step : Finset Y × Finset Y → Finset Y × Finset Y := fun pq ↦
    let a := pick pq.1 pq.2
    if bWit a ∈ pq.1 then (pq.1, insert a pq.2) else (insert a pq.1, insert (bWit a) pq.2)
  let PQ : ℕ → Finset Y × Finset Y := fun k ↦ step^[k] (∅, ∅)
  have hPQ_succ : ∀ k : ℕ, PQ (k + 1) = step (PQ k) := fun k ↦
    Function.iterate_succ_apply' step k (∅, ∅)
  have hmono : ∀ k : ℕ, (PQ k).1 ⊆ (PQ (k + 1)).1 ∧ (PQ k).2 ⊆ (PQ (k + 1)).2 := fun k ↦ by
    rw [hPQ_succ]; dsimp only [step]; split_ifs
    · exact ⟨Finset.Subset.refl _, Finset.subset_insert _ _⟩
    · exact ⟨Finset.subset_insert _ _, Finset.subset_insert _ _⟩
  have hmono_le : ∀ {k m : ℕ}, k ≤ m → (PQ k).1 ⊆ (PQ m).1 ∧ (PQ k).2 ⊆ (PQ m).2 := by
    intro k m hkm; induction m with
    | zero =>
      obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hkm
      exact ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
    | succ m ih =>
      rcases Nat.of_le_succ hkm with hle | rfl
      · exact ⟨(ih hle).1.trans (hmono m).1, (ih hle).2.trans (hmono m).2⟩
      · exact ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
  have hdisj : ∀ k : ℕ, Disjoint (PQ k).1 (PQ k).2 := by
    intro k; induction k with
    | zero => simp [PQ]
    | succ k ih =>
      rw [hPQ_succ]; dsimp only [step]
      obtain ⟨haA₀, haP, haQ⟩ := hpick_spec (PQ k).1 (PQ k).2
      have hba_ne := (hS (hbWit haA₀)).ne'
      split_ifs with hbP
      · exact Finset.disjoint_insert_right.mpr ⟨haP, ih⟩
      · rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right]
        exact ⟨by rw [Finset.mem_insert, not_or]; exact ⟨hba_ne.symm, haQ⟩, hbP, ih⟩
  let aSeq : ℕ → Y := fun k ↦ pick (PQ k).1 (PQ k).2
  have haSeq_inj : Injective aSeq := by
    have hlt : ∀ {k m : ℕ}, k < m → aSeq k ≠ aSeq m := fun {k m} hkm heq ↦ by
      have hmem_succ : aSeq k ∈ (PQ (k + 1)).1 ∪ (PQ (k + 1)).2 := by
        rw [hPQ_succ]; dsimp only [step, aSeq]; split_ifs <;> simp
      have hsub := hmono_le (Nat.succ_le_of_lt hkm)
      have hmem_m : aSeq k ∈ (PQ m).1 ∪ (PQ m).2 :=
        (Finset.mem_union.mp hmem_succ).elim (fun h₁ ↦ Finset.mem_union_left _ (hsub.1 h₁))
          fun h₂ ↦ Finset.mem_union_right _ (hsub.2 h₂)
      rw [heq] at hmem_m; obtain ⟨_, hnP, hnQ⟩ := hpick_spec (PQ m).1 (PQ m).2
      exact (Finset.mem_union.mp hmem_m).elim hnP hnQ
    intro k m heq; rcases lt_trichotomy k m with h | rfl | h
    · exact absurd heq (hlt h)
    · rfl
    · exact absurd heq.symm (hlt h)
  let A : Set Y := ⋃ m : ℕ, ((PQ m).1 : Set Y)
  have hnot_A_of_Q : ∀ {m : ℕ} {z : Y}, z ∈ (PQ m).2 → z ∉ A := by
    rintro m z hzQ hmA; obtain ⟨n, hzn⟩ := mem_iUnion.mp hmA
    exact Finset.disjoint_left.mp (hdisj (max m n))
      ((hmono_le (Nat.le_max_right m n)).1 hzn) ((hmono_le (Nat.le_max_left m n)).2 hzQ)
  have haSeq_iff : ∀ k : ℕ, aSeq k ∈ A ↔ bWit (aSeq k) ∉ A := fun k ↦ by
    by_cases hbP : bWit (aSeq k) ∈ (PQ k).1
    · have hbP' : bWit (pick (PQ k).1 (PQ k).2) ∈ (PQ k).1 := hbP
      have haQ : aSeq k ∈ (PQ (k + 1)).2 := by
        rw [hPQ_succ]; dsimp only [step, aSeq]; simp only [hbP', ↓reduceIte]
        exact Finset.mem_insert_self _ _
      exact iff_of_false (hnot_A_of_Q haQ) (not_not.mpr (mem_iUnion.mpr ⟨k, hbP⟩))
    · have hbP' : bWit (pick (PQ k).1 (PQ k).2) ∉ (PQ k).1 := hbP
      have haP : aSeq k ∈ (PQ (k + 1)).1 := by
        rw [hPQ_succ]; dsimp only [step, aSeq]; simp only [hbP', ↓reduceIte]
        exact Finset.mem_insert_self _ _
      have hbQ : bWit (aSeq k) ∈ (PQ (k + 1)).2 := by
        rw [hPQ_succ]; dsimp only [step, aSeq]; simp only [hbP', ↓reduceIte]
        exact Finset.mem_insert_self _ _
      exact iff_of_true (mem_iUnion.mpr ⟨k + 1, haP⟩) (hnot_A_of_Q hbQ)
  obtain ⟨F, hF_fin, hF_mem⟩ := hsep A
  exact (Set.infinite_range_of_injective haSeq_inj).mono
    (by rintro _ ⟨k, rfl⟩; exact hF_mem (hbWit (hpick_spec (PQ k).1 (PQ k).2).1) (haSeq_iff k))
    hF_fin

private theorem finite_offDiag_of_inducedOrderIso_eq_refl
    (θ : FinitaryIncidenceAlgebra K Y ≃ₐ[K] FinitaryIncidenceAlgebra K Y)
    (hθ : inducedOrderIso θ = OrderIso.refl Y) (x y : Y) :
    {p : Y × Y | x ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ y ∧ θ (vertexIdem p.2) p.1 p.2 ≠ 0}.Finite := by
  classical
  let f : Y → FinitaryIncidenceAlgebra K Y := fun b ↦ θ (vertexIdem b)
  let S : Set (Y × Y) := {p : Y × Y | x ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ y ∧ f p.2 p.1 p.2 ≠ 0}
  by_contra hS_inf; have hS_inf' : S.Infinite := hS_inf
  let A₀ : Set Y := Prod.fst '' S
  have hA₀ : A₀.Finite := by
    by_contra hA₀_inf
    refine not_infinite_offDiag_of_infinite_fst (S := S) (fun _ _ h ↦ h.2.1) (fun A _ ↦ ?_) hA₀_inf
    let hA := θ (diag fun w ↦ if w ∈ A then 1 else 0)
    refine ⟨Prod.fst '' hA.offDiagSupport x y, (hA.finite_offDiagSupport x y).image Prod.fst, ?_⟩
    intro a b hab hiff
    obtain ⟨z, _, _, hz, _⟩ :=
      sep_subset_diag_of_inducedOrderIso_eq_refl θ hθ x y A hab.1 hab.2.2.1 hab.2.2.2 hiff
    exact ⟨(a, z), hz, rfl⟩
  let B_of : Y → Set Y := fun a ↦ {b : Y | (a, b) ∈ S}
  let A_inf : Set Y := {a ∈ A₀ | (B_of a).Infinite}
  have hA_inf_fin : A_inf.Finite := hA₀.subset (sep_subset _ _)
  have hA_inf_ne : A_inf.Nonempty := by
    by_contra h_empty; rw [not_nonempty_iff_eq_empty] at h_empty
    have hfin_all : ∀ a ∈ A₀, (B_of a).Finite := fun a ha ↦ by
      by_contra hinf; exact Set.notMem_empty a (h_empty ▸ ⟨ha, hinf⟩)
    have hS_sub : S ⊆ ⋃ a ∈ A₀, (fun b ↦ (a, b)) '' B_of a := by
      rintro ⟨a, b⟩ hab; exact mem_iUnion₂.mpr ⟨a, ⟨(a, b), hab, rfl⟩, ⟨b, hab, rfl⟩⟩
    exact hS_inf' ((hA₀.biUnion fun a ha ↦ (hfin_all a ha).image _).subset hS_sub)
  obtain ⟨aStar, haStar_mem, haStar_max⟩ :=
    exists_maximal_finset hA_inf_fin.toFinset (hA_inf_fin.toFinset_nonempty.mpr hA_inf_ne)
  have haStar_in : aStar ∈ A_inf := hA_inf_fin.mem_toFinset.mp haStar_mem
  let hAStar := θ (diag fun w ↦ if w ∈ ({aStar} : Set Y) then 1 else 0)
  let Z₀ : Set Y := {z : Y | (aStar, z) ∈ hAStar.offDiagSupport x y}
  have hZ₀_fin : Z₀.Finite :=
    ((hAStar.finite_offDiagSupport x y).image Prod.snd).subset fun z hz ↦ ⟨(aStar, z), hz, rfl⟩
  have hcover : B_of aStar ⊆ ⋃ z ∈ Z₀, {b ∈ B_of aStar | z ≤ b ∧ f b z b ≠ 0} := fun b hb ↦ by
    obtain ⟨z, _, hzb, hz_mem, hfb⟩ := sep_subset_diag_of_inducedOrderIso_eq_refl θ hθ x y
      ({aStar} : Set Y) hb.1 hb.2.2.1 hb.2.2.2 (by simp [hb.2.1.ne'])
    exact mem_iUnion₂.mpr ⟨z, hz_mem, ⟨hb, hzb, hfb⟩⟩
  have hex_zStar : ∃ z ∈ Z₀, {b ∈ B_of aStar | z ≤ b ∧ f b z b ≠ 0}.Infinite := by
    by_contra! hall_fin; exact haStar_in.2 ((hZ₀_fin.biUnion hall_fin).subset hcover)
  obtain ⟨zStar, hzStar_Z₀, hW_inf⟩ := hex_zStar
  have haStar_lt_zStar : aStar < zStar := hzStar_Z₀.2.1
  let W' := {b ∈ B_of aStar | zStar ≤ b ∧ f b zStar b ≠ 0} \ {zStar}
  have hW'_sub : W' ⊆ B_of zStar := by
    rintro b ⟨⟨hbS, hzle, hfb⟩, hbz⟩
    exact ⟨hbS.1.trans haStar_lt_zStar.le, lt_of_le_of_ne hzle (fun h ↦ hbz h.symm),
      hbS.2.2.1, hfb⟩
  have hzStar_B_inf : (B_of zStar).Infinite := (hW_inf.sdiff (finite_singleton zStar)).mono hW'_sub
  obtain ⟨b₀, hb₀⟩ := hzStar_B_inf.nonempty
  have hzStar_A_inf : zStar ∈ A_inf := ⟨⟨(zStar, b₀), hb₀, rfl⟩, hzStar_B_inf⟩
  exact haStar_lt_zStar.ne
    (haStar_max zStar (hA_inf_fin.mem_toFinset.mpr hzStar_A_inf) haStar_lt_zStar.le)

/-- Every `K`-algebra automorphism `θ` of `FinitaryIncidenceAlgebra K Y` over a field `K` inducing
`OrderIso.refl Y` factors as `(multAut σ hσ).trans (AlgEquiv.conj u)`. -/
theorem exists_multAut_trans_conj_of_inducedOrderIso_eq_refl
    (θ : FinitaryIncidenceAlgebra K Y ≃ₐ[K] FinitaryIncidenceAlgebra K Y)
    (hθ : inducedOrderIso θ = OrderIso.refl Y) :
    ∃ (σ : Y → Y → Kˣ) (hσ : IsMultCocycle σ) (u : (FinitaryIncidenceAlgebra K Y)ˣ),
      θ = (multAut σ hσ).trans (AlgEquiv.conj u) := by
  classical
  let f : Y → FinitaryIncidenceAlgebra K Y := fun b ↦ θ (vertexIdem b)
  have hf_diag : ∀ b z : Y, f b z z = if z = b then 1 else 0 := fun b z ↦ by
    obtain ⟨v, hv⟩ := exists_unit_map_vertexIdem_eq θ b
    rw [hθ] at hv; change θ (vertexIdem b) z z = _
    rw [hv, conj_units_apply_self_of_comm, stdUnit_apply]; simp
  let uElem : FinitaryIncidenceAlgebra K Y :=
    { toFun a b := f b a b
      eq_zero_of_not_le' a b hab := apply_eq_zero_of_not_le hab (f b)
      finite_offDiagSupport' := finite_offDiag_of_inducedOrderIso_eq_refl θ hθ }
  have hu_unit : IsUnit uElem := isUnit_iff.mpr fun z ↦ by
    change IsUnit (f z z z); rw [hf_diag z z, ite_eq_left rfl]; exact isUnit_one
  let u : (FinitaryIncidenceAlgebra K Y)ˣ := hu_unit.unit
  have hfu : ∀ z : Y, f z * (u : FinitaryIncidenceAlgebra K Y) =
      (u : FinitaryIncidenceAlgebra K Y) * vertexIdem z := fun z ↦ by
    rw [IsUnit.unit_spec hu_unit]; ext a b _; rw [mul_stdUnit_apply le_rfl]
    change (f z * f b) a b = _
    have hidem : vertexIdem z * vertexIdem b =
        (if z = b then vertexIdem b else 0 : FinitaryIncidenceAlgebra K Y) := by
      split_ifs with h
      · subst h; exact stdUnit_mul_stdUnit_same le_rfl le_rfl
      · exact stdUnit_mul_stdUnit_of_ne h
    have hprod : f z * f b = if z = b then f b else 0 := by
      simpa [f, ← map_mul, apply_ite θ] using congrArg θ hidem
    rw [hprod]; split_ifs with hzb hbz hbz
    · subst hzb; rfl
    · exfalso; exact hbz hzb.symm
    · exfalso; exact hzb hbz.symm
    · rfl
  let ψ : FinitaryIncidenceAlgebra K Y ≃ₐ[K] FinitaryIncidenceAlgebra K Y :=
    θ.trans (AlgEquiv.conj (K := K) u).symm
  have hψ_idem : ∀ z : Y, ψ (vertexIdem z) = vertexIdem z := fun z ↦ by
    rw [AlgEquiv.trans_apply, AlgEquiv.conj_symm_apply, mul_assoc, hfu z, ← mul_assoc, u.inv_mul,
      one_mul]
  have hψ_std : ∀ (φ : FinitaryIncidenceAlgebra K Y ≃ₐ[K] FinitaryIncidenceAlgebra K Y),
      (∀ z : Y, φ (vertexIdem z) = vertexIdem z) → ∀ {a b : Y}, a ≤ b →
        φ (stdUnit a b) = (φ (stdUnit a b) a b) • stdUnit a b := fun φ hφ {a b} hab ↦ by
    calc φ (stdUnit a b)
        = φ (vertexIdem a * stdUnit a b * vertexIdem b) := by
          rw [stdUnit_mul_stdUnit_same le_rfl hab, stdUnit_mul_stdUnit_same hab le_rfl]
      _ = vertexIdem a * φ (stdUnit a b) * vertexIdem b := by simp [map_mul, hφ]
      _ = (φ (stdUnit a b) a b) • stdUnit a b := vertexIdem_mul_mul_vertexIdem a b _
  have hψ_symm_idem : ∀ z : Y, ψ.symm (vertexIdem z) = vertexIdem z := fun z ↦
    ψ.injective (by rw [ψ.apply_symm_apply, hψ_idem z])
  have hinv_entry : ∀ {a b : Y}, a ≤ b →
      ψ (stdUnit a b) a b * ψ.symm (stdUnit a b) a b = 1 := fun {a b} hab ↦ by
    have h1 : (stdUnit a b : FinitaryIncidenceAlgebra K Y) =
        (ψ.symm (stdUnit a b) a b * ψ (stdUnit a b) a b) • stdUnit a b := by
      calc (stdUnit a b : FinitaryIncidenceAlgebra K Y)
          = ψ (ψ.symm (stdUnit a b)) := (ψ.apply_symm_apply _).symm
        _ = ψ ((ψ.symm (stdUnit a b) a b) • stdUnit a b) :=
            congrArg ψ (hψ_std ψ.symm hψ_symm_idem hab)
        _ = (ψ.symm (stdUnit a b) a b) • ((ψ (stdUnit a b) a b) • stdUnit a b) :=
            (map_smul ψ _ _).trans (congrArg _ (hψ_std ψ hψ_idem hab))
        _ = (ψ.symm (stdUnit a b) a b * ψ (stdUnit a b) a b) • stdUnit a b :=
            smul_smul _ _ _
    have heval := congrArg (fun g : FinitaryIncidenceAlgebra K Y ↦ g a b) h1
    rw [smul_apply, stdUnit_apply_self hab, smul_eq_mul, mul_one] at heval
    rw [mul_comm, ← heval]
  let σ : Y → Y → Kˣ := fun a b ↦
    if hab : a ≤ b then
      ⟨ψ (stdUnit a b) a b, ψ.symm (stdUnit a b) a b, hinv_entry hab,
        mul_comm (ψ (stdUnit a b) a b) _ ▸ hinv_entry hab⟩
    else 1
  have hσ_val : ∀ {a b : Y}, a ≤ b → (σ a b : K) = ψ (stdUnit a b) a b := fun {a b} hab ↦ by
    simp [σ, hab]
  have hσ : IsMultCocycle σ := fun a z b haz hzb ↦ by
    have hab : a ≤ b := haz.trans hzb
    apply Units.ext; rw [Units.val_mul, hσ_val hab, hσ_val haz, hσ_val hzb]
    have hmul : ψ (stdUnit a b) =
        (ψ (stdUnit a z) a z * ψ (stdUnit z b) z b) • stdUnit a b := by
      calc ψ (stdUnit a b)
          = ψ (stdUnit a z * stdUnit z b) := by rw [stdUnit_mul_stdUnit_same haz hzb]
        _ = ψ (stdUnit a z) * ψ (stdUnit z b) := map_mul ψ _ _
        _ = ((ψ (stdUnit a z) a z) • stdUnit a z) *
              ((ψ (stdUnit z b) z b) • stdUnit z b) :=
            congrArg₂ (· * ·) (hψ_std ψ hψ_idem haz) (hψ_std ψ hψ_idem hzb)
        _ = (ψ (stdUnit a z) a z * ψ (stdUnit z b) z b) • stdUnit a b := by
            rw [smul_mul_smul_comm, stdUnit_mul_stdUnit_same haz hzb]
    simpa [single_apply_self hab] using
      congrArg (fun g : FinitaryIncidenceAlgebra K Y ↦ g a b) hmul
  have hψ_eq : ψ = multAut σ hσ := by
    ext g a b hab
    have hcorner : vertexIdem a * ψ g * vertexIdem b =
        ((σ a b : K) * g a b) • stdUnit a b := by
      calc vertexIdem a * ψ g * vertexIdem b
          = ψ (vertexIdem a * g * vertexIdem b) := by simp [map_mul, hψ_idem]
        _ = ψ (g a b • stdUnit a b) := by rw [vertexIdem_mul_mul_vertexIdem]
        _ = g a b • ((σ a b : K) • stdUnit a b) := by
            rw [map_smul, hψ_std ψ hψ_idem hab, ← hσ_val hab]
        _ = ((σ a b : K) * g a b) • stdUnit a b := by rw [smul_smul, mul_comm]
    rw [vertexIdem_mul_mul_vertexIdem] at hcorner
    simpa [single_apply_self hab] using
      congrArg (fun p : FinitaryIncidenceAlgebra K Y ↦ p a b) hcorner
  refine ⟨σ, hσ, u, AlgEquiv.ext fun g ↦ ?_⟩
  have happ : AlgEquiv.conj (K := K) u (ψ g) = θ g :=
    AlgEquiv.apply_symm_apply (AlgEquiv.conj (K := K) u) (θ g)
  rw [← happ, hψ_eq]; rfl

/-- **Khripchenko--Brusamarello--Fornaroli--Santulo isomorphism factorization**: over any field
`K`, every `K`-algebra isomorphism `η : FI(X, K) ≃ₐ[K] FI(Y, K)` factors as
`η = (mapOrderAlgEquiv K (inducedOrderIso η)).trans ((multAut σ hσ).trans (AlgEquiv.conj u))`. -/
theorem exists_factorization_algEquiv
    (η : FinitaryIncidenceAlgebra K X ≃ₐ[K] FinitaryIncidenceAlgebra K Y) :
    ∃ (σ : Y → Y → Kˣ) (hσ : IsMultCocycle σ) (u : (FinitaryIncidenceAlgebra K Y)ˣ),
      η = (mapOrderAlgEquiv K (inducedOrderIso η)).trans
        ((multAut σ hσ).trans (AlgEquiv.conj u)) := by
  let α := inducedOrderIso η
  let θ := (mapOrderAlgEquiv K α).symm.trans η
  have hθ : inducedOrderIso θ = OrderIso.refl Y := by
    rw [inducedOrderIso_trans, inducedOrderIso_symm, inducedOrderIso_mapOrderAlgEquiv]
    exact α.symm_trans_self
  obtain ⟨σ, hσ, u, hθ_eq⟩ := exists_multAut_trans_conj_of_inducedOrderIso_eq_refl θ hθ
  refine ⟨σ, hσ, u, AlgEquiv.ext fun f ↦ ?_⟩
  have hθ_app : θ (mapOrderAlgEquiv K α f) = η f := by
    change η ((mapOrderAlgEquiv K α).symm (mapOrderAlgEquiv K α f)) = η f
    rw [AlgEquiv.symm_apply_apply]
  rw [← hθ_app, hθ_eq]; rfl

/-- **Brusamarello--Fornaroli--Santulo anti-isomorphism factorization**: over any field `K`, every
`K`-algebra anti-isomorphism `ρ : FI(X, K) ≃ₐ[K] FI(Y, K)ᵐᵒᵖ` factors through
`mapAntiOrderAlgEquiv K (inducedAntiOrderIso ρ)`, `multAut σ hσ`, and unit conjugation
`AlgEquiv.conj u`. -/
theorem exists_factorization_antiAlgEquiv
    (ρ : FinitaryIncidenceAlgebra K X ≃ₐ[K] (FinitaryIncidenceAlgebra K Y)ᵐᵒᵖ) :
    ∃ (σ : Y → Y → Kˣ) (hσ : IsMultCocycle σ) (u : (FinitaryIncidenceAlgebra K Y)ˣ),
      ρ = (mapAntiOrderAlgEquiv K (inducedAntiOrderIso ρ)).trans
        (AlgEquiv.op ((multAut σ hσ).trans (AlgEquiv.conj (K := K) u))) ∧
      ∀ f : FinitaryIncidenceAlgebra K X,
        (ρ f).unop =
          AlgEquiv.conj (K := K) u
            (multAut σ hσ (mapAntiOrderAlgEquiv K (inducedAntiOrderIso ρ) f).unop) := by
  let μ := inducedAntiOrderIso ρ
  let ρ₀ := mapAntiOrderAlgEquiv K μ
  let θ : FinitaryIncidenceAlgebra K Y ≃ₐ[K] FinitaryIncidenceAlgebra K Y :=
    AlgEquiv.antiCompAnti (AlgEquiv.antiSymm ρ₀) ρ
  have hθ : inducedOrderIso θ = OrderIso.refl Y := by
    rw [inducedOrderIso_antiCompAnti, inducedAntiOrderIso_antiSymm,
      inducedAntiOrderIso_mapAntiOrderAlgEquiv]
    exact OrderIso.antiSymm_antiCompAnti μ
  obtain ⟨σ, hσ, u, hθ_eq⟩ := exists_multAut_trans_conj_of_inducedOrderIso_eq_refl θ hθ
  have hpoint : ∀ f : FinitaryIncidenceAlgebra K X,
      (ρ f).unop = AlgEquiv.conj (K := K) u (multAut σ hσ (ρ₀ f).unop) := fun f ↦ by
    have h1 : θ (ρ₀ f).unop = (ρ f).unop := by
      simp [θ, AlgEquiv.antiCompAnti_apply, AlgEquiv.antiSymm_apply]
    rw [← h1, hθ_eq]; rfl
  exact ⟨σ, hσ, u, AlgEquiv.ext fun f ↦ MulOpposite.unop_injective (hpoint f), hpoint⟩

/-- `AlgEquiv.conjAntiAut` specialization of `exists_factorization_antiAlgEquiv` for
anti-automorphisms of `FinitaryIncidenceAlgebra K X`. -/
theorem exists_factorization_antiAut
    (ρ : FinitaryIncidenceAlgebra K X ≃ₐ[K] (FinitaryIncidenceAlgebra K X)ᵐᵒᵖ) :
    ∃ (σ : X → X → Kˣ) (hσ : IsMultCocycle σ) (u : (FinitaryIncidenceAlgebra K X)ˣ),
      ρ = AlgEquiv.conjAntiAut
        ((mapAntiOrderAlgEquiv K (inducedAntiOrderIso ρ)).trans
          (AlgEquiv.op (multAut σ hσ))) u := by
  obtain ⟨σ, hσ, u, _, hpoint⟩ := exists_factorization_antiAlgEquiv ρ
  refine ⟨σ, hσ, u, AlgEquiv.ext fun f ↦ MulOpposite.unop_injective ?_⟩
  rw [hpoint f, AlgEquiv.unop_conjAntiAut_apply, AlgEquiv.conj_apply]; rfl

end Factorization

/-! ### 4. Unique (Anti-)Semilinear Bimodule Extensions and Idealization Lifts
(`\label{thm:alg-fi-automorphism-decomposition}`(d)) -/

section UniqueId

/-- **Identity-uniqueness on `IncidenceAlgebra R X`**: any `(FI(X, R), FI(X, R))`-bimodule
endomorphism of `IncidenceAlgebra R X` fixing `f.toIncidenceAlgebra` for all
`f : FinitaryIncidenceAlgebra R X` is the identity map. -/
theorem eq_id_of_isSemilinear_id {R X : Type*} [Semiring R] [PartialOrder X]
    {V : IncidenceAlgebra R X →+ IncidenceAlgebra R X}
    (hSL : Bimodule.IsSemilinear (RingHom.id (FinitaryIncidenceAlgebra R X)) V)
    (hext : ∀ f : FinitaryIncidenceAlgebra R X, V f.toIncidenceAlgebra = f.toIncidenceAlgebra)
    (m : IncidenceAlgebra R X) : V m = m := by
  ext x y hxy
  have h1 : V (MulOpposite.op (vertexIdem y : FinitaryIncidenceAlgebra R X) •
      ((vertexIdem x : FinitaryIncidenceAlgebra R X) • m)) x y = (V m) x y := by
    rw [Bimodule.isSemilinear_iff.mp hSL]
    simp [RingHom.id_apply, op_vertexIdem_smul_apply_self, vertexIdem_smul_apply_self]
  have h2 : V (MulOpposite.op (vertexIdem y : FinitaryIncidenceAlgebra R X) •
      ((vertexIdem x : FinitaryIncidenceAlgebra R X) • m)) x y = m x y := by
    rw [op_vertexIdem_smul_vertexIdem_smul, hext, toIncidenceAlgebra_apply, single_apply_self hxy]
  exact h1.symm.trans h2

private theorem eq_of_isSemilinear_of_extends {R S X Y : Type*} [Semiring R] [Semiring S]
    [PartialOrder X] [PartialOrder Y]
    {η : FinitaryIncidenceAlgebra R X ≃+* FinitaryIncidenceAlgebra S Y}
    {E : IncidenceAlgebra R X ≃+ IncidenceAlgebra S Y}
    (hE_SL : Bimodule.IsSemilinear η.toRingHom E.toAddMonoidHom)
    (hE_ext : ∀ f : FinitaryIncidenceAlgebra R X, E f.toIncidenceAlgebra = (η f).toIncidenceAlgebra)
    {V : IncidenceAlgebra R X →+ IncidenceAlgebra S Y}
    (hV_SL : Bimodule.IsSemilinear η.toRingHom V)
    (hV_ext : ∀ f : FinitaryIncidenceAlgebra R X, V f.toIncidenceAlgebra = (η f).toIncidenceAlgebra)
    (m : IncidenceAlgebra R X) : V m = E m := by
  have hcomp_SL : Bimodule.IsSemilinear (RingHom.id (FinitaryIncidenceAlgebra R X))
      (E.symm.toAddMonoidHom.comp V) := by
    have h := hE_SL.symm.comp hV_SL
    have hid : η.symm.toRingHom.comp η.toRingHom = RingHom.id _ :=
      RingHom.ext fun f ↦ η.symm_apply_apply f
    rwa [hid] at h
  exact E.symm.injective ((eq_id_of_isSemilinear_id hcomp_SL (fun f ↦ by
    change E.symm (V f.toIncidenceAlgebra) = f.toIncidenceAlgebra
    rw [hV_ext, ← hE_ext, E.symm_apply_apply]) m).trans (E.symm_apply_apply m).symm)

private theorem eq_of_isAntiSemilinear_of_extends {R S X Y : Type*} [Semiring R] [Semiring S]
    [PartialOrder X] [PartialOrder Y]
    {ρ : FinitaryIncidenceAlgebra R X ≃+* (FinitaryIncidenceAlgebra S Y)ᵐᵒᵖ}
    {L : IncidenceAlgebra R X ≃+ IncidenceAlgebra S Y}
    (hL_ASL : Bimodule.IsAntiSemilinear ρ.toRingHom L.toAddMonoidHom)
    (hL_ext : ∀ f : FinitaryIncidenceAlgebra R X,
      L f.toIncidenceAlgebra = (ρ f).unop.toIncidenceAlgebra)
    {V : IncidenceAlgebra R X →+ IncidenceAlgebra S Y}
    (hV_ASL : Bimodule.IsAntiSemilinear ρ.toRingHom V)
    (hV_ext : ∀ f : FinitaryIncidenceAlgebra R X,
      V f.toIncidenceAlgebra = (ρ f).unop.toIncidenceAlgebra)
    (m : IncidenceAlgebra R X) : V m = L m := by
  have hcomp_SL : Bimodule.IsSemilinear (RingHom.id (FinitaryIncidenceAlgebra R X))
      (L.symm.toAddMonoidHom.comp V) := by
    have h := hL_ASL.symm.comp hV_ASL
    have hid : (RingEquiv.opOp (FinitaryIncidenceAlgebra R X)).symm.toRingHom.comp
        ((RingHom.op ((RingEquiv.opOp (FinitaryIncidenceAlgebra S Y)).trans
          (RingEquiv.op ρ.symm)).toRingHom).comp ρ.toRingHom) = RingHom.id _ :=
      RingHom.ext fun _ ↦ by simp
    rwa [hid] at h
  exact L.symm.injective ((eq_id_of_isSemilinear_id hcomp_SL (fun f ↦ by
    change L.symm (V f.toIncidenceAlgebra) = f.toIncidenceAlgebra
    rw [hV_ext, ← hL_ext, L.symm_apply_apply]) m).trans (L.symm_apply_apply m).symm)

end UniqueId

section BuildingBlockExtensions
/-- Explicit `K`-linear bijection `I(X, K) ≃ₗ[K] I(Y, K)` extending `mapOrderAlgEquiv K α` for any
order isomorphism `α : X ≃o Y`. -/
def extendMapOrderLinearEquiv (K : Type*) [CommSemiring K] {X Y : Type*} [PartialOrder X]
    [PartialOrder Y] (α : X ≃o Y) :
    IncidenceAlgebra K X ≃ₗ[K] IncidenceAlgebra K Y where
  toFun m :=
    { toFun y₁ y₂ := m (α.symm y₁) (α.symm y₂)
      eq_zero_of_not_le' _ _ hy := m.apply_eq_zero_of_not_le (mt α.symm.le_iff_le.mp hy) }
  invFun n :=
    { toFun x₁ x₂ := n (α x₁) (α x₂)
      eq_zero_of_not_le' _ _ hx := n.apply_eq_zero_of_not_le (mt α.le_iff_le.mp hx) }
  left_inv _ := IncidenceAlgebra.ext fun _ _ _ ↦ by simp
  right_inv _ := IncidenceAlgebra.ext fun _ _ _ ↦ by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section BuildingBlockMapOrder
variable {K X Y : Type*} [CommSemiring K] [PartialOrder X] [PartialOrder Y]
@[simp, grind =] theorem extendMapOrderLinearEquiv_apply (α : X ≃o Y) (m : IncidenceAlgebra K X)
    (y₁ y₂ : Y) : extendMapOrderLinearEquiv K α m y₁ y₂ = m (α.symm y₁) (α.symm y₂) := (rfl)
/-- `extendMapOrderLinearEquiv K α` is `(mapOrderAlgEquiv K α)`-semilinear. -/
theorem isSemilinear_extendMapOrderLinearEquiv (α : X ≃o Y) :
    Bimodule.IsSemilinear (mapOrderAlgEquiv K α).toRingHom
      (extendMapOrderLinearEquiv K α).toAddMonoidHom := by
  refine Bimodule.IsSemilinear.of_left_right (fun f m ↦ ?_) (fun f m ↦ ?_)
  · refine IncidenceAlgebra.ext fun y₁ y₂ _ ↦ ?_
    change extendMapOrderLinearEquiv K α (f • m) y₁ y₂ =
      (mapOrderAlgEquiv K α f • extendMapOrderLinearEquiv K α m) y₁ y₂
    simp only [extendMapOrderLinearEquiv_apply, smul_incidenceAlgebra_apply, mapOrderAlgEquiv_apply]
    exact (finsum_comp_equiv α.symm.toEquiv).symm
  · refine IncidenceAlgebra.ext fun y₁ y₂ _ ↦ ?_
    change extendMapOrderLinearEquiv K α (MulOpposite.op f • m) y₁ y₂ =
      (MulOpposite.op (mapOrderAlgEquiv K α f) • extendMapOrderLinearEquiv K α m) y₁ y₂
    simp only [extendMapOrderLinearEquiv_apply, op_smul_incidenceAlgebra_apply,
      mapOrderAlgEquiv_apply]
    exact (finsum_comp_equiv α.symm.toEquiv).symm
@[simp] theorem extendMapOrderLinearEquiv_toIncidenceAlgebra (α : X ≃o Y)
    (f : FinitaryIncidenceAlgebra K X) :
    extendMapOrderLinearEquiv K α f.toIncidenceAlgebra =
      (mapOrderAlgEquiv K α f).toIncidenceAlgebra := (rfl)
@[simp] theorem extendMapOrderLinearEquiv_delta (α : X ≃o Y) :
    extendMapOrderLinearEquiv K α (IncidenceAlgebra.delta K X) = IncidenceAlgebra.delta K Y := by
  rw [IncidenceAlgebra.delta_def, extendMapOrderLinearEquiv_toIncidenceAlgebra, map_one,
    toIncidenceAlgebra_one]
end BuildingBlockMapOrder

/-- Explicit `K`-linear bijection `I(X, K) ≃ₗ[K] I(Y, K)` extending `mapAntiOrderAlgEquiv K μ` for
any poset anti-isomorphism `μ : X ≃o Yᵒᵈ` over an arbitrary commutative semiring `K`. -/
def extendMapAntiOrderLinearEquiv (K : Type*) [CommSemiring K] {X Y : Type*} [PartialOrder X]
    [PartialOrder Y] (μ : X ≃o Yᵒᵈ) : IncidenceAlgebra K X ≃ₗ[K] IncidenceAlgebra K Y where
  toFun m :=
    { toFun y₁ y₂ := m (μ.symm (OrderDual.toDual y₂)) (μ.symm (OrderDual.toDual y₁))
      eq_zero_of_not_le' _ _ hy :=
        m.apply_eq_zero_of_not_le fun hle ↦ hy (μ.symm.le_iff_le.mp hle) }
  invFun n :=
    { toFun x₁ x₂ := n (OrderDual.ofDual (μ x₂)) (OrderDual.ofDual (μ x₁))
      eq_zero_of_not_le' x₁ x₂ hx := n.apply_eq_zero_of_not_le
        fun (hle : OrderDual.ofDual (μ x₂) ≤ OrderDual.ofDual (μ x₁)) ↦ hx (μ.le_iff_le.mp hle) }
  left_inv m := IncidenceAlgebra.ext fun x₁ x₂ _ ↦ by
    change m (μ.symm (OrderDual.toDual (OrderDual.ofDual (μ x₁))))
      (μ.symm (OrderDual.toDual (OrderDual.ofDual (μ x₂)))) = m x₁ x₂; simp
  right_inv n := IncidenceAlgebra.ext fun y₁ y₂ _ ↦ by
    change n (OrderDual.ofDual (μ (μ.symm (OrderDual.toDual y₁))))
      (OrderDual.ofDual (μ (μ.symm (OrderDual.toDual y₂)))) = n y₁ y₂; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section BuildingBlockMapAntiOrder
variable {K X Y : Type*} [CommSemiring K] [PartialOrder X] [PartialOrder Y]
@[simp, grind =] theorem extendMapAntiOrderLinearEquiv_apply (μ : X ≃o Yᵒᵈ)
    (m : IncidenceAlgebra K X) (y₁ y₂ : Y) :
    extendMapAntiOrderLinearEquiv K μ m y₁ y₂ =
      m (μ.symm (OrderDual.toDual y₂)) (μ.symm (OrderDual.toDual y₁)) := (rfl)

/-- `extendMapAntiOrderLinearEquiv K μ` is `(mapAntiOrderAlgEquiv K μ)`-anti-semilinear over any
commutative semiring `K`. -/
theorem isAntiSemilinear_extendMapAntiOrderLinearEquiv (μ : X ≃o Yᵒᵈ) :
    Bimodule.IsAntiSemilinear (mapAntiOrderAlgEquiv K μ).toRingHom
      (extendMapAntiOrderLinearEquiv K μ).toAddMonoidHom := by
  let e : Y ≃ X := OrderDual.toDual.trans μ.symm.toEquiv
  refine Bimodule.IsAntiSemilinear.of_left_right (fun f m ↦ ?_) (fun f m ↦ ?_)
  · refine IncidenceAlgebra.ext fun y₁ y₂ _ ↦ ?_
    change extendMapAntiOrderLinearEquiv K μ (f • m) y₁ y₂ =
      (MulOpposite.op (mapAntiOrderAlgEquiv K μ f).unop •
        extendMapAntiOrderLinearEquiv K μ m) y₁ y₂
    simp only [extendMapAntiOrderLinearEquiv_apply, smul_incidenceAlgebra_apply,
      op_smul_incidenceAlgebra_apply, unop_mapAntiOrderAlgEquiv_apply, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    have hreindex := finsum_comp_equiv e
      (f := fun z ↦ m z (μ.symm (OrderDual.toDual y₁)) * f (μ.symm (OrderDual.toDual y₂)) z)
    change (∑ᶠ z : X, f (μ.symm (OrderDual.toDual y₂)) z * m z (μ.symm (OrderDual.toDual y₁))) =
      ∑ᶠ w : Y, m (e w) (μ.symm (OrderDual.toDual y₁)) * f (μ.symm (OrderDual.toDual y₂)) (e w)
    rw [hreindex]; exact finsum_congr fun _ ↦ mul_comm _ _
  · refine IncidenceAlgebra.ext fun y₁ y₂ _ ↦ ?_
    change extendMapAntiOrderLinearEquiv K μ (MulOpposite.op f • m) y₁ y₂ =
      ((mapAntiOrderAlgEquiv K μ f).unop • extendMapAntiOrderLinearEquiv K μ m) y₁ y₂
    simp only [extendMapAntiOrderLinearEquiv_apply, op_smul_incidenceAlgebra_apply,
      smul_incidenceAlgebra_apply, unop_mapAntiOrderAlgEquiv_apply, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    have hreindex := finsum_comp_equiv e
      (f := fun z ↦ f z (μ.symm (OrderDual.toDual y₁)) * m (μ.symm (OrderDual.toDual y₂)) z)
    change (∑ᶠ z : X, m (μ.symm (OrderDual.toDual y₂)) z * f z (μ.symm (OrderDual.toDual y₁))) =
      ∑ᶠ w : Y, f (e w) (μ.symm (OrderDual.toDual y₁)) * m (μ.symm (OrderDual.toDual y₂)) (e w)
    rw [hreindex]; exact finsum_congr fun _ ↦ mul_comm _ _

@[simp] theorem extendMapAntiOrderLinearEquiv_toIncidenceAlgebra (μ : X ≃o Yᵒᵈ)
    (f : FinitaryIncidenceAlgebra K X) :
    extendMapAntiOrderLinearEquiv K μ f.toIncidenceAlgebra =
      (mapAntiOrderAlgEquiv K μ f).unop.toIncidenceAlgebra := (rfl)
@[simp] theorem extendMapAntiOrderLinearEquiv_delta (μ : X ≃o Yᵒᵈ) :
    extendMapAntiOrderLinearEquiv K μ (IncidenceAlgebra.delta K X) =
      IncidenceAlgebra.delta K Y := by
  rw [IncidenceAlgebra.delta_def, extendMapAntiOrderLinearEquiv_toIncidenceAlgebra, map_one,
    MulOpposite.unop_one, toIncidenceAlgebra_one]

/-- Explicit `K`-linear bijection `I(X, K) ≃ₗ[K] I(X, K)` scaling entries by `σ : X → X → Kˣ`. -/
def extendMultAutLinearEquiv (σ : X → X → Kˣ) :
    IncidenceAlgebra K X ≃ₗ[K] IncidenceAlgebra K X where
  toFun m :=
    { toFun x y := (σ x y : K) * m x y
      eq_zero_of_not_le' x y hxy := by rw [m.apply_eq_zero_of_not_le hxy, mul_zero] }
  invFun m :=
    { toFun x y := (↑(σ x y)⁻¹ : K) * m x y
      eq_zero_of_not_le' x y hxy := by rw [m.apply_eq_zero_of_not_le hxy, mul_zero] }
  left_inv _ := IncidenceAlgebra.ext fun _ _ _ ↦ by simp [← mul_assoc]
  right_inv _ := IncidenceAlgebra.ext fun _ _ _ ↦ by simp [← mul_assoc]
  map_add' _ _ := IncidenceAlgebra.ext fun _ _ _ ↦ mul_add _ _ _
  map_smul' _ _ := IncidenceAlgebra.ext fun _ _ _ ↦ by
    simp [IncidenceAlgebra.constSMul_apply, mul_left_comm]
@[simp, grind =] theorem extendMultAutLinearEquiv_apply (σ : X → X → Kˣ)
    (m : IncidenceAlgebra K X) (x y : X) :
    extendMultAutLinearEquiv σ m x y = (σ x y : K) * m x y := (rfl)
/-- When `σ` is a multiplicative cocycle, `extendMultAutLinearEquiv σ` is
`(multAut σ hσ)`-semilinear. -/
theorem isSemilinear_extendMultAutLinearEquiv (σ : X → X → Kˣ) (hσ : IsMultCocycle σ) :
    Bimodule.IsSemilinear (multAut σ hσ).toRingHom
      (extendMultAutLinearEquiv σ).toAddMonoidHom := by
  refine Bimodule.IsSemilinear.of_left_right (fun f m ↦ ?_) (fun f m ↦ ?_)
  · refine IncidenceAlgebra.ext fun x y _ ↦ ?_
    change extendMultAutLinearEquiv σ (f • m) x y =
      (multAut σ hσ f • extendMultAutLinearEquiv σ m) x y
    simp only [extendMultAutLinearEquiv_apply, smul_incidenceAlgebra_apply, smul_eq_mul,
      multAut_apply]
    rw [mul_finsum' (fun z ↦ f x z * m z y) (σ x y : K) (finite_support_smul f m x y)]
    refine finsum_congr fun z ↦ ?_
    by_cases hfxz : f x z = 0; · simp [hfxz]
    by_cases hmzy : m z y = 0; · simp [hmzy]
    rw [hσ (f.le_of_ne_zero hfxz) (m.le_of_ne_zero hmzy), Units.val_mul, mul_mul_mul_comm]
  · refine IncidenceAlgebra.ext fun x y _ ↦ ?_
    change extendMultAutLinearEquiv σ (MulOpposite.op f • m) x y =
      (MulOpposite.op (multAut σ hσ f) • extendMultAutLinearEquiv σ m) x y
    simp only [extendMultAutLinearEquiv_apply, op_smul_incidenceAlgebra_apply,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, multAut_apply]
    rw [mul_finsum' (fun z ↦ m x z * f z y) (σ x y : K) (finite_support_op_smul f m x y)]
    refine finsum_congr fun z ↦ ?_
    by_cases hmxz : m x z = 0; · simp [hmxz]
    by_cases hfzy : f z y = 0; · simp [hfzy]
    rw [hσ (m.le_of_ne_zero hmxz) (f.le_of_ne_zero hfzy), Units.val_mul, mul_mul_mul_comm]
theorem extendMultAutLinearEquiv_toIncidenceAlgebra (σ : X → X → Kˣ)
    (hσ : IsMultCocycle σ) (f : FinitaryIncidenceAlgebra K X) :
    extendMultAutLinearEquiv σ f.toIncidenceAlgebra = (multAut σ hσ f).toIncidenceAlgebra := (rfl)
theorem extendMultAutLinearEquiv_delta (σ : X → X → Kˣ) (hσ : IsMultCocycle σ) :
    extendMultAutLinearEquiv σ (IncidenceAlgebra.delta K X) = IncidenceAlgebra.delta K X := by
  rw [IncidenceAlgebra.delta_def, extendMultAutLinearEquiv_toIncidenceAlgebra σ hσ, map_one,
    toIncidenceAlgebra_one]
/-- `TrivSqZeroExt.conjBimodule` extends `AlgEquiv.conj u` along `toIncidenceAlgebra`. -/
theorem conjBimodule_toIncidenceAlgebra (u : (FinitaryIncidenceAlgebra K X)ˣ)
    (f : FinitaryIncidenceAlgebra K X) :
    TrivSqZeroExt.conjBimodule K (M := IncidenceAlgebra K X) u f.toIncidenceAlgebra =
      (AlgEquiv.conj (K := K) u f).toIncidenceAlgebra := by
  rw [TrivSqZeroExt.conjBimodule_apply, AlgEquiv.conj_apply, ← toIncidenceAlgebra_mul_eq_op_smul,
    ← toIncidenceAlgebra_mul_eq_smul, mul_assoc]
/-- `TrivSqZeroExt.conjBimodule` fixes `IncidenceAlgebra.delta K X`. -/
theorem conjBimodule_delta (u : (FinitaryIncidenceAlgebra K X)ˣ) :
    TrivSqZeroExt.conjBimodule K (M := IncidenceAlgebra K X) u (IncidenceAlgebra.delta K X) =
      IncidenceAlgebra.delta K X := by
  rw [IncidenceAlgebra.delta_def, conjBimodule_toIncidenceAlgebra, map_one, toIncidenceAlgebra_one]
end BuildingBlockMapAntiOrder
end BuildingBlockExtensions

section FieldExtensions
variable {K X Y Z : Type*} [Field K] [PartialOrder X] [PartialOrder Y] [PartialOrder Z]

section ExtendIso
variable (η : FinitaryIncidenceAlgebra K X ≃ₐ[K] FinitaryIncidenceAlgebra K Y)

/-- Unique $\eta$-semilinear $K$-linear bijection $\overline{\eta} : I(X, K) \simeq_K I(Y, K)$
extending a $K$-algebra isomorphism $\eta : FI(X, K) \simeq_K FI(Y, K)$. -/
noncomputable def extendBimoduleEquiv : IncidenceAlgebra K X ≃ₗ[K] IncidenceAlgebra K Y := by
  let h := exists_factorization_algEquiv η
  exact (extendMapOrderLinearEquiv K (inducedOrderIso η)).trans
    ((extendMultAutLinearEquiv h.choose).trans
      (TrivSqZeroExt.conjBimodule K h.choose_spec.choose_spec.choose))
/-- `extendBimoduleEquiv η` is `η`-semilinear on `(FI(X, K), FI(X, K))`-bimodules. -/
theorem isSemilinear_extendBimoduleEquiv :
    Bimodule.IsSemilinear η.toRingHom (extendBimoduleEquiv η).toAddMonoidHom := by
  let h := exists_factorization_algEquiv η
  let σ := h.choose; let hσ := h.choose_spec.choose; let u := h.choose_spec.choose_spec.choose
  have hη := h.choose_spec.choose_spec.choose_spec
  have hSL := (TrivSqZeroExt.isSemilinear_conjBimodule K (M := IncidenceAlgebra K Y) u).comp
    ((isSemilinear_extendMultAutLinearEquiv σ hσ).comp
      (isSemilinear_extendMapOrderLinearEquiv (K := K) (inducedOrderIso η)))
  have hrh : ((AlgEquiv.conj (K := K) u).toRingHom.comp
      ((multAut σ hσ).toRingHom.comp (mapOrderAlgEquiv K (inducedOrderIso η)).toRingHom)) =
      η.toRingHom := RingHom.ext fun f ↦ (AlgEquiv.congr_fun hη f).symm
  rwa [hrh] at hSL
/-- `extendBimoduleEquiv η` extends `η` along `toIncidenceAlgebra`. -/
@[simp, grind =] theorem extendBimoduleEquiv_toIncidenceAlgebra
    (f : FinitaryIncidenceAlgebra K X) :
    extendBimoduleEquiv η f.toIncidenceAlgebra = (η f).toIncidenceAlgebra := by
  let h := exists_factorization_algEquiv η; have hη := h.choose_spec.choose_spec.choose_spec
  change TrivSqZeroExt.conjBimodule K h.choose_spec.choose_spec.choose
    (extendMultAutLinearEquiv h.choose
      (extendMapOrderLinearEquiv K (inducedOrderIso η) f.toIncidenceAlgebra)) = _
  rw [extendMapOrderLinearEquiv_toIncidenceAlgebra,
    extendMultAutLinearEquiv_toIncidenceAlgebra h.choose h.choose_spec.choose,
    conjBimodule_toIncidenceAlgebra]
  exact congrArg toIncidenceAlgebra (AlgEquiv.congr_fun hη.symm f)
/-- **Uniqueness of `extendBimoduleEquiv η`**: any additive `η`-semilinear map
`V : IncidenceAlgebra K X →+ IncidenceAlgebra K Y` extending `η` equals `extendBimoduleEquiv η`. -/
theorem eq_extendBimoduleEquiv_of_isSemilinear {V : IncidenceAlgebra K X →+ IncidenceAlgebra K Y}
    (hV : Bimodule.IsSemilinear η.toRingHom V)
    (hext : ∀ f : FinitaryIncidenceAlgebra K X, V f.toIncidenceAlgebra = (η f).toIncidenceAlgebra)
    (m : IncidenceAlgebra K X) : V m = extendBimoduleEquiv η m :=
  eq_of_isSemilinear_of_extends (η := η.toRingEquiv) (E := (extendBimoduleEquiv η).toAddEquiv)
    (isSemilinear_extendBimoduleEquiv η) (extendBimoduleEquiv_toIncidenceAlgebra η) hV hext m
@[simp] theorem extendBimoduleEquiv_delta :
    extendBimoduleEquiv η (IncidenceAlgebra.delta K X) = IncidenceAlgebra.delta K Y := by
  rw [IncidenceAlgebra.delta_def, extendBimoduleEquiv_toIncidenceAlgebra, map_one,
    toIncidenceAlgebra_one]
end ExtendIso
section ExtendAntiIso
variable (ρ : FinitaryIncidenceAlgebra K X ≃ₐ[K] (FinitaryIncidenceAlgebra K Y)ᵐᵒᵖ)
/-- Unique $\rho$-anti-semilinear $K$-linear bijection $\overline{\rho} : I(X, K) \simeq_K I(Y, K)$
extending a $K$-algebra anti-isomorphism $\rho : FI(X, K) \simeq_K FI(Y, K)^{\mathrm{op}}$. -/
noncomputable def extendAntiBimoduleEquiv : IncidenceAlgebra K X ≃ₗ[K] IncidenceAlgebra K Y := by
  let h := exists_factorization_antiAlgEquiv ρ
  exact (extendMapAntiOrderLinearEquiv K (inducedAntiOrderIso ρ)).trans
    ((extendMultAutLinearEquiv h.choose).trans
      (TrivSqZeroExt.conjBimodule K h.choose_spec.choose_spec.choose))
/-- `extendAntiBimoduleEquiv ρ` is `ρ`-anti-semilinear on `(FI(X, K), FI(X, K))`-bimodules. -/
theorem isAntiSemilinear_extendAntiBimoduleEquiv :
    Bimodule.IsAntiSemilinear ρ.toRingHom (extendAntiBimoduleEquiv ρ).toAddMonoidHom := by
  let h := exists_factorization_antiAlgEquiv ρ
  let σ := h.choose; let hσ := h.choose_spec.choose; let u := h.choose_spec.choose_spec.choose
  have hpoint := h.choose_spec.choose_spec.choose_spec.2
  have hASL₁ := (isSemilinear_extendMultAutLinearEquiv σ hσ).comp_antiSemilinear
    (isAntiSemilinear_extendMapAntiOrderLinearEquiv (K := K) (inducedAntiOrderIso ρ))
  have hASL₂ := (TrivSqZeroExt.isSemilinear_conjBimodule K
    (M := IncidenceAlgebra K Y) u).comp_antiSemilinear hASL₁
  have hrh : (RingHom.op (AlgEquiv.conj (K := K) u).toRingHom).comp
      ((RingHom.op (multAut σ hσ).toRingHom).comp
        (mapAntiOrderAlgEquiv K (inducedAntiOrderIso ρ)).toRingHom) = ρ.toRingHom :=
    RingHom.ext fun f ↦ MulOpposite.unop_injective (hpoint f).symm
  rwa [hrh] at hASL₂
/-- `extendAntiBimoduleEquiv ρ` extends `ρ` along `toIncidenceAlgebra`. -/
@[simp, grind =] theorem extendAntiBimoduleEquiv_toIncidenceAlgebra
    (f : FinitaryIncidenceAlgebra K X) :
    extendAntiBimoduleEquiv ρ f.toIncidenceAlgebra = (ρ f).unop.toIncidenceAlgebra := by
  let h := exists_factorization_antiAlgEquiv ρ
  have hpoint := h.choose_spec.choose_spec.choose_spec.2
  change TrivSqZeroExt.conjBimodule K h.choose_spec.choose_spec.choose
    (extendMultAutLinearEquiv h.choose
      (extendMapAntiOrderLinearEquiv K (inducedAntiOrderIso ρ) f.toIncidenceAlgebra)) = _
  rw [extendMapAntiOrderLinearEquiv_toIncidenceAlgebra,
    extendMultAutLinearEquiv_toIncidenceAlgebra h.choose h.choose_spec.choose,
    conjBimodule_toIncidenceAlgebra, ← hpoint f]
/-- **Uniqueness of `extendAntiBimoduleEquiv ρ`**: any additive `ρ`-anti-semilinear map
`V : IncidenceAlgebra K X →+ IncidenceAlgebra K Y` extending `ρ` equals
`extendAntiBimoduleEquiv ρ`. -/
theorem eq_extendAntiBimoduleEquiv_of_isAntiSemilinear
    {V : IncidenceAlgebra K X →+ IncidenceAlgebra K Y}
    (hV : Bimodule.IsAntiSemilinear ρ.toRingHom V)
    (hext : ∀ f : FinitaryIncidenceAlgebra K X,
      V f.toIncidenceAlgebra = (ρ f).unop.toIncidenceAlgebra)
    (m : IncidenceAlgebra K X) : V m = extendAntiBimoduleEquiv ρ m :=
  eq_of_isAntiSemilinear_of_extends (ρ := ρ.toRingEquiv)
    (L := (extendAntiBimoduleEquiv ρ).toAddEquiv)
    (isAntiSemilinear_extendAntiBimoduleEquiv ρ) (extendAntiBimoduleEquiv_toIncidenceAlgebra ρ)
    hV hext m
@[simp] theorem extendAntiBimoduleEquiv_delta :
    extendAntiBimoduleEquiv ρ (IncidenceAlgebra.delta K X) = IncidenceAlgebra.delta K Y := by
  rw [IncidenceAlgebra.delta_def, extendAntiBimoduleEquiv_toIncidenceAlgebra, map_one,
    MulOpposite.unop_one, toIncidenceAlgebra_one]
end ExtendAntiIso

/-! #### Explicit Evaluation Formulas and Functoriality -/

@[simp] theorem extendBimoduleEquiv_refl :
    extendBimoduleEquiv (AlgEquiv.refl : FinitaryIncidenceAlgebra K X ≃ₐ[K]
      FinitaryIncidenceAlgebra K X) = LinearEquiv.refl K (IncidenceAlgebra K X) :=
  LinearEquiv.ext fun m ↦ (eq_extendBimoduleEquiv_of_isSemilinear AlgEquiv.refl
    (V := AddMonoidHom.id (IncidenceAlgebra K X))
    (Bimodule.isSemilinear_iff.mpr fun _ _ _ ↦ rfl) (fun _ ↦ rfl) m).symm
@[simp] theorem extendBimoduleEquiv_mapOrderAlgEquiv (α : X ≃o Y) :
    extendBimoduleEquiv (mapOrderAlgEquiv K α) = extendMapOrderLinearEquiv K α :=
  LinearEquiv.ext fun m ↦ (eq_extendBimoduleEquiv_of_isSemilinear (mapOrderAlgEquiv K α)
    (isSemilinear_extendMapOrderLinearEquiv α) (extendMapOrderLinearEquiv_toIncidenceAlgebra α)
    m).symm
theorem extendBimoduleEquiv_mapOrderAlgEquiv_apply (α : X ≃o Y) (m : IncidenceAlgebra K X)
    (y₁ y₂ : Y) :
    extendBimoduleEquiv (mapOrderAlgEquiv K α) m y₁ y₂ = m (α.symm y₁) (α.symm y₂) := by
  rw [extendBimoduleEquiv_mapOrderAlgEquiv, extendMapOrderLinearEquiv_apply]
@[simp] theorem extendAntiBimoduleEquiv_mapAntiOrderAlgEquiv (μ : X ≃o Yᵒᵈ) :
    extendAntiBimoduleEquiv (mapAntiOrderAlgEquiv K μ) = extendMapAntiOrderLinearEquiv K μ :=
  LinearEquiv.ext fun m ↦ (eq_extendAntiBimoduleEquiv_of_isAntiSemilinear
    (mapAntiOrderAlgEquiv K μ) (isAntiSemilinear_extendMapAntiOrderLinearEquiv μ)
    (extendMapAntiOrderLinearEquiv_toIncidenceAlgebra μ) m).symm
theorem extendAntiBimoduleEquiv_mapAntiOrderAlgEquiv_apply (μ : X ≃o Yᵒᵈ)
    (m : IncidenceAlgebra K X) (y₁ y₂ : Y) :
    extendAntiBimoduleEquiv (mapAntiOrderAlgEquiv K μ) m y₁ y₂ =
      m (μ.symm (OrderDual.toDual y₂)) (μ.symm (OrderDual.toDual y₁)) := by
  rw [extendAntiBimoduleEquiv_mapAntiOrderAlgEquiv, extendMapAntiOrderLinearEquiv_apply]
@[simp] theorem extendBimoduleEquiv_multAut (σ : X → X → Kˣ) (hσ : IsMultCocycle σ) :
    extendBimoduleEquiv (multAut σ hσ) = extendMultAutLinearEquiv σ :=
  LinearEquiv.ext fun m ↦ (eq_extendBimoduleEquiv_of_isSemilinear (multAut σ hσ)
    (isSemilinear_extendMultAutLinearEquiv σ hσ)
    (extendMultAutLinearEquiv_toIncidenceAlgebra σ hσ) m).symm
theorem extendBimoduleEquiv_multAut_apply (σ : X → X → Kˣ) (hσ : IsMultCocycle σ)
    (m : IncidenceAlgebra K X) (x y : X) :
    extendBimoduleEquiv (multAut σ hσ) m x y = (σ x y : K) * m x y := by
  rw [extendBimoduleEquiv_multAut, extendMultAutLinearEquiv_apply]
@[simp] theorem extendBimoduleEquiv_conj (u : (FinitaryIncidenceAlgebra K X)ˣ) :
    extendBimoduleEquiv (AlgEquiv.conj (K := K) u) =
      TrivSqZeroExt.conjBimodule K (M := IncidenceAlgebra K X) u :=
  LinearEquiv.ext fun m ↦ (eq_extendBimoduleEquiv_of_isSemilinear (AlgEquiv.conj (K := K) u)
    (TrivSqZeroExt.isSemilinear_conjBimodule K u) (conjBimodule_toIncidenceAlgebra u) m).symm

/-- `extendBimoduleEquiv` respects composition of `K`-algebra isomorphisms. -/
theorem extendBimoduleEquiv_trans
    (η₁ : FinitaryIncidenceAlgebra K X ≃ₐ[K] FinitaryIncidenceAlgebra K Y)
    (η₂ : FinitaryIncidenceAlgebra K Y ≃ₐ[K] FinitaryIncidenceAlgebra K Z) :
    extendBimoduleEquiv (η₁.trans η₂) =
      (extendBimoduleEquiv η₁).trans (extendBimoduleEquiv η₂) :=
  LinearEquiv.ext fun m ↦ (eq_extendBimoduleEquiv_of_isSemilinear (η₁.trans η₂)
    ((isSemilinear_extendBimoduleEquiv η₂).comp (isSemilinear_extendBimoduleEquiv η₁))
    (fun f ↦ by simp) m).symm
@[simp] theorem extendBimoduleEquiv_symm
    (η : FinitaryIncidenceAlgebra K X ≃ₐ[K] FinitaryIncidenceAlgebra K Y) :
    extendBimoduleEquiv η.symm = (extendBimoduleEquiv η).symm :=
  LinearEquiv.ext fun n ↦ (eq_extendBimoduleEquiv_of_isSemilinear η.symm
    (isSemilinear_extendBimoduleEquiv η).symm_alg
    (fun g ↦ (extendBimoduleEquiv η).injective (by simp)) n).symm
@[simp] theorem extendAntiBimoduleEquiv_antiSymm
    (ρ : FinitaryIncidenceAlgebra K X ≃ₐ[K] (FinitaryIncidenceAlgebra K Y)ᵐᵒᵖ) :
    extendAntiBimoduleEquiv (AlgEquiv.antiSymm ρ) = (extendAntiBimoduleEquiv ρ).symm :=
  LinearEquiv.ext fun n ↦ (eq_extendAntiBimoduleEquiv_of_isAntiSemilinear (AlgEquiv.antiSymm ρ)
    (isAntiSemilinear_extendAntiBimoduleEquiv ρ).symm_alg
    (fun g ↦ (extendAntiBimoduleEquiv ρ).injective (by simp [AlgEquiv.antiSymm_apply])) n).symm

/-- Composing two `K`-algebra anti-isomorphisms yields the composition of their anti-semilinear
extensions. -/
theorem extendAntiBimoduleEquiv_antiCompAnti
    (ρ₁ : FinitaryIncidenceAlgebra K X ≃ₐ[K] (FinitaryIncidenceAlgebra K Y)ᵐᵒᵖ)
    (ρ₂ : FinitaryIncidenceAlgebra K Y ≃ₐ[K] (FinitaryIncidenceAlgebra K Z)ᵐᵒᵖ) :
    extendBimoduleEquiv (AlgEquiv.antiCompAnti ρ₁ ρ₂) =
      (extendAntiBimoduleEquiv ρ₁).trans (extendAntiBimoduleEquiv ρ₂) := by
  have h := (isAntiSemilinear_extendAntiBimoduleEquiv ρ₂).comp
    (isAntiSemilinear_extendAntiBimoduleEquiv ρ₁)
  have hrh : ((RingEquiv.opOp (FinitaryIncidenceAlgebra K Z)).symm.toRingHom.comp
      ((RingHom.op ρ₂.toRingHom).comp ρ₁.toRingHom)) = (AlgEquiv.antiCompAnti ρ₁ ρ₂).toRingHom :=
    RingHom.ext fun f ↦ (AlgEquiv.antiCompAnti_apply ρ₁ ρ₂ f).symm
  rw [hrh] at h
  exact LinearEquiv.ext fun m ↦ (eq_extendBimoduleEquiv_of_isSemilinear
    (AlgEquiv.antiCompAnti ρ₁ ρ₂)
    (V := ((extendAntiBimoduleEquiv ρ₁).trans (extendAntiBimoduleEquiv ρ₂)).toAddMonoidHom)
    h (fun f ↦ by simp [AlgEquiv.antiCompAnti_apply]) m).symm
/-- Postcomposing an anti-isomorphism `ρ` with `AlgEquiv.op η` composes their extensions. -/
theorem extendBimoduleEquiv_comp_anti
    (ρ : FinitaryIncidenceAlgebra K X ≃ₐ[K] (FinitaryIncidenceAlgebra K Y)ᵐᵒᵖ)
    (η : FinitaryIncidenceAlgebra K Y ≃ₐ[K] FinitaryIncidenceAlgebra K Z) :
    extendAntiBimoduleEquiv (ρ.trans (AlgEquiv.op η)) =
      (extendAntiBimoduleEquiv ρ).trans (extendBimoduleEquiv η) :=
  LinearEquiv.ext fun m ↦ (eq_extendAntiBimoduleEquiv_of_isAntiSemilinear (ρ.trans (AlgEquiv.op η))
    ((isSemilinear_extendBimoduleEquiv η).comp_antiSemilinear
      (isAntiSemilinear_extendAntiBimoduleEquiv ρ)) (fun f ↦ by simp) m).symm
/-- Precomposing an anti-isomorphism `ρ` with an isomorphism `η` composes their extensions. -/
theorem extendAntiBimoduleEquiv_comp_aut
    (η : FinitaryIncidenceAlgebra K X ≃ₐ[K] FinitaryIncidenceAlgebra K Y)
    (ρ : FinitaryIncidenceAlgebra K Y ≃ₐ[K] (FinitaryIncidenceAlgebra K Z)ᵐᵒᵖ) :
    extendAntiBimoduleEquiv (η.trans ρ) =
      (extendBimoduleEquiv η).trans (extendAntiBimoduleEquiv ρ) :=
  LinearEquiv.ext fun m ↦ (eq_extendAntiBimoduleEquiv_of_isAntiSemilinear (η.trans ρ)
    ((isAntiSemilinear_extendAntiBimoduleEquiv ρ).comp_semilinear
      (isSemilinear_extendBimoduleEquiv η)) (fun f ↦ by simp) m).symm
/-- Twisting `ρ` by `AlgEquiv.conjAntiAut ρ u` postcomposes `extendAntiBimoduleEquiv ρ` with
`TrivSqZeroExt.conjBimodule K u`. -/
theorem extendAntiBimoduleEquiv_conjAntiAut
    (ρ : FinitaryIncidenceAlgebra K X ≃ₐ[K] (FinitaryIncidenceAlgebra K X)ᵐᵒᵖ)
    (u : (FinitaryIncidenceAlgebra K X)ˣ) :
    extendAntiBimoduleEquiv (ρ.conjAntiAut u) =
      (extendAntiBimoduleEquiv ρ).trans (TrivSqZeroExt.conjBimodule K u) := by
  have heq : ρ.conjAntiAut u = ρ.trans (AlgEquiv.op (AlgEquiv.conj (K := K) u)) :=
    AlgEquiv.ext fun f ↦ MulOpposite.unop_injective
      ((AlgEquiv.unop_conjAntiAut_apply ρ u f).trans (AlgEquiv.conj_apply u _).symm)
  rw [heq, extendBimoduleEquiv_comp_anti, extendBimoduleEquiv_conj]
/-- When `ρ` is an involutive `K`-algebra anti-automorphism of `FI(X, K)`, its unique
anti-semilinear extension `extendAntiBimoduleEquiv ρ` is involutive on `IncidenceAlgebra K X`. -/
theorem extendAntiBimoduleEquiv_apply_apply
    {ρ : FinitaryIncidenceAlgebra K X ≃ₐ[K] (FinitaryIncidenceAlgebra K X)ᵐᵒᵖ}
    (hρ : AlgEquiv.IsInvolution ρ) (m : IncidenceAlgebra K X) :
    extendAntiBimoduleEquiv ρ (extendAntiBimoduleEquiv ρ m) = m := by
  have hsq : AlgEquiv.antiCompAnti ρ ρ = AlgEquiv.refl :=
    AlgEquiv.ext fun f ↦ by simpa [AlgEquiv.antiCompAnti_apply] using hρ.apply_apply f
  have htrans := LinearEquiv.congr_fun (extendAntiBimoduleEquiv_antiCompAnti ρ ρ).symm m
  rwa [hsq, extendBimoduleEquiv_refl] at htrans

/-! ### 5. Canonical Diagonal Lifts to the Idealization $D(X, K)$ -/

section LiftAut
variable (η : FinitaryIncidenceAlgebra K X ≃ₐ[K] FinitaryIncidenceAlgebra K Y)

/-- Canonical diagonal $K$-algebra isomorphism $\widetilde{\eta} = \eta \oplus \overline{\eta} :
D(X, K) \simeq_K D(Y, K)$ lifting $\eta : FI(X, K) \simeq_K FI(Y, K)$. -/
noncomputable def liftAut :
    TrivSqZeroExt (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X) ≃ₐ[K]
      TrivSqZeroExt (FinitaryIncidenceAlgebra K Y) (IncidenceAlgebra K Y) :=
  TrivSqZeroExt.algEquivOfSemilinear η (extendBimoduleEquiv η) (isSemilinear_extendBimoduleEquiv η)
theorem liftAut_def :
    liftAut η = TrivSqZeroExt.algEquivOfSemilinear η (extendBimoduleEquiv η)
      (isSemilinear_extendBimoduleEquiv η) := (rfl)
@[simp, grind =] theorem fst_liftAut
    (x : TrivSqZeroExt (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X)) :
    (liftAut η x).fst = η x.fst := TrivSqZeroExt.fst_algEquivOfSemilinear _ _ _ x
@[simp, grind =] theorem snd_liftAut
    (x : TrivSqZeroExt (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X)) :
    (liftAut η x).snd = extendBimoduleEquiv η x.snd :=
  TrivSqZeroExt.snd_algEquivOfSemilinear _ _ _ x
@[simp, grind =] theorem liftAut_inl (f : FinitaryIncidenceAlgebra K X) :
    liftAut η (TrivSqZeroExt.inl f) = TrivSqZeroExt.inl (η f) :=
  TrivSqZeroExt.algEquivOfSemilinear_inl _ _ _ f
@[simp, grind =] theorem liftAut_inr (m : IncidenceAlgebra K X) :
    liftAut η (TrivSqZeroExt.inr m) = TrivSqZeroExt.inr (extendBimoduleEquiv η m) :=
  TrivSqZeroExt.algEquivOfSemilinear_inr _ _ _ m
@[simp] theorem liftAut_symm : (liftAut η).symm = liftAut η.symm :=
  AlgEquiv.ext fun y ↦ (liftAut η).injective <| TrivSqZeroExt.ext
    (by rw [AlgEquiv.apply_symm_apply, fst_liftAut, fst_liftAut, AlgEquiv.apply_symm_apply])
    (by rw [AlgEquiv.apply_symm_apply, snd_liftAut, snd_liftAut, extendBimoduleEquiv_symm,
      LinearEquiv.apply_symm_apply])
end LiftAut
@[simp] theorem liftAut_refl :
    liftAut (AlgEquiv.refl : FinitaryIncidenceAlgebra K X ≃ₐ[K] FinitaryIncidenceAlgebra K X) =
      AlgEquiv.refl :=
  AlgEquiv.ext fun x ↦ TrivSqZeroExt.ext (fst_liftAut _ x)
    (by rw [snd_liftAut, extendBimoduleEquiv_refl]; rfl)
theorem liftAut_trans (η₁ : FinitaryIncidenceAlgebra K X ≃ₐ[K] FinitaryIncidenceAlgebra K Y)
    (η₂ : FinitaryIncidenceAlgebra K Y ≃ₐ[K] FinitaryIncidenceAlgebra K Z) :
    liftAut (η₁.trans η₂) = (liftAut η₁).trans (liftAut η₂) :=
  AlgEquiv.ext fun x ↦ TrivSqZeroExt.ext (by simp only [fst_liftAut, AlgEquiv.trans_apply])
    (by simp only [snd_liftAut, AlgEquiv.trans_apply, extendBimoduleEquiv_trans,
      LinearEquiv.trans_apply])
section LiftAntiAut
variable (ρ : FinitaryIncidenceAlgebra K X ≃ₐ[K] (FinitaryIncidenceAlgebra K Y)ᵐᵒᵖ)
/-- Canonical diagonal $K$-algebra anti-isomorphism $\widetilde{\rho} = \rho \oplus^{\mathrm{op}}
\overline{\rho} : D(X, K) \simeq_K D(Y, K)^{\mathrm{op}}$ lifting
$\rho : FI(X, K) \simeq_K FI(Y, K)^{\mathrm{op}}$. -/
noncomputable def liftAntiAut :
    TrivSqZeroExt (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X) ≃ₐ[K]
      (TrivSqZeroExt (FinitaryIncidenceAlgebra K Y) (IncidenceAlgebra K Y))ᵐᵒᵖ :=
  TrivSqZeroExt.antiAlgEquivOfAntiSemilinear ρ (extendAntiBimoduleEquiv ρ)
    (isAntiSemilinear_extendAntiBimoduleEquiv ρ)
theorem liftAntiAut_def :
    liftAntiAut ρ = TrivSqZeroExt.antiAlgEquivOfAntiSemilinear ρ (extendAntiBimoduleEquiv ρ)
      (isAntiSemilinear_extendAntiBimoduleEquiv ρ) := (rfl)
@[simp, grind =] theorem fst_unop_liftAntiAut
    (x : TrivSqZeroExt (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X)) :
    (liftAntiAut ρ x).unop.fst = (ρ x.fst).unop :=
  TrivSqZeroExt.fst_unop_antiAlgEquivOfAntiSemilinear _ _ _ x
@[simp, grind =] theorem snd_unop_liftAntiAut
    (x : TrivSqZeroExt (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X)) :
    (liftAntiAut ρ x).unop.snd = extendAntiBimoduleEquiv ρ x.snd :=
  TrivSqZeroExt.snd_unop_antiAlgEquivOfAntiSemilinear _ _ _ x
@[simp, grind =] theorem liftAntiAut_inl (f : FinitaryIncidenceAlgebra K X) :
    liftAntiAut ρ (TrivSqZeroExt.inl f) = MulOpposite.op (TrivSqZeroExt.inl (ρ f).unop) :=
  TrivSqZeroExt.antiAlgEquivOfAntiSemilinear_inl _ _ _ f
@[simp, grind =] theorem liftAntiAut_inr (m : IncidenceAlgebra K X) :
    liftAntiAut ρ (TrivSqZeroExt.inr m) =
      MulOpposite.op (TrivSqZeroExt.inr (extendAntiBimoduleEquiv ρ m)) :=
  TrivSqZeroExt.antiAlgEquivOfAntiSemilinear_inr _ _ _ m
@[simp] theorem liftAntiAut_antiSymm :
    AlgEquiv.antiSymm (liftAntiAut ρ) = liftAntiAut (AlgEquiv.antiSymm ρ) :=
  AlgEquiv.ext fun y ↦ MulOpposite.unop_injective <| TrivSqZeroExt.ext
    (by rw [AlgEquiv.antiSymm_apply, MulOpposite.unop_op, liftAntiAut_def,
      TrivSqZeroExt.antiAlgEquivOfAntiSemilinear_symm_op, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, fst_unop_liftAntiAut,
      AlgEquiv.antiSymm_apply, MulOpposite.unop_op])
    (by rw [AlgEquiv.antiSymm_apply, MulOpposite.unop_op, liftAntiAut_def,
      TrivSqZeroExt.antiAlgEquivOfAntiSemilinear_symm_op, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add, snd_unop_liftAntiAut,
      extendAntiBimoduleEquiv_antiSymm])
end LiftAntiAut
theorem liftAntiAut_antiCompAnti
    (ρ₁ : FinitaryIncidenceAlgebra K X ≃ₐ[K] (FinitaryIncidenceAlgebra K Y)ᵐᵒᵖ)
    (ρ₂ : FinitaryIncidenceAlgebra K Y ≃ₐ[K] (FinitaryIncidenceAlgebra K Z)ᵐᵒᵖ) :
    AlgEquiv.antiCompAnti (liftAntiAut ρ₁) (liftAntiAut ρ₂) =
      liftAut (AlgEquiv.antiCompAnti ρ₁ ρ₂) :=
  AlgEquiv.ext fun x ↦ TrivSqZeroExt.ext
    (by rw [AlgEquiv.antiCompAnti_apply, fst_unop_liftAntiAut, fst_unop_liftAntiAut, fst_liftAut,
      AlgEquiv.antiCompAnti_apply])
    (by rw [AlgEquiv.antiCompAnti_apply, snd_unop_liftAntiAut, snd_unop_liftAntiAut, snd_liftAut,
      extendAntiBimoduleEquiv_antiCompAnti, LinearEquiv.trans_apply])
theorem liftAntiAut_comp_aut (η : FinitaryIncidenceAlgebra K X ≃ₐ[K] FinitaryIncidenceAlgebra K Y)
    (ρ : FinitaryIncidenceAlgebra K Y ≃ₐ[K] (FinitaryIncidenceAlgebra K Z)ᵐᵒᵖ) :
    (liftAut η).trans (liftAntiAut ρ) = liftAntiAut (η.trans ρ) :=
  AlgEquiv.ext fun x ↦ MulOpposite.unop_injective <| TrivSqZeroExt.ext
    (by rw [AlgEquiv.trans_apply, fst_unop_liftAntiAut, fst_liftAut, fst_unop_liftAntiAut,
      AlgEquiv.trans_apply])
    (by rw [AlgEquiv.trans_apply, snd_unop_liftAntiAut, snd_liftAut, snd_unop_liftAntiAut,
      extendAntiBimoduleEquiv_comp_aut, LinearEquiv.trans_apply])
theorem liftAut_comp_anti (ρ : FinitaryIncidenceAlgebra K X ≃ₐ[K] (FinitaryIncidenceAlgebra K Y)ᵐᵒᵖ)
    (η : FinitaryIncidenceAlgebra K Y ≃ₐ[K] FinitaryIncidenceAlgebra K Z) :
    (liftAntiAut ρ).trans (AlgEquiv.op (liftAut η)) = liftAntiAut (ρ.trans (AlgEquiv.op η)) :=
  AlgEquiv.ext fun x ↦ MulOpposite.unop_injective <| TrivSqZeroExt.ext
    (by change (liftAut η (liftAntiAut ρ x).unop).fst = _; rw [fst_liftAut, fst_unop_liftAntiAut,
      fst_unop_liftAntiAut]; rfl)
    (by change (liftAut η (liftAntiAut ρ x).unop).snd = _; rw [snd_liftAut, snd_unop_liftAntiAut,
      snd_unop_liftAntiAut, extendBimoduleEquiv_comp_anti, LinearEquiv.trans_apply])
/-- When `ρ` is an involutive `K`-algebra anti-automorphism of `FI(X, K)`, its canonical lift
`liftAntiAut ρ` is an involutive `K`-algebra anti-automorphism of `D(X, K)`. -/
theorem isInvolution_liftAntiAut
    {ρ : FinitaryIncidenceAlgebra K X ≃ₐ[K] (FinitaryIncidenceAlgebra K X)ᵐᵒᵖ}
    (hρ : AlgEquiv.IsInvolution ρ) : AlgEquiv.IsInvolution (liftAntiAut ρ) := by
  rw [AlgEquiv.isInvolution_iff]; intro x
  exact TrivSqZeroExt.ext
    (by rw [fst_unop_liftAntiAut, fst_unop_liftAntiAut, hρ.apply_apply])
    (by rw [snd_unop_liftAntiAut, snd_unop_liftAntiAut, extendAntiBimoduleEquiv_apply_apply hρ])
end FieldExtensions

/-! ### 6. Non-Locally-Finite Intended-Domain Witness -/

section NonLocallyFiniteWitness
/-- On the non-locally-finite bounded poset `P = WithBot (WithTop (Order.AntichainPoset ℕ))` over
`ℚ`, every multiplicative automorphism is inner (`multAutSubgroup ℚ P ≤ innerSubgroup`), while the
top-bottom swap `μ : P ≃o Pᵒᵈ` fixing the infinite antichain `ℕ` induces an algebra involution on
`FI(P, ℚ)` whose unique anti-semilinear extension fixes `zeta ℚ` and lifts to an involution on
`D(P, ℚ)`. -/
theorem exists_involution_and_inner_multAut_antichainPoset :
    multAutSubgroup ℚ (WithBot (WithTop (Order.AntichainPoset ℕ))) ≤
      AlgEquiv.innerSubgroup ℚ
        (FinitaryIncidenceAlgebra ℚ (WithBot (WithTop (Order.AntichainPoset ℕ)))) ∧
    ∃ μ : WithBot (WithTop (Order.AntichainPoset ℕ)) ≃o
        (WithBot (WithTop (Order.AntichainPoset ℕ)))ᵒᵈ,
      Order.IsPosetInvolution μ ∧
      AlgEquiv.IsInvolution (mapAntiOrderAlgEquiv ℚ μ) ∧
      AlgEquiv.IsInvolution (liftAntiAut (mapAntiOrderAlgEquiv ℚ μ)) ∧
      extendAntiBimoduleEquiv (mapAntiOrderAlgEquiv ℚ μ) (IncidenceAlgebra.zeta ℚ) =
        IncidenceAlgebra.zeta ℚ := by
  classical
  let P := WithBot (WithTop (Order.AntichainPoset ℕ))
  have hbt : (⊥ : P) ≠ (⊤ : P) := WithBot.bot_ne_coe
  have hinner : multAutSubgroup ℚ P ≤ AlgEquiv.innerSubgroup ℚ (FinitaryIncidenceAlgebra ℚ P) :=
    multAutSubgroup_le_innerSubgroup_of_exists_comparable ⟨⊥, fun _ ↦ Or.inr bot_le⟩
  let swapFun : P → P := fun x ↦ if x = ⊥ then ⊤ else if x = ⊤ then ⊥ else x
  have hswap_inv : ∀ x : P, swapFun (swapFun x) = x := fun x ↦ by
    by_cases hxb : x = ⊥; · subst hxb; simp [swapFun, hbt.symm]
    by_cases hxt : x = ⊤; · subst hxt; simp [swapFun, hbt.symm]
    simp [swapFun, hxb, hxt]
  have hswap_anti : ∀ {x y : P}, x ≤ y → swapFun y ≤ swapFun x := fun {x y} hxy ↦ by
    by_cases hxb : x = ⊥; · subst hxb; simp [swapFun]
    by_cases hyt : y = ⊤; · subst hyt; simp [swapFun, hbt.symm]
    by_cases hxt : x = ⊤; · exact absurd (eq_top_iff.mpr (hxt ▸ hxy)) hyt
    by_cases hyb : y = ⊥; · exact absurd (eq_bot_iff.mpr (hyb ▸ hxy)) hxb
    obtain ⟨x₁, rfl⟩ := WithBot.ne_bot_iff_exists.mp hxb
    obtain ⟨y₁, rfl⟩ := WithBot.ne_bot_iff_exists.mp hyb
    have hx₁t : x₁ ≠ ⊤ := fun h ↦ hxt (congrArg (WithBot.some : WithTop _ → P) h)
    have hy₁t : y₁ ≠ ⊤ := fun h ↦ hyt (congrArg (WithBot.some : WithTop _ → P) h)
    obtain ⟨a, rfl⟩ := WithTop.ne_top_iff_exists.mp hx₁t
    obtain ⟨b, rfl⟩ := WithTop.ne_top_iff_exists.mp hy₁t
    have hab : a = b := Order.AntichainPoset.le_iff.mp
      (WithTop.coe_le_coe.mp (WithBot.coe_le_coe.mp hxy))
    subst hab; exact le_rfl
  let μ : P ≃o Pᵒᵈ :=
    { toFun x := OrderDual.toDual (swapFun x), invFun y := swapFun (OrderDual.ofDual y)
      left_inv x := hswap_inv x
      right_inv y := congrArg OrderDual.toDual (hswap_inv (OrderDual.ofDual y))
      map_rel_iff' := @fun x y ↦
        ⟨fun h ↦ by simpa [hswap_inv] using hswap_anti (x := swapFun y) (y := swapFun x) h,
         fun h ↦ hswap_anti h⟩ }
  have hμ : Order.IsPosetInvolution μ := Order.isPosetInvolution_iff.mpr fun x ↦ hswap_inv x
  have hρ : AlgEquiv.IsInvolution (mapAntiOrderAlgEquiv ℚ μ) := isInvolution_mapAntiOrderAlgEquiv hμ
  refine ⟨hinner, μ, hμ, hρ, isInvolution_liftAntiAut hρ, ?_⟩
  rw [extendAntiBimoduleEquiv_mapAntiOrderAlgEquiv]; ext p₁ p₂ hp
  rw [extendMapAntiOrderLinearEquiv_apply]
  have hp' : μ.symm (OrderDual.toDual p₂) ≤ μ.symm (OrderDual.toDual p₁) := by
    change OrderDual.toDual p₂ ≤ OrderDual.toDual p₁ at hp
    exact μ.symm.le_iff_le.mpr hp
  change (IncidenceAlgebra.zeta ℚ) (μ.symm (OrderDual.toDual p₂))
    (μ.symm (OrderDual.toDual p₁)) = (IncidenceAlgebra.zeta ℚ) p₁ p₂
  rw [IncidenceAlgebra.zeta_of_le hp', IncidenceAlgebra.zeta_of_le hp]
end NonLocallyFiniteWitness
end PaperLib.FinitaryIncidenceAlgebra
