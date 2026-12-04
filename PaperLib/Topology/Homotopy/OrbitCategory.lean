module

public import PaperLib.Topology.Homotopy.EquivariantDescent
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence

/-!
# Bredon Orbit Categories, Elmendorf Fixed-Point Diagrams, and Bredon Weak Equivalences

This module develops the Bredon orbit category `MulAction.OrbitCat G` of transitive left $G$-sets
$G / H$, the coset fixed-point Yoneda bijection
$\mathrm{Hom}_{\mathrm{Orb}_G}(G / H, G / K) \simeq (G / K)^H$ (`MulAction.cosetFixedPointEval`),
Elmendorf's contravariant fixed-point functor
`MulAction.fixedPointFunctor : (MulAction.OrbitCat G)ᵒᵖ ⥤ TopCat` and its categorical uniqueness
among fixed-point diagram models (`MulAction.IsFixedPointDiagram`), and Bredon weak equivalences
(`EquivariantMap.IsBredonWeakEquiv`) with 2-out-of-3 closure, equivariant homotopy invariance, and
domain-authentic `[Nontrivial]` witnesses on $\mathbb{R}$, $\mathbb{R}^\times$, and $\mathbb{Z}$.

## Main declarations

- `MulAction.OrbitCat`, `MulAction.OrbitCat.inclHom`, `MulAction.OrbitCat.subconjHom`,
  `MulAction.OrbitCat.conjIso`: the Bredon orbit category $\mathrm{Orb}_G$ with subgroup objects
  $H \le G$, $G$-equivariant coset morphisms $(G / H) \to[G] (G / K)$, and inclusion, subconjugacy,
  and conjugation morphisms.
- `MulAction.mem_fixedPoints_quotient_iff`, `MulAction.inv_coe_mem_fixedPoints_quotient_iff`,
  `MulAction.cosetFixedPointEval`: characterization of fixed cosets $(G / K)^H$ via subconjugacy and
  the Yoneda evaluation bijection $(H \longrightarrow K) \simeq (G / K)^H$.
- `MulAction.OrbitCat.fixedPointsMap`, `MulAction.fixedPointsConjHomeomorph`,
  `MulAction.fixedPointFunctor`, `EquivariantMap.fixedPointNatTrans`,
  `EquivariantHomeomorph.fixedPointNatIso`: Elmendorf's contravariant fixed-point functor
  $\Phi^G(X) \colon \mathrm{Orb}_G^{\mathrm{op}} \to \mathbf{Top}$ and its naturality in
  equivariant continuous maps and homeomorphisms.
- `MulAction.SignReflectReal`, `MulAction.IsFixedPointDiagram`,
  `MulAction.isFixedPointDiagram_fixedPointFunctor`,
  `MulAction.IsFixedPointDiagram.natIsoFixedPointFunctor`,
  `MulAction.exists_nontrivial_isFixedPointDiagram`,
  `MulAction.exists_nontrivial_not_isFixedPointDiagram`: real sign-reflection carrier, existence,
  uniqueness up to natural isomorphism, and `[Nontrivial]` separating witnesses for fixed-point
  diagram models.
- `EquivariantMap.IsBredonWeakEquiv`, `EquivariantMap.IsBredonWeakEquiv.id`,
  `EquivariantMap.IsBredonWeakEquiv.comp`, `EquivariantMap.IsBredonWeakEquiv.of_postcomp`,
  `EquivariantMap.IsBredonWeakEquiv.of_precomp`, `EquivariantHomotopyEquiv.isBredonWeakEquiv`,
  `MulAction.mulRightUnitsEquivariantHomeomorph`, `MulAction.mulRightUnitsEquivariantMap`,
  `MulAction.not_equivariantHomotopic_mulRightUnits_two_neg_one`,
  `MulAction.exists_nontrivial_isBredonWeakEquiv`,
  `MulAction.exists_nontrivial_not_isBredonWeakEquiv`: Bredon weak equivalences, 2-out-of-3 closure,
  and `[Nontrivial]` witnesses.
-/

@[expose] public section

open CategoryTheory Topology
open scoped unitInterval ContinuousMap

universe u

/-! ### 1. The Bredon Orbit Category -/

namespace MulAction

/-- Objects of the Bredon orbit category `Orb_G`, indexed by subgroups `H ≤ G` representing the
discrete transitive left `G`-sets `G ⧸ H`. -/
structure OrbitCat (G : Type u) [Group G] where
  /-- Underlying subgroup `H ≤ G` representing the left coset `G`-set `G ⧸ H`. -/
  subgroup : Subgroup G

namespace OrbitCat
section Category
variable {G : Type u} [Group G]

/-- Extensionality of objects in `MulAction.OrbitCat G` by their underlying subgroups. -/
@[ext]
theorem ext {H K : OrbitCat G} (h : H.subgroup = K.subgroup) : H = K := by
  cases H; cases K; cases h; rfl

/-- Category structure on `MulAction.OrbitCat G` whose morphisms `H ⟶ K` are `G`-equivariant maps
`(G ⧸ H.subgroup) →[G] (G ⧸ K.subgroup)`. -/
instance instCategory : Category.{u} (OrbitCat G) where
  Hom H K := (G ⧸ H.subgroup) →[G] (G ⧸ K.subgroup)
  id _ := MulActionHom.id G
  comp f g := g.comp f
  id_comp := MulActionHom.comp_id
  comp_id := MulActionHom.id_comp
  assoc _ _ _ := rfl

/-- `FunLike` instance viewing morphisms `H ⟶ K` in `MulAction.OrbitCat G` as maps
`(G ⧸ H.subgroup) → (G ⧸ K.subgroup)`. -/
instance instFunLikeHom (H K : OrbitCat G) :
    FunLike (H ⟶ K) (G ⧸ H.subgroup) (G ⧸ K.subgroup) :=
  inferInstanceAs (FunLike ((G ⧸ H.subgroup) →[G] (G ⧸ K.subgroup)) _ _)

/-- `MulActionHomClass` instance witnessing `G`-equivariance of morphisms in
`MulAction.OrbitCat G`. -/
instance instMulActionHomClassHom (H K : OrbitCat G) :
    MulActionHomClass (H ⟶ K) G (G ⧸ H.subgroup) (G ⧸ K.subgroup) :=
  inferInstanceAs (MulActionHomClass ((G ⧸ H.subgroup) →[G] (G ⧸ K.subgroup)) _ _ _)

/-- Pointwise extensionality for morphisms in `MulAction.OrbitCat G`. -/
@[ext]
theorem hom_ext {H K : OrbitCat G} {φ₁ φ₂ : H ⟶ K}
    (h : ∀ q : G ⧸ H.subgroup, φ₁ q = φ₂ q) : φ₁ = φ₂ :=
  MulActionHom.ext h

/-- Applying the identity morphism in `MulAction.OrbitCat G` fixes every coset. -/
@[simp, grind =]
theorem id_apply (H : OrbitCat G) (q : G ⧸ H.subgroup) : (𝟙 H : H ⟶ H) q = q := rfl

/-- Applying a composition of morphisms in `MulAction.OrbitCat G` evaluates sequentially. -/
@[simp, grind =]
theorem comp_apply {H K L : OrbitCat G} (φ : H ⟶ K) (ψ : K ⟶ L) (q : G ⧸ H.subgroup) :
    (φ ≫ ψ) q = ψ (φ q) := rfl

/-- Inclusion morphism `G ⧸ H.subgroup →[G] G ⧸ K.subgroup` in `MulAction.OrbitCat G` induced by a
subgroup inclusion `H.subgroup ≤ K.subgroup`. -/
def inclHom {H K : OrbitCat G} (h : H.subgroup ≤ K.subgroup) : H ⟶ K where
  toFun q :=
    Quotient.liftOn' q (fun x : G ↦ (x : G ⧸ K.subgroup)) fun _ _ hrel ↦
      QuotientGroup.eq.mpr (h (QuotientGroup.leftRel_apply.mp hrel))
  map_smul' _ q := QuotientGroup.induction_on q fun _ ↦ rfl

/-- Evaluating `inclHom h` on a coset `x H` yields `x K`. -/
@[simp, grind =]
theorem inclHom_mk {H K : OrbitCat G} (h : H.subgroup ≤ K.subgroup) (x : G) :
    inclHom h (x : G ⧸ H.subgroup) = (x : G ⧸ K.subgroup) := rfl

/-- The inclusion morphism from `H` to itself is the identity morphism in `MulAction.OrbitCat G`. -/
@[simp, grind =]
theorem inclHom_refl (H : OrbitCat G) : inclHom (le_rfl : H.subgroup ≤ H.subgroup) = 𝟙 H := by
  ext q
  exact QuotientGroup.induction_on q fun _ ↦ rfl

/-- Composition of inclusion morphisms in `MulAction.OrbitCat G` corresponds to transitivity of
subgroup inclusions. -/
@[simp, grind =]
theorem inclHom_comp {H K L : OrbitCat G} (h₁ : H.subgroup ≤ K.subgroup)
    (h₂ : K.subgroup ≤ L.subgroup) :
    inclHom h₁ ≫ inclHom h₂ = inclHom (h₁.trans h₂) := by
  ext q
  exact QuotientGroup.induction_on q fun _ ↦ rfl

/-- Subconjugacy compatibility on left coset representatives: if `g H g⁻¹ ≤ K` and `x₁⁻¹ * x₂ ∈ H`,
then `(x₁ * g⁻¹)⁻¹ * (x₂ * g⁻¹) ∈ K`. -/
theorem conj_inv_mul_mem {H K : Subgroup G} {g x₁ x₂ : G}
    (hg : H.map (MulAut.conj g : G →* G) ≤ K) (hx : x₁⁻¹ * x₂ ∈ H) :
    (x₁ * g⁻¹)⁻¹ * (x₂ * g⁻¹) ∈ K := by
  have hmem : g * (x₁⁻¹ * x₂) * g⁻¹ ∈ K :=
    hg (Subgroup.mem_map.mpr ⟨x₁⁻¹ * x₂, hx, rfl⟩)
  have heq : (x₁ * g⁻¹)⁻¹ * (x₂ * g⁻¹) = g * (x₁⁻¹ * x₂) * g⁻¹ := by
    simp [mul_inv_rev, mul_assoc]
  rwa [heq]

/-- Subconjugacy morphism `G ⧸ H.subgroup →[G] G ⧸ K.subgroup` sending `x H` to `x g⁻¹ K` whenever
`g H g⁻¹ ≤ K`. -/
def subconjHom {H K : OrbitCat G} (g : G)
    (hg : H.subgroup.map (MulAut.conj g : G →* G) ≤ K.subgroup) : H ⟶ K where
  toFun q :=
    Quotient.liftOn' q (fun x : G ↦ ((x * g⁻¹ : G) : G ⧸ K.subgroup)) fun _ _ hrel ↦
      QuotientGroup.eq.mpr (conj_inv_mul_mem hg (QuotientGroup.leftRel_apply.mp hrel))
  map_smul' a q :=
    QuotientGroup.induction_on q fun x ↦ by
      change (((a * x) * g⁻¹ : G) : G ⧸ K.subgroup) = ((a * (x * g⁻¹) : G) : G ⧸ K.subgroup)
      rw [mul_assoc]

/-- Evaluating `subconjHom g hg` on a coset `x H` yields `(x * g⁻¹) K`. -/
@[simp, grind =]
theorem subconjHom_mk {H K : OrbitCat G} (g : G)
    (hg : H.subgroup.map (MulAut.conj g : G →* G) ≤ K.subgroup) (x : G) :
    subconjHom g hg (x : G ⧸ H.subgroup) = ((x * g⁻¹ : G) : G ⧸ K.subgroup) := rfl

/-- When `g ∈ K.subgroup` and `H.subgroup ≤ K.subgroup`, `subconjHom g hg` coincides with
`inclHom`. -/
theorem subconjHom_of_mem {H K : OrbitCat G} {g : G} (hgK : g ∈ K.subgroup)
    (hHK : H.subgroup ≤ K.subgroup)
    (hg : H.subgroup.map (MulAut.conj g : G →* G) ≤ K.subgroup := by
      rintro _ ⟨h, hh, rfl⟩
      exact K.subgroup.mul_mem (K.subgroup.mul_mem hgK (hHK hh)) (K.subgroup.inv_mem hgK)) :
    subconjHom g hg = inclHom hHK := by
  ext q
  refine QuotientGroup.induction_on q fun x ↦ ?_
  simp only [subconjHom_mk, inclHom_mk]
  exact QuotientGroup.mk_mul_of_mem x (K.subgroup.inv_mem hgK)

/-- Subconjugacy by `1 : G` equals the subgroup inclusion morphism `inclHom hHK`. -/
@[simp, grind =]
theorem subconjHom_one {H K : OrbitCat G} (hHK : H.subgroup ≤ K.subgroup)
    (hg : H.subgroup.map (MulAut.conj (1 : G) : G →* G) ≤ K.subgroup) :
    subconjHom (1 : G) hg = inclHom hHK :=
  subconjHom_of_mem K.subgroup.one_mem hHK hg

/-- Conjugating `g H g⁻¹` by `g⁻¹` lands back inside `H`. -/
theorem map_conj_inv_le (H : Subgroup G) (g : G) :
    (H.map (MulAut.conj g : G →* G)).map (MulAut.conj g⁻¹ : G →* G) ≤ H := by
  rintro _ ⟨_, ⟨h, hh, rfl⟩, rfl⟩
  simpa [MulAut.conj_apply, mul_assoc] using hh

/-- Conjugation isomorphism `H ≅ ⟨g H g⁻¹⟩` in `MulAction.OrbitCat G` sending `x H` to
`x g⁻¹ (g H g⁻¹)`. -/
def conjIso (H : OrbitCat G) (g : G) :
    H ≅ ⟨H.subgroup.map (MulAut.conj g : G →* G)⟩ where
  hom := subconjHom (K := ⟨H.subgroup.map (MulAut.conj g : G →* G)⟩) g le_rfl
  inv := subconjHom (H := ⟨H.subgroup.map (MulAut.conj g : G →* G)⟩) (K := H) g⁻¹
    (map_conj_inv_le H.subgroup g)
  hom_inv_id := by
    ext q
    refine QuotientGroup.induction_on q fun x ↦ ?_
    rw [comp_apply, id_apply, subconjHom_mk, subconjHom_mk, inv_inv, mul_assoc, inv_mul_cancel,
      mul_one]
  inv_hom_id := by
    ext q
    refine QuotientGroup.induction_on q fun x ↦ ?_
    rw [comp_apply, id_apply, subconjHom_mk, subconjHom_mk, inv_inv, mul_assoc, mul_inv_cancel,
      mul_one]

/-- Definitional unfolding of `(conjIso H g).hom`. -/
theorem conjIso_hom_def (H : OrbitCat G) (g : G) :
    (conjIso H g).hom =
      subconjHom (K := ⟨H.subgroup.map (MulAut.conj g : G →* G)⟩) g le_rfl :=
  rfl

/-- Definitional unfolding of `(conjIso H g).inv`. -/
theorem conjIso_inv_def (H : OrbitCat G) (g : G) :
    (conjIso H g).inv =
      subconjHom (H := ⟨H.subgroup.map (MulAut.conj g : G →* G)⟩) (K := H) g⁻¹
        (map_conj_inv_le H.subgroup g) :=
  rfl

/-- Evaluating `(conjIso H g).hom` on a coset `x H` yields `(x * g⁻¹) (g H g⁻¹)`. -/
@[simp, grind =]
theorem conjIso_hom_mk (H : OrbitCat G) (g x : G) :
    (conjIso H g).hom (x : G ⧸ H.subgroup) =
      ((x * g⁻¹ : G) : G ⧸ H.subgroup.map (MulAut.conj g : G →* G)) := rfl

/-- Evaluating `(conjIso H g).inv` on a coset `x (g H g⁻¹)` yields `(x * g) H`. -/
@[simp, grind =]
theorem conjIso_inv_mk (H : OrbitCat G) (g x : G) :
    (conjIso H g).inv (x : G ⧸ H.subgroup.map (MulAut.conj g : G →* G)) =
      ((x * g : G) : G ⧸ H.subgroup) := by
  rw [conjIso_inv_def, subconjHom_mk, inv_inv]

end Category
end OrbitCat

/-! ### 2. Coset Fixed-Point Yoneda Bijection -/

section CosetYoneda
variable {G : Type u} [Group G]

/-- A left coset `a K ∈ G ⧸ K` is fixed by `H` if and only if `a⁻¹ H a ≤ K`. -/
theorem mem_fixedPoints_quotient_iff (H K : Subgroup G) (a : G) :
    (a : G ⧸ K) ∈ MulAction.fixedPoints H (G ⧸ K) ↔
      H.map (MulAut.conj a⁻¹ : G →* G) ≤ K := by
  rw [MulAction.mem_fixedPoints]
  refine ⟨fun ha _ hmem ↦ ?_, fun hle ⟨h, hh⟩ ↦ ?_⟩
  · rcases Subgroup.mem_map.mp hmem with ⟨h, hh, rfl⟩
    have hfix : (h : G) • (a : G ⧸ K) = (a : G ⧸ K) := ha ⟨h, hh⟩
    have heq : (a : G ⧸ K) = ((h * a : G) : G ⧸ K) := hfix.symm
    have hk : a⁻¹ * (h * a) ∈ K := QuotientGroup.eq.mp heq
    simpa [MulAut.conj_apply, mul_assoc] using hk
  · have hk : a⁻¹ * h * (a⁻¹)⁻¹ ∈ K := hle (Subgroup.mem_map.mpr ⟨h, hh, rfl⟩)
    have heq : (a : G ⧸ K) = ((h * a : G) : G ⧸ K) :=
      QuotientGroup.eq.mpr (by simpa [mul_assoc] using hk)
    exact heq.symm

/-- A left coset `g⁻¹ K ∈ G ⧸ K` is fixed by `H` if and only if `g H g⁻¹ ≤ K`. -/
theorem inv_coe_mem_fixedPoints_quotient_iff (H K : Subgroup G) (g : G) :
    ((g⁻¹ : G) : G ⧸ K) ∈ MulAction.fixedPoints H (G ⧸ K) ↔
      H.map (MulAut.conj g : G →* G) ≤ K := by
  simpa using mem_fixedPoints_quotient_iff H K g⁻¹

/-- Evaluating a morphism `φ : H ⟶ K` in `MulAction.OrbitCat G` at the identity coset `1 H` lands in
`H`-fixed cosets `(G ⧸ K.subgroup)^H`. -/
theorem OrbitCat.apply_one_mem_fixedPoints {H K : OrbitCat G} (φ : H ⟶ K) :
    φ ((1 : G) : G ⧸ H.subgroup) ∈ MulAction.fixedPoints H.subgroup (G ⧸ K.subgroup) := by
  intro ⟨h, hh⟩
  have hcoset : (h : G) • ((1 : G) : G ⧸ H.subgroup) = ((1 : G) : G ⧸ H.subgroup) := by
    rw [← MulAction.mem_stabilizer_iff, MulAction.stabilizer_quotient]
    exact hh
  calc (h : G) • φ ((1 : G) : G ⧸ H.subgroup)
      = φ ((h : G) • ((1 : G) : G ⧸ H.subgroup)) := (map_smul φ h _).symm
    _ = φ ((1 : G) : G ⧸ H.subgroup) := by rw [hcoset]

/-- Well-defined scalar action on `x : X^K` by a coset `q ∈ G ⧸ K`. -/
def OrbitCat.cosetSmulVal {X : Type*} [MulAction G X] {K : Subgroup G} (q : G ⧸ K)
    (x : MulAction.fixedPoints K X) : X :=
  Quotient.liftOn' q (fun a : G ↦ a • x.1) fun a₁ a₂ hrel ↦ by
    have hfix : (a₁⁻¹ * a₂) • x.1 = x.1 := x.2 ⟨a₁⁻¹ * a₂, QuotientGroup.leftRel_apply.mp hrel⟩
    calc a₁ • x.1
        = a₁ • ((a₁⁻¹ * a₂) • x.1) := by rw [hfix]
      _ = (a₁ * (a₁⁻¹ * a₂)) • x.1 := (mul_smul a₁ _ _).symm
      _ = a₂ • x.1 := by rw [mul_inv_cancel_left]

/-- Acting on `x : X^K` by the coset `a K` returns `a • x.1`. -/
@[simp, grind =]
theorem OrbitCat.cosetSmulVal_mk {X : Type*} [MulAction G X] {K : Subgroup G} (a : G)
    (x : MulAction.fixedPoints K X) :
    OrbitCat.cosetSmulVal (a : G ⧸ K) x = a • x.1 := rfl

/-- Coset fixed-point Yoneda bijection `Hom_{Orb_G}(G ⧸ H, G ⧸ K) ≃ (G ⧸ K)^H` given by evaluation
at the identity coset `1 H ∈ G ⧸ H`. -/
def cosetFixedPointEval (H K : OrbitCat G) :
    (H ⟶ K) ≃ MulAction.fixedPoints H.subgroup (G ⧸ K.subgroup) where
  toFun φ := ⟨φ ((1 : G) : G ⧸ H.subgroup), OrbitCat.apply_one_mem_fixedPoints φ⟩
  invFun q :=
    { toFun := fun p ↦ OrbitCat.cosetSmulVal p q
      map_smul' := fun g p ↦ QuotientGroup.induction_on p fun x ↦ mul_smul g x q.1 }
  left_inv φ := by
    ext p
    refine QuotientGroup.induction_on p fun x ↦ ?_
    change x • φ ((1 : G) : G ⧸ H.subgroup) = φ (x : G ⧸ H.subgroup)
    rw [← map_smul, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
  right_inv q := Subtype.ext (one_smul G q.1)

/-- Coercing `cosetFixedPointEval H K φ` to `G ⧸ K.subgroup` yields `φ (1 H)`. -/
@[simp, grind =]
theorem coe_cosetFixedPointEval_apply (H K : OrbitCat G) (φ : H ⟶ K) :
    ((cosetFixedPointEval H K φ : MulAction.fixedPoints H.subgroup (G ⧸ K.subgroup)) :
      G ⧸ K.subgroup) = φ ((1 : G) : G ⧸ H.subgroup) := rfl

/-- Evaluating `(cosetFixedPointEval H K).symm q` on a coset `x H` returns `x • q.1`. -/
@[simp, grind =]
theorem cosetFixedPointEval_symm_apply_mk (H K : OrbitCat G)
    (q : MulAction.fixedPoints H.subgroup (G ⧸ K.subgroup)) (x : G) :
    (cosetFixedPointEval H K).symm q (x : G ⧸ H.subgroup) = x • q.1 := rfl

/-- On an explicit fixed coset `g⁻¹ K ∈ (G ⧸ K)^H`, the inverse of `MulAction.cosetFixedPointEval`
equals `OrbitCat.subconjHom g`. -/
theorem cosetFixedPointEval_symm_eq_subconjHom (H K : OrbitCat G) (g : G)
    (hq : ((g⁻¹ : G) : G ⧸ K.subgroup) ∈ MulAction.fixedPoints H.subgroup (G ⧸ K.subgroup)) :
    (cosetFixedPointEval H K).symm ⟨((g⁻¹ : G) : G ⧸ K.subgroup), hq⟩ =
      OrbitCat.subconjHom g
        ((inv_coe_mem_fixedPoints_quotient_iff H.subgroup K.subgroup g).mp hq) := by
  ext p
  exact QuotientGroup.induction_on p fun _ ↦ rfl

end CosetYoneda

/-! ### 3. Elmendorf's Contravariant Fixed-Point Functor and Uniqueness -/

section FixedPointFunctor
variable {G : Type u} [Group G]

/-- Continuous inclusion `X^K ↪ X^H` of subgroup fixed-point subspaces when `H ≤ K`. -/
def fixedPointIncl {X : Type*} [TopologicalSpace X] [MulAction G X] {H K : Subgroup G}
    (h : H ≤ K) : C(MulAction.fixedPoints K X, MulAction.fixedPoints H X) where
  toFun x := ⟨x.1, fun ⟨k, hk⟩ ↦ x.2 ⟨k, h hk⟩⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

/-- Pointwise coercion of `fixedPointIncl h x` equals `x.1`. -/
@[simp, grind =]
theorem coe_fixedPointIncl_apply {X : Type*} [TopologicalSpace X] [MulAction G X]
    {H K : Subgroup G} (h : H ≤ K) (x : MulAction.fixedPoints K X) :
    ((fixedPointIncl h x : MulAction.fixedPoints H X) : X) = x.1 := rfl

/-- Conjugation homeomorphism `X^H ≃ₜ X^{g H g⁻¹}` sending `x ↦ g • x` with inverse
`y ↦ g⁻¹ • y`. -/
def fixedPointsConjHomeomorph (X : Type*) [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (H : Subgroup G) (g : G) :
    MulAction.fixedPoints H X ≃ₜ MulAction.fixedPoints (H.map (MulAut.conj g : G →* G)) X where
  toFun x := ⟨g • x.1, MulAction.smul_mem_fixedPoints_map_conj H g x.2⟩
  invFun y := ⟨g⁻¹ • y.1, MulAction.inv_smul_mem_fixedPoints_of_map_conj_le le_rfl y.2⟩
  left_inv x := Subtype.ext (inv_smul_smul g x.1)
  right_inv y := Subtype.ext (smul_inv_smul g y.1)
  continuous_toFun := ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_const_smul g⁻¹).comp continuous_subtype_val).subtype_mk _

/-- Pointwise coercion of `fixedPointsConjHomeomorph X H g x` equals `g • x.1`. -/
@[simp, grind =]
theorem coe_fixedPointsConjHomeomorph_apply {X : Type*} [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (H : Subgroup G) (g : G) (x : MulAction.fixedPoints H X) :
    ((fixedPointsConjHomeomorph X H g x :
      MulAction.fixedPoints (H.map (MulAut.conj g : G →* G)) X) : X) = g • x.1 := rfl

/-- Pointwise coercion of `(fixedPointsConjHomeomorph X H g).symm y` equals `g⁻¹ • y.1`. -/
@[simp, grind =]
theorem coe_fixedPointsConjHomeomorph_symm_apply {X : Type*} [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (H : Subgroup G) (g : G)
    (y : MulAction.fixedPoints (H.map (MulAut.conj g : G →* G)) X) :
    (((fixedPointsConjHomeomorph X H g).symm y : MulAction.fixedPoints H X) : X) = g⁻¹ • y.1 := rfl

namespace OrbitCat

/-- Acting on `x ∈ X^K` by the coset `φ (1 H)` of a morphism `φ : H ⟶ K` lands in `X^H`. -/
theorem cosetSmulVal_apply_one_mem_fixedPoints {X : Type*} [MulAction G X] {H K : OrbitCat G}
    (φ : H ⟶ K) (x : MulAction.fixedPoints K.subgroup X) :
    cosetSmulVal (φ ((1 : G) : G ⧸ H.subgroup)) x ∈ MulAction.fixedPoints H.subgroup X := by
  have hq : φ ((1 : G) : G ⧸ H.subgroup) ∈ MulAction.fixedPoints H.subgroup (G ⧸ K.subgroup) :=
    apply_one_mem_fixedPoints φ
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (φ ((1 : G) : G ⧸ H.subgroup))
  rw [← ha] at hq ⊢
  have hconj : H.subgroup.map (MulAut.conj a⁻¹ : G →* G) ≤ K.subgroup :=
    (MulAction.mem_fixedPoints_quotient_iff H.subgroup K.subgroup a).mp hq
  simpa only [cosetSmulVal_mk, inv_inv] using
    MulAction.inv_smul_mem_fixedPoints_of_map_conj_le hconj x.2

/-- Contravariant continuous map `X^K → X^H` induced by a morphism `φ : H ⟶ K` in
`MulAction.OrbitCat G`, sending `x` to `a • x` where `φ (1 H) = a K`. -/
def fixedPointsMap (X : Type*) [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    {H K : OrbitCat G} (φ : H ⟶ K) :
    C(MulAction.fixedPoints K.subgroup X, MulAction.fixedPoints H.subgroup X) where
  toFun x :=
    ⟨cosetSmulVal (φ ((1 : G) : G ⧸ H.subgroup)) x,
      cosetSmulVal_apply_one_mem_fixedPoints φ x⟩
  continuous_toFun := by
    obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (φ ((1 : G) : G ⧸ H.subgroup))
    refine (((continuous_const_smul a).comp continuous_subtype_val).congr fun x ↦ ?_).subtype_mk _
    change a • x.1 = cosetSmulVal (φ ((1 : G) : G ⧸ H.subgroup)) x
    rw [← ha, cosetSmulVal_mk]

/-- Coercion formula for `fixedPointsMap X φ x` in terms of `cosetSmulVal`. -/
@[simp, grind =]
theorem coe_fixedPointsMap_apply (X : Type*) [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] {H K : OrbitCat G} (φ : H ⟶ K)
    (x : MulAction.fixedPoints K.subgroup X) :
    ((fixedPointsMap X φ x : MulAction.fixedPoints H.subgroup X) : X) =
      cosetSmulVal (φ ((1 : G) : G ⧸ H.subgroup)) x := rfl

/-- `fixedPointsMap X` sends the identity morphism `𝟙 H` to `ContinuousMap.id`. -/
@[simp, grind =]
theorem fixedPointsMap_id (X : Type*) [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (H : OrbitCat G) :
    fixedPointsMap X (𝟙 H) = ContinuousMap.id _ := by
  ext x
  exact one_smul G x.1

/-- `fixedPointsMap X` reverses composition: `fixedPointsMap X (φ ≫ ψ)` equals
`(fixedPointsMap X φ).comp (fixedPointsMap X ψ)`. -/
@[simp, grind =]
theorem fixedPointsMap_comp (X : Type*) [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] {H K L : OrbitCat G} (φ : H ⟶ K) (ψ : K ⟶ L) :
    fixedPointsMap X (φ ≫ ψ) = (fixedPointsMap X φ).comp (fixedPointsMap X ψ) := by
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (φ ((1 : G) : G ⧸ H.subgroup))
  obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (ψ ((1 : G) : G ⧸ K.subgroup))
  have hab : (φ ≫ ψ) ((1 : G) : G ⧸ H.subgroup) = ((a * b : G) : G ⧸ L.subgroup) := by
    calc (φ ≫ ψ) ((1 : G) : G ⧸ H.subgroup)
        = ψ (φ ((1 : G) : G ⧸ H.subgroup)) := rfl
      _ = ψ (a : G ⧸ K.subgroup) := by rw [← ha]
      _ = ψ (a • ((1 : G) : G ⧸ K.subgroup)) := by
          rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
      _ = a • ψ ((1 : G) : G ⧸ K.subgroup) := map_smul ψ a _
      _ = a • (b : G ⧸ L.subgroup) := by rw [← hb]
      _ = ((a * b : G) : G ⧸ L.subgroup) := rfl
  ext x
  simp only [ContinuousMap.comp_apply, coe_fixedPointsMap_apply, hab, ← ha, ← hb, cosetSmulVal_mk]
  exact mul_smul a b x.1

/-- Under `fixedPointsMap`, the inclusion morphism `inclHom h` acts as
`MulAction.fixedPointIncl`. -/
@[simp, grind =]
theorem fixedPointsMap_inclHom (X : Type*) [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] {H K : OrbitCat G} (h : H.subgroup ≤ K.subgroup) :
    fixedPointsMap X (inclHom h) = MulAction.fixedPointIncl h := by
  ext x
  exact one_smul G x.1

/-- Pointwise coercion formula for `fixedPointsMap` on `inclHom`. -/
theorem coe_fixedPointsMap_inclHom (X : Type*) [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] {H K : OrbitCat G} (h : H.subgroup ≤ K.subgroup)
    (x : MulAction.fixedPoints K.subgroup X) :
    ((fixedPointsMap X (inclHom h) x : MulAction.fixedPoints H.subgroup X) : X) = x.1 := by
  simp

/-- Under `fixedPointsMap`, the subconjugacy morphism `subconjHom g hg` acts as `x ↦ g⁻¹ • x`. -/
@[grind =]
theorem coe_fixedPointsMap_subconjHom (X : Type*) [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] {H K : OrbitCat G} (g : G)
    (hg : H.subgroup.map (MulAut.conj g : G →* G) ≤ K.subgroup)
    (x : MulAction.fixedPoints K.subgroup X) :
    ((fixedPointsMap X (subconjHom g hg) x : MulAction.fixedPoints H.subgroup X) : X) =
      g⁻¹ • x.1 := by
  simp

/-- When `g ∈ K.subgroup` and `H.subgroup ≤ K.subgroup`, `fixedPointsMap` on `subconjHom g hg`
reduces to `MulAction.fixedPointIncl hHK`. -/
theorem fixedPointsMap_subconjHom_of_mem (X : Type*) [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] {H K : OrbitCat G} {g : G} (hgK : g ∈ K.subgroup)
    (hHK : H.subgroup ≤ K.subgroup)
    (hg : H.subgroup.map (MulAut.conj g : G →* G) ≤ K.subgroup) :
    fixedPointsMap X (subconjHom g hg) = MulAction.fixedPointIncl hHK := by
  rw [subconjHom_of_mem hgK hHK hg, fixedPointsMap_inclHom]

/-- Under `fixedPointsMap`, `(conjIso H g).inv` acts as `MulAction.fixedPointsConjHomeomorph`. -/
@[simp, grind =]
theorem fixedPointsMap_conjIso_inv (X : Type*) [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (H : OrbitCat G) (g : G) :
    fixedPointsMap X (conjIso H g).inv =
      (MulAction.fixedPointsConjHomeomorph X H.subgroup g : C(_, _)) := by
  ext x
  rw [conjIso_inv_def, coe_fixedPointsMap_subconjHom, inv_inv]
  rfl

/-- Under `fixedPointsMap`, `(conjIso H g).hom` acts as the inverse of
`MulAction.fixedPointsConjHomeomorph`. -/
@[simp, grind =]
theorem fixedPointsMap_conjIso_hom (X : Type*) [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (H : OrbitCat G) (g : G) :
    fixedPointsMap X (conjIso H g).hom =
      ((MulAction.fixedPointsConjHomeomorph X H.subgroup g).symm : C(_, _)) := by
  ext y
  rw [conjIso_hom_def, coe_fixedPointsMap_subconjHom]
  rfl

end OrbitCat

variable (G) in
/-- Elmendorf's contravariant fixed-point functor `Φ^G(X) : (OrbitCat G)ᵒᵖ ⥤ TopCat` sending `H`
to `X^H` and `φ : H ⟶ K` to `OrbitCat.fixedPointsMap X φ : X^K → X^H`. -/
def fixedPointFunctor (X : Type u) [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] : (OrbitCat G)ᵒᵖ ⥤ TopCat.{u} where
  obj H := TopCat.of (MulAction.fixedPoints (Opposite.unop H).subgroup X)
  map f := TopCat.ofHom (OrbitCat.fixedPointsMap X f.unop)
  map_id _ := by simp [OrbitCat.fixedPointsMap_id]
  map_comp f g := by
    change TopCat.ofHom (OrbitCat.fixedPointsMap X (g.unop ≫ f.unop)) = _
    rw [OrbitCat.fixedPointsMap_comp, TopCat.ofHom_comp]

variable (G) in
/-- Object value of `fixedPointFunctor G X` at `Opposite.op H` is `TopCat.of (X^H)`. -/
theorem fixedPointFunctor_obj (X : Type u) [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (H : OrbitCat G) :
    (fixedPointFunctor G X).obj (Opposite.op H) =
      TopCat.of (MulAction.fixedPoints H.subgroup X) := rfl

variable (G) in
/-- Morphism value of `fixedPointFunctor G X` at `φ.op` is `TopCat.ofHom (fixedPointsMap X φ)`. -/
@[simp, grind =]
theorem fixedPointFunctor_map (X : Type u) [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] {H K : OrbitCat G} (φ : H ⟶ K) :
    (fixedPointFunctor G X).map φ.op = TopCat.ofHom (OrbitCat.fixedPointsMap X φ) := rfl

end FixedPointFunctor
end MulAction

section Naturality
variable {G X Y Z : Type u} [Group G]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [MulAction G X] [MulAction G Y] [MulAction G Z]
  [ContinuousConstSMul G X] [ContinuousConstSMul G Y] [ContinuousConstSMul G Z]

/-- Every `G`-equivariant continuous map `f : X → Y` intertwines `OrbitCat.fixedPointsMap`. -/
theorem EquivariantMap.fixedPointMap_comp_fixedPointsMap (f : EquivariantMap G X Y)
    {H K : MulAction.OrbitCat G} (φ : H ⟶ K) :
    (f.fixedPointMap H.subgroup).comp (MulAction.OrbitCat.fixedPointsMap X φ) =
      (MulAction.OrbitCat.fixedPointsMap Y φ).comp (f.fixedPointMap K.subgroup) := by
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (φ ((1 : G) : G ⧸ H.subgroup))
  ext x
  simp only [ContinuousMap.comp_apply, EquivariantMap.coe_fixedPointMap_apply,
    MulAction.OrbitCat.coe_fixedPointsMap_apply, ← ha, MulAction.OrbitCat.cosetSmulVal_mk]
  exact f.map_smul a x.1

/-- Natural transformation `Φ^G(f) : Φ^G(X) ⟶ Φ^G(Y)` induced by `f : EquivariantMap G X Y`. -/
def EquivariantMap.fixedPointNatTrans (f : EquivariantMap G X Y) :
    MulAction.fixedPointFunctor G X ⟶ MulAction.fixedPointFunctor G Y where
  app H := TopCat.ofHom (f.fixedPointMap (Opposite.unop H).subgroup)
  naturality _ _ φ := by
    change TopCat.ofHom (MulAction.OrbitCat.fixedPointsMap X φ.unop) ≫
        TopCat.ofHom (f.fixedPointMap _) =
      TopCat.ofHom (f.fixedPointMap _) ≫
        TopCat.ofHom (MulAction.OrbitCat.fixedPointsMap Y φ.unop)
    rw [← TopCat.ofHom_comp, ← TopCat.ofHom_comp, f.fixedPointMap_comp_fixedPointsMap]

/-- Component of `f.fixedPointNatTrans` at `H` is `TopCat.ofHom (f.fixedPointMap H.unop)`. -/
@[simp, grind =]
theorem EquivariantMap.fixedPointNatTrans_app (f : EquivariantMap G X Y)
    (H : (MulAction.OrbitCat G)ᵒᵖ) :
    f.fixedPointNatTrans.app H = TopCat.ofHom (f.fixedPointMap (Opposite.unop H).subgroup) := rfl

/-- `EquivariantMap.fixedPointNatTrans` preserves the identity map. -/
@[simp, grind =]
theorem EquivariantMap.fixedPointNatTrans_id :
    (EquivariantMap.id G X).fixedPointNatTrans = 𝟙 (MulAction.fixedPointFunctor G X) := by
  refine NatTrans.ext (funext fun H ↦ ?_)
  rw [fixedPointNatTrans_app, NatTrans.id_app, EquivariantMap.fixedPointMap_id]
  rfl

/-- `EquivariantMap.fixedPointNatTrans` preserves composition covariantly. -/
@[simp, grind =]
theorem EquivariantMap.fixedPointNatTrans_comp (g : EquivariantMap G Y Z)
    (f : EquivariantMap G X Y) :
    (g.comp f).fixedPointNatTrans = f.fixedPointNatTrans ≫ g.fixedPointNatTrans := by
  refine NatTrans.ext (funext fun H ↦ ?_)
  rw [fixedPointNatTrans_app, NatTrans.comp_app, fixedPointNatTrans_app, fixedPointNatTrans_app,
    EquivariantMap.fixedPointMap_comp, TopCat.ofHom_comp]
  rfl

/-- Natural isomorphism `Φ^G(X) ≅ Φ^G(Y)` induced by `e : EquivariantHomeomorph G X Y`. -/
def EquivariantHomeomorph.fixedPointNatIso (e : EquivariantHomeomorph G X Y) :
    MulAction.fixedPointFunctor G X ≅ MulAction.fixedPointFunctor G Y where
  hom := e.toEquivariantMap.fixedPointNatTrans
  inv := e.symm.toEquivariantMap.fixedPointNatTrans
  hom_inv_id := by
    rw [← EquivariantMap.fixedPointNatTrans_comp, e.symm_toEquivariantMap_comp,
      EquivariantMap.fixedPointNatTrans_id]
  inv_hom_id := by
    rw [← EquivariantMap.fixedPointNatTrans_comp, e.toEquivariantMap_comp_symm,
      EquivariantMap.fixedPointNatTrans_id]

/-- Forward natural transformation of `e.fixedPointNatIso`. -/
@[simp, grind =]
theorem EquivariantHomeomorph.fixedPointNatIso_hom (e : EquivariantHomeomorph G X Y) :
    e.fixedPointNatIso.hom = e.toEquivariantMap.fixedPointNatTrans := rfl

/-- Inverse natural transformation of `e.fixedPointNatIso`. -/
@[simp, grind =]
theorem EquivariantHomeomorph.fixedPointNatIso_inv (e : EquivariantHomeomorph G X Y) :
    e.fixedPointNatIso.inv = e.symm.toEquivariantMap.fixedPointNatTrans := rfl

end Naturality

namespace MulAction
section DiagramUniqueness
variable {G : Type u} [Group G]

/-- A contravariant diagram `D : (OrbitCat G)ᵒᵖ ⥤ TopCat.{u}` is a fixed-point diagram model for a
topological `G`-space `X` if there exist homeomorphisms `D(H) ≃ₜ X^H` intertwining `D(φ)` with
`OrbitCat.fixedPointsMap X φ` for every morphism `φ : H ⟶ K` in `OrbitCat G`. -/
def IsFixedPointDiagram (D : (OrbitCat G)ᵒᵖ ⥤ TopCat.{u}) (X : Type u)
    [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] : Prop :=
  ∃ θ : ∀ H : OrbitCat G, D.obj (Opposite.op H) ≃ₜ MulAction.fixedPoints H.subgroup X,
    ∀ {H K : OrbitCat G} (φ : H ⟶ K) (y : D.obj (Opposite.op K)),
      θ H (D.map φ.op y) = OrbitCat.fixedPointsMap X φ (θ K y)

/-- Unfolding characterization of `MulAction.IsFixedPointDiagram D X`. -/
@[grind =]
theorem isFixedPointDiagram_iff (D : (OrbitCat G)ᵒᵖ ⥤ TopCat.{u}) (X : Type u)
    [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] :
    IsFixedPointDiagram D X ↔
      ∃ θ : ∀ H : OrbitCat G, D.obj (Opposite.op H) ≃ₜ MulAction.fixedPoints H.subgroup X,
        ∀ {H K : OrbitCat G} (φ : H ⟶ K) (y : D.obj (Opposite.op K)),
          θ H (D.map φ.op y) = OrbitCat.fixedPointsMap X φ (θ K y) :=
  Iff.rfl

/-- Elmendorf's fixed-point functor `MulAction.fixedPointFunctor G X` is a fixed-point diagram
model for `X`. -/
theorem isFixedPointDiagram_fixedPointFunctor (X : Type u) [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] :
    IsFixedPointDiagram (fixedPointFunctor G X) X :=
  ⟨fun _ ↦ Homeomorph.refl _, fun _ _ ↦ rfl⟩

/-- Categorical uniqueness of fixed-point diagram models: any fixed-point diagram model `D` for `X`
is naturally isomorphic to `MulAction.fixedPointFunctor G X`. -/
theorem IsFixedPointDiagram.natIsoFixedPointFunctor {D : (OrbitCat G)ᵒᵖ ⥤ TopCat.{u}}
    {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (hD : IsFixedPointDiagram D X) :
    Nonempty (D ≅ fixedPointFunctor G X) := by
  obtain ⟨θ, hθ⟩ := hD
  refine ⟨NatIso.ofComponents (fun H ↦ TopCat.isoOfHomeo (θ H.unop)) fun {K₁ H₁} f ↦ ?_⟩
  ext y
  exact hθ f.unop y

end DiagramUniqueness

section DiagramWitnesses

/-- The real line `ℝ` equipped with the Euclidean topology and the sign-reflection action
`g • x = zmod2Sign g * x` of `Multiplicative (ZMod 2)`. -/
structure SignReflectReal where
  /-- Underlying real coordinate. -/
  val : ℝ

namespace SignReflectReal

/-- Extensionality for `MulAction.SignReflectReal`. -/
@[ext]
theorem ext {x y : SignReflectReal} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

/-- Euclidean topology on `MulAction.SignReflectReal` induced from `ℝ`. -/
instance instTopologicalSpace : TopologicalSpace SignReflectReal :=
  TopologicalSpace.induced val inferInstance

/-- Homeomorphism between `MulAction.SignReflectReal` and `ℝ`. -/
def homeomorphReal : SignReflectReal ≃ₜ ℝ where
  toFun := val
  invFun x := ⟨x⟩
  left_inv x := by cases x; rfl
  right_inv _ := rfl
  continuous_toFun := continuous_iff_le_induced.mpr le_rfl
  continuous_invFun := continuous_induced_rng.mpr continuous_id

/-- Forward evaluation of `SignReflectReal.homeomorphReal` extracts the underlying real value. -/
@[simp, grind =]
theorem homeomorphReal_apply (x : SignReflectReal) : homeomorphReal x = x.val := rfl

/-- Inverse evaluation of `SignReflectReal.homeomorphReal` wraps a real number in `SignReflectReal`.
-/
@[simp, grind =]
theorem homeomorphReal_symm_apply (x : ℝ) : homeomorphReal.symm x = ⟨x⟩ := rfl

/-- `MulAction.SignReflectReal` is `[Nontrivial]`. -/
instance instNontrivial : Nontrivial SignReflectReal :=
  ⟨⟨⟨0⟩, ⟨1⟩, fun h ↦ zero_ne_one (congrArg val h)⟩⟩

/-- Sign-reflection action of `Multiplicative (ZMod 2)` on `MulAction.SignReflectReal`. -/
instance instMulAction : MulAction (Multiplicative (ZMod 2)) SignReflectReal where
  smul g x := ⟨zmod2Sign g * x.val⟩
  one_smul x := ext (by
    change zmod2Sign 1 * x.val = x.val
    simp)
  mul_smul g₁ g₂ x := ext (by
    change zmod2Sign (g₁ * g₂) * x.val = zmod2Sign g₁ * (zmod2Sign g₂ * x.val)
    rw [zmod2Sign_mul, mul_assoc])

/-- Scalar action formula on the underlying real coordinate of `SignReflectReal`. -/
@[simp, grind =]
theorem smul_val (g : Multiplicative (ZMod 2)) (x : SignReflectReal) :
    (g • x).val = zmod2Sign g * x.val := rfl

/-- Continuous constant scalar multiplication of `Multiplicative (ZMod 2)` on `SignReflectReal`. -/
instance instContinuousConstSMul :
    ContinuousConstSMul (Multiplicative (ZMod 2)) SignReflectReal where
  continuous_const_smul g :=
    continuous_induced_rng.mpr (by
      change Continuous (fun x : SignReflectReal ↦ zmod2Sign g * x.val)
      exact continuous_const.mul homeomorphReal.continuous)

end SignReflectReal

private def constPUnitDiagram (G : Type) [Group G] : (OrbitCat G)ᵒᵖ ⥤ TopCat.{0} where
  obj _ := TopCat.of PUnit
  map _ := 𝟙 (TopCat.of PUnit)

/-- Non-vacuity witness: on `Multiplicative (ZMod 2)` acting on `SignReflectReal`,
`MulAction.fixedPointFunctor` is a fixed-point diagram model on `[Nontrivial]` carriers. -/
theorem exists_nontrivial_isFixedPointDiagram :
    ∃ (G X : Type) (_ : Group G) (_ : TopologicalSpace X) (_ : MulAction G X)
      (_ : ContinuousConstSMul G X) (D : (OrbitCat G)ᵒᵖ ⥤ TopCat.{0}),
      Nontrivial G ∧ Nontrivial X ∧ IsFixedPointDiagram D X :=
  ⟨Multiplicative (ZMod 2), SignReflectReal, inferInstance, inferInstance, inferInstance,
    inferInstance, fixedPointFunctor (Multiplicative (ZMod 2)) SignReflectReal,
    nontrivial_zmod2, inferInstance, isFixedPointDiagram_fixedPointFunctor SignReflectReal⟩

/-- Non-tautology witness: on `Multiplicative (ZMod 2)` acting on `SignReflectReal`, the
constant one-point diagram is not a fixed-point diagram model for `SignReflectReal`. -/
theorem exists_nontrivial_not_isFixedPointDiagram :
    ∃ (G X : Type) (_ : Group G) (_ : TopologicalSpace X) (_ : MulAction G X)
      (_ : ContinuousConstSMul G X) (D : (OrbitCat G)ᵒᵖ ⥤ TopCat.{0}),
      Nontrivial G ∧ Nontrivial X ∧ ¬ IsFixedPointDiagram D X := by
  refine ⟨Multiplicative (ZMod 2), SignReflectReal, inferInstance, inferInstance, inferInstance,
    inferInstance, constPUnitDiagram (Multiplicative (ZMod 2)),
    nontrivial_zmod2, inferInstance, ?_⟩
  rintro ⟨θ, -⟩
  let e : PUnit ≃ₜ MulAction.fixedPoints (⊥ : Subgroup (Multiplicative (ZMod 2))) SignReflectReal :=
    θ ⟨⊥⟩
  let x₀ : MulAction.fixedPoints (⊥ : Subgroup (Multiplicative (ZMod 2))) SignReflectReal :=
    ⟨⟨0⟩, by simp⟩
  let x₁ : MulAction.fixedPoints (⊥ : Subgroup (Multiplicative (ZMod 2))) SignReflectReal :=
    ⟨⟨1⟩, by simp⟩
  have heq : e.symm x₀ = e.symm x₁ := Subsingleton.elim _ _
  have hx : x₀ = x₁ := e.symm.injective heq
  exact zero_ne_one (congrArg (fun x ↦ x.1.val) hx)

end DiagramWitnesses
end MulAction

/-! ### 4. Bredon Weak Equivalences and Nontrivial Witnesses -/

section BredonWeakEquiv
variable {G X Y Z : Type*} [Group G]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [MulAction G X] [MulAction G Y] [MulAction G Z]

/-- A `G`-equivariant continuous map `f : EquivariantMap G X Y` is a Bredon weak equivalence if for
every subgroup `H ≤ G`, the induced fixed-point map `f.fixedPointMap H : X^H → Y^H` is a weak
homotopy equivalence of topological spaces. -/
def EquivariantMap.IsBredonWeakEquiv (f : EquivariantMap G X Y) : Prop :=
  ∀ H : Subgroup G, (f.fixedPointMap H).IsWeakHomotopyEquivalence

/-- Unfolding characterization of `EquivariantMap.IsBredonWeakEquiv f`. -/
@[grind =]
theorem EquivariantMap.isBredonWeakEquiv_iff (f : EquivariantMap G X Y) :
    f.IsBredonWeakEquiv ↔ ∀ H : Subgroup G, (f.fixedPointMap H).IsWeakHomotopyEquivalence :=
  Iff.rfl

/-- The identity `EquivariantMap` on `X` is a Bredon weak equivalence. -/
protected theorem EquivariantMap.IsBredonWeakEquiv.id :
    (EquivariantMap.id G X).IsBredonWeakEquiv := fun H ↦ by
  rw [EquivariantMap.fixedPointMap_id]
  exact ContinuousMap.IsWeakHomotopyEquivalence.id

/-- Bredon weak equivalences are closed under composition. -/
theorem EquivariantMap.IsBredonWeakEquiv.comp {k : EquivariantMap G Y Z} {f : EquivariantMap G X Y}
    (hk : k.IsBredonWeakEquiv) (hf : f.IsBredonWeakEquiv) :
    (k.comp f).IsBredonWeakEquiv := fun H ↦ by
  rw [EquivariantMap.fixedPointMap_comp]
  exact (hk H).comp (hf H)

/-- Two-out-of-three left cancellation for Bredon weak equivalences: if `k` and `k.comp f` are
Bredon weak equivalences, then so is `f`. -/
theorem EquivariantMap.IsBredonWeakEquiv.of_postcomp {k : EquivariantMap G Y Z}
    {f : EquivariantMap G X Y} (hk : k.IsBredonWeakEquiv) (hkf : (k.comp f).IsBredonWeakEquiv) :
    f.IsBredonWeakEquiv := fun H ↦ by
  have hcomp := hkf H
  rw [EquivariantMap.fixedPointMap_comp] at hcomp
  exact ContinuousMap.IsWeakHomotopyEquivalence.of_postcomp (hk H) hcomp

/-- Two-out-of-three right cancellation for Bredon weak equivalences: if `f` and `k.comp f` are
Bredon weak equivalences, then so is `k`. -/
theorem EquivariantMap.IsBredonWeakEquiv.of_precomp {k : EquivariantMap G Y Z}
    {f : EquivariantMap G X Y} (hf : f.IsBredonWeakEquiv) (hkf : (k.comp f).IsBredonWeakEquiv) :
    k.IsBredonWeakEquiv := fun H ↦ by
  have hcomp := hkf H
  rw [EquivariantMap.fixedPointMap_comp] at hcomp
  exact ContinuousMap.IsWeakHomotopyEquivalence.of_precomp (hf H) hcomp

/-- Bredon weak equivalences are invariant under `EquivariantHomotopic`. -/
theorem EquivariantMap.IsBredonWeakEquiv.of_equivariantHomotopic {f₀ f₁ : EquivariantMap G X Y}
    (hf : f₀.IsBredonWeakEquiv) (h : EquivariantHomotopic f₀ f₁) :
    f₁.IsBredonWeakEquiv := fun H ↦
  (hf H).of_homotopic (h.fixedPointMap_homotopic H)

/-- Every `EquivariantHomotopyEquiv` is a Bredon weak equivalence. -/
theorem EquivariantHomotopyEquiv.isBredonWeakEquiv (e : EquivariantHomotopyEquiv G X Y) :
    e.toFun.IsBredonWeakEquiv := fun H ↦
  (e.fixedPointHomotopyEquiv H).isWeakHomotopyEquivalence

/-- Every `EquivariantHomeomorph` induces a Bredon weak equivalence. -/
theorem EquivariantHomeomorph.isBredonWeakEquiv (e : EquivariantHomeomorph G X Y) :
    e.toEquivariantMap.IsBredonWeakEquiv :=
  (EquivariantHomotopyEquiv.ofEquivariantHomeomorph e).isBredonWeakEquiv

end BredonWeakEquiv

namespace MulAction
section BredonWitnesses

/-- Right multiplication `x ↦ x * u` on the group of units `Mˣ` of a topological monoid with
continuous multiplication, bundled as an `Mˣ`-equivariant homeomorphism under left translation. -/
def mulRightUnitsEquivariantHomeomorph {M : Type*} [Monoid M] [TopologicalSpace M]
    [ContinuousMul M] (u : Mˣ) : EquivariantHomeomorph Mˣ Mˣ Mˣ where
  toHomeomorph :=
    { toFun := fun x ↦ x * u
      invFun := fun x ↦ x * u⁻¹
      left_inv := fun x ↦ mul_inv_cancel_right x u
      right_inv := fun x ↦ inv_mul_cancel_right x u
      continuous_toFun := continuous_mul_const u
      continuous_invFun := continuous_mul_const u⁻¹ }
  map_smul' g x := mul_assoc g x u

/-- Forward evaluation of `mulRightUnitsEquivariantHomeomorph u` is right multiplication by `u`. -/
@[simp, grind =]
theorem mulRightUnitsEquivariantHomeomorph_apply {M : Type*} [Monoid M] [TopologicalSpace M]
    [ContinuousMul M] (u x : Mˣ) :
    mulRightUnitsEquivariantHomeomorph u x = x * u := rfl

/-- Inverse evaluation of `mulRightUnitsEquivariantHomeomorph u` is right multiplication by `u⁻¹`.
-/
@[simp, grind =]
theorem mulRightUnitsEquivariantHomeomorph_symm_apply {M : Type*} [Monoid M] [TopologicalSpace M]
    [ContinuousMul M] (u x : Mˣ) :
    (mulRightUnitsEquivariantHomeomorph u).symm x = x * u⁻¹ := rfl

/-- Right multiplication `x ↦ x * u` on `Mˣ` as a bundled `Mˣ`-equivariant continuous map. -/
def mulRightUnitsEquivariantMap {M : Type*} [Monoid M] [TopologicalSpace M] [ContinuousMul M]
    (u : Mˣ) : EquivariantMap Mˣ Mˣ Mˣ :=
  (mulRightUnitsEquivariantHomeomorph u).toEquivariantMap

/-- Evaluating `mulRightUnitsEquivariantMap u` at `x` returns `x * u`. -/
@[simp, grind =]
theorem mulRightUnitsEquivariantMap_apply {M : Type*} [Monoid M] [TopologicalSpace M]
    [ContinuousMul M] (u x : Mˣ) :
    mulRightUnitsEquivariantMap u x = x * u := rfl

/-- Right multiplication by any unit `u : Mˣ` is a Bredon weak equivalence on `Mˣ`. -/
theorem isBredonWeakEquiv_mulRightUnitsEquivariantMap {M : Type*} [Monoid M] [TopologicalSpace M]
    [ContinuousMul M] (u : Mˣ) :
    (mulRightUnitsEquivariantMap u).IsBredonWeakEquiv :=
  (mulRightUnitsEquivariantHomeomorph u).isBredonWeakEquiv

/-- Right multiplications on `ℝˣ` by a positive unit `u` (`0 < u`) and a negative unit `v`
(`v < 0`) lie in distinct `ℝˣ`-equivariant homotopy classes (in fact, even distinct ordinary
homotopy classes). -/
theorem not_equivariantHomotopic_mulRightUnits_of_pos_of_neg {u v : ℝˣ}
    (hu : 0 < (u : ℝ)) (hv : (v : ℝ) < 0) :
    ¬ EquivariantHomotopic (mulRightUnitsEquivariantMap u) (mulRightUnitsEquivariantMap v) := by
  rintro ⟨F⟩
  let γ : I → ℝ := fun t ↦ (F (t, 1) : ℝ)
  have hγ : Continuous γ :=
    Units.continuous_val.comp (F.continuous.comp (continuous_id.prodMk continuous_const))
  let s : I → Multiplicative (ZMod 2) := fun t ↦ realSignToZMod2 (γ t)
  have hs_cont : Continuous s :=
    continuous_iff_continuousAt.mpr fun t ↦ by
      have hne : γ t ≠ 0 := Units.ne_zero (F (t, 1))
      exact (continuousAt_realSignToZMod2 hne).comp hγ.continuousAt
  have hconst : s 0 = s 1 := hs_cont.isConst_of_preconnectedSpace 0 1
  have hs0 : s 0 = 1 := by
    change realSignToZMod2 (F (0, 1) : ℝ) = 1
    rw [F.apply_zero, mulRightUnitsEquivariantMap_apply, one_mul]
    exact realSignToZMod2_of_pos hu
  have hs1 : s 1 = Multiplicative.ofAdd (1 : ZMod 2) := by
    change realSignToZMod2 (F (1, 1) : ℝ) = Multiplicative.ofAdd (1 : ZMod 2)
    rw [F.apply_one, mulRightUnitsEquivariantMap_apply, one_mul]
    exact realSignToZMod2_of_neg hv
  rw [hs0, hs1] at hconst
  exact absurd hconst (by decide)

/-- Right multiplications by `2` and `-1` on `ℝˣ` are not `ℝˣ`-equivariantly homotopic. -/
theorem not_equivariantHomotopic_mulRightUnits_two_neg_one :
    ¬ EquivariantHomotopic
      (mulRightUnitsEquivariantMap (Units.mk0 (2 : ℝ) two_ne_zero))
      (mulRightUnitsEquivariantMap (Units.mk0 (-1 : ℝ) (neg_ne_zero.mpr one_ne_zero))) :=
  not_equivariantHomotopic_mulRightUnits_of_pos_of_neg zero_lt_two (neg_neg_of_pos zero_lt_one)

/-- Non-vacuity witness: there exist a `[Nontrivial]` group `G`, a `[Nontrivial]` topological
`G`-space `X`, and a Bredon weak equivalence `f : EquivariantMap G X X` (`r_2` on `ℝˣ`) not
equivariantly homotopic to another Bredon weak equivalence (`r_{-1}` on `ℝˣ`). -/
theorem exists_nontrivial_isBredonWeakEquiv :
    ∃ (G X : Type) (_ : Group G) (_ : TopologicalSpace X) (_ : MulAction G X)
      (f g : EquivariantMap G X X),
      Nontrivial G ∧ Nontrivial X ∧ f.IsBredonWeakEquiv ∧ g.IsBredonWeakEquiv ∧
        ¬ EquivariantHomotopic f g := by
  have hnt : Nontrivial ℝˣ :=
    ⟨⟨Units.mk0 (2 : ℝ) two_ne_zero,
      Units.mk0 (-1 : ℝ) (neg_ne_zero.mpr one_ne_zero), by
        intro h
        have hval := congrArg Units.val h
        norm_num at hval⟩⟩
  exact ⟨ℝˣ, ℝˣ, inferInstance, inferInstance, inferInstance,
    mulRightUnitsEquivariantMap (Units.mk0 (2 : ℝ) two_ne_zero),
    mulRightUnitsEquivariantMap (Units.mk0 (-1 : ℝ) (neg_ne_zero.mpr one_ne_zero)),
    hnt, hnt,
    isBredonWeakEquiv_mulRightUnitsEquivariantMap _,
    isBredonWeakEquiv_mulRightUnitsEquivariantMap _,
    not_equivariantHomotopic_mulRightUnits_two_neg_one⟩

@[instance_reducible]
private def trivialZMod2ActionInt : MulAction (Multiplicative (ZMod 2)) ℤ where
  smul _ n := n
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Non-tautology witness: under the trivial action of `Multiplicative (ZMod 2)` on the discrete
space `ℤ`, the constant map `n ↦ 0` is equivariant on `[Nontrivial]` carriers but is not a Bredon
weak equivalence. -/
theorem exists_nontrivial_not_isBredonWeakEquiv :
    ∃ (G X : Type) (_ : Group G) (_ : TopologicalSpace X) (_ : MulAction G X)
      (f : EquivariantMap G X X),
      Nontrivial G ∧ Nontrivial X ∧ ¬ f.IsBredonWeakEquiv := by
  let _ : MulAction (Multiplicative (ZMod 2)) ℤ := trivialZMod2ActionInt
  let c₀ : EquivariantMap (Multiplicative (ZMod 2)) ℤ ℤ :=
    EquivariantMap.constOfFixed (Multiplicative (ZMod 2)) ℤ 0 (fun _ ↦ rfl)
  refine ⟨Multiplicative (ZMod 2), ℤ, inferInstance, inferInstance, trivialZMod2ActionInt, c₀,
    nontrivial_zmod2, inferInstance, fun hbredon ↦ ?_⟩
  let x₀ : MulAction.fixedPoints (⊥ : Subgroup (Multiplicative (ZMod 2))) ℤ := ⟨0, by simp⟩
  let x₁ : MulAction.fixedPoints (⊥ : Subgroup (Multiplicative (ZMod 2))) ℤ := ⟨1, by simp⟩
  have hweq := hbredon ⊥
  have hj : Joined (c₀.fixedPointMap ⊥ x₀) (c₀.fixedPointMap ⊥ x₁) := Joined.refl _
  obtain ⟨γ⟩ := hweq.joined_iff.mp hj
  let p : I → ℤ := fun t ↦ (γ t).1
  have hp : Continuous p := continuous_subtype_val.comp γ.continuous
  have hconst : p 0 = p 1 := hp.isConst_of_preconnectedSpace 0 1
  have hp0 : p 0 = 0 := congrArg Subtype.val γ.source
  have hp1 : p 1 = 1 := congrArg Subtype.val γ.target
  rw [hp0, hp1] at hconst
  exact zero_ne_one hconst

end BredonWitnesses
end MulAction
