module

public import PaperLib.Algebra.KTheory.Determinant.Splitting
public import PaperLib.Algebra.KTheory.WhiteheadGroup.Basic
public import PaperLib.Algebra.KTheory.WhiteheadGroup.TruncatedAugmentation
public import Mathlib.Data.ZMod.Basic

/-!
# Canonical Splitting of `K₁(ℤ[G])`, Vanishing of `Wh({1})`, and Inner Invariance

Using the stabilized determinant over the truncated augmentation quotient
`Q_{Gᵃᵇ} = ℤ[Gᵃᵇ] / I(Gᵃᵇ)²` and its unit-group isomorphism `(Q_{Gᵃᵇ})ˣ ≃* ℤˣ × Gᵃᵇ`, this module
constructs a natural retraction `Ψ_G : K₁(ℤ[G]) →* ℤˣ × Gᵃᵇ` of the trivial-unit homomorphism
`Φ_G = TauCeti.trivialUnitsHom G`. Consequently `Φ_G` is split injective and `K₁(ℤ[G])` decomposes
canonically and naturally as `(ℤˣ × Gᵃᵇ) × Wh(G)`.

As applications, `Wh(G)` vanishes whenever `G` is trivial (`[Subsingleton G]`), inner
automorphisms `MulAut.conj γ` of `G` induce the identity on both `K₁(ℤ[G])` and `Wh(G)`, and the
cyclic group of order `5` witnesses nontriviality of `Wh(G)`.

## Main declarations

* `TauCeti.truncAbelianizationHom`: the canonical ring homomorphism `ℤ[G] →+* ℤ[Gᵃᵇ] / I(Gᵃᵇ)²`.
* `TauCeti.k1GroupRingRetraction`: the natural retraction `Ψ_G : K₁(ℤ[G]) →* ℤˣ × Gᵃᵇ` of
  `trivialUnitsHom G`.
* `TauCeti.trivialUnitsHom_injective`: injectivity of `trivialUnitsHom G` for every group `G`.
* `TauCeti.WhiteheadGroup.sectionHom`, `TauCeti.AlgebraicK1.groupRingSplittingEquiv`,
  `TauCeti.WhiteheadGroup.kerRetractionEquiv`: canonical section `σ_Wh : Wh(G) →* K₁(ℤ[G])`,
  canonical natural splitting `K₁(ℤ[G]) ≃* (ℤˣ × Gᵃᵇ) × Wh(G)`, and kernel identification
  `ker(Ψ_G) ≃* Wh(G)`.
* `TauCeti.instSubsingletonWhiteheadGroup`, `TauCeti.AlgebraicK1.map_mapDomainRingHom_conj`,
  `TauCeti.WhiteheadGroup.map_conj`: vanishing of `Wh({1})` and triviality of inner automorphisms
  on `K₁(ℤ[G])` and `Wh(G)`.
* `TauCeti.WhiteheadGroup.nontrivial_zmod_five`: nontriviality witness for
  `Wh(Multiplicative (ZMod 5))` via the Higman--Bass unit `-1 + g + g⁻¹` modulo `31`.
-/

public section

noncomputable section

universe u v

namespace TauCeti

open scoped TruncatedAugQuotient

/-! ## Canonical splitting of `K₁(ℤ[G])` -/

section GroupRingSplitting

/-- Canonical ring homomorphism `ρ_G : ℤ[G] →+* ℤ[Gᵃᵇ] / I(Gᵃᵇ)²` induced by `G → Gᵃᵇ`. -/
def truncAbelianizationHom (G : Type u) [Group G] :
    MonoidAlgebra ℤ G →+* TruncatedAugQuotient (Group.Abelianization G) :=
  (Ideal.Quotient.mk (augIdealInt (Group.Abelianization G) ^ 2)).comp
    (MonoidAlgebra.mapDomainRingHom ℤ Group.Abelianization.of)

/-- `truncAbelianizationHom G` composes `mapDomainRingHom ℤ Abelianization.of` with the quotient
projection to `TruncatedAugQuotient (Abelianization G)`. -/
theorem truncAbelianizationHom_def (G : Type u) [Group G] :
    truncAbelianizationHom G =
      (Ideal.Quotient.mk (augIdealInt (Group.Abelianization G) ^ 2)).comp
        (MonoidAlgebra.mapDomainRingHom ℤ Group.Abelianization.of) := by
  rfl

/-- `truncAbelianizationHom G` sends `single g m` to the class of
`single (Abelianization.of g) m`. -/
@[simp, grind =]
theorem truncAbelianizationHom_single (G : Type u) [Group G] (g : G) (m : ℤ) :
    truncAbelianizationHom G (MonoidAlgebra.single g m) =
      Ideal.Quotient.mk (augIdealInt (Group.Abelianization G) ^ 2)
        (MonoidAlgebra.single (Group.Abelianization.of g) m) := by
  simp [truncAbelianizationHom_def]

/-- Naturality of `truncAbelianizationHom` along a group homomorphism `f : G →* H`. -/
theorem truncAbelianizationHom_comp_mapDomainRingHom {G : Type u} {H : Type v}
    [Group G] [Group H] (f : G →* H) :
    (truncAbelianizationHom H).comp (MonoidAlgebra.mapDomainRingHom ℤ f) =
      (truncatedAugQuotientMap (Group.Abelianization.map f)).comp (truncAbelianizationHom G) := by
  apply MonoidAlgebra.ringHom_ext
  · intro m
    change truncAbelianizationHom H
        (MonoidAlgebra.mapDomainRingHom ℤ f (MonoidAlgebra.single 1 m)) =
      truncatedAugQuotientMap (Group.Abelianization.map f)
        (truncAbelianizationHom G (MonoidAlgebra.single 1 m))
    simp
  · intro g
    change truncAbelianizationHom H
        (MonoidAlgebra.mapDomainRingHom ℤ f (MonoidAlgebra.single g 1)) =
      truncatedAugQuotientMap (Group.Abelianization.map f)
        (truncAbelianizationHom G (MonoidAlgebra.single g 1))
    simp

/-- Pointwise naturality of `truncAbelianizationHom` on `MonoidAlgebra.mapDomainRingHom ℤ f`. -/
theorem truncAbelianizationHom_mapDomainRingHom {G : Type u} {H : Type v}
    [Group G] [Group H] (f : G →* H) (z : MonoidAlgebra ℤ G) :
    truncAbelianizationHom H (MonoidAlgebra.mapDomainRingHom ℤ f z) =
      truncatedAugQuotientMap (Group.Abelianization.map f) (truncAbelianizationHom G z) :=
  RingHom.congr_fun (truncAbelianizationHom_comp_mapDomainRingHom f) z

/-- Pointwise naturality of `truncAbelianizationHom` on `MonoidAlgebra.mapDomain f`. -/
@[simp]
theorem truncAbelianizationHom_mapDomain {G : Type u} {H : Type v}
    [Group G] [Group H] (f : G →* H) (z : MonoidAlgebra ℤ G) :
    truncAbelianizationHom H (MonoidAlgebra.mapDomain f z) =
      truncatedAugQuotientMap (Group.Abelianization.map f) (truncAbelianizationHom G z) :=
  truncAbelianizationHom_mapDomainRingHom f z

/-- Canonical retraction homomorphism `Ψ_G : K₁(ℤ[G]) →* ℤˣ × Gᵃᵇ` defined as
`Θ_{Gᵃᵇ} ∘ det_{Q_{Gᵃᵇ}} ∘ (ρ_G)_*`. -/
def k1GroupRingRetraction (G : Type u) [Group G] :
    AlgebraicK1 (MonoidAlgebra ℤ G) →* ℤˣ × Group.Abelianization G :=
  (truncatedAugUnitsEquiv (Group.Abelianization G)).toMonoidHom.comp
    ((PaperLib.Algebra.KTheory.AlgebraicK1.det
        (TruncatedAugQuotient (Group.Abelianization G))).comp
      (AlgebraicK1.map (truncAbelianizationHom G)))

/-- Unfolded composition defining `k1GroupRingRetraction G`. -/
theorem k1GroupRingRetraction_def (G : Type u) [Group G] :
    k1GroupRingRetraction G =
      (truncatedAugUnitsEquiv (Group.Abelianization G)).toMonoidHom.comp
        ((PaperLib.Algebra.KTheory.AlgebraicK1.det
            (TruncatedAugQuotient (Group.Abelianization G))).comp
          (AlgebraicK1.map (truncAbelianizationHom G))) := by
  rfl

/-- Pointwise formula for `k1GroupRingRetraction G`. -/
theorem k1GroupRingRetraction_apply (G : Type u) [Group G]
    (x : AlgebraicK1 (MonoidAlgebra ℤ G)) :
    k1GroupRingRetraction G x =
      truncatedAugUnitsEquiv (Group.Abelianization G)
        (PaperLib.Algebra.KTheory.AlgebraicK1.det
            (TruncatedAugQuotient (Group.Abelianization G))
          (AlgebraicK1.map (truncAbelianizationHom G) x)) := by
  rfl

/-- The `ℤˣ`-component of `k1GroupRingRetraction G` equals `det_ℤ ∘ (ε_G)_*`. -/
theorem fst_comp_k1GroupRingRetraction (G : Type u) [Group G] :
    (MonoidHom.fst ℤˣ (Group.Abelianization G)).comp (k1GroupRingRetraction G) =
      (PaperLib.Algebra.KTheory.AlgebraicK1.det ℤ).comp
        (AlgebraicK1.map (MonoidAlgebra.augmentation ℤ G)) := by
  let εbar : TruncatedAugQuotient (Group.Abelianization G) →+* ℤ :=
    (TrivSqZeroExt.fstHom ℤ ℤ (Additive (Group.Abelianization G))).toRingHom.comp
      (truncatedAugQuotientRingEquiv (Group.Abelianization G)).toRingHom
  have hεbar : εbar.comp (truncAbelianizationHom G) = MonoidAlgebra.augmentation ℤ G := by
    apply MonoidAlgebra.ringHom_ext
    · intro m
      change (truncatedAugQuotientRingEquiv (Group.Abelianization G)
          (truncAbelianizationHom G (MonoidAlgebra.single 1 m))).fst =
        MonoidAlgebra.augmentation ℤ G (MonoidAlgebra.single 1 m)
      simp
    · intro g
      change (truncatedAugQuotientRingEquiv (Group.Abelianization G)
          (truncAbelianizationHom G (MonoidAlgebra.single g 1))).fst =
        MonoidAlgebra.augmentation ℤ G (MonoidAlgebra.single g 1)
      simp
  have hfst (u : (TruncatedAugQuotient (Group.Abelianization G))ˣ) :
      (truncatedAugUnitsEquiv (Group.Abelianization G) u).1 = Units.map εbar.toMonoidHom u :=
    Units.ext (coe_fst_truncatedAugUnitsEquiv (Group.Abelianization G) u)
  refine MonoidHom.ext fun x ↦ ?_
  rw [MonoidHom.comp_apply, MonoidHom.coe_fst, k1GroupRingRetraction_apply, hfst,
    ← PaperLib.Algebra.KTheory.AlgebraicK1.det_map, AlgebraicK1.map_map, hεbar,
    MonoidHom.comp_apply]

/-- Pointwise `ℤˣ`-component of `k1GroupRingRetraction G`. -/
@[simp]
theorem fst_k1GroupRingRetraction_apply (G : Type u) [Group G]
    (x : AlgebraicK1 (MonoidAlgebra ℤ G)) :
    (k1GroupRingRetraction G x).1 =
      PaperLib.Algebra.KTheory.AlgebraicK1.det ℤ
        (AlgebraicK1.map (MonoidAlgebra.augmentation ℤ G) x) :=
  DFunLike.congr_fun (fst_comp_k1GroupRingRetraction G) x

/-- `k1GroupRingRetraction G` is a left inverse to `trivialUnitsHom G`. -/
theorem k1GroupRingRetraction_comp_trivialUnitsHom (G : Type u) [Group G] :
    (k1GroupRingRetraction G).comp (trivialUnitsHom G) =
      MonoidHom.id (ℤˣ × Group.Abelianization G) := by
  refine MonoidHom.ext fun ⟨ε, x⟩ ↦ ?_
  induction x using QuotientGroup.induction_on with
  | H g =>
    change k1GroupRingRetraction G (trivialUnitsHom G (ε, Group.Abelianization.of g)) =
      (ε, Group.Abelianization.of g)
    have hu :
        Units.map (truncAbelianizationHom G).toMonoidHom
            (MonoidAlgebra.unitsSingle (ε, toUnits g)) =
          Units.map (↑(Ideal.Quotient.mk (augIdealInt (Group.Abelianization G) ^ 2)))
            (MonoidAlgebra.unitsSingle (ε, toUnits (Group.Abelianization.of g))) := by
      ext
      simp [truncAbelianizationHom_def]
    rw [trivialUnitsHom_apply_of, k1GroupRingRetraction_apply, AlgebraicK1.map_ofUnits,
      ← RingHom.toMonoidHom_eq_coe, PaperLib.Algebra.KTheory.AlgebraicK1.det_ofUnits, hu,
      truncatedAugUnitsEquiv_unitsSingle]

/-- Evaluating `k1GroupRingRetraction G` on `trivialUnitsHom G p` recovers `p`. -/
@[simp, grind =]
theorem k1GroupRingRetraction_trivialUnitsHom (G : Type u) [Group G]
    (p : ℤˣ × Group.Abelianization G) :
    k1GroupRingRetraction G (trivialUnitsHom G p) = p :=
  DFunLike.congr_fun (k1GroupRingRetraction_comp_trivialUnitsHom G) p

/-- On a monomial unit `ε g` (`ε ∈ ℤˣ`, `g ∈ G`), `k1GroupRingRetraction G` evaluates to
`(ε, Abelianization.of g)`. -/
@[simp, grind =]
theorem k1GroupRingRetraction_ofUnits_unitsSingle (G : Type u) [Group G] (ε : ℤˣ) (g : G) :
    k1GroupRingRetraction G
        (AlgebraicK1.ofUnits (MonoidAlgebra ℤ G) (MonoidAlgebra.unitsSingle (ε, toUnits g))) =
      (ε, Group.Abelianization.of g) := by
  rw [← trivialUnitsHom_apply_of, k1GroupRingRetraction_trivialUnitsHom]

/-- The trivial-unit homomorphism `Φ_G : ℤˣ × Gᵃᵇ →* K₁(ℤ[G])` is injective for every group `G`. -/
theorem trivialUnitsHom_injective (G : Type u) [Group G] :
    Function.Injective (trivialUnitsHom G) :=
  Function.LeftInverse.injective (k1GroupRingRetraction_trivialUnitsHom G)

/-- The retraction `k1GroupRingRetraction G` is surjective for every group `G`. -/
theorem k1GroupRingRetraction_surjective (G : Type u) [Group G] :
    Function.Surjective (k1GroupRingRetraction G) :=
  Function.RightInverse.surjective (k1GroupRingRetraction_trivialUnitsHom G)

/-- Naturality of `k1GroupRingRetraction` along a group homomorphism `f : G →* H`. -/
theorem k1GroupRingRetraction_map {G : Type u} {H : Type v} [Group G] [Group H] (f : G →* H)
    (x : AlgebraicK1 (MonoidAlgebra ℤ G)) :
    k1GroupRingRetraction H (AlgebraicK1.map (MonoidAlgebra.mapDomainRingHom ℤ f) x) =
      ((k1GroupRingRetraction G x).1,
        Group.Abelianization.map f (k1GroupRingRetraction G x).2) := by
  rw [k1GroupRingRetraction_apply, AlgebraicK1.map_map,
    truncAbelianizationHom_comp_mapDomainRingHom, ← AlgebraicK1.map_map,
    PaperLib.Algebra.KTheory.AlgebraicK1.det_map, RingHom.toMonoidHom_eq_coe,
    truncatedAugUnitsEquiv_map, ← k1GroupRingRetraction_apply]

/-- Bundled naturality of `k1GroupRingRetraction` along `f : G →* H`. -/
theorem k1GroupRingRetraction_comp_map {G : Type u} {H : Type v} [Group G] [Group H]
    (f : G →* H) :
    (k1GroupRingRetraction H).comp (AlgebraicK1.map (MonoidAlgebra.mapDomainRingHom ℤ f)) =
      ((MonoidHom.id ℤˣ).prodMap (Group.Abelianization.map f)).comp (k1GroupRingRetraction G) :=
  MonoidHom.ext (k1GroupRingRetraction_map f)

/-- Canonical splitting homomorphism `σ_Wh : Wh(G) →* K₁(ℤ[G])` sending `π_Wh(x)` to
`x · Φ_G(Ψ_G(x))⁻¹`. -/
def WhiteheadGroup.sectionHom (G : Type u) [Group G] :
    WhiteheadGroup G →* AlgebraicK1 (MonoidAlgebra ℤ G) :=
  WhiteheadGroup.lift
    { toFun := fun x ↦ x * (trivialUnitsHom G (k1GroupRingRetraction G x))⁻¹
      map_one' := by simp
      map_mul' := fun x y ↦ by
        rw [map_mul, map_mul, _root_.mul_inv_rev,
          mul_comm (trivialUnitsHom G (k1GroupRingRetraction G y))⁻¹, mul_mul_mul_comm] }
    fun ε g ↦ by
      dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
      rw [← trivialUnitsHom_apply_of, k1GroupRingRetraction_trivialUnitsHom, mul_inv_cancel]

/-- Formula for `WhiteheadGroup.sectionHom G` on `WhiteheadGroup.mk G x`. -/
@[simp, grind =]
theorem WhiteheadGroup.sectionHom_mk (G : Type u) [Group G]
    (x : AlgebraicK1 (MonoidAlgebra ℤ G)) :
    WhiteheadGroup.sectionHom G (WhiteheadGroup.mk G x) =
      x * (trivialUnitsHom G (k1GroupRingRetraction G x))⁻¹ :=
  WhiteheadGroup.lift_mk _ _ x

/-- `WhiteheadGroup.mk G` is a left inverse to `WhiteheadGroup.sectionHom G`. -/
@[simp, grind =]
theorem WhiteheadGroup.mk_sectionHom (G : Type u) [Group G] (w : WhiteheadGroup G) :
    WhiteheadGroup.mk G (WhiteheadGroup.sectionHom G w) = w := by
  obtain ⟨x, rfl⟩ := WhiteheadGroup.mk_surjective G w
  rw [WhiteheadGroup.sectionHom_mk, map_mul, map_inv, WhiteheadGroup.mk_trivialUnitsHom, inv_one,
    mul_one]

/-- `WhiteheadGroup.mk G` composed with `WhiteheadGroup.sectionHom G` is the identity. -/
theorem WhiteheadGroup.mk_comp_sectionHom (G : Type u) [Group G] :
    (WhiteheadGroup.mk G).comp (WhiteheadGroup.sectionHom G) =
      MonoidHom.id (WhiteheadGroup G) :=
  MonoidHom.ext (WhiteheadGroup.mk_sectionHom G)

/-- The splitting homomorphism `WhiteheadGroup.sectionHom G` is injective. -/
theorem WhiteheadGroup.sectionHom_injective (G : Type u) [Group G] :
    Function.Injective (WhiteheadGroup.sectionHom G) :=
  Function.LeftInverse.injective (WhiteheadGroup.mk_sectionHom G)

/-- `k1GroupRingRetraction G` vanishes on the image of `WhiteheadGroup.sectionHom G`. -/
@[simp, grind =]
theorem k1GroupRingRetraction_sectionHom (G : Type u) [Group G] (w : WhiteheadGroup G) :
    k1GroupRingRetraction G (WhiteheadGroup.sectionHom G w) = 1 := by
  obtain ⟨x, rfl⟩ := WhiteheadGroup.mk_surjective G w
  rw [WhiteheadGroup.sectionHom_mk, map_mul, map_inv, k1GroupRingRetraction_trivialUnitsHom,
    mul_inv_cancel]

/-- Bundled vanishing of `k1GroupRingRetraction G` on `WhiteheadGroup.sectionHom G`. -/
theorem k1GroupRingRetraction_comp_sectionHom (G : Type u) [Group G] :
    (k1GroupRingRetraction G).comp (WhiteheadGroup.sectionHom G) = 1 :=
  MonoidHom.ext (k1GroupRingRetraction_sectionHom G)

/-- Naturality of `WhiteheadGroup.sectionHom` along `f : G →* H`. -/
theorem WhiteheadGroup.map_sectionHom {G : Type u} {H : Type v} [Group G] [Group H] (f : G →* H)
    (w : WhiteheadGroup G) :
    AlgebraicK1.map (MonoidAlgebra.mapDomainRingHom ℤ f) (WhiteheadGroup.sectionHom G w) =
      WhiteheadGroup.sectionHom H (WhiteheadGroup.map f w) := by
  obtain ⟨x, rfl⟩ := WhiteheadGroup.mk_surjective G w
  rw [WhiteheadGroup.map_mk, WhiteheadGroup.sectionHom_mk, WhiteheadGroup.sectionHom_mk, map_mul,
    map_inv, map_trivialUnitsHom, k1GroupRingRetraction_map]

/-- Bundled naturality of `WhiteheadGroup.sectionHom` along `f : G →* H`. -/
theorem WhiteheadGroup.map_comp_sectionHom {G : Type u} {H : Type v} [Group G] [Group H]
    (f : G →* H) :
    (AlgebraicK1.map (MonoidAlgebra.mapDomainRingHom ℤ f)).comp
        (WhiteheadGroup.sectionHom G) =
      (WhiteheadGroup.sectionHom H).comp (WhiteheadGroup.map f) :=
  MonoidHom.ext (WhiteheadGroup.map_sectionHom f)

/-- **Canonical splitting of `K₁(ℤ[G])`**: `(Ψ_G, π_Wh)` defines a canonical group isomorphism
`K₁(ℤ[G]) ≃* (ℤˣ × Gᵃᵇ) × Wh(G)` with inverse `(p, w) ↦ Φ_G(p) · σ_Wh(w)`. -/
def AlgebraicK1.groupRingSplittingEquiv (G : Type u) [Group G] :
    AlgebraicK1 (MonoidAlgebra ℤ G) ≃* (ℤˣ × Group.Abelianization G) × WhiteheadGroup G where
  toFun x := (k1GroupRingRetraction G x, WhiteheadGroup.mk G x)
  invFun q := trivialUnitsHom G q.1 * WhiteheadGroup.sectionHom G q.2
  left_inv x := by
    dsimp only
    rw [WhiteheadGroup.sectionHom_mk, mul_comm (trivialUnitsHom G _), inv_mul_cancel_right]
  right_inv q := by
    rcases q with ⟨p, w⟩
    dsimp only
    rw [map_mul, k1GroupRingRetraction_trivialUnitsHom, k1GroupRingRetraction_sectionHom, mul_one,
      map_mul, WhiteheadGroup.mk_trivialUnitsHom, WhiteheadGroup.mk_sectionHom, one_mul]
  map_mul' x y :=
    Prod.ext (map_mul (k1GroupRingRetraction G) x y) (map_mul (WhiteheadGroup.mk G) x y)

/-- Forward formula for `AlgebraicK1.groupRingSplittingEquiv G`. -/
@[simp, grind =]
theorem AlgebraicK1.groupRingSplittingEquiv_apply (G : Type u) [Group G]
    (x : AlgebraicK1 (MonoidAlgebra ℤ G)) :
    AlgebraicK1.groupRingSplittingEquiv G x =
      (k1GroupRingRetraction G x, WhiteheadGroup.mk G x) := by
  rfl

/-- Inverse formula for `AlgebraicK1.groupRingSplittingEquiv G`. -/
@[simp, grind =]
theorem AlgebraicK1.groupRingSplittingEquiv_symm_apply (G : Type u) [Group G]
    (q : (ℤˣ × Group.Abelianization G) × WhiteheadGroup G) :
    (AlgebraicK1.groupRingSplittingEquiv G).symm q =
      trivialUnitsHom G q.1 * WhiteheadGroup.sectionHom G q.2 := by
  rfl

/-- Naturality of `AlgebraicK1.groupRingSplittingEquiv` along a group homomorphism `f : G →* H`. -/
theorem AlgebraicK1.groupRingSplittingEquiv_map {G : Type u} {H : Type v} [Group G] [Group H]
    (f : G →* H) (x : AlgebraicK1 (MonoidAlgebra ℤ G)) :
    AlgebraicK1.groupRingSplittingEquiv H
        (AlgebraicK1.map (MonoidAlgebra.mapDomainRingHom ℤ f) x) =
      (((MonoidHom.id ℤˣ).prodMap (Group.Abelianization.map f)).prodMap (WhiteheadGroup.map f))
        (AlgebraicK1.groupRingSplittingEquiv G x) := by
  rw [AlgebraicK1.groupRingSplittingEquiv_apply, AlgebraicK1.groupRingSplittingEquiv_apply,
    k1GroupRingRetraction_map, ← WhiteheadGroup.map_mk]
  rfl

/-- Naturality of `(AlgebraicK1.groupRingSplittingEquiv G).symm` along a group homomorphism
`f : G →* H`. -/
theorem AlgebraicK1.map_groupRingSplittingEquiv_symm {G : Type u} {H : Type v}
    [Group G] [Group H] (f : G →* H)
    (q : (ℤˣ × Group.Abelianization G) × WhiteheadGroup G) :
    AlgebraicK1.map (MonoidAlgebra.mapDomainRingHom ℤ f)
        ((AlgebraicK1.groupRingSplittingEquiv G).symm q) =
      (AlgebraicK1.groupRingSplittingEquiv H).symm
        ((((MonoidHom.id ℤˣ).prodMap (Group.Abelianization.map f)).prodMap (WhiteheadGroup.map f))
          q) := by
  rw [AlgebraicK1.groupRingSplittingEquiv_symm_apply,
    AlgebraicK1.groupRingSplittingEquiv_symm_apply, map_mul, map_trivialUnitsHom,
    WhiteheadGroup.map_sectionHom]
  rfl

/-- Canonical group isomorphism `(k1GroupRingRetraction G).ker ≃* WhiteheadGroup G` induced by the
quotient projection `WhiteheadGroup.mk G` and section `WhiteheadGroup.sectionHom G`. -/
def WhiteheadGroup.kerRetractionEquiv (G : Type u) [Group G] :
    (k1GroupRingRetraction G).ker ≃* WhiteheadGroup G where
  toFun k := WhiteheadGroup.mk G k.1
  invFun w :=
    ⟨WhiteheadGroup.sectionHom G w, MonoidHom.mem_ker.mpr (k1GroupRingRetraction_sectionHom G w)⟩
  left_inv k := by
    rcases k with ⟨x, hx⟩
    apply Subtype.ext
    dsimp only
    rw [WhiteheadGroup.sectionHom_mk, MonoidHom.mem_ker.mp hx, map_one, inv_one, mul_one]
  right_inv w := WhiteheadGroup.mk_sectionHom G w
  map_mul' a b := map_mul (WhiteheadGroup.mk G) a.1 b.1

/-- Forward formula for `WhiteheadGroup.kerRetractionEquiv G`. -/
@[simp, grind =]
theorem WhiteheadGroup.kerRetractionEquiv_apply (G : Type u) [Group G]
    (k : (k1GroupRingRetraction G).ker) :
    WhiteheadGroup.kerRetractionEquiv G k = WhiteheadGroup.mk G k.1 := by
  rfl

/-- Inverse formula for `WhiteheadGroup.kerRetractionEquiv G`. -/
@[simp, grind =]
theorem WhiteheadGroup.coe_kerRetractionEquiv_symm_apply (G : Type u) [Group G]
    (w : WhiteheadGroup G) :
    ((WhiteheadGroup.kerRetractionEquiv G).symm w : AlgebraicK1 (MonoidAlgebra ℤ G)) =
      WhiteheadGroup.sectionHom G w := by
  rfl

end GroupRingSplitting

/-! ## Vanishing of `Wh({1})` and inner automorphism invariance -/

section TrivialAndInner

/-- For any trivial group `G` (`[Subsingleton G]`), the Whitehead group `Wh(G)` vanishes. -/
instance instSubsingletonWhiteheadGroup (G : Type u) [Group G] [Subsingleton G] :
    Subsingleton (WhiteheadGroup G) := by
  have hret_inv :
      (Int.castRingHom (MonoidAlgebra ℤ G)).comp (MonoidAlgebra.augmentation ℤ G) =
        RingHom.id (MonoidAlgebra ℤ G) := by
    apply MonoidAlgebra.ringHom_ext
    · intro m
      rw [RingHom.comp_apply, MonoidAlgebra.augmentation_single, RingHom.id_apply]
      change (m : MonoidAlgebra ℤ G) = MonoidAlgebra.single 1 m
      induction m using Int.induction_on with
      | zero => simp
      | succ k hk => rw [Int.cast_add, Int.cast_one, hk, MonoidAlgebra.one_def,
          MonoidAlgebra.single_add]
      | pred k hk => rw [Int.cast_sub, Int.cast_one, hk, MonoidAlgebra.one_def,
          ← MonoidAlgebra.single_sub]
    · intro g
      rw [Subsingleton.elim g 1]
      change Int.castRingHom (MonoidAlgebra ℤ G)
          (MonoidAlgebra.augmentation ℤ G (MonoidAlgebra.single 1 1)) =
        MonoidAlgebra.single 1 1
      simp [← MonoidAlgebra.one_def]
  have hker_sub : Subsingleton (k1GroupRingRetraction G).ker := by
    refine subsingleton_of_forall_eq 1 fun ⟨x, hx⟩ ↦ Subtype.ext ?_
    have hfst : (k1GroupRingRetraction G x).1 = 1 :=
      congrArg Prod.fst (MonoidHom.mem_ker.mp hx)
    rw [fst_k1GroupRingRetraction_apply, ← AlgebraicK1.detEquivInt_apply] at hfst
    have hmap : AlgebraicK1.map (MonoidAlgebra.augmentation ℤ G) x = 1 :=
      AlgebraicK1.detEquivInt.injective (hfst.trans (map_one AlgebraicK1.detEquivInt).symm)
    have hx1 := congrArg (AlgebraicK1.map (Int.castRingHom (MonoidAlgebra ℤ G))) hmap
    rwa [AlgebraicK1.map_map, hret_inv, AlgebraicK1.map_id, MonoidHom.id_apply, map_one] at hx1
  exact (WhiteheadGroup.kerRetractionEquiv G).symm.toEquiv.subsingleton

/-- Conjugation `MulAut.conj γ` on a group `G` induces the identity automorphism on
`K₁(ℤ[G])`. -/
theorem AlgebraicK1.map_mapDomainRingHom_conj (G : Type u) [Group G] (γ : G) :
    AlgebraicK1.map (MonoidAlgebra.mapDomainRingHom ℤ (MulAut.conj γ).toMonoidHom) =
      MonoidHom.id (AlgebraicK1 (MonoidAlgebra ℤ G)) := by
  let u : (MonoidAlgebra ℤ G)ˣ := MonoidAlgebra.unitsSingle (1, toUnits γ)
  refine AlgebraicK1.map_eq_id_of_conj _ u fun r ↦ ?_
  have huinv : (↑u⁻¹ : MonoidAlgebra ℤ G) = MonoidAlgebra.single γ⁻¹ 1 := by
    have hp : ((1 : ℤˣ), toUnits γ)⁻¹ = (1, toUnits γ⁻¹) := by ext <;> simp
    have hinv : u⁻¹ = MonoidAlgebra.unitsSingle (1, toUnits γ⁻¹) := by
      rw [← map_inv, hp]
    rw [hinv]
    simp
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, mul_add, add_mul]
  | single g m =>
    have hdom :
        MonoidAlgebra.mapDomainRingHom ℤ (MulAut.conj γ).toMonoidHom (MonoidAlgebra.single g m) =
          MonoidAlgebra.single (γ * g * γ⁻¹) m := by
      simp [MulAut.conj_apply]
    rw [hdom, huinv]
    simp [u, MonoidAlgebra.single_mul_single]

/-- Conjugation `MulAut.conj γ` on a group `G` induces the identity automorphism on
`WhiteheadGroup G`. -/
theorem WhiteheadGroup.map_conj (G : Type u) [Group G] (γ : G) :
    WhiteheadGroup.map (MulAut.conj γ).toMonoidHom = MonoidHom.id (WhiteheadGroup G) := by
  refine WhiteheadGroup.hom_ext (MonoidHom.ext fun x ↦ ?_)
  rw [MonoidHom.comp_apply, WhiteheadGroup.map_mk,
    DFunLike.congr_fun (AlgebraicK1.map_mapDomainRingHom_conj G γ) x, MonoidHom.id_apply,
    MonoidHom.comp_apply, MonoidHom.id_apply]

/-- Nontriviality witness for Whitehead groups: `Wh(Multiplicative (ZMod 5))` is nontrivial,
witnessed by the Higman--Bass unit `-1 + g + g⁻¹ ∈ (ℤ[C₅])ˣ` detected via the character
`g ↦ 2 ∈ (ZMod 31)ˣ` and the `10`-th power map killing all trivial units `±gᵏ`. -/
theorem WhiteheadGroup.nontrivial_zmod_five :
    Nontrivial (WhiteheadGroup (Multiplicative (ZMod 5))) := by
  let G := Multiplicative (ZMod 5)
  have hmul : ∀ x y : ZMod 5,
      (2 : ZMod 31) ^ (x + y).val = (2 : ZMod 31) ^ x.val * (2 : ZMod 31) ^ y.val := by
    decide
  let χ : G →* ZMod 31 :=
    { toFun := fun g ↦ (2 : ZMod 31) ^ (Multiplicative.toAdd g).val
      map_one' := rfl
      map_mul' := fun a b ↦ hmul (Multiplicative.toAdd a) (Multiplicative.toAdd b) }
  let φ : MonoidAlgebra ℤ G →+* ZMod 31 :=
    MonoidAlgebra.liftNCRingHom (Int.castRingHom (ZMod 31)) χ fun _ _ ↦ Commute.all _ _
  let Ψ : AlgebraicK1 (MonoidAlgebra ℤ G) →* (ZMod 31)ˣ :=
    (powMonoidHom 10).comp
      ((PaperLib.Algebra.KTheory.AlgebraicK1.det (ZMod 31)).comp (AlgebraicK1.map φ))
  have hΨ : ∀ (ε : ℤˣ) (h : G),
      Ψ (AlgebraicK1.ofUnits (MonoidAlgebra ℤ G)
        (MonoidAlgebra.unitsSingle (ε, toUnits h))) = 1 := fun ε h ↦ by
    apply Units.ext
    simp only [Ψ, MonoidHom.comp_apply, AlgebraicK1.map_ofUnits,
      PaperLib.Algebra.KTheory.AlgebraicK1.det_ofUnits, powMonoidHom_apply,
      Units.val_pow_eq_pow_val, Units.coe_map, MonoidAlgebra.coe_unitsSingle, Units.val_one]
    change (φ (MonoidAlgebra.single h (ε : ℤ))) ^ 10 = 1
    rw [MonoidAlgebra.liftNCRingHom_single]
    change (((ε : ℤ) : ZMod 31) * (2 : ZMod 31) ^ (Multiplicative.toAdd h).val) ^ 10 = 1
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simpa using (show ∀ x : ZMod 5, ((2 : ZMod 31) ^ x.val) ^ 10 = 1 by decide)
        (Multiplicative.toAdd h)
    · simpa using (show ∀ x : ZMod 5, (-((2 : ZMod 31) ^ x.val)) ^ 10 = 1 by decide)
        (Multiplicative.toAdd h)
  let uVal : MonoidAlgebra ℤ G :=
    -1 + MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 5)) 1 +
      MonoidAlgebra.single (Multiplicative.ofAdd (4 : ZMod 5)) 1
  let uInv : MonoidAlgebra ℤ G :=
    -1 + MonoidAlgebra.single (Multiplicative.ofAdd (2 : ZMod 5)) 1 +
      MonoidAlgebra.single (Multiplicative.ofAdd (3 : ZMod 5)) 1
  have huv : uVal * uInv = 1 := by
    have hs (a b : ZMod 5) : MonoidAlgebra.single (Multiplicative.ofAdd a) (1 : ℤ) *
        MonoidAlgebra.single (Multiplicative.ofAdd b) (1 : ℤ) =
        MonoidAlgebra.single (Multiplicative.ofAdd (a + b)) (1 : ℤ) := by
      rw [MonoidAlgebra.single_mul_single, ← ofAdd_add, mul_one]
    simp only [uVal, uInv, add_mul, mul_add, neg_mul, mul_neg, one_mul, mul_one, hs]
    rw [show (1 : ZMod 5) + 2 = 3 by decide, show (1 : ZMod 5) + 3 = 4 by decide,
      show (4 : ZMod 5) + 2 = 1 by decide, show (4 : ZMod 5) + 3 = 2 by decide]
    abel
  let u : (MonoidAlgebra ℤ G)ˣ := ⟨uVal, uInv, huv, (mul_comm uInv uVal).trans huv⟩
  refine ⟨⟨WhiteheadGroup.mk G (AlgebraicK1.ofUnits (MonoidAlgebra ℤ G) u), 1, fun h ↦ ?_⟩⟩
  have hval := congrArg (fun w ↦ (WhiteheadGroup.lift Ψ hΨ w : ZMod 31)) h
  simp only [WhiteheadGroup.lift_mk, map_one, Units.val_one, Ψ, MonoidHom.comp_apply,
    AlgebraicK1.map_ofUnits, PaperLib.Algebra.KTheory.AlgebraicK1.det_ofUnits,
    powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.coe_map] at hval
  change (φ uVal) ^ 10 = 1 at hval
  have hφu : φ uVal = (17 : ZMod 31) := by
    dsimp only [uVal, φ]
    rw [map_add, map_add, map_neg, map_one, MonoidAlgebra.liftNCRingHom_single,
      MonoidAlgebra.liftNCRingHom_single]
    change (-1 : ZMod 31) + 1 * (2 : ZMod 31) ^ (1 : ZMod 5).val +
      1 * (2 : ZMod 31) ^ (4 : ZMod 5).val = 17
    decide
  rw [hφu] at hval
  exact absurd hval (by decide)

end TrivialAndInner

end TauCeti

end
