module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# Block-Triangular Representation Extensions and Character 1-Cocycles

This module develops the explicit $\mathrm{Ext}^1$ cocycle, coboundary, and block-extension theory
for linear group representations under standard Lean axioms, specializing to one-dimensional
character extensions and establishing their bridge to Mathlib's `groupCohomology.H1`, Sah's
restriction criterion, and metabelian unipotent commutator structure:

1. **Block-triangular extensions, $1$-cocycles, and the splitting criterion**:
   `ExtCocycle`, `ExtCoboundaryMap`, `ExtCoboundary`, `ExtOneSpace`, `extOneClass`, `blockExtRep`,
   `blockExtRep_splits_iff_mem_coboundary`, `extOneClass_eq_zero_iff_splits`, and
   `subsingleton_extOneSpace_of_isUnit_card`.
2. **Invariant submodules, equivariant equivalences, and cocycle realization**:
   `IsGStable`, `subrepOfStable`, `quotRepOfStable`, `IsEquivariantEquiv`,
   `blockExtRep_of_linear_section`, and `exists_blockExtRep_of_invariant_submodule`.
3. **One-dimensional character specialization, $H^1$ bridge, and metabelian image**:
   `charLinRep`, `CharExtCocycle`, `charExtCoboundaryMap`, `CharExtCoboundary`,
   `CharExtOneSpace`, `charExtOneClass`, `charToExtCocycle`, `charExtOneEquivExtOne`,
   `charUpperTriMat`, `charUpperTriRep`, `charTwistRestrict`, `charTwistRep`,
   `charExtOneEquivH1`, `extOneEquivH1`, `charExtOneClass_ne_zero_iff_no_compl_eigenvector`,
   `charExtOneClass_ne_zero_iff_charTwistRestrict_ne_zero`,
   `commutator_charUpperTriRep_mem_unipotent`, `exists_nontrivial_commutator_unipotent`, and
   `exists_commutator_orderOf_eq_char`.
4. **Concrete non-vacuity witnesses**:
   Additive shear cocycles over $\mathbb{Z}/p\mathbb{Z}$ (`shearCharCocycleModP`) and $\mathbb{Q}$
   (`shearCharCocycleInt`), and the non-abelian Borel upper-triangular representation on
   $\mathrm{GL}_2(\mathbb{Z}/5\mathbb{Z})$ (`borelSubgroup`, `borelFive_nonvacuous_witness`).

## References

- K. A. Ribet, *A modular construction of unramified $p$-extensions of $\mathbb{Q}(\mu_p)$*,
  Invent. Math. 34 (1976), 151–162.
- K. A. Ribet, *On modular representations of $\mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$
  arising from modular forms*, Invent. Math. 100 (1990), 431–476.
- J. Bellaïche and G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque 324 (2009), Ch. 1.
-/

@[expose] public section

open scoped Pointwise

namespace ModularityLifting.RibetLattice.BlockExtension

/-! ### 1. Block-Triangular Extensions, 1-Cocycles, and Splitting Criterion -/

section BlockExtensions

variable (k G : Type*) [CommRing k] [Group G]
variable {W₁ W₂ : Type*} [AddCommGroup W₁] [Module k W₁] [AddCommGroup W₂] [Module k W₂]

/-- Extension $1$-cocycles $c : G \to \mathrm{Hom}_k(W_2, W_1)$ (`\label{def:be-ext-cocycle}`). -/
def ExtCocycle (ρ₁ : G →* (W₁ →ₗ[k] W₁)) (ρ₂ : G →* (W₂ →ₗ[k] W₂)) :
    Submodule k (G → (W₂ →ₗ[k] W₁)) where
  carrier := { c | ∀ g h : G, c (g * h) = (ρ₁ g).comp (c h) + (c g).comp (ρ₂ h) }
  zero_mem' _ _ := by simp
  add_mem' {c₁ c₂} hc₁ hc₂ g h := by
    simp only [Pi.add_apply, hc₁ g h, hc₂ g h, LinearMap.comp_add, LinearMap.add_comp]
    abel
  smul_mem' r {c} hc g h := by
    simp only [Pi.smul_apply, hc g h, LinearMap.comp_smul, LinearMap.smul_comp, smul_add]

variable {k G}

/-- Membership criterion for `ExtCocycle`. -/
@[simp]
lemma mem_extCocycle_iff {ρ₁ : G →* (W₁ →ₗ[k] W₁)} {ρ₂ : G →* (W₂ →ₗ[k] W₂)}
    {c : G → (W₂ →ₗ[k] W₁)} :
    c ∈ ExtCocycle k G ρ₁ ρ₂ ↔
      ∀ g h : G, c (g * h) = (ρ₁ g).comp (c h) + (c g).comp (ρ₂ h) := Iff.rfl

/-- Every extension $1$-cocycle vanishes at $1 \in G$. -/
@[simp]
lemma extCocycle_one {ρ₁ : G →* (W₁ →ₗ[k] W₁)} {ρ₂ : G →* (W₂ →ₗ[k] W₂)}
    (c : ExtCocycle k G ρ₁ ρ₂) : c.1 1 = 0 := by
  have h11 := c.2 1 1
  rw [mul_one, map_one, map_one] at h11
  exact left_eq_add.mp h11

variable (k G)

/-- Coboundary map $u \mapsto (g \mapsto u \circ \rho_2(g) - \rho_1(g) \circ u)$
(`\label{def:be-ext-cocycle}`). -/
def ExtCoboundaryMap (ρ₁ : G →* (W₁ →ₗ[k] W₁)) (ρ₂ : G →* (W₂ →ₗ[k] W₂)) :
    (W₂ →ₗ[k] W₁) →ₗ[k] ExtCocycle k G ρ₁ ρ₂ where
  toFun u := ⟨fun g ↦ u.comp (ρ₂ g) - (ρ₁ g).comp u, fun g h ↦ by
    have h1 : ρ₁ (g * h) = (ρ₁ g).comp (ρ₁ h) := map_mul ρ₁ g h
    have h2 : ρ₂ (g * h) = (ρ₂ g).comp (ρ₂ h) := map_mul ρ₂ g h
    dsimp only
    rw [h1, h2]
    refine LinearMap.ext fun w₂ ↦ ?_
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, map_sub]
    abel⟩
  map_add' u₁ u₂ := Subtype.ext (funext fun g ↦ LinearMap.ext fun w₂ ↦ by
    simp only [Submodule.coe_add, Pi.add_apply, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.comp_apply, map_add]
    abel)
  map_smul' r u := Subtype.ext (funext fun g ↦ LinearMap.ext fun w₂ ↦ by
    simp [LinearMap.sub_apply, smul_sub])

/-- Submodule of $1$-coboundaries inside `ExtCocycle k G ρ₁ ρ₂` (`\label{def:be-ext-cocycle}`). -/
def ExtCoboundary (ρ₁ : G →* (W₁ →ₗ[k] W₁)) (ρ₂ : G →* (W₂ →ₗ[k] W₂)) :
    Submodule k (ExtCocycle k G ρ₁ ρ₂) := LinearMap.range (ExtCoboundaryMap k G ρ₁ ρ₂)

/-- The extension space $\mathrm{Ext}^1_{k[G]}(\rho_2, \rho_1)$ (`\label{def:be-ext-cocycle}`). -/
abbrev ExtOneSpace (ρ₁ : G →* (W₁ →ₗ[k] W₁)) (ρ₂ : G →* (W₂ →ₗ[k] W₂)) : Type _ :=
  ExtCocycle k G ρ₁ ρ₂ ⧸ ExtCoboundary k G ρ₁ ρ₂

variable {k G}

/-- Evaluation formula for `ExtCoboundaryMap`. -/
@[simp]
lemma extCoboundaryMap_apply {ρ₁ : G →* (W₁ →ₗ[k] W₁)} {ρ₂ : G →* (W₂ →ₗ[k] W₂)}
    (u : W₂ →ₗ[k] W₁) (g : G) :
    ((ExtCoboundaryMap k G ρ₁ ρ₂ u : ExtCocycle k G ρ₁ ρ₂) : G → (W₂ →ₗ[k] W₁)) g =
      u.comp (ρ₂ g) - (ρ₁ g).comp u := rfl

/-- Membership criterion for `ExtCoboundary`. -/
@[simp]
lemma mem_extCoboundary_iff {ρ₁ : G →* (W₁ →ₗ[k] W₁)} {ρ₂ : G →* (W₂ →ₗ[k] W₂)}
    {c : ExtCocycle k G ρ₁ ρ₂} :
    c ∈ ExtCoboundary k G ρ₁ ρ₂ ↔ ∃ u : W₂ →ₗ[k] W₁, ExtCoboundaryMap k G ρ₁ ρ₂ u = c := Iff.rfl

/-- Cohomology class $[c] \in \mathrm{Ext}^1_{k[G]}(\rho_2, \rho_1)$
(`\label{def:be-ext-cocycle}`). -/
def extOneClass {ρ₁ : G →* (W₁ →ₗ[k] W₁)} {ρ₂ : G →* (W₂ →ₗ[k] W₂)}
    (c : ExtCocycle k G ρ₁ ρ₂) : ExtOneSpace k G ρ₁ ρ₂ := Submodule.Quotient.mk c

/-- Vanishing criterion for `extOneClass`. -/
@[simp]
lemma extOneClass_eq_zero_iff {ρ₁ : G →* (W₁ →ₗ[k] W₁)} {ρ₂ : G →* (W₂ →ₗ[k] W₂)}
    (c : ExtCocycle k G ρ₁ ρ₂) : extOneClass c = 0 ↔ c ∈ ExtCoboundary k G ρ₁ ρ₂ :=
  Submodule.Quotient.mk_eq_zero _

/-- Block-extension representation on $W_1 \times W_2$ (`\label{def:be-block-ext-rep}`). -/
def blockExtRep {ρ₁ : G →* (W₁ →ₗ[k] W₁)} {ρ₂ : G →* (W₂ →ₗ[k] W₂)}
    (c : ExtCocycle k G ρ₁ ρ₂) : G →* ((W₁ × W₂) →ₗ[k] (W₁ × W₂)) where
  toFun g :=
    { toFun := fun p ↦ (ρ₁ g p.1 + c.1 g p.2, ρ₂ g p.2)
      map_add' := fun p q ↦ by
        refine Prod.ext ?_ (by simp)
        simp only [Prod.fst_add, Prod.snd_add, map_add]
        abel
      map_smul' := fun r p ↦ Prod.ext (by simp [smul_add]) (by simp) }
  map_one' := LinearMap.ext fun ⟨w₁, w₂⟩ ↦ by
    change (ρ₁ 1 w₁ + c.1 1 w₂, ρ₂ 1 w₂) = (w₁, w₂)
    rw [map_one, map_one, extCocycle_one c]
    exact Prod.ext (by simp) rfl
  map_mul' g h := LinearMap.ext fun ⟨w₁, w₂⟩ ↦ by
    have h1 : ρ₁ (g * h) = (ρ₁ g).comp (ρ₁ h) := map_mul ρ₁ g h
    have h2 : ρ₂ (g * h) = (ρ₂ g).comp (ρ₂ h) := map_mul ρ₂ g h
    change (ρ₁ (g * h) w₁ + c.1 (g * h) w₂, ρ₂ (g * h) w₂) =
      (ρ₁ g (ρ₁ h w₁ + c.1 h w₂) + c.1 g (ρ₂ h w₂), ρ₂ g (ρ₂ h w₂))
    rw [h1, h2, c.2 g h]
    refine Prod.ext ?_ rfl
    simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]
    abel

/-- Explicit pointwise action of `blockExtRep`. -/
@[simp]
lemma blockExtRep_apply {ρ₁ : G →* (W₁ →ₗ[k] W₁)} {ρ₂ : G →* (W₂ →ₗ[k] W₂)}
    (c : ExtCocycle k G ρ₁ ρ₂) (g : G) (x : W₁ × W₂) :
    blockExtRep c g x = (ρ₁ g x.1 + c.1 g x.2, ρ₂ g x.2) := rfl

/-- Equivariance of $W_1 \to W_1 \times W_2$ (`\label{def:be-block-ext-rep}`). -/
@[simp]
lemma blockExtRep_comp_inl {ρ₁ : G →* (W₁ →ₗ[k] W₁)} {ρ₂ : G →* (W₂ →ₗ[k] W₂)}
    (c : ExtCocycle k G ρ₁ ρ₂) (g : G) :
    (blockExtRep c g).comp (LinearMap.inl k W₁ W₂) = (LinearMap.inl k W₁ W₂).comp (ρ₁ g) := by
  refine LinearMap.ext fun w₁ ↦ ?_
  change (ρ₁ g w₁ + c.1 g 0, ρ₂ g 0) = (ρ₁ g w₁, 0)
  rw [map_zero, add_zero, map_zero]

/-- Equivariance of $W_1 \times W_2 \to W_2$ (`\label{def:be-block-ext-rep}`). -/
@[simp]
lemma snd_comp_blockExtRep {ρ₁ : G →* (W₁ →ₗ[k] W₁)} {ρ₂ : G →* (W₂ →ₗ[k] W₂)}
    (c : ExtCocycle k G ρ₁ ρ₂) (g : G) :
    (LinearMap.snd k W₁ W₂).comp (blockExtRep c g) = (ρ₂ g).comp (LinearMap.snd k W₁ W₂) :=
  LinearMap.ext fun _ ↦ rfl

/-- **Extension Splitting Theorem** (`\label{thm:be-extension-splitting}`). -/
theorem blockExtRep_splits_iff_mem_coboundary {ρ₁ : G →* (W₁ →ₗ[k] W₁)}
    {ρ₂ : G →* (W₂ →ₗ[k] W₂)} (c : ExtCocycle k G ρ₁ ρ₂) :
    (∃ s : W₂ →ₗ[k] W₁ × W₂,
      (LinearMap.snd k W₁ W₂).comp s = LinearMap.id ∧
        ∀ g : G, (blockExtRep c g).comp s = s.comp (ρ₂ g)) ↔
      c ∈ ExtCoboundary k G ρ₁ ρ₂ := by
  constructor
  · rintro ⟨s, hsnd, heq⟩
    refine ⟨(LinearMap.fst k W₁ W₂).comp s, Subtype.ext (funext fun g ↦ LinearMap.ext fun w₂ ↦ ?_)⟩
    have hsnd_w : (s w₂).2 = w₂ := LinearMap.congr_fun hsnd w₂
    have heq_w : ρ₁ g (s w₂).1 + c.1 g (s w₂).2 = (s (ρ₂ g w₂)).1 :=
      congrArg Prod.fst (LinearMap.congr_fun (heq g) w₂)
    rw [hsnd_w] at heq_w
    change (s (ρ₂ g w₂)).1 - ρ₁ g (s w₂).1 = c.1 g w₂
    exact (eq_sub_of_add_eq' heq_w).symm
  · rintro ⟨u, rfl⟩
    refine ⟨u.prod LinearMap.id, LinearMap.ext fun _ ↦ rfl, fun g ↦ ?_⟩
    refine LinearMap.ext fun w₂ ↦ Prod.ext ?_ rfl
    change ρ₁ g (u w₂) + (u (ρ₂ g w₂) - ρ₁ g (u w₂)) = u (ρ₂ g w₂)
    abel

/-- Cohomological splitting criterion (`\label{thm:be-extension-splitting}`). -/
theorem extOneClass_eq_zero_iff_splits {ρ₁ : G →* (W₁ →ₗ[k] W₁)}
    {ρ₂ : G →* (W₂ →ₗ[k] W₂)} (c : ExtCocycle k G ρ₁ ρ₂) :
    extOneClass c = 0 ↔
      ∃ s : W₂ →ₗ[k] W₁ × W₂,
        (LinearMap.snd k W₁ W₂).comp s = LinearMap.id ∧
          ∀ g : G, (blockExtRep c g).comp s = s.comp (ρ₂ g) := by
  rw [extOneClass_eq_zero_iff, blockExtRep_splits_iff_mem_coboundary]

/-- **Maschke Cohomological Vanishing** (`\label{prop:be-maschke-vanishing}`). -/
theorem subsingleton_extOneSpace_of_isUnit_card [Fintype G]
    (hcard : IsUnit (Fintype.card G : k)) (ρ₁ : G →* (W₁ →ₗ[k] W₁))
    (ρ₂ : G →* (W₂ →ₗ[k] W₂)) : Subsingleton (ExtOneSpace k G ρ₁ ρ₂) := by
  refine Submodule.Quotient.subsingleton_iff.mpr (eq_top_iff.mpr fun c _ ↦ ?_)
  let S : W₂ →ₗ[k] W₁ := ∑ x : G, (c.1 x).comp (ρ₂ x⁻¹)
  let u : W₂ →ₗ[k] W₁ := (↑hcard.unit⁻¹ : k) • S
  refine ⟨u, Subtype.ext (funext fun g ↦ ?_)⟩
  have hsum : S.comp (ρ₂ g) = (ρ₁ g).comp S + (Fintype.card G : k) • c.1 g := by
    refine LinearMap.ext fun w₂ ↦ ?_
    simp only [S, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.add_apply,
      LinearMap.smul_apply, map_sum]
    rw [(Equiv.sum_comp (Equiv.mulLeft g) fun h ↦ c.1 h (ρ₂ h⁻¹ (ρ₂ g w₂))).symm]
    have hterm : ∀ x : G,
        c.1 ((Equiv.mulLeft g) x) (ρ₂ ((Equiv.mulLeft g) x)⁻¹ (ρ₂ g w₂)) =
          ρ₁ g (c.1 x (ρ₂ x⁻¹ w₂)) + c.1 g w₂ := fun x ↦ by
      change c.1 (g * x) (ρ₂ (g * x)⁻¹ (ρ₂ g w₂)) = _
      have hinv : ρ₂ (g * x)⁻¹ (ρ₂ g w₂) = ρ₂ x⁻¹ w₂ := by
        have hm : ρ₂ ((g * x)⁻¹ * g) = (ρ₂ (g * x)⁻¹).comp (ρ₂ g) := map_mul ρ₂ (g * x)⁻¹ g
        have hgx : (g * x)⁻¹ * g = x⁻¹ := by group
        rw [hgx] at hm
        exact LinearMap.congr_fun hm.symm w₂
      have hxinv : ρ₂ x (ρ₂ x⁻¹ w₂) = w₂ := by
        have hm : ρ₂ (x * x⁻¹) = (ρ₂ x).comp (ρ₂ x⁻¹) := map_mul ρ₂ x x⁻¹
        rw [mul_inv_cancel, map_one] at hm
        exact LinearMap.congr_fun hm.symm w₂
      rw [hinv, c.2 g x, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, hxinv]
    rw [Finset.sum_congr rfl fun x _ ↦ hterm x, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, ← Nat.cast_smul_eq_nsmul k]
  change u.comp (ρ₂ g) - (ρ₁ g).comp u = c.1 g
  have hmul : (↑hcard.unit⁻¹ : k) * (Fintype.card G : k) = 1 := Units.inv_mul hcard.unit
  simp only [u, LinearMap.smul_comp, LinearMap.comp_smul, ← smul_sub, hsum, add_sub_cancel_left,
    ← mul_smul, hmul, one_smul]

end BlockExtensions

/-! ### 2. Invariant Submodules, Equivariant Equivalences, and Cocycle Realization -/

section InvariantSubmodules

/-- $G$-stability of a submodule $L \le M$ (`\label{def:be-g-stable}`). -/
def IsGStable {R G M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [Monoid G]
    (ρ : G →* (M →ₗ[R] M)) (L : Submodule R M) : Prop := ∀ g : G, L.map (ρ g) ≤ L

/-- Pointwise characterization of `IsGStable`. -/
lemma isGStable_iff {R G M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [Monoid G]
    {ρ : G →* (M →ₗ[R] M)} {L : Submodule R M} :
    IsGStable ρ L ↔ ∀ g : G, ∀ x ∈ L, ρ g x ∈ L := by
  refine ⟨fun h g x hx ↦ h g (Submodule.mem_map_of_mem hx), fun h g y hy ↦ ?_⟩
  rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
  exact h g x hx

/-- $\top$ is unconditionally $G$-stable (`\label{def:be-g-stable}`). -/
theorem isGStable_top {R G M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [Monoid G]
    (ρ : G →* (M →ₗ[R] M)) : IsGStable ρ ⊤ := fun _ _ _ ↦ trivial

/-- $\bot$ is unconditionally $G$-stable (`\label{def:be-g-stable}`). -/
theorem isGStable_bot {R G M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [Monoid G]
    (ρ : G →* (M →ₗ[R] M)) : IsGStable ρ ⊥ := fun _ ↦ by simp

/-- Scalar multiples $r \bullet L$ of a $G$-stable submodule are $G$-stable
(`\label{def:be-g-stable}`). -/
theorem isGStable_smul {R G M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Monoid G]
    {ρ : G →* (M →ₗ[R] M)} {L : Submodule R M} (hL : IsGStable ρ L) (r : R) :
    IsGStable ρ (r • L) := by
  rw [isGStable_iff] at hL ⊢
  intro g x hx
  rcases (Submodule.mem_smul_pointwise_iff_exists x r L).mp hx with ⟨y, hy, rfl⟩
  rw [map_smul]
  exact Submodule.smul_mem_pointwise_smul (ρ g y) r L (hL g y hy)

/-- Subrepresentation on a $G$-stable submodule $L \le M$ (`\label{def:be-g-stable}`). -/
def subrepOfStable {R G M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [Monoid G]
    (ρ : G →* (M →ₗ[R] M)) (L : Submodule R M) (hL : IsGStable ρ L) : G →* (L →ₗ[R] L) where
  toFun g := (ρ g).restrict (isGStable_iff.mp hL g)
  map_one' := by
    ext x
    simp
  map_mul' g h := by
    ext x
    simp [map_mul]

/-- Evaluation formula for `subrepOfStable`. -/
@[simp]
lemma coe_subrepOfStable_apply {R G M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [Monoid G] (ρ : G →* (M →ₗ[R] M)) (L : Submodule R M) (hL : IsGStable ρ L)
    (g : G) (x : L) : (subrepOfStable ρ L hL g x : M) = ρ g x.1 := rfl

/-- Quotient representation on $M / L$ (`\label{def:be-g-stable}`). -/
def quotRepOfStable {R G M : Type*} [Ring R] [AddCommGroup M] [Module R M] [Monoid G]
    (ρ : G →* (M →ₗ[R] M)) (L : Submodule R M) (hL : IsGStable ρ L) :
    G →* ((M ⧸ L) →ₗ[R] (M ⧸ L)) where
  toFun g := Submodule.mapQ L L (ρ g) (Submodule.map_le_iff_le_comap.mp (hL g))
  map_one' := by
    ext x
    simp
  map_mul' g h := by
    ext x
    simp [map_mul]

/-- Evaluation formula for `quotRepOfStable`. -/
@[simp]
lemma quotRepOfStable_mk {R G M : Type*} [Ring R] [AddCommGroup M] [Module R M] [Monoid G]
    (ρ : G →* (M →ₗ[R] M)) (L : Submodule R M) (hL : IsGStable ρ L) (g : G) (m : M) :
    quotRepOfStable ρ L hL g (Submodule.Quotient.mk m) = Submodule.Quotient.mk (ρ g m) := rfl

/-- $G$-equivariance of a linear equivalence $e : W_1 \simeq_k W_2$ (`\label{def:be-g-stable}`). -/
def IsEquivariantEquiv {k G W₁ W₂ : Type*} [Semiring k] [Monoid G]
    [AddCommMonoid W₁] [Module k W₁] [AddCommMonoid W₂] [Module k W₂]
    (ρ₁ : G →* (W₁ →ₗ[k] W₁)) (ρ₂ : G →* (W₂ →ₗ[k] W₂)) (e : W₁ ≃ₗ[k] W₂) : Prop :=
  ∀ g : G, ∀ w : W₁, e (ρ₁ g w) = ρ₂ g (e w)

/-- Reflexivity of `IsEquivariantEquiv` (`\label{def:be-g-stable}`). -/
theorem isEquivariantEquiv_refl {k G W : Type*} [Semiring k] [Monoid G]
    [AddCommMonoid W] [Module k W] (ρ : G →* (W →ₗ[k] W)) :
    IsEquivariantEquiv ρ ρ (LinearEquiv.refl k W) := fun _ _ ↦ rfl

/-- Factor-swap equivariance for split zero-cocycle extensions (`\label{def:be-g-stable}`). -/
theorem isEquivariantEquiv_prodComm_zero {k G W₁ W₂ : Type*} [CommRing k] [Group G]
    [AddCommGroup W₁] [Module k W₁] [AddCommGroup W₂] [Module k W₂]
    (ρ₁ : G →* (W₁ →ₗ[k] W₁)) (ρ₂ : G →* (W₂ →ₗ[k] W₂)) :
    IsEquivariantEquiv (blockExtRep (0 : ExtCocycle k G ρ₁ ρ₂))
      (blockExtRep (0 : ExtCocycle k G ρ₂ ρ₁)) (LinearEquiv.prodComm k W₁ W₂) :=
  fun _ _ ↦ by simp

/-- Symmetry of `IsEquivariantEquiv` (`\label{def:be-g-stable}`). -/
theorem IsEquivariantEquiv.symm {k G W₁ W₂ : Type*} [Semiring k] [Monoid G]
    [AddCommMonoid W₁] [Module k W₁] [AddCommMonoid W₂] [Module k W₂]
    {ρ₁ : G →* (W₁ →ₗ[k] W₁)} {ρ₂ : G →* (W₂ →ₗ[k] W₂)} {e : W₁ ≃ₗ[k] W₂}
    (he : IsEquivariantEquiv ρ₁ ρ₂ e) : IsEquivariantEquiv ρ₂ ρ₁ e.symm := fun g w₂ ↦ by
  apply e.injective
  rw [e.apply_symm_apply, he g (e.symm w₂), e.apply_symm_apply]

/-- Transitivity of `IsEquivariantEquiv` (`\label{def:be-g-stable}`). -/
theorem IsEquivariantEquiv.trans {k G W₁ W₂ W₃ : Type*} [Semiring k] [Monoid G]
    [AddCommMonoid W₁] [Module k W₁] [AddCommMonoid W₂] [Module k W₂]
    [AddCommMonoid W₃] [Module k W₃]
    {ρ₁ : G →* (W₁ →ₗ[k] W₁)} {ρ₂ : G →* (W₂ →ₗ[k] W₂)} {ρ₃ : G →* (W₃ →ₗ[k] W₃)}
    {e₁₂ : W₁ ≃ₗ[k] W₂} {e₂₃ : W₂ ≃ₗ[k] W₃}
    (h₁₂ : IsEquivariantEquiv ρ₁ ρ₂ e₁₂) (h₂₃ : IsEquivariantEquiv ρ₂ ρ₃ e₂₃) :
    IsEquivariantEquiv ρ₁ ρ₃ (e₁₂.trans e₂₃) := fun g w₁ ↦ by
  simp [h₁₂ g w₁, h₂₃ g (e₁₂ w₁)]

/-- Given any $k$-linear section $\sigma : Q / S \to Q$ of a $G$-stable submodule $S \le Q$, $Q$ is
$G$-equivariantly isomorphic to `blockExtRep c` for an explicit $1$-cocycle $c$, and $[c] = 0$ iff
$S \le Q$ admits a $G$-equivariant $k$-linear section
(`\label{prop:be-invariant-subspace-cocycle}`). -/
theorem blockExtRep_of_linear_section {k G Q W₁ W₂ : Type*} [CommRing k] [Group G]
    [AddCommGroup Q] [Module k Q] [AddCommGroup W₁] [Module k W₁] [AddCommGroup W₂] [Module k W₂]
    (ρQ : G →* (Q →ₗ[k] Q)) (S : Submodule k Q) (hS : IsGStable ρQ S)
    (σ : (Q ⧸ S) →ₗ[k] Q) (hσ : S.mkQ.comp σ = LinearMap.id)
    (ρ₁ : G →* (W₁ →ₗ[k] W₁)) (ρ₂ : G →* (W₂ →ₗ[k] W₂))
    (e₁ : S ≃ₗ[k] W₁) (he₁ : IsEquivariantEquiv (subrepOfStable ρQ S hS) ρ₁ e₁)
    (e₂ : (Q ⧸ S) ≃ₗ[k] W₂) (he₂ : IsEquivariantEquiv (quotRepOfStable ρQ S hS) ρ₂ e₂) :
    ∃ (c : ExtCocycle k G ρ₁ ρ₂) (Φ : Q ≃ₗ[k] W₁ × W₂),
      IsEquivariantEquiv ρQ (blockExtRep c) Φ ∧
        (extOneClass c = 0 ↔
          ∃ s : (Q ⧸ S) →ₗ[k] Q,
            S.mkQ.comp s = LinearMap.id ∧
              ∀ g : G, (ρQ g).comp s = s.comp (quotRepOfStable ρQ S hS g)) := by
  have hσ_apply : ∀ u : Q ⧸ S, S.mkQ (σ u) = u := LinearMap.congr_fun hσ
  have hsub_mem : ∀ q : Q, q - σ (S.mkQ q) ∈ S := fun q ↦ by
    rw [← Submodule.Quotient.mk_eq_zero]
    change S.mkQ (q - σ (S.mkQ q)) = 0
    rw [map_sub, hσ_apply, sub_self]
  let π₁ : Q →ₗ[k] S :=
    { toFun := fun q ↦ ⟨q - σ (S.mkQ q), hsub_mem q⟩
      map_add' := fun q₁ q₂ ↦ Subtype.ext (by
        simp only [Submodule.coe_add, map_add]
        abel)
      map_smul' := fun r q ↦ Subtype.ext (by simp [smul_sub]) }
  have hπ₁_sub : ∀ x : S, π₁ x.1 = x := fun x ↦ by
    apply Subtype.ext
    have hmk : S.mkQ x.1 = 0 := (Submodule.Quotient.mk_eq_zero S).mpr x.2
    change x.1 - σ (S.mkQ x.1) = x.1
    rw [hmk, map_zero, sub_zero]
  have hπ₁_σ : ∀ u : Q ⧸ S, π₁ (σ u) = 0 := fun u ↦ by
    apply Subtype.ext
    change σ u - σ (S.mkQ (σ u)) = 0
    rw [hσ_apply, sub_self]
  let Φ : Q ≃ₗ[k] W₁ × W₂ :=
    { toFun := fun q ↦ (e₁ (π₁ q), e₂ (S.mkQ q))
      map_add' := fun _ _ ↦ Prod.ext (by simp) (by simp)
      map_smul' := fun _ _ ↦ Prod.ext (by simp) (by simp)
      invFun := fun p ↦ (e₁.symm p.1).1 + σ (e₂.symm p.2)
      left_inv := fun q ↦ by
        dsimp only
        rw [e₁.symm_apply_apply, e₂.symm_apply_apply]
        exact sub_add_cancel q (σ (S.mkQ q))
      right_inv := fun ⟨w₁, w₂⟩ ↦ by
        have hmk1 : S.mkQ (e₁.symm w₁).1 = 0 :=
          (Submodule.Quotient.mk_eq_zero S).mpr (e₁.symm w₁).2
        change (e₁ (π₁ ((e₁.symm w₁).1 + σ (e₂.symm w₂))),
          e₂ (S.mkQ ((e₁.symm w₁).1 + σ (e₂.symm w₂)))) = (w₁, w₂)
        rw [map_add π₁, map_add S.mkQ, hπ₁_sub, hπ₁_σ, hmk1, hσ_apply, add_zero, zero_add,
          e₁.apply_symm_apply, e₂.apply_symm_apply] }
  let cRaw : G → (W₂ →ₗ[k] W₁) := fun g ↦
    e₁.toLinearMap.comp (π₁.comp ((ρQ g).comp (σ.comp e₂.symm.toLinearMap)))
  have hact : ∀ g : G, ∀ p : W₁ × W₂,
      Φ (ρQ g (Φ.symm p)) = (ρ₁ g p.1 + cRaw g p.2, ρ₂ g p.2) := by
    intro g ⟨w₁, w₂⟩
    have hmemS : ρQ g (e₁.symm w₁).1 ∈ S := isGStable_iff.mp hS g _ (e₁.symm w₁).2
    have hmkS : S.mkQ (ρQ g (e₁.symm w₁).1) = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hmemS
    have hπ₁_left : e₁ (π₁ (ρQ g (e₁.symm w₁).1)) = ρ₁ g w₁ := by
      have hsub_eq : (⟨ρQ g (e₁.symm w₁).1, hmemS⟩ : S) = subrepOfStable ρQ S hS g (e₁.symm w₁) :=
        rfl
      rw [hπ₁_sub ⟨ρQ g (e₁.symm w₁).1, hmemS⟩, hsub_eq, he₁ g (e₁.symm w₁), e₁.apply_symm_apply]
    have hmk_right : e₂ (S.mkQ (ρQ g (σ (e₂.symm w₂)))) = ρ₂ g w₂ := by
      change e₂ (quotRepOfStable ρQ S hS g (S.mkQ (σ (e₂.symm w₂)))) = ρ₂ g w₂
      rw [hσ_apply, he₂ g (e₂.symm w₂), e₂.apply_symm_apply]
    change (e₁ (π₁ (ρQ g ((e₁.symm w₁).1 + σ (e₂.symm w₂)))),
        e₂ (S.mkQ (ρQ g ((e₁.symm w₁).1 + σ (e₂.symm w₂))))) =
      (ρ₁ g w₁ + cRaw g w₂, ρ₂ g w₂)
    rw [map_add, map_add, map_add, map_add, map_add, hπ₁_left, hmkS, map_zero, zero_add, hmk_right]
    rfl
  have hc_mem : cRaw ∈ ExtCocycle k G ρ₁ ρ₂ := fun g h ↦ by
    refine LinearMap.ext fun w₂ ↦ ?_
    have h1 := congrArg Prod.fst (hact (g * h) (0, w₂))
    simp only [map_zero, zero_add] at h1
    have hmul_g : ρQ (g * h) = (ρQ g).comp (ρQ h) := map_mul ρQ g h
    rw [hmul_g, LinearMap.comp_apply] at h1
    have hinner : ρQ h (Φ.symm (0, w₂)) = Φ.symm (cRaw h w₂, ρ₂ h w₂) := by
      apply Φ.injective
      rw [Φ.apply_symm_apply]
      simpa using hact h (0, w₂)
    rw [hinner, hact g (cRaw h w₂, ρ₂ h w₂)] at h1
    exact h1.symm
  let c : ExtCocycle k G ρ₁ ρ₂ := ⟨cRaw, hc_mem⟩
  have hΦ_eq : IsEquivariantEquiv ρQ (blockExtRep c) Φ := fun g q ↦ by
    have hq := hact g (Φ q)
    rw [Φ.symm_apply_apply] at hq
    exact hq
  refine ⟨c, Φ, hΦ_eq, ?_⟩
  rw [extOneClass_eq_zero_iff_splits]
  constructor
  · rintro ⟨s, hsnd, heq⟩
    refine ⟨Φ.symm.toLinearMap.comp (s.comp e₂.toLinearMap), ?_, fun g ↦ ?_⟩
    · refine LinearMap.ext fun u ↦ e₂.injective ?_
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearEquiv.coe_coe]
      change (Φ (Φ.symm (s (e₂ u)))).2 = e₂ u
      rw [Φ.apply_symm_apply]
      exact LinearMap.congr_fun hsnd (e₂ u)
    · refine LinearMap.ext fun u ↦ Φ.injective ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [hΦ_eq g, Φ.apply_symm_apply, Φ.apply_symm_apply, he₂ g u]
      exact LinearMap.congr_fun (heq g) (e₂ u)
  · rintro ⟨s, hmk, heq⟩
    refine ⟨Φ.toLinearMap.comp (s.comp e₂.symm.toLinearMap), ?_, fun g ↦ ?_⟩
    · refine LinearMap.ext fun w₂ ↦ ?_
      have hmk_w : S.mkQ (s (e₂.symm w₂)) = e₂.symm w₂ := LinearMap.congr_fun hmk (e₂.symm w₂)
      change e₂ (S.mkQ (s (e₂.symm w₂))) = w₂
      rw [hmk_w, e₂.apply_symm_apply]
    · refine LinearMap.ext fun w₂ ↦ ?_
      have heq_w : ρQ g (s (e₂.symm w₂)) = s (quotRepOfStable ρQ S hS g (e₂.symm w₂)) :=
        LinearMap.congr_fun (heq g) (e₂.symm w₂)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← hΦ_eq g]
      congr 1
      rw [heq_w]
      exact congrArg s (he₂.symm g w₂).symm

end InvariantSubmodules

section FieldExtensionBridge

variable {k G Q W₁ W₂ : Type*} [Field k] [Group G]
variable [AddCommGroup Q] [Module k Q] [AddCommGroup W₁] [Module k W₁]
variable [AddCommGroup W₂] [Module k W₂]

/-- Over a field $k$, any $G$-stable subspace $S \le Q$ with $S \simeq_{k[G]} W_1$ and
$Q / S \simeq_{k[G]} W_2$ presents $Q$ as `blockExtRep c`
(`\label{prop:be-invariant-subspace-cocycle}`). -/
theorem exists_blockExtRep_of_invariant_submodule
    (ρQ : G →* (Q →ₗ[k] Q)) (S : Submodule k Q) (hS : IsGStable ρQ S)
    (ρ₁ : G →* (W₁ →ₗ[k] W₁)) (ρ₂ : G →* (W₂ →ₗ[k] W₂))
    (e₁ : S ≃ₗ[k] W₁) (he₁ : IsEquivariantEquiv (subrepOfStable ρQ S hS) ρ₁ e₁)
    (e₂ : (Q ⧸ S) ≃ₗ[k] W₂) (he₂ : IsEquivariantEquiv (quotRepOfStable ρQ S hS) ρ₂ e₂) :
    ∃ (c : ExtCocycle k G ρ₁ ρ₂) (Φ : Q ≃ₗ[k] W₁ × W₂),
      IsEquivariantEquiv ρQ (blockExtRep c) Φ ∧
        (extOneClass c = 0 ↔
          ∃ s : (Q ⧸ S) →ₗ[k] Q,
            S.mkQ.comp s = LinearMap.id ∧
              ∀ g : G, (ρQ g).comp s = s.comp (quotRepOfStable ρQ S hS g)) := by
  obtain ⟨σ, hσ⟩ :=
    LinearMap.exists_rightInverse_of_surjective S.mkQ (LinearMap.range_eq_top.mpr S.mkQ_surjective)
  exact blockExtRep_of_linear_section ρQ S hS σ hσ ρ₁ ρ₂ e₁ he₁ e₂ he₂

end FieldExtensionBridge

/-! ### 3. Character Specialization, Group Cohomology Bridge, and Metabelian Image -/

section CharacterExtensions

/-- One-dimensional $k$-linear representation attached to $\chi : G \to k^\times$
(`\label{def:be-char-ext}`). -/
def charLinRep {k G : Type*} [CommRing k] [Monoid G] (χ : G →* kˣ) : G →* (k →ₗ[k] k) where
  toFun g := LinearMap.lsmul k k (χ g : k)
  map_one' := LinearMap.ext fun x ↦ by simp
  map_mul' g h := LinearMap.ext fun x ↦ by
    change (χ (g * h) : k) * x = (χ g : k) * ((χ h : k) * x)
    rw [map_mul, Units.val_mul, mul_assoc]

/-- Evaluation formula for `charLinRep`. -/
@[simp]
lemma charLinRep_apply {k G : Type*} [CommRing k] [Monoid G] (χ : G →* kˣ) (g : G) (x : k) :
    charLinRep χ g x = (χ g : k) * x := rfl

variable (k G : Type*) [CommRing k] [Group G]

/-- Scalar extension $1$-cocycles $c : G \to k$ for $\chi_1, \chi_2 : G \to k^\times$
(`\label{def:be-char-ext}`). -/
def CharExtCocycle (χ₁ χ₂ : G →* kˣ) : Submodule k (G → k) where
  carrier := { c | ∀ g h : G, c (g * h) = (χ₁ g : k) * c h + c g * (χ₂ h : k) }
  zero_mem' _ _ := by simp
  add_mem' {c₁ c₂} hc₁ hc₂ g h := by
    simp only [Pi.add_apply, hc₁ g h, hc₂ g h]
    ring
  smul_mem' r {c} hc g h := by
    simp only [Pi.smul_apply, smul_eq_mul, hc g h]
    ring

variable {k G}

/-- Membership criterion for `CharExtCocycle`. -/
@[simp]
lemma mem_charExtCocycle_iff {χ₁ χ₂ : G →* kˣ} {c : G → k} :
    c ∈ CharExtCocycle k G χ₁ χ₂ ↔
      ∀ g h : G, c (g * h) = (χ₁ g : k) * c h + c g * (χ₂ h : k) := Iff.rfl

/-- Every scalar character cocycle vanishes at $1 \in G$. -/
@[simp]
lemma charExtCocycle_one {χ₁ χ₂ : G →* kˣ} (c : CharExtCocycle k G χ₁ χ₂) : c.1 1 = 0 := by
  have h11 := c.2 1 1
  simp only [mul_one, map_one, Units.val_one, one_mul] at h11
  exact left_eq_add.mp h11

/-- Twisted $1$-cocycle law for $g \mapsto c(g) \chi_2(g)^{-1}$
(`\label{thm:be-char-h1-bridge}`). -/
lemma charTwistFn_mul {χ₁ χ₂ : G →* kˣ} (c : CharExtCocycle k G χ₁ χ₂) (g h : G) :
    c.1 (g * h) * (↑(χ₂ (g * h))⁻¹ : k) =
      ((χ₁ * χ₂⁻¹) g : k) * (c.1 h * (↑(χ₂ h)⁻¹ : k)) + c.1 g * (↑(χ₂ g)⁻¹ : k) := by
  have hχ₂ : (↑(χ₂ (g * h))⁻¹ : k) = (↑(χ₂ h)⁻¹ : k) * (↑(χ₂ g)⁻¹ : k) := by
    rw [map_mul, mul_inv_rev, Units.val_mul]
  have hh_inv : (χ₂ h : k) * (↑(χ₂ h)⁻¹ : k) = 1 := Units.mul_inv (χ₂ h)
  rw [c.2 g h, hχ₂, MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul]
  linear_combination c.1 g * (↑(χ₂ g)⁻¹ : k) * hh_inv

variable (k G)

/-- Scalar coboundary map $a \mapsto (g \mapsto a (\chi_2(g) - \chi_1(g)))$
(`\label{def:be-char-ext}`). -/
def charExtCoboundaryMap (χ₁ χ₂ : G →* kˣ) : k →ₗ[k] CharExtCocycle k G χ₁ χ₂ where
  toFun a := ⟨fun g ↦ a * ((χ₂ g : k) - (χ₁ g : k)), fun g h ↦ by
    simp only [map_mul, Units.val_mul]
    ring⟩
  map_add' _ _ := Subtype.ext (funext fun _ ↦ by simp [add_mul])
  map_smul' _ _ := Subtype.ext (funext fun _ ↦ by simp [mul_assoc])

/-- Scalar $1$-coboundary submodule (`\label{def:be-char-ext}`). -/
def CharExtCoboundary (χ₁ χ₂ : G →* kˣ) : Submodule k (CharExtCocycle k G χ₁ χ₂) :=
  LinearMap.range (charExtCoboundaryMap k G χ₁ χ₂)

/-- Scalar character extension space (`\label{def:be-char-ext}`). -/
abbrev CharExtOneSpace (χ₁ χ₂ : G →* kˣ) : Type _ :=
  CharExtCocycle k G χ₁ χ₂ ⧸ CharExtCoboundary k G χ₁ χ₂

variable {k G}

/-- Evaluation formula for `charExtCoboundaryMap`. -/
@[simp]
lemma charExtCoboundaryMap_apply {χ₁ χ₂ : G →* kˣ} (a : k) (g : G) :
    ((charExtCoboundaryMap k G χ₁ χ₂ a : CharExtCocycle k G χ₁ χ₂) : G → k) g =
      a * ((χ₂ g : k) - (χ₁ g : k)) := rfl

/-- Membership criterion for `CharExtCoboundary`. -/
@[simp]
lemma mem_charExtCoboundary_iff {χ₁ χ₂ : G →* kˣ} {c : CharExtCocycle k G χ₁ χ₂} :
    c ∈ CharExtCoboundary k G χ₁ χ₂ ↔ ∃ a : k, charExtCoboundaryMap k G χ₁ χ₂ a = c := Iff.rfl

/-- Cohomology class $[c] \in \mathrm{CharExtOneSpace}$ (`\label{def:be-char-ext}`). -/
def charExtOneClass {χ₁ χ₂ : G →* kˣ} (c : CharExtCocycle k G χ₁ χ₂) :
    CharExtOneSpace k G χ₁ χ₂ := Submodule.Quotient.mk c

/-- Vanishing criterion for `charExtOneClass`. -/
@[simp]
lemma charExtOneClass_eq_zero_iff {χ₁ χ₂ : G →* kˣ} (c : CharExtCocycle k G χ₁ χ₂) :
    charExtOneClass c = 0 ↔ c ∈ CharExtCoboundary k G χ₁ χ₂ := Submodule.Quotient.mk_eq_zero _

/-- Equivalence between `CharExtCocycle` and `ExtCocycle` for `charLinRep`
(`\label{thm:be-char-h1-bridge}`). -/
def charToExtCocycle (χ₁ χ₂ : G →* kˣ) :
    CharExtCocycle k G χ₁ χ₂ ≃ₗ[k] ExtCocycle k G (charLinRep χ₁) (charLinRep χ₂) where
  toFun c := ⟨fun g ↦ LinearMap.lsmul k k (c.1 g), fun g h ↦ LinearMap.ext fun x ↦ by
    simp only [LinearMap.lsmul_apply, smul_eq_mul, c.2 g h, LinearMap.add_apply,
      LinearMap.comp_apply, charLinRep_apply]
    ring⟩
  invFun f := ⟨fun g ↦ f.1 g 1, fun g h ↦ by
    have hgh := LinearMap.congr_fun (f.2 g h) 1
    simp only [LinearMap.add_apply, LinearMap.comp_apply, charLinRep_apply, mul_one] at hgh
    have hsm := (f.1 g).map_smul (χ₂ h : k) 1
    rw [smul_eq_mul, mul_one, smul_eq_mul, mul_comm] at hsm
    rwa [hsm] at hgh⟩
  map_add' c₁ c₂ := Subtype.ext (funext fun g ↦ LinearMap.ext fun x ↦ add_mul (c₁.1 g) (c₂.1 g) x)
  map_smul' r c := Subtype.ext (funext fun g ↦ LinearMap.ext fun x ↦ mul_assoc r (c.1 g) x)
  left_inv _ := Subtype.ext (funext fun _ ↦ by simp)
  right_inv f := Subtype.ext (funext fun g ↦ LinearMap.ext fun x ↦ by
    have hsm := (f.1 g).map_smul x 1
    rw [smul_eq_mul, mul_one, smul_eq_mul, mul_comm] at hsm
    exact hsm.symm)

/-- Pointwise evaluation formula for `charToExtCocycle`. -/
@[simp]
lemma charToExtCocycle_apply {χ₁ χ₂ : G →* kˣ} (c : CharExtCocycle k G χ₁ χ₂) (g : G) (x : k) :
    (charToExtCocycle χ₁ χ₂ c).1 g x = c.1 g * x := rfl

/-- Quotient linear equivalence induced by a linear equivalence preserving submodules
(`\label{thm:be-char-h1-bridge}`). -/
def quotLinearEquivOfLinearEquiv {R M₁ M₂ : Type*} [Ring R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (P : Submodule R M₁) (Q : Submodule R M₂) (e : M₁ ≃ₗ[R] M₂)
    (hPQ : ∀ d ∈ P, e d ∈ Q) (hQP : ∀ d ∈ Q, e.symm d ∈ P) :
    (M₁ ⧸ P) ≃ₗ[R] (M₂ ⧸ Q) where
  toFun q := Quotient.liftOn' q (fun c ↦ Submodule.Quotient.mk (e c)) fun c₁ c₂ h ↦
    (Submodule.Quotient.eq Q).mpr (by
      rw [← map_sub]
      exact hPQ (c₁ - c₂) ((Submodule.Quotient.eq P).mp (Quotient.sound h)))
  map_add' q₁ q₂ := Quotient.inductionOn₂' q₁ q₂ fun c₁ c₂ ↦ by
    change Submodule.Quotient.mk (e (c₁ + c₂)) =
      Submodule.Quotient.mk (e c₁) + Submodule.Quotient.mk (e c₂)
    rw [map_add]
    rfl
  map_smul' r q := Quotient.inductionOn' q fun c ↦ by
    change Submodule.Quotient.mk (e (r • c)) = r • Submodule.Quotient.mk (e c)
    rw [map_smul]
    rfl
  invFun q := Quotient.liftOn' q (fun f ↦ Submodule.Quotient.mk (e.symm f)) fun f₁ f₂ h ↦
    (Submodule.Quotient.eq P).mpr (by
      rw [← map_sub]
      exact hQP (f₁ - f₂) ((Submodule.Quotient.eq Q).mp (Quotient.sound h)))
  left_inv q := Quotient.inductionOn' q fun c ↦
    congrArg Submodule.Quotient.mk (e.symm_apply_apply c)
  right_inv q := Quotient.inductionOn' q fun f ↦
    congrArg Submodule.Quotient.mk (e.apply_symm_apply f)

/-- Canonical $k$-linear equivalence identifying `CharExtOneSpace` with `ExtOneSpace`
(`\label{thm:be-char-h1-bridge}`). -/
def charExtOneEquivExtOne (χ₁ χ₂ : G →* kˣ) :
    CharExtOneSpace k G χ₁ χ₂ ≃ₗ[k] ExtOneSpace k G (charLinRep χ₁) (charLinRep χ₂) :=
  let _ : AddCommGroup (k →ₗ[k] k) := LinearMap.addCommGroup
  let _ : AddCommGroup (G → (k →ₗ[k] k)) := Pi.addCommGroup
  quotLinearEquivOfLinearEquiv
    (CharExtCoboundary k G χ₁ χ₂)
    (ExtCoboundary k G (charLinRep χ₁) (charLinRep χ₂))
    (charToExtCocycle χ₁ χ₂)
    (by
      rintro _ ⟨a, rfl⟩
      refine ⟨LinearMap.lsmul k k a, Subtype.ext (funext fun g ↦ LinearMap.ext fun x ↦ ?_)⟩
      change a * ((χ₂ g : k) * x) - (χ₁ g : k) * (a * x) = a * ((χ₂ g : k) - (χ₁ g : k)) * x
      ring)
    (by
      rintro _ ⟨u, rfl⟩
      refine ⟨u 1, Subtype.ext (funext fun g ↦ ?_)⟩
      have hu : ∀ y : k, u y = u 1 * y := fun y ↦ by
        have hsm := u.map_smul y 1
        rw [smul_eq_mul, mul_one, smul_eq_mul, mul_comm] at hsm
        exact hsm
      change u 1 * ((χ₂ g : k) - (χ₁ g : k)) = u ((χ₂ g : k) * 1) - (χ₁ g : k) * u 1
      rw [mul_one, hu (χ₂ g : k)]
      ring)

/-- Evaluation of `charExtOneEquivExtOne` on `charExtOneClass`. -/
@[simp]
lemma charExtOneEquivExtOne_apply {χ₁ χ₂ : G →* kˣ} (c : CharExtCocycle k G χ₁ χ₂) :
    charExtOneEquivExtOne χ₁ χ₂ (charExtOneClass c) = extOneClass (charToExtCocycle χ₁ χ₂ c) :=
  rfl

/-- Upper-triangular $2 \times 2$ matrix attached to $c$ (`\label{def:be-char-upper-tri}`). -/
def charUpperTriMat {χ₁ χ₂ : G →* kˣ} (c : CharExtCocycle k G χ₁ χ₂) (g : G) :
    Matrix (Fin 2) (Fin 2) k := Matrix.of ![![(χ₁ g : k), c.1 g], ![0, (χ₂ g : k)]]

/-- Multiplicativity of `charUpperTriMat`. -/
lemma charUpperTriMat_mul {χ₁ χ₂ : G →* kˣ} (c : CharExtCocycle k G χ₁ χ₂) (g h : G) :
    charUpperTriMat c (g * h) = charUpperTriMat c g * charUpperTriMat c h := by
  rw [charUpperTriMat, charUpperTriMat, charUpperTriMat, Matrix.mul_fin_two]
  simp [map_mul, c.2 g h]

/-- Identity property of `charUpperTriMat`. -/
@[simp]
lemma charUpperTriMat_one {χ₁ χ₂ : G →* kˣ} (c : CharExtCocycle k G χ₁ χ₂) :
    charUpperTriMat c 1 = 1 := by simp [charUpperTriMat, Matrix.one_fin_two]

/-- Upper-triangular representation $G \to \mathrm{GL}_2(k)$ (`\label{def:be-char-upper-tri}`). -/
def charUpperTriRep {χ₁ χ₂ : G →* kˣ} (c : CharExtCocycle k G χ₁ χ₂) :
    G →* Matrix.GeneralLinearGroup (Fin 2) k where
  toFun g :=
    { val := charUpperTriMat c g
      inv := charUpperTriMat c g⁻¹
      val_inv := by rw [← charUpperTriMat_mul, mul_inv_cancel, charUpperTriMat_one]
      inv_val := by rw [← charUpperTriMat_mul, inv_mul_cancel, charUpperTriMat_one] }
  map_one' := Units.ext (charUpperTriMat_one c)
  map_mul' g h := Units.ext (charUpperTriMat_mul c g h)

/-- Underlying matrix of `charUpperTriRep`. -/
@[simp]
lemma coe_charUpperTriRep {χ₁ χ₂ : G →* kˣ} (c : CharExtCocycle k G χ₁ χ₂) (g : G) :
    (charUpperTriRep c g : Matrix (Fin 2) (Fin 2) k) = charUpperTriMat c g := rfl

/-- Twisted restriction $\ker(\chi_1 \chi_2^{-1}) \to k$, $g \mapsto c(g) \chi_2(g)^{-1}$
(`\label{def:be-char-upper-tri}`). -/
def charTwistRestrict {χ₁ χ₂ : G →* kˣ} (c : CharExtCocycle k G χ₁ χ₂) :
    Additive (MonoidHom.ker (χ₁ * χ₂⁻¹)) →+ k where
  toFun g := c.1 (Additive.toMul g).1 * (↑(χ₂ (Additive.toMul g).1)⁻¹ : k)
  map_zero' := by
    change c.1 1 * (↑(χ₂ 1)⁻¹ : k) = 0
    simp
  map_add' g h := by
    let g₀ := (Additive.toMul g).1
    let h₀ := (Additive.toMul h).1
    have hg_eq : ((χ₁ * χ₂⁻¹) g₀ : k) = 1 := congrArg Units.val (Additive.toMul g).2
    change c.1 (g₀ * h₀) * (↑(χ₂ (g₀ * h₀))⁻¹ : k) =
      c.1 g₀ * (↑(χ₂ g₀)⁻¹ : k) + c.1 h₀ * (↑(χ₂ h₀)⁻¹ : k)
    rw [charTwistFn_mul c g₀ h₀, hg_eq, one_mul, add_comm]

/-- Pointwise evaluation formula for `charTwistRestrict`. -/
@[simp]
lemma charTwistRestrict_apply {χ₁ χ₂ : G →* kˣ} (c : CharExtCocycle k G χ₁ χ₂)
    (g : Additive (MonoidHom.ker (χ₁ * χ₂⁻¹))) :
    charTwistRestrict c g = c.1 (Additive.toMul g).1 * (↑(χ₂ (Additive.toMul g).1)⁻¹ : k) := rfl

end CharacterExtensions

section GroupCohomologyBridge

universe u
variable {k G : Type u} [CommRing k] [Group G]

/-- Bundled $1$-dimensional `Rep k G` carrying $\chi_1 \chi_2^{-1}$
(`\label{thm:be-char-h1-bridge}`). -/
abbrev charTwistRep (χ₁ χ₂ : G →* kˣ) : Rep k G := Rep.of (charLinRep (χ₁ * χ₂⁻¹))

/-- Canonical $k$-linear isomorphism `CharExtOneSpace k G χ₁ χ₂ ≃ₗ[k] H¹(G, k(χ₁ χ₂⁻¹))`
(`\label{thm:be-char-h1-bridge}`). -/
noncomputable def charExtOneEquivH1 (χ₁ χ₂ : G →* kˣ) :
    CharExtOneSpace k G χ₁ χ₂ ≃ₗ[k] (groupCohomology.H1 (charTwistRep χ₁ χ₂)) := by
  let A := charTwistRep χ₁ χ₂
  let toZ1 : CharExtCocycle k G χ₁ χ₂ →ₗ[k] groupCohomology.cocycles₁ A :=
    { toFun := fun c ↦
        ⟨fun g ↦ c.1 g * (↑(χ₂ g)⁻¹ : k),
          (groupCohomology.mem_cocycles₁_iff (A := A) _).mpr (charTwistFn_mul c)⟩
      map_add' := fun c₁ c₂ ↦ by
        ext g
        exact add_mul (c₁.1 g) (c₂.1 g) _
      map_smul' := fun r c ↦ by
        ext g
        exact mul_assoc r (c.1 g) _ }
  let fromZ1 : groupCohomology.cocycles₁ A →ₗ[k] CharExtCocycle k G χ₁ χ₂ :=
    { toFun := fun f ↦
        ⟨fun g ↦ (f.1 g : k) * (χ₂ g : k), fun g h ↦ by
          have hf := (groupCohomology.mem_cocycles₁_iff (A := A) f).mp f.2 g h
          change (f.1 (g * h) : k) = ((χ₁ * χ₂⁻¹) g : k) * (f.1 h : k) + (f.1 g : k) at hf
          dsimp only
          have hg_inv : (↑(χ₂ g)⁻¹ : k) * (χ₂ g : k) = 1 := Units.inv_mul (χ₂ g)
          rw [hf, map_mul, Units.val_mul, MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul]
          linear_combination (χ₁ g : k) * ((f.1 h : k) * (χ₂ h : k)) * hg_inv⟩
      map_add' := fun f₁ f₂ ↦ Subtype.ext (funext fun g ↦ add_mul (f₁.1 g : k) (f₂.1 g : k) _)
      map_smul' := fun r f ↦ Subtype.ext (funext fun g ↦ mul_assoc r (f.1 g : k) _) }
  let composite : CharExtCocycle k G χ₁ χ₂ →ₗ[k] (groupCohomology.H1 A) :=
    (groupCohomology.H1π A).hom.comp toZ1
  have hker : LinearMap.ker composite = CharExtCoboundary k G χ₁ χ₂ := by
    ext c
    simp only [LinearMap.mem_ker, composite, LinearMap.comp_apply]
    change groupCohomology.H1π A (toZ1 c) = 0 ↔ c ∈ CharExtCoboundary k G χ₁ χ₂
    rw [groupCohomology.H1π_eq_zero_iff]
    simp only [groupCohomology.coboundaries₁, LinearMap.mem_range, CharExtCoboundary]
    constructor
    · rintro ⟨a, ha⟩
      let a₀ : k := a
      refine ⟨-a₀, Subtype.ext (funext fun g ↦ ?_)⟩
      have hag := congrArg (· * (χ₂ g : k)) (congrFun ha g)
      change (((χ₁ * χ₂⁻¹) g : k) * a₀ - a₀) * (χ₂ g : k) =
        (c.1 g * (↑(χ₂ g)⁻¹ : k)) * (χ₂ g : k) at hag
      have hinv1 : (c.1 g * (↑(χ₂ g)⁻¹ : k)) * (χ₂ g : k) = c.1 g := by
        rw [mul_assoc, Units.inv_mul, mul_one]
      have hinv2 : (((χ₁ * χ₂⁻¹) g : k) * a₀ - a₀) * (χ₂ g : k) =
          (-a₀) * ((χ₂ g : k) - (χ₁ g : k)) := by
        rw [MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul]
        have hgi : (↑(χ₂ g)⁻¹ : k) * (χ₂ g : k) = 1 := Units.inv_mul (χ₂ g)
        linear_combination (χ₁ g : k) * a₀ * hgi
      rwa [hinv1, hinv2] at hag
    · rintro ⟨a, rfl⟩
      let b : A := (-a : k)
      refine ⟨b, funext fun g ↦ ?_⟩
      change ((χ₁ * χ₂⁻¹) g : k) * (-a) - (-a) =
        a * ((χ₂ g : k) - (χ₁ g : k)) * (↑(χ₂ g)⁻¹ : k)
      rw [MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul]
      have hinv : (χ₂ g : k) * (↑(χ₂ g)⁻¹ : k) = 1 := Units.mul_inv (χ₂ g)
      linear_combination -a * hinv
  have hsurj : Function.Surjective composite := fun y ↦
    groupCohomology.H1_induction_on y fun f ↦
      ⟨fromZ1 f, by
        have hfg : toZ1 (fromZ1 f) = f := by
          ext g
          change (f.1 g : k) * (χ₂ g : k) * (↑(χ₂ g)⁻¹ : k) = f.1 g
          rw [mul_assoc, Units.mul_inv, mul_one]
        simp only [composite, LinearMap.comp_apply, hfg]⟩
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans
    (LinearMap.quotKerEquivOfSurjective composite hsurj)

/-- Canonical $k$-linear isomorphism `ExtOneSpace ≃ₗ[k] H¹(G, k(χ₁ χ₂⁻¹))`
(`\label{thm:be-char-h1-bridge}`). -/
noncomputable def extOneEquivH1 (χ₁ χ₂ : G →* kˣ) :
    ExtOneSpace k G (charLinRep χ₁) (charLinRep χ₂) ≃ₗ[k]
      (groupCohomology.H1 (charTwistRep χ₁ χ₂)) :=
  (charExtOneEquivExtOne χ₁ χ₂).symm.trans (charExtOneEquivH1 χ₁ χ₂)

end GroupCohomologyBridge

section CharacterFieldCriteria

/-- Explicit $2 \times 2$ identity matrix of `1 : GL (Fin 2) R`. -/
lemma coe_one_gl_fin_two {R : Type*} [CommRing R] :
    ((1 : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      Matrix.of ![![1, 0], ![0, 1]] := by
  ext i j
  fin_cases i
  · fin_cases j
    · rfl
    · rfl
  · fin_cases j
    · rfl
    · rfl

variable {k G : Type*} [Field k] [Group G]

/-- Over a field $k$, `charExtOneClass c ≠ 0` iff `charUpperTriRep c` has no common eigenvector
$v \in k^2$ with $v_1 \ne 0$ (`\label{thm:be-char-nonsemisimple-sah}`). -/
theorem charExtOneClass_ne_zero_iff_no_compl_eigenvector {χ₁ χ₂ : G →* kˣ}
    (c : CharExtCocycle k G χ₁ χ₂) :
    charExtOneClass c ≠ 0 ↔
      ¬ ∃ (v : Fin 2 → k) (μ : G → k),
          v 1 ≠ 0 ∧ ∀ g : G, (charUpperTriMat c g).mulVec v = μ g • v := by
  refine not_iff_not.mpr ?_
  rw [charExtOneClass_eq_zero_iff]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨![a, 1], fun g ↦ (χ₂ g : k), one_ne_zero, fun g ↦ ?_⟩
    ext i
    fin_cases i
    · simp only [Fin.isValue, Fin.zero_eta, Matrix.mulVec, charUpperTriMat, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one,
        dotProduct, Fin.sum_univ_two, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
      change (χ₁ g : k) * a + a * ((χ₂ g : k) - (χ₁ g : k)) * 1 = (χ₂ g : k) * a
      ring
    · simp [Matrix.mulVec, charUpperTriMat, dotProduct, Fin.sum_univ_two]
  · rintro ⟨v, μ, hv1, heig⟩
    refine ⟨v 0 * (v 1)⁻¹, Subtype.ext (funext fun g ↦ ?_)⟩
    have h1 := congrFun (heig g) 1
    simp only [Matrix.mulVec, charUpperTriMat, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.empty_val',
      Matrix.cons_val_fin_one, Matrix.cons_val_one, zero_mul, zero_add, Pi.smul_apply,
      smul_eq_mul] at h1
    have hμ : μ g = (χ₂ g : k) := mul_right_cancel₀ hv1 h1.symm
    have h0 := congrFun (heig g) 0
    simp only [Matrix.mulVec, charUpperTriMat, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.empty_val',
      Matrix.cons_val_fin_one, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, hμ] at h0
    have hcv : c.1 g * v 1 = v 0 * ((χ₂ g : k) - (χ₁ g : k)) := by linear_combination h0
    have h1v : v 1 * (v 1)⁻¹ = 1 := mul_inv_cancel₀ hv1
    change v 0 * (v 1)⁻¹ * ((χ₂ g : k) - (χ₁ g : k)) = c.1 g
    linear_combination -(v 1)⁻¹ * hcv + c.1 g * h1v

private lemma exists_ratio_sub_one_ne_zero {χ₁ χ₂ : G →* kˣ} (hχ : χ₁ ≠ χ₂) :
    ∃ h₀ : G, ((χ₁ * χ₂⁻¹) h₀ : k) - 1 ≠ 0 := by
  by_contra h_all
  push Not at h_all
  apply hχ
  refine MonoidHom.ext fun g ↦ ?_
  have hgu : χ₁ g * (χ₂ g)⁻¹ = 1 := Units.ext (sub_eq_zero.mp (h_all g))
  have hmul : χ₁ g * (χ₂ g)⁻¹ * χ₂ g = 1 * χ₂ g := congrArg (· * χ₂ g) hgu
  simpa [inv_mul_cancel_right] using hmul

/-- **Sah's Lemma for Distinct Characters** (`\label{thm:be-char-nonsemisimple-sah}`). -/
theorem charExtOneClass_ne_zero_iff_charTwistRestrict_ne_zero {χ₁ χ₂ : G →* kˣ}
    (hχ : χ₁ ≠ χ₂) (c : CharExtCocycle k G χ₁ χ₂) :
    charExtOneClass c ≠ 0 ↔ charTwistRestrict c ≠ 0 := by
  refine not_iff_not.mpr ?_
  rw [charExtOneClass_eq_zero_iff]
  constructor
  · rintro ⟨a, rfl⟩
    ext g
    let g₀ := (Additive.toMul g).1
    have hgu : χ₁ g₀ * (χ₂ g₀)⁻¹ = 1 := (Additive.toMul g).2
    have hmul : χ₁ g₀ * (χ₂ g₀)⁻¹ * χ₂ g₀ = 1 * χ₂ g₀ := congrArg (· * χ₂ g₀) hgu
    have hχ_eq : χ₁ g₀ = χ₂ g₀ := by simpa [inv_mul_cancel_right] using hmul
    change a * ((χ₂ g₀ : k) - (χ₁ g₀ : k)) * (↑(χ₂ g₀)⁻¹ : k) = 0
    rw [hχ_eq, sub_self, mul_zero, zero_mul]
  · intro hzero
    let ψ : G →* kˣ := χ₁ * χ₂⁻¹
    let f : G → k := fun g ↦ c.1 g * (↑(χ₂ g)⁻¹ : k)
    have hf_ker : ∀ n : G, n ∈ ψ.ker → f n = 0 := fun n hn ↦
      DFunLike.congr_fun hzero (Additive.ofMul ⟨n, hn⟩)
    have hf_comm : ∀ g h : G, f (g * h) = f (h * g) := fun g h ↦ by
      let n : G := (h * g)⁻¹ * (g * h)
      have hn : n ∈ ψ.ker := by
        rw [MonoidHom.mem_ker]
        simp only [n, map_mul, map_inv]
        calc
          (ψ g)⁻¹ * (ψ h)⁻¹ * (ψ g * ψ h) = ((ψ h)⁻¹ * ψ h) * ((ψ g)⁻¹ * ψ g) := by ac_rfl
          _ = 1 := by rw [inv_mul_cancel, inv_mul_cancel, mul_one]
      rw [(mul_inv_cancel_left (h * g) (g * h)).symm]
      dsimp only [f]
      rw [charTwistFn_mul c (h * g) n]
      change (ψ (h * g) : k) * f n + f (h * g) = f (h * g)
      rw [hf_ker n hn, mul_zero, zero_add]
    obtain ⟨h₀, hh₀⟩ := exists_ratio_sub_one_ne_zero hχ
    let a : k := -f h₀ * ((ψ h₀ : k) - 1)⁻¹
    refine ⟨a, Subtype.ext (funext fun g ↦ ?_)⟩
    have hrel : ((ψ g : k) - 1) * f h₀ = ((ψ h₀ : k) - 1) * f g := by
      have hc := hf_comm g h₀
      dsimp only [f] at hc
      rw [charTwistFn_mul c g h₀, charTwistFn_mul c h₀ g] at hc
      change (ψ g : k) * f h₀ + f g = (ψ h₀ : k) * f g + f h₀ at hc
      linear_combination hc
    have hfg : f g = ((ψ g : k) - 1) * (-a) := by
      have hdiv : f g = ((ψ g : k) - 1) * f h₀ * ((ψ h₀ : k) - 1)⁻¹ := by
        rw [hrel, mul_right_comm, mul_inv_cancel₀ hh₀, one_mul]
      rw [hdiv]
      simp only [a]
      ring
    have hcg : c.1 g = f g * (χ₂ g : k) := by
      simp only [f]
      rw [mul_assoc, Units.inv_mul, mul_one]
    change a * ((χ₂ g : k) - (χ₁ g : k)) = c.1 g
    rw [hcg, hfg]
    simp only [ψ, MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul]
    have hinv : (↑(χ₂ g)⁻¹ : k) * (χ₂ g : k) = 1 := Units.inv_mul (χ₂ g)
    linear_combination a * (χ₁ g : k) * hinv

private lemma map_commutator_eq_one {A : Type*} [CommGroup A] (χ : G →* A) (g h : G) :
    χ (g * h * g⁻¹ * h⁻¹) = 1 := by
  simp only [map_mul, map_inv]
  calc
    χ g * χ h * (χ g)⁻¹ * (χ h)⁻¹ = (χ g * (χ g)⁻¹) * (χ h * (χ h)⁻¹) := by ac_rfl
    _ = 1 := by rw [mul_inv_cancel, mul_inv_cancel, mul_one]

/-- Every commutator in the image of `charUpperTriRep c` is unipotent upper-triangular
(`\label{thm:be-char-metabelian-order-p}`). -/
theorem commutator_charUpperTriRep_mem_unipotent {χ₁ χ₂ : G →* kˣ}
    (c : CharExtCocycle k G χ₁ χ₂) (g h : G) :
    ∃ t : k,
      (charUpperTriRep c (g * h * g⁻¹ * h⁻¹) : Matrix (Fin 2) (Fin 2) k) =
        Matrix.of ![![1, t], ![0, 1]] := by
  refine ⟨c.1 (g * h * g⁻¹ * h⁻¹), ?_⟩
  rw [coe_charUpperTriRep, charUpperTriMat, map_commutator_eq_one χ₁ g h,
    map_commutator_eq_one χ₂ g h, Units.val_one (α := k)]

private lemma gl_unipotent_shear_pow (u : Matrix.GeneralLinearGroup (Fin 2) k) (t : k)
    (hu : (u : Matrix (Fin 2) (Fin 2) k) = Matrix.of ![![1, t], ![0, 1]]) (m : ℕ) :
    ((u ^ m : Matrix.GeneralLinearGroup (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) =
      Matrix.of ![![1, (m : k) * t], ![0, 1]] := by
  induction m with
  | zero =>
    rw [pow_zero, coe_one_gl_fin_two]
    simp
  | succ m ih =>
    rw [pow_succ, Units.val_mul, ih, hu, Matrix.mul_fin_two]
    congr 1
    ext i j
    fin_cases i
    · fin_cases j
      · simp
      · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.cons_val_one, Nat.cast_add,
          Nat.cast_one]
        ring
    · fin_cases j
      · simp
      · simp

/-- Non-abelian metabelian commutator shear when $\chi_1 \ne \chi_2$ and `[c] ≠ 0`
(`\label{thm:be-char-metabelian-order-p}`). -/
theorem exists_nontrivial_commutator_unipotent {χ₁ χ₂ : G →* kˣ}
    (hχ : χ₁ ≠ χ₂) (c : CharExtCocycle k G χ₁ χ₂) (hc : charExtOneClass c ≠ 0) :
    ∃ h₀ g : G,
      charUpperTriRep c (h₀ * g * h₀⁻¹ * g⁻¹) ≠ 1 ∧
        ∃ t : k, t ≠ 0 ∧
          (charUpperTriRep c (h₀ * g * h₀⁻¹ * g⁻¹) : Matrix (Fin 2) (Fin 2) k) =
            Matrix.of ![![1, t], ![0, 1]] := by
  have hres_ne : charTwistRestrict c ≠ 0 :=
    (charExtOneClass_ne_zero_iff_charTwistRestrict_ne_zero hχ c).mp hc
  have hex_g : ∃ g : MonoidHom.ker (χ₁ * χ₂⁻¹), charTwistRestrict c (Additive.ofMul g) ≠ 0 := by
    by_contra h_all
    push Not at h_all
    exact hres_ne (AddMonoidHom.ext fun x ↦ h_all (Additive.toMul x))
  obtain ⟨⟨g, hg_ker⟩, htg⟩ := hex_g
  let ψ : G →* kˣ := χ₁ * χ₂⁻¹
  obtain ⟨h₀, hh₀⟩ := exists_ratio_sub_one_ne_zero hχ
  have hψg_one : ψ g = 1 := MonoidHom.mem_ker.mp hg_ker
  have hγ_ker : h₀ * g * h₀⁻¹ * g⁻¹ ∈ ψ.ker :=
    MonoidHom.mem_ker.mpr (map_commutator_eq_one ψ h₀ g)
  let f : G → k := fun x ↦ c.1 x * (↑(χ₂ x)⁻¹ : k)
  have hf_h₀_inv : (ψ h₀ : k) * f h₀⁻¹ + f h₀ = 0 := by
    have h1 := charTwistFn_mul c h₀ h₀⁻¹
    simp only [mul_inv_cancel, charExtCocycle_one, zero_mul] at h1
    exact h1.symm
  have hf_conj : f (h₀ * g * h₀⁻¹) = (ψ h₀ : k) * f g := by
    have h1 := charTwistFn_mul c h₀ (g * h₀⁻¹)
    have h2 := charTwistFn_mul c g h₀⁻¹
    have hψg : (ψ g : k) = 1 := congrArg Units.val hψg_one
    rw [mul_assoc]
    dsimp only [f]
    rw [h1, h2]
    change (ψ h₀ : k) * ((ψ g : k) * f h₀⁻¹ + f g) + f h₀ = (ψ h₀ : k) * f g
    rw [hψg, one_mul]
    linear_combination hf_h₀_inv
  have hf_γ : c.1 (h₀ * g * h₀⁻¹ * g⁻¹) = ((ψ h₀ : k) - 1) * f g := by
    have hχ₂_γ : χ₂ (h₀ * g * h₀⁻¹ * g⁻¹) = 1 := map_commutator_eq_one χ₂ h₀ g
    have hγ_eq : c.1 (h₀ * g * h₀⁻¹ * g⁻¹) = f (h₀ * g * h₀⁻¹ * g⁻¹) := by simp [f, hχ₂_γ]
    have hadd := (charTwistRestrict c).map_add
      (Additive.ofMul ⟨h₀ * g * h₀⁻¹ * g⁻¹, hγ_ker⟩) (Additive.ofMul ⟨g, hg_ker⟩)
    change f (h₀ * g * h₀⁻¹ * g⁻¹ * g) = f (h₀ * g * h₀⁻¹ * g⁻¹) + f g at hadd
    rw [inv_mul_cancel_right, hf_conj] at hadd
    rw [hγ_eq]
    linear_combination -hadd
  have hcγ_ne : c.1 (h₀ * g * h₀⁻¹ * g⁻¹) ≠ 0 := by
    rw [hf_γ]
    exact mul_ne_zero hh₀ htg
  have hmat :
      (charUpperTriRep c (h₀ * g * h₀⁻¹ * g⁻¹) : Matrix (Fin 2) (Fin 2) k) =
        Matrix.of ![![1, c.1 (h₀ * g * h₀⁻¹ * g⁻¹)], ![0, 1]] := by
    rw [coe_charUpperTriRep, charUpperTriMat, map_commutator_eq_one χ₁ h₀ g,
      map_commutator_eq_one χ₂ h₀ g, Units.val_one (α := k)]
  refine ⟨h₀, g, ?_, c.1 (h₀ * g * h₀⁻¹ * g⁻¹), hcγ_ne, hmat⟩
  intro h_eq_one
  have h01 :=
    congrArg (fun M : Matrix.GeneralLinearGroup (Fin 2) k ↦ (M : Matrix (Fin 2) (Fin 2) k) 0 1)
      h_eq_one
  rw [hmat, coe_one_gl_fin_two] at h01
  exact hcγ_ne h01

/-- Commutator element of exact multiplicative order $p = \mathrm{char}(k)$
(`\label{thm:be-char-metabelian-order-p}`). -/
theorem exists_commutator_orderOf_eq_char {p : ℕ} [Fact (Nat.Prime p)] [CharP k p]
    {χ₁ χ₂ : G →* kˣ} (hχ : χ₁ ≠ χ₂) (c : CharExtCocycle k G χ₁ χ₂)
    (hc : charExtOneClass c ≠ 0) :
    ∃ h₀ g : G, orderOf (charUpperTriRep c (h₀ * g * h₀⁻¹ * g⁻¹)) = p := by
  obtain ⟨h₀, g, hne1, t, _, hmat⟩ := exists_nontrivial_commutator_unipotent hχ c hc
  refine ⟨h₀, g, orderOf_eq_prime ?_ hne1⟩
  refine Units.ext ?_
  have hpow := gl_unipotent_shear_pow (charUpperTriRep c (h₀ * g * h₀⁻¹ * g⁻¹)) t hmat p
  rw [CharP.cast_eq_zero, zero_mul, ← coe_one_gl_fin_two (R := k)] at hpow
  exact hpow

end CharacterFieldCriteria

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- Additive shear cocycle on `Multiplicative (ZMod p)` (`\label{ex:be-witnesses}`). -/
def shearCharCocycleModP (p : ℕ) [Fact (Nat.Prime p)] :
    CharExtCocycle (ZMod p) (Multiplicative (ZMod p)) 1 1 :=
  ⟨fun g ↦ Multiplicative.toAdd g, fun g h ↦ by
    simp only [MonoidHom.one_apply, Units.val_one, one_mul, mul_one, toAdd_mul]
    exact add_comm _ _⟩

/-- Non-vanishing of `shearCharCocycleModP` (`\label{ex:be-witnesses}`). -/
theorem charExtOneClass_shearModP_ne_zero (p : ℕ) [Fact (Nat.Prime p)] :
    charExtOneClass (shearCharCocycleModP p) ≠ 0 ∧
      extOneClass (charToExtCocycle (1 : Multiplicative (ZMod p) →* (ZMod p)ˣ) 1
        (shearCharCocycleModP p)) ≠ 0 := by
  have hc : charExtOneClass (shearCharCocycleModP p) ≠ 0 := by
    rw [Ne, charExtOneClass_eq_zero_iff]
    rintro ⟨a, ha⟩
    have h1 := congrFun (congrArg Subtype.val ha) (Multiplicative.ofAdd (1 : ZMod p))
    simp only [charExtCoboundaryMap_apply, MonoidHom.one_apply, sub_self, mul_zero,
      shearCharCocycleModP, toAdd_ofAdd] at h1
    exact one_ne_zero h1.symm
  exact ⟨hc, fun h0 ↦ hc ((charExtOneEquivExtOne 1 1).map_eq_zero_iff.mp h0)⟩

/-- Additive shear cocycle on `Multiplicative ℤ` over `ℚ` (`\label{ex:be-witnesses}`). -/
def shearCharCocycleInt : CharExtCocycle ℚ (Multiplicative ℤ) 1 1 :=
  ⟨fun g ↦ ((Multiplicative.toAdd g : ℤ) : ℚ), fun g h ↦ by
    change (((Multiplicative.toAdd (g * h) : ℤ) : ℚ)) =
      1 * ((Multiplicative.toAdd h : ℤ) : ℚ) + ((Multiplicative.toAdd g : ℤ) : ℚ) * 1
    rw [toAdd_mul, Int.cast_add]
    ring⟩

/-- Non-vanishing of `shearCharCocycleInt` in both `CharExtOneSpace` and `ExtOneSpace`
(`\label{ex:be-witnesses}`). -/
theorem charExtOneClass_shearInt_ne_zero :
    charExtOneClass shearCharCocycleInt ≠ 0 ∧
      extOneClass (charToExtCocycle (1 : Multiplicative ℤ →* ℚˣ) 1 shearCharCocycleInt) ≠ 0 := by
  have hc : charExtOneClass shearCharCocycleInt ≠ 0 := by
    rw [Ne, charExtOneClass_eq_zero_iff]
    rintro ⟨a, ha⟩
    have h1 := congrFun (congrArg Subtype.val ha) (Multiplicative.ofAdd (1 : ℤ))
    change a * (1 - 1) = (1 : ℚ) at h1
    rw [sub_self, mul_zero] at h1
    exact zero_ne_one h1
  exact ⟨hc, fun h0 ↦ hc ((charExtOneEquivExtOne 1 1).map_eq_zero_iff.mp h0)⟩

/-- Upper-triangular Borel subgroup of $\mathrm{GL}_2(k)$ (`\label{ex:be-witnesses}`). -/
def borelSubgroup (k : Type*) [Field k] : Subgroup (Matrix.GeneralLinearGroup (Fin 2) k) where
  carrier := { g | (g : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 }
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    have ha0 : (a : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 := ha
    have hb0 : (b : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 := hb
    change ((a : Matrix (Fin 2) (Fin 2) k) * (b : Matrix (Fin 2) (Fin 2) k)) 1 0 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, ha0, hb0, zero_mul, mul_zero, add_zero]
  inv_mem' {g} hg := by
    have hg0 : (g : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 := hg
    let gi : Matrix.GeneralLinearGroup (Fin 2) k := g⁻¹
    have hmul :
        (g : Matrix (Fin 2) (Fin 2) k) * (gi : Matrix (Fin 2) (Fin 2) k) =
          Matrix.of ![![1, 0], ![0, 1]] := by
      rw [← Units.val_mul, mul_inv_cancel, coe_one_gl_fin_two]
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) k ↦ M 1 0) hmul
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hg0, zero_mul, zero_add, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.empty_val',
      Matrix.cons_val_fin_one, Matrix.cons_val_one] at h10
    have h11_ne : (g : Matrix (Fin 2) (Fin 2) k) 1 1 ≠ 0 := fun h0 ↦ by
      have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) k ↦ M 1 1) hmul
      simp only [Matrix.mul_apply, Fin.sum_univ_two, hg0, h0, zero_mul, add_zero, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one,
        Matrix.cons_val_one] at h11
      exact one_ne_zero h11.symm
    exact (mul_eq_zero.mp h10).resolve_left h11_ne

/-- Membership criterion for `borelSubgroup`. -/
@[simp]
lemma mem_borelSubgroup_iff {k : Type*} [Field k] {g : Matrix.GeneralLinearGroup (Fin 2) k} :
    g ∈ borelSubgroup k ↔ (g : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 := Iff.rfl

/-- Top-left diagonal character of `borelSubgroup k` (`\label{ex:be-witnesses}`). -/
def borelChar₀ {k : Type*} [Field k] : borelSubgroup k →* kˣ where
  toFun g :=
    { val := (g.1 : Matrix (Fin 2) (Fin 2) k) 0 0
      inv := ((g⁻¹).1 : Matrix (Fin 2) (Fin 2) k) 0 0
      val_inv := by
        have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) k ↦ M 0 0) (Units.val_mul g.1 (g⁻¹).1)
        have h1 : g.1 * (g⁻¹).1 = 1 := mul_inv_cancel g.1
        have hgi0 : ((g⁻¹).1 : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 := (g⁻¹).2
        rw [h1, coe_one_gl_fin_two] at h
        simp only [Matrix.mul_apply, Fin.sum_univ_two, hgi0, mul_zero, add_zero, Fin.isValue,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.empty_val',
          Matrix.cons_val_fin_one] at h
        exact h.symm
      inv_val := by
        have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) k ↦ M 0 0) (Units.val_mul (g⁻¹).1 g.1)
        have h1 : (g⁻¹).1 * g.1 = 1 := inv_mul_cancel g.1
        have hg0 : (g.1 : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 := g.2
        rw [h1, coe_one_gl_fin_two] at h
        simp only [Matrix.mul_apply, Fin.sum_univ_two, hg0, mul_zero, add_zero, Fin.isValue,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.empty_val',
          Matrix.cons_val_fin_one] at h
        exact h.symm }
  map_one' := Units.ext rfl
  map_mul' a b := Units.ext (by
    have hb0 : (b.1 : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 := b.2
    change ((a.1 : Matrix (Fin 2) (Fin 2) k) * (b.1 : Matrix (Fin 2) (Fin 2) k)) 0 0 =
      (a.1 : Matrix (Fin 2) (Fin 2) k) 0 0 * (b.1 : Matrix (Fin 2) (Fin 2) k) 0 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, hb0, mul_zero, add_zero])

/-- Bottom-right diagonal character of `borelSubgroup k` (`\label{ex:be-witnesses}`). -/
def borelChar₁ {k : Type*} [Field k] : borelSubgroup k →* kˣ where
  toFun g :=
    { val := (g.1 : Matrix (Fin 2) (Fin 2) k) 1 1
      inv := ((g⁻¹).1 : Matrix (Fin 2) (Fin 2) k) 1 1
      val_inv := by
        have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) k ↦ M 1 1) (Units.val_mul g.1 (g⁻¹).1)
        have h1 : g.1 * (g⁻¹).1 = 1 := mul_inv_cancel g.1
        have hg0 : (g.1 : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 := g.2
        rw [h1, coe_one_gl_fin_two] at h
        simp only [Matrix.mul_apply, Fin.sum_univ_two, hg0, zero_mul, zero_add, Fin.isValue,
          Matrix.of_apply, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one,
          Matrix.cons_val_one] at h
        exact h.symm
      inv_val := by
        have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) k ↦ M 1 1) (Units.val_mul (g⁻¹).1 g.1)
        have h1 : (g⁻¹).1 * g.1 = 1 := inv_mul_cancel g.1
        have hgi0 : ((g⁻¹).1 : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 := (g⁻¹).2
        rw [h1, coe_one_gl_fin_two] at h
        simp only [Matrix.mul_apply, Fin.sum_univ_two, hgi0, zero_mul, zero_add, Fin.isValue,
          Matrix.of_apply, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one,
          Matrix.cons_val_one] at h
        exact h.symm }
  map_one' := Units.ext rfl
  map_mul' a b := Units.ext (by
    have ha0 : (a.1 : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 := a.2
    change ((a.1 : Matrix (Fin 2) (Fin 2) k) * (b.1 : Matrix (Fin 2) (Fin 2) k)) 1 1 =
      (a.1 : Matrix (Fin 2) (Fin 2) k) 1 1 * (b.1 : Matrix (Fin 2) (Fin 2) k) 1 1
    rw [Matrix.mul_apply, Fin.sum_univ_two, ha0, zero_mul, zero_add])

/-- Canonical off-diagonal cocycle on `borelSubgroup k` (`\label{ex:be-witnesses}`). -/
def borelCharCocycle (k : Type*) [Field k] :
    CharExtCocycle k (borelSubgroup k) borelChar₀ borelChar₁ :=
  ⟨fun g ↦ (g.1 : Matrix (Fin 2) (Fin 2) k) 0 1, fun a b ↦ by
    change ((a.1 : Matrix (Fin 2) (Fin 2) k) * (b.1 : Matrix (Fin 2) (Fin 2) k)) 0 1 = _
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    rfl⟩

local instance instFactPrimeFiveBorel : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Non-vacuity witness on `borelSubgroup (ZMod 5)` (`\label{ex:be-witnesses}`). -/
theorem borelFive_nonvacuous_witness :
    (borelChar₀ (k := ZMod 5)) ≠ borelChar₁ ∧
      charExtOneClass (borelCharCocycle (ZMod 5)) ≠ 0 ∧
      charTwistRestrict (borelCharCocycle (ZMod 5)) ≠ 0 ∧
      ∃ h₀ g : borelSubgroup (ZMod 5),
        orderOf (charUpperTriRep (borelCharCocycle (ZMod 5)) (h₀ * g * h₀⁻¹ * g⁻¹)) = 5 := by
  have hχ : (borelChar₀ (k := ZMod 5)) ≠ borelChar₁ := fun heq ↦ by
    let d : Matrix.GeneralLinearGroup (Fin 2) (ZMod 5) :=
      ⟨Matrix.of ![![2, 0], ![0, 1]], Matrix.of ![![3, 0], ![0, 1]], by decide, by decide⟩
    have hval := congrArg Units.val (DFunLike.congr_fun heq ⟨d, rfl⟩)
    change (2 : ZMod 5) = 1 at hval
    revert hval
    decide
  have hc : charExtOneClass (borelCharCocycle (ZMod 5)) ≠ 0 := by
    rw [Ne, charExtOneClass_eq_zero_iff]
    rintro ⟨a, ha⟩
    let u : Matrix.GeneralLinearGroup (Fin 2) (ZMod 5) :=
      ⟨Matrix.of ![![1, 1], ![0, 1]], Matrix.of ![![1, -1], ![0, 1]], by decide, by decide⟩
    have hval := congrFun (congrArg Subtype.val ha) ⟨u, rfl⟩
    change a * ((1 : ZMod 5) - 1) = 1 at hval
    rw [sub_self, mul_zero] at hval
    exact zero_ne_one hval
  have hres : charTwistRestrict (borelCharCocycle (ZMod 5)) ≠ 0 :=
    (charExtOneClass_ne_zero_iff_charTwistRestrict_ne_zero hχ (borelCharCocycle (ZMod 5))).mp hc
  exact ⟨hχ, hc, hres, exists_commutator_orderOf_eq_char hχ (borelCharCocycle (ZMod 5)) hc⟩

end ConcreteWitnesses

end ModularityLifting.RibetLattice.BlockExtension
