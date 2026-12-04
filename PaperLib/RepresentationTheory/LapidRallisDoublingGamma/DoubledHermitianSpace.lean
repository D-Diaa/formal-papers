module

public import PaperLib.RepresentationTheory.ClassicalGroups.WittTower
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Doubled Hermitian Spaces, Siegel Parabolics, and Hermitian Adjoints

Establishes the algebraic geometry of the unitary doubling space $(W^\square, H^\square) =
(W, H) \oplus (W, -H)$ over a commutative ring or field $E$ with involution $\sigma$: complete
Lagrangian polarization $W^\square = W^\Delta \oplus W^\nabla$, the doubling embedding
$\iota : U(W) \times U(W) \hookrightarrow U(W^\square)$, the Siegel parabolic subgroup
$P(W^\square) = M(W^\square) \ltimes N(W^\square)$, intersection theorems
$P(W^\square) \cap \iota(U(W) \times U(W)) = \iota(\Delta U(W))$, the Siegel Weyl involution
$w_0 = \iota(1, -1)$, finite-dimensional Hermitian adjoints $a^*$, Levi conjugation on the
Siegel unipotent radical, and the determinant norm identities $\det(a^*) = \sigma(\det a)$ and
$\det(g)\sigma(\det g) = 1$, proved strictly under standard Lean axioms.

## Main declarations

* `UnitaryDoubling.UnitaryGroup`, `UnitaryDoubling.IsNondegenerateHermitian`,
  `UnitaryDoubling.doubledHermitianForm`, `UnitaryDoubling.diagLagrangian`,
  `UnitaryDoubling.antiDiagLagrangian`, `UnitaryDoubling.polarizationEquiv`,
  `UnitaryDoubling.isCompl_diag_antiDiag`.
* `UnitaryDoubling.doublingEmbed`, `UnitaryDoubling.doublingLeftEmbed`,
  `UnitaryDoubling.doublingDiagEmbed`, `UnitaryDoubling.siegelParabolic`,
  `UnitaryDoubling.doublingEmbed_mem_siegelParabolic_iff`,
  `UnitaryDoubling.siegelLeviProj`, `UnitaryDoubling.siegelUnipotent`,
  `UnitaryDoubling.siegelLevi`, `UnitaryDoubling.unitaryNegOne`,
  `UnitaryDoubling.siegelWeylElem`, `UnitaryDoubling.siegelUnipotentEmbed`.
* `UnitaryDoubling.hermitianAdjoint`, `UnitaryDoubling.det_hermitianAdjoint`,
  `UnitaryDoubling.det_unitary_mul_sigma_eq_one`, `UnitaryDoubling.siegelLeviEmbed`,
  `UnitaryDoubling.det_conjInv_eq`.
-/

public section

namespace UnitaryDoubling

open ClassicalGroups.WittTower

/-! ### 1. Doubled Hermitian Space and Complete Polarization -/

section DoubledSpace

universe u v

variable {E : Type u} [CommRing E] {W : Type v} [AddCommGroup W] [Module E W]

/-- Abbreviation for the unitary isometry group $U(W, H)$ of a $\sigma$-Hermitian form $H$. -/
abbrev UnitaryGroup (σ : E ≃+* E) (H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E) :
    Subgroup (W ≃ₗ[E] W) :=
  HermitianIsometryGroup σ H

/-- Nondegeneracy of a $\sigma$-sesquilinear form $H$ on $W$: the left radical is trivial. -/
@[expose] def IsNondegenerateHermitian (σ : E ≃+* E) (H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E) : Prop :=
  ∀ x : W, (∀ y : W, H x y = 0) → x = 0

/-- Unfolding lemma for `IsNondegenerateHermitian`. -/
theorem isNondegenerateHermitian_iff (σ : E ≃+* E) (H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E) :
    IsNondegenerateHermitian σ H ↔ ∀ x : W, (∀ y : W, H x y = 0) → x = 0 := Iff.rfl

/-- Right nondegeneracy follows from left nondegeneracy for a $\sigma$-Hermitian form. -/
theorem IsNondegenerateHermitian.eq_zero_of_right {σ : E ≃+* E}
    {H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E} (hH : IsHermitianForm σ H)
    (hnd : IsNondegenerateHermitian σ H) {y : W} (hy : ∀ x : W, H x y = 0) : y = 0 :=
  hnd y fun x ↦ by rw [(isHermitianForm_iff σ H).mp hH x y, hy x, map_zero]

/-- The doubled $\sigma$-sesquilinear form $H^\square((x_1, x_2), (y_1, y_2)) = H(x_1, y_1) -
H(x_2, y_2)$ on $W^\square = W \times W$. -/
def doubledHermitianForm (σ : E ≃+* E) (H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E) :
    (W × W) →ₗ[E] (W × W) →ₛₗ[σ.toRingHom] E where
  toFun x :=
    { toFun := fun y ↦ H x.1 y.1 - H x.2 y.2
      map_add' := fun y₁ y₂ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
      map_smul' := fun a y ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd]
        rw [(H x.1).map_smulₛₗ, (H x.2).map_smulₛₗ]
        simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, smul_eq_mul]; ring }
  map_add' x₁ x₂ := by
    ext y
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add, map_add,
      LinearMap.add_apply]; ring
  map_smul' a x := by
    ext y
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Prod.smul_fst, Prod.smul_snd, map_smul,
      RingHom.id_apply, LinearMap.smul_apply, smul_eq_mul]; ring

/-- Evaluation of `doubledHermitianForm`. -/
@[grind =]
theorem doubledHermitianForm_apply (σ : E ≃+* E) (H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E)
    (x y : W × W) :
    doubledHermitianForm σ H x y = H x.1 y.1 - H x.2 y.2 := by rfl

/-- The doubled form $H^\square$ is $\sigma$-Hermitian whenever $H$ is $\sigma$-Hermitian. -/
theorem isHermitianForm_doubledHermitianForm {σ : E ≃+* E} {H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E}
    (hH : IsHermitianForm σ H) : IsHermitianForm σ (doubledHermitianForm σ H) := by
  rw [isHermitianForm_iff] at hH ⊢
  intro x y
  rw [doubledHermitianForm_apply, doubledHermitianForm_apply, map_sub, hH x.1 y.1, hH x.2 y.2]

/-- The doubled form $H^\square$ is nondegenerate whenever $H$ is nondegenerate. -/
theorem isNondegenerateHermitian_doubled {σ : E ≃+* E} {H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E}
    (hnd : IsNondegenerateHermitian σ H) :
    IsNondegenerateHermitian σ (doubledHermitianForm σ H) := by
  intro x hx
  ext
  · exact hnd x.1 fun y ↦ by
      have h := hx (y, 0)
      rw [doubledHermitianForm_apply, map_zero, sub_zero] at h
      exact h
  · exact hnd x.2 fun y ↦ by
      have h := hx (0, y)
      rw [doubledHermitianForm_apply, map_zero, zero_sub] at h
      exact neg_eq_zero.mp h

section ExplicitLagrangians

variable (E W)

/-- The diagonal maximal isotropic subspace
$W^\Delta = \{(w, w) \mid w \in W\} \subset W^\square$. -/
def diagLagrangian : Submodule E (W × W) where
  carrier := {p | p.1 = p.2}
  add_mem' {p q} hp hq := by
    change p.1 + q.1 = p.2 + q.2
    rw [hp, hq]
  zero_mem' := rfl
  smul_mem' c {p} hp := by
    change c • p.1 = c • p.2
    rw [hp]

/-- The anti-diagonal maximal isotropic subspace
$W^\nabla = \{(w, -w) \mid w \in W\} \subset W^\square$. -/
def antiDiagLagrangian : Submodule E (W × W) where
  carrier := {p | p.1 = -p.2}
  add_mem' {p q} hp hq := by
    change p.1 + q.1 = -(p.2 + q.2)
    rw [hp, hq, neg_add]
  zero_mem' := by simp
  smul_mem' c {p} hp := by
    change c • p.1 = -(c • p.2)
    rw [hp, smul_neg]

end ExplicitLagrangians

/-- Membership criterion for `diagLagrangian`. -/
@[simp, grind =]
theorem mem_diagLagrangian_iff {p : W × W} : p ∈ diagLagrangian E W ↔ p.1 = p.2 := by rfl

/-- Membership criterion for `antiDiagLagrangian`. -/
@[simp, grind =]
theorem mem_antiDiagLagrangian_iff {p : W × W} : p ∈ antiDiagLagrangian E W ↔ p.1 = -p.2 := by rfl

/-- $W^\Delta$ is totally isotropic for $H^\square$. -/
theorem doubledHermitianForm_eq_zero_of_mem_diag {σ : E ≃+* E} {H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E}
    {x y : W × W} (hx : x ∈ diagLagrangian E W) (hy : y ∈ diagLagrangian E W) :
    doubledHermitianForm σ H x y = 0 := by
  rw [doubledHermitianForm_apply, mem_diagLagrangian_iff.mp hx, mem_diagLagrangian_iff.mp hy,
    sub_self]

/-- $W^\nabla$ is totally isotropic for $H^\square$. -/
theorem doubledHermitianForm_eq_zero_of_mem_antiDiag {σ : E ≃+* E}
    {H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E} {x y : W × W}
    (hx : x ∈ antiDiagLagrangian E W) (hy : y ∈ antiDiagLagrangian E W) :
    doubledHermitianForm σ H x y = 0 := by
  rw [doubledHermitianForm_apply, mem_antiDiagLagrangian_iff.mp hx,
    mem_antiDiagLagrangian_iff.mp hy, map_neg, map_neg, LinearMap.neg_apply, neg_neg, sub_self]

/-- Pairing between $W^\Delta$ and $W^\nabla$ under $H^\square$. -/
theorem doubledHermitianForm_diag_antiDiag (σ : E ≃+* E) (H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E)
    (x y : W) :
    doubledHermitianForm σ H (x, x) (y, -y) = 2 * H x y := by
  rw [doubledHermitianForm_apply, map_neg, sub_neg_eq_add, two_mul]

/-- The polarization isomorphism $W \times W \xrightarrow{\sim} W^\square$ sending
$(u, v) \mapsto (u + v, u - v)$ when $2$ is a unit in $E$. -/
noncomputable def polarizationEquiv (h2 : IsUnit (2 : E)) : (W × W) ≃ₗ[E] (W × W) where
  toFun p := (p.1 + p.2, p.1 - p.2)
  invFun q := (h2.unit⁻¹.val • (q.1 + q.2), h2.unit⁻¹.val • (q.1 - q.2))
  map_add' p q := by ext <;> simp <;> abel
  map_smul' a p := by ext <;> simp [smul_add, smul_sub]
  left_inv p := by
    have h2' : h2.unit⁻¹.val * (2 : E) = 1 := h2.unit.inv_val
    ext
    · calc h2.unit⁻¹.val • (p.1 + p.2 + (p.1 - p.2))
          = h2.unit⁻¹.val • ((2 : E) • p.1) := by rw [two_smul]; congr 1; abel
        _ = (h2.unit⁻¹.val * 2) • p.1 := by rw [smul_smul]
        _ = p.1 := by rw [h2', one_smul]
    · calc h2.unit⁻¹.val • (p.1 + p.2 - (p.1 - p.2))
          = h2.unit⁻¹.val • ((2 : E) • p.2) := by rw [two_smul]; congr 1; abel
        _ = (h2.unit⁻¹.val * 2) • p.2 := by rw [smul_smul]
        _ = p.2 := by rw [h2', one_smul]
  right_inv q := by
    have h2' : (2 : E) * h2.unit⁻¹.val = 1 := h2.unit.val_inv
    ext
    · calc h2.unit⁻¹.val • (q.1 + q.2) + h2.unit⁻¹.val • (q.1 - q.2)
          = h2.unit⁻¹.val • ((q.1 + q.2) + (q.1 - q.2)) := by rw [← smul_add]
        _ = h2.unit⁻¹.val • ((2 : E) • q.1) := by rw [two_smul]; congr 1; abel
        _ = (h2.unit⁻¹.val * 2) • q.1 := by rw [smul_smul]
        _ = q.1 := by rw [mul_comm, h2', one_smul]
    · calc h2.unit⁻¹.val • (q.1 + q.2) - h2.unit⁻¹.val • (q.1 - q.2)
          = h2.unit⁻¹.val • ((q.1 + q.2) - (q.1 - q.2)) := by rw [← smul_sub]
        _ = h2.unit⁻¹.val • ((2 : E) • q.2) := by rw [two_smul]; congr 1; abel
        _ = (h2.unit⁻¹.val * 2) • q.2 := by rw [smul_smul]
        _ = q.2 := by rw [mul_comm, h2', one_smul]

/-- Evaluation of `polarizationEquiv`. -/
@[simp, grind =]
theorem polarizationEquiv_apply (h2 : IsUnit (2 : E)) (u v : W) :
    polarizationEquiv h2 (u, v) = (u + v, u - v) := by rfl

/-- Evaluation of `polarizationEquiv.symm`. -/
@[simp, grind =]
theorem polarizationEquiv_symm_apply (h2 : IsUnit (2 : E)) (w₁ w₂ : W) :
    (polarizationEquiv h2).symm (w₁, w₂) =
      (h2.unit⁻¹.val • (w₁ + w₂), h2.unit⁻¹.val • (w₁ - w₂)) := by rfl

/-- In polarized coordinates, $H^\square$ is the hyperbolic form $2(H(u_1, v_2) + H(v_1, u_2))$. -/
theorem doubledHermitianForm_polarizationEquiv (σ : E ≃+* E) (H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E)
    (h2 : IsUnit (2 : E)) (u₁ v₁ u₂ v₂ : W) :
    doubledHermitianForm σ H (polarizationEquiv h2 (u₁, v₁)) (polarizationEquiv h2 (u₂, v₂)) =
      2 * (H u₁ v₂ + H v₁ u₂) := by
  simp only [polarizationEquiv_apply, doubledHermitianForm_apply, map_add, map_sub,
    LinearMap.add_apply, LinearMap.sub_apply]
  ring

/-- $W^\Delta$ and $W^\nabla$ are complementary submodules of $W^\square$ when $2$ is a unit. -/
theorem isCompl_diag_antiDiag (h2 : IsUnit (2 : E)) :
    IsCompl (diagLagrangian E W) (antiDiagLagrangian E W) := by
  have h2' : h2.unit⁻¹.val * (2 : E) = 1 := h2.unit.inv_val
  constructor
  · rw [Submodule.disjoint_def]
    intro p hp1 hp2
    have h1 : p.1 = p.2 := mem_diagLagrangian_iff.mp hp1
    have h2p : p.1 = -p.2 := mem_antiDiagLagrangian_iff.mp hp2
    have hsum : (2 : E) • p.2 = 0 := by
      rw [two_smul]
      calc p.2 + p.2 = p.1 + p.2 := by rw [h1]
        _ = -p.2 + p.2 := by rw [h2p]
        _ = 0 := neg_add_cancel p.2
    have hp2_zero : p.2 = 0 := by
      calc p.2 = (h2.unit⁻¹.val * 2) • p.2 := by rw [h2', one_smul]
        _ = h2.unit⁻¹.val • ((2 : E) • p.2) := by rw [smul_smul]
        _ = 0 := by rw [hsum, smul_zero]
    ext
    · rw [h1, hp2_zero]; rfl
    · exact hp2_zero
  · rw [codisjoint_iff, eq_top_iff]
    intro p _
    rw [Submodule.mem_sup]
    let u := h2.unit⁻¹.val • (p.1 + p.2)
    let v := h2.unit⁻¹.val • (p.1 - p.2)
    refine ⟨(u, u), mem_diagLagrangian_iff.mpr rfl, (v, -v),
      mem_antiDiagLagrangian_iff.mpr (by simp), ?_⟩
    have hpol : polarizationEquiv h2 (u, v) = p := (polarizationEquiv h2).apply_symm_apply p
    rw [polarizationEquiv_apply] at hpol
    have hadd : (u, u) + (v, -v) = (u + v, u - v) := Prod.ext rfl (sub_eq_add_neg u v).symm
    exact hadd.trans hpol

end DoubledSpace

/-! ### 2. Doubling Embedding, Siegel Parabolic, Hermitian Adjoints, and Weyl Involution -/

section SiegelParabolic

universe u v

variable {E : Type u} [CommRing E] {W : Type v} [AddCommGroup W] [Module E W]

/-- The doubling embedding $\iota : U(W) \times U(W) \hookrightarrow U(W^\square)$ given by
$(g_1, g_2) \mapsto (w_1, w_2) \mapsto (g_1 w_1, g_2 w_2)$. -/
def doublingEmbed (σ : E ≃+* E) (H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E) :
    UnitaryGroup σ H × UnitaryGroup σ H →* UnitaryGroup σ (doubledHermitianForm σ H) where
  toFun p :=
    ⟨p.1.1.prodCongr p.2.1, (mem_hermitianIsometryGroup_iff σ _ _).mpr fun x y ↦ by
      simp only [doubledHermitianForm_apply, LinearEquiv.prodCongr_apply]
      rw [(mem_hermitianIsometryGroup_iff σ H p.1.1).mp p.1.2 x.1 y.1,
        (mem_hermitianIsometryGroup_iff σ H p.2.1).mp p.2.2 x.2 y.2]⟩
  map_one' := by
    apply Subtype.ext; ext ⟨x, y⟩ <;> rfl
  map_mul' p q := by
    apply Subtype.ext; ext ⟨x, y⟩ <;> rfl

/-- Evaluation of `doublingEmbed`. -/
@[simp, grind =]
theorem doublingEmbed_apply (σ : E ≃+* E) (H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E)
    (g₁ g₂ : UnitaryGroup σ H) (x : W × W) :
    (doublingEmbed σ H (g₁, g₂)).1 x = (g₁.1 x.1, g₂.1 x.2) := by rfl

/-- The doubling embedding $U(W) \times U(W) \hookrightarrow U(W^\square)$ is injective. -/
theorem doublingEmbed_injective (σ : E ≃+* E) (H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E) :
    Function.Injective (doublingEmbed σ H) := by
  intro ⟨g₁, g₂⟩ ⟨h₁, h₂⟩ heq
  have hval : ∀ x y : W, (g₁.1 x, g₂.1 y) = (h₁.1 x, h₂.1 y) := fun x y ↦
    congrArg (fun f : UnitaryGroup σ (doubledHermitianForm σ H) ↦ f.1 (x, y)) heq
  ext x
  · exact congrArg Prod.fst (hval x 0)
  · exact congrArg Prod.snd (hval 0 x)

/-- Left doubling embedding $g \mapsto \iota(g, 1) \in U(W^\square)$. -/
def doublingLeftEmbed (σ : E ≃+* E) (H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E) :
    UnitaryGroup σ H →* UnitaryGroup σ (doubledHermitianForm σ H) :=
  (doublingEmbed σ H).comp (MonoidHom.inl (UnitaryGroup σ H) (UnitaryGroup σ H))

/-- Evaluation of `doublingLeftEmbed`. -/
@[simp, grind =]
theorem doublingLeftEmbed_apply (σ : E ≃+* E) (H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E)
    (g : UnitaryGroup σ H) (x : W × W) :
    (doublingLeftEmbed σ H g).1 x = (g.1 x.1, x.2) := by rfl

/-- Diagonal doubling embedding $g \mapsto \iota(g, g) \in U(W^\square)$. -/
def doublingDiagEmbed (σ : E ≃+* E) (H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E) :
    UnitaryGroup σ H →* UnitaryGroup σ (doubledHermitianForm σ H) :=
  (doublingEmbed σ H).comp ((MonoidHom.id _).prod (MonoidHom.id _))

/-- Evaluation of `doublingDiagEmbed`. -/
@[simp, grind =]
theorem doublingDiagEmbed_apply (σ : E ≃+* E) (H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E)
    (g : UnitaryGroup σ H) (x : W × W) :
    (doublingDiagEmbed σ H g).1 x = (g.1 x.1, g.1 x.2) := by rfl

/-- Decomposition $\iota(g, 1) \iota(h_1, h_2) = \iota(h_2, h_2) \iota(h_2^{-1} g h_1, 1)$. -/
theorem doublingLeftEmbed_mul_doublingEmbed (σ : E ≃+* E) (H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E)
    (g h₁ h₂ : UnitaryGroup σ H) :
    doublingLeftEmbed σ H g * doublingEmbed σ H (h₁, h₂) =
      doublingDiagEmbed σ H h₂ * doublingLeftEmbed σ H (h₂⁻¹ * g * h₁) := by
  simp only [doublingLeftEmbed, doublingDiagEmbed, MonoidHom.comp_apply, MonoidHom.inl_apply,
    MonoidHom.prod_apply, MonoidHom.id_apply, ← map_mul]
  congr 1
  ext <;> simp [mul_assoc]

/-- The Siegel parabolic subgroup
$P(W^\square) = \{g \in U(W^\square) \mid g(W^\Delta) = W^\Delta\}$. -/
def siegelParabolic (σ : E ≃+* E) (H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E) :
    Subgroup (UnitaryGroup σ (doubledHermitianForm σ H)) where
  carrier := {g | (∀ w : W, g.1 (w, w) ∈ diagLagrangian E W) ∧
    (∀ w : W, g.1.symm (w, w) ∈ diagLagrangian E W)}
  one_mem' := ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  mul_mem' {g₁ g₂} hg₁ hg₂ :=
    ⟨fun w ↦ by
      have h2 : g₂.1 (w, w) = ((g₂.1 (w, w)).1, (g₂.1 (w, w)).1) :=
        Prod.ext rfl (mem_diagLagrangian_iff.mp (hg₂.1 w)).symm
      change g₁.1 (g₂.1 (w, w)) ∈ diagLagrangian E W
      rw [h2]; exact hg₁.1 _,
     fun w ↦ by
      have h1 : g₁.1.symm (w, w) = ((g₁.1.symm (w, w)).1, (g₁.1.symm (w, w)).1) :=
        Prod.ext rfl (mem_diagLagrangian_iff.mp (hg₁.2 w)).symm
      change g₂.1.symm (g₁.1.symm (w, w)) ∈ diagLagrangian E W
      rw [h1]; exact hg₂.2 _⟩
  inv_mem' {g} hg := ⟨hg.2, hg.1⟩

/-- Membership criterion for `siegelParabolic`. -/
@[simp, grind =]
theorem mem_siegelParabolic_iff {σ : E ≃+* E} {H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E}
    {g : UnitaryGroup σ (doubledHermitianForm σ H)} :
    g ∈ siegelParabolic σ H ↔
      (∀ w : W, g.1 (w, w) ∈ diagLagrangian E W) ∧
        (∀ w : W, g.1.symm (w, w) ∈ diagLagrangian E W) := by rfl

/-- Exact intersection of the doubling image with the Siegel parabolic:
$\iota(g_1, g_2) \in P(W^\square) \iff g_1 = g_2$. -/
theorem doublingEmbed_mem_siegelParabolic_iff (σ : E ≃+* E) (H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E)
    (g₁ g₂ : UnitaryGroup σ H) :
    doublingEmbed σ H (g₁, g₂) ∈ siegelParabolic σ H ↔ g₁ = g₂ := by
  constructor
  · intro h
    ext w
    exact mem_diagLagrangian_iff.mp (h.1 w)
  · rintro rfl
    exact ⟨fun _ ↦ mem_diagLagrangian_iff.mpr rfl, fun _ ↦ mem_diagLagrangian_iff.mpr rfl⟩

/-- Exact intersection of the left doubling factor with the Siegel parabolic:
$\iota(g, 1) \in P(W^\square) \iff g = 1$. -/
theorem doublingLeftEmbed_mem_siegelParabolic_iff (σ : E ≃+* E) (H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E)
    (g : UnitaryGroup σ H) :
    doublingLeftEmbed σ H g ∈ siegelParabolic σ H ↔ g = 1 :=
  doublingEmbed_mem_siegelParabolic_iff σ H g 1

/-- Every diagonal element $\iota(g, g)$ lies in the Siegel parabolic $P(W^\square)$. -/
theorem doublingDiagEmbed_mem_siegelParabolic (σ : E ≃+* E) (H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E)
    (g : UnitaryGroup σ H) :
    doublingDiagEmbed σ H g ∈ siegelParabolic σ H :=
  (doublingEmbed_mem_siegelParabolic_iff σ H g g).mpr rfl

/-- The canonical Levi projection $\pi_M : P(W^\square) \to \mathrm{GL}_E(W)$ given by the action
on $W^\Delta \cong W$. -/
def siegelLeviProj (σ : E ≃+* E) (H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E) :
    siegelParabolic σ H →* (W ≃ₗ[E] W) where
  toFun p :=
    { toFun := fun w ↦ (p.1.1 (w, w)).1
      invFun := fun w ↦ (p.1.1.symm (w, w)).1
      map_add' := fun x y ↦ by
        change (p.1.1 ((x, x) + (y, y))).1 = (p.1.1 (x, x)).1 + (p.1.1 (y, y)).1
        rw [map_add]; rfl
      map_smul' := fun a x ↦ by
        change (p.1.1 (a • (x, x))).1 = a • (p.1.1 (x, x)).1
        rw [map_smul]; rfl
      left_inv := fun w ↦ by
        have h : p.1.1 (w, w) = ((p.1.1 (w, w)).1, (p.1.1 (w, w)).1) :=
          Prod.ext rfl (mem_diagLagrangian_iff.mp (p.2.1 w)).symm
        calc (p.1.1.symm ((p.1.1 (w, w)).1, (p.1.1 (w, w)).1)).1
            = (p.1.1.symm (p.1.1 (w, w))).1 := by rw [← h]
          _ = w := by simp
      right_inv := fun w ↦ by
        have h : p.1.1.symm (w, w) = ((p.1.1.symm (w, w)).1, (p.1.1.symm (w, w)).1) :=
          Prod.ext rfl (mem_diagLagrangian_iff.mp (p.2.2 w)).symm
        calc (p.1.1 ((p.1.1.symm (w, w)).1, (p.1.1.symm (w, w)).1)).1
            = (p.1.1 (p.1.1.symm (w, w))).1 := by rw [← h]
          _ = w := by simp }
  map_one' := by ext w; rfl
  map_mul' p q := by
    ext w
    have hq : q.1.1 (w, w) = ((q.1.1 (w, w)).1, (q.1.1 (w, w)).1) :=
      Prod.ext rfl (mem_diagLagrangian_iff.mp (q.2.1 w)).symm
    change (p.1.1 (q.1.1 (w, w))).1 = (p.1.1 ((q.1.1 (w, w)).1, (q.1.1 (w, w)).1)).1
    rw [hq]

/-- Evaluation of `siegelLeviProj`. -/
@[simp, grind =]
theorem siegelLeviProj_apply (σ : E ≃+* E) (H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E)
    (p : siegelParabolic σ H) (w : W) :
    siegelLeviProj σ H p w = (p.1.1 (w, w)).1 := by rfl

/-- On diagonal elements $\iota(g, g)$, the Siegel Levi projection recovers $g$. -/
@[simp]
theorem siegelLeviProj_doublingDiagEmbed (σ : E ≃+* E) (H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E)
    (g : UnitaryGroup σ H) :
    siegelLeviProj σ H ⟨doublingDiagEmbed σ H g, doublingDiagEmbed_mem_siegelParabolic σ H g⟩ =
      g.1 := by
  ext w; rfl

/-- The Siegel unipotent radical
$N(W^\square) = \{g \in U(W^\square) \mid g|_{W^\Delta} = \mathrm{id}\}$. -/
def siegelUnipotent (σ : E ≃+* E) (H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E) :
    Subgroup (UnitaryGroup σ (doubledHermitianForm σ H)) where
  carrier := {g | ∀ w : W, g.1 (w, w) = (w, w)}
  one_mem' _ := rfl
  mul_mem' {g₁ g₂} hg₁ hg₂ w := by
    change g₁.1 (g₂.1 (w, w)) = (w, w)
    rw [hg₂ w, hg₁ w]
  inv_mem' {g} hg w := by
    change g.1.symm (w, w) = (w, w)
    exact g.1.injective (by rw [g.1.apply_symm_apply, hg w])

/-- Membership criterion for `siegelUnipotent`. -/
@[simp, grind =]
theorem mem_siegelUnipotent_iff {σ : E ≃+* E} {H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E}
    {g : UnitaryGroup σ (doubledHermitianForm σ H)} :
    g ∈ siegelUnipotent σ H ↔ ∀ w : W, g.1 (w, w) = (w, w) := by rfl

/-- The Siegel unipotent radical lies inside the Siegel parabolic subgroup. -/
theorem siegelUnipotent_le_siegelParabolic (σ : E ≃+* E) (H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E) :
    siegelUnipotent σ H ≤ siegelParabolic σ H := by
  intro g hg
  refine ⟨fun w ↦ by rw [hg w]; rfl, fun w ↦ ?_⟩
  have hinv : g.1.symm (w, w) = (w, w) := g.1.injective (by rw [g.1.apply_symm_apply, hg w])
  rw [hinv]; rfl

/-- The kernel of `siegelLeviProj` is precisely the Siegel unipotent radical. -/
theorem mem_ker_siegelLeviProj_iff (σ : E ≃+* E) (H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E)
    (p : siegelParabolic σ H) :
    p ∈ (siegelLeviProj σ H).ker ↔ p.1 ∈ siegelUnipotent σ H := by
  constructor
  · intro hp w
    have h1 : (p.1.1 (w, w)).1 = w := congrArg (fun f : W ≃ₗ[E] W ↦ f w) hp
    exact Prod.ext h1 ((p.2.1 w).symm.trans h1)
  · intro hp
    ext w
    exact congrArg Prod.fst (hp w)

/-- The Siegel Levi subgroup $M(W^\square) = \mathrm{Stab}_{U(W^\square)}(W^\Delta) \cap
\mathrm{Stab}_{U(W^\square)}(W^\nabla)$. -/
def siegelLevi (σ : E ≃+* E) (H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E) :
    Subgroup (UnitaryGroup σ (doubledHermitianForm σ H)) where
  carrier := {g | g ∈ siegelParabolic σ H ∧
    (∀ w : W, g.1 (w, -w) ∈ antiDiagLagrangian E W) ∧
    (∀ w : W, g.1.symm (w, -w) ∈ antiDiagLagrangian E W)}
  one_mem' := ⟨one_mem _, fun _ ↦ mem_antiDiagLagrangian_iff.mpr (by simp),
    fun w ↦ mem_antiDiagLagrangian_iff.mpr (by
      change ((LinearEquiv.refl E (W × W)).symm (w, -w)).1 =
        -((LinearEquiv.refl E (W × W)).symm (w, -w)).2
      simp)⟩
  mul_mem' {g₁ g₂} hg₁ hg₂ :=
    ⟨mul_mem hg₁.1 hg₂.1,
     fun w ↦ by
      have h2 : g₂.1 (w, -w) = ((g₂.1 (w, -w)).1, -(g₂.1 (w, -w)).1) := by
        have h := hg₂.2.1 w; rw [mem_antiDiagLagrangian_iff] at h
        exact Prod.ext rfl (by rw [h, neg_neg])
      change g₁.1 (g₂.1 (w, -w)) ∈ antiDiagLagrangian E W
      rw [h2]; exact hg₁.2.1 _,
     fun w ↦ by
      have h1 : g₁.1.symm (w, -w) = ((g₁.1.symm (w, -w)).1, -(g₁.1.symm (w, -w)).1) := by
        have h := hg₁.2.2 w; rw [mem_antiDiagLagrangian_iff] at h
        exact Prod.ext rfl (by rw [h, neg_neg])
      change g₂.1.symm (g₁.1.symm (w, -w)) ∈ antiDiagLagrangian E W
      rw [h1]; exact hg₂.2.2 _⟩
  inv_mem' {g} hg := ⟨inv_mem hg.1, hg.2.2, hg.2.1⟩

/-- The Siegel Levi subgroup is contained in the Siegel parabolic subgroup. -/
theorem siegelLevi_le_siegelParabolic (σ : E ≃+* E) (H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E) :
    siegelLevi σ H ≤ siegelParabolic σ H := fun _ hg ↦ hg.1

/-- The central involution $-1 \in U(W)$. -/
def unitaryNegOne (σ : E ≃+* E) (H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E) : UnitaryGroup σ H :=
  ⟨{ toFun := fun w ↦ -w
     invFun := fun w ↦ -w
     map_add' := neg_add
     map_smul' := fun c w ↦ by simp [smul_neg]
     left_inv := neg_neg
     right_inv := neg_neg },
   (mem_hermitianIsometryGroup_iff σ H _).mpr fun x y ↦ by
     change H (-x) (-y) = H x y
     rw [map_neg, map_neg, LinearMap.neg_apply, neg_neg]⟩

/-- Evaluation of `unitaryNegOne`. -/
@[simp, grind =]
theorem unitaryNegOne_apply (σ : E ≃+* E) (H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E) (w : W) :
    (unitaryNegOne σ H).1 w = -w := by rfl

/-- `unitaryNegOne` lies in the center of $U(W)$. -/
theorem unitaryNegOne_mem_center (σ : E ≃+* E) (H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E) :
    unitaryNegOne σ H ∈ Subgroup.center (UnitaryGroup σ H) := by
  rw [Subgroup.mem_center_iff]
  intro g
  apply Subtype.ext; ext w
  change g.1 ((unitaryNegOne σ H).1 w) = (unitaryNegOne σ H).1 (g.1 w)
  rw [unitaryNegOne_apply, unitaryNegOne_apply, map_neg]

/-- `unitaryNegOne` squares to $1$. -/
@[simp]
theorem unitaryNegOne_mul_self (σ : E ≃+* E) (H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E) :
    unitaryNegOne σ H * unitaryNegOne σ H = 1 := by
  apply Subtype.ext; ext w; simp

/-- The Siegel Weyl involution $w_0 = \iota(1, -1) \in U(W^\square)$ sending
$(x, y) \mapsto (x, -y)$. -/
def siegelWeylElem (σ : E ≃+* E) (H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E) :
    UnitaryGroup σ (doubledHermitianForm σ H) :=
  doublingEmbed σ H (1, unitaryNegOne σ H)

/-- Evaluation of the Siegel Weyl element $w_0$. -/
@[simp, grind =]
theorem siegelWeylElem_apply (σ : E ≃+* E) (H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E) (x y : W) :
    (siegelWeylElem σ H).1 (x, y) = (x, -y) := by rfl

/-- The Siegel Weyl element is an involution: $w_0^2 = 1$. -/
@[simp]
theorem siegelWeylElem_mul_self (σ : E ≃+* E) (H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E) :
    siegelWeylElem σ H * siegelWeylElem σ H = 1 := by
  apply Subtype.ext; ext ⟨x, y⟩ <;> simp

/-- The inverse of the Siegel Weyl element is itself: $w_0^{-1} = w_0$. -/
@[simp]
theorem siegelWeylElem_inv (σ : E ≃+* E) (H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E) :
    (siegelWeylElem σ H)⁻¹ = siegelWeylElem σ H :=
  inv_eq_of_mul_eq_one_right (siegelWeylElem_mul_self σ H)

/-- $w_0$ maps $W^\Delta$ onto $W^\nabla$. -/
theorem siegelWeylElem_diag (σ : E ≃+* E) (H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E) (w : W) :
    (siegelWeylElem σ H).1 (w, w) = (w, -w) := by rfl

/-- $w_0$ maps $W^\nabla$ onto $W^\Delta$. -/
theorem siegelWeylElem_antiDiag (σ : E ≃+* E) (H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E) (w : W) :
    (siegelWeylElem σ H).1 (w, -w) = (w, w) := by
  rw [siegelWeylElem_apply, neg_neg]

/-- Predicate asserting that `aAdj` is the $H$-adjoint of `a`: $H(a x, y) = H(x, a^* y)$. -/
@[expose] def IsHermitianAdjoint (σ : E ≃+* E) (H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E)
    (a aAdj : W →ₗ[E] W) : Prop :=
  ∀ x y : W, H (a x) y = H x (aAdj y)

/-- Predicate asserting that $X \in \mathrm{End}_E(W)$ is $H$-skew-Hermitian:
$H(X x, y) + H(x, X y) = 0$. -/
@[expose] def IsSkewHermitianOp (σ : E ≃+* E) (H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E)
    (X : W →ₗ[E] W) : Prop :=
  ∀ x y : W, H (X x) y + H x (X y) = 0

/-- Given an $H$-adjoint pair $(a, a^*)$ of linear equivalences on a $\sigma$-Hermitian space,
build the Siegel Levi element $m(a) \in U(W^\square)$ acting by $a$ on $W^\Delta$ and
$(a^*)^{-1}$ on $W^\nabla$. -/
noncomputable def siegelLeviElemOfAdjoint {σ : E ≃+* E} (_hσ : Function.Involutive σ)
    {H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E} (hH : IsHermitianForm σ H)
    (h2 : IsUnit (2 : E)) (a aAdj : W ≃ₗ[E] W)
    (hadj : IsHermitianAdjoint σ H a.toLinearMap aAdj.toLinearMap) :
    UnitaryGroup σ (doubledHermitianForm σ H) :=
  ⟨((polarizationEquiv h2).symm.trans (a.prodCongr aAdj.symm)).trans (polarizationEquiv h2),
    (mem_hermitianIsometryGroup_iff σ _ _).mpr fun x y ↦ by
      have hH' := (isHermitianForm_iff σ H).mp hH
      set p := (polarizationEquiv h2).symm x
      set q := (polarizationEquiv h2).symm y
      have hx : x = polarizationEquiv h2 p := ((polarizationEquiv h2).apply_symm_apply x).symm
      have hy : y = polarizationEquiv h2 q := ((polarizationEquiv h2).apply_symm_apply y).symm
      rw [hx, hy]
      simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
      change doubledHermitianForm σ H
        (polarizationEquiv h2 (a p.1, aAdj.symm p.2))
        (polarizationEquiv h2 (a q.1, aAdj.symm q.2)) =
        doubledHermitianForm σ H (polarizationEquiv h2 p) (polarizationEquiv h2 q)
      rw [doubledHermitianForm_polarizationEquiv, doubledHermitianForm_polarizationEquiv]
      have h1 : H (a p.1) (aAdj.symm q.2) = H p.1 q.2 := by
        simpa using hadj p.1 (aAdj.symm q.2)
      have h2' : H (aAdj.symm p.2) (a q.1) = H p.2 q.1 := by
        have hstep : H (a q.1) (aAdj.symm p.2) = H q.1 p.2 := by
          simpa using hadj q.1 (aAdj.symm p.2)
        rw [hH' (a q.1) (aAdj.symm p.2), hstep, ← hH']
      rw [h1, h2']⟩

/-- Action of `siegelLeviElemOfAdjoint` in polarized coordinates. -/
theorem siegelLeviElemOfAdjoint_polarizationEquiv {σ : E ≃+* E} (hσ : Function.Involutive σ)
    {H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E} (hH : IsHermitianForm σ H)
    (h2 : IsUnit (2 : E)) (a aAdj : W ≃ₗ[E] W)
    (hadj : IsHermitianAdjoint σ H a.toLinearMap aAdj.toLinearMap) (u v : W) :
    (siegelLeviElemOfAdjoint hσ hH h2 a aAdj hadj).1 (polarizationEquiv h2 (u, v)) =
      polarizationEquiv h2 (a u, aAdj.symm v) := by
  change polarizationEquiv h2 ((a.prodCongr aAdj.symm)
    ((polarizationEquiv h2).symm (polarizationEquiv h2 (u, v)))) = _
  rw [LinearEquiv.symm_apply_apply]; rfl

/-- Action of `siegelLeviElemOfAdjoint` on $W^\Delta$. -/
@[simp]
theorem siegelLeviElemOfAdjoint_diag {σ : E ≃+* E} (hσ : Function.Involutive σ)
    {H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E} (hH : IsHermitianForm σ H)
    (h2 : IsUnit (2 : E)) (a aAdj : W ≃ₗ[E] W)
    (hadj : IsHermitianAdjoint σ H a.toLinearMap aAdj.toLinearMap) (w : W) :
    (siegelLeviElemOfAdjoint hσ hH h2 a aAdj hadj).1 (w, w) = (a w, a w) := by
  have h := siegelLeviElemOfAdjoint_polarizationEquiv hσ hH h2 a aAdj hadj w 0
  simpa using h

/-- Action of `siegelLeviElemOfAdjoint` on $W^\nabla$. -/
@[simp]
theorem siegelLeviElemOfAdjoint_antiDiag {σ : E ≃+* E} (hσ : Function.Involutive σ)
    {H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E} (hH : IsHermitianForm σ H)
    (h2 : IsUnit (2 : E)) (a aAdj : W ≃ₗ[E] W)
    (hadj : IsHermitianAdjoint σ H a.toLinearMap aAdj.toLinearMap) (w : W) :
    (siegelLeviElemOfAdjoint hσ hH h2 a aAdj hadj).1 (w, -w) = (aAdj.symm w, -aAdj.symm w) := by
  have h := siegelLeviElemOfAdjoint_polarizationEquiv hσ hH h2 a aAdj hadj 0 w
  simpa using h

/-- Every `siegelLeviElemOfAdjoint` lies in the Siegel Levi subgroup $M(W^\square)$. -/
theorem siegelLeviElemOfAdjoint_mem_siegelLevi {σ : E ≃+* E} (hσ : Function.Involutive σ)
    {H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E} (hH : IsHermitianForm σ H)
    (h2 : IsUnit (2 : E)) (a aAdj : W ≃ₗ[E] W)
    (hadj : IsHermitianAdjoint σ H a.toLinearMap aAdj.toLinearMap) :
    siegelLeviElemOfAdjoint hσ hH h2 a aAdj hadj ∈ siegelLevi σ H := by
  refine ⟨⟨fun w ↦ by simp, fun w ↦ ?_⟩, fun w ↦ by simp, fun w ↦ ?_⟩
  · have h : (siegelLeviElemOfAdjoint hσ hH h2 a aAdj hadj).1.symm (w, w) =
        (a.symm w, a.symm w) := by
      apply (siegelLeviElemOfAdjoint hσ hH h2 a aAdj hadj).1.injective
      rw [LinearEquiv.apply_symm_apply, siegelLeviElemOfAdjoint_diag, a.apply_symm_apply]
    rw [h]; rfl
  · have h : (siegelLeviElemOfAdjoint hσ hH h2 a aAdj hadj).1.symm (w, -w) =
        (aAdj w, -aAdj w) := by
      apply (siegelLeviElemOfAdjoint hσ hH h2 a aAdj hadj).1.injective
      rw [LinearEquiv.apply_symm_apply, siegelLeviElemOfAdjoint_antiDiag, aAdj.symm_apply_apply]
    rw [h]; simp

/-- Weyl conjugation $w_0 m(a) w_0^{-1} = m((a^*)^{-1})$. -/
theorem siegelWeylElem_conj_siegelLeviElemOfAdjoint {σ : E ≃+* E} (hσ : Function.Involutive σ)
    {H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E} (hH : IsHermitianForm σ H)
    (h2 : IsUnit (2 : E)) (a aAdj : W ≃ₗ[E] W)
    (hadj : IsHermitianAdjoint σ H a.toLinearMap aAdj.toLinearMap) :
    siegelWeylElem σ H * siegelLeviElemOfAdjoint hσ hH h2 a aAdj hadj *
        (siegelWeylElem σ H)⁻¹ =
      siegelLeviElemOfAdjoint hσ hH h2 aAdj.symm a.symm (fun x y ↦ by
        have hH' := (isHermitianForm_iff σ H).mp hH
        have hstep : H (a (a.symm y)) (aAdj.symm x) = H (a.symm y) (aAdj (aAdj.symm x)) :=
          hadj (a.symm y) (aAdj.symm x)
        calc H (aAdj.symm x) y
            = σ (H y (aAdj.symm x)) := hH' y (aAdj.symm x)
          _ = σ (H (a (a.symm y)) (aAdj.symm x)) := by rw [a.apply_symm_apply]
          _ = σ (H (a.symm y) (aAdj (aAdj.symm x))) := congrArg σ hstep
          _ = σ (H (a.symm y) x) := by rw [aAdj.apply_symm_apply]
          _ = H x (a.symm y) := (hH' (a.symm y) x).symm) := by
  have hadj' : IsHermitianAdjoint σ H aAdj.symm.toLinearMap a.symm.toLinearMap := fun x y ↦ by
    have hH' := (isHermitianForm_iff σ H).mp hH
    have hstep : H (a (a.symm y)) (aAdj.symm x) = H (a.symm y) (aAdj (aAdj.symm x)) :=
      hadj (a.symm y) (aAdj.symm x)
    calc H (aAdj.symm x) y
        = σ (H y (aAdj.symm x)) := hH' y (aAdj.symm x)
      _ = σ (H (a (a.symm y)) (aAdj.symm x)) := by rw [a.apply_symm_apply]
      _ = σ (H (a.symm y) (aAdj (aAdj.symm x))) := congrArg σ hstep
      _ = σ (H (a.symm y) x) := by rw [aAdj.apply_symm_apply]
      _ = H x (a.symm y) := (hH' (a.symm y) x).symm
  apply Subtype.ext
  apply LinearEquiv.ext
  intro p
  set q := (polarizationEquiv h2).symm p
  have hp : p = polarizationEquiv h2 q := ((polarizationEquiv h2).apply_symm_apply p).symm
  rw [hp]
  have hw' : ∀ u v : W, (siegelWeylElem σ H).1 (polarizationEquiv h2 (u, v)) =
      polarizationEquiv h2 (v, u) := fun u v ↦ by
    rw [polarizationEquiv_apply, polarizationEquiv_apply, siegelWeylElem_apply]
    ext <;> abel_nf
  have hwinv : (siegelWeylElem σ H).1.symm (polarizationEquiv h2 (q.1, q.2)) =
      polarizationEquiv h2 (q.2, q.1) := by
    apply (siegelWeylElem σ H).1.injective
    rw [LinearEquiv.apply_symm_apply, hw']
  change (siegelWeylElem σ H).1 ((siegelLeviElemOfAdjoint hσ hH h2 a aAdj hadj).1
    ((siegelWeylElem σ H).1.symm (polarizationEquiv h2 (q.1, q.2)))) =
    (siegelLeviElemOfAdjoint hσ hH h2 aAdj.symm a.symm hadj').1 (polarizationEquiv h2 (q.1, q.2))
  rw [hwinv, siegelLeviElemOfAdjoint_polarizationEquiv, hw',
    siegelLeviElemOfAdjoint_polarizationEquiv]
  simp

/-- Unipotent embedding $X \mapsto n(X) \in N(W^\square)$ for an $H$-skew-Hermitian operator
$X \in \mathrm{End}_E(W)$, acting by $(u, v) \mapsto (u + X v, v)$ in polarized coordinates. -/
noncomputable def siegelUnipotentEmbed {σ : E ≃+* E} {H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E}
    (h2 : IsUnit (2 : E)) (X : W →ₗ[E] W) (hX : IsSkewHermitianOp σ H X) :
    UnitaryGroup σ (doubledHermitianForm σ H) :=
  let shear : (W × W) ≃ₗ[E] (W × W) :=
    { toFun := fun p ↦ (p.1 + X p.2, p.2)
      invFun := fun p ↦ (p.1 - X p.2, p.2)
      map_add' := fun p q ↦ by ext <;> simp; abel
      map_smul' := fun a p ↦ by ext <;> simp [smul_add]
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun p ↦ by ext <;> simp }
  ⟨((polarizationEquiv h2).symm.trans shear).trans (polarizationEquiv h2),
    (mem_hermitianIsometryGroup_iff σ _ _).mpr fun x y ↦ by
      set p := (polarizationEquiv h2).symm x
      set q := (polarizationEquiv h2).symm y
      have hx : x = polarizationEquiv h2 p := ((polarizationEquiv h2).apply_symm_apply x).symm
      have hy : y = polarizationEquiv h2 q := ((polarizationEquiv h2).apply_symm_apply y).symm
      rw [hx, hy]
      simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
      change doubledHermitianForm σ H
        (polarizationEquiv h2 (p.1 + X p.2, p.2))
        (polarizationEquiv h2 (q.1 + X q.2, q.2)) =
        doubledHermitianForm σ H (polarizationEquiv h2 p) (polarizationEquiv h2 q)
      rw [doubledHermitianForm_polarizationEquiv, doubledHermitianForm_polarizationEquiv]
      simp only [map_add, LinearMap.add_apply]
      have hskew := hX p.2 q.2
      linear_combination 2 * hskew⟩

/-- Polarized action of `siegelUnipotentEmbed`. -/
theorem siegelUnipotentEmbed_polarizationEquiv {σ : E ≃+* E} {H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E}
    (h2 : IsUnit (2 : E)) (X : W →ₗ[E] W) (hX : IsSkewHermitianOp σ H X) (u v : W) :
    (siegelUnipotentEmbed h2 X hX).1 (polarizationEquiv h2 (u, v)) =
      polarizationEquiv h2 (u + X v, v) := by
  change polarizationEquiv h2 (((polarizationEquiv h2).symm (polarizationEquiv h2 (u, v))).1 +
    X ((polarizationEquiv h2).symm (polarizationEquiv h2 (u, v))).2,
    ((polarizationEquiv h2).symm (polarizationEquiv h2 (u, v))).2) = _
  rw [LinearEquiv.symm_apply_apply]

/-- `siegelUnipotentEmbed h2 X hX` belongs to the Siegel unipotent radical $N(W^\square)$. -/
theorem siegelUnipotentEmbed_mem_siegelUnipotent {σ : E ≃+* E} {H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E}
    (h2 : IsUnit (2 : E)) (X : W →ₗ[E] W) (hX : IsSkewHermitianOp σ H X) :
    siegelUnipotentEmbed h2 X hX ∈ siegelUnipotent σ H := by
  intro w
  have h := siegelUnipotentEmbed_polarizationEquiv h2 X hX w 0
  simpa using h

/-- Additivity of the Siegel unipotent embedding: $n(X + Y) = n(X) n(Y)$. -/
theorem siegelUnipotentEmbed_add {σ : E ≃+* E} {H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E}
    (h2 : IsUnit (2 : E)) {X Y : W →ₗ[E] W} (hX : IsSkewHermitianOp σ H X)
    (hY : IsSkewHermitianOp σ H Y) :
    siegelUnipotentEmbed h2 (X + Y) (fun x y ↦ by
      simp only [LinearMap.add_apply, map_add]
      linear_combination hX x y + hY x y) =
      siegelUnipotentEmbed h2 X hX * siegelUnipotentEmbed h2 Y hY := by
  have hXY : IsSkewHermitianOp σ H (X + Y) := fun x y ↦ by
    simp only [LinearMap.add_apply, map_add]
    linear_combination hX x y + hY x y
  apply Subtype.ext
  apply LinearEquiv.ext
  intro p
  set q := (polarizationEquiv h2).symm p
  have hp : p = polarizationEquiv h2 q := ((polarizationEquiv h2).apply_symm_apply p).symm
  rw [hp]
  change (siegelUnipotentEmbed h2 (X + Y) hXY).1 (polarizationEquiv h2 (q.1, q.2)) =
    (siegelUnipotentEmbed h2 X hX).1
      ((siegelUnipotentEmbed h2 Y hY).1 (polarizationEquiv h2 (q.1, q.2)))
  rw [siegelUnipotentEmbed_polarizationEquiv, siegelUnipotentEmbed_polarizationEquiv,
    siegelUnipotentEmbed_polarizationEquiv]
  congr 1; ext <;> simp [add_comm, add_left_comm]

/-- Levi conjugation on the Siegel unipotent radical:
$m(a) n(X) m(a)^{-1} = n(a \circ X \circ a^*)$. -/
theorem siegelLeviElemOfAdjoint_conj_unipotent {σ : E ≃+* E} (hσ : Function.Involutive σ)
    {H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E} (hH : IsHermitianForm σ H)
    (h2 : IsUnit (2 : E)) (a aAdj : W ≃ₗ[E] W)
    (hadj : IsHermitianAdjoint σ H a.toLinearMap aAdj.toLinearMap)
    (X : W →ₗ[E] W) (hX : IsSkewHermitianOp σ H X) :
    siegelLeviElemOfAdjoint hσ hH h2 a aAdj hadj * siegelUnipotentEmbed h2 X hX *
        (siegelLeviElemOfAdjoint hσ hH h2 a aAdj hadj)⁻¹ =
      siegelUnipotentEmbed h2 (a.toLinearMap.comp (X.comp aAdj.toLinearMap)) (fun x y ↦ by
        have hH' := (isHermitianForm_iff σ H).mp hH
        change H (a.toLinearMap (X (aAdj x))) y + H x (a.toLinearMap (X (aAdj y))) = 0
        rw [hadj (X (aAdj x)) y, hH' (a.toLinearMap (X (aAdj y))) x, hadj (X (aAdj y)) x, ← hH']
        exact hX (aAdj x) (aAdj y)) := by
  have hH' := (isHermitianForm_iff σ H).mp hH
  have hAXA : IsSkewHermitianOp σ H (a.toLinearMap.comp (X.comp aAdj.toLinearMap)) := fun x y ↦ by
    change H (a.toLinearMap (X (aAdj x))) y + H x (a.toLinearMap (X (aAdj y))) = 0
    rw [hadj (X (aAdj x)) y, hH' (a.toLinearMap (X (aAdj y))) x, hadj (X (aAdj y)) x, ← hH']
    exact hX (aAdj x) (aAdj y)
  apply Subtype.ext
  apply LinearEquiv.ext
  intro p
  set q := (polarizationEquiv h2).symm p
  have hp : p = polarizationEquiv h2 q := ((polarizationEquiv h2).apply_symm_apply p).symm
  rw [hp]
  set m := siegelLeviElemOfAdjoint hσ hH h2 a aAdj hadj
  have hminv : m.1.symm (polarizationEquiv h2 (q.1, q.2)) =
      polarizationEquiv h2 (a.symm q.1, aAdj q.2) := by
    apply m.1.injective
    rw [LinearEquiv.apply_symm_apply]
    change polarizationEquiv h2 (q.1, q.2) =
      (siegelLeviElemOfAdjoint hσ hH h2 a aAdj hadj).1
        (polarizationEquiv h2 (a.symm q.1, aAdj q.2))
    rw [siegelLeviElemOfAdjoint_polarizationEquiv]
    simp
  change m.1 ((siegelUnipotentEmbed h2 X hX).1 (m.1.symm (polarizationEquiv h2 (q.1, q.2)))) =
    (siegelUnipotentEmbed h2 (a.toLinearMap.comp (X.comp aAdj.toLinearMap)) hAXA).1
      (polarizationEquiv h2 (q.1, q.2))
  rw [hminv, siegelUnipotentEmbed_polarizationEquiv, siegelUnipotentEmbed_polarizationEquiv]
  simpa [m, map_add] using siegelLeviElemOfAdjoint_polarizationEquiv hσ hH h2 a aAdj hadj
    (a.symm q.1 + X (aAdj q.2)) (aAdj q.2)

end SiegelParabolic

/-! ### 3. Finite-Dimensional Hermitian Adjoints and Determinant Norm Identities -/

section FiniteDimAdjoint

universe u v

variable {E : Type u} [Field E] {W : Type v} [AddCommGroup W] [Module E W]

/-- Helper: the Gram matrix of a nondegenerate $\sigma$-Hermitian form has injective `mulVec`. -/
private lemma gramMatrix_mulVec_injective [FiniteDimensional E W]
    {σ : E ≃+* E} (hσ : Function.Involutive σ) {H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E}
    (hH : IsHermitianForm σ H) (hnd : IsNondegenerateHermitian σ H) :
    let b := Module.finBasis E W
    let G : Matrix (Fin (Module.finrank E W)) (Fin (Module.finrank E W)) E :=
      Matrix.of fun i j ↦ H (b i) (b j)
    Function.Injective G.mulVec := by
  intro b G v₁ v₂ hEq
  set v := v₁ - v₂
  have hv : G.mulVec v = 0 := by simp [v, Matrix.mulVec_sub, hEq]
  set u : W := ∑ j, σ (v j) • b j
  have hsum : ∀ i, H (b i) u = 0 := fun i ↦ by
    change H (b i) (∑ j, σ (v j) • b j) = 0
    rw [map_sum]
    have hi := congrFun hv i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, G, Matrix.of_apply] at hi
    refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) hi
    rw [(H (b i)).map_smulₛₗ]
    simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, smul_eq_mul, mul_comm]
    rw [hσ (v j)]
  have hlin : u = 0 :=
    hnd.eq_zero_of_right hH fun x ↦ by
      calc H x u = H (∑ i, b.repr x i • b i) u := by rw [b.sum_repr x]
        _ = ∑ i, H (b.repr x i • b i) u := by
            rw [map_sum H, LinearMap.sum_apply]
        _ = 0 := Finset.sum_eq_zero fun i _ ↦ by
            simp only [map_smul, LinearMap.smul_apply, hsum i, smul_zero]
  funext j
  have hcoeff := Fintype.linearIndependent_iff.mp b.linearIndependent (fun j ↦ σ (v j)) hlin j
  have hvj : v j = 0 := σ.injective (hcoeff.trans (map_zero σ).symm)
  exact sub_eq_zero.mp hvj

/-- Existence and uniqueness of the $H$-adjoint on a finite-dimensional nondegenerate
$\sigma$-Hermitian space $(W, H)$. -/
theorem existsUnique_hermitianAdjoint [FiniteDimensional E W]
    {σ : E ≃+* E} (hσ : Function.Involutive σ) {H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E}
    (hH : IsHermitianForm σ H) (hnd : IsNondegenerateHermitian σ H) (a : W →ₗ[E] W) :
    ∃! aAdj : W →ₗ[E] W, IsHermitianAdjoint σ H a aAdj := by
  let b := Module.finBasis E W
  let G : Matrix (Fin (Module.finrank E W)) (Fin (Module.finrank E W)) E :=
    Matrix.of fun i j ↦ H (b i) (b j)
  have hG_inj : Function.Injective G.mulVec := gramMatrix_mulVec_injective hσ hH hnd
  have hG_unit : IsUnit G.det := by
    rw [isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    exact hv_ne (hG_inj (hv0.trans (Matrix.mulVec_zero G).symm))
  have hG_inv : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G hG_unit
  let A : Matrix (Fin (Module.finrank E W)) (Fin (Module.finrank E W)) E :=
    LinearMap.toMatrix b b a
  let A_adj : Matrix (Fin (Module.finrank E W)) (Fin (Module.finrank E W)) E :=
    (G⁻¹ * A.transpose * G).map σ
  let aAdj : W →ₗ[E] W := Matrix.toLin b b A_adj
  have hG_mul_adj : G * A_adj.map σ = A.transpose * G := by
    have hmap : A_adj.map σ = G⁻¹ * A.transpose * G := by
      ext i j
      simp only [Matrix.map_apply, A_adj]
      exact hσ _
    rw [hmap, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hG_inv, Matrix.one_mul]
  have hadj_basis : ∀ i j, H (a (b i)) (b j) = H (b i) (aAdj (b j)) := fun i j ↦ by
    have hL : H (a (b i)) (b j) = (A.transpose * G) i j := by
      rw [← b.sum_repr (a (b i)), map_sum, LinearMap.sum_apply]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, A, LinearMap.toMatrix_apply, G,
        Matrix.of_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hR : H (b i) (aAdj (b j)) = (G * A_adj.map σ) i j := by
      rw [← b.sum_repr (aAdj (b j)), map_sum]
      simp only [Matrix.mul_apply, G, Matrix.of_apply, Matrix.map_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [(H (b i)).map_smulₛₗ]
      simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, smul_eq_mul]
      have hrepr : b.repr (aAdj (b j)) k = A_adj k j := by
        rw [← LinearMap.toMatrix_apply b b aAdj, LinearMap.toMatrix_toLin]
      rw [hrepr, mul_comm]
    rw [hL, hR, hG_mul_adj]
  have hadj_all : IsHermitianAdjoint σ H a aAdj := fun x y ↦ by
    have hleft : ∀ j, H (a x) (b j) = H x (aAdj (b j)) := fun j ↦ by
      rw [← b.sum_repr x, map_sum, map_sum, LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, hadj_basis i j]
    rw [← b.sum_repr y, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.map_smul aAdj, (H (a x)).map_smulₛₗ, (H x).map_smulₛₗ, hleft j]
  refine ⟨aAdj, hadj_all, fun f hf ↦ ?_⟩
  ext x
  exact sub_eq_zero.mp (hnd.eq_zero_of_right hH fun y ↦ by
    rw [map_sub, ← hf y x, ← hadj_all y x, sub_self])

/-- The unique $H$-adjoint $a^* \in \mathrm{End}_E(W)$ of an operator $a \in \mathrm{End}_E(W)$
on a finite-dimensional nondegenerate $\sigma$-Hermitian space. -/
noncomputable def hermitianAdjoint [FiniteDimensional E W]
    {σ : E ≃+* E} (hσ : Function.Involutive σ) {H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E}
    (hH : IsHermitianForm σ H) (hnd : IsNondegenerateHermitian σ H) (a : W →ₗ[E] W) :
    W →ₗ[E] W :=
  (existsUnique_hermitianAdjoint hσ hH hnd a).choose

/-- Characterization of `hermitianAdjoint`. -/
theorem isHermitianAdjoint_hermitianAdjoint [FiniteDimensional E W]
    {σ : E ≃+* E} (hσ : Function.Involutive σ) {H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E}
    (hH : IsHermitianForm σ H) (hnd : IsNondegenerateHermitian σ H) (a : W →ₗ[E] W) :
    IsHermitianAdjoint σ H a (hermitianAdjoint hσ hH hnd a) :=
  (existsUnique_hermitianAdjoint hσ hH hnd a).choose_spec.1

/-- Uniqueness of `hermitianAdjoint`. -/
theorem eq_hermitianAdjoint_of_isHermitianAdjoint [FiniteDimensional E W]
    {σ : E ≃+* E} (hσ : Function.Involutive σ) {H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E}
    (hH : IsHermitianForm σ H) (hnd : IsNondegenerateHermitian σ H) {a aAdj : W →ₗ[E] W}
    (h : IsHermitianAdjoint σ H a aAdj) :
    aAdj = hermitianAdjoint hσ hH hnd a :=
  (existsUnique_hermitianAdjoint hσ hH hnd a).choose_spec.2 aAdj h

/-- Adjoint of the identity is the identity. -/
@[simp]
theorem hermitianAdjoint_id [FiniteDimensional E W]
    {σ : E ≃+* E} (hσ : Function.Involutive σ) {H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E}
    (hH : IsHermitianForm σ H) (hnd : IsNondegenerateHermitian σ H) :
    hermitianAdjoint hσ hH hnd LinearMap.id = LinearMap.id :=
  (eq_hermitianAdjoint_of_isHermitianAdjoint hσ hH hnd fun _ _ ↦ rfl).symm

/-- Adjoint reverses composition: $(a \circ b)^* = b^* \circ a^*$. -/
theorem hermitianAdjoint_comp [FiniteDimensional E W]
    {σ : E ≃+* E} (hσ : Function.Involutive σ) {H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E}
    (hH : IsHermitianForm σ H) (hnd : IsNondegenerateHermitian σ H) (a b : W →ₗ[E] W) :
    hermitianAdjoint hσ hH hnd (a.comp b) =
      (hermitianAdjoint hσ hH hnd b).comp (hermitianAdjoint hσ hH hnd a) := by
  symm
  refine eq_hermitianAdjoint_of_isHermitianAdjoint hσ hH hnd fun x y ↦ ?_
  rw [LinearMap.comp_apply, isHermitianAdjoint_hermitianAdjoint,
    isHermitianAdjoint_hermitianAdjoint, LinearMap.comp_apply]

/-- Adjoint is an involution: $(a^*)^* = a$. -/
@[simp]
theorem hermitianAdjoint_involutive [FiniteDimensional E W]
    {σ : E ≃+* E} (hσ : Function.Involutive σ) {H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E}
    (hH : IsHermitianForm σ H) (hnd : IsNondegenerateHermitian σ H) (a : W →ₗ[E] W) :
    hermitianAdjoint hσ hH hnd (hermitianAdjoint hσ hH hnd a) = a := by
  symm
  refine eq_hermitianAdjoint_of_isHermitianAdjoint hσ hH hnd fun x y ↦ ?_
  have hH' := (isHermitianForm_iff σ H).mp hH
  rw [hH' y (hermitianAdjoint hσ hH hnd a x),
    ← isHermitianAdjoint_hermitianAdjoint hσ hH hnd a y x, hH' (a y) x]

/-- The $H$-adjoint of a unitary element $g \in U(W)$ is its inverse $g^{-1}$. -/
theorem hermitianAdjoint_unitary [FiniteDimensional E W]
    {σ : E ≃+* E} (hσ : Function.Involutive σ) {H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E}
    (hH : IsHermitianForm σ H) (hnd : IsNondegenerateHermitian σ H) (g : UnitaryGroup σ H) :
    hermitianAdjoint hσ hH hnd g.1.toLinearMap = g.1.symm.toLinearMap := by
  symm
  refine eq_hermitianAdjoint_of_isHermitianAdjoint hσ hH hnd fun x y ↦ ?_
  have h := (mem_hermitianIsometryGroup_iff σ H g.1).mp g.2 x (g.1.symm y)
  simpa using h

/-- Determinant of the $H$-adjoint: $\det(a^*) = \sigma(\det(a))$. -/
theorem det_hermitianAdjoint [FiniteDimensional E W]
    {σ : E ≃+* E} (hσ : Function.Involutive σ) {H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E}
    (hH : IsHermitianForm σ H) (hnd : IsNondegenerateHermitian σ H) (a : W →ₗ[E] W) :
    LinearMap.det (hermitianAdjoint hσ hH hnd a) = σ (LinearMap.det a) := by
  let b := Module.finBasis E W
  let G : Matrix (Fin (Module.finrank E W)) (Fin (Module.finrank E W)) E :=
    Matrix.of fun i j ↦ H (b i) (b j)
  let A : Matrix (Fin (Module.finrank E W)) (Fin (Module.finrank E W)) E :=
    LinearMap.toMatrix b b a
  let B : Matrix (Fin (Module.finrank E W)) (Fin (Module.finrank E W)) E :=
    LinearMap.toMatrix b b (hermitianAdjoint hσ hH hnd a)
  have hG_inj : Function.Injective G.mulVec := gramMatrix_mulVec_injective hσ hH hnd
  have hG_det : G.det ≠ 0 := by
    intro hdet
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    exact hv_ne (hG_inj (hv0.trans (Matrix.mulVec_zero G).symm))
  have hmat : A.transpose * G = G * B.map σ := by
    ext i j
    have hL : H (a (b i)) (b j) = (A.transpose * G) i j := by
      rw [← b.sum_repr (a (b i)), map_sum, LinearMap.sum_apply]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, A, LinearMap.toMatrix_apply, G,
        Matrix.of_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hR : H (b i) (hermitianAdjoint hσ hH hnd a (b j)) = (G * B.map σ) i j := by
      rw [← b.sum_repr (hermitianAdjoint hσ hH hnd a (b j)), map_sum]
      simp only [Matrix.mul_apply, G, Matrix.of_apply, Matrix.map_apply, B,
        LinearMap.toMatrix_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [(H (b i)).map_smulₛₗ]
      simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, smul_eq_mul, mul_comm]
    rw [← hL, ← hR, isHermitianAdjoint_hermitianAdjoint]
  have hdet_eq := congrArg Matrix.det hmat
  have hmap_det : (B.map σ).det = σ B.det := (RingHom.map_det σ.toRingHom B).symm
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hmap_det] at hdet_eq
  have hB : σ B.det = A.det := mul_left_cancel₀ hG_det (by
    calc G.det * σ B.det = A.det * G.det := hdet_eq.symm
      _ = G.det * A.det := mul_comm _ _)
  rw [← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix b]
  change B.det = σ A.det
  rw [← hB, hσ]

/-- Norm-one determinant identity for unitary elements: $\det(g) \sigma(\det(g)) = 1$. -/
theorem det_unitary_mul_sigma_eq_one [FiniteDimensional E W]
    {σ : E ≃+* E} (hσ : Function.Involutive σ) {H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E}
    (hH : IsHermitianForm σ H) (hnd : IsNondegenerateHermitian σ H) (g : UnitaryGroup σ H) :
    LinearMap.det g.1.toLinearMap * σ (LinearMap.det g.1.toLinearMap) = 1 := by
  rw [← det_hermitianAdjoint hσ hH hnd g.1.toLinearMap, hermitianAdjoint_unitary,
    ← LinearMap.det_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
    LinearEquiv.refl_toLinearMap, LinearMap.det_id]

/-- The $H$-adjoint of a linear equivalence $a \in \mathrm{GL}_E(W)$ as a linear equivalence
$a^* \in \mathrm{GL}_E(W)$. -/
noncomputable def hermitianAdjointEquiv [FiniteDimensional E W]
    {σ : E ≃+* E} (hσ : Function.Involutive σ) {H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E}
    (hH : IsHermitianForm σ H) (hnd : IsNondegenerateHermitian σ H) (a : W ≃ₗ[E] W) :
    W ≃ₗ[E] W :=
  LinearEquiv.ofLinearMap (hermitianAdjoint hσ hH hnd a.toLinearMap)
    (hermitianAdjoint hσ hH hnd a.symm.toLinearMap)
    (by
      rw [← hermitianAdjoint_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
        LinearEquiv.refl_toLinearMap, hermitianAdjoint_id])
    (by
      rw [← hermitianAdjoint_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
        LinearEquiv.refl_toLinearMap, hermitianAdjoint_id])

/-- Underlying linear map of `hermitianAdjointEquiv`. -/
@[simp]
theorem hermitianAdjointEquiv_toLinearMap [FiniteDimensional E W]
    {σ : E ≃+* E} (hσ : Function.Involutive σ) {H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E}
    (hH : IsHermitianForm σ H) (hnd : IsNondegenerateHermitian σ H) (a : W ≃ₗ[E] W) :
    (hermitianAdjointEquiv hσ hH hnd a).toLinearMap = hermitianAdjoint hσ hH hnd a.toLinearMap := by
  rfl

/-- Underlying linear map of `(hermitianAdjointEquiv ...).symm`. -/
@[simp]
theorem hermitianAdjointEquiv_symm_toLinearMap [FiniteDimensional E W]
    {σ : E ≃+* E} (hσ : Function.Involutive σ) {H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E}
    (hH : IsHermitianForm σ H) (hnd : IsNondegenerateHermitian σ H) (a : W ≃ₗ[E] W) :
    (hermitianAdjointEquiv hσ hH hnd a).symm.toLinearMap =
      hermitianAdjoint hσ hH hnd a.symm.toLinearMap := by
  rfl

/-- The Siegel Levi embedding $m : \mathrm{GL}_E(W) \hookrightarrow U(W^\square)$ on a
finite-dimensional nondegenerate $\sigma$-Hermitian space. -/
noncomputable def siegelLeviEmbed [FiniteDimensional E W]
    {σ : E ≃+* E} (hσ : Function.Involutive σ) {H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E}
    (hH : IsHermitianForm σ H) (hnd : IsNondegenerateHermitian σ H) (h2 : IsUnit (2 : E)) :
    (W ≃ₗ[E] W) →* UnitaryGroup σ (doubledHermitianForm σ H) where
  toFun a :=
    siegelLeviElemOfAdjoint hσ hH h2 a (hermitianAdjointEquiv hσ hH hnd a)
      (by
        rw [hermitianAdjointEquiv_toLinearMap]
        exact isHermitianAdjoint_hermitianAdjoint hσ hH hnd a.toLinearMap)
  map_one' := by
    apply Subtype.ext; apply LinearEquiv.ext; intro p
    set q := (polarizationEquiv h2).symm p
    have hp : p = polarizationEquiv h2 q := ((polarizationEquiv h2).apply_symm_apply p).symm
    rw [hp]
    have hadj1 : IsHermitianAdjoint σ H (1 : W ≃ₗ[E] W).toLinearMap
        (hermitianAdjointEquiv hσ hH hnd 1).toLinearMap := by
      rw [hermitianAdjointEquiv_toLinearMap]
      exact isHermitianAdjoint_hermitianAdjoint hσ hH hnd (1 : W ≃ₗ[E] W).toLinearMap
    change (siegelLeviElemOfAdjoint hσ hH h2 1 (hermitianAdjointEquiv hσ hH hnd 1) hadj1).1
      (polarizationEquiv h2 (q.1, q.2)) = polarizationEquiv h2 (q.1, q.2)
    rw [siegelLeviElemOfAdjoint_polarizationEquiv]
    congr 1; ext
    · rfl
    · change hermitianAdjoint hσ hH hnd (LinearEquiv.refl E W).symm.toLinearMap q.2 = q.2
      simp [hermitianAdjoint_id]
  map_mul' a b := by
    apply Subtype.ext; apply LinearEquiv.ext; intro p
    set q := (polarizationEquiv h2).symm p
    have hp : p = polarizationEquiv h2 q := ((polarizationEquiv h2).apply_symm_apply p).symm
    rw [hp]
    have hadjab : IsHermitianAdjoint σ H (a * b).toLinearMap
        (hermitianAdjointEquiv hσ hH hnd (a * b)).toLinearMap := by
      rw [hermitianAdjointEquiv_toLinearMap]
      exact isHermitianAdjoint_hermitianAdjoint hσ hH hnd (a * b).toLinearMap
    have hadja : IsHermitianAdjoint σ H a.toLinearMap
        (hermitianAdjointEquiv hσ hH hnd a).toLinearMap := by
      rw [hermitianAdjointEquiv_toLinearMap]
      exact isHermitianAdjoint_hermitianAdjoint hσ hH hnd a.toLinearMap
    have hadjb : IsHermitianAdjoint σ H b.toLinearMap
        (hermitianAdjointEquiv hσ hH hnd b).toLinearMap := by
      rw [hermitianAdjointEquiv_toLinearMap]
      exact isHermitianAdjoint_hermitianAdjoint hσ hH hnd b.toLinearMap
    change (siegelLeviElemOfAdjoint hσ hH h2 (a * b)
        (hermitianAdjointEquiv hσ hH hnd (a * b)) hadjab).1 (polarizationEquiv h2 (q.1, q.2)) =
      (siegelLeviElemOfAdjoint hσ hH h2 a (hermitianAdjointEquiv hσ hH hnd a) hadja).1
        ((siegelLeviElemOfAdjoint hσ hH h2 b (hermitianAdjointEquiv hσ hH hnd b) hadjb).1
          (polarizationEquiv h2 (q.1, q.2)))
    rw [siegelLeviElemOfAdjoint_polarizationEquiv, siegelLeviElemOfAdjoint_polarizationEquiv,
      siegelLeviElemOfAdjoint_polarizationEquiv]
    congr 1; ext
    · rfl
    · change hermitianAdjoint hσ hH hnd (a * b).symm.toLinearMap q.2 =
        hermitianAdjoint hσ hH hnd a.symm.toLinearMap
          (hermitianAdjoint hσ hH hnd b.symm.toLinearMap q.2)
      have hsymm : (a * b).symm.toLinearMap = b.symm.toLinearMap.comp a.symm.toLinearMap := by
        ext w; rfl
      rw [hsymm, hermitianAdjoint_comp, LinearMap.comp_apply]

/-- Unfolding formula for `siegelLeviEmbed`. -/
theorem siegelLeviEmbed_apply [FiniteDimensional E W]
    {σ : E ≃+* E} (hσ : Function.Involutive σ) {H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E}
    (hH : IsHermitianForm σ H) (hnd : IsNondegenerateHermitian σ H) (h2 : IsUnit (2 : E))
    (a : W ≃ₗ[E] W) :
    siegelLeviEmbed hσ hH hnd h2 a =
      siegelLeviElemOfAdjoint hσ hH h2 a (hermitianAdjointEquiv hσ hH hnd a) (by
        rw [hermitianAdjointEquiv_toLinearMap]
        exact isHermitianAdjoint_hermitianAdjoint hσ hH hnd a.toLinearMap) := by rfl

/-- Every element in the image of `siegelLeviEmbed` belongs to `siegelLevi`. -/
theorem siegelLeviEmbed_mem_siegelLevi [FiniteDimensional E W]
    {σ : E ≃+* E} (hσ : Function.Involutive σ) {H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E}
    (hH : IsHermitianForm σ H) (hnd : IsNondegenerateHermitian σ H) (h2 : IsUnit (2 : E))
    (a : W ≃ₗ[E] W) :
    siegelLeviEmbed hσ hH hnd h2 a ∈ siegelLevi σ H :=
  siegelLeviElemOfAdjoint_mem_siegelLevi hσ hH h2 a (hermitianAdjointEquiv hσ hH hnd a) (by
    rw [hermitianAdjointEquiv_toLinearMap]
    exact isHermitianAdjoint_hermitianAdjoint hσ hH hnd a.toLinearMap)

/-- Every element in the image of `siegelLeviEmbed` belongs to `siegelParabolic`. -/
theorem siegelLeviEmbed_mem_siegelParabolic [FiniteDimensional E W]
    {σ : E ≃+* E} (hσ : Function.Involutive σ) {H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E}
    (hH : IsHermitianForm σ H) (hnd : IsNondegenerateHermitian σ H) (h2 : IsUnit (2 : E))
    (a : W ≃ₗ[E] W) :
    siegelLeviEmbed hσ hH hnd h2 a ∈ siegelParabolic σ H :=
  siegelLevi_le_siegelParabolic σ H (siegelLeviEmbed_mem_siegelLevi hσ hH hnd h2 a)

/-- `siegelLeviEmbed` is a section of `siegelLeviProj`. -/
@[simp]
theorem siegelLeviProj_siegelLeviEmbed [FiniteDimensional E W]
    {σ : E ≃+* E} (hσ : Function.Involutive σ) {H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E}
    (hH : IsHermitianForm σ H) (hnd : IsNondegenerateHermitian σ H) (h2 : IsUnit (2 : E))
    (a : W ≃ₗ[E] W) :
    siegelLeviProj σ H
      ⟨siegelLeviEmbed hσ hH hnd h2 a,
        siegelLeviEmbed_mem_siegelParabolic hσ hH hnd h2 a⟩ = a := by
  ext w
  rw [siegelLeviProj_apply]
  change ((siegelLeviEmbed hσ hH hnd h2 a).1 (w, w)).1 = a w
  rw [siegelLeviEmbed_apply, siegelLeviElemOfAdjoint_diag]

/-- On $U(W)$, the Siegel Levi embedding coincides with the diagonal doubling embedding. -/
theorem siegelLeviEmbed_unitary_eq_doublingDiagEmbed [FiniteDimensional E W]
    {σ : E ≃+* E} (hσ : Function.Involutive σ) {H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E}
    (hH : IsHermitianForm σ H) (hnd : IsNondegenerateHermitian σ H) (h2 : IsUnit (2 : E))
    (g : UnitaryGroup σ H) :
    siegelLeviEmbed hσ hH hnd h2 g.1 = doublingDiagEmbed σ H g := by
  apply Subtype.ext; apply LinearEquiv.ext; intro p
  set q := (polarizationEquiv h2).symm p
  have hp : p = polarizationEquiv h2 q := ((polarizationEquiv h2).apply_symm_apply p).symm
  rw [hp, siegelLeviEmbed_apply]
  change (siegelLeviElemOfAdjoint hσ hH h2 g.1 (hermitianAdjointEquiv hσ hH hnd g.1) _).1
      (polarizationEquiv h2 (q.1, q.2)) =
    (doublingDiagEmbed σ H g).1 (polarizationEquiv h2 (q.1, q.2))
  rw [siegelLeviElemOfAdjoint_polarizationEquiv]
  have hsymm : (hermitianAdjointEquiv hσ hH hnd g.1).symm q.2 = g.1 q.2 := by
    change hermitianAdjoint hσ hH hnd g.1.symm.toLinearMap q.2 = g.1 q.2
    have h1 := hermitianAdjoint_unitary hσ hH hnd g⁻¹
    change hermitianAdjoint hσ hH hnd g.1.symm.toLinearMap = g.1.toLinearMap at h1
    rw [h1]; rfl
  rw [hsymm, polarizationEquiv_apply, polarizationEquiv_apply, doublingDiagEmbed_apply,
    map_add, map_sub]

/-- Determinant of the conjugate-inverse $(a^*)^{-1}$ equals $\sigma(\det a)^{-1}$. -/
theorem det_conjInv_eq [FiniteDimensional E W]
    {σ : E ≃+* E} (hσ : Function.Involutive σ) {H : W →ₗ[E] W →ₛₗ[σ.toRingHom] E}
    (hH : IsHermitianForm σ H) (hnd : IsNondegenerateHermitian σ H) (a : W ≃ₗ[E] W) :
    LinearMap.det (hermitianAdjointEquiv hσ hH hnd a).symm.toLinearMap =
      (σ (LinearMap.det a.toLinearMap))⁻¹ := by
  have hmul : LinearMap.det (hermitianAdjointEquiv hσ hH hnd a).symm.toLinearMap *
      LinearMap.det (hermitianAdjointEquiv hσ hH hnd a).toLinearMap = 1 := by
    rw [← LinearMap.det_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
      LinearEquiv.refl_toLinearMap, LinearMap.det_id]
  have hdet : LinearMap.det (hermitianAdjointEquiv hσ hH hnd a).toLinearMap =
      σ (LinearMap.det a.toLinearMap) := det_hermitianAdjoint hσ hH hnd a.toLinearMap
  rw [hdet] at hmul
  exact eq_inv_of_mul_eq_one_left hmul

end FiniteDimAdjoint

end UnitaryDoubling
