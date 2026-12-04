module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Symplectic Picard–Lefschetz Transvections and Dieudonné–Artin Generation

Over any field $K$ (including $\mathbb{F}_2$), we prove Dieudonné–Artin transvection generation
(`spTransvectionSubgroup_eq_top`), deduce $\det g = 1$, bridge to `Matrix.symplecticGroup`,
establish the connected root-graph irreducibility criterion and two-transvection generation of
$\mathrm{SL}_2(\mathbb{Z}/n\mathbb{Z}) \simeq \mathrm{Sp}_2(\mathbb{Z}/n\mathbb{Z})$, and prove
sharpness on orthogonal splittings and $K^4$. Companion: `SymplecticTransvection.tex`
(`\label{sec:symp-transv}`); Artin (1957), Hall (2008), Harris–Shepherd-Barron–Taylor (2010).
-/

@[expose] public section

namespace NumberTheory.GaloisRepresentations.SymplecticTransvection

open LinearMap (BilinForm)
open Matrix

universe u v

private theorem map_mem_of_mem_closure {G₁ G₂ : Type*} [Group G₁] [Group G₂] {S : Set G₁}
    {H : Subgroup G₂} (φ : G₁ →* G₂) (hS : ∀ s ∈ S, φ s ∈ H) {x : G₁}
    (hx : x ∈ Subgroup.closure S) : φ x ∈ H := by
  refine Subgroup.closure_induction hS ?_ (fun a b _ _ ha hb ↦ ?_) (fun a _ ha ↦ ?_) hx
  · rw [map_one]
    exact H.one_mem
  · rw [map_mul]
    exact H.mul_mem ha hb
  · rw [map_inv]
    exact H.inv_mem ha

/-! ### 1. Symplectic Automorphisms and Picard–Lefschetz Transvections -/

section CommRing

variable {R : Type u} {V : Type v} [CommRing R] [AddCommGroup V] [Module R V]

/-- The subgroup of $R$-linear automorphisms of $V$ preserving a bilinear form $\omega$. -/
def SymplecticAut (ω : BilinForm R V) : Subgroup (V ≃ₗ[R] V) where
  carrier := {g | ∀ u w : V, ω (g u) (g w) = ω u w}
  one_mem' _ _ := rfl
  mul_mem' {g₁ g₂} hg₁ hg₂ u w := (hg₁ (g₂ u) (g₂ w)).trans (hg₂ u w)
  inv_mem' {g} hg u w := by simpa using (hg (g.symm u) (g.symm w)).symm

/-- Membership in `SymplecticAut ω` means preserving $\omega$ on every pair of vectors. -/
theorem mem_symplecticAut_iff {ω : BilinForm R V} {g : V ≃ₗ[R] V} :
    g ∈ SymplecticAut ω ↔ ∀ u w : V, ω (g u) (g w) = ω u w := Iff.rfl

/-- Every element of `SymplecticAut ω` preserves the pairing $\omega$. -/
theorem symplecticAut_preserve {ω : BilinForm R V} (g : SymplecticAut ω) (u w : V) :
    ω ((g : V ≃ₗ[R] V) u) ((g : V ≃ₗ[R] V) w) = ω u w := g.2 u w

/-- The inverse of an element of `SymplecticAut ω` preserves the pairing $\omega$. -/
theorem symplecticAut_inv_preserve {ω : BilinForm R V} (g : SymplecticAut ω) (u w : V) :
    ω (((g⁻¹ : SymplecticAut ω) : V ≃ₗ[R] V) u) (((g⁻¹ : SymplecticAut ω) : V ≃ₗ[R] V) w) =
      ω u w := (g⁻¹ : SymplecticAut ω).2 u w

/-- Underlying $R$-linear endomorphism $v \mapsto v + c \cdot (\omega(v, \delta) \cdot \delta)$. -/
def spTransvectionLin (ω : BilinForm R V) (δ : V) (c : R) : V →ₗ[R] V where
  toFun v := v + c • (ω v δ • δ)
  map_add' u w := by
    rw [ω.add_left, add_smul, smul_add]
    abel
  map_smul' r v := by
    simp only [ω.smul_left, RingHom.id_apply, smul_add, ← mul_smul]
    congr 2
    ring

/-- Evaluation of `spTransvectionLin`. -/
theorem spTransvectionLin_apply (ω : BilinForm R V) (δ : V) (c : R) (v : V) :
    spTransvectionLin ω δ c v = v + c • (ω v δ • δ) := rfl

/-- At scalar parameter $0$, `spTransvectionLin` is the identity linear map. -/
@[simp]
theorem spTransvectionLin_zero_right (ω : BilinForm R V) (δ : V) :
    spTransvectionLin ω δ 0 = LinearMap.id :=
  LinearMap.ext fun v ↦ by simp [spTransvectionLin_apply]

/-- Composing two `spTransvectionLin` maps along the same root vector adds their parameters. -/
theorem spTransvectionLin_comp_same (ω : BilinForm R V) (hAlt : ω.IsAlt) (δ : V) (c₁ c₂ : R) :
    (spTransvectionLin ω δ c₁).comp (spTransvectionLin ω δ c₂) =
      spTransvectionLin ω δ (c₁ + c₂) := by
  ext v
  simp only [LinearMap.comp_apply, spTransvectionLin_apply]
  rw [ω.add_left, ω.smul_left, ω.smul_left, hAlt.self_eq_zero δ, mul_zero, mul_zero, add_zero,
    add_smul, add_assoc, add_comm (c₂ • (ω v δ • δ))]

/-- Linear equivalence underlying a symplectic transvection along $\delta$ with scalar $c$. -/
def spTransvectionEquiv (ω : BilinForm R V) (hAlt : ω.IsAlt) (δ : V) (c : R) : V ≃ₗ[R] V :=
  LinearEquiv.ofLinearMap (spTransvectionLin ω δ c) (spTransvectionLin ω δ (-c))
    (by rw [spTransvectionLin_comp_same ω hAlt δ, add_neg_cancel, spTransvectionLin_zero_right])
    (by rw [spTransvectionLin_comp_same ω hAlt δ, neg_add_cancel, spTransvectionLin_zero_right])

/-- The Picard–Lefschetz symplectic transvection as an element of `SymplecticAut ω`. -/
def spTransvection (ω : BilinForm R V) (hAlt : ω.IsAlt) (δ : V) (c : R) : SymplecticAut ω :=
  ⟨spTransvectionEquiv ω hAlt δ c, fun u w ↦ by
    change ω (u + c • (ω u δ • δ)) (w + c • (ω w δ • δ)) = ω u w
    rw [ω.add_left, ω.add_right, ω.add_right, ω.smul_left, ω.smul_left, ω.smul_right,
      ω.smul_right, ω.smul_right, ω.smul_right, ω.smul_left, ω.smul_left, hAlt.self_eq_zero δ,
      (hAlt.neg_eq w δ).symm]
    ring⟩

/-- Action of `spTransvection ω hAlt δ c` on a vector $v \in V$. -/
theorem spTransvection_apply (ω : BilinForm R V) (hAlt : ω.IsAlt) (δ : V) (c : R) (v : V) :
    ((spTransvection ω hAlt δ c : SymplecticAut ω) : V ≃ₗ[R] V) v = v + c • (ω v δ • δ) := rfl

/-- A symplectic transvection with scalar parameter $0$ is the identity automorphism. -/
@[simp]
theorem spTransvection_zero_right (ω : BilinForm R V) (hAlt : ω.IsAlt) (δ : V) :
    spTransvection ω hAlt δ 0 = 1 :=
  Subtype.ext (LinearEquiv.ext fun v ↦ by simp [spTransvection_apply])

/-- A symplectic transvection along the zero root vector is the identity automorphism. -/
theorem spTransvection_zero_left (ω : BilinForm R V) (hAlt : ω.IsAlt) (c : R) :
    spTransvection ω hAlt 0 c = 1 :=
  Subtype.ext (LinearEquiv.ext fun v ↦ by simp [spTransvection_apply])

/-- Symplectic transvections along $\delta$ add their scalar parameters under multiplication. -/
theorem spTransvection_add (ω : BilinForm R V) (hAlt : ω.IsAlt) (δ : V) (c₁ c₂ : R) :
    spTransvection ω hAlt δ (c₁ + c₂) = spTransvection ω hAlt δ c₁ * spTransvection ω hAlt δ c₂ :=
  Subtype.ext (LinearEquiv.ext fun v ↦
    (LinearMap.congr_fun (spTransvectionLin_comp_same ω hAlt δ c₁ c₂) v).symm)

/-- Inverting a symplectic transvection negates its scalar parameter. -/
theorem spTransvection_inv (ω : BilinForm R V) (hAlt : ω.IsAlt) (δ : V) (c : R) :
    (spTransvection ω hAlt δ c)⁻¹ = spTransvection ω hAlt δ (-c) :=
  inv_eq_of_mul_eq_one_right
    (by rw [← spTransvection_add, add_neg_cancel, spTransvection_zero_right])

/-- Scaling the root vector by $a \in R$ scales the transvection parameter by $a^2$. -/
theorem spTransvection_smul_vec (ω : BilinForm R V) (hAlt : ω.IsAlt) (a : R) (δ : V) (c : R) :
    spTransvection ω hAlt (a • δ) c = spTransvection ω hAlt δ (c * a ^ 2) := by
  refine Subtype.ext (LinearEquiv.ext fun v ↦ ?_)
  simp only [spTransvection_apply, ω.smul_right, ← mul_smul]
  congr 2
  ring

/-- One-parameter group homomorphism from `Multiplicative R` into `SymplecticAut ω`. -/
def spTransvectionHom (ω : BilinForm R V) (hAlt : ω.IsAlt) (δ : V) :
    Multiplicative R →* SymplecticAut ω where
  toFun c := spTransvection ω hAlt δ (Multiplicative.toAdd c)
  map_one' := spTransvection_zero_right ω hAlt δ
  map_mul' c₁ c₂ := spTransvection_add ω hAlt δ (Multiplicative.toAdd c₁) (Multiplicative.toAdd c₂)

/-- Conjugating a symplectic transvection by $g \in \mathrm{Sp}(V, \omega)$ transports $\delta$. -/
theorem conj_spTransvection (ω : BilinForm R V) (hAlt : ω.IsAlt) (g : SymplecticAut ω) (δ : V)
    (c : R) : g * spTransvection ω hAlt δ c * g⁻¹ =
      spTransvection ω hAlt ((g : V ≃ₗ[R] V) δ) c := by
  refine Subtype.ext (LinearEquiv.ext fun v ↦ ?_)
  change (g : V ≃ₗ[R] V) (((spTransvection ω hAlt δ c : SymplecticAut ω) : V ≃ₗ[R] V)
      (((g⁻¹ : SymplecticAut ω) : V ≃ₗ[R] V) v)) =
    v + c • (ω v ((g : V ≃ₗ[R] V) δ) • (g : V ≃ₗ[R] V) δ)
  have hgv := congrArg (fun x : SymplecticAut ω ↦ (x : V ≃ₗ[R] V) v) (mul_inv_cancel g)
  rw [spTransvection_apply, map_add, map_smul, map_smul,
    ← symplecticAut_preserve g (((g⁻¹ : SymplecticAut ω) : V ≃ₗ[R] V) v) δ]
  exact congrArg₂ (fun x y ↦ x + c • (ω y ((g : V ≃ₗ[R] V) δ) • (g : V ≃ₗ[R] V) δ)) hgv hgv

/-- The subgroup of `SymplecticAut ω` generated by all symplectic transvections. -/
def spTransvectionSubgroup (ω : BilinForm R V) (hAlt : ω.IsAlt) : Subgroup (SymplecticAut ω) :=
  Subgroup.closure {t | ∃ δ : V, ∃ c : R, t = spTransvection ω hAlt δ c}

/-- Every symplectic transvection belongs to `spTransvectionSubgroup ω hAlt`. -/
theorem spTransvection_mem_spTransvectionSubgroup (ω : BilinForm R V) (hAlt : ω.IsAlt) (δ : V)
    (c : R) : spTransvection ω hAlt δ c ∈ spTransvectionSubgroup ω hAlt :=
  Subgroup.subset_closure ⟨δ, c, rfl⟩

/-- `spTransvectionSubgroup ω hAlt` is normal in `SymplecticAut ω`. -/
theorem normal_spTransvectionSubgroup (ω : BilinForm R V) (hAlt : ω.IsAlt) :
    (spTransvectionSubgroup ω hAlt).Normal := by
  refine ⟨fun x hx g ↦ Subgroup.closure_induction (fun t ht ↦ ?_) (by simp)
    (fun a b _ _ ha hb ↦ ?_) (fun a _ ha ↦ ?_) hx⟩
  · rcases ht with ⟨δ, c, rfl⟩
    rw [conj_spTransvection]
    exact spTransvection_mem_spTransvectionSubgroup ω hAlt _ c
  · exact (show g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) by group) ▸
      Subgroup.mul_mem _ ha hb
  · exact (show g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ by group) ▸ Subgroup.inv_mem _ ha

/-- Two vectors $(e, f)$ form a hyperbolic pair for $\omega$ when $\omega(e, f) = 1$. -/
def IsHyperbolicPair (ω : BilinForm R V) (e f : V) : Prop := ω e f = 1

/-- Unfolding characterization of `IsHyperbolicPair`. -/
@[simp]
theorem isHyperbolicPair_iff {ω : BilinForm R V} {e f : V} :
    IsHyperbolicPair ω e f ↔ ω e f = 1 := Iff.rfl

end CommRing

/-! ### 2. Transitivity on Nonzero Vectors and Hyperbolic Pairs -/

section FieldTransitivity

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

private theorem exists_apply_ne_zero {ω : BilinForm K V} (hNondeg : ω.Nondegenerate) {u : V}
    (hu : u ≠ 0) : ∃ x : V, ω u x ≠ 0 := by
  by_contra! hall
  exact hu (hNondeg.1 u hall)

/-- The first member of a hyperbolic pair over a field is nonzero. -/
theorem IsHyperbolicPair.left_ne_zero {ω : BilinForm K V} {e f : V} (h : IsHyperbolicPair ω e f) :
    e ≠ 0 := fun h0 ↦ zero_ne_one ((ω.zero_left f).symm.trans (h0 ▸ h))

/-- The second member of a hyperbolic pair over a field is nonzero. -/
theorem IsHyperbolicPair.right_ne_zero {ω : BilinForm K V} {e f : V} (h : IsHyperbolicPair ω e f) :
    f ≠ 0 := fun h0 ↦ zero_ne_one ((ω.zero_right e).symm.trans (h0 ▸ h))

/-- A hyperbolic pair for an alternating bilinear form over a field is linearly independent. -/
theorem IsHyperbolicPair.linearIndependent {ω : BilinForm K V} (hAlt : ω.IsAlt) {e f : V}
    (hef : IsHyperbolicPair ω e f) : LinearIndependent K ![e, f] := by
  have hef1 : ω e f = 1 := hef
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  rw [Fin.sum_univ_two] at ha
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha
  fin_cases i
  · simpa [ω.add_left, ω.smul_left, hAlt.self_eq_zero f, hef1] using congrArg (fun x ↦ ω x f) ha
  · simpa [ω.add_right, ω.smul_right, hAlt.self_eq_zero e, hef1] using congrArg (fun x ↦ ω e x) ha

/-- Every nontrivial finite-dimensional nondegenerate alternating space has dimension $\ge 2$. -/
theorem two_le_finrank_of_nondegenerate [FiniteDimensional K V] [Nontrivial V] {ω : BilinForm K V}
    (hAlt : ω.IsAlt) (hNondeg : ω.Nondegenerate) : 2 ≤ Module.finrank K V := by
  obtain ⟨e, he⟩ := exists_ne (0 : V)
  obtain ⟨v₀, hv₀⟩ := exists_apply_ne_zero hNondeg he
  have hef : IsHyperbolicPair ω e ((ω e v₀)⁻¹ • v₀) := by
    rw [isHyperbolicPair_iff, ω.smul_right, inv_mul_cancel₀ hv₀]
  simpa using (hef.linearIndependent hAlt).fintype_card_le_finrank

/-- When $\omega(u, v) \ne 0$, a single transvection along $v - u$ carries $u$ to $v$. -/
theorem spTransvection_apply_eq_of_apply_ne_zero {ω : BilinForm K V} (hAlt : ω.IsAlt) {u v : V}
    (huv : ω u v ≠ 0) :
    ((spTransvection ω hAlt (v - u) (ω u v)⁻¹ : SymplecticAut ω) : V ≃ₗ[K] V) u = v := by
  rw [spTransvection_apply, ω.sub_right, hAlt.self_eq_zero u, sub_zero, ← mul_smul,
    inv_mul_cancel₀ huv, one_smul, add_sub_cancel]

/-- **Hyperplane-Avoidance Lemma**: for $u, v \ne 0$ over any field $K$ (including $\mathbb{F}_2$),
nondegeneracy supplies $w \in V$ with $\omega(u, w) \ne 0$ and $\omega(v, w) \ne 0$. -/
theorem exists_both_apply_ne_zero {ω : BilinForm K V} (hNondeg : ω.Nondegenerate) {u v : V}
    (hu : u ≠ 0) (hv : v ≠ 0) : ∃ w : V, ω u w ≠ 0 ∧ ω v w ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_apply_ne_zero hNondeg hu
  by_cases hvx : ω v x ≠ 0
  · exact ⟨x, hx, hvx⟩
  push Not at hvx
  obtain ⟨y, hy⟩ := exists_apply_ne_zero hNondeg hv
  by_cases huy : ω u y ≠ 0
  · exact ⟨y, huy, hy⟩
  push Not at huy
  exact ⟨x + y, by simpa [ω.add_right, huy] using hx, by simpa [ω.add_right, hvx] using hy⟩

/-- **Nonzero Vector Transitivity (Artin)**: `spTransvectionSubgroup ω hAlt` acts transitively on
nonzero vectors over any field $K$. -/
theorem exists_spTransvectionSubgroup_apply_eq {ω : BilinForm K V} (hAlt : ω.IsAlt)
    (hNondeg : ω.Nondegenerate) {u v : V} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ g ∈ spTransvectionSubgroup ω hAlt, ((g : SymplecticAut ω) : V ≃ₗ[K] V) u = v := by
  by_cases huv : ω u v ≠ 0
  · exact ⟨spTransvection ω hAlt (v - u) (ω u v)⁻¹,
      spTransvection_mem_spTransvectionSubgroup ω hAlt _ _,
      spTransvection_apply_eq_of_apply_ne_zero hAlt huv⟩
  · obtain ⟨w, huw, hvw⟩ := exists_both_apply_ne_zero hNondeg hu hv
    have hwv : ω w v ≠ 0 := fun h0 ↦ hvw (hAlt.eq_iff.mp h0)
    refine ⟨spTransvection ω hAlt (v - w) (ω w v)⁻¹ * spTransvection ω hAlt (w - u) (ω u w)⁻¹,
      Subgroup.mul_mem _ (spTransvection_mem_spTransvectionSubgroup ω hAlt _ _)
        (spTransvection_mem_spTransvectionSubgroup ω hAlt _ _), ?_⟩
    change ((spTransvection ω hAlt (v - w) (ω w v)⁻¹ : SymplecticAut ω) : V ≃ₗ[K] V)
      (((spTransvection ω hAlt (w - u) (ω u w)⁻¹ : SymplecticAut ω) : V ≃ₗ[K] V) u) = v
    rw [spTransvection_apply_eq_of_apply_ne_zero hAlt huw,
      spTransvection_apply_eq_of_apply_ne_zero hAlt hwv]

private theorem exists_spTransvection_fix_left_of_ne_zero {ω : BilinForm K V} (hAlt : ω.IsAlt)
    {e f₁ f₂ : V} (h₁ : IsHyperbolicPair ω e f₁) (h₂ : IsHyperbolicPair ω e f₂)
    (hf : ω f₁ f₂ ≠ 0) : ∃ g ∈ spTransvectionSubgroup ω hAlt,
      ((g : SymplecticAut ω) : V ≃ₗ[K] V) e = e ∧ ((g : SymplecticAut ω) : V ≃ₗ[K] V) f₁ = f₂ := by
  have he1 : ω e f₁ = 1 := h₁
  have he2 : ω e f₂ = 1 := h₂
  refine ⟨spTransvection ω hAlt (f₂ - f₁) (ω f₁ f₂)⁻¹,
    spTransvection_mem_spTransvectionSubgroup ω hAlt _ _, ?_,
    spTransvection_apply_eq_of_apply_ne_zero hAlt hf⟩
  rw [spTransvection_apply, ω.sub_right, he1, he2, sub_self, zero_smul, smul_zero, add_zero]

/-- Stabilizer transitivity on hyperbolic pairs $(e, f_1)$ and $(e, f_2)$ sharing $e$. -/
theorem exists_spTransvectionSubgroup_fix_left_apply_eq {ω : BilinForm K V} (hAlt : ω.IsAlt)
    {e f₁ f₂ : V} (h₁ : IsHyperbolicPair ω e f₁) (h₂ : IsHyperbolicPair ω e f₂) :
    ∃ g ∈ spTransvectionSubgroup ω hAlt,
      ((g : SymplecticAut ω) : V ≃ₗ[K] V) e = e ∧ ((g : SymplecticAut ω) : V ≃ₗ[K] V) f₁ = f₂ := by
  by_cases hf : ω f₁ f₂ ≠ 0
  · exact exists_spTransvection_fix_left_of_ne_zero hAlt h₁ h₂ hf
  · push Not at hf
    have he1 : ω e f₁ = 1 := h₁
    have he2 : ω e f₂ = 1 := h₂
    have hew : IsHyperbolicPair ω e (e + f₁) := by
      rw [isHyperbolicPair_iff, ω.add_right, hAlt.self_eq_zero e, he1, zero_add]
    have hf₁w : ω f₁ (e + f₁) ≠ 0 := by
      rw [ω.add_right, hAlt.self_eq_zero f₁, add_zero, ← hAlt.neg_eq e f₁, he1]
      exact neg_ne_zero.mpr one_ne_zero
    have hwf₂ : ω (e + f₁) f₂ ≠ 0 := by
      rw [ω.add_left, he2, hf, add_zero]
      exact one_ne_zero
    obtain ⟨g₁, hg₁, hg₁e, hg₁f⟩ := exists_spTransvection_fix_left_of_ne_zero hAlt h₁ hew hf₁w
    obtain ⟨g₂, hg₂, hg₂e, hg₂w⟩ := exists_spTransvection_fix_left_of_ne_zero hAlt hew h₂ hwf₂
    refine ⟨g₂ * g₁, Subgroup.mul_mem _ hg₂ hg₁, ?_, ?_⟩
    · change ((g₂ : SymplecticAut ω) : V ≃ₗ[K] V) (((g₁ : SymplecticAut ω) : V ≃ₗ[K] V) e) = e
      rw [hg₁e, hg₂e]
    · change ((g₂ : SymplecticAut ω) : V ≃ₗ[K] V) (((g₁ : SymplecticAut ω) : V ≃ₗ[K] V) f₁) = f₂
      rw [hg₁f, hg₂w]

/-- **Hyperbolic Pair Transitivity (Artin)**: `spTransvectionSubgroup ω hAlt` acts transitively on
hyperbolic pairs over any field $K$. -/
theorem exists_spTransvectionSubgroup_hyperbolicPair_eq {ω : BilinForm K V} (hAlt : ω.IsAlt)
    (hNondeg : ω.Nondegenerate) {e₁ f₁ e₂ f₂ : V} (h₁ : IsHyperbolicPair ω e₁ f₁)
    (h₂ : IsHyperbolicPair ω e₂ f₂) : ∃ g ∈ spTransvectionSubgroup ω hAlt,
      ((g : SymplecticAut ω) : V ≃ₗ[K] V) e₁ = e₂ ∧
        ((g : SymplecticAut ω) : V ≃ₗ[K] V) f₁ = f₂ := by
  obtain ⟨g₁, hg₁, hg₁e⟩ :=
    exists_spTransvectionSubgroup_apply_eq hAlt hNondeg h₁.left_ne_zero h₂.left_ne_zero
  have h₁' : IsHyperbolicPair ω e₂ (((g₁ : SymplecticAut ω) : V ≃ₗ[K] V) f₁) :=
    (hg₁e ▸ symplecticAut_preserve g₁ e₁ f₁).trans h₁
  obtain ⟨g₂, hg₂, hg₂e, hg₂f⟩ := exists_spTransvectionSubgroup_fix_left_apply_eq hAlt h₁' h₂
  refine ⟨g₂ * g₁, Subgroup.mul_mem _ hg₂ hg₁, ?_, hg₂f⟩
  change ((g₂ : SymplecticAut ω) : V ≃ₗ[K] V) (((g₁ : SymplecticAut ω) : V ≃ₗ[K] V) e₁) = e₂
  rw [hg₁e, hg₂e]

end FieldTransitivity

/-! ### 3. Dieudonné–Artin Generation, Determinant One, and Matrix Bridge -/

section DieudonneArtin

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

private theorem disjoint_span_hyperbolicPair_orthogonal {ω : BilinForm K V} (hAlt : ω.IsAlt)
    {e f : V} (hef : IsHyperbolicPair ω e f) :
    Disjoint (Submodule.span K ({e, f} : Set V))
      (ω.orthogonal (Submodule.span K ({e, f} : Set V))) := by
  have hef1 : ω e f = 1 := hef
  rw [Submodule.disjoint_def]
  intro x hx hxo
  rcases Submodule.mem_span_pair.mp hx with ⟨a, b, rfl⟩
  have hb : b = 0 := by
    simpa [ω.add_right, ω.smul_right, hAlt.self_eq_zero e, hef1] using
      BilinForm.mem_orthogonal_iff.mp hxo e (Submodule.subset_span (by simp))
  have ha : a = 0 := by
    have h2 := BilinForm.mem_orthogonal_iff.mp hxo f (Submodule.subset_span (by simp))
    rwa [hb, zero_smul, add_zero, ω.smul_right, ← hAlt.neg_eq e f, hef1, mul_neg_one,
      neg_eq_zero] at h2
  simp [ha, hb]

private theorem linearIndependent_hyperbolicPair_span {ω : BilinForm K V} (hAlt : ω.IsAlt)
    {e f : V} (hef : IsHyperbolicPair ω e f) :
    LinearIndependent K
      ![(⟨e, Submodule.subset_span (by simp)⟩ : Submodule.span K ({e, f} : Set V)),
        ⟨f, Submodule.subset_span (by simp)⟩] := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  exact Fintype.linearIndependent_iff.mp (hef.linearIndependent hAlt) a
    (by simpa [Fin.sum_univ_two] using congrArg Subtype.val ha) i

private noncomputable def liftOrthogonalSymplecticAut {ω : BilinForm K V} (hAlt : ω.IsAlt)
    (H : Submodule K V) (hCompl : IsCompl H (ω.orthogonal H)) :
    SymplecticAut (ω.restrict (ω.orthogonal H)) →* SymplecticAut ω where
  toFun gW :=
    let W := ω.orthogonal H
    let E := Submodule.prodEquivOfIsCompl H W hCompl
    ⟨E.symm.trans ((LinearEquiv.refl K H).prodCongr (gW : W ≃ₗ[K] W)) |>.trans E, by
      intro u v
      obtain ⟨⟨h₁, w₁⟩, rfl⟩ := E.surjective u
      obtain ⟨⟨h₂, w₂⟩, rfl⟩ := E.surjective v
      change ω (E ((LinearEquiv.refl K H).prodCongr (gW : W ≃ₗ[K] W) (E.symm (E (h₁, w₁)))))
          (E ((LinearEquiv.refl K H).prodCongr (gW : W ≃ₗ[K] W) (E.symm (E (h₂, w₂))))) =
        ω (E (h₁, w₁)) (E (h₂, w₂))
      rw [E.symm_apply_apply, E.symm_apply_apply]
      simp only [E, LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply,
        Submodule.coe_prodEquivOfIsCompl']
      have hw₁h₂ : ω ((gW : W ≃ₗ[K] W) w₁).1 (h₂ : V) = 0 :=
        hAlt.isRefl _ _ (BilinForm.mem_orthogonal_iff.mp ((gW : W ≃ₗ[K] W) w₁).2 h₂ h₂.2)
      have hw₁₀h₂ : ω (w₁ : V) (h₂ : V) = 0 :=
        hAlt.isRefl _ _ (BilinForm.mem_orthogonal_iff.mp w₁.2 h₂ h₂.2)
      have hh₁w₂ : ω (h₁ : V) ((gW : W ≃ₗ[K] W) w₂).1 = 0 :=
        BilinForm.mem_orthogonal_iff.mp ((gW : W ≃ₗ[K] W) w₂).2 h₁ h₁.2
      have hh₁w₂₀ : ω (h₁ : V) (w₂ : V) = 0 :=
        BilinForm.mem_orthogonal_iff.mp w₂.2 h₁ h₁.2
      have hwPair : ω ((gW : W ≃ₗ[K] W) w₁).1 ((gW : W ≃ₗ[K] W) w₂).1 = ω w₁.1 w₂.1 :=
        gW.2 w₁ w₂
      rw [ω.add_left, ω.add_right, ω.add_right, ω.add_left, ω.add_right, ω.add_right,
        hh₁w₂, hw₁h₂, hh₁w₂₀, hw₁₀h₂, hwPair]⟩
  map_one' := Subtype.ext (LinearEquiv.ext fun x ↦ by
    obtain ⟨⟨h, w⟩, rfl⟩ := (Submodule.prodEquivOfIsCompl H (ω.orthogonal H) hCompl).surjective x
    change Submodule.prodEquivOfIsCompl H (ω.orthogonal H) hCompl
      ((LinearEquiv.refl K H).prodCongr 1
        ((Submodule.prodEquivOfIsCompl H (ω.orthogonal H) hCompl).symm _)) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl)
  map_mul' g₁ g₂ := Subtype.ext (LinearEquiv.ext fun x ↦ by
    let E := Submodule.prodEquivOfIsCompl H (ω.orthogonal H) hCompl
    obtain ⟨⟨h, w⟩, rfl⟩ := E.surjective x
    change E ((LinearEquiv.refl K H).prodCongr ((g₁ * g₂ : _) : _ ≃ₗ[K] _) (E.symm (E (h, w)))) =
      E ((LinearEquiv.refl K H).prodCongr (g₁ : _ ≃ₗ[K] _)
        (E.symm (E ((LinearEquiv.refl K H).prodCongr (g₂ : _ ≃ₗ[K] _) (E.symm (E (h, w)))))))
    rw [E.symm_apply_apply, E.symm_apply_apply]
    rfl)

private theorem liftOrthogonalSymplecticAut_apply_left {ω : BilinForm K V} (hAlt : ω.IsAlt)
    (H : Submodule K V) (hCompl : IsCompl H (ω.orthogonal H))
    (gW : SymplecticAut (ω.restrict (ω.orthogonal H))) {h : V} (hh : h ∈ H) :
    ((liftOrthogonalSymplecticAut hAlt H hCompl gW : SymplecticAut ω) : V ≃ₗ[K] V) h = h := by
  change Submodule.prodEquivOfIsCompl H (ω.orthogonal H) hCompl ((LinearEquiv.refl K H).prodCongr
    (gW : _ ≃ₗ[K] _)
    ((Submodule.prodEquivOfIsCompl H (ω.orthogonal H) hCompl).symm (⟨h, hh⟩ : H))) = h
  rw [Submodule.prodEquivOfIsCompl_symm_apply_left]
  simp

private theorem liftOrthogonalSymplecticAut_apply_right {ω : BilinForm K V} (hAlt : ω.IsAlt)
    (H : Submodule K V) (hCompl : IsCompl H (ω.orthogonal H))
    (gW : SymplecticAut (ω.restrict (ω.orthogonal H))) (w : ω.orthogonal H) :
    ((liftOrthogonalSymplecticAut hAlt H hCompl gW : SymplecticAut ω) : V ≃ₗ[K] V) w.1 =
      ((gW : ω.orthogonal H ≃ₗ[K] ω.orthogonal H) w).1 := by
  change Submodule.prodEquivOfIsCompl H (ω.orthogonal H) hCompl ((LinearEquiv.refl K H).prodCongr
    (gW : _ ≃ₗ[K] _) ((Submodule.prodEquivOfIsCompl H (ω.orthogonal H) hCompl).symm w)) = _
  simp

private theorem liftOrthogonalSymplecticAut_spTransvection {ω : BilinForm K V} (hAlt : ω.IsAlt)
    (H : Submodule K V) (hCompl : IsCompl H (ω.orthogonal H))
    (hAltW : (ω.restrict (ω.orthogonal H)).IsAlt) (δ : ω.orthogonal H) (c : K) :
    liftOrthogonalSymplecticAut hAlt H hCompl
        (spTransvection (ω.restrict (ω.orthogonal H)) hAltW δ c) = spTransvection ω hAlt δ.1 c := by
  refine Subtype.ext (LinearEquiv.ext fun x ↦ ?_)
  obtain ⟨⟨h, w⟩, rfl⟩ := (Submodule.prodEquivOfIsCompl H (ω.orthogonal H) hCompl).surjective x
  simp only [Submodule.coe_prodEquivOfIsCompl', map_add]
  rw [liftOrthogonalSymplecticAut_apply_left hAlt H hCompl _ h.2,
    liftOrthogonalSymplecticAut_apply_right hAlt H hCompl _ w, spTransvection_apply,
    spTransvection_apply, spTransvection_apply, BilinForm.mem_orthogonal_iff.mp δ.2 h.1 h.2,
    zero_smul, smul_zero, add_zero]
  rfl

/-- **Dieudonné–Artin Symplectic Transvection Generation Theorem**: on any finite-dimensional
nondegenerate alternating $K$-vector space, transvections generate `SymplecticAut ω`. -/
theorem spTransvectionSubgroup_eq_top [FiniteDimensional K V] {ω : BilinForm K V}
    (hAlt : ω.IsAlt) (hNondeg : ω.Nondegenerate) : spTransvectionSubgroup ω hAlt = ⊤ := by
  suffices ∀ (n : ℕ) {W : Type v} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
      (ωW : BilinForm K W) (hAltW : ωW.IsAlt),
      ωW.Nondegenerate → Module.finrank K W = n → spTransvectionSubgroup ωW hAltW = ⊤ from
    this (Module.finrank K V) ω hAlt hNondeg rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ _ ωW hAltW hNondegW hn
    rw [Subgroup.eq_top_iff']
    intro g
    by_cases hsub : Subsingleton W
    · exact (Subtype.ext (LinearEquiv.ext fun _ ↦ Subsingleton.elim _ _) : g = 1) ▸
        Subgroup.one_mem _
    · rw [not_subsingleton_iff_nontrivial] at hsub
      obtain ⟨e, he⟩ := exists_ne (0 : W)
      obtain ⟨v₀, hv₀⟩ := exists_apply_ne_zero hNondegW he
      let f : W := (ωW e v₀)⁻¹ • v₀
      have hef : IsHyperbolicPair ωW e f := by
        rw [isHyperbolicPair_iff, ωW.smul_right, inv_mul_cancel₀ hv₀]
      let H : Submodule K W := Submodule.span K ({e, f} : Set W)
      let U : Submodule K W := ωW.orthogonal H
      have hdisj : Disjoint H U := disjoint_span_hyperbolicPair_orthogonal hAltW hef
      have hCompl : IsCompl H U := (ωW.isCompl_orthogonal_iff_disjoint hAltW.isRefl).mpr hdisj
      have hAltU : (ωW.restrict U).IsAlt := fun u ↦ hAltW u.1
      have hNondegU : (ωW.restrict U).Nondegenerate :=
        ωW.nondegenerate_restrict_of_disjoint_orthogonal hAltW.isRefl
          ((ωW.orthogonal_orthogonal hNondegW hAltW.isRefl H) ▸ hdisj.symm)
      have hlt : Module.finrank K U < n := by
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq H U
        rw [hCompl.sup_eq_top, hCompl.inf_eq_bot, finrank_top, finrank_bot, add_zero, hn] at hsum
        have h2 : 2 ≤ Module.finrank K H := by
          simpa using (linearIndependent_hyperbolicPair_span hAltW hef).fintype_card_le_finrank
        omega
      have hU_top := ih (Module.finrank K U) hlt (ωW.restrict U) hAltU hNondegU rfl
      have hge_gf : IsHyperbolicPair ωW ((g : W ≃ₗ[K] W) e) ((g : W ≃ₗ[K] W) f) := by
        rw [isHyperbolicPair_iff, symplecticAut_preserve g]
        exact hef
      obtain ⟨t, ht, hte, htf⟩ :=
        exists_spTransvectionSubgroup_hyperbolicPair_eq hAltW hNondegW hge_gf hef
      let g' : SymplecticAut ωW := t * g
      have hg'H : ∀ h ∈ H, ((g' : SymplecticAut ωW) : W ≃ₗ[K] W) h = h := by
        intro h hh
        rcases Submodule.mem_span_pair.mp hh with ⟨a, b, rfl⟩
        simp only [map_add, map_smul]
        change a • ((t : W ≃ₗ[K] W) ((g : W ≃ₗ[K] W) e)) +
          b • ((t : W ≃ₗ[K] W) ((g : W ≃ₗ[K] W) f)) = a • e + b • f
        rw [hte, htf]
      have hg'invH : ∀ h ∈ H, (((g'⁻¹ : SymplecticAut ωW) : W ≃ₗ[K] W) h) = h := fun h hh ↦ by
        have hcancel : ((g' : SymplecticAut ωW) : W ≃ₗ[K] W)
            (((g'⁻¹ : SymplecticAut ωW) : W ≃ₗ[K] W) h) = h :=
          congrArg (fun x : SymplecticAut ωW ↦ (x : W ≃ₗ[K] W) h) (mul_inv_cancel g')
        exact ((g' : SymplecticAut ωW) : W ≃ₗ[K] W).injective (hcancel.trans (hg'H h hh).symm)
      have hg'U : ∀ u ∈ U, ((g' : SymplecticAut ωW) : W ≃ₗ[K] W) u ∈ U := fun u hu ↦
        BilinForm.mem_orthogonal_iff.mpr fun h hh ↦ by
          rw [← hg'H h hh, symplecticAut_preserve g']
          exact BilinForm.mem_orthogonal_iff.mp hu h hh
      have hg'invU : ∀ u ∈ U, (((g'⁻¹ : SymplecticAut ωW) : W ≃ₗ[K] W) u) ∈ U := fun u hu ↦
        BilinForm.mem_orthogonal_iff.mpr fun h hh ↦ by
          rw [← hg'invH h hh, symplecticAut_preserve g'⁻¹]
          exact BilinForm.mem_orthogonal_iff.mp hu h hh
      let gU : SymplecticAut (ωW.restrict U) :=
        ⟨{ toFun := fun u ↦ ⟨((g' : SymplecticAut ωW) : W ≃ₗ[K] W) u.1, hg'U u.1 u.2⟩
           map_add' := fun u₁ u₂ ↦ Subtype.ext (map_add _ u₁.1 u₂.1)
           map_smul' := fun r u ↦ Subtype.ext (map_smul _ r u.1)
           invFun := fun u ↦ ⟨(((g'⁻¹ : SymplecticAut ωW) : W ≃ₗ[K] W) u.1), hg'invU u.1 u.2⟩
           left_inv := fun u ↦ Subtype.ext
             (congrArg (fun x : SymplecticAut ωW ↦ (x : W ≃ₗ[K] W) u.1) (inv_mul_cancel g'))
           right_inv := fun u ↦ Subtype.ext
             (congrArg (fun x : SymplecticAut ωW ↦ (x : W ≃ₗ[K] W) u.1) (mul_inv_cancel g')) },
         fun u₁ u₂ ↦ symplecticAut_preserve g' u₁.1 u₂.1⟩
      have hg'_eq : g' = liftOrthogonalSymplecticAut hAltW H hCompl gU :=
        Subtype.ext (LinearEquiv.ext fun x ↦ by
          obtain ⟨⟨h, u⟩, rfl⟩ := (Submodule.prodEquivOfIsCompl H U hCompl).surjective x
          simp only [Submodule.coe_prodEquivOfIsCompl', map_add]
          rw [hg'H h.1 h.2, liftOrthogonalSymplecticAut_apply_left hAltW H hCompl gU h.2,
            liftOrthogonalSymplecticAut_apply_right hAltW H hCompl gU u]
          rfl)
      have hg'_mem : g' ∈ spTransvectionSubgroup ωW hAltW := hg'_eq.symm ▸
        map_mem_of_mem_closure (liftOrthogonalSymplecticAut hAltW H hCompl) (by
          rintro _ ⟨δ, c, rfl⟩
          rw [liftOrthogonalSymplecticAut_spTransvection hAltW H hCompl hAltU δ c]
          exact spTransvection_mem_spTransvectionSubgroup ωW hAltW δ.1 c)
        (hU_top ▸ Subgroup.mem_top gU)
      exact (inv_mul_cancel_left t g) ▸ Subgroup.mul_mem _ (Subgroup.inv_mem _ ht) hg'_mem

/-- Every symplectic automorphism factors as the product of a finite list of transvections. -/
theorem exists_list_spTransvection_prod_eq [FiniteDimensional K V] {ω : BilinForm K V}
    (hAlt : ω.IsAlt) (hNondeg : ω.Nondegenerate) (g : SymplecticAut ω) :
    ∃ L : List (V × K), (L.map fun p ↦ spTransvection ω hAlt p.1 p.2).prod = g := by
  have hrev : ∀ La : List (V × K),
      (La.reverse.map fun p ↦ spTransvection ω hAlt p.1 (-p.2)).prod =
        (La.map fun p ↦ spTransvection ω hAlt p.1 p.2).prod⁻¹ := fun La ↦ by
    induction La with
    | nil => simp
    | cons p Ls ih =>
      simp only [List.reverse_cons, List.map_append, List.prod_append, List.map_cons,
        List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [ih, ← spTransvection_inv, ← _root_.mul_inv_rev]
  have hg : g ∈ spTransvectionSubgroup ω hAlt :=
    spTransvectionSubgroup_eq_top hAlt hNondeg ▸ Subgroup.mem_top g
  refine Subgroup.closure_induction (fun t ht ↦ ?_) ⟨[], rfl⟩
    (fun a b _ _ ha hb ↦ ?_) (fun a _ ha ↦ ?_) hg
  · rcases ht with ⟨δ, c, rfl⟩
    exact ⟨[(δ, c)], by simp⟩
  · rcases ha with ⟨La, rfl⟩
    rcases hb with ⟨Lb, rfl⟩
    exact ⟨La ++ Lb, by simp⟩
  · rcases ha with ⟨La, rfl⟩
    refine ⟨La.reverse.map fun p ↦ (p.1, -p.2), ?_⟩
    rw [List.map_map]
    exact hrev La

end DieudonneArtin

private lemma matrix_fin2_ext {R : Type u} {A B : Matrix (Fin 2) (Fin 2) R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) :
    A = B := Matrix.ext fun i j ↦ by
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11

private lemma matrix_sum_fin1_ext {R : Type u} {A B : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R}
    (h00 : A (Sum.inl 0) (Sum.inl 0) = B (Sum.inl 0) (Sum.inl 0))
    (h01 : A (Sum.inl 0) (Sum.inr 0) = B (Sum.inl 0) (Sum.inr 0))
    (h10 : A (Sum.inr 0) (Sum.inl 0) = B (Sum.inr 0) (Sum.inl 0))
    (h11 : A (Sum.inr 0) (Sum.inr 0) = B (Sum.inr 0) (Sum.inr 0)) : A = B :=
  Matrix.ext fun i j ↦ by
    rcases i with i₀ | i₀
    · fin_cases i₀
      rcases j with j₀ | j₀
      · fin_cases j₀
        exact h00
      · fin_cases j₀
        exact h01
    · fin_cases i₀
      rcases j with j₀ | j₀
      · fin_cases j₀
        exact h10
      · fin_cases j₀
        exact h11

section DeterminantOne

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

/-- Every symplectic transvection on a finite-dimensional $K$-vector space has determinant $1$. -/
theorem det_spTransvection_eq_one [FiniteDimensional K V] {ω : BilinForm K V}
    (hAlt : ω.IsAlt) (δ : V) (c : K) :
    LinearMap.det ((spTransvection ω hAlt δ c : SymplecticAut ω) : V ≃ₗ[K] V).toLinearMap = 1 := by
  by_cases hall : ∀ u : V, ω u δ = 0
  · rw [show spTransvection ω hAlt δ c = 1 from
      Subtype.ext (LinearEquiv.ext fun v ↦ by simp [spTransvection_apply, hall v])]
    exact LinearMap.det_id
  · push Not at hall
    obtain ⟨u, hu⟩ := hall
    let e : V := (ω u δ)⁻¹ • u
    have heδ : IsHyperbolicPair ω e δ := by
      rw [isHyperbolicPair_iff, ω.smul_left, inv_mul_cancel₀ hu]
    have heδ1 : ω e δ = 1 := heδ
    let H : Submodule K V := Submodule.span K ({e, δ} : Set V)
    let W : Submodule K V := ω.orthogonal H
    have hCompl : IsCompl H W := (ω.isCompl_orthogonal_iff_disjoint hAlt.isRefl).mpr
      (disjoint_span_hyperbolicPair_orthogonal hAlt heδ)
    have heH : e ∈ H := Submodule.subset_span (by simp)
    have hδH : δ ∈ H := Submodule.subset_span (by simp)
    let T : V →ₗ[K] V := ((spTransvection ω hAlt δ c : SymplecticAut ω) : V ≃ₗ[K] V).toLinearMap
    let TH : H →ₗ[K] H :=
      { toFun := fun x ↦ ⟨x.1 + c • (ω x.1 δ • δ),
          H.add_mem x.2 (H.smul_mem c (H.smul_mem (ω x.1 δ) hδH))⟩
        map_add' := fun x y ↦ Subtype.ext (map_add T x.1 y.1)
        map_smul' := fun r x ↦ Subtype.ext (map_smul T r x.1) }
    let E := Submodule.prodEquivOfIsCompl H W hCompl
    have hconj : E.symm.toLinearMap.comp (T.comp E.toLinearMap) = TH.prodMap LinearMap.id := by
      refine LinearMap.ext fun ⟨h, w⟩ ↦ E.injective ?_
      have hwδ : ω w.1 δ = 0 := hAlt.isRefl _ _ (BilinForm.mem_orthogonal_iff.mp w.2 δ hδH)
      have hT : T (E (h, w)) = E (TH h, w) := by
        change (h.1 + w.1) + c • (ω (h.1 + w.1) δ • δ) = (h.1 + c • (ω h.1 δ • δ)) + w.1
        rw [ω.add_left, hwδ, add_zero]
        abel
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, E.apply_symm_apply, hT,
        LinearMap.prodMap_apply, LinearMap.id_apply]
    rw [← LinearMap.det_conj T E.symm]
    change LinearMap.det (E.symm.toLinearMap.comp (T.comp E.toLinearMap)) = 1
    rw [hconj, LinearMap.det_prodMap, LinearMap.det_id, mul_one]
    have hliH := linearIndependent_hyperbolicPair_span hAlt heδ
    have hspanH : ⊤ ≤ Submodule.span K (Set.range ![(⟨e, heH⟩ : H), ⟨δ, hδH⟩]) := by
      rintro ⟨x, hx⟩ _
      rcases Submodule.mem_span_pair.mp hx with ⟨a, b, rfl⟩
      let S := Submodule.span K (Set.range ![(⟨e, heH⟩ : H), ⟨δ, hδH⟩])
      exact S.add_mem (S.smul_mem a (Submodule.subset_span ⟨0, rfl⟩))
        (S.smul_mem b (Submodule.subset_span ⟨1, rfl⟩))
    let bH : Module.Basis (Fin 2) K H := Module.Basis.mk hliH hspanH
    rw [← LinearMap.det_toMatrix bH]
    have hTH0 : TH (bH 0) = bH 0 + c • bH 1 := by
      rw [Module.Basis.mk_apply hliH hspanH 0, Module.Basis.mk_apply hliH hspanH 1]
      exact Subtype.ext (by
        change e + c • (ω e δ • δ) = e + c • δ
        rw [heδ1, one_smul])
    have hTH1 : TH (bH 1) = bH 1 := by
      rw [Module.Basis.mk_apply hliH hspanH 1]
      exact Subtype.ext (by
        change δ + c • (ω δ δ • δ) = δ
        simp [hAlt.self_eq_zero δ])
    have hmat : LinearMap.toMatrix bH bH TH = Matrix.of ![![1, 0], ![c, 1]] :=
      matrix_fin2_ext (by simp [LinearMap.toMatrix_apply, hTH0])
        (by simp [LinearMap.toMatrix_apply, hTH1]) (by simp [LinearMap.toMatrix_apply, hTH0])
        (by simp [LinearMap.toMatrix_apply, hTH1])
    rw [hmat, Matrix.det_fin_two_of]
    ring

/-- **Determinant One Corollary**: every symplectic automorphism of a finite-dimensional
nondegenerate alternating space has determinant $1$. -/
theorem det_symplecticAut_eq_one [FiniteDimensional K V] {ω : BilinForm K V}
    (hAlt : ω.IsAlt) (hNondeg : ω.Nondegenerate) (g : SymplecticAut ω) :
    LinearMap.det (g : V ≃ₗ[K] V).toLinearMap = 1 := by
  have hg : g ∈ spTransvectionSubgroup ω hAlt :=
    spTransvectionSubgroup_eq_top hAlt hNondeg ▸ Subgroup.mem_top g
  refine Subgroup.closure_induction (fun t ht ↦ ?_) LinearMap.det_id
    (fun a b _ _ ha hb ↦ ?_) (fun a _ ha ↦ ?_) hg
  · rcases ht with ⟨δ, c, rfl⟩
    exact det_spTransvection_eq_one hAlt δ c
  · change LinearMap.det ((a : V ≃ₗ[K] V).toLinearMap.comp (b : V ≃ₗ[K] V).toLinearMap) = 1
    rw [LinearMap.det_comp, ha, hb, mul_one]
  · change LinearMap.det (a : V ≃ₗ[K] V).symm.toLinearMap = 1
    rw [LinearEquiv.det_coe_symm (a : V ≃ₗ[K] V), ha, inv_one]

end DeterminantOne

section MatrixSymplecticBridge

/-- Standard alternating bilinear form $(u, v) \mapsto u^{\mathsf{T}} J_m v$ on $R^{2m}$. -/
def stdSymplecticForm (m : ℕ) (R : Type u) [CommRing R] : BilinForm R ((Fin m ⊕ Fin m) → R) :=
  Matrix.toBilin' (Matrix.J (Fin m) R)

/-- Evaluation of `stdSymplecticForm` via `Matrix.J`. -/
theorem stdSymplecticForm_apply (m : ℕ) {R : Type u} [CommRing R] (u v : (Fin m ⊕ Fin m) → R) :
    stdSymplecticForm m R u v = u ⬝ᵥ Matrix.J (Fin m) R *ᵥ v := Matrix.toBilin'_apply' _ _ _

/-- `stdSymplecticForm m R` is alternating over every commutative ring $R$. -/
theorem stdSymplecticForm_isAlt (m : ℕ) (R : Type u) [CommRing R] :
    (stdSymplecticForm m R).IsAlt := fun v ↦ by
  simp [stdSymplecticForm_apply, Matrix.J, Matrix.fromBlocks_mulVec, dotProduct, mul_comm,
    Matrix.neg_mulVec]

/-- `stdSymplecticForm m R` is nondegenerate over every commutative ring $R$. -/
theorem stdSymplecticForm_nondegenerate (m : ℕ) (R : Type u) [CommRing R] :
    (stdSymplecticForm m R).Nondegenerate :=
  Matrix.nondegenerate_toBilin'_iff.mpr <| Matrix.Nondegenerate.of_det_mem_nonZeroDivisors
    (Matrix.isUnit_det_J (Fin m) R).mem_nonZeroDivisors

/-- Canonical group isomorphism `Matrix.symplecticGroup (Fin m) R ≃* SymplecticAut`. -/
def symplecticGroupMulEquiv (m : ℕ) (R : Type u) [CommRing R] :
    Matrix.symplecticGroup (Fin m) R ≃* SymplecticAut (stdSymplecticForm m R) where
  toFun A :=
    let MA := A.1
    let MAinv := (A⁻¹ : Matrix.symplecticGroup (Fin m) R).1
    ⟨LinearEquiv.ofLinearMap (Matrix.toLin' MA) (Matrix.toLin' MAinv)
        (by rw [← Matrix.toLin'_mul,
          show MA * MAinv = 1 from congrArg Subtype.val (mul_inv_cancel A), Matrix.toLin'_one])
        (by rw [← Matrix.toLin'_mul,
          show MAinv * MA = 1 from congrArg Subtype.val (inv_mul_cancel A), Matrix.toLin'_one]),
      fun u v ↦ BilinForm.congr_fun
        (show (stdSymplecticForm m R).comp (Matrix.toLin' MA) (Matrix.toLin' MA) =
            stdSymplecticForm m R by
          rw [stdSymplecticForm, Matrix.toBilin'_comp, (SymplecticGroup.mem_iff').mp A.2]) u v⟩
  invFun g :=
    ⟨LinearMap.toMatrix' (g : ((Fin m ⊕ Fin m) → R) ≃ₗ[R] ((Fin m ⊕ Fin m) → R)).toLinearMap, by
      rw [SymplecticGroup.mem_iff']
      apply Matrix.toBilin'.injective
      rw [← Matrix.toBilin'_comp, Matrix.toLin'_toMatrix']
      exact BilinForm.ext fun u v ↦ g.2 u v⟩
  left_inv A := Subtype.ext (LinearMap.toMatrix'_toLin' A.1)
  right_inv g := Subtype.ext (LinearEquiv.ext fun v ↦ LinearMap.congr_fun (Matrix.toLin'_toMatrix'
    (g : ((Fin m ⊕ Fin m) → R) ≃ₗ[R] ((Fin m ⊕ Fin m) → R)).toLinearMap) v)
  map_mul' A B := Subtype.ext (LinearEquiv.ext fun v ↦ (Matrix.mulVec_mulVec v A.1 B.1).symm)

/-- Elementary symplectic transvection matrix in `Matrix.symplecticGroup (Fin m) R`. -/
def spTransvectionMatrix (m : ℕ) (R : Type u) [CommRing R] (δ : (Fin m ⊕ Fin m) → R) (c : R) :
    Matrix.symplecticGroup (Fin m) R :=
  (symplecticGroupMulEquiv m R).symm
    (spTransvection (stdSymplecticForm m R) (stdSymplecticForm_isAlt m R) δ c)

/-- At scalar parameter $0$, `spTransvectionMatrix` is the identity symplectic matrix. -/
@[simp]
theorem spTransvectionMatrix_zero_right (m : ℕ) (R : Type u) [CommRing R]
    (δ : (Fin m ⊕ Fin m) → R) : spTransvectionMatrix m R δ 0 = 1 := by simp [spTransvectionMatrix]

/-- Explicit rank-one formula $I + c \, \delta (J_m \delta)^{\mathsf{T}}$ for
`spTransvectionMatrix`. -/
theorem coe_spTransvectionMatrix (m : ℕ) (R : Type u) [CommRing R]
    (δ : (Fin m ⊕ Fin m) → R) (c : R) :
    (spTransvectionMatrix m R δ c : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) =
      1 + c • Matrix.of fun i j ↦ δ i * (Matrix.J (Fin m) R *ᵥ δ) j := by
  ext i j
  change (((spTransvection (stdSymplecticForm m R) (stdSymplecticForm_isAlt m R) δ c :
    SymplecticAut (stdSymplecticForm m R)) :
      ((Fin m ⊕ Fin m) → R) ≃ₗ[R] ((Fin m ⊕ Fin m) → R)) (Pi.single j 1)) i = _
  rw [spTransvection_apply, stdSymplecticForm_apply]
  simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.add_apply,
    Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply, Pi.single_apply, ite_mul, one_mul,
    zero_mul]
  by_cases hij : i = j
  · subst hij
    simp [mul_comm]
  · simp [hij, mul_comm]

/-- Subgroup of `Matrix.symplecticGroup (Fin m) R` generated by `spTransvectionMatrix`. -/
def spTransvectionMatrixSubgroup (m : ℕ) (R : Type u) [CommRing R] :
    Subgroup (Matrix.symplecticGroup (Fin m) R) :=
  Subgroup.closure {M | ∃ δ : (Fin m ⊕ Fin m) → R, ∃ c : R, M = spTransvectionMatrix m R δ c}

/-- **Matrix Dieudonné–Artin Generation**: over every field $K$, `Matrix.symplecticGroup` is
generated by elementary symplectic transvection matrices. -/
theorem spTransvectionMatrixSubgroup_eq_top (m : ℕ) (K : Type u) [Field K] :
    spTransvectionMatrixSubgroup m K = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro A
  exact ((symplecticGroupMulEquiv m K).symm_apply_apply A) ▸
    map_mem_of_mem_closure (H := spTransvectionMatrixSubgroup m K)
      (symplecticGroupMulEquiv m K).symm.toMonoidHom
      (by
        rintro _ ⟨δ, c, rfl⟩
        exact Subgroup.subset_closure ⟨δ, c, rfl⟩)
      (spTransvectionSubgroup_eq_top (stdSymplecticForm_isAlt m K)
        (stdSymplecticForm_nondegenerate m K) ▸ Subgroup.mem_top (symplecticGroupMulEquiv m K A))

/-- **Matrix Symplectic Determinant One from Transvection Generation**: every matrix in
`Matrix.symplecticGroup (Fin m) K` over a field $K$ has determinant $1$. -/
theorem det_mem_symplecticGroup_eq_one_of_transvections (m : ℕ) {K : Type u} [Field K]
    {A : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K} (hA : A ∈ Matrix.symplecticGroup (Fin m) K) :
    A.det = 1 := by
  let g := symplecticGroupMulEquiv m K ⟨A, hA⟩
  have hdet := det_symplecticAut_eq_one (stdSymplecticForm_isAlt m K)
    (stdSymplecticForm_nondegenerate m K) g
  have hlin : (g : ((Fin m ⊕ Fin m) → K) ≃ₗ[K] ((Fin m ⊕ Fin m) → K)).toLinearMap =
      Matrix.toLin' A := rfl
  rwa [hlin, LinearMap.det_toLin'] at hdet

end MatrixSymplecticBridge

/-! ### 4. Connected Root-Graph Criterion and $\mathrm{SL}_2(\mathbb{Z}/n\mathbb{Z})$ Generation -/

section RootGraphAndSL2

section RootGraphDefs

variable {R : Type u} {V : Type v} [CommRing R] [AddCommGroup V] [Module R V]

/-- Non-orthogonality graph on $S \subseteq V$, joining $x, y \in S$ when $\omega(x, y) \ne 0$. -/
def nonOrthoGraph (ω : BilinForm R V) (hAlt : ω.IsAlt) (S : Finset V) : SimpleGraph S where
  Adj x y := ω x.1 y.1 ≠ 0
  symm := ⟨fun _ _ hxy hyx ↦ hxy (hAlt.eq_iff.mpr hyx)⟩
  loopless := ⟨fun x hx ↦ hx (hAlt.self_eq_zero x.1)⟩

/-- Adjacency in `nonOrthoGraph ω hAlt S` means $\omega(x, y) \ne 0$. -/
theorem nonOrthoGraph_adj_iff (ω : BilinForm R V) (hAlt : ω.IsAlt) (S : Finset V) (x y : S) :
    (nonOrthoGraph ω hAlt S).Adj x y ↔ ω x.1 y.1 ≠ 0 := Iff.rfl

/-- A subgroup $H \le \mathrm{Sp}(V, \omega)$ acts irreducibly on $V$. -/
def ActsIrreducibly {ω : BilinForm R V} (H : Subgroup (SymplecticAut ω)) : Prop :=
  Nontrivial V ∧
    ∀ W : Submodule R V, (∀ g ∈ H, W.map (g : V ≃ₗ[R] V).toLinearMap ≤ W) → W = ⊥ ∨ W = ⊤

/-- Unfolding characterization of `ActsIrreducibly`. -/
@[simp]
theorem actsIrreducibly_iff {ω : BilinForm R V} (H : Subgroup (SymplecticAut ω)) :
    ActsIrreducibly H ↔ Nontrivial V ∧
      ∀ W : Submodule R V, (∀ g ∈ H, W.map (g : V ≃ₗ[R] V).toLinearMap ≤ W) → W = ⊥ ∨ W = ⊤ :=
  Iff.rfl

end RootGraphDefs

/-- **Connected Root-Graph Irreducibility Criterion**: if $S \subseteq V$ spans $V$ with connected
non-orthogonality graph, any $H$ containing $T_{\delta, 1}$ ($\delta \in S$) acts irreducibly. -/
theorem actsIrreducibly_of_connected_nonOrthoGraph {K : Type u} {V : Type v} [Field K]
    [AddCommGroup V] [Module K V] [Nontrivial V] {ω : BilinForm K V} (hAlt : ω.IsAlt)
    (hNondeg : ω.Nondegenerate) {S : Finset V} (hSpan : Submodule.span K (S : Set V) = ⊤)
    (hConn : (nonOrthoGraph ω hAlt S).Connected) {H : Subgroup (SymplecticAut ω)}
    (hTransv : ∀ δ ∈ S, spTransvection ω hAlt δ 1 ∈ H) : ActsIrreducibly H := by
  refine ⟨inferInstance, fun W hW ↦ ?_⟩
  by_cases hWbot : W = ⊥
  · exact Or.inl hWbot
  · right
    obtain ⟨w₀, hw₀W, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWbot
    obtain ⟨x, hx⟩ := exists_apply_ne_zero hNondeg hw₀_ne
    have hexS : ∃ δ₀ ∈ S, ω w₀ δ₀ ≠ 0 := by
      by_contra! hallS
      have hle : Submodule.span K (S : Set V) ≤ LinearMap.ker (ω w₀) :=
        Submodule.span_le.mpr fun s hs ↦ hallS s hs
      rw [hSpan, top_le_iff] at hle
      have hx0 : x ∈ LinearMap.ker (ω w₀) := hle.symm ▸ Submodule.mem_top
      exact hx hx0
    obtain ⟨δ₀, hδ₀S, hw₀δ₀⟩ := hexS
    have hstep : ∀ {u δ : V}, u ∈ W → δ ∈ S → ω u δ ≠ 0 → δ ∈ W := fun {u δ} huW hδS huδ ↦ by
      have htuW := hW _ (hTransv δ hδS) (Submodule.mem_map_of_mem huW)
      change u + (1 : K) • (ω u δ • δ) ∈ W at htuW
      rw [one_smul] at htuW
      have hinv := W.smul_mem (ω u δ)⁻¹ (by simpa using W.sub_mem htuW huW)
      rwa [← mul_smul, inv_mul_cancel₀ huδ, one_smul] at hinv
    rw [← top_le_iff, ← hSpan, Submodule.span_le]
    intro s hs
    obtain ⟨p⟩ := hConn ⟨δ₀, hδ₀S⟩ ⟨s, hs⟩
    have hwalk : ∀ {a b : S}, (nonOrthoGraph ω hAlt S).Walk a b → a.1 ∈ W → b.1 ∈ W := by
      intro a b pw
      induction pw with
      | nil => exact id
      | @cons a m b hadj _ ih => exact fun haW ↦ ih (hstep haW m.2 hadj)
    exact hwalk p (hstep hw₀W hδ₀S hw₀δ₀)

/-- Residual $\mathbb{F}_\ell$-specialization for primes $\ell > 2$ and $m \ge 1$. -/
theorem actsIrreducibly_zmod_prime_of_connected_nonOrthoGraph {m ℓ : ℕ} (hm : 0 < m)
    [Fact (Nat.Prime ℓ)] (hℓ : 2 < ℓ) {S : Finset ((Fin m ⊕ Fin m) → ZMod ℓ)}
    (hSpan : Submodule.span (ZMod ℓ) (S : Set ((Fin m ⊕ Fin m) → ZMod ℓ)) = ⊤)
    (hConn : (nonOrthoGraph (stdSymplecticForm m (ZMod ℓ))
      (stdSymplecticForm_isAlt m (ZMod ℓ)) S).Connected)
    {H : Subgroup (SymplecticAut (stdSymplecticForm m (ZMod ℓ)))}
    (hTransv : ∀ δ ∈ S,
      spTransvection (stdSymplecticForm m (ZMod ℓ)) (stdSymplecticForm_isAlt m (ZMod ℓ)) δ 1 ∈ H) :
    ActsIrreducibly H ∧ (-1 : ZMod ℓ) ≠ 1 := by
  have hnt : Nontrivial ((Fin m ⊕ Fin m) → ZMod ℓ) :=
    ⟨0, Pi.single (Sum.inl ⟨0, hm⟩) 1, fun h0 ↦ by simpa using congrFun h0 (Sum.inl ⟨0, hm⟩)⟩
  refine ⟨@actsIrreducibly_of_connected_nonOrthoGraph (ZMod ℓ) ((Fin m ⊕ Fin m) → ZMod ℓ)
    _ _ _ hnt _ (stdSymplecticForm_isAlt m (ZMod ℓ)) (stdSymplecticForm_nondegenerate m (ZMod ℓ))
    S hSpan hConn H hTransv, fun hneg ↦ ?_⟩
  have htwo : (2 : ZMod ℓ) = 0 := by
    have hadd := congrArg (fun x ↦ x + 1) hneg
    rw [neg_add_cancel] at hadd
    norm_num at hadd
    exact hadd.symm
  have hle : ℓ ≤ 2 := Nat.le_of_dvd (by positivity) ((ZMod.natCast_eq_zero_iff 2 ℓ).mp htwo)
  omega

/-- Over any field $K$, `spTransvectionSubgroup ω hAlt` acts irreducibly on any nontrivial
nondegenerate alternating $K$-vector space $(V, \omega)$. -/
theorem actsIrreducibly_spTransvectionSubgroup {K : Type u} {V : Type v} [Field K]
    [AddCommGroup V] [Module K V] [Nontrivial V] {ω : BilinForm K V} (hAlt : ω.IsAlt)
    (hNondeg : ω.Nondegenerate) : ActsIrreducibly (spTransvectionSubgroup ω hAlt) := by
  refine ⟨inferInstance, fun W hW ↦ ?_⟩
  by_cases hWbot : W = ⊥
  · exact Or.inl hWbot
  · right
    obtain ⟨u, huW, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWbot
    refine eq_top_iff.mpr fun v _ ↦ ?_
    by_cases hv0 : v = 0
    · exact hv0 ▸ W.zero_mem
    · obtain ⟨g, hg, hgu⟩ := exists_spTransvectionSubgroup_apply_eq hAlt hNondeg hu0 hv0
      exact hW g hg ⟨u, huW, hgu⟩

/-- Concrete rank-$1$ ground producer: `spTransvectionSubgroup` acts irreducibly on $\mathbb{Q}^2$
with `stdSymplecticForm 1 ℚ`. -/
theorem actsIrreducibly_spTransvectionSubgroup_one_rat :
    ActsIrreducibly
      (spTransvectionSubgroup (stdSymplecticForm 1 ℚ) (stdSymplecticForm_isAlt 1 ℚ)) :=
  have _ : Nontrivial ((Fin 1 ⊕ Fin 1) → ℚ) :=
    ⟨0, Pi.single (Sum.inl 0) 1, fun h ↦ by simpa using congrFun h (Sum.inl 0)⟩
  actsIrreducibly_spTransvectionSubgroup (stdSymplecticForm_isAlt 1 ℚ)
    (stdSymplecticForm_nondegenerate 1 ℚ)

/-- Concrete rank-$2$ ground producer: `spTransvectionSubgroup` acts irreducibly on $\mathbb{Q}^4$
with `stdSymplecticForm 2 ℚ`. -/
theorem actsIrreducibly_spTransvectionSubgroup_two_rat :
    ActsIrreducibly
      (spTransvectionSubgroup (stdSymplecticForm 2 ℚ) (stdSymplecticForm_isAlt 2 ℚ)) :=
  have _ : Nontrivial ((Fin 2 ⊕ Fin 2) → ℚ) :=
    ⟨0, Pi.single (Sum.inl 0) 1, fun h ↦ by simpa using congrFun h (Sum.inl 0)⟩
  actsIrreducibly_spTransvectionSubgroup (stdSymplecticForm_isAlt 2 ℚ)
    (stdSymplecticForm_nondegenerate 2 ℚ)

/-- Concrete rank-$1$ hyperbolic-pair ground producer `(e_0, -f_0)` for `stdSymplecticForm 1 ℚ`. -/
theorem isHyperbolicPair_stdSymplecticForm_one_rat :
    IsHyperbolicPair (stdSymplecticForm 1 ℚ)
      (Pi.single (Sum.inl 0) 1) (-Pi.single (Sum.inr 0) 1) := by
  rw [isHyperbolicPair_iff, stdSymplecticForm_apply]
  simp [Matrix.J, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct,
    Fintype.sum_sum_type]

/-- Concrete rank-$2$ hyperbolic-pair ground producer `(e_0, -f_0)` for `stdSymplecticForm 2 ℚ`. -/
theorem isHyperbolicPair_stdSymplecticForm_two_rat :
    IsHyperbolicPair (stdSymplecticForm 2 ℚ)
      (Pi.single (Sum.inl 0) 1) (-Pi.single (Sum.inr 0) 1) := by
  rw [isHyperbolicPair_iff, stdSymplecticForm_apply]
  simp [Matrix.J, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct,
    Fintype.sum_sum_type, Fin.sum_univ_two]

/-- Canonical group isomorphism $\mathrm{SL}_2(R) \simeq \mathrm{Sp}_2(R)$ via `finSumFinEquiv`. -/
def sl2MulEquivSp2 (R : Type u) [CommRing R] :
    Matrix.SpecialLinearGroup (Fin 2) R ≃* Matrix.symplecticGroup (Fin 1) R where
  toFun A :=
    ⟨A.1.submatrix (@finSumFinEquiv 1 1) (@finSumFinEquiv 1 1), by
      rw [SymplecticGroup.mem_iff]
      have hdet : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 :=
        (Matrix.det_fin_two A.1).symm.trans A.2
      have he0 : (@finSumFinEquiv 1 1) (Sum.inl 0) = 0 := rfl
      have he1 : (@finSumFinEquiv 1 1) (Sum.inr 0) = 1 := rfl
      refine matrix_sum_fin1_ext ?_ ?_ ?_ ?_
      · simp [Matrix.J, Matrix.fromBlocks, Matrix.mul_apply, Fintype.sum_sum_type, he0, he1]
        ring
      · simp [Matrix.J, Matrix.fromBlocks, Matrix.mul_apply, Fintype.sum_sum_type, he0, he1]
        linear_combination -hdet
      · simp [Matrix.J, Matrix.fromBlocks, Matrix.mul_apply, Fintype.sum_sum_type, he0, he1]
        linear_combination hdet
      · simp [Matrix.J, Matrix.fromBlocks, Matrix.mul_apply, Fintype.sum_sum_type, he0, he1]
        ring⟩
  invFun B :=
    ⟨B.1.submatrix (@finSumFinEquiv 1 1).symm (@finSumFinEquiv 1 1).symm, by
      have hentry := congrFun (congrFun (SymplecticGroup.mem_iff.mp B.2) (Sum.inr 0)) (Sum.inl 0)
      have hs0 : (@finSumFinEquiv 1 1).symm 0 = Sum.inl 0 :=
        (@finSumFinEquiv 1 1).symm_apply_eq.mpr rfl
      have hs1 : (@finSumFinEquiv 1 1).symm 1 = Sum.inr 0 :=
        (@finSumFinEquiv 1 1).symm_apply_eq.mpr rfl
      rw [Matrix.det_fin_two]
      simp only [Matrix.submatrix_apply, hs0, hs1]
      simp [Matrix.J, Matrix.fromBlocks, Matrix.mul_apply, Fintype.sum_sum_type] at hentry
      linear_combination hentry⟩
  left_inv A := Subtype.ext (Matrix.ext fun _ _ ↦ by simp)
  right_inv B := Subtype.ext (Matrix.ext fun _ _ ↦ by simp)
  map_mul' A B := Subtype.ext (Matrix.submatrix_mul_equiv A.1 B.1 _ (@finSumFinEquiv 1 1) _).symm

/-- Standard upper transvection in $\mathrm{SL}_2(R)$. -/
def sl2UpperTransvection (R : Type u) [CommRing R] : Matrix.SpecialLinearGroup (Fin 2) R :=
  Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) 1

/-- Standard lower transvection in $\mathrm{SL}_2(R)$. -/
def sl2LowerTransvection (R : Type u) [CommRing R] : Matrix.SpecialLinearGroup (Fin 2) R :=
  Matrix.SpecialLinearGroup.transvection (by decide : (1 : Fin 2) ≠ 0) 1

/-- Matrix form of `sl2UpperTransvection`. -/
theorem coe_sl2UpperTransvection (R : Type u) [CommRing R] :
    (sl2UpperTransvection R : Matrix (Fin 2) (Fin 2) R) = Matrix.of ![![1, 1], ![0, 1]] := by
  rw [sl2UpperTransvection, SpecialLinearGroup.transvection_coe]
  exact matrix_fin2_ext (by simp) (by simp) (by simp) (by simp)

/-- Matrix form of `sl2LowerTransvection`. -/
theorem coe_sl2LowerTransvection (R : Type u) [CommRing R] :
    (sl2LowerTransvection R : Matrix (Fin 2) (Fin 2) R) = Matrix.of ![![1, 0], ![1, 1]] := by
  rw [sl2LowerTransvection, SpecialLinearGroup.transvection_coe]
  exact matrix_fin2_ext (by simp) (by simp) (by simp) (by simp)

/-- Over $\mathbb{Z}$, `sl2UpperTransvection ℤ` and `sl2LowerTransvection ℤ` generate
$\mathrm{SL}_2(\mathbb{Z})$. -/
theorem closure_sl2Transvections_int_eq_top :
    Subgroup.closure ({sl2UpperTransvection ℤ, sl2LowerTransvection ℤ} :
      Set (Matrix.SpecialLinearGroup (Fin 2) ℤ)) = ⊤ := by
  rw [eq_top_iff, ← SpecialLinearGroup.SL2Z_generators, Subgroup.closure_le]
  rintro g (rfl | rfl)
  · rw [show ModularGroup.S =
        (sl2UpperTransvection ℤ)⁻¹ * sl2LowerTransvection ℤ * (sl2UpperTransvection ℤ)⁻¹ from
      Subtype.ext (by
        rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, sl2UpperTransvection,
          SpecialLinearGroup.transvection_inv, SpecialLinearGroup.transvection_coe,
          coe_sl2LowerTransvection]
        exact matrix_fin2_ext (by decide) (by decide) (by decide) (by decide))]
    exact Subgroup.mul_mem _
      (Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))
        (Subgroup.subset_closure (by simp)))
      (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))
  · rw [show ModularGroup.T = sl2UpperTransvection ℤ from Subtype.ext (by
      rw [coe_sl2UpperTransvection]
      exact matrix_fin2_ext (by decide) (by decide) (by decide) (by decide))]
    exact Subgroup.subset_closure (by simp)

/-- **Full $\mathrm{SL}_2(\mathbb{Z}/n\mathbb{Z})$ Generation**: `sl2UpperTransvection (ZMod n)`
and `sl2LowerTransvection (ZMod n)` generate $\mathrm{SL}_2(\mathbb{Z}/n\mathbb{Z})$. -/
theorem closure_sl2Transvections_zmod_eq_top (n : ℕ) :
    Subgroup.closure ({sl2UpperTransvection (ZMod n), sl2LowerTransvection (ZMod n)} :
      Set (Matrix.SpecialLinearGroup (Fin 2) (ZMod n))) = ⊤ := by
  let φ := Matrix.SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom (ZMod n))
  have hφU : φ (sl2UpperTransvection ℤ) = sl2UpperTransvection (ZMod n) := Subtype.ext
    (matrix_fin2_ext (by simp [φ, coe_sl2UpperTransvection]) (by simp [φ, coe_sl2UpperTransvection])
      (by simp [φ, coe_sl2UpperTransvection]) (by simp [φ, coe_sl2UpperTransvection]))
  have hφL : φ (sl2LowerTransvection ℤ) = sl2LowerTransvection (ZMod n) := Subtype.ext
    (matrix_fin2_ext (by simp [φ, coe_sl2LowerTransvection]) (by simp [φ, coe_sl2LowerTransvection])
      (by simp [φ, coe_sl2LowerTransvection]) (by simp [φ, coe_sl2LowerTransvection]))
  rw [Subgroup.eq_top_iff']
  intro A
  obtain ⟨γ, hγ⟩ := Matrix.SpecialLinearGroup.map_intCast_zmod_surjective (d := n) A
  exact hγ ▸ map_mem_of_mem_closure φ (by
      rintro _ (rfl | rfl)
      · exact hφU ▸ Subgroup.subset_closure (by simp)
      · exact hφL ▸ Subgroup.subset_closure (by simp))
    (closure_sl2Transvections_int_eq_top ▸ Subgroup.mem_top γ)

/-- `sl2MulEquivSp2` maps the two standard $\mathrm{SL}_2$ transvections to $\mathrm{Sp}_2$
transvection matrices along $e_0$ and $f_0$. -/
theorem sl2MulEquivSp2_transvections (R : Type u) [CommRing R] :
    sl2MulEquivSp2 R (sl2UpperTransvection R) =
        spTransvectionMatrix 1 R (Pi.single (Sum.inl 0) 1) 1 ∧
      sl2MulEquivSp2 R (sl2LowerTransvection R) =
        spTransvectionMatrix 1 R (Pi.single (Sum.inr 0) 1) (-1) := by
  have he0 : (@finSumFinEquiv 1 1) (Sum.inl 0) = 0 := rfl
  have he1 : (@finSumFinEquiv 1 1) (Sum.inr 0) = 1 := rfl
  refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
  · rw [coe_spTransvectionMatrix]
    change (sl2UpperTransvection R : Matrix (Fin 2) (Fin 2) R).submatrix
      (@finSumFinEquiv 1 1) (@finSumFinEquiv 1 1) = _
    rw [coe_sl2UpperTransvection]
    exact matrix_sum_fin1_ext
      (by simp [Matrix.J, fromBlocks, mulVec, dotProduct, Fintype.sum_sum_type, he0])
      (by simp [Matrix.J, fromBlocks, mulVec, dotProduct, Fintype.sum_sum_type, he0, he1])
      (by simp [Matrix.J, fromBlocks, mulVec, dotProduct, Fintype.sum_sum_type, he0, he1])
      (by simp [Matrix.J, fromBlocks, mulVec, dotProduct, Fintype.sum_sum_type, he1])
  · rw [coe_spTransvectionMatrix]
    change (sl2LowerTransvection R : Matrix (Fin 2) (Fin 2) R).submatrix
      (@finSumFinEquiv 1 1) (@finSumFinEquiv 1 1) = _
    rw [coe_sl2LowerTransvection]
    exact matrix_sum_fin1_ext
      (by simp [Matrix.J, fromBlocks, mulVec, dotProduct, Fintype.sum_sum_type, he0])
      (by simp [Matrix.J, fromBlocks, mulVec, dotProduct, Fintype.sum_sum_type, he0, he1])
      (by simp [Matrix.J, fromBlocks, mulVec, dotProduct, Fintype.sum_sum_type, he0, he1])
      (by simp [Matrix.J, fromBlocks, mulVec, dotProduct, Fintype.sum_sum_type, he1])

/-- **Full $\mathrm{Sp}_2(\mathbb{Z}/n\mathbb{Z})$ Generation**: the two standard symplectic
transvection matrices along $e_0$ and $f_0$ generate `Matrix.symplecticGroup (Fin 1) (ZMod n)`. -/
theorem closure_sp2Transvections_zmod_eq_top (n : ℕ) :
    Subgroup.closure ({spTransvectionMatrix 1 (ZMod n) (Pi.single (Sum.inl 0) 1) 1,
        spTransvectionMatrix 1 (ZMod n) (Pi.single (Sum.inr 0) 1) (-1)} :
      Set (Matrix.symplecticGroup (Fin 1) (ZMod n))) = ⊤ := by
  obtain ⟨hU, hL⟩ := sl2MulEquivSp2_transvections (ZMod n)
  rw [Subgroup.eq_top_iff']
  intro B
  let A := (sl2MulEquivSp2 (ZMod n)).symm B
  exact ((sl2MulEquivSp2 (ZMod n)).apply_symm_apply B) ▸
    map_mem_of_mem_closure (sl2MulEquivSp2 (ZMod n)).toMonoidHom (by
      rintro _ (rfl | rfl)
      · exact hU ▸ Subgroup.subset_closure (by simp)
      · exact hL ▸ Subgroup.subset_closure (by simp))
    (closure_sl2Transvections_zmod_eq_top n ▸ Subgroup.mem_top A)

end RootGraphAndSL2

/-! ### 5. Sharpness Counterexample: Orthogonal Symplectic Splitting -/

section Sharpness

section SharpnessCommRing

variable {R : Type u} {V : Type v} [CommRing R] [AddCommGroup V] [Module R V]

/-- Subgroup of `SymplecticAut ω` generated by transvections along root vectors in $S$. -/
def spTransvectionSubgroupOn (ω : BilinForm R V) (hAlt : ω.IsAlt) (S : Set V) :
    Subgroup (SymplecticAut ω) :=
  Subgroup.closure {t | ∃ δ ∈ S, ∃ c : R, t = spTransvection ω hAlt δ c}

/-- Restricting transvections to $\emptyset$ yields the trivial subgroup. -/
@[simp]
theorem spTransvectionSubgroupOn_empty (ω : BilinForm R V) (hAlt : ω.IsAlt) :
    spTransvectionSubgroupOn ω hAlt ∅ = ⊥ := by simp [spTransvectionSubgroupOn]

/-- Restricting transvections to `Set.univ` recovers `spTransvectionSubgroup`. -/
@[simp]
theorem spTransvectionSubgroupOn_univ (ω : BilinForm R V) (hAlt : ω.IsAlt) :
    spTransvectionSubgroupOn ω hAlt Set.univ = spTransvectionSubgroup ω hAlt := by
  simp [spTransvectionSubgroupOn, spTransvectionSubgroup]

/-- **Orthogonal-Splitting Invariance**: if $\omega(V_1, V_2) = 0$ and $S \subseteq V_1 \cup V_2$,
every element of `spTransvectionSubgroupOn ω hAlt S` preserves both $V_1$ and $V_2$. -/
theorem mem_submodules_of_mem_spTransvectionSubgroupOn {ω : BilinForm R V} (hAlt : ω.IsAlt)
    {V₁ V₂ : Submodule R V} (hOrtho : ∀ u ∈ V₁, ∀ w ∈ V₂, ω u w = 0)
    {S : Set V} (hS : S ⊆ (V₁ : Set V) ∪ (V₂ : Set V))
    {g : SymplecticAut ω} (hg : g ∈ spTransvectionSubgroupOn ω hAlt S) :
    (∀ u ∈ V₁, (g : V ≃ₗ[R] V) u ∈ V₁) ∧ (∀ w ∈ V₂, (g : V ≃ₗ[R] V) w ∈ V₂) := by
  have hgen : ∀ δ ∈ S, ∀ c : R,
      (∀ u ∈ V₁, ((spTransvection ω hAlt δ c : SymplecticAut ω) : V ≃ₗ[R] V) u ∈ V₁) ∧
        (∀ w ∈ V₂, ((spTransvection ω hAlt δ c : SymplecticAut ω) : V ≃ₗ[R] V) w ∈ V₂) := by
    intro δ hδ c
    rcases hS hδ with hδ₁ | hδ₂
    · refine ⟨fun u hu ↦ ?_, fun w hw ↦ ?_⟩
      · rw [spTransvection_apply]
        exact V₁.add_mem hu (V₁.smul_mem c (V₁.smul_mem (ω u δ) hδ₁))
      · rwa [spTransvection_apply, hAlt.isRefl _ _ (hOrtho δ hδ₁ w hw), zero_smul, smul_zero,
          add_zero]
    · refine ⟨fun u hu ↦ ?_, fun w hw ↦ ?_⟩
      · rwa [spTransvection_apply, hOrtho u hu δ hδ₂, zero_smul, smul_zero, add_zero]
      · rw [spTransvection_apply]
        exact V₂.add_mem hw (V₂.smul_mem c (V₂.smul_mem (ω w δ) hδ₂))
  suffices (∀ u ∈ V₁, (g : V ≃ₗ[R] V) u ∈ V₁) ∧ (∀ w ∈ V₂, (g : V ≃ₗ[R] V) w ∈ V₂) ∧
      (∀ u ∈ V₁, ((g⁻¹ : SymplecticAut ω) : V ≃ₗ[R] V) u ∈ V₁) ∧
      (∀ w ∈ V₂, ((g⁻¹ : SymplecticAut ω) : V ≃ₗ[R] V) w ∈ V₂) from ⟨this.1, this.2.1⟩
  refine Subgroup.closure_induction (fun t ht ↦ ?_)
    ⟨fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h⟩
    (fun a b _ _ ha hb ↦
      ⟨fun u hu ↦ ha.1 _ (hb.1 u hu), fun w hw ↦ ha.2.1 _ (hb.2.1 w hw),
       fun u hu ↦ _root_.mul_inv_rev a b ▸ hb.2.2.1 _ (ha.2.2.1 u hu),
       fun w hw ↦ _root_.mul_inv_rev a b ▸ hb.2.2.2 _ (ha.2.2.2 w hw)⟩)
    (fun a _ ha ↦ ⟨ha.2.2.1, ha.2.2.2, inv_inv a ▸ ha.1, inv_inv a ▸ ha.2.1⟩) hg
  rcases ht with ⟨δ, hδ, c, rfl⟩
  exact ⟨(hgen δ hδ c).1, (hgen δ hδ c).2,
    (spTransvection_inv ω hAlt δ c).symm ▸ (hgen δ hδ (-c)).1,
    (spTransvection_inv ω hAlt δ c).symm ▸ (hgen δ hδ (-c)).2⟩

end SharpnessCommRing

/-- **Abstract Sharpness Theorem**: for nonzero disjoint $\omega$-orthogonal subspaces $V_1, V_2$
and $S \subseteq V_1 \cup V_2$, `spTransvectionSubgroupOn ω hAlt S` is strictly smaller than
`SymplecticAut ω` and reducible. -/
theorem spTransvectionSubgroupOn_ne_top_of_orthogonal_split {K : Type u} {V : Type v} [Field K]
    [AddCommGroup V] [Module K V] {ω : BilinForm K V} (hAlt : ω.IsAlt)
    (hNondeg : ω.Nondegenerate) {V₁ V₂ : Submodule K V} (hV₁ : V₁ ≠ ⊥) (hV₂ : V₂ ≠ ⊥)
    (hDisj : Disjoint V₁ V₂) (hOrtho : ∀ u ∈ V₁, ∀ w ∈ V₂, ω u w = 0)
    {S : Set V} (hS : S ⊆ (V₁ : Set V) ∪ (V₂ : Set V)) :
    spTransvectionSubgroupOn ω hAlt S ≠ ⊤ ∧
      ¬ ActsIrreducibly (spTransvectionSubgroupOn ω hAlt S) := by
  obtain ⟨u₁, hu₁V₁, hu₁_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV₁
  obtain ⟨u₂, hu₂V₂, hu₂_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV₂
  have hu₂_not_V₁ : u₂ ∉ V₁ := fun hu₂V₁ ↦
    hu₂_ne (Submodule.disjoint_def.mp hDisj u₂ hu₂V₁ hu₂V₂)
  refine ⟨fun htop ↦ ?_, fun hirr ↦ ?_⟩
  · obtain ⟨g, _, hgu⟩ := exists_spTransvectionSubgroup_apply_eq hAlt hNondeg hu₁_ne hu₂_ne
    have hgS : g ∈ spTransvectionSubgroupOn ω hAlt S := htop ▸ Subgroup.mem_top g
    exact hu₂_not_V₁ (hgu ▸ (mem_submodules_of_mem_spTransvectionSubgroupOn hAlt hOrtho hS hgS).1
      u₁ hu₁V₁)
  · have hV₁_inv : ∀ g ∈ spTransvectionSubgroupOn ω hAlt S,
        V₁.map (g : V ≃ₗ[K] V).toLinearMap ≤ V₁ := by
      rintro g hg _ ⟨u, hu, rfl⟩
      exact (mem_submodules_of_mem_spTransvectionSubgroupOn hAlt hOrtho hS hg).1 u hu
    rcases hirr.2 V₁ hV₁_inv with hbot | htopV₁
    · exact hV₁ hbot
    · exact hu₂_not_V₁ (htopV₁ ▸ Submodule.mem_top)

/-- First hyperbolic 2-plane $\mathrm{span}\{e_0, f_0\} \le K^4$. -/
def splitSubspaceLeft (K : Type u) [Field K] : Submodule K ((Fin 2 ⊕ Fin 2) → K) :=
  Submodule.span K ({Pi.single (Sum.inl 0) 1, Pi.single (Sum.inr 0) 1} : Set _)

/-- Second hyperbolic 2-plane $\mathrm{span}\{e_1, f_1\} \le K^4$. -/
def splitSubspaceRight (K : Type u) [Field K] : Submodule K ((Fin 2 ⊕ Fin 2) → K) :=
  Submodule.span K ({Pi.single (Sum.inl 1) 1, Pi.single (Sum.inr 1) 1} : Set _)

/-- Standard four-element symplectic basis $\{e_0, f_0, e_1, f_1\}$ of $K^4$. -/
def disconnectedBasisFinset (K : Type u) [Field K] [DecidableEq K] :
    Finset ((Fin 2 ⊕ Fin 2) → K) :=
  {Pi.single (Sum.inl 0) 1, Pi.single (Sum.inr 0) 1,
   Pi.single (Sum.inl 1) 1, Pi.single (Sum.inr 1) 1}

/-- **Concrete $K^4$ Disconnected Root-Graph Sharpness Theorem**: `disconnectedBasisFinset K`
spans $K^4 = V_1 \oplus V_2$, has disconnected non-orthogonality graph, and generates a reducible
proper subgroup of `SymplecticAut (stdSymplecticForm 2 K)`. -/
theorem disconnectedBasisFinset_strict_subgroup_and_reducible (K : Type u) [Field K]
    [DecidableEq K] :
    Submodule.span K (disconnectedBasisFinset K : Set ((Fin 2 ⊕ Fin 2) → K)) = ⊤ ∧
      IsCompl (splitSubspaceLeft K) (splitSubspaceRight K) ∧
      ¬ (nonOrthoGraph (stdSymplecticForm 2 K) (stdSymplecticForm_isAlt 2 K)
          (disconnectedBasisFinset K)).Connected ∧
      spTransvectionSubgroupOn (stdSymplecticForm 2 K) (stdSymplecticForm_isAlt 2 K)
          (disconnectedBasisFinset K : Set _) ≠ ⊤ ∧
      ¬ ActsIrreducibly (spTransvectionSubgroupOn (stdSymplecticForm 2 K)
          (stdSymplecticForm_isAlt 2 K) (disconnectedBasisFinset K : Set _)) := by
  let e₀ : (Fin 2 ⊕ Fin 2) → K := Pi.single (Sum.inl 0) 1
  let f₀ : (Fin 2 ⊕ Fin 2) → K := Pi.single (Sum.inr 0) 1
  let e₁ : (Fin 2 ⊕ Fin 2) → K := Pi.single (Sum.inl 1) 1
  let f₁ : (Fin 2 ⊕ Fin 2) → K := Pi.single (Sum.inr 1) 1
  have hdecomp : ∀ v : (Fin 2 ⊕ Fin 2) → K, v = (v (Sum.inl 0) • e₀ + v (Sum.inr 0) • f₀) +
      (v (Sum.inl 1) • e₁ + v (Sum.inr 1) • f₁) := fun v ↦ funext fun idx ↦ by
    rcases idx with i | i
    · fin_cases i
      · simp [e₀, f₀, e₁, f₁]
      · simp [e₀, f₀, e₁, f₁]
    · fin_cases i
      · simp [e₀, f₀, e₁, f₁]
      · simp [e₀, f₀, e₁, f₁]
  have hspan : Submodule.span K (disconnectedBasisFinset K : Set ((Fin 2 ⊕ Fin 2) → K)) = ⊤ :=
    eq_top_iff.mpr fun v _ ↦ hdecomp v ▸ Submodule.add_mem _
      (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [disconnectedBasisFinset, e₀])))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [disconnectedBasisFinset, f₀]))))
      (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [disconnectedBasisFinset, e₁])))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [disconnectedBasisFinset, f₁]))))
  have hdisj : Disjoint (splitSubspaceLeft K) (splitSubspaceRight K) :=
    Submodule.disjoint_def.mpr fun v hvL hvR ↦ by
      rcases Submodule.mem_span_pair.mp hvL with ⟨a₀, b₀, rfl⟩
      rcases Submodule.mem_span_pair.mp hvR with ⟨a₁, b₁, hEq⟩
      refine funext fun idx ↦ ?_
      rcases idx with i | i
      · fin_cases i
        · simpa [e₀, f₀, e₁, f₁] using congrFun hEq.symm (Sum.inl 0)
        · simp
      · fin_cases i
        · simpa [e₀, f₀, e₁, f₁] using congrFun hEq.symm (Sum.inr 0)
        · simp
  have hcodisj : Codisjoint (splitSubspaceLeft K) (splitSubspaceRight K) :=
    codisjoint_iff.mpr <| eq_top_iff.mpr fun v _ ↦ hdecomp v ▸ Submodule.mem_sup.mpr
      ⟨_, Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [e₀])))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [f₀]))),
       _, Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [e₁])))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [f₁]))), rfl⟩
  have hortho : ∀ u ∈ splitSubspaceLeft K, ∀ w ∈ splitSubspaceRight K,
      stdSymplecticForm 2 K u w = 0 := fun u hu w hw ↦ by
    rcases Submodule.mem_span_pair.mp hu with ⟨a₀, b₀, rfl⟩
    rcases Submodule.mem_span_pair.mp hw with ⟨a₁, b₁, rfl⟩
    simp [stdSymplecticForm_apply, Matrix.J, fromBlocks_mulVec, neg_mulVec, dotProduct,
      Fintype.sum_sum_type, Fin.sum_univ_two]
  have hnot_conn : ¬ (nonOrthoGraph (stdSymplecticForm 2 K) (stdSymplecticForm_isAlt 2 K)
      (disconnectedBasisFinset K)).Connected := fun hconn ↦ by
    obtain ⟨p⟩ := hconn ⟨e₀, by simp [disconnectedBasisFinset, e₀]⟩
      ⟨e₁, by simp [disconnectedBasisFinset, e₁]⟩
    have hstay : ∀ {x y : disconnectedBasisFinset K},
        (nonOrthoGraph (stdSymplecticForm 2 K) (stdSymplecticForm_isAlt 2 K)
          (disconnectedBasisFinset K)).Walk x y →
        x.1 ∈ splitSubspaceLeft K → y.1 ∈ splitSubspaceLeft K := fun {x y} pw ↦ by
      induction pw with
      | nil => exact id
      | @cons x m y hadj _ ih =>
        intro hxL
        have hmS := m.2
        simp only [disconnectedBasisFinset, Finset.mem_insert, Finset.mem_singleton] at hmS
        rcases hmS with hm | hm | hm | hm
        · exact ih (hm ▸ Submodule.subset_span (by simp))
        · exact ih (hm ▸ Submodule.subset_span (by simp))
        · exact False.elim (hadj (hortho x.1 hxL m.1 (hm ▸ Submodule.subset_span (by simp))))
        · exact False.elim (hadj (hortho x.1 hxL m.1 (hm ▸ Submodule.subset_span (by simp))))
    simpa [e₁] using congrFun (Submodule.disjoint_def.mp hdisj e₁
      (hstay p (Submodule.subset_span (by simp [e₀]))) (Submodule.subset_span (by simp [e₁])))
      (Sum.inl 1)
  have hV₁_ne : splitSubspaceLeft K ≠ ⊥ := fun hbot ↦ by
    have h0 : e₀ ∈ (⊥ : Submodule K _) := hbot ▸ Submodule.subset_span (by simp [e₀])
    rw [Submodule.mem_bot] at h0
    simpa [e₀] using congrFun h0 (Sum.inl 0)
  have hV₂_ne : splitSubspaceRight K ≠ ⊥ := fun hbot ↦ by
    have h0 : e₁ ∈ (⊥ : Submodule K _) := hbot ▸ Submodule.subset_span (by simp [e₁])
    rw [Submodule.mem_bot] at h0
    simpa [e₁] using congrFun h0 (Sum.inl 1)
  have hsubS : (disconnectedBasisFinset K : Set ((Fin 2 ⊕ Fin 2) → K)) ⊆
      (splitSubspaceLeft K : Set _) ∪ (splitSubspaceRight K : Set _) := fun v hv ↦ by
    simp only [disconnectedBasisFinset, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact Or.inl (Submodule.subset_span (by simp))
    · exact Or.inl (Submodule.subset_span (by simp))
    · exact Or.inr (Submodule.subset_span (by simp))
    · exact Or.inr (Submodule.subset_span (by simp))
  obtain ⟨hne, hred⟩ := spTransvectionSubgroupOn_ne_top_of_orthogonal_split
    (stdSymplecticForm_isAlt 2 K) (stdSymplecticForm_nondegenerate 2 K)
    hV₁_ne hV₂_ne hdisj hortho hsubS
  exact ⟨hspan, ⟨hdisj, hcodisj⟩, hnot_conn, hne, hred⟩

end Sharpness

end NumberTheory.GaloisRepresentations.SymplecticTransvection
