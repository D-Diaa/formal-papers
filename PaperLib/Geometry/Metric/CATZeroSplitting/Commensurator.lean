module

public import PaperLib.Geometry.Metric.CATZeroSplitting.FlatTorus

import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Parallel Flat Sets and the Commensurator Splitting Lemma

This module proves the isometric splitting of the union of parallel $k$-flats and the
Commensurator Splitting Lemma for commensurated free abelian subgroups acting on $\mathrm{CAT}(0)$
metric spaces:

- **Parallel flat sets**: for any isometric $k$-flat $F : \mathbb{R}^k \to X$ in a complete
  $\mathrm{CAT}(0)$ space, `Metric.parallelFlatSet F` is nonempty, closed, geodesically convex,
  and splits isometrically as $Y \times_{\ell^2} \mathbb{R}^k$.
- **Commensurator Splitting Lemma**: if a free abelian subgroup $A \le \Gamma$ of rank $k$ acting
  metrically properly and semisimply is commensurated in a cocompact subgroup
  $\Gamma \le \mathrm{Isom}(X)$ of a complete $\mathrm{CAT}(0)$ space with geodesic ray extension,
  then $X$ splits isometrically and $\Gamma$-invariantly as
  `WithLp 2 (Y × EuclideanSpace ℝ (Fin k)) ≃ᵢ X`.

## Main declarations

- `Metric.IsCommensurated`, `Metric.AreParallelFlats`, `Metric.parallelFlatSet`: commensurated
  subgroups and parallel $k$-flat sets.
- `Metric.commensurator_splitting`: $\Gamma$-invariant Euclidean splitting from a commensurated
  free abelian subgroup.
-/

public section

open Filter Set
open scoped Topology ENNReal NNReal BigOperators PaperLib.Metric PaperLib.WithLp

namespace Metric

section Commensurator

variable {X : Type*} [MetricSpace X]

/-! ### 3. Parallel Flat Sets and Commensurator Splitting Lemma -/

/-- A subgroup $A \le \Gamma$ is **commensurated** in $\Gamma$ if for every $\gamma \in \Gamma$,
$A \cap \gamma A \gamma^{-1}$ has finite index in both $A$ and $\gamma A \gamma^{-1}$. -/
def IsCommensurated {G : Type*} [Group G] (A Γ : Subgroup G) : Prop :=
  ∀ γ ∈ Γ,
    ((A ⊓ A.map (MulAut.conj γ).toMonoidHom).subgroupOf A).FiniteIndex ∧
    ((A ⊓ A.map (MulAut.conj γ).toMonoidHom).subgroupOf
      (A.map (MulAut.conj γ).toMonoidHom)).FiniteIndex

theorem isCommensurated_def {G : Type*} [Group G] (A Γ : Subgroup G) :
    IsCommensurated A Γ = ∀ γ ∈ Γ,
      ((A ⊓ A.map (MulAut.conj γ).toMonoidHom).subgroupOf A).FiniteIndex ∧
      ((A ⊓ A.map (MulAut.conj γ).toMonoidHom).subgroupOf
        (A.map (MulAut.conj γ).toMonoidHom)).FiniteIndex := (rfl)

@[grind =] theorem isCommensurated_iff {G : Type*} [Group G] {A Γ : Subgroup G} :
    IsCommensurated A Γ ↔ ∀ γ ∈ Γ,
      ((A ⊓ A.map (MulAut.conj γ).toMonoidHom).subgroupOf A).FiniteIndex ∧
      ((A ⊓ A.map (MulAut.conj γ).toMonoidHom).subgroupOf
        (A.map (MulAut.conj γ).toMonoidHom)).FiniteIndex := Iff.rfl

/-- Two isometric $k$-flats $F_1, F_2 : \mathbb{R}^k \to X$ are **parallel** if there exist an
isometry $\varphi : \mathbb{R}^k \simeq_i \mathbb{R}^k$ and $C \in \mathbb{R}$ with
$d(F_1(u), F_2(\varphi(u))) \le C$ for all $u \in \mathbb{R}^k$. -/
def AreParallelFlats {k : ℕ} (F₁ F₂ : EuclideanSpace ℝ (Fin k) → X) : Prop :=
  Isometry F₁ ∧ Isometry F₂ ∧
    ∃ (φ : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)) (C : ℝ),
      ∀ u : EuclideanSpace ℝ (Fin k), dist (F₁ u) (F₂ (φ u)) ≤ C

theorem areParallelFlats_def {k : ℕ} (F₁ F₂ : EuclideanSpace ℝ (Fin k) → X) :
    AreParallelFlats F₁ F₂ = (Isometry F₁ ∧ Isometry F₂ ∧
      ∃ (φ : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)) (C : ℝ),
        ∀ u : EuclideanSpace ℝ (Fin k), dist (F₁ u) (F₂ (φ u)) ≤ C) := (rfl)

@[grind =] theorem areParallelFlats_iff {k : ℕ} {F₁ F₂ : EuclideanSpace ℝ (Fin k) → X} :
    AreParallelFlats F₁ F₂ ↔ Isometry F₁ ∧ Isometry F₂ ∧
      ∃ (φ : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)) (C : ℝ),
        ∀ u : EuclideanSpace ℝ (Fin k), dist (F₁ u) (F₂ (φ u)) ≤ C := Iff.rfl

/-- The union $P(F)$ of all isometric $k$-flats parallel to an isometric $k$-flat $F$. -/
def parallelFlatSet {k : ℕ} (F : EuclideanSpace ℝ (Fin k) → X) : Set X :=
  {x : X | ∃ F' : EuclideanSpace ℝ (Fin k) → X, AreParallelFlats F F' ∧ x ∈ range F'}

theorem parallelFlatSet_def {k : ℕ} (F : EuclideanSpace ℝ (Fin k) → X) :
    parallelFlatSet F =
      {x : X | ∃ F' : EuclideanSpace ℝ (Fin k) → X, AreParallelFlats F F' ∧ x ∈ range F'} := (rfl)

@[grind =] theorem mem_parallelFlatSet_iff {k : ℕ} {F : EuclideanSpace ℝ (Fin k) → X} {x : X} :
    x ∈ parallelFlatSet F ↔
      ∃ F' : EuclideanSpace ℝ (Fin k) → X, AreParallelFlats F F' ∧ x ∈ range F' := Iff.rfl

@[simp] theorem isCommensurated_self {G : Type*} [Group G] (A : Subgroup G) :
    IsCommensurated A A := by
  intro γ hγ
  have hconj : A.map (MulAut.conj γ).toMonoidHom = A := by
    ext x; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    exact ⟨fun ⟨a, ha, h⟩ ↦ h ▸ A.mul_mem (A.mul_mem hγ ha) (A.inv_mem hγ),
      fun hx ↦ ⟨γ⁻¹ * x * γ, A.mul_mem (A.mul_mem (A.inv_mem hγ) hx) hγ, by simp [mul_assoc]⟩⟩
  rw [hconj, inf_idem, Subgroup.subgroupOf_self]
  exact ⟨inferInstance, inferInstance⟩

@[simp] theorem isCommensurated_bot {G : Type*} [Group G] (Γ : Subgroup G) :
    IsCommensurated (⊥ : Subgroup G) Γ := by
  intro γ _
  rw [Subgroup.map_bot, inf_idem, Subgroup.subgroupOf_self]
  exact ⟨inferInstance, inferInstance⟩

@[simp] theorem areParallelFlats_self_iff {k : ℕ} {F : EuclideanSpace ℝ (Fin k) → X} :
    AreParallelFlats F F ↔ Isometry F :=
  ⟨fun h ↦ h.1, fun hF ↦ ⟨hF, hF, IsometryEquiv.refl _, 0, fun u ↦ le_of_eq (dist_self (F u))⟩⟩

@[simp] theorem apply_mem_parallelFlatSet {k : ℕ} {F : EuclideanSpace ℝ (Fin k) → X}
    (hF : Isometry F) (u : EuclideanSpace ℝ (Fin k)) : F u ∈ parallelFlatSet F :=
  ⟨F, areParallelFlats_self_iff.2 hF, u, rfl⟩

private lemma withLpProd_dist_sq_eq {Y E : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace E]
    (y₁ y₂ : Y) (u₁ u₂ : E) :
    dist (WithLp.toLp 2 (y₁, u₁)) (WithLp.toLp 2 (y₂, u₂)) ^ 2 =
      dist y₁ y₂ ^ 2 + dist u₁ u₂ ^ 2 := by
  rw [PaperLib.WithLp.prod_dist_sq_eq]; rfl

private lemma AreParallelFlats.symm {k : ℕ} {F₁ F₂ : EuclideanSpace ℝ (Fin k) → X}
    (h : AreParallelFlats F₁ F₂) : AreParallelFlats F₂ F₁ := by
  obtain ⟨h₁, h₂, φ, C, hC⟩ := h
  refine ⟨h₂, h₁, φ.symm, C, fun u ↦ ?_⟩
  rw [dist_comm]; simpa [φ.apply_symm_apply] using hC (φ.symm u)

private lemma AreParallelFlats.trans {k : ℕ} {F₁ F₂ F₃ : EuclideanSpace ℝ (Fin k) → X}
    (h₁₂ : AreParallelFlats F₁ F₂) (h₂₃ : AreParallelFlats F₂ F₃) : AreParallelFlats F₁ F₃ := by
  obtain ⟨h₁, _, φ₁, C₁, hC₁⟩ := h₁₂; obtain ⟨_, h₃, φ₂, C₂, hC₂⟩ := h₂₃
  exact ⟨h₁, h₃, φ₁.trans φ₂, C₁ + C₂, fun u ↦
    (dist_triangle _ (F₂ (φ₁ u)) _).trans (add_le_add (hC₁ u) (hC₂ (φ₁ u)))⟩

private lemma AreParallelFlats.comp_isometryEquiv {k : ℕ} {F₁ F₂ : EuclideanSpace ℝ (Fin k) → X}
    (h : AreParallelFlats F₁ F₂) (g : X ≃ᵢ X) : AreParallelFlats (g ∘ F₁) (g ∘ F₂) := by
  obtain ⟨h₁, h₂, φ, C, hC⟩ := h
  exact ⟨g.isometry.comp h₁, g.isometry.comp h₂, φ, C, fun u ↦ by
    simpa [Function.comp_apply, g.dist_eq] using hC u⟩

private lemma exists_mulEquiv_of_finiteIndex_freeAbelian {G : Type*} [Group G] {k : ℕ}
    {A : Subgroup G} (e : A ≃* Multiplicative (Fin k → ℤ))
    {B : Subgroup A} [B.FiniteIndex] :
    Nonempty (B ≃* Multiplicative (Fin k → ℤ)) := by
  let S : AddSubgroup (Fin k → ℤ) :=
    (B.map e.toMonoidHom).toAddSubgroup
  let N : Submodule ℤ (Fin k → ℤ) := S.toIntSubmodule
  obtain ⟨n, ⟨bN⟩⟩ := Submodule.nonempty_basis_of_pid (Pi.basisFun ℤ (Fin k)) N
  have hle : n ≤ k := by
    have h1 := Submodule.finrank_le N
    rwa [Module.finrank_eq_card_basis bN, Module.finrank_fin_fun, Fintype.card_fin] at h1
  have hge : k ≤ n := by
    have hB_norm : B.Normal := ⟨fun b hb g ↦ by
      have hcomm : g * b * g⁻¹ = b := e.injective (by
        rw [map_mul, map_mul, map_inv, mul_comm (e g), mul_inv_cancel_right])
      rwa [hcomm]⟩
    have hB_idx : B.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
    let m : ℕ := B.index
    have hm_ne : (m : ℤ) ≠ 0 := by exact_mod_cast hB_idx
    have hm_mem (x : Fin k → ℤ) : (m : ℤ) • x ∈ N := by
      let a : A := e.symm (Multiplicative.ofAdd x)
      have ha_pow : a ^ m ∈ B := Subgroup.pow_index_mem B a
      have hmap : e (a ^ m) ∈ B.map e.toMonoidHom := ⟨a ^ m, ha_pow, rfl⟩
      have heq : Multiplicative.toAdd (e (a ^ m)) = (m : ℤ) • x := by
        simp [a, map_pow]
      change (m : ℤ) • x ∈ S
      rw [← heq]; exact hmap
    let f : (Fin k → ℤ) →ₗ[ℤ] N :=
      { toFun := fun x ↦ ⟨(m : ℤ) • x, hm_mem x⟩
        map_add' := fun x y ↦ Subtype.ext (smul_add _ x y)
        map_smul' := fun r x ↦ Subtype.ext (smul_comm (m : ℤ) r x) }
    have hf_inj : Function.Injective f := fun x y hxy ↦ by
      ext i
      have hi := congrFun (congrArg Subtype.val hxy) i
      simp only [f, LinearMap.coe_mk, AddHom.coe_mk, zsmul_eq_mul] at hi
      exact mul_left_cancel₀ hm_ne hi
    have h2 := LinearMap.finrank_le_finrank_of_injective hf_inj
    rwa [Module.finrank_eq_card_basis bN, Module.finrank_fin_fun, Fintype.card_fin] at h2
  have hnk : n = k := le_antisymm hle hge
  subst hnk
  let e1 : B ≃* (B.map e.toMonoidHom) :=
    MulEquiv.ofBijective (e.toMonoidHom.subgroupMap B)
      ⟨fun x y hxy ↦ Subtype.ext (e.injective (congrArg Subtype.val hxy)),
       fun ⟨y, x, hx, hy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hy⟩⟩
  let e2 : (B.map e.toMonoidHom) ≃* Multiplicative N :=
    { toFun := fun y ↦ Multiplicative.ofAdd ⟨Multiplicative.toAdd y.1, y.2⟩
      invFun := fun z ↦ ⟨Multiplicative.ofAdd (Multiplicative.toAdd z).1,
        (Multiplicative.toAdd z).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  let e3 : Multiplicative N ≃* Multiplicative (Fin n → ℤ) :=
    AddEquiv.toMultiplicative bN.equivFun.toAddEquiv
  exact ⟨(e1.trans e2).trans e3⟩

private lemma parallelFlatSet_splitting :
    ∀ {k : ℕ} {X : Type*} [MetricSpace X] [CompleteSpace X] [TauCeti.IsCATZeroSpace X]
      {F : EuclideanSpace ℝ (Fin k) → X} (_hF : Isometry F),
      ∃ (Y : Set X), Y ⊆ parallelFlatSet F ∧ Y.Nonempty ∧ IsClosed Y ∧ IsGeodesicallyConvex Y ∧
        ∃ (Φ : WithLp 2 (Y × EuclideanSpace ℝ (Fin k)) ≃ᵢ parallelFlatSet F) (y₀ : Y),
          ∀ u : EuclideanSpace ℝ (Fin k),
            (Φ (WithLp.toLp 2 (y₀, u)) : X) = F u := by
  intro k
  induction k with
  | zero =>
    intro X _ _ _ F hF
    have huniv : parallelFlatSet F = univ := by
      ext x; simp only [mem_parallelFlatSet_iff, mem_univ, iff_true]
      refine ⟨fun _ ↦ x, ⟨hF, Isometry.of_dist_eq fun u v ↦ by
        rw [Subsingleton.elim u v, dist_self, dist_self],
        IsometryEquiv.refl _, dist (F 0) x, fun u ↦ by rw [Subsingleton.elim u 0]⟩, 0, rfl⟩
    let eU : X ≃ᵢ parallelFlatSet F :=
      { toFun := fun x ↦ ⟨x, by rw [huniv]; trivial⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }
    let eY : (univ : Set X) ≃ᵢ X :=
      { toFun := Subtype.val
        invFun := fun x ↦ ⟨x, trivial⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }
    refine ⟨univ, by rw [huniv], ⟨F 0, trivial⟩, isClosed_univ, isGeodesicallyConvex_univ,
      (withLpProdFinZero.trans eY).trans eU, ⟨F 0, trivial⟩, fun u ↦ by
        simp [eU, eY, Subsingleton.elim u 0]⟩
  | succ k ih =>
    intro X _ _ _ F hF
    let snocE (u : EuclideanSpace ℝ (Fin k)) (t : ℝ) : EuclideanSpace ℝ (Fin (k + 1)) :=
      (EuclideanSpace.equiv (Fin (k + 1)) ℝ).symm (Fin.snoc (α := fun _ ↦ ℝ) u.ofLp t)
    have hsnoc_dist_sq (u₁ u₂ : EuclideanSpace ℝ (Fin k)) (t₁ t₂ : ℝ) :
        dist (snocE u₁ t₁) (snocE u₂ t₂) ^ 2 = dist u₁ u₂ ^ 2 + (t₁ - t₂) ^ 2 := by
      rw [PiLp.dist_sq_eq_of_L2, PiLp.dist_sq_eq_of_L2, Fin.sum_univ_castSucc]
      simp [snocE, Fin.snoc_castSucc, Fin.snoc_last, Real.dist_eq, sq_abs]
    let γ : ℝ → X := fun t ↦ F (snocE 0 t)
    have hγ : IsIsometricLine γ := isIsometricLine_iff.2 fun s t ↦ by
      rw [hF.dist_eq]
      have hsq : dist (snocE 0 s) (snocE 0 t) ^ 2 = |s - t| ^ 2 := by
        rw [hsnoc_dist_sq, dist_self, zero_pow two_ne_zero, zero_add, sq_abs]
      nlinarith [dist_nonneg (x := snocE 0 s) (y := snocE 0 t), abs_nonneg (s - t)]
    have hF_par (u : EuclideanSpace ℝ (Fin k)) : AreParallelLines γ (fun t ↦ F (snocE u t)) := by
      refine areParallelLines_iff.2 ⟨hγ, isIsometricLine_iff.2 fun s t ↦ ?_, ‖u‖, fun t ↦ ?_⟩
      · rw [hF.dist_eq]
        have hsq : dist (snocE u s) (snocE u t) ^ 2 = |s - t| ^ 2 := by
          rw [hsnoc_dist_sq, dist_self, zero_pow two_ne_zero, zero_add, sq_abs]
        nlinarith [dist_nonneg (x := snocE u s) (y := snocE u t), abs_nonneg (s - t)]
      · rw [hF.dist_eq]
        have hsq : dist (snocE 0 t) (snocE u t) ^ 2 = ‖u‖ ^ 2 := by
          rw [hsnoc_dist_sq, sub_self, zero_pow two_ne_zero, add_zero, dist_zero_left]
        nlinarith [dist_nonneg (x := snocE 0 t) (y := snocE u t), norm_nonneg u]
    have hF_bus0 (u : EuclideanSpace ℝ (Fin k)) : busemannPos γ (F (snocE u 0)) = 0 := by
      rw [busemannPos_def]
      have hlim : Tendsto (fun T : ℝ ↦ dist (F (snocE u 0)) (γ T) - T) atTop (𝓝 0) := by
        have hlo : ∀ᶠ T : ℝ in atTop, (0 : ℝ) ≤ dist (F (snocE u 0)) (γ T) - T := by
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
          rw [hF.dist_eq]
          have hsq : T ^ 2 ≤ dist (snocE u 0) (snocE 0 T) ^ 2 := by
            rw [hsnoc_dist_sq]; nlinarith [dist_nonneg (x := u) (y := 0)]
          nlinarith [dist_nonneg (x := snocE u 0) (y := snocE 0 T)]
        have hhi : ∀ᶠ T : ℝ in atTop,
            dist (F (snocE u 0)) (γ T) - T ≤ ‖u‖ ^ 2 / (2 * T) := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
          rw [hF.dist_eq]
          have hsq : dist (snocE u 0) (snocE 0 T) ^ 2 ≤ (T + ‖u‖ ^ 2 / (2 * T)) ^ 2 := by
            rw [hsnoc_dist_sq, dist_zero_right]
            have hid : (T + ‖u‖ ^ 2 / (2 * T)) ^ 2 - (‖u‖ ^ 2 + (0 - T) ^ 2) =
                (‖u‖ ^ 2 / (2 * T)) ^ 2 := by field_simp [hT.ne']; ring
            linarith [sq_nonneg (‖u‖ ^ 2 / (2 * T))]
          nlinarith [dist_nonneg (x := snocE u 0) (y := snocE 0 T),
            show (0 : ℝ) ≤ T + ‖u‖ ^ 2 / (2 * T) by positivity]
        have hlim_hi : Tendsto (fun T : ℝ ↦ ‖u‖ ^ 2 / (2 * T)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop zero_lt_two)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_hi hlo hhi
      exact tendsto_nhds_unique (tendsto_dist_sub_busemannRay hγ.isIsometricRay _) hlim
    set Y₀ := parallelSlice γ
    have hY₀_closed : IsClosed Y₀ := isClosed_parallelSlice hγ
    have hY₀_comp : CompleteSpace Y₀ := hY₀_closed.isComplete.completeSpace_coe
    have hY₀_conv : IsGeodesicallyConvex Y₀ := isGeodesicallyConvex_parallelSlice hγ
    have hY₀_cat0 : TauCeti.IsCATZeroSpace Y₀ :=
      PaperLib.Metric.IsCATZeroSpace.subtype_of_isGeodesicallyConvex hY₀_conv
    let Fk : EuclideanSpace ℝ (Fin k) → Y₀ := fun u ↦
      ⟨F (snocE u 0), mem_parallelSlice_iff.2
        ⟨mem_parallelSet_iff.2 ⟨fun t ↦ F (snocE u t), hF_par u, 0, rfl⟩, hF_bus0 u⟩⟩
    have hFk_iso : Isometry Fk := Isometry.of_dist_eq fun u₁ u₂ ↦ by
      rw [Subtype.dist_eq, hF.dist_eq]
      have hsq : dist (snocE u₁ 0) (snocE u₂ 0) ^ 2 = dist u₁ u₂ ^ 2 := by
        rw [hsnoc_dist_sq]; simp
      nlinarith [dist_nonneg (x := snocE u₁ 0) (y := snocE u₂ 0), dist_nonneg (x := u₁) (y := u₂)]
    obtain ⟨Y₁, hY₁_sub, hY₁_ne, hY₁_closed, hY₁_conv, Φ₁, y₁₀, hΦ₁₀⟩ := ih hFk_iso
    let Y : Set X := Subtype.val '' Y₁
    have hY_ne : Y.Nonempty := hY₁_ne.image _
    have hY_closed : IsClosed Y :=
      IsClosed.isClosedEmbedding_subtypeVal hY₀_closed |>.isClosedMap _ hY₁_closed
    have hY_conv : IsGeodesicallyConvex Y := by
      rw [isGeodesicallyConvex_iff]; rintro σ x₁ x₂ hσ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩ θ hθ
      have hmem0 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : σ t ∈ Y₀ :=
        isGeodesicallyConvex_iff.1 hY₀_conv hσ y₁.2 y₂.2 t ht
      let σ₀ : ℝ → Y₀ := fun t ↦ if ht : t ∈ Icc (0 : ℝ) 1 then ⟨σ t, hmem0 t ht⟩ else y₁
      have hσ₀ : TauCeti.IsGeodesicSegment σ₀ y₁ y₂ := by
        refine ⟨Subtype.ext (by simp [σ₀, hσ.source]), Subtype.ext (by simp [σ₀, hσ.target]),
          fun s hs t ht ↦ ?_⟩
        simp only [σ₀, hs, ht, ↓reduceDIte, Subtype.dist_eq]; exact hσ.dist_eq s hs t ht
      exact ⟨σ₀ θ, isGeodesicallyConvex_iff.1 hY₁_conv hσ₀ hy₁ hy₂ θ hθ, by
        simp only [σ₀, hθ, ↓reduceDIte]⟩
    let eY₁ : Y ≃ᵢ Y₁ :=
      { toFun := fun y ↦ ⟨⟨y.1, by obtain ⟨y', _, hy'⟩ := y.2; exact hy' ▸ y'.2⟩, by
          obtain ⟨y', hy', hy'eq⟩ := y.2
          have : (⟨y.1, hy'eq ▸ y'.2⟩ : Y₀) = y' := Subtype.ext hy'eq.symm
          rwa [this]⟩
        invFun := fun y ↦ ⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }
    let mapOut : WithLp 2 (Y × EuclideanSpace ℝ (Fin (k + 1))) → X := fun p ↦
      let q := (withLpProdSnoc k).symm p
      (parallelSplittingEquiv (γ := γ)
        (WithLp.toLp 2 ((Φ₁ (WithLp.toLp 2 (eY₁ q.fst.fst, q.fst.snd)) : Y₀), q.snd)) : X)
    have hmapOut_iso : Isometry mapOut := Isometry.of_dist_eq fun p₁ p₂ ↦ by
      set q₁ := (withLpProdSnoc k).symm p₁; set q₂ := (withLpProdSnoc k).symm p₂
      have h1 : dist (mapOut p₁) (mapOut p₂) = dist q₁ q₂ := by
        have hsq : dist (mapOut p₁) (mapOut p₂) ^ 2 = dist q₁ q₂ ^ 2 := by
          change dist (parallelSplittingEquiv (γ := γ)
            (WithLp.toLp 2 ((Φ₁ (WithLp.toLp 2 (eY₁ q₁.fst.fst, q₁.fst.snd)) : Y₀), q₁.snd)) : X)
            (parallelSplittingEquiv (γ := γ)
            (WithLp.toLp 2 ((Φ₁ (WithLp.toLp 2 (eY₁ q₂.fst.fst, q₂.fst.snd)) : Y₀),
              q₂.snd)) : X) ^ 2 = _
          rw [← Subtype.dist_eq, (parallelSplittingEquiv (γ := γ)).dist_eq,
            withLpProd_dist_sq_eq, ← Subtype.dist_eq, Φ₁.dist_eq, withLpProd_dist_sq_eq,
            eY₁.dist_eq, PaperLib.WithLp.prod_dist_sq_eq, PaperLib.WithLp.prod_dist_sq_eq]
        nlinarith [dist_nonneg (x := mapOut p₁) (y := mapOut p₂), dist_nonneg (x := q₁) (y := q₂)]
      exact h1.trans ((withLpProdSnoc k).symm.dist_eq p₁ p₂)
    let y₀ : Y := eY₁.symm y₁₀
    have hmapOut_y₀ (v : EuclideanSpace ℝ (Fin (k + 1))) :
        mapOut (WithLp.toLp 2 (y₀, v)) = F v := by
      set u : EuclideanSpace ℝ (Fin k) :=
        (EuclideanSpace.equiv (Fin k) ℝ).symm (Fin.init v.ofLp)
      set t : ℝ := v.ofLp (Fin.last k)
      have hv : v = snocE u t := by
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp [snocE, t, Fin.snoc_last]
        · simp [snocE, u, Fin.init, Fin.snoc_castSucc]
      rw [hv]
      have hpar_eq := eq_parallelSplittingEquiv_of_areParallelLines (hF_par u) (Fk u) 0
        (by rw [parallelSplittingEquiv_zero]) t
      rw [zero_add] at hpar_eq
      have hq : (withLpProdSnoc k).symm (WithLp.toLp 2 (y₀, snocE u t)) =
          WithLp.toLp 2 (WithLp.toLp 2 (y₀, u), t) := by
        rw [withLpProdSnoc_symm_apply]
        apply (WithLp.equiv 2 _).injective; apply Prod.ext
        · apply (WithLp.equiv 2 _).injective; apply Prod.ext
          · rfl
          · ext j; simp [snocE]
        · simp [snocE, Fin.snoc_last]
      change (parallelSplittingEquiv (γ := γ) (WithLp.toLp 2 ((Φ₁ (WithLp.toLp 2
        (eY₁ ((withLpProdSnoc k).symm (WithLp.toLp 2 (y₀, snocE u t))).fst.fst,
        ((withLpProdSnoc k).symm (WithLp.toLp 2 (y₀, snocE u t))).fst.snd)) : Y₀),
        ((withLpProdSnoc k).symm (WithLp.toLp 2 (y₀, snocE u t))).snd)) : X) = _
      rw [hq, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.toLp_fst, WithLp.toLp_snd,
        eY₁.apply_symm_apply, hΦ₁₀ u, ← hpar_eq]
    have hrange_eq : range mapOut = parallelFlatSet F := by
      ext x; constructor
      · rintro ⟨p, rfl⟩
        refine ⟨fun v ↦ mapOut (WithLp.toLp 2 (p.fst, v)), ⟨hF,
          hmapOut_iso.comp (Isometry.of_dist_eq fun u₁ u₂ ↦ by
            have hsq : dist (WithLp.toLp 2 (p.fst, u₁)) (WithLp.toLp 2 (p.fst, u₂)) ^ 2 =
                dist u₁ u₂ ^ 2 := by
              rw [withLpProd_dist_sq_eq, dist_self, zero_pow two_ne_zero, zero_add]
            nlinarith [dist_nonneg (x := WithLp.toLp 2 (p.fst, u₁))
              (y := WithLp.toLp 2 (p.fst, u₂)), dist_nonneg (x := u₁) (y := u₂)]),
          IsometryEquiv.refl _, dist y₀ p.fst, fun v ↦ ?_⟩, p.snd, by congr 1⟩
        change dist (F v) (mapOut (WithLp.toLp 2 (p.fst, v))) ≤ dist y₀ p.fst
        rw [← hmapOut_y₀ v, hmapOut_iso.dist_eq]
        have hsq : dist (WithLp.toLp 2 (y₀, v)) (WithLp.toLp 2 (p.fst, v)) ^ 2 =
            dist y₀ p.fst ^ 2 := by
          rw [withLpProd_dist_sq_eq, dist_self, zero_pow two_ne_zero, add_zero]
        nlinarith [dist_nonneg (x := WithLp.toLp 2 (y₀, v)) (y := WithLp.toLp 2 (p.fst, v)),
          dist_nonneg (x := y₀) (y := p.fst)]
      · rintro ⟨F', ⟨-, hF', φ, C, hC⟩, v', rfl⟩
        let G : EuclideanSpace ℝ (Fin (k + 1)) → X := F' ∘ φ
        have hG_iso : Isometry G := hF'.comp φ.isometry
        have hG_par (u : EuclideanSpace ℝ (Fin k)) :
            AreParallelLines γ (fun t ↦ G (snocE u t)) := by
          refine (hF_par u).trans (areParallelLines_iff.2
            ⟨(areParallelLines_iff.1 (hF_par u)).2.1, isIsometricLine_iff.2 fun s t ↦ ?_, C,
              fun t ↦ hC (snocE u t)⟩)
          rw [hG_iso.dist_eq]
          have hsq : dist (snocE u s) (snocE u t) ^ 2 = |s - t| ^ 2 := by
            rw [hsnoc_dist_sq, dist_self, zero_pow two_ne_zero, zero_add, sq_abs]
          nlinarith [dist_nonneg (x := snocE u s) (y := snocE u t), abs_nonneg (s - t)]
        have hG_mem (u : EuclideanSpace ℝ (Fin k)) (t : ℝ) : G (snocE u t) ∈ parallelSet γ :=
          mem_parallelSet_iff.2 ⟨fun s ↦ G (snocE u s), hG_par u, t, rfl⟩
        let Gk : EuclideanSpace ℝ (Fin k) → Y₀ := fun u ↦
          ((parallelSplittingEquiv (γ := γ)).symm ⟨G (snocE u 0), hG_mem u 0⟩).fst
        let sG : EuclideanSpace ℝ (Fin k) → ℝ := fun u ↦
          ((parallelSplittingEquiv (γ := γ)).symm ⟨G (snocE u 0), hG_mem u 0⟩).snd
        have hG_split (u : EuclideanSpace ℝ (Fin k)) (t : ℝ) :
            G (snocE u t) = (parallelSplittingEquiv (γ := γ)
              (WithLp.toLp 2 (Gk u, sG u + t)) : X) := by
          refine eq_parallelSplittingEquiv_of_areParallelLines (hG_par u) (Gk u) (sG u) ?_ t
          have hp : WithLp.toLp 2 (Gk u, sG u) =
              (parallelSplittingEquiv (γ := γ)).symm ⟨G (snocE u 0), hG_mem u 0⟩ :=
            (WithLp.equiv 2 _).injective rfl
          rw [hp]; exact (congrArg Subtype.val
            ((parallelSplittingEquiv (γ := γ)).apply_symm_apply ⟨G (snocE u 0), hG_mem u 0⟩)).symm
        have hsG_const (u : EuclideanSpace ℝ (Fin k)) : sG u = sG 0 := by
          have hdist (t : ℝ) : dist (Gk u) (Gk 0) ^ 2 + (sG u - (sG 0 + t)) ^ 2 =
              dist u 0 ^ 2 + t ^ 2 := by
            have h1 := hG_iso.dist_eq (snocE u 0) (snocE 0 t)
            have hL : dist (G (snocE u 0)) (G (snocE 0 t)) ^ 2 =
                dist (Gk u) (Gk 0) ^ 2 + (sG u - (sG 0 + t)) ^ 2 := by
              rw [hG_split u 0, add_zero, hG_split 0 t, ← Subtype.dist_eq,
                (parallelSplittingEquiv (γ := γ)).dist_eq, withLpProd_dist_sq_eq, Real.dist_eq,
                sq_abs]
            have hR : dist (snocE u 0) (snocE 0 t) ^ 2 = dist u 0 ^ 2 + t ^ 2 := by
              rw [hsnoc_dist_sq]; ring
            rw [h1] at hL; linarith
          linarith [hdist 1, hdist (-1)]
        have hGk_iso : Isometry Gk := Isometry.of_dist_eq fun u₁ u₂ ↦ by
          have h1 := hG_iso.dist_eq (snocE u₁ 0) (snocE u₂ 0)
          have hL : dist (G (snocE u₁ 0)) (G (snocE u₂ 0)) ^ 2 = dist (Gk u₁) (Gk u₂) ^ 2 := by
            rw [hG_split u₁ 0, hG_split u₂ 0, add_zero, add_zero, hsG_const u₁, hsG_const u₂,
              ← Subtype.dist_eq, (parallelSplittingEquiv (γ :=
                γ)).dist_eq, PaperLib.WithLp.prod_dist_sq_eq]
            simp
          have hR : dist (snocE u₁ 0) (snocE u₂ 0) ^ 2 = dist u₁ u₂ ^ 2 := by
            rw [hsnoc_dist_sq]; simp
          rw [h1, hR] at hL
          nlinarith [dist_nonneg (x := Gk u₁) (y := Gk u₂), dist_nonneg (x := u₁) (y := u₂)]
        have hGk_par : AreParallelFlats Fk Gk := by
          refine ⟨hFk_iso, hGk_iso, IsometryEquiv.refl _, C, fun u ↦ ?_⟩
          have h1 := WithLp.dist_fst_le
            ((parallelSplittingEquiv (γ := γ)).symm
              ⟨F (snocE u 0), (mem_parallelSlice_iff.1 (Fk u).2).1⟩)
            ((parallelSplittingEquiv (γ := γ)).symm ⟨G (snocE u 0), hG_mem u 0⟩)
          rw [(parallelSplittingEquiv (γ := γ)).symm.dist_eq, Subtype.dist_eq] at h1
          have hfst : ((parallelSplittingEquiv (γ := γ)).symm
              ⟨F (snocE u 0), (mem_parallelSlice_iff.1 (Fk u).2).1⟩).fst = Fk u :=
            parallelSplittingEquiv_symm_fst (Fk u)
          rw [hfst] at h1; exact h1.trans (hC (snocE u 0))
        set v := φ.symm v'
        have hFv : F' v' = G v := by simp [G, v]
        set u : EuclideanSpace ℝ (Fin k) :=
          (EuclideanSpace.equiv (Fin k) ℝ).symm (Fin.init v.ofLp)
        set t : ℝ := v.ofLp (Fin.last k)
        have hv : v = snocE u t := by
          ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simp [snocE, t, Fin.snoc_last]
          · simp [snocE, u, Fin.init, Fin.snoc_castSucc]
        have hGku_mem : Gk u ∈ parallelFlatSet Fk := ⟨Gk, hGk_par, u, rfl⟩
        set q₁ := Φ₁.symm ⟨Gk u, hGku_mem⟩
        refine ⟨withLpProdSnoc k
          (WithLp.toLp 2 (WithLp.toLp 2 (eY₁.symm q₁.fst, q₁.snd), sG u + t)), ?_⟩
        rw [hFv, hv, hG_split u t]
        simp only [mapOut, IsometryEquiv.symm_apply_apply, WithLp.toLp_fst, WithLp.toLp_snd,
          IsometryEquiv.apply_symm_apply]
        have hq₁ : WithLp.toLp 2 (q₁.fst, q₁.snd) = q₁ := (WithLp.equiv 2 _).injective rfl
        rw [hq₁, Φ₁.apply_symm_apply]
    have hY_sub : Y ⊆ parallelFlatSet F := by
      rintro _ ⟨y₁, hy₁, rfl⟩
      rw [← hrange_eq]
      set q₁ := Φ₁.symm ⟨y₁, hY₁_sub hy₁⟩
      refine ⟨withLpProdSnoc k (WithLp.toLp 2 (WithLp.toLp 2 (eY₁.symm q₁.fst, q₁.snd), 0)), ?_⟩
      simp only [mapOut, IsometryEquiv.symm_apply_apply, WithLp.toLp_fst, WithLp.toLp_snd,
        IsometryEquiv.apply_symm_apply]
      have hq₁ : WithLp.toLp 2 (q₁.fst, q₁.snd) = q₁ := (WithLp.equiv 2 _).injective rfl
      rw [hq₁, Φ₁.apply_symm_apply, parallelSplittingEquiv_zero]
    let Φ : WithLp 2 (Y × EuclideanSpace ℝ (Fin (k + 1))) ≃ᵢ parallelFlatSet F :=
      { toFun := fun p ↦ ⟨mapOut p, hrange_eq ▸ ⟨p, rfl⟩⟩
        invFun := fun x ↦ (hrange_eq.symm ▸ x.2 : x.1 ∈ range mapOut).choose
        left_inv := fun p ↦ hmapOut_iso.injective
          (hrange_eq.symm ▸ (hrange_eq ▸ ⟨p, rfl⟩) : mapOut p ∈ range mapOut).choose_spec
        right_inv := fun x ↦ Subtype.ext
          (hrange_eq.symm ▸ x.2 : x.1 ∈ range mapOut).choose_spec
        isometry_toFun := Isometry.of_dist_eq fun p₁ p₂ ↦ hmapOut_iso.dist_eq p₁ p₂ }
    exact ⟨Y, hY_sub, hY_ne, hY_closed, hY_conv, Φ, y₀, hmapOut_y₀⟩

private lemma exists_linearIsometry_approx_of_lattice {k : ℕ}
    {v₁ v₂ : Fin k → EuclideanSpace ℝ (Fin k)} (hli₁ : LinearIndependent ℝ v₁)
    (hli₂ : LinearIndependent ℝ v₂) {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (hf : Isometry f)
    (hper : ∀ z : Fin k → ℤ, ∀ u : EuclideanSpace ℝ (Fin k),
      f (u + ∑ i : Fin k, (z i : ℝ) • v₁ i) = f u + ∑ i : Fin k, (z i : ℝ) • v₂ i) :
    ∃ (L : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)) (C : ℝ),
      ∀ u : EuclideanSpace ℝ (Fin k), dist (f u) (L u) ≤ C := by
  have hcard : Fintype.card (Fin k) = Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) := by
    simp
  let b₁ : Module.Basis (Fin k) ℝ (EuclideanSpace ℝ (Fin k)) :=
    basisOfLinearIndependentOfCardEqFinrank' v₁ hli₁ hcard
  let b₂ : Module.Basis (Fin k) ℝ (EuclideanSpace ℝ (Fin k)) :=
    basisOfLinearIndependentOfCardEqFinrank' v₂ hli₂ hcard
  let T : EuclideanSpace ℝ (Fin k) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin k) := b₁.equiv b₂ (Equiv.refl _)
  have hTv (z : Fin k → ℤ) :
      T (∑ i : Fin k, (z i : ℝ) • v₁ i) = ∑ i : Fin k, (z i : ℝ) • v₂ i := by
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
    have hb₁ : b₁ i = v₁ i := by simp [b₁, coe_basisOfLinearIndependentOfCardEqFinrank']
    have hb₂ : b₂ i = v₂ i := by simp [b₂, coe_basisOfLinearIndependentOfCardEqFinrank']
    rw [← hb₁, ← hb₂]; simp [T]
  obtain ⟨C₀, hC₀, hcov⟩ := linearIndependent_basis_cocompact hli₁
  have hbd_T : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : EuclideanSpace ℝ (Fin k), ‖T u‖ ≤ M * ‖u‖ := by
    let Tc : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
      ⟨T.toLinearMap, T.toLinearMap.continuous_of_finiteDimensional⟩
    exact ⟨‖Tc‖, norm_nonneg Tc, fun u ↦ Tc.le_opNorm u⟩
  obtain ⟨M, hM, hT_le⟩ := hbd_T
  have hdiff_bdd (u : EuclideanSpace ℝ (Fin k)) :
      dist (f u) (f 0 + T u) ≤ C₀ + M * C₀ := by
    obtain ⟨z, hz⟩ := hcov u
    set w₁ := ∑ i : Fin k, (z i : ℝ) • v₁ i
    set w₂ := ∑ i : Fin k, (z i : ℝ) • v₂ i
    set r := u - w₁
    have hr : ‖r‖ ≤ C₀ := by simpa [r, w₁, dist_eq_norm, norm_sub_rev] using hz
    have hfu : f u = f r + w₂ := by
      have hu : u = r + w₁ := by simp [r]
      rw [hu, hper z r]
    have hTu : T u = T r + w₂ := by
      have hu : u = r + w₁ := by simp [r]
      rw [hu, map_add, hTv z]
    rw [hfu, hTu, dist_eq_norm]
    have hsub : (f r + w₂) - (f 0 + (T r + w₂)) = (f r - f 0) - T r := by abel
    rw [hsub]
    calc ‖(f r - f 0) - T r‖ ≤ ‖f r - f 0‖ + ‖T r‖ := norm_sub_le _ _
      _ = dist (f r) (f 0) + ‖T r‖ := by rw [dist_eq_norm]
      _ = dist r 0 + ‖T r‖ := by rw [hf.dist_eq]
      _ = ‖r‖ + ‖T r‖ := by rw [dist_zero_right]
      _ ≤ C₀ + M * ‖r‖ := add_le_add hr (hT_le r)
      _ ≤ C₀ + M * C₀ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hr hM)
  have hT_norm (u : EuclideanSpace ℝ (Fin k)) : ‖T u‖ = ‖u‖ := by
    have hstep (n : ℕ) : |‖T u‖ - ‖u‖| ≤ (C₀ + M * C₀) / ((n : ℝ) + 1) := by
      set s : ℝ := (n : ℝ) + 1; have hs : 0 < s := by positivity
      have h1 := hdiff_bdd (s • u)
      rw [dist_eq_norm, map_smul] at h1
      have h2 : |‖f (s • u) - f 0‖ - ‖s • T u‖| ≤ ‖(f (s • u) - f 0) - s • T u‖ :=
        abs_norm_sub_norm_le _ _
      have hsub : f (s • u) - (f 0 + s • T u) = (f (s • u) - f 0) - s • T u := by abel
      rw [hsub] at h1
      have hfsu : ‖f (s • u) - f 0‖ = s * ‖u‖ := by
        rw [← dist_eq_norm, hf.dist_eq, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos hs]
      have hTsu : ‖s • T u‖ = s * ‖T u‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
      rw [hfsu, hTsu, abs_sub_comm, ← mul_sub, abs_mul, abs_of_pos hs] at h2
      exact (le_div_iff₀' hs).2 (h2.trans h1)
    have h0 : |‖T u‖ - ‖u‖| ≤ 0 := ge_of_tendsto (by
      simpa using (tendsto_const_nhds (x := C₀ + M * C₀)).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))) (Eventually.of_forall fun n ↦ by
      simpa [div_eq_mul_inv] using hstep n)
    linarith [abs_nonneg (‖T u‖ - ‖u‖), abs_eq_zero.1 (le_antisymm h0 (abs_nonneg _))]
  let L : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k) :=
    { toFun := fun u ↦ f 0 + T u
      invFun := fun u ↦ T.symm (u - f 0)
      left_inv := fun u ↦ by simp
      right_inv := fun u ↦ by simp
      isometry_toFun := Isometry.of_dist_eq fun u₁ u₂ ↦ by
        rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub, hT_norm] }
  exact ⟨L, C₀ + M * C₀, hdiff_bdd⟩

/-- **Commensurator Splitting Lemma**: if a free abelian subgroup $A \le \Gamma$ of rank $k$ acting
metrically properly and semisimply on a nonempty complete $\mathrm{CAT}(0)$ space $X$ with geodesic
ray extension is commensurated in a cocompact subgroup $\Gamma \le \mathrm{Isom}(X)$, then $X$
splits isometrically and $\Gamma$-invariantly as `WithLp 2 (Y × EuclideanSpace ℝ (Fin k)) ≃ᵢ X`. -/
theorem commensurator_splitting [CompleteSpace X] [TauCeti.IsCATZeroSpace X] [Nonempty X]
    (hray : HasGeodesicRayExtension X) {k : ℕ} {A Γ : Subgroup (X ≃ᵢ X)}
    (e : A ≃* Multiplicative (Fin k → ℤ)) (hprop : IsMetricProperAction A)
    (hsemi : ∀ a ∈ A, IsSemisimple a) (hco : IsCocompactAction Γ) (hcomm : IsCommensurated A Γ) :
    ∃ (Y : Set X), Y.Nonempty ∧ IsClosed Y ∧ IsGeodesicallyConvex Y ∧
      ∃ Φ : WithLp 2 (Y × EuclideanSpace ℝ (Fin k)) ≃ᵢ X,
        ∀ γ ∈ Γ, ∃ (γY : Y ≃ᵢ Y) (γE : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)),
          ∀ (y : Y) (u : EuclideanSpace ℝ (Fin k)),
            γ (Φ (WithLp.toLp 2 (y, u))) = Φ (WithLp.toLp 2 (γY y, γE u)) := by
  obtain ⟨YA, -, hYA_ne, -, -, ΦA, wA, hliA, hactA⟩ := flatTorus_splitting e hprop hsemi
  obtain ⟨yA0, hyA0⟩ := hYA_ne
  let F : EuclideanSpace ℝ (Fin k) → X := fun u ↦ (ΦA (WithLp.toLp 2 (⟨yA0, hyA0⟩, u)) : X)
  have hF_iso : Isometry F := Isometry.of_dist_eq fun u₁ u₂ ↦ by
    rw [← Subtype.dist_eq, ΦA.dist_eq]
    have hsq : dist (WithLp.toLp 2 ((⟨yA0, hyA0⟩ : YA), u₁))
        (WithLp.toLp 2 ((⟨yA0, hyA0⟩ : YA), u₂)) ^ 2 = dist u₁ u₂ ^ 2 := by
      rw [withLpProd_dist_sq_eq, dist_self, zero_pow two_ne_zero, zero_add]
    nlinarith [dist_nonneg (x := WithLp.toLp 2 ((⟨yA0, hyA0⟩ : YA), u₁))
      (y := WithLp.toLp 2 ((⟨yA0, hyA0⟩ : YA), u₂)), dist_nonneg (x := u₁) (y := u₂)]
  have hF_par (γ : X ≃ᵢ X) (hγ : γ ∈ Γ) : AreParallelFlats F (γ ∘ F) := by
    let Aγ : Subgroup (X ≃ᵢ X) := A.map (MulAut.conj γ).toMonoidHom
    let B : Subgroup (X ≃ᵢ X) := A ⊓ Aγ
    have hBA_fin : (B.subgroupOf A).FiniteIndex := (hcomm γ hγ).1
    obtain ⟨eB⟩ := exists_mulEquiv_of_finiteIndex_freeAbelian e (B := B.subgroupOf A)
    let eB' : B ≃* Multiplicative (Fin k → ℤ) :=
      ({ toFun := fun b ↦ ⟨⟨b.1, b.2.1⟩, b.2⟩
         invFun := fun b ↦ ⟨b.1.1, b.2⟩
         left_inv := fun _ ↦ rfl
         right_inv := fun _ ↦ rfl
         map_mul' := fun _ _ ↦ rfl } : B ≃* B.subgroupOf A).trans eB
    have hB_prop : IsMetricProperAction B := hprop.mono inf_le_left
    have hB_semi : ∀ b ∈ B, IsSemisimple b := fun b hb ↦ hsemi b hb.1
    obtain ⟨YB, -, -, -, hYB_conv, ΦB, wB, hliB, hactB⟩ := flatTorus_splitting eB' hB_prop hB_semi
    have : TauCeti.IsCATZeroSpace YB :=
      PaperLib.Metric.IsCATZeroSpace.subtype_of_isGeodesicallyConvex hYB_conv
    have hsub_par (G : EuclideanSpace ℝ (Fin k) → X) (hG : Isometry G)
        (hG_sub : ∀ u, G u ∈ commonMinSet B)
        (vG : Fin k → EuclideanSpace ℝ (Fin k)) (hvG_li : LinearIndependent ℝ vG)
        (hG_act : ∀ z : Fin k → ℤ, ∀ u : EuclideanSpace ℝ (Fin k),
          (eB'.symm (Multiplicative.ofAdd z)).1 (G u) = G (u + ∑ i, (z i : ℝ) • vG i)) :
        ∃ (yB : YB) (L : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)) (C : ℝ),
          ∀ u : EuclideanSpace ℝ (Fin k),
            dist (G u) (ΦB (WithLp.toLp 2 (yB, L u)) : X) ≤ C := by
      let f : EuclideanSpace ℝ (Fin k) → WithLp 2 (YB × EuclideanSpace ℝ (Fin k)) :=
        fun u ↦ ΦB.symm ⟨G u, hG_sub u⟩
      have hf_iso : Isometry f := ΦB.symm.isometry.comp (Isometry.of_dist_eq fun u₁ u₂ ↦
        (Subtype.dist_eq _ _).trans (hG.dist_eq u₁ u₂))
      have hf_per (z : Fin k → ℤ) (u : EuclideanSpace ℝ (Fin k)) :
          f (u + ∑ i, (z i : ℝ) • vG i) = WithLp.toLp 2 ((f u).fst, (f u).snd +
            Multiplicative.toAdd (wB (eB'.symm (Multiplicative.ofAdd z)))) := by
        apply ΦB.injective; apply Subtype.ext
        have h1 : (ΦB (f (u + ∑ i, (z i : ℝ) • vG i)) : X) =
            (eB'.symm (Multiplicative.ofAdd z)).1 (G u) := by
          have h0 : (ΦB (f (u + ∑ i, (z i : ℝ) • vG i)) : X) = G (u + ∑ i, (z i : ℝ) • vG i) :=
            congrArg Subtype.val (ΦB.apply_symm_apply ⟨G (u + ∑ i, (z i : ℝ) • vG i), hG_sub _⟩)
          rw [h0, hG_act z u]
        have h2 : G u = (ΦB (WithLp.toLp 2 ((f u).fst, (f u).snd)) : X) := by
          have hp : WithLp.toLp 2 ((f u).fst, (f u).snd) = f u := (WithLp.equiv 2 _).injective rfl
          rw [hp]; exact (congrArg Subtype.val (ΦB.apply_symm_apply ⟨G u, hG_sub u⟩)).symm
        rw [h1, h2, hactB]
      obtain ⟨C₀, -, hcov⟩ := linearIndependent_basis_cocompact hvG_li
      have hfst_bdd (u : EuclideanSpace ℝ (Fin k)) : dist (f u).fst (f 0).fst ≤ C₀ := by
        obtain ⟨z, hz⟩ := hcov u
        have hshift : (f (∑ i, (z i : ℝ) • vG i)).fst = (f 0).fst := by
          have := hf_per z 0; rw [zero_add] at this; rw [this]; rfl
        rw [← hshift]
        exact (WithLp.dist_fst_le _ _).trans ((hf_iso.dist_eq _ _).trans_le
          (by simpa [dist_comm] using hz))
      have hfst_const (u : EuclideanSpace ℝ (Fin k)) : (f u).fst = (f 0).fst :=
        fst_const_of_isometry_withLpProd_bdd hf_iso hfst_bdd u
      let fE : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) := fun u ↦ (f u).snd
      have hfE_iso : Isometry fE := Isometry.of_dist_eq fun u₁ u₂ ↦ by
        have h1 := hf_iso.dist_eq u₁ u₂
        have hL : dist (f u₁) (f u₂) ^ 2 = dist (fE u₁) (fE u₂) ^ 2 := by
          rw [PaperLib.WithLp.prod_dist_sq_eq, hfst_const u₁, hfst_const u₂, dist_self,
            zero_pow two_ne_zero, zero_add]
        rw [h1] at hL
        nlinarith [dist_nonneg (x := fE u₁) (y := fE u₂), dist_nonneg (x := u₁) (y := u₂)]
      have hfE_per (z : Fin k → ℤ) (u : EuclideanSpace ℝ (Fin k)) :
          fE (u + ∑ i, (z i : ℝ) • vG i) = fE u +
            ∑ i, (z i : ℝ) •
              Multiplicative.toAdd (wB (eB'.symm (Multiplicative.ofAdd (Pi.single i 1)))) := by
        simpa [fE, hom_sum_eq_w eB' wB z] using congrArg (fun p ↦ p.snd) (hf_per z u)
      obtain ⟨L, C, hC⟩ := exists_linearIsometry_approx_of_lattice hvG_li hliB hfE_iso hfE_per
      refine ⟨(f 0).fst, L, C, fun u ↦ ?_⟩
      have hGu : G u = (ΦB (WithLp.toLp 2 ((f 0).fst, fE u)) : X) := by
        have hp : WithLp.toLp 2 ((f 0).fst, fE u) = f u := by
          apply (WithLp.equiv 2 _).injective; apply Prod.ext
          · exact (hfst_const u).symm
          · rfl
        rw [hp]; exact (congrArg Subtype.val (ΦB.apply_symm_apply ⟨G u, hG_sub u⟩)).symm
      rw [hGu, ← Subtype.dist_eq, ΦB.dist_eq]
      have hsq : dist (WithLp.toLp 2 ((f 0).fst, fE u)) (WithLp.toLp 2 ((f 0).fst, L u)) ^ 2 =
          dist (fE u) (L u) ^ 2 := by
        rw [withLpProd_dist_sq_eq, dist_self, zero_pow two_ne_zero, zero_add]
      have heq : dist (WithLp.toLp 2 ((f 0).fst, fE u)) (WithLp.toLp 2 ((f 0).fst, L u)) =
          dist (fE u) (L u) := by
        nlinarith [dist_nonneg (x := WithLp.toLp 2 ((f 0).fst, fE u))
          (y := WithLp.toLp 2 ((f 0).fst, L u)), dist_nonneg (x := fE u) (y := L u)]
      rw [heq]; exact hC u
    have hli_sub (S : Subgroup A) [S.FiniteIndex] (eS : S ≃* Multiplicative (Fin k → ℤ)) :
        LinearIndependent ℝ (fun i : Fin k ↦
          Multiplicative.toAdd (wA (eS.symm (Multiplicative.ofAdd (Pi.single i 1))).1)) := by
      have hS_norm : S.Normal := ⟨fun s hs g ↦ by
        have hcomm : g * s * g⁻¹ = s := e.injective (by
          rw [map_mul, map_mul, map_inv, mul_comm (e g), mul_inv_cancel_right])
        rwa [hcomm]⟩
      have hcard : Fintype.card (Fin k) = Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) := by
        simp
      let bA : Module.Basis (Fin k) ℝ (EuclideanSpace ℝ (Fin k)) :=
        basisOfLinearIndependentOfCardEqFinrank' _ hliA hcard
      have hm_ne : (S.index : ℝ) ≠ 0 := by
        exact_mod_cast (Subgroup.FiniteIndex.index_ne_zero (H := S))
      have hspan : Submodule.span ℝ (range fun i : Fin k ↦
          Multiplicative.toAdd (wA (eS.symm (Multiplicative.ofAdd (Pi.single i 1))).1)) = ⊤ := by
        rw [eq_top_iff]; intro u _
        have hu : u = ∑ j : Fin k, bA.repr u j • bA j := (bA.sum_repr u).symm
        rw [hu]; refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
        let aj : A := e.symm (Multiplicative.ofAdd (Pi.single j 1))
        have haj_pow : aj ^ S.index ∈ S := Subgroup.pow_index_mem S aj
        set z := Multiplicative.toAdd (eS ⟨aj ^ S.index, haj_pow⟩)
        have hdecomp : Multiplicative.toAdd (wA (aj ^ S.index)) =
            ∑ i : Fin k, (z i : ℝ) •
              Multiplicative.toAdd (wA (eS.symm (Multiplicative.ofAdd (Pi.single i 1))).1) := by
          have h1 : (eS.symm (Multiplicative.ofAdd z)).1 = aj ^ S.index := by
            have h0 : eS.symm (Multiplicative.ofAdd z) = ⟨aj ^ S.index, haj_pow⟩ := by simp [z]
            exact congrArg Subtype.val h0
          have h2 := hom_sum_eq_w eS (wA.comp S.subtype) z
          change Multiplicative.toAdd (wA (eS.symm (Multiplicative.ofAdd z)).1) = _ at h2
          rw [h1] at h2; exact h2
        have hpow_w : Multiplicative.toAdd (wA (aj ^ S.index)) = (S.index : ℝ) • bA j := by
          rw [map_pow, toAdd_pow, Nat.cast_smul_eq_nsmul ℝ]
          simp [bA, aj, coe_basisOfLinearIndependentOfCardEqFinrank']
        have hmem_m : (S.index : ℝ) • bA j ∈ Submodule.span ℝ (range fun i : Fin k ↦
            Multiplicative.toAdd (wA (eS.symm (Multiplicative.ofAdd (Pi.single i 1))).1)) := by
          rw [← hpow_w, hdecomp]
          exact Submodule.sum_mem _ fun i _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
        have : bA j = (S.index : ℝ)⁻¹ • ((S.index : ℝ) • bA j) := by
          rw [smul_smul, inv_mul_cancel₀ hm_ne, one_smul]
        rw [this]; exact Submodule.smul_mem _ _ hmem_m
      exact linearIndependent_of_top_le_span_of_card_eq_finrank (le_of_eq hspan.symm) hcard
    have hli_F : LinearIndependent ℝ (fun i : Fin k ↦
        Multiplicative.toAdd (wA ⟨(eB'.symm (Multiplicative.ofAdd (Pi.single i 1))).1,
          (eB'.symm (Multiplicative.ofAdd (Pi.single i 1))).2.1⟩)) :=
      hli_sub (B.subgroupOf A) eB
    obtain ⟨yB1, L1, C1, hC1⟩ := hsub_par F hF_iso
      (fun u ↦ mem_commonMinSet_iff.2 fun b hb ↦ mem_commonMinSet_iff.1 (ΦA _).2 b hb.1)
      (fun i ↦ Multiplicative.toAdd (wA ⟨(eB'.symm (Multiplicative.ofAdd (Pi.single i 1))).1,
        (eB'.symm (Multiplicative.ofAdd (Pi.single i 1))).2.1⟩)) hli_F
      (fun z u ↦ by
        let b : B := eB'.symm (Multiplicative.ofAdd z)
        have h1 := hactA ⟨b.1, b.2.1⟩ ⟨yA0, hyA0⟩ u
        have h2 := hom_sum_eq_w eB' (wA.comp (Subgroup.inclusion (show B ≤ A from inf_le_left))) z
        change Multiplicative.toAdd (wA ⟨b.1, b.2.1⟩) =
          ∑ i, (z i : ℝ) • Multiplicative.toAdd
            (wA ⟨(eB'.symm (Multiplicative.ofAdd (Pi.single i 1))).1,
              (eB'.symm (Multiplicative.ofAdd (Pi.single i 1))).2.1⟩) at h2
        simpa [F, b] using h1.trans (by rw [h2]))
    -- Now for γ ∘ F: conjugate B by γ⁻¹ into A
    let Sγ : Subgroup A :=
      ((B.map (MulAut.conj γ⁻¹).toMonoidHom)).subgroupOf A
    have hSγ_fin : Sγ.FiniteIndex := by
      have hBAγ : (B.subgroupOf Aγ).FiniteIndex := (hcomm γ hγ).2
      let eConj : Aγ ≃* A :=
        { toFun := fun x ↦ ⟨γ⁻¹ * x.1 * γ, by
            obtain ⟨a, ha, hax⟩ := x.2
            rw [← hax]; simpa [MulAut.conj_apply, mul_assoc] using ha⟩
          invFun := fun a ↦ ⟨γ * a.1 * γ⁻¹, ⟨a.1, a.2, rfl⟩⟩
          left_inv := fun x ↦ Subtype.ext (by simp [mul_assoc])
          right_inv := fun a ↦ Subtype.ext (by simp [mul_assoc])
          map_mul' := fun x y ↦ Subtype.ext (by simp [mul_assoc]) }
      have hmap : (B.subgroupOf Aγ).map eConj.toMonoidHom = Sγ := by
        ext a; simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, Sγ, Aγ]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨x.1, hx, by simp [eConj, mul_assoc]; rfl⟩
        · rintro ⟨b, hb, hba⟩
          refine ⟨⟨b, hb.2⟩, hb, ?_⟩
          apply Subtype.ext
          change γ⁻¹ * b * γ = a.1
          simpa [MulAut.conj_apply] using hba
      exact Subgroup.finiteIndex_iff.2 (by
        rw [← hmap, Subgroup.index_map_of_bijective eConj.bijective]
        exact Subgroup.FiniteIndex.index_ne_zero)
    let eSγ : Sγ ≃* Multiplicative (Fin k → ℤ) :=
      ({ toFun := fun s ↦ ⟨γ * s.1.1 * γ⁻¹, by
           obtain ⟨b, hb, hbs⟩ := s.2
           have hbeq : γ * s.1.1 * γ⁻¹ = b := by
             have : γ⁻¹ * b * γ = s.1.1 := by simpa [MulAut.conj_apply] using hbs
             rw [← this]; simp [mul_assoc]
           rwa [hbeq]⟩
         invFun := fun b ↦ ⟨⟨γ⁻¹ * b.1 * γ, by
           obtain ⟨a, ha, hab⟩ := b.2.2
           have : γ⁻¹ * b.1 * γ = a := by
             have h1 : γ * a * γ⁻¹ = b.1 := hab
             rw [← h1]; simp [mul_assoc]
           rwa [this]⟩, ⟨b.1, b.2, rfl⟩⟩
         left_inv := fun s ↦ Subtype.ext (Subtype.ext (by simp [mul_assoc]))
         right_inv := fun b ↦ Subtype.ext (by simp [mul_assoc])
         map_mul' := fun s₁ s₂ ↦ Subtype.ext (by simp [mul_assoc]) } : Sγ ≃* B).trans eB'
    have hli_γF : LinearIndependent ℝ (fun i : Fin k ↦
        Multiplicative.toAdd (wA (eSγ.symm (Multiplicative.ofAdd (Pi.single i 1))).1)) :=
      hli_sub Sγ eSγ
    obtain ⟨yB2, L2, C2, hC2⟩ := hsub_par (γ ∘ F) (γ.isometry.comp hF_iso)
      (fun u ↦ mem_commonMinSet_iff.2 fun b hb ↦ by
        obtain ⟨a, ha, rfl⟩ := hb.2
        have hmin : F u ∈ minSet a := mem_commonMinSet_iff.1 (ΦA _).2 a ha
        change γ (F u) ∈ minSet (γ * a * γ⁻¹)
        rw [minSet_conj γ a]; exact ⟨F u, hmin, rfl⟩)
      (fun i ↦ Multiplicative.toAdd (wA (eSγ.symm (Multiplicative.ofAdd (Pi.single i 1))).1))
      hli_γF
      (fun z u ↦ by
        let b : B := eB'.symm (Multiplicative.ofAdd z)
        let s : Sγ := eSγ.symm (Multiplicative.ofAdd z)
        have hsb : b.1 * γ = γ * s.1.1 := by
          have hs_eq : s.1.1 = γ⁻¹ * b.1 * γ := rfl
          rw [hs_eq]; simp [mul_assoc]
        have h1 : b.1 (γ (F u)) = γ (s.1.1 (F u)) := by
          have := congrArg (fun f : X ≃ᵢ X ↦ f (F u)) hsb; simpa using this
        have h2 := hactA s.1 ⟨yA0, hyA0⟩ u
        have h3 := hom_sum_eq_w eSγ (wA.comp Sγ.subtype) z
        change Multiplicative.toAdd (wA s.1) =
          ∑ i, (z i : ℝ) • Multiplicative.toAdd
            (wA (eSγ.symm (Multiplicative.ofAdd (Pi.single i 1))).1) at h3
        rw [Function.comp_apply, Function.comp_apply, h1]
        congr 1; simpa [F, s] using h2.trans (by rw [h3]))
    refine ⟨hF_iso, γ.isometry.comp hF_iso, L1.trans L2.symm, C1 + dist yB1 yB2 + C2, fun u ↦ ?_⟩
    have h1 := hC1 u
    have h2 := hC2 (L2.symm (L1 u))
    rw [IsometryEquiv.apply_symm_apply] at h2
    have hmid : dist (ΦB (WithLp.toLp 2 (yB1, L1 u)) : X)
        (ΦB (WithLp.toLp 2 (yB2, L1 u)) : X) = dist yB1 yB2 := by
      rw [← Subtype.dist_eq, ΦB.dist_eq]
      have hsq : dist (WithLp.toLp 2 (yB1, L1 u)) (WithLp.toLp 2 (yB2, L1 u)) ^ 2 =
          dist yB1 yB2 ^ 2 := by
        rw [withLpProd_dist_sq_eq, dist_self, zero_pow two_ne_zero, add_zero]
      nlinarith [dist_nonneg (x := WithLp.toLp 2 (yB1, L1 u))
        (y := WithLp.toLp 2 (yB2, L1 u)), dist_nonneg (x := yB1) (y := yB2)]
    rw [Function.comp_apply, dist_comm (γ (F (L2.symm (L1 u))))] at h2
    have htri := dist_triangle4 (F u) (ΦB (WithLp.toLp 2 (yB1, L1 u)) : X)
      (ΦB (WithLp.toLp 2 (yB2, L1 u)) : X) (γ (F (L2.symm (L1 u))))
    simpa [IsometryEquiv.trans_apply] using htri.trans (by linarith)
  obtain ⟨Y, -, hY_ne, hY_closed, hY_conv, ΦP, y₀, hΦP0⟩ := parallelFlatSet_splitting hF_iso
  have hP_closed : IsClosed (parallelFlatSet F) := by
    have : CompleteSpace Y := hY_closed.isComplete.completeSpace_coe
    have : CompleteSpace (WithLp 2 (Y × EuclideanSpace ℝ (Fin k))) :=
      Metric.complete_of_cauchySeq_tendsto fun s hs ↦ by
        have hfst : CauchySeq (fun n ↦ (s n).fst) := Metric.cauchySeq_iff.2 fun ε hε ↦ by
          obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hs ε hε
          exact ⟨N, fun m hm n hn ↦ (WithLp.dist_fst_le (s m) (s n)).trans_lt (hN m hm n hn)⟩
        have hsnd : CauchySeq (fun n ↦ (s n).snd) := Metric.cauchySeq_iff.2 fun ε hε ↦ by
          obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hs ε hε
          exact ⟨N, fun m hm n hn ↦ (WithLp.dist_snd_le (s m) (s n)).trans_lt (hN m hm n hn)⟩
        obtain ⟨yf, hyf⟩ := cauchySeq_tendsto_of_complete hfst
        obtain ⟨ys, hys⟩ := cauchySeq_tendsto_of_complete hsnd
        refine ⟨WithLp.toLp 2 (yf, ys), Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
        obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hyf (ε / 2) (by positivity)
        obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hys (ε / 2) (by positivity)
        refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
        have hd1 := hN₁ n (le_trans (le_max_left _ _) hn)
        have hd2 := hN₂ n (le_trans (le_max_right _ _) hn)
        have hsq : dist (s n) (WithLp.toLp 2 (yf, ys)) ^ 2 =
            dist (s n).fst yf ^ 2 + dist (s n).snd ys ^ 2 := PaperLib.WithLp.prod_dist_sq_eq _ _
        nlinarith [dist_nonneg (x := s n) (y := WithLp.toLp 2 (yf, ys)),
          dist_nonneg (x := (s n).fst) (y := yf), dist_nonneg (x := (s n).snd) (y := ys)]
    have hiso : Isometry (fun p : WithLp 2 (Y × EuclideanSpace ℝ (Fin k)) ↦ (ΦP p : X)) :=
      Isometry.of_dist_eq fun p q ↦ (Subtype.dist_eq _ _).trans (ΦP.dist_eq p q)
    have hr : range (fun p ↦ (ΦP p : X)) = parallelFlatSet F := by
      ext x; exact ⟨fun ⟨p, hp⟩ ↦ hp ▸ (ΦP p).2, fun hx ↦ ⟨ΦP.symm ⟨x, hx⟩,
        congrArg Subtype.val (ΦP.apply_symm_apply ⟨x, hx⟩)⟩⟩
    rw [← hr]; exact hiso.isUniformInducing.isComplete_range.isClosed
  have hP_conv : IsGeodesicallyConvex (parallelFlatSet F) := by
    have : TauCeti.IsCATZeroSpace Y :=
      PaperLib.Metric.IsCATZeroSpace.subtype_of_isGeodesicallyConvex hY_conv
    have hiso : Isometry (fun p : WithLp 2 (Y × EuclideanSpace ℝ (Fin k)) ↦ (ΦP p : X)) :=
      Isometry.of_dist_eq fun p q ↦ (Subtype.dist_eq _ _).trans (ΦP.dist_eq p q)
    rw [isGeodesicallyConvex_iff]; intro σ x₁ x₂ hσ hx₁ hx₂ θ hθ
    set p₁ := ΦP.symm ⟨x₁, hx₁⟩; set p₂ := ΦP.symm ⟨x₂, hx₂⟩
    have hp₁ : (ΦP (WithLp.toLp 2 (p₁.fst, p₁.snd)) : X) = x₁ := by
      have : WithLp.toLp 2 (p₁.fst, p₁.snd) = p₁ := (WithLp.equiv 2 _).injective rfl
      rw [this]; exact congrArg Subtype.val (ΦP.apply_symm_apply _)
    have hp₂ : (ΦP (WithLp.toLp 2 (p₂.fst, p₂.snd)) : X) = x₂ := by
      have : WithLp.toLp 2 (p₂.fst, p₂.snd) = p₂ := (WithLp.equiv 2 _).injective rfl
      rw [this]; exact congrArg Subtype.val (ΦP.apply_symm_apply _)
    have hseg : TauCeti.IsGeodesicSegment
        (fun t ↦ (ΦP (WithLp.toLp 2 (TauCeti.catZeroGeodesic p₁.fst p₂.fst t,
          (1 - t) • p₁.snd + t • p₂.snd)) : X)) x₁ x₂ := by
      rw [← hp₁, ← hp₂]
      exact (isGeodesicSegment_withLpProd p₁.fst p₂.fst p₁.snd p₂.snd).comp_isometry hiso
    rw [hσ.eqOn hseg hθ]; exact (ΦP _).2
  have hP_inv : ∀ γ ∈ Γ, ∀ x ∈ parallelFlatSet F, γ x ∈ parallelFlatSet F := by
    rintro γ hγ _ ⟨F', hFF', u, rfl⟩
    exact ⟨γ ∘ F', (hF_par γ hγ).trans (hFF'.comp_isometryEquiv γ), u, rfl⟩
  have hP_univ : parallelFlatSet F = univ :=
    eq_univ_of_isCocompactAction_of_isGeodesicallyConvex hray hco
      ⟨F 0, F, ⟨hF_iso, hF_iso, IsometryEquiv.refl _, 0, fun u ↦ by
        change dist (F u) (F u) ≤ 0; rw [dist_self]⟩, 0, rfl⟩
      hP_closed hP_conv hP_inv
  let eU : parallelFlatSet F ≃ᵢ X :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, hP_univ.symm ▸ trivial⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }
  let Φ : WithLp 2 (Y × EuclideanSpace ℝ (Fin k)) ≃ᵢ X := ΦP.trans eU
  have : Nonempty Y := hY_ne.to_subtype
  have : TauCeti.IsCATZeroSpace Y :=
    PaperLib.Metric.IsCATZeroSpace.subtype_of_isGeodesicallyConvex hY_conv
  refine ⟨Y, hY_ne, hY_closed, hY_conv, Φ, fun γ hγ ↦ ?_⟩
  let ψ : WithLp 2 (Y × EuclideanSpace ℝ (Fin k)) ≃ᵢ WithLp 2 (Y × EuclideanSpace ℝ (Fin k)) :=
    (Φ.trans γ).trans Φ.symm
  have hbdd_of (g : X ≃ᵢ X) (hg : g ∈ Γ)
      (φ : WithLp 2 (Y × EuclideanSpace ℝ (Fin k)) ≃ᵢ WithLp 2 (Y × EuclideanSpace ℝ (Fin k)))
      (hφ : ∀ p, Φ (φ p) = g (Φ p)) (y : Y) :
      ∃ C : ℝ, ∀ u : EuclideanSpace ℝ (Fin k),
        dist (φ (WithLp.toLp 2 (y, u))).fst (φ (WithLp.toLp 2 (y, 0))).fst ≤ C := by
    obtain ⟨-, -, α, C₀, hC₀⟩ := hF_par g hg
    refine ⟨2 * dist y y₀ + 2 * C₀ + dist (φ (WithLp.toLp 2 (y, 0))).fst y₀ +
        dist (φ (WithLp.toLp 2 (y, 0))).fst y₀, fun u ↦ ?_⟩
    have hy_F (v : EuclideanSpace ℝ (Fin k)) :
        dist (Φ (WithLp.toLp 2 (y, v))) (F v) = dist y y₀ := by
      have h1 : F v = Φ (WithLp.toLp 2 (y₀, v)) := (hΦP0 v).symm
      rw [h1, Φ.dist_eq]
      have hsq : dist (WithLp.toLp 2 (y, v)) (WithLp.toLp 2 (y₀, v)) ^ 2 = dist y y₀ ^ 2 := by
        rw [withLpProd_dist_sq_eq, dist_self, zero_pow two_ne_zero, add_zero]
      nlinarith [dist_nonneg (x := WithLp.toLp 2 (y, v)) (y := WithLp.toLp 2 (y₀, v)),
        dist_nonneg (x := y) (y := y₀)]
    have hbd (v : EuclideanSpace ℝ (Fin k)) : dist (φ (WithLp.toLp 2 (y, v))).fst y₀ ≤
        dist y y₀ + C₀ := by
      have h1 : dist (φ (WithLp.toLp 2 (y, v))) (WithLp.toLp 2 (y₀, α.symm v)) =
          dist (g (Φ (WithLp.toLp 2 (y, v)))) (F (α.symm v)) := by
        rw [← Φ.dist_eq, hφ, ← hΦP0 (α.symm v)]; rfl
      have h2 : dist (g (Φ (WithLp.toLp 2 (y, v)))) (F (α.symm v)) ≤ dist y y₀ + C₀ := by
        have ht := dist_triangle (g (Φ (WithLp.toLp 2 (y, v)))) (g (F v)) (F (α.symm v))
        rw [g.dist_eq, hy_F v, dist_comm (g (F v))] at ht
        have h3 := hC₀ (α.symm v)
        simp only [Function.comp_apply, IsometryEquiv.apply_symm_apply] at h3
        linarith
      exact (WithLp.dist_fst_le _ _).trans (h1.trans_le h2)
    have ht := dist_triangle (φ (WithLp.toLp 2 (y, u))).fst y₀ (φ (WithLp.toLp 2 (y, 0))).fst
    rw [dist_comm y₀] at ht
    linarith [hbd u, hbd 0, dist_nonneg (x := (φ (WithLp.toLp 2 (y, 0))).fst) (y := y₀)]
  obtain ⟨γY, γE, hψ⟩ := isometryEquiv_withLpProd_split_of_fst_bdd ψ
    (hbdd_of γ hγ ψ fun p ↦ by simp [ψ])
    (hbdd_of γ⁻¹ (Γ.inv_mem hγ) ψ.symm fun p ↦ by simp [ψ]; rfl)
  refine ⟨γY, γE, fun y u ↦ ?_⟩
  have h1 := congrArg Φ (hψ y u)
  simpa [ψ] using h1

end Commensurator

end Metric

