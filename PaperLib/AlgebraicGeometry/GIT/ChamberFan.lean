module

public import PaperLib.AlgebraicGeometry.GIT.LinearizedSection
public import Mathlib.Geometry.Convex.Cone.DualFinite

import PaperLib.Algebra.AffineMonoid.Gordan
import TauCeti.Geometry.Convex.Cone.FiniteGeneration

/-!
# Unconditional Polyhedral Chamber Fans, Rational Ray Generation, and Stratified GIT Openness

Domain-agnostic Layer 3 theory of polyhedral chamber fans, rational/integral ray generation, and
unconditional constructible ray stratifications for formal differences of piecewise-linear torus
weights in Geometric Invariant Theory (GIT):

1. **Maximizer chambers and finite polyhedral covers**: `maximizerChamber` and
   `diffMaximizerChamber` as `PointedCone`s covering the cocharacter space on which
   `mumfordMaxWeight` and `diffSupportWeight` are cone-linear (`PointedCone.IsLinearOn`).
2. **Unconditional finite ray generation (Minkowski–Weyl and Gordan's lemma)**: halfspace duality
   (`PointedCone.DualFG`) and finite generation (`PointedCone.FG`) over any linearly ordered field
   and finite-dimensional space; Gordan finite generation (`AddMonoidHom.fg_nonnegSubmonoid`) of
   `intDiffMaximizerSubmonoid`; and simultaneous integral ray generation across all linearly ordered
   field extensions (`ℚ`, `ℝ`, …).
3. **Unconditional admissible polyhedral ray covers**: `diffChamberCones`, finite `Fin N`-indexed
   covers for `diffSupportWeight` and `mumfordMaxWeight`, and simultaneous integral ray covers valid
   for every linearly ordered field $K$ and scalar $l \in K$.
4. **Unconditional constructible ray stratifications and Zariski openness**: automatic
   `IsConstructibleRayStratification` for `pointwiseDiffWeight` on schemes carrying two finite
   basepoint-free global section families of invertible sheaves, yielding constructibility of
   torus-stable, torus-semistable, and $G$-weight stable loci and analytic-to-Zariski openness.
5. **Concrete witnesses on `Fin 2 → ℚ` and $\mathbb{P}^1_K$**: a four-chamber rational fan on
   `Fin 2 → ℚ` with explicit ray generators, distinct chambers, negative membership, unconditional
   constructibility on $\mathbb{P}^1_K$ for $\mathcal{O}_{\mathbb{P}^1_K}(1)$, and a non-basepoint-
   free sharpness witness.

## Main declarations

* `AlgebraicGeometry.maximizerChamber`, `AlgebraicGeometry.diffMaximizerChamber`,
  `AlgebraicGeometry.exists_mem_diffMaximizerChamber`,
  `AlgebraicGeometry.isLinearOn_diffMaximizerChamber_diffSupportWeight`
* `AlgebraicGeometry.dualFG_diffMaximizerChamber`, `AlgebraicGeometry.fg_diffMaximizerChamber`,
  `AlgebraicGeometry.intDiffMaximizerSubmonoid`, `AlgebraicGeometry.fg_intDiffMaximizerSubmonoid`,
  `AlgebraicGeometry.castIntVec`, `AlgebraicGeometry.castRatVec`,
  `AlgebraicGeometry.extendIntForm`, `AlgebraicGeometry.extendRatForm`,
  `AlgebraicGeometry.hull_eq_diffMaximizerChamber_of_closure_eq_intDiffMaximizerSubmonoid`,
  `AlgebraicGeometry.exists_int_rays_diffMaximizerChamber_of_intForms`,
  `AlgebraicGeometry.exists_int_rays_diffMaximizerChamber_of_ratForms`
* `AlgebraicGeometry.diffChamberCones`, `AlgebraicGeometry.isAdmissibleRayCover_diffChamberCones`,
  `AlgebraicGeometry.exists_isAdmissibleRayCover_diffSupportWeight`,
  `AlgebraicGeometry.exists_fin_isAdmissibleRayCover_diffSupportWeight`,
  `AlgebraicGeometry.exists_isAdmissibleRayCover_mumfordMaxWeight`,
  `AlgebraicGeometry.exists_int_isAdmissibleRayCover_diffSupportWeight`
* `AlgebraicGeometry.isConstructibleRayStratification_pointwiseDiffWeight`,
  `AlgebraicGeometry.isTopConstructible_torusStableLocus_pointwiseDiffWeight`,
  `AlgebraicGeometry.isTopConstructible_torusSemistableLocus_pointwiseDiffWeight`,
  `AlgebraicGeometry.isTopConstructible_pointwiseDiffWeight_groupStableLocus`,
  `AlgebraicGeometry.isOpen_zariski_pointwiseDiffWeight_groupStableLocus`
* `AlgebraicGeometry.twoDimCoordForms`, `AlgebraicGeometry.twoDimSignForms`,
  `AlgebraicGeometry.diffMaximizerChamber_twoDim_zero_one_eq_hull`,
  `AlgebraicGeometry.diffMaximizerChamber_twoDim_one_zero_eq_hull`,
  `AlgebraicGeometry.isAdmissibleRayCover_twoDim`,
  `AlgebraicGeometry.isTopConstructible_torusStableLocus_p1TwistingOne_diff`,
  `AlgebraicGeometry.not_isBasepointFreeFamily_p1TwistingOneSection_const_zero`
-/

@[expose] public section

open CategoryTheory TopologicalSpace TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-! ### Maximizer chambers and finite polyhedral covers -/

section MaximizerChambers
section SemiringOrder
variable {I I₁ I₂ V k : Type*} [Semiring k] [PartialOrder k] [IsOrderedRing k]
  [AddCommMonoid V] [Module k V]
/-- Single-family maximizer chamber $\{v \in V \mid \forall j \in J,\; a_j(v) \le a_{j_0}(v)\}$
as a `PointedCone k V`. -/
def maximizerChamber (a : I → V →ₗ[k] k) (J : Finset I) (j₀ : I) : PointedCone k V where
  carrier := {v : V | ∀ j ∈ J, a j v ≤ a j₀ v}
  zero_mem' _ _ := by simp
  add_mem' hu hv j hj := by rw [map_add, map_add]; exact add_le_add (hu j hj) (hv j hj)
  smul_mem' c _ hv j hj := by
    change a j (c.1 • _) ≤ a j₀ (c.1 • _)
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hv j hj) c.2

/-- Definitional unfolding of `AlgebraicGeometry.maximizerChamber`. -/
theorem maximizerChamber_def (a : I → V →ₗ[k] k) (J : Finset I) (j₀ : I) :
    (maximizerChamber a J j₀ : Set V) = {v : V | ∀ j ∈ J, a j v ≤ a j₀ v} := rfl

@[simp, grind =]
theorem mem_maximizerChamber_iff {a : I → V →ₗ[k] k} {J : Finset I} {j₀ : I} {v : V} :
    v ∈ maximizerChamber a J j₀ ↔ ∀ j ∈ J, a j v ≤ a j₀ v := Iff.rfl

/-- Joint maximizer chamber
$\{v \in V \mid (\forall j \in J_1,\; a_j(v) \le a_{j_0}(v)) \land
(\forall m \in J_2,\; b_m(v) \le b_{m_0}(v))\}$ as a `PointedCone k V`. -/
def diffMaximizerChamber (a : I₁ → V →ₗ[k] k) (b : I₂ → V →ₗ[k] k)
    (J₁ : Finset I₁) (J₂ : Finset I₂) (j₀ : I₁) (m₀ : I₂) : PointedCone k V :=
  maximizerChamber a J₁ j₀ ⊓ maximizerChamber b J₂ m₀

/-- Definitional unfolding of `AlgebraicGeometry.diffMaximizerChamber`. -/
theorem diffMaximizerChamber_def (a : I₁ → V →ₗ[k] k) (b : I₂ → V →ₗ[k] k)
    (J₁ : Finset I₁) (J₂ : Finset I₂) (j₀ : I₁) (m₀ : I₂) :
    diffMaximizerChamber a b J₁ J₂ j₀ m₀ =
      maximizerChamber a J₁ j₀ ⊓ maximizerChamber b J₂ m₀ := rfl

@[simp, grind =]
theorem mem_diffMaximizerChamber_iff {a : I₁ → V →ₗ[k] k} {b : I₂ → V →ₗ[k] k}
    {J₁ : Finset I₁} {J₂ : Finset I₂} {j₀ : I₁} {m₀ : I₂} {v : V} :
    v ∈ diffMaximizerChamber a b J₁ J₂ j₀ m₀ ↔
      (∀ j ∈ J₁, a j v ≤ a j₀ v) ∧ (∀ m ∈ J₂, b m v ≤ b m₀ v) := Iff.rfl
end SemiringOrder

section LinearCover
variable {I I₁ I₂ V k : Type*} [Semiring k] [LinearOrder k] [IsOrderedRing k]
  [AddCommMonoid V] [Module k V]
/-- Every vector $v \in V$ belongs to `maximizerChamber a J j₀` for some $j_0 \in J$. -/
theorem exists_mem_maximizerChamber (a : I → V →ₗ[k] k) {J : Finset I} (hJ : J.Nonempty) (v : V) :
    ∃ j₀ ∈ J, v ∈ maximizerChamber a J j₀ := by
  obtain ⟨j₀, hj₀, hmax⟩ := exists_mem_mumfordMaxWeight_eq (fun j w ↦ a j w) J hJ v
  exact ⟨j₀, hj₀, fun j hj ↦ hmax ▸ le_mumfordMaxWeight_of_mem (fun i w ↦ a i w) hJ v hj⟩

/-- The finite family of maximizer chambers for a nonempty support $J$ covers $V$. -/
theorem iUnion_maximizerChamber_eq_univ (a : I → V →ₗ[k] k) {J : Finset I} (hJ : J.Nonempty) :
    (⋃ j₀ ∈ J, (maximizerChamber a J j₀ : Set V)) = Set.univ := by
  ext v; simp only [Set.mem_iUnion, exists_prop, SetLike.mem_coe, Set.mem_univ, iff_true]
  exact exists_mem_maximizerChamber a hJ v

/-- `mumfordMaxWeight` is cone-linear on `maximizerChamber a J j₀` for every $j_0 \in J$. -/
theorem isLinearOn_maximizerChamber_mumfordMaxWeight (a : I → V →ₗ[k] k) {J : Finset I}
    (hJ : J.Nonempty) {j₀ : I} (hj₀ : j₀ ∈ J) :
    (maximizerChamber a J j₀).IsLinearOn (mumfordMaxWeight (fun j w ↦ a j w) J hJ) :=
  ⟨a j₀, fun _ hv ↦ mumfordMaxWeight_eq_of_maximizer (fun j w ↦ a j w) hJ hj₀ hv⟩

/-- Every $v \in V$ belongs to `diffMaximizerChamber a b J₁ J₂ p.1 p.2` for some
$p \in J_1 \times J_2$. -/
theorem exists_mem_diffMaximizerChamber (a : I₁ → V →ₗ[k] k) (b : I₂ → V →ₗ[k] k)
    {J₁ : Finset I₁} (hJ₁ : J₁.Nonempty) {J₂ : Finset I₂} (hJ₂ : J₂.Nonempty) (v : V) :
    ∃ p ∈ J₁ ×ˢ J₂, v ∈ diffMaximizerChamber a b J₁ J₂ p.1 p.2 := by
  obtain ⟨j₀, hj₀, hv₁⟩ := exists_mem_maximizerChamber a hJ₁ v
  obtain ⟨m₀, hm₀, hv₂⟩ := exists_mem_maximizerChamber b hJ₂ v
  exact ⟨(j₀, m₀), Finset.mem_product.mpr ⟨hj₀, hm₀⟩, ⟨hv₁, hv₂⟩⟩

/-- The finite family of joint maximizer chambers for nonempty supports $(J_1, J_2)$ covers $V$. -/
theorem iUnion_diffMaximizerChamber_eq_univ (a : I₁ → V →ₗ[k] k) (b : I₂ → V →ₗ[k] k)
    {J₁ : Finset I₁} (hJ₁ : J₁.Nonempty) {J₂ : Finset I₂} (hJ₂ : J₂.Nonempty) :
    (⋃ p ∈ J₁ ×ˢ J₂, (diffMaximizerChamber a b J₁ J₂ p.1 p.2 : Set V)) = Set.univ := by
  ext v; simp only [Set.mem_iUnion, exists_prop, SetLike.mem_coe, Set.mem_univ, iff_true]
  exact exists_mem_diffMaximizerChamber a b hJ₁ hJ₂ v
end LinearCover

section DiffLinearity
variable {I₁ I₂ R V k : Type*} [CommRing k] [LinearOrder k] [IsOrderedRing k]
  [AddCommGroup V] [Module k V]
/-- `diffSupportWeight` is cone-linear on `diffMaximizerChamber a b J₁ J₂ j₀ m₀` for every
$(j_0, m_0) \in J_1 \times J_2$ and $l \in k$. -/
theorem isLinearOn_diffMaximizerChamber_diffSupportWeight (a : I₁ → V →ₗ[k] k)
    (b : I₂ → V →ₗ[k] k) (l : k) {J₁ : Finset I₁} (hJ₁ : J₁.Nonempty) {J₂ : Finset I₂}
    (hJ₂ : J₂.Nonempty) {j₀ : I₁} (hj₀ : j₀ ∈ J₁) {m₀ : I₂} (hm₀ : m₀ ∈ J₂) :
    (diffMaximizerChamber a b J₁ J₂ j₀ m₀).IsLinearOn
      (diffSupportWeight a b l J₁ hJ₁ J₂ hJ₂) :=
  ⟨diffLinearForm a b l (j₀, m₀), fun _ hv ↦
    diffSupportWeight_eq_diffLinearForm_of_maximizer a b l hJ₁ hJ₂ hj₀ hv.1 hm₀ hv.2⟩

/-- Any finite-ray hull contained in `diffMaximizerChamber a b J₁ J₂ j₀ m₀` inherits
cone-linearity for `diffSupportWeight`. -/
theorem isLinearOn_hull_diffSupportWeight_of_le_diffMaximizerChamber (a : I₁ → V →ₗ[k] k)
    (b : I₂ → V →ₗ[k] k) (l : k) {J₁ : Finset I₁} (hJ₁ : J₁.Nonempty) {J₂ : Finset I₂}
    (hJ₂ : J₂.Nonempty) {j₀ : I₁} (hj₀ : j₀ ∈ J₁) {m₀ : I₂} (hm₀ : m₀ ∈ J₂)
    {ray : R → V} {σ : Finset R}
    (hle : PointedCone.hull k (ray '' (σ : Set R)) ≤ diffMaximizerChamber a b J₁ J₂ j₀ m₀) :
    (PointedCone.hull k (ray '' (σ : Set R))).IsLinearOn
      (diffSupportWeight a b l J₁ hJ₁ J₂ hJ₂) :=
  isLinearOn_hull_diffSupportWeight_of_maximizer a b l hJ₁ hJ₂ hj₀
    (fun r hr ↦ (hle (PointedCone.subset_hull ⟨r, hr, rfl⟩)).1) hm₀
    (fun r hr ↦ (hle (PointedCone.subset_hull ⟨r, hr, rfl⟩)).2)
end DiffLinearity
end MaximizerChambers

/-! ### Minkowski–Weyl finite generation, Gordan integral rays, and field extension -/

section FiniteGenerationAndGordan
section DualFG
variable {I I₁ I₂ V K : Type*} [CommRing K] [LinearOrder K] [IsOrderedRing K]
  [AddCommGroup V] [Module K V]
/-- Halfspace-duality presentation of `maximizerChamber a J j₀`. -/
theorem maximizerChamber_eq_dual [DecidableEq (Module.Dual K V)] (a : I → V →ₗ[K] K)
    (J : Finset I) (j₀ : I) :
    maximizerChamber a J j₀ =
      PointedCone.dual (LinearMap.id : Module.Dual K V →ₗ[K] Module.Dual K V)
        ((J.image fun j ↦ a j₀ - a j : Finset (Module.Dual K V)) : Set (Module.Dual K V)) := by
  ext v
  simp only [mem_maximizerChamber_iff, PointedCone.mem_dual, Finset.mem_coe, Finset.mem_image,
    LinearMap.id_apply, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    LinearMap.sub_apply, sub_nonneg]

/-- Every single-family maximizer chamber is cut out by finitely many linear halfspaces. -/
theorem dualFG_maximizerChamber (a : I → V →ₗ[K] K) (J : Finset I) (j₀ : I) :
    (maximizerChamber a J j₀).DualFG (LinearMap.id : Module.Dual K V →ₗ[K] Module.Dual K V) := by
  classical
  exact ⟨J.image fun j ↦ a j₀ - a j, (maximizerChamber_eq_dual a J j₀).symm⟩

/-- Halfspace-duality presentation of `diffMaximizerChamber a b J₁ J₂ j₀ m₀`. -/
theorem diffMaximizerChamber_eq_dual [DecidableEq (Module.Dual K V)] (a : I₁ → V →ₗ[K] K)
    (b : I₂ → V →ₗ[K] K) (J₁ : Finset I₁) (J₂ : Finset I₂) (j₀ : I₁) (m₀ : I₂) :
    diffMaximizerChamber a b J₁ J₂ j₀ m₀ =
      PointedCone.dual (LinearMap.id : Module.Dual K V →ₗ[K] Module.Dual K V)
        ((((J₁.image fun j ↦ a j₀ - a j) ∪ (J₂.image fun m ↦ b m₀ - b m)) :
          Finset (Module.Dual K V)) : Set (Module.Dual K V)) := by
  ext v
  simp only [mem_diffMaximizerChamber_iff, PointedCone.mem_dual, Finset.coe_union, Set.mem_union,
    Finset.mem_coe, Finset.mem_image, LinearMap.id_apply]
  refine ⟨fun ⟨h₁, h₂⟩ _ hf ↦ hf.elim (fun ⟨j, hj, h⟩ ↦ h ▸ sub_nonneg.mpr (h₁ j hj))
      (fun ⟨m, hm, h⟩ ↦ h ▸ sub_nonneg.mpr (h₂ m hm)),
    fun h ↦ ⟨fun j hj ↦ sub_nonneg.mp (h (Or.inl ⟨j, hj, rfl⟩)),
      fun m hm ↦ sub_nonneg.mp (h (Or.inr ⟨m, hm, rfl⟩))⟩⟩

/-- Every joint maximizer chamber is cut out by finitely many linear halfspaces. -/
theorem dualFG_diffMaximizerChamber (a : I₁ → V →ₗ[K] K) (b : I₂ → V →ₗ[K] K)
    (J₁ : Finset I₁) (J₂ : Finset I₂) (j₀ : I₁) (m₀ : I₂) :
    (diffMaximizerChamber a b J₁ J₂ j₀ m₀).DualFG
      (LinearMap.id : Module.Dual K V →ₗ[K] Module.Dual K V) := by
  classical
  exact ⟨(J₁.image fun j ↦ a j₀ - a j) ∪ (J₂.image fun m ↦ b m₀ - b m),
    (diffMaximizerChamber_eq_dual a b J₁ J₂ j₀ m₀).symm⟩
end DualFG

section MinkowskiWeylFG
variable {I I₁ I₂ V K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V] [Module.Finite K V]
/-- Unconditional finite generation of `maximizerChamber` via Minkowski–Weyl duality. -/
theorem fg_maximizerChamber (a : I → V →ₗ[K] K) (J : Finset I) (j₀ : I) :
    (maximizerChamber a J j₀).FG := (dualFG_maximizerChamber a J j₀).fg

/-- Unconditional finite generation of `diffMaximizerChamber` via Minkowski–Weyl duality. -/
theorem fg_diffMaximizerChamber (a : I₁ → V →ₗ[K] K) (b : I₂ → V →ₗ[K] K)
    (J₁ : Finset I₁) (J₂ : Finset I₂) (j₀ : I₁) (m₀ : I₂) :
    (diffMaximizerChamber a b J₁ J₂ j₀ m₀).FG := (dualFG_diffMaximizerChamber a b J₁ J₂ j₀ m₀).fg

private lemma hull_erase_zero_eq {k W : Type*} [Semiring k] [PartialOrder k] [IsOrderedRing k]
    [AddCommMonoid W] [Module k W] [DecidableEq W] (S : Finset W) :
    PointedCone.hull k ((S.erase 0 : Finset W) : Set W) = PointedCone.hull k (S : Set W) := by
  refine le_antisymm (Submodule.span_mono (Finset.coe_subset.mpr (Finset.erase_subset 0 S)))
    (Submodule.span_le.mpr fun x hx ↦ ?_)
  by_cases hx0 : x = 0
  · subst hx0; exact Submodule.zero_mem _
  · exact PointedCone.subset_hull (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hx0, hx⟩))

/-- Every joint maximizer chamber in a finite-dimensional space over a linearly ordered field is
generated as a pointed cone by a finite set of **nonzero** ray vectors. -/
theorem exists_finset_nonzero_hull_eq_diffMaximizerChamber (a : I₁ → V →ₗ[K] K)
    (b : I₂ → V →ₗ[K] K) (J₁ : Finset I₁) (J₂ : Finset I₂) (j₀ : I₁) (m₀ : I₂) :
    ∃ S : Finset V, (∀ v ∈ S, v ≠ 0) ∧
      PointedCone.hull K (S : Set V) = diffMaximizerChamber a b J₁ J₂ j₀ m₀ := by
  classical
  obtain ⟨S, hS⟩ := fg_diffMaximizerChamber a b J₁ J₂ j₀ m₀
  exact ⟨S.erase 0, fun _ hv ↦ (Finset.mem_erase.mp hv).1, (hull_erase_zero_eq S).trans hS⟩
end MinkowskiWeylFG

section ScalarExtensionAndGordan
/-- Coordinatewise cast of an integral cocharacter vector `n : Fin r → ℤ` into `Fin r → K`. -/
def castIntVec (K : Type*) [Ring K] {r : ℕ} (n : Fin r → ℤ) : Fin r → K := fun k ↦ (n k : K)

/-- Definitional unfolding of `AlgebraicGeometry.castIntVec`. -/
theorem castIntVec_def (K : Type*) [Ring K] {r : ℕ} (n : Fin r → ℤ) :
    castIntVec K n = fun k ↦ (n k : K) := rfl

@[simp, grind =]
theorem castIntVec_apply (K : Type*) [Ring K] {r : ℕ} (n : Fin r → ℤ) (k : Fin r) :
    castIntVec K n k = (n k : K) := rfl

private lemma castIntVec_eq_zero_iff {K : Type*} [Ring K] [CharZero K] {r : ℕ} {n : Fin r → ℤ} :
    castIntVec K n = 0 ↔ n = 0 :=
  ⟨fun h ↦ funext fun k ↦ Int.cast_eq_zero.mp (congrFun h k),
   fun h ↦ funext fun k ↦ by simp [h]⟩

/-- Coordinatewise cast of a rational cocharacter vector `q : Fin r → ℚ` into `Fin r → K`. -/
def castRatVec (K : Type*) [DivisionRing K] {r : ℕ} (q : Fin r → ℚ) : Fin r → K :=
  fun k ↦ (q k : K)

/-- Definitional unfolding of `AlgebraicGeometry.castRatVec`. -/
theorem castRatVec_def (K : Type*) [DivisionRing K] {r : ℕ} (q : Fin r → ℚ) :
    castRatVec K q = fun k ↦ (q k : K) := rfl

@[simp, grind =]
theorem castRatVec_apply (K : Type*) [DivisionRing K] {r : ℕ} (q : Fin r → ℚ) (k : Fin r) :
    castRatVec K q k = (q k : K) := rfl

@[simp] private lemma castRatVec_rat {r : ℕ} (q : Fin r → ℚ) : castRatVec ℚ q = q := by
  ext k; simp

private lemma castRatVec_castIntVec (K : Type*) [DivisionRing K] {r : ℕ}
    (n : Fin r → ℤ) : castRatVec K (castIntVec ℚ n) = castIntVec K n := by ext k; simp

/-- Linear extension of an integral form `f : (Fin r → ℤ) →+ ℤ` to `(Fin r → K) →ₗ[K] K`. -/
def extendIntForm (K : Type*) [CommRing K] {r : ℕ} (f : (Fin r → ℤ) →+ ℤ) :
    (Fin r → K) →ₗ[K] K := ∑ k : Fin r, (f (Pi.single k (1 : ℤ)) : K) • LinearMap.proj k

/-- Definitional unfolding of `AlgebraicGeometry.extendIntForm`. -/
theorem extendIntForm_def (K : Type*) [CommRing K] {r : ℕ} (f : (Fin r → ℤ) →+ ℤ) :
    extendIntForm K f = ∑ k : Fin r, (f (Pi.single k (1 : ℤ)) : K) • LinearMap.proj k := rfl

@[simp, grind =]
theorem extendIntForm_apply (K : Type*) [CommRing K] {r : ℕ} (f : (Fin r → ℤ) →+ ℤ)
    (v : Fin r → K) :
    extendIntForm K f v = ∑ k : Fin r, (f (Pi.single k (1 : ℤ)) : K) * v k := by
  simp [extendIntForm]

/-- `extendIntForm K f` agrees with `(f n : K)` on integral cocharacter vectors `castIntVec K n`.
-/
theorem extendIntForm_castIntVec (K : Type*) [CommRing K] {r : ℕ} (f : (Fin r → ℤ) →+ ℤ)
    (n : Fin r → ℤ) : extendIntForm K f (castIntVec K n) = (f n : K) := by
  have hdecomp : n = ∑ k : Fin r, n k • Pi.single k (1 : ℤ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hdecomp, map_sum, Int.cast_sum]
  rw [extendIntForm_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_zsmul, zsmul_eq_mul, Int.cast_mul, Int.cast_id, castIntVec_apply, mul_comm]

/-- Linear extension of a rational linear form `f : (Fin r → ℚ) →ₗ[ℚ] ℚ` to
`(Fin r → K) →ₗ[K] K`. -/
def extendRatForm (K : Type*) [Field K] {r : ℕ} (f : (Fin r → ℚ) →ₗ[ℚ] ℚ) :
    (Fin r → K) →ₗ[K] K := ∑ k : Fin r, (f (Pi.single k (1 : ℚ)) : K) • LinearMap.proj k

/-- Definitional unfolding of `AlgebraicGeometry.extendRatForm`. -/
theorem extendRatForm_def (K : Type*) [Field K] {r : ℕ} (f : (Fin r → ℚ) →ₗ[ℚ] ℚ) :
    extendRatForm K f = ∑ k : Fin r, (f (Pi.single k (1 : ℚ)) : K) • LinearMap.proj k := rfl

@[simp, grind =]
theorem extendRatForm_apply (K : Type*) [Field K] {r : ℕ} (f : (Fin r → ℚ) →ₗ[ℚ] ℚ)
    (v : Fin r → K) :
    extendRatForm K f v = ∑ k : Fin r, (f (Pi.single k (1 : ℚ)) : K) * v k := by
  simp [extendRatForm]

/-- `extendRatForm K f` agrees with `(f q : K)` on rational vectors `castRatVec K q`. -/
theorem extendRatForm_castRatVec (K : Type*) [Field K] [CharZero K] {r : ℕ}
    (f : (Fin r → ℚ) →ₗ[ℚ] ℚ) (q : Fin r → ℚ) :
    extendRatForm K f (castRatVec K q) = (f q : K) := by
  have hdecomp : q = ∑ k : Fin r, q k • Pi.single k (1 : ℚ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hdecomp, map_sum, Rat.cast_sum]
  rw [extendRatForm_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, smul_eq_mul, Rat.cast_mul, castRatVec_apply, mul_comm]

@[simp] theorem extendRatForm_rat {r : ℕ} (f : (Fin r → ℚ) →ₗ[ℚ] ℚ) : extendRatForm ℚ f = f :=
  LinearMap.ext fun v ↦ by simpa using extendRatForm_castRatVec ℚ f v

@[simp] theorem extendRatForm_extendIntForm (K : Type*) [Field K] {r : ℕ}
    (f : (Fin r → ℤ) →+ ℤ) : extendRatForm K (extendIntForm ℚ f) = extendIntForm K f := by
  refine LinearMap.ext fun v ↦ ?_
  simp only [extendRatForm_apply, extendIntForm_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsingle : (∑ j : Fin r,
      (f (Pi.single j (1 : ℤ)) : ℚ) * (Pi.single k (1 : ℚ) : Fin r → ℚ) j) =
      (f (Pi.single k (1 : ℤ)) : ℚ) := by
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [Pi.single_eq_of_ne hjk])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simp
  rw [hsingle, Rat.cast_intCast]

private lemma extendRatForm_sub (K : Type*) [Field K] [CharZero K] {r : ℕ}
    (f g : (Fin r → ℚ) →ₗ[ℚ] ℚ) :
    extendRatForm K (f - g) = extendRatForm K f - extendRatForm K g :=
  LinearMap.ext fun v ↦ by simp [extendRatForm_apply, sub_mul, Finset.sum_sub_distrib]

/-- Integral lattice-point submonoid of the joint maximizer chamber on an abelian group $N$. -/
def intDiffMaximizerSubmonoid {I₁ I₂ N : Type*} [AddCommGroup N]
    (a : I₁ → (N →+ ℤ)) (b : I₂ → (N →+ ℤ))
    (J₁ : Finset I₁) (J₂ : Finset I₂) (j₀ : I₁) (m₀ : I₂) : AddSubmonoid N where
  carrier := {n : N | (∀ j ∈ J₁, a j n ≤ a j₀ n) ∧ (∀ m ∈ J₂, b m n ≤ b m₀ n)}
  zero_mem' := ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  add_mem' hx hy :=
    ⟨fun j hj ↦ by rw [map_add, map_add]; exact add_le_add (hx.1 j hj) (hy.1 j hj),
     fun m hm ↦ by rw [map_add, map_add]; exact add_le_add (hx.2 m hm) (hy.2 m hm)⟩

/-- Definitional unfolding of `AlgebraicGeometry.intDiffMaximizerSubmonoid`. -/
theorem intDiffMaximizerSubmonoid_def {I₁ I₂ N : Type*} [AddCommGroup N]
    (a : I₁ → (N →+ ℤ)) (b : I₂ → (N →+ ℤ))
    (J₁ : Finset I₁) (J₂ : Finset I₂) (j₀ : I₁) (m₀ : I₂) :
    (intDiffMaximizerSubmonoid a b J₁ J₂ j₀ m₀ : Set N) =
      {n : N | (∀ j ∈ J₁, a j n ≤ a j₀ n) ∧ (∀ m ∈ J₂, b m n ≤ b m₀ n)} := rfl

@[simp, grind =]
theorem mem_intDiffMaximizerSubmonoid_iff {I₁ I₂ N : Type*} [AddCommGroup N]
    {a : I₁ → (N →+ ℤ)} {b : I₂ → (N →+ ℤ)}
    {J₁ : Finset I₁} {J₂ : Finset I₂} {j₀ : I₁} {m₀ : I₂} {n : N} :
    n ∈ intDiffMaximizerSubmonoid a b J₁ J₂ j₀ m₀ ↔
      (∀ j ∈ J₁, a j n ≤ a j₀ n) ∧ (∀ m ∈ J₂, b m n ≤ b m₀ n) := Iff.rfl

/-- **Gordan's lemma for integral maximizer chambers**: on any finitely generated abelian group $N$,
`intDiffMaximizerSubmonoid a b J₁ J₂ j₀ m₀` is finitely generated. -/
theorem fg_intDiffMaximizerSubmonoid {I₁ I₂ N : Type*} [AddCommGroup N] [AddGroup.FG N]
    (a : I₁ → (N →+ ℤ)) (b : I₂ → (N →+ ℤ))
    (J₁ : Finset I₁) (J₂ : Finset I₂) (j₀ : I₁) (m₀ : I₂) :
    (intDiffMaximizerSubmonoid a b J₁ J₂ j₀ m₀).FG := by
  let Φ : {j // j ∈ J₁} ⊕ {m // m ∈ J₂} → (N →+ ℤ)
    | Sum.inl j => a j₀ - a j.1
    | Sum.inr m => b m₀ - b m.1
  have heq : intDiffMaximizerSubmonoid a b J₁ J₂ j₀ m₀ = AddMonoidHom.nonnegSubmonoid Φ := by
    ext n; simp only [mem_intDiffMaximizerSubmonoid_iff, AddMonoidHom.mem_nonnegSubmonoid_iff]
    exact ⟨fun ⟨h₁, h₂⟩ s ↦ Sum.casesOn s (fun j ↦ sub_nonneg.mpr (h₁ j.1 j.2))
        (fun m ↦ sub_nonneg.mpr (h₂ m.1 m.2)),
      fun h ↦ ⟨fun j hj ↦ sub_nonneg.mp (h (Sum.inl ⟨j, hj⟩)),
        fun m hm ↦ sub_nonneg.mp (h (Sum.inr ⟨m, hm⟩))⟩⟩
  rw [heq]; exact AddMonoidHom.fg_nonnegSubmonoid Φ

private lemma castRatVec_boundaryCombination {K : Type*} [Field K] [CharZero K] {r : ℕ}
    (f : (Fin r → ℚ) →ₗ[ℚ] ℚ) (u v : Fin r → ℚ) :
    castRatVec K (f.boundaryCombination u v) =
      (extendRatForm K f).boundaryCombination (castRatVec K u) (castRatVec K v) := by
  ext k
  simp only [castRatVec_apply, LinearMap.boundaryCombination_def, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, extendRatForm_castRatVec]
  push_cast; rfl

private lemma image_halfspaceGenerators_castRatVec {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {r : ℕ} [DecidableEq (Fin r → K)]
    (s : Finset (Fin r → ℚ)) (f : (Fin r → ℚ) →ₗ[ℚ] ℚ) :
    (s.halfspaceGenerators f).image (castRatVec K) =
      (s.image (castRatVec K)).halfspaceGenerators (extendRatForm K f) := by
  ext x; simp only [Finset.mem_image, Finset.mem_halfspaceGenerators_iff]
  constructor
  · rintro ⟨y, ⟨hys, hfy⟩ | ⟨u, hu, v, hv, hfu, hfv, rfl⟩, rfl⟩
    · exact Or.inl ⟨⟨y, hys, rfl⟩, by rw [extendRatForm_castRatVec]; exact Rat.cast_nonneg.mpr hfy⟩
    · exact Or.inr ⟨castRatVec K u, ⟨u, hu, rfl⟩, castRatVec K v, ⟨v, hv, rfl⟩,
        by rw [extendRatForm_castRatVec]; exact Rat.cast_pos.mpr hfu,
        by rw [extendRatForm_castRatVec]; exact Rat.cast_lt_zero.mpr hfv,
        (castRatVec_boundaryCombination f u v).symm⟩
  · rintro (⟨⟨y, hys, rfl⟩, hfy⟩ | ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, hfu, hfv, rfl⟩)
    · rw [extendRatForm_castRatVec, Rat.cast_nonneg] at hfy; exact ⟨y, Or.inl ⟨hys, hfy⟩, rfl⟩
    · rw [extendRatForm_castRatVec, Rat.cast_pos] at hfu
      rw [extendRatForm_castRatVec, Rat.cast_lt_zero] at hfv
      exact ⟨f.boundaryCombination u v, Or.inr ⟨u, hu, v, hv, hfu, hfv, rfl⟩,
        castRatVec_boundaryCombination f u v⟩

private noncomputable def stdSignedBasis (r : ℕ) : Finset (Fin r → ℚ) := by
  classical
  exact (Finset.univ.image fun k : Fin r ↦ Pi.single k (1 : ℚ)) ∪
    (Finset.univ.image fun k : Fin r ↦ Pi.single k (-1 : ℚ))

private lemma hull_stdSignedBasis_eq_top {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (r : ℕ) :
    PointedCone.hull K (castRatVec K '' (stdSignedBasis r : Set (Fin r → ℚ))) = ⊤ := by
  classical
  refine le_antisymm le_top fun v _ ↦ ?_
  rw [show v = ∑ k : Fin r, v k • Pi.single k (1 : K) by
    ext j; simp [Finset.sum_apply, Pi.single_apply]]
  refine Submodule.sum_mem _ fun k _ ↦ (le_total 0 (v k)).elim
    (fun hnn ↦ PointedCone.smul_mem _ hnn (PointedCone.subset_hull ⟨Pi.single k (1 : ℚ),
      Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))),
      by ext j; by_cases hjk : j = k <;> simp [hjk]⟩))
    (fun hnp ↦ by
      rw [show v k • Pi.single k (1 : K) = (-v k) • Pi.single k (-1 : K) by
        ext j; by_cases hjk : j = k <;> simp [hjk]]
      exact PointedCone.smul_mem _ (neg_nonneg.mpr hnp) (PointedCone.subset_hull
        ⟨Pi.single k (-1 : ℚ), Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ k))),
        by ext j; by_cases hjk : j = k <;> simp [hjk]⟩))

private lemma hull_foldl_halfspaceGenerators {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {r : ℕ} (l : List ((Fin r → ℚ) →ₗ[ℚ] ℚ)) (s : Finset (Fin r → ℚ)) :
    PointedCone.hull K (castRatVec K '' ((l.foldl Finset.halfspaceGenerators s :
        Finset (Fin r → ℚ)) : Set (Fin r → ℚ))) =
      PointedCone.hull K (castRatVec K '' (s : Set (Fin r → ℚ))) ⊓
        PointedCone.dual (LinearMap.id : Module.Dual K (Fin r → K) →ₗ[K] Module.Dual K (Fin r → K))
          (extendRatForm K '' {f | f ∈ l}) := by
  classical
  induction l generalizing s with
  | nil => simp
  | cons f t ih =>
    rw [List.foldl_cons, ih]
    have himg : castRatVec K '' ((s.halfspaceGenerators f : Finset (Fin r → ℚ)) : Set (Fin r → ℚ)) =
        (((s.image (castRatVec K)).halfspaceGenerators (extendRatForm K f) : Finset (Fin r → K)) :
          Set (Fin r → K)) := by rw [← Finset.coe_image, image_halfspaceGenerators_castRatVec]
    have hset : ({g | g ∈ f :: t} : Set ((Fin r → ℚ) →ₗ[ℚ] ℚ)) = insert f {g | g ∈ t} := by
      ext g; simp
    rw [himg, Finset.hull_halfspaceGenerators, Finset.coe_image, hset, Set.image_insert_eq,
      PointedCone.dual_insert, inf_assoc]

private lemma hull_foldl_stdSignedBasis_eq_dual {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {r : ℕ} (F : Finset ((Fin r → ℚ) →ₗ[ℚ] ℚ)) :
    PointedCone.hull K (castRatVec K ''
      ((F.toList.foldl Finset.halfspaceGenerators (stdSignedBasis r) :
        Finset (Fin r → ℚ)) : Set (Fin r → ℚ))) =
      PointedCone.dual (LinearMap.id : Module.Dual K (Fin r → K) →ₗ[K] Module.Dual K (Fin r → K))
        (extendRatForm K '' (F : Set ((Fin r → ℚ) →ₗ[ℚ] ℚ))) := by
  rw [hull_foldl_halfspaceGenerators, hull_stdSignedBasis_eq_top, top_inf_eq,
    show {f | f ∈ F.toList} = (F : Set ((Fin r → ℚ) →ₗ[ℚ] ℚ)) by ext f; simp]

private lemma hull_castRatVec_eq_dual_of_hull_rat_eq_dual {r : ℕ}
    {F : Finset ((Fin r → ℚ) →ₗ[ℚ] ℚ)} {T : Finset (Fin r → ℚ)}
    (hT : PointedCone.hull ℚ (T : Set (Fin r → ℚ)) =
      PointedCone.dual (LinearMap.id : Module.Dual ℚ (Fin r → ℚ) →ₗ[ℚ] Module.Dual ℚ (Fin r → ℚ))
        (F : Set ((Fin r → ℚ) →ₗ[ℚ] ℚ)))
    (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    PointedCone.hull K (castRatVec K '' (T : Set (Fin r → ℚ))) =
      PointedCone.dual (LinearMap.id : Module.Dual K (Fin r → K) →ₗ[K] Module.Dual K (Fin r → K))
        (extendRatForm K '' (F : Set ((Fin r → ℚ) →ₗ[ℚ] ℚ))) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr fun _ ⟨q, hq, hEq⟩ _ ⟨f, hf, hfEq⟩ ↦ ?_
    subst hEq; subst hfEq; change 0 ≤ extendRatForm K f (castRatVec K q)
    rw [extendRatForm_castRatVec]; exact Rat.cast_nonneg.mpr ((hT ▸ PointedCone.subset_hull hq) hf)
  · rw [← hull_foldl_stdSignedBasis_eq_dual (K := K) F]
    refine Submodule.span_le.mpr fun _ ⟨q, hq, hEq⟩ ↦ ?_; subst hEq
    have hq_rat : q ∈ PointedCone.hull ℚ (T : Set (Fin r → ℚ)) := by
      have hq' := PointedCone.subset_hull (R := ℚ) (s := castRatVec ℚ '' _) ⟨q, hq, rfl⟩
      rw [hull_foldl_stdSignedBasis_eq_dual (K := ℚ) F] at hq'
      exact hT.symm ▸ fun f hf ↦ by simpa using hq' ⟨f, hf, rfl⟩
    obtain ⟨c, hc, hsum⟩ :=
      (PointedCone.mem_hull_image_finset_iff (id : (Fin r → ℚ) → (Fin r → ℚ)) T q).mp
        (by simpa using hq_rat)
    refine (PointedCone.mem_hull_image_finset_iff (castRatVec K) T (castRatVec K q)).mpr
      ⟨fun t ↦ (c t : K), fun t ht ↦ Rat.cast_nonneg.mpr (hc t ht), ?_⟩
    ext k; have hk : (∑ t ∈ T, c t • t) k = q k := congrFun hsum k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, castRatVec_apply] at hk ⊢
    rw [← hk, Rat.cast_sum]; exact Finset.sum_congr rfl fun t _ ↦ by rw [Rat.cast_mul]

private def clearRatDenom {r : ℕ} (q : Fin r → ℚ) : Fin r → ℤ :=
  fun k ↦ (q k).num * ∏ j ∈ Finset.univ.erase k, ((q j).den : ℤ)

private lemma castIntVec_clearRatDenom {K : Type*} [Field K] [CharZero K] {r : ℕ}
    (q : Fin r → ℚ) :
    castIntVec K (clearRatDenom q) = ((∏ j : Fin r, (q j).den : ℕ) : K) • castRatVec K q := by
  ext k
  have hprod : (∏ j : Fin r, ((q j).den : ℚ)) =
      ((q k).den : ℚ) * ∏ j ∈ Finset.univ.erase k, ((q j).den : ℚ) :=
    (Finset.mul_prod_erase Finset.univ (fun j ↦ ((q j).den : ℚ)) (Finset.mem_univ k)).symm
  have hrat : (clearRatDenom q k : ℚ) = (∏ j : Fin r, ((q j).den : ℚ)) * q k := by
    simp only [clearRatDenom, Int.cast_mul, Int.cast_prod, Int.cast_natCast, hprod]
    rw [mul_right_comm, mul_comm ((q k).den : ℚ) (q k), Rat.mul_den_eq_num]
  simpa [castIntVec, castRatVec, Nat.cast_prod] using congrArg (Rat.cast : ℚ → K) hrat

private lemma hull_clearRatDenom_eq {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {r : ℕ} [DecidableEq (Fin r → ℤ)] (T : Finset (Fin r → ℚ)) :
    PointedCone.hull K (castIntVec K '' ((T.image clearRatDenom : Finset (Fin r → ℤ)) :
      Set (Fin r → ℤ))) = PointedCone.hull K (castRatVec K '' (T : Set (Fin r → ℚ))) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr fun _ ⟨n, hn, hEq⟩ ↦ ?_; subst hEq
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hn)
    rw [castIntVec_clearRatDenom]
    exact PointedCone.smul_mem _ (Nat.cast_nonneg _) (PointedCone.subset_hull ⟨q, hq, rfl⟩)
  · refine Submodule.span_le.mpr fun _ ⟨q, hq, hEq⟩ ↦ ?_; subst hEq
    let D : ℕ := ∏ j : Fin r, (q j).den
    have hD_pos : (0 : K) < (D : K) := Nat.cast_pos.mpr (Finset.prod_pos fun j _ ↦ (q j).den_pos)
    have hmem : (D : K) • castRatVec K q ∈ PointedCone.hull K
        (castIntVec K '' ((T.image clearRatDenom : Finset (Fin r → ℤ)) : Set (Fin r → ℤ))) := by
      rw [← castIntVec_clearRatDenom (K := K) q]
      exact PointedCone.subset_hull
        ⟨clearRatDenom q, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hq), rfl⟩
    rw [← inv_smul_smul₀ hD_pos.ne' (castRatVec K q)]
    exact PointedCone.smul_mem _ (inv_nonneg.mpr hD_pos.le) hmem

private lemma hull_castIntVec_erase_zero {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {r : ℕ} [DecidableEq (Fin r → ℤ)] (S : Finset (Fin r → ℤ)) :
    PointedCone.hull K (castIntVec K '' ((S.erase 0 : Finset (Fin r → ℤ)) : Set (Fin r → ℤ))) =
      PointedCone.hull K (castIntVec K '' (S : Set (Fin r → ℤ))) := by
  classical
  have himg : castIntVec K '' ((S.erase 0 : Finset (Fin r → ℤ)) : Set (Fin r → ℤ)) =
      (((S.image (castIntVec K)).erase 0 : Finset (Fin r → K)) : Set (Fin r → K)) := by
    ext v; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_erase, Finset.mem_image]
    exact ⟨fun ⟨s, ⟨hs0, hsS⟩, hv⟩ ↦ ⟨hv ▸ mt castIntVec_eq_zero_iff.mp hs0, s, hsS, hv⟩,
      fun ⟨hv0, s, hsS, hv⟩ ↦ ⟨s, ⟨mt castIntVec_eq_zero_iff.mpr (hv ▸ hv0), hsS⟩, hv⟩⟩
  rw [himg, hull_erase_zero_eq, Finset.coe_image]

private lemma image_extendRatForm_diffDual {I₁ I₂ : Type*} {r : ℕ}
    (K : Type*) [Field K] [CharZero K]
    [DecidableEq ((Fin r → ℚ) →ₗ[ℚ] ℚ)] [DecidableEq (Module.Dual K (Fin r → K))]
    (a : I₁ → (Fin r → ℚ) →ₗ[ℚ] ℚ) (b : I₂ → (Fin r → ℚ) →ₗ[ℚ] ℚ)
    (J₁ : Finset I₁) (J₂ : Finset I₂) (j₀ : I₁) (m₀ : I₂) :
    extendRatForm K ''
      (((J₁.image fun j ↦ a j₀ - a j) ∪ (J₂.image fun m ↦ b m₀ - b m) :
        Finset ((Fin r → ℚ) →ₗ[ℚ] ℚ)) : Set ((Fin r → ℚ) →ₗ[ℚ] ℚ)) =
    (((J₁.image fun j ↦ extendRatForm K (a j₀) - extendRatForm K (a j)) ∪
      (J₂.image fun m ↦ extendRatForm K (b m₀) - extendRatForm K (b m)) :
        Finset (Module.Dual K (Fin r → K))) : Set (Module.Dual K (Fin r → K))) := by
  ext f; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_union, Finset.mem_image]
  exact ⟨fun ⟨_, h, hf⟩ ↦ hf ▸ h.elim
      (fun ⟨j, hj, h'⟩ ↦ Or.inl ⟨j, hj, h' ▸ (extendRatForm_sub K _ _).symm⟩)
      (fun ⟨m, hm, h'⟩ ↦ Or.inr ⟨m, hm, h' ▸ (extendRatForm_sub K _ _).symm⟩),
    fun h ↦ h.elim
      (fun ⟨j, hj, h'⟩ ↦ ⟨a j₀ - a j, Or.inl ⟨j, hj, rfl⟩, h' ▸ extendRatForm_sub K _ _⟩)
      (fun ⟨m, hm, h'⟩ ↦ ⟨b m₀ - b m, Or.inr ⟨m, hm, rfl⟩, h' ▸ extendRatForm_sub K _ _⟩)⟩

/-- **Gordan integral ray generation across all ordered field extensions**: if a finite set
$S \subseteq \mathbb{Z}^r$ generates `intDiffMaximizerSubmonoid a b J₁ J₂ j₀ m₀`, then $S$
generates `diffMaximizerChamber` over every linearly ordered field $K$ ($\mathbb{Q}$, $\mathbb{R}$,
…). -/
theorem hull_eq_diffMaximizerChamber_of_closure_eq_intDiffMaximizerSubmonoid {I₁ I₂ : Type*}
    {r : ℕ} (a : I₁ → ((Fin r → ℤ) →+ ℤ)) (b : I₂ → ((Fin r → ℤ) →+ ℤ))
    (J₁ : Finset I₁) (J₂ : Finset I₂) (j₀ : I₁) (m₀ : I₂) {S : Finset (Fin r → ℤ)}
    (hS : AddSubmonoid.closure (S : Set (Fin r → ℤ)) =
      intDiffMaximizerSubmonoid a b J₁ J₂ j₀ m₀)
    (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    PointedCone.hull K (castIntVec K '' (S : Set (Fin r → ℤ))) =
      diffMaximizerChamber (fun i ↦ extendIntForm K (a i)) (fun j ↦ extendIntForm K (b j))
        J₁ J₂ j₀ m₀ := by
  classical
  have hrat : PointedCone.hull ℚ (castIntVec ℚ '' (S : Set (Fin r → ℤ))) =
      diffMaximizerChamber (fun i ↦ extendIntForm ℚ (a i)) (fun j ↦ extendIntForm ℚ (b j))
        J₁ J₂ j₀ m₀ := by
    apply le_antisymm
    · refine Submodule.span_le.mpr fun _ ⟨s, hs, hEq⟩ ↦ ?_; subst hEq
      have hs' := hS ▸ AddSubmonoid.subset_closure hs
      exact ⟨fun j hj ↦ by simpa only [extendIntForm_castIntVec, Int.cast_le] using hs'.1 j hj,
        fun m hm ↦ by simpa only [extendIntForm_castIntVec, Int.cast_le] using hs'.2 m hm⟩
    · intro q hq
      let D : ℕ := ∏ k : Fin r, (q k).den
      have hD_pos : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr (Finset.prod_pos fun k _ ↦ (q k).den_pos)
      have hn_eq : castIntVec ℚ (clearRatDenom q) = (D : ℚ) • q := by
        simpa [D] using castIntVec_clearRatDenom (K := ℚ) q
      have hn_mem : clearRatDenom q ∈ intDiffMaximizerSubmonoid a b J₁ J₂ j₀ m₀ := by
        have hDq := hn_eq ▸ PointedCone.smul_mem _ hD_pos.le hq
        exact ⟨fun j hj ↦ by simpa only [extendIntForm_castIntVec, Int.cast_le] using hDq.1 j hj,
          fun m hm ↦ by simpa only [extendIntForm_castIntVec, Int.cast_le] using hDq.2 m hm⟩
      let castHom : (Fin r → ℤ) →+ (Fin r → ℚ) :=
        { toFun := castIntVec ℚ, map_zero' := by ext k; simp, map_add' := fun _ _ ↦ by ext k; simp }
      have hle : AddSubmonoid.closure (S : Set (Fin r → ℤ)) ≤
          (PointedCone.hull ℚ (castIntVec ℚ '' (S : Set (Fin r → ℤ)))).toAddSubmonoid.comap
            castHom := AddSubmonoid.closure_le.mpr fun s hs ↦ PointedCone.subset_hull ⟨s, hs, rfl⟩
      rw [← inv_smul_smul₀ hD_pos.ne' q]
      exact PointedCone.smul_mem _ (inv_nonneg.mpr hD_pos.le) (hn_eq ▸ hle (hS.symm ▸ hn_mem))
  let F : Finset ((Fin r → ℚ) →ₗ[ℚ] ℚ) :=
    (J₁.image fun j ↦ extendIntForm ℚ (a j₀) - extendIntForm ℚ (a j)) ∪
      (J₂.image fun m ↦ extendIntForm ℚ (b m₀) - extendIntForm ℚ (b m))
  have hF_rat : PointedCone.hull ℚ ((S.image (castIntVec ℚ) : Finset (Fin r → ℚ)) :
      Set (Fin r → ℚ)) =
      PointedCone.dual (LinearMap.id : Module.Dual ℚ (Fin r → ℚ) →ₗ[ℚ] Module.Dual ℚ (Fin r → ℚ))
        (F : Set ((Fin r → ℚ) →ₗ[ℚ] ℚ)) := by
    rw [Finset.coe_image, hrat, diffMaximizerChamber_eq_dual]
  have hbase := hull_castRatVec_eq_dual_of_hull_rat_eq_dual hF_rat K
  have hLHS : castRatVec K '' ((S.image (castIntVec ℚ) : Finset (Fin r → ℚ)) : Set (Fin r → ℚ)) =
      castIntVec K '' (S : Set (Fin r → ℤ)) := by
    ext v; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image]
    exact ⟨fun ⟨_, ⟨s, hs, rfl⟩, hv⟩ ↦ ⟨s, hs, by rwa [castRatVec_castIntVec] at hv⟩,
      fun ⟨s, hs, hv⟩ ↦ ⟨castIntVec ℚ s, ⟨s, hs, rfl⟩, by rwa [castRatVec_castIntVec]⟩⟩
  rw [hLHS] at hbase; rw [hbase, diffMaximizerChamber_eq_dual]; congr 1
  simpa [F] using image_extendRatForm_diffDual K
    (fun i ↦ extendIntForm ℚ (a i)) (fun j ↦ extendIntForm ℚ (b j)) J₁ J₂ j₀ m₀

/-- **Unconditional Gordan integral ray generation for integral linear forms**: every joint
maximizer chamber of integral forms on $\mathbb{Z}^r$ is generated simultaneously over every
linearly ordered field $K$ ($\mathbb{Q}$, $\mathbb{R}$, …) by finitely many nonzero integral rays.
-/
theorem exists_int_rays_diffMaximizerChamber_of_intForms {I₁ I₂ : Type*} {r : ℕ}
    (a : I₁ → ((Fin r → ℤ) →+ ℤ)) (b : I₂ → ((Fin r → ℤ) →+ ℤ))
    (J₁ : Finset I₁) (J₂ : Finset I₂) (j₀ : I₁) (m₀ : I₂) :
    ∃ S : Finset (Fin r → ℤ), (∀ s ∈ S, s ≠ 0) ∧
      ∀ (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
        PointedCone.hull K (castIntVec K '' (S : Set (Fin r → ℤ))) =
          diffMaximizerChamber (fun i ↦ extendIntForm K (a i)) (fun j ↦ extendIntForm K (b j))
            J₁ J₂ j₀ m₀ := by
  classical
  obtain ⟨S, hS⟩ :=
    AddSubmonoid.isAddFG_iff.mp (fg_intDiffMaximizerSubmonoid a b J₁ J₂ j₀ m₀)
  refine ⟨S.erase 0, fun _ hs ↦ (Finset.mem_erase.mp hs).1, fun K _ _ _ ↦ ?_⟩
  rw [hull_castIntVec_erase_zero]
  exact hull_eq_diffMaximizerChamber_of_closure_eq_intDiffMaximizerSubmonoid a b J₁ J₂ j₀ m₀ hS K

/-- **Unconditional integral ray generation for rational linear forms**: every joint maximizer
chamber of rational forms on $\mathbb{Q}^r$ is generated simultaneously over every linearly
ordered field $K$ ($\mathbb{Q}$, $\mathbb{R}$, …) by finitely many nonzero integral rays. -/
theorem exists_int_rays_diffMaximizerChamber_of_ratForms {I₁ I₂ : Type*} {r : ℕ}
    (a : I₁ → (Fin r → ℚ) →ₗ[ℚ] ℚ) (b : I₂ → (Fin r → ℚ) →ₗ[ℚ] ℚ)
    (J₁ : Finset I₁) (J₂ : Finset I₂) (j₀ : I₁) (m₀ : I₂) :
    ∃ S : Finset (Fin r → ℤ), (∀ s ∈ S, s ≠ 0) ∧
      ∀ (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
        PointedCone.hull K (castIntVec K '' (S : Set (Fin r → ℤ))) =
          diffMaximizerChamber (fun i ↦ extendRatForm K (a i)) (fun j ↦ extendRatForm K (b j))
            J₁ J₂ j₀ m₀ := by
  classical
  let F : Finset ((Fin r → ℚ) →ₗ[ℚ] ℚ) :=
    (J₁.image fun j ↦ a j₀ - a j) ∪ (J₂.image fun m ↦ b m₀ - b m)
  let T : Finset (Fin r → ℚ) := F.toList.foldl Finset.halfspaceGenerators (stdSignedBasis r)
  refine ⟨(T.image clearRatDenom).erase 0, fun _ hs ↦ (Finset.mem_erase.mp hs).1, fun K _ _ _ ↦ ?_⟩
  rw [hull_castIntVec_erase_zero, hull_clearRatDenom_eq, hull_foldl_stdSignedBasis_eq_dual F,
    diffMaximizerChamber_eq_dual]
  congr 1; exact image_extendRatForm_diffDual K a b J₁ J₂ j₀ m₀
end ScalarExtensionAndGordan
end FiniteGenerationAndGordan

/-! ### Unconditional admissible polyhedral ray covers -/

section AdmissibleRayCovers
private lemma exists_fin_reindex_cones {R : Type*} (C : Finset (Finset R)) :
    ∃ (N : ℕ) (ray : Fin N → R) (lift : Finset R → Finset (Fin N)),
      (∀ σ ∈ C, ∀ i ∈ lift σ, ray i ∈ σ) ∧
      ∀ {W : Type*} (f : R → W) (σ : Finset R), σ ∈ C →
        (fun i ↦ f (ray i)) '' (lift σ : Set (Fin N)) = f '' (σ : Set R) := by
  classical
  let Rset : Finset R := activeRaySet C
  let e : Fin Rset.card ≃ Rset := Rset.equivFin.symm
  let ray : Fin Rset.card → R := fun i ↦ (e i).1
  let lift : Finset R → Finset (Fin Rset.card) := fun σ ↦ Finset.univ.filter fun i ↦ ray i ∈ σ
  refine ⟨Rset.card, ray, lift, fun _ _ _ hi ↦ (Finset.mem_filter.mp hi).2, fun f σ hσ ↦ ?_⟩
  ext w; simp only [Set.mem_image, Finset.mem_coe, lift, Finset.mem_filter, Finset.mem_univ,
    true_and]
  exact ⟨fun ⟨i, hi, heq⟩ ↦ ⟨ray i, hi, heq⟩,
    fun ⟨r, hr, heq⟩ ↦ ⟨e.symm ⟨r, mem_activeRaySet_iff.mpr ⟨σ, hσ, hr⟩⟩,
      by simp [ray, hr], by simp [ray, heq]⟩⟩

section GeneralField
variable {I I₁ I₂ V K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V] [Module.Finite K V]
/-- Existence of a finite nonzero-ray chamber cover of $V \setminus \{0\}$ whose cones are the
joint maximizer chambers `diffMaximizerChamber a b J₁ J₂ p.1 p.2` ($p \in J_1 \times J_2$). -/
theorem exists_diffChamberRayCover (a : I₁ → V →ₗ[K] K) (b : I₂ → V →ₗ[K] K)
    (J₁ : Finset I₁) (hJ₁ : J₁.Nonempty) (J₂ : Finset I₂) (hJ₂ : J₂.Nonempty) :
    ∃ cones : Finset (Finset V),
      (∀ v : V, v ≠ 0 → ∃ σ ∈ cones, v ∈ PointedCone.hull K (id '' (σ : Set V))) ∧
      (∀ σ ∈ cones, ∀ r ∈ σ, r ≠ 0) ∧
      (∀ σ ∈ cones, ∃ p ∈ J₁ ×ˢ J₂,
        PointedCone.hull K (id '' (σ : Set V)) = diffMaximizerChamber a b J₁ J₂ p.1 p.2) := by
  classical
  choose S hSne hShull using
    fun p : I₁ × I₂ ↦ exists_finset_nonzero_hull_eq_diffMaximizerChamber a b J₁ J₂ p.1 p.2
  refine ⟨(J₁ ×ˢ J₂).image S, ?_, ?_, ?_⟩
  · intro v _; obtain ⟨p, hp, hvp⟩ := exists_mem_diffMaximizerChamber a b hJ₁ hJ₂ v
    exact ⟨S p, Finset.mem_image_of_mem S hp, by simpa only [Set.image_id, hShull p] using hvp⟩
  · intro σ hσ r hr; obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hσ; exact hSne p r hr
  · intro σ hσ; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hσ
    exact ⟨p, hp, by simpa only [Set.image_id] using hShull p⟩

/-- Canonical finite collection of nonzero-ray generating sets for the joint maximizer chamber fan
of $(a, b)$ on $(J_1, J_2)$ in a finite-dimensional space $V$ over a linearly ordered field $K$. -/
noncomputable def diffChamberCones (a : I₁ → V →ₗ[K] K) (b : I₂ → V →ₗ[K] K)
    (J₁ : Finset I₁) (J₂ : Finset I₂) : Finset (Finset V) := by
  classical
  exact if h : J₁.Nonempty ∧ J₂.Nonempty then
    Classical.choose (exists_diffChamberRayCover a b J₁ h.1 J₂ h.2)
  else ∅

/-- Definitional unfolding of `AlgebraicGeometry.diffChamberCones` on nonempty supports. -/
theorem diffChamberCones_def (a : I₁ → V →ₗ[K] K) (b : I₂ → V →ₗ[K] K)
    {J₁ : Finset I₁} (hJ₁ : J₁.Nonempty) {J₂ : Finset I₂} (hJ₂ : J₂.Nonempty) :
    diffChamberCones a b J₁ J₂ =
      Classical.choose (exists_diffChamberRayCover a b J₁ hJ₁ J₂ hJ₂) := by
  classical
  simp [diffChamberCones, hJ₁, hJ₂]

/-- On nonempty supports $(J_1, J_2)$, `diffChamberCones a b J₁ J₂` forms an admissible polyhedral
ray cover of $V \setminus \{0\}$ for `diffSupportWeight a b l J₁ hJ₁ J₂ hJ₂` for every $l \in K$.
-/
theorem isAdmissibleRayCover_diffChamberCones (a : I₁ → V →ₗ[K] K) (b : I₂ → V →ₗ[K] K) (l : K)
    {J₁ : Finset I₁} (hJ₁ : J₁.Nonempty) {J₂ : Finset I₂} (hJ₂ : J₂.Nonempty) :
    IsAdmissibleRayCover K id (diffChamberCones a b J₁ J₂) {v : V | v ≠ 0}
      (diffSupportWeight a b l J₁ hJ₁ J₂ hJ₂) := by
  rw [diffChamberCones_def a b hJ₁ hJ₂]
  obtain ⟨hcov, hne, hch⟩ :=
    Classical.choose_spec (exists_diffChamberRayCover a b J₁ hJ₁ J₂ hJ₂)
  refine ⟨by simp, hcov, hne, fun σ hσ ↦ ?_⟩
  obtain ⟨p, hp, heq⟩ := hch σ hσ; obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
  rw [heq]; exact isLinearOn_diffMaximizerChamber_diffSupportWeight a b l hJ₁ hJ₂ hp₁ hp₂

/-- Unconditional existence of an admissible polyhedral ray cover for `diffSupportWeight`. -/
theorem exists_isAdmissibleRayCover_diffSupportWeight (a : I₁ → V →ₗ[K] K) (b : I₂ → V →ₗ[K] K)
    (l : K) (J₁ : Finset I₁) (hJ₁ : J₁.Nonempty) (J₂ : Finset I₂) (hJ₂ : J₂.Nonempty) :
    ∃ cones : Finset (Finset V),
      IsAdmissibleRayCover K id cones {v : V | v ≠ 0}
        (diffSupportWeight a b l J₁ hJ₁ J₂ hJ₂) :=
  ⟨diffChamberCones a b J₁ J₂, isAdmissibleRayCover_diffChamberCones a b l hJ₁ hJ₂⟩

/-- Unconditional existence of a finitely indexed (`Fin N`) admissible polyhedral ray cover for
`diffSupportWeight`. -/
theorem exists_fin_isAdmissibleRayCover_diffSupportWeight (a : I₁ → V →ₗ[K] K)
    (b : I₂ → V →ₗ[K] K) (l : K) (J₁ : Finset I₁) (hJ₁ : J₁.Nonempty)
    (J₂ : Finset I₂) (hJ₂ : J₂.Nonempty) :
    ∃ (N : ℕ) (ray : Fin N → V) (cones : Finset (Finset (Fin N))),
      IsAdmissibleRayCover K ray cones {v : V | v ≠ 0}
        (diffSupportWeight a b l J₁ hJ₁ J₂ hJ₂) := by
  classical
  let C := diffChamberCones a b J₁ J₂
  have hC := isAdmissibleRayCover_diffChamberCones a b l hJ₁ hJ₂
  obtain ⟨N, ray, lift, hmem, himg⟩ := exists_fin_reindex_cones C
  refine ⟨N, ray, C.image lift, by simp, ?_, ?_, ?_⟩
  · intro v hv; obtain ⟨σ, hσ, hvσ⟩ := hC.2.1 v hv
    exact ⟨lift σ, Finset.mem_image_of_mem lift hσ, (himg id σ hσ).symm ▸ hvσ⟩
  · intro τ hτ i hi; obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hτ
    exact hC.2.2.1 σ hσ (ray i) (hmem σ hσ i hi)
  · intro τ hτ; obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hτ
    have hEq : ray '' (lift σ : Set (Fin N)) = id '' (σ : Set V) := himg id σ hσ
    rw [hEq]; exact hC.2.2.2 σ hσ

/-- Unconditional existence of an admissible polyhedral ray cover for `mumfordMaxWeight`. -/
theorem exists_isAdmissibleRayCover_mumfordMaxWeight (a : I → V →ₗ[K] K) (J : Finset I)
    (hJ : J.Nonempty) :
    ∃ cones : Finset (Finset V),
      IsAdmissibleRayCover K id cones {v : V | v ≠ 0}
        (mumfordMaxWeight (fun j v ↦ a j v) J hJ) := by
  have heq : diffSupportWeight a a (0 : K) J hJ J hJ =
      mumfordMaxWeight (fun j v ↦ a j v) J hJ := by ext v; simp [diffSupportWeight_def]
  rw [← heq]; exact exists_isAdmissibleRayCover_diffSupportWeight a a 0 J hJ J hJ
end GeneralField

/-- **Simultaneous integral admissible ray cover across all linearly ordered field extensions**:
for rational linear forms $(a, b)$ on $\mathbb{Q}^r$ and nonempty supports $(J_1, J_2)$, a single
finite set of nonzero integral rays and cones forms an `IsAdmissibleRayCover K` simultaneously
over every linearly ordered field $K$ ($\mathbb{Q}$, $\mathbb{R}$, …) and scalar $l \in K$. -/
theorem exists_int_isAdmissibleRayCover_diffSupportWeight {I₁ I₂ : Type*} {r : ℕ}
    (a : I₁ → (Fin r → ℚ) →ₗ[ℚ] ℚ) (b : I₂ → (Fin r → ℚ) →ₗ[ℚ] ℚ)
    (J₁ : Finset I₁) (hJ₁ : J₁.Nonempty) (J₂ : Finset I₂) (hJ₂ : J₂.Nonempty) :
    ∃ (N : ℕ) (ray : Fin N → (Fin r → ℤ)) (cones : Finset (Finset (Fin N))),
      ∀ (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (l : K),
        IsAdmissibleRayCover K (fun i ↦ castIntVec K (ray i)) cones {v : Fin r → K | v ≠ 0}
          (diffSupportWeight (fun i ↦ extendRatForm K (a i)) (fun j ↦ extendRatForm K (b j))
            l J₁ hJ₁ J₂ hJ₂) := by
  classical
  choose S hSne hShull using
    fun p : I₁ × I₂ ↦ exists_int_rays_diffMaximizerChamber_of_ratForms a b J₁ J₂ p.1 p.2
  let C : Finset (Finset (Fin r → ℤ)) := (J₁ ×ˢ J₂).image S
  obtain ⟨N, ray, lift, hmem, himg⟩ := exists_fin_reindex_cones C
  refine ⟨N, ray, C.image lift, fun K _ _ _ l ↦ ⟨by simp, ?_, ?_, ?_⟩⟩
  · intro v _
    obtain ⟨p, hp, hvp⟩ := exists_mem_diffMaximizerChamber
      (fun i ↦ extendRatForm K (a i)) (fun j ↦ extendRatForm K (b j)) hJ₁ hJ₂ v
    have hSp : S p ∈ C := Finset.mem_image_of_mem S hp
    refine ⟨lift (S p), Finset.mem_image_of_mem lift hSp, ?_⟩
    rw [himg _ _ hSp, hShull p K]; exact hvp
  · intro τ hτ i hi
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hτ; have hσC := hσ
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hσ
    exact mt castIntVec_eq_zero_iff.mp (hSne p (ray i) (hmem _ hσC i hi))
  · intro τ hτ; obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hτ; have hσC := hσ
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hσ; obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
    rw [himg _ _ hσC, hShull p K]
    exact isLinearOn_diffMaximizerChamber_diffSupportWeight
      (fun i ↦ extendRatForm K (a i)) (fun j ↦ extendRatForm K (b j)) l hJ₁ hJ₂ hp₁ hp₂
end AdmissibleRayCovers

/-! ### Unconditional constructible ray stratifications and Zariski openness on schemes -/

section UnconditionalSchemeStratification

private lemma diffSupportWeight_zero {I₁ I₂ V K : Type*} [CommRing K] [LinearOrder K]
    [AddCommGroup V] [Module K V] (a : I₁ → V →ₗ[K] K) (b : I₂ → V →ₗ[K] K) (l : K)
    (J₁ : Finset I₁) (hJ₁ : J₁.Nonempty) (J₂ : Finset I₂) (hJ₂ : J₂.Nonempty) :
    diffSupportWeight a b l J₁ hJ₁ J₂ hJ₂ 0 = 0 := by
  have h1 : mumfordMaxWeight (fun j w ↦ a j w) J₁ hJ₁ 0 = 0 :=
    (mumfordMaxWeight_eq_of_maximizer (fun j w ↦ a j w) hJ₁ hJ₁.choose_spec
      (fun _ _ ↦ by simp)).trans (map_zero (a hJ₁.choose))
  have h2 : mumfordMaxWeight (fun m w ↦ b m w) J₂ hJ₂ 0 = 0 :=
    (mumfordMaxWeight_eq_of_maximizer (fun m w ↦ b m w) hJ₂ hJ₂.choose_spec
      (fun _ _ ↦ by simp)).trans (map_zero (b hJ₂.choose))
  rw [diffSupportWeight_def, h1, h2, mul_zero, sub_zero]

variable {X : Scheme.{u}} {I₁ I₂ V K : Type*} [Fintype I₁] [Fintype I₂]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V] [Module.Finite K V]
  {L₁ : X.Modules} [SheafOfModules.isInvertible X L₁] {σ₁ : I₁ → Γ(L₁, ⊤)}
  {L₂ : X.Modules} [SheafOfModules.isInvertible X L₂] {σ₂ : I₂ → Γ(L₂, ⊤)}

/-- **Unconditional constructible ray stratification** for `pointwiseDiffWeight` on any
topologically constructible subset `baseLocus` of a scheme $X$ carrying two finite basepoint-free
global section families of invertible sheaves. -/
theorem isConstructibleRayStratification_pointwiseDiffWeight
    (hbp₁ : IsBasepointFreeFamily L₁ σ₁) (hbp₂ : IsBasepointFreeFamily L₂ σ₂)
    (a : I₁ → V →ₗ[K] K) (b : I₂ → V →ₗ[K] K) (l : K)
    {baseLocus : Set X} (hbase : Topology.IsTopConstructible baseLocus) :
    IsConstructibleRayStratification baseLocus
      (fun α : Finset I₁ × Finset I₂ ↦ baseLocus ∩ jointSupportStratum L₁ σ₁ L₂ σ₂ α.1 α.2)
      (fun α : Finset I₁ × Finset I₂ ↦ activeRaySet (diffChamberCones a b α.1 α.2))
      (fun (α : Finset I₁ × Finset I₂) (v : V) ↦
        if h : α.1.Nonempty ∧ α.2.Nonempty then diffSupportWeight a b l α.1 h.1 α.2 h.2 v else 0)
      (fun _ ↦ id)
      (fun x ↦ diffChamberCones a b (sectionActiveSupport L₁ σ₁ x) (sectionActiveSupport L₂ σ₂ x))
      (fun _ ↦ {v : V | v ≠ 0})
      (pointwiseDiffWeight hbp₁ hbp₂ a b l) := by
  refine ⟨fun α ↦ hbase.inter (isTopConstructible_jointSupportStratum L₁ σ₁ L₂ σ₂ α.1 α.2), ?_,
    fun α x ⟨_, hx₁, hx₂⟩ ↦ ?_⟩
  · ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, mem_jointSupportStratum_iff, Prod.exists]
    exact ⟨fun ⟨_, _, hx, _, _⟩ ↦ hx,
      fun hx ↦ ⟨sectionActiveSupport L₁ σ₁ x, sectionActiveSupport L₂ σ₂ x, hx, rfl, rfl⟩⟩
  · have h₁ : α.1.Nonempty := hx₁ ▸ hbp₁.sectionActiveSupport_nonempty x
    have h₂ : α.2.Nonempty := hx₂ ▸ hbp₂.sectionActiveSupport_nonempty x
    refine ⟨isAdmissibleRayCover_diffChamberCones a b l
        (hbp₁.sectionActiveSupport_nonempty x) (hbp₂.sectionActiveSupport_nonempty x),
      by dsimp only; rw [hx₁, hx₂], fun v _ ↦ ?_⟩
    dsimp only; rw [dite_eq_left ⟨h₁, h₂⟩, pointwiseDiffWeight_apply]; congr 1

/-- Unconditional topological constructibility of the torus-stable locus of `pointwiseDiffWeight`.
-/
theorem isTopConstructible_torusStableLocus_pointwiseDiffWeight
    (hbp₁ : IsBasepointFreeFamily L₁ σ₁) (hbp₂ : IsBasepointFreeFamily L₂ σ₂)
    (a : I₁ → V →ₗ[K] K) (b : I₂ → V →ₗ[K] K) (l : K)
    {baseLocus : Set X} (hbase : Topology.IsTopConstructible baseLocus) :
    Topology.IsTopConstructible
      {x ∈ baseLocus | ∀ v : V, v ≠ 0 → 0 < pointwiseDiffWeight hbp₁ hbp₂ a b l x v} :=
  (isConstructibleRayStratification_pointwiseDiffWeight hbp₁ hbp₂ a b l
    hbase).isTopConstructible_torusStableLocus

/-- On a Noetherian scheme $X$, the torus-stable locus of `pointwiseDiffWeight` is constructible.
-/
theorem isConstructible_torusStableLocus_pointwiseDiffWeight [IsNoetherian X]
    (hbp₁ : IsBasepointFreeFamily L₁ σ₁) (hbp₂ : IsBasepointFreeFamily L₂ σ₂)
    (a : I₁ → V →ₗ[K] K) (b : I₂ → V →ₗ[K] K) (l : K)
    {baseLocus : Set X} (hbase : Topology.IsTopConstructible baseLocus) :
    Topology.IsConstructible
      {x ∈ baseLocus | ∀ v : V, v ≠ 0 → 0 < pointwiseDiffWeight hbp₁ hbp₂ a b l x v} :=
  Topology.isTopConstructible_iff_isConstructible.mp
    (isTopConstructible_torusStableLocus_pointwiseDiffWeight hbp₁ hbp₂ a b l hbase)

/-- Unconditional topological constructibility of the torus-semistable locus of
`pointwiseDiffWeight`. -/
theorem isTopConstructible_torusSemistableLocus_pointwiseDiffWeight
    (hbp₁ : IsBasepointFreeFamily L₁ σ₁) (hbp₂ : IsBasepointFreeFamily L₂ σ₂)
    (a : I₁ → V →ₗ[K] K) (b : I₂ → V →ₗ[K] K) (l : K)
    {baseLocus : Set X} (hbase : Topology.IsTopConstructible baseLocus) :
    Topology.IsTopConstructible
      {x ∈ baseLocus | ∀ v : V, 0 ≤ pointwiseDiffWeight hbp₁ hbp₂ a b l x v} := by
  have heq : {x ∈ baseLocus | ∀ v : V, 0 ≤ pointwiseDiffWeight hbp₁ hbp₂ a b l x v} =
      {x ∈ baseLocus | ∀ v ∈ ({w : V | w ≠ 0} : Set V),
        0 ≤ pointwiseDiffWeight hbp₁ hbp₂ a b l x v} := by
    ext x; simp only [Set.mem_ofPred_eq]
    refine and_congr_right fun _ ↦ ⟨fun h v _ ↦ h v, fun h v ↦ ?_⟩
    by_cases hv : v = 0
    · rw [hv, pointwiseDiffWeight_apply, diffSupportWeight_zero]
    · exact h v hv
  rw [heq]
  exact (isConstructibleRayStratification_pointwiseDiffWeight hbp₁ hbp₂ a b l
    hbase).isTopConstructible_torusSemistableLocus

/-- On a Noetherian scheme $X$, the torus-semistable locus of `pointwiseDiffWeight` is
constructible. -/
theorem isConstructible_torusSemistableLocus_pointwiseDiffWeight [IsNoetherian X]
    (hbp₁ : IsBasepointFreeFamily L₁ σ₁) (hbp₂ : IsBasepointFreeFamily L₂ σ₂)
    (a : I₁ → V →ₗ[K] K) (b : I₂ → V →ₗ[K] K) (l : K)
    {baseLocus : Set X} (hbase : Topology.IsTopConstructible baseLocus) :
    Topology.IsConstructible
      {x ∈ baseLocus | ∀ v : V, 0 ≤ pointwiseDiffWeight hbp₁ hbp₂ a b l x v} :=
  Topology.isTopConstructible_iff_isConstructible.mp
    (isTopConstructible_torusSemistableLocus_pointwiseDiffWeight hbp₁ hbp₂ a b l hbase)

/-- Unconditional topological constructibility of the torus-stable locus of
`pointwiseMumfordWeight`. -/
theorem isTopConstructible_torusStableLocus_pointwiseMumfordWeight
    (hbp₁ : IsBasepointFreeFamily L₁ σ₁) (a : I₁ → V →ₗ[K] K)
    {baseLocus : Set X} (hbase : Topology.IsTopConstructible baseLocus) :
    Topology.IsTopConstructible
      {x ∈ baseLocus | ∀ v : V, v ≠ 0 → 0 < pointwiseMumfordWeight hbp₁ a x v} := by
  have heq : pointwiseDiffWeight hbp₁ hbp₁ a a (0 : K) = pointwiseMumfordWeight hbp₁ a := by
    ext x v; simp [pointwiseDiffWeight_apply, diffSupportWeight_def, pointwiseMumfordWeight_apply]
  simpa only [heq] using
    isTopConstructible_torusStableLocus_pointwiseDiffWeight hbp₁ hbp₁ a a (0 : K) hbase

/-- Unconditional topological constructibility of the torus-semistable locus of
`pointwiseMumfordWeight`. -/
theorem isTopConstructible_torusSemistableLocus_pointwiseMumfordWeight
    (hbp₁ : IsBasepointFreeFamily L₁ σ₁) (a : I₁ → V →ₗ[K] K)
    {baseLocus : Set X} (hbase : Topology.IsTopConstructible baseLocus) :
    Topology.IsTopConstructible
      {x ∈ baseLocus | ∀ v : V, 0 ≤ pointwiseMumfordWeight hbp₁ a x v} := by
  have heq : pointwiseDiffWeight hbp₁ hbp₁ a a (0 : K) = pointwiseMumfordWeight hbp₁ a := by
    ext x v; simp [pointwiseDiffWeight_apply, diffSupportWeight_def, pointwiseMumfordWeight_apply]
  simpa only [heq] using
    isTopConstructible_torusSemistableLocus_pointwiseDiffWeight hbp₁ hbp₁ a a (0 : K) hbase

private lemma isConstructibleRayStratification_of_torus_eq {ΛG : Type*}
    (hbp₁ : IsBasepointFreeFamily L₁ σ₁) (hbp₂ : IsBasepointFreeFamily L₂ σ₂)
    (a : I₁ → V →ₗ[K] K) (b : I₂ → V →ₗ[K] K) (l : K)
    {baseLocus : Set X} (hbase : Topology.IsTopConstructible baseLocus)
    (ι : V → ΛG) (adm : X → Set ΛG) (w : X → ΛG → K)
    (hadm_torus : ∀ x ∈ baseLocus, ι ⁻¹' adm x = {v : V | v ≠ 0})
    (hw_torus : ∀ x ∈ baseLocus, ∀ v : V, w x (ι v) = pointwiseDiffWeight hbp₁ hbp₂ a b l x v) :
    IsConstructibleRayStratification baseLocus
      (fun α : Finset I₁ × Finset I₂ ↦ baseLocus ∩ jointSupportStratum L₁ σ₁ L₂ σ₂ α.1 α.2)
      (fun α : Finset I₁ × Finset I₂ ↦ activeRaySet (diffChamberCones a b α.1 α.2))
      (fun (α : Finset I₁ × Finset I₂) (v : V) ↦
        if h : α.1.Nonempty ∧ α.2.Nonempty then diffSupportWeight a b l α.1 h.1 α.2 h.2 v else 0)
      (fun _ ↦ id)
      (fun x ↦ diffChamberCones a b (sectionActiveSupport L₁ σ₁ x) (sectionActiveSupport L₂ σ₂ x))
      (fun x ↦ ι ⁻¹' adm x) (fun x v ↦ w x (ι v)) := by
  have hS := isConstructibleRayStratification_pointwiseDiffWeight hbp₁ hbp₂ a b l hbase
  refine ⟨hS.1, hS.2.1, fun α x hx ↦ ?_⟩
  obtain ⟨hcov, hact, hwt⟩ := hS.2.2 α x hx
  have hxw : (fun v ↦ w x (ι v)) = pointwiseDiffWeight hbp₁ hbp₂ a b l x :=
    funext (hw_torus x hx.1)
  refine ⟨?_, hact, fun r hr ↦ by dsimp only; rw [hw_torus x hx.1]; exact hwt r hr⟩
  dsimp only; rw [hadm_torus x hx.1, hxw]; exact hcov

section GroupStabilityUnconditional
variable {G ΛG : Type*} [Group G] [MulAction G X] [MulAction G ΛG] [TopologicalSpace G]
/-- **Unconditional Chevalley constructibility of the $G$-weight stable locus** on a scheme $X$
when the maximal-torus restriction of $w$ agrees on `baseLocus` with `pointwiseDiffWeight`. -/
theorem isTopConstructible_pointwiseDiffWeight_groupStableLocus
    (hbp₁ : IsBasepointFreeFamily L₁ σ₁) (hbp₂ : IsBasepointFreeFamily L₂ σ₂)
    (a : I₁ → V →ₗ[K] K) (b : I₂ → V →ₗ[K] K) (l : K)
    {baseLocus : Set X} (hbase : Topology.IsTopConstructible baseLocus)
    (ι : V → ΛG) (adm : X → Set ΛG) (w : X → ΛG → K)
    (hadm_torus : ∀ x ∈ baseLocus, ι ⁻¹' adm x = {v : V | v ≠ 0})
    (hw_torus : ∀ x ∈ baseLocus, ∀ v : V, w x (ι v) = pointwiseDiffWeight hbp₁ hbp₂ a b l x v)
    (hinv : PaperLib.MulAction.IsInvariantSet G baseLocus)
    (hconj : ∀ φ : ΛG, ∃ (g : G) (v : V), g • φ = ι v)
    (hadm : ∀ (g : G) (x : X) (φ : ΛG), g • φ ∈ adm (g • x) ↔ φ ∈ adm x)
    (hw : ∀ (g : G) (x : X) (φ : ΛG), w (g • x) (g • φ) = w x φ)
    (hact : Topology.IsConstructibleImageMap (fun p : G × X ↦ p.1 • p.2)) :
    Topology.IsTopConstructible {x : X | x ∈ baseLocus ∧ IsGroupWeightStable adm w x} :=
  isTopConstructible_stratified_groupStableLocus ι adm w
    (isConstructibleRayStratification_of_torus_eq hbp₁ hbp₂ a b l hbase ι adm w
      hadm_torus hw_torus)
    hinv hconj hadm hw hact

/-- **Unconditional Zariski openness of the $G$-weight stable locus** on a scheme $X$ under an
analytic refinement `tAn` of the Zariski topology of $X$. -/
theorem isOpen_zariski_pointwiseDiffWeight_groupStableLocus
    (hbp₁ : IsBasepointFreeFamily L₁ σ₁) (hbp₂ : IsBasepointFreeFamily L₂ σ₂)
    (a : I₁ → V →ₗ[K] K) (b : I₂ → V →ₗ[K] K) (l : K)
    {baseLocus : Set X} (hbase : Topology.IsTopConstructible baseLocus)
    (ι : V → ΛG) (adm : X → Set ΛG) (w : X → ΛG → K)
    (hadm_torus : ∀ x ∈ baseLocus, ι ⁻¹' adm x = {v : V | v ≠ 0})
    (hw_torus : ∀ x ∈ baseLocus, ∀ v : V, w x (ι v) = pointwiseDiffWeight hbp₁ hbp₂ a b l x v)
    (hinv : PaperLib.MulAction.IsInvariantSet G baseLocus)
    (hconj : ∀ φ : ΛG, ∃ (g : G) (v : V), g • φ = ι v)
    (hadm : ∀ (g : G) (x : X) (φ : ΛG), g • φ ∈ adm (g • x) ↔ φ ∈ adm x)
    (hw : ∀ (g : G) (x : X) (φ : ΛG), w (g • x) (g • φ) = w x φ)
    (hact : Topology.IsConstructibleImageMap (fun p : G × X ↦ p.1 • p.2))
    {tAn : TopologicalSpace X}
    (href : Topology.IsAnalyticRefinement X.instTopologicalSpaceCarrierCarrier tAn)
    (hopen_an : @IsOpen X tAn {x : X | x ∈ baseLocus ∧ IsGroupWeightStable adm w x}) :
    @IsOpen X X.instTopologicalSpaceCarrierCarrier
      {x : X | x ∈ baseLocus ∧ IsGroupWeightStable adm w x} :=
  @isOpen_zariski_stratified_groupStableLocus G X (Finset I₁ × Finset I₂) V V ΛG K _ _ _ _ _ _ _ _
    _ _ tAn X.instTopologicalSpaceCarrierCarrier href ι adm w baseLocus _ _ _ _ _
    (isConstructibleRayStratification_of_torus_eq hbp₁ hbp₂ a b l hbase ι adm w
      hadm_torus hw_torus)
    hinv hconj hadm hw hact hopen_an
end GroupStabilityUnconditional
end UnconditionalSchemeStratification

/-! ### Concrete witnesses on `Fin 2 → ℚ` and $\mathbb{P}^1_K$ -/

section ConcreteWitnesses
/-- Coordinate linear forms $v \mapsto v_0$ and $v \mapsto v_1$ on `Fin 2 → ℚ`. -/
def twoDimCoordForms : Fin 2 → (Fin 2 → ℚ) →ₗ[ℚ] ℚ
  | 0 => LinearMap.proj (R := ℚ) (0 : Fin 2)
  | 1 => LinearMap.proj (R := ℚ) (1 : Fin 2)

@[simp, grind =]
theorem twoDimCoordForms_apply (i : Fin 2) (v : Fin 2 → ℚ) : twoDimCoordForms i v = v i := by
  fin_cases i <;> rfl

/-- Sign-opposite first-coordinate linear forms $v \mapsto -v_0$ and $v \mapsto v_0$ on
`Fin 2 → ℚ`. -/
def twoDimSignForms : Fin 2 → (Fin 2 → ℚ) →ₗ[ℚ] ℚ
  | 0 => -LinearMap.proj (R := ℚ) (0 : Fin 2)
  | 1 => LinearMap.proj (R := ℚ) (0 : Fin 2)

@[simp, grind =]
theorem twoDimSignForms_zero_apply (v : Fin 2 → ℚ) : twoDimSignForms 0 v = -v 0 := rfl

@[simp, grind =]
theorem twoDimSignForms_one_apply (v : Fin 2 → ℚ) : twoDimSignForms 1 v = v 0 := rfl

private lemma mem_pair_hull {u w v : Fin 2 → ℚ} {cu cw : ℚ} (hu : 0 ≤ cu) (hw : 0 ≤ cw)
    (hv : cu • u + cw • w = v) : v ∈ PointedCone.hull ℚ ({u, w} : Set (Fin 2 → ℚ)) :=
  hv ▸ Submodule.add_mem _
    (PointedCone.smul_mem _ hu (PointedCone.subset_hull (Set.mem_insert _ _)))
    (PointedCone.smul_mem _ hw (PointedCone.subset_hull (Set.mem_insert_of_mem _ rfl)))

/-- Explicit two-ray generator presentation of the `(0, 1)` chamber on `Fin 2 → ℚ`. -/
theorem diffMaximizerChamber_twoDim_zero_one_eq_hull :
    diffMaximizerChamber twoDimCoordForms twoDimSignForms Finset.univ Finset.univ 0 1 =
      PointedCone.hull ℚ ({![(1 : ℚ), 1], ![0, -1]} : Set (Fin 2 → ℚ)) := by
  refine le_antisymm (fun v hv ↦ ?_) (Submodule.span_le.mpr fun v hv ↦ ?_)
  · have hv1 : v 1 ≤ v 0 := hv.1 1 (Finset.mem_univ 1)
    have hv0 : 0 ≤ v 0 := by have h := hv.2 0 (Finset.mem_univ 0); change -v 0 ≤ v 0 at h; linarith
    exact mem_pair_hull hv0 (sub_nonneg.mpr hv1) (by ext i; fin_cases i <;> simp)
  · rcases hv with rfl | rfl <;>
      exact ⟨fun j _ ↦ by fin_cases j <;> norm_num, fun m _ ↦ by fin_cases m <;> norm_num⟩

/-- Explicit two-ray generator presentation of the `(1, 0)` chamber on `Fin 2 → ℚ`. -/
theorem diffMaximizerChamber_twoDim_one_zero_eq_hull :
    diffMaximizerChamber twoDimCoordForms twoDimSignForms Finset.univ Finset.univ 1 0 =
      PointedCone.hull ℚ ({![(-1 : ℚ), -1], ![0, 1]} : Set (Fin 2 → ℚ)) := by
  refine le_antisymm (fun v hv ↦ ?_) (Submodule.span_le.mpr fun v hv ↦ ?_)
  · have hv1 : v 0 ≤ v 1 := hv.1 0 (Finset.mem_univ 0)
    have hv0 : v 0 ≤ 0 := by have h := hv.2 1 (Finset.mem_univ 1); change v 0 ≤ -v 0 at h; linarith
    exact mem_pair_hull (neg_nonneg.mpr hv0) (sub_nonneg.mpr hv1) (by ext i; fin_cases i <;> simp)
  · rcases hv with rfl | rfl <;>
      exact ⟨fun j _ ↦ by fin_cases j <;> norm_num, fun m _ ↦ by fin_cases m <;> norm_num⟩

/-- Nontriviality witness: the `(0, 1)` and `(1, 0)` chambers on `Fin 2 → ℚ` are distinct. -/
theorem diffMaximizerChamber_twoDim_zero_one_ne_one_zero :
    diffMaximizerChamber twoDimCoordForms twoDimSignForms Finset.univ Finset.univ 0 1 ≠
      diffMaximizerChamber twoDimCoordForms twoDimSignForms Finset.univ Finset.univ 1 0 := by
  intro heq
  have hmem : ![(1 : ℚ), 0] ∈
      diffMaximizerChamber twoDimCoordForms twoDimSignForms Finset.univ Finset.univ 0 1 :=
    ⟨fun j _ ↦ by fin_cases j <;> norm_num, fun m _ ↦ by fin_cases m <;> norm_num⟩
  rw [heq] at hmem; have hbad := hmem.1 0 (Finset.mem_univ 0); norm_num at hbad

/-- Negative chamber-membership witness: `![0, 1]` does not lie in the `(0, 1)` chamber. -/
theorem not_mem_diffMaximizerChamber_twoDim_zero_one :
    ![(0 : ℚ), 1] ∉
      diffMaximizerChamber twoDimCoordForms twoDimSignForms Finset.univ Finset.univ 0 1 := by
  intro hmem; have hbad := hmem.1 1 (Finset.mem_univ 1); norm_num at hbad

private def twoDimRays : Fin 4 → (Fin 2 → ℚ) :=
  ![![(1 : ℚ), 1], ![0, -1], ![-1, -1], ![0, 1]]

private lemma mem_twoDim_ray_hull (a b : Fin 4) (ca cb : ℚ) (ha : 0 ≤ ca) (hb : 0 ≤ cb)
    (v : Fin 2 → ℚ) (hv : ca • twoDimRays a + cb • twoDimRays b = v) :
    v ∈ PointedCone.hull ℚ (twoDimRays '' (({a, b} : Finset (Fin 4)) : Set (Fin 4))) :=
  hv ▸ Submodule.add_mem _
    (PointedCone.smul_mem _ ha (PointedCone.subset_hull ⟨a, by simp, rfl⟩))
    (PointedCone.smul_mem _ hb (PointedCone.subset_hull ⟨b, by simp, rfl⟩))

private lemma isLinearOn_twoDim_pair (l : ℚ) {a b : Fin 4} {j₀ m₀ : Fin 2}
    (ha : twoDimRays a ∈ diffMaximizerChamber twoDimCoordForms twoDimSignForms
      Finset.univ Finset.univ j₀ m₀)
    (hb : twoDimRays b ∈ diffMaximizerChamber twoDimCoordForms twoDimSignForms
      Finset.univ Finset.univ j₀ m₀) :
    (PointedCone.hull ℚ (twoDimRays '' (({a, b} : Finset (Fin 4)) : Set (Fin 4)))).IsLinearOn
      (diffSupportWeight twoDimCoordForms twoDimSignForms l
        Finset.univ Finset.univ_nonempty Finset.univ Finset.univ_nonempty) := by
  refine isLinearOn_hull_diffSupportWeight_of_le_diffMaximizerChamber twoDimCoordForms
    twoDimSignForms l Finset.univ_nonempty Finset.univ_nonempty (Finset.mem_univ j₀)
    (Finset.mem_univ m₀) (Submodule.span_le.mpr fun _ ⟨r, hr, hEq⟩ ↦ ?_)
  subst hEq; simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl <;> assumption

/-- Explicit four-chamber, four-ray admissible polyhedral ray cover on `Fin 2 → ℚ` for
`diffSupportWeight twoDimCoordForms twoDimSignForms l univ univ`. -/
theorem isAdmissibleRayCover_twoDim (l : ℚ) :
    IsAdmissibleRayCover ℚ
      (![![(1 : ℚ), 1], ![0, -1], ![-1, -1], ![0, 1]] : Fin 4 → (Fin 2 → ℚ))
      ({{0, 1}, {0, 3}, {2, 1}, {2, 3}} : Finset (Finset (Fin 4)))
      {v : Fin 2 → ℚ | v ≠ 0}
      (diffSupportWeight twoDimCoordForms twoDimSignForms l
        Finset.univ Finset.univ_nonempty Finset.univ Finset.univ_nonempty) := by
  change IsAdmissibleRayCover ℚ twoDimRays _ _ _
  refine ⟨by simp, fun v _ ↦ ?_, fun σ hσ r hr ↦ ?_, fun σ hσ ↦ ?_⟩
  · rcases le_total 0 (v 0) with h0 | h0 <;> rcases le_total (v 1) (v 0) with h1 | h1
    · exact ⟨{0, 1}, by simp, mem_twoDim_ray_hull 0 1 (v 0) (v 0 - v 1) h0 (sub_nonneg.mpr h1) v
        (by ext i; fin_cases i <;> simp [twoDimRays])⟩
    · exact ⟨{0, 3}, by simp, mem_twoDim_ray_hull 0 3 (v 0) (v 1 - v 0) h0 (sub_nonneg.mpr h1) v
        (by ext i; fin_cases i <;> simp [twoDimRays])⟩
    · exact ⟨{2, 1}, by simp, mem_twoDim_ray_hull 2 1 (-v 0) (v 0 - v 1) (neg_nonneg.mpr h0)
        (sub_nonneg.mpr h1) v (by ext i; fin_cases i <;> simp [twoDimRays])⟩
    · exact ⟨{2, 3}, by simp, mem_twoDim_ray_hull 2 3 (-v 0) (v 1 - v 0) (neg_nonneg.mpr h0)
        (sub_nonneg.mpr h1) v (by ext i; fin_cases i <;> simp [twoDimRays])⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
    rcases hσ with rfl | rfl | rfl | rfl <;>
      (simp only [Finset.mem_insert, Finset.mem_singleton] at hr; rcases hr with rfl | rfl <;>
        intro h0 <;> [have := congrFun h0 0; have := congrFun h0 1] <;>
          norm_num [twoDimRays] at this)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
    rcases hσ with rfl | rfl | rfl | rfl <;>
      [refine isLinearOn_twoDim_pair l (j₀ := 0) (m₀ := 1) ?_ ?_;
       refine isLinearOn_twoDim_pair l (j₀ := 1) (m₀ := 1) ?_ ?_;
       refine isLinearOn_twoDim_pair l (j₀ := 0) (m₀ := 0) ?_ ?_;
       refine isLinearOn_twoDim_pair l (j₀ := 1) (m₀ := 0) ?_ ?_] <;>
      exact ⟨fun j _ ↦ by fin_cases j <;> norm_num [twoDimRays],
        fun m _ ↦ by fin_cases m <;> norm_num [twoDimRays]⟩

section P1ChamberWitnesses
variable (K : Type u) [Field K]
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)
/-- Unconditional topological constructibility of the torus-stable locus of `pointwiseDiffWeight`
on $\mathbb{P}^1_K$ for $\mathcal{O}_{\mathbb{P}^1_K}(1)$ and
`(twoDimCoordForms, twoDimSignForms)`. -/
theorem isTopConstructible_torusStableLocus_p1TwistingOne_diff (l : ℚ) :
    Topology.IsTopConstructible
      {x : projectiveLine K | ∀ v : Fin 2 → ℚ, v ≠ 0 →
        0 < pointwiseDiffWeight (isBasepointFreeFamily_p1TwistingOneSection K)
          (isBasepointFreeFamily_p1TwistingOneSection K)
          twoDimCoordForms twoDimSignForms l x v} := by
  simpa using isTopConstructible_torusStableLocus_pointwiseDiffWeight
    (isBasepointFreeFamily_p1TwistingOneSection K) (isBasepointFreeFamily_p1TwistingOneSection K)
    twoDimCoordForms twoDimSignForms l (Topology.IsTopConstructible.univ (X := projectiveLine K))

/-- Unconditional topological constructibility of the torus-semistable locus of
`pointwiseDiffWeight` on $\mathbb{P}^1_K$ for $\mathcal{O}_{\mathbb{P}^1_K}(1)$. -/
theorem isTopConstructible_torusSemistableLocus_p1TwistingOne_diff (l : ℚ) :
    Topology.IsTopConstructible
      {x : projectiveLine K | ∀ v : Fin 2 → ℚ,
        0 ≤ pointwiseDiffWeight (isBasepointFreeFamily_p1TwistingOneSection K)
          (isBasepointFreeFamily_p1TwistingOneSection K)
          twoDimCoordForms twoDimSignForms l x v} := by
  simpa using isTopConstructible_torusSemistableLocus_pointwiseDiffWeight
    (isBasepointFreeFamily_p1TwistingOneSection K) (isBasepointFreeFamily_p1TwistingOneSection K)
    twoDimCoordForms twoDimSignForms l (Topology.IsTopConstructible.univ (X := projectiveLine K))

/-- Nontrivial scheme-stratum witness on $\mathbb{P}^1_K$: at $[1 : 0]$ and $[1 : 1]$,
`pointwiseDiffWeight` takes distinct values along `![0, 1]`. -/
theorem pointwiseDiffWeight_p1TwistingOne_zero_ne_one (l : ℚ) :
    pointwiseDiffWeight (isBasepointFreeFamily_p1TwistingOneSection K)
      (isBasepointFreeFamily_p1TwistingOneSection K) twoDimCoordForms twoDimSignForms l
      (p1ChartZeroPoint K 0) ![0, 1] ≠
    pointwiseDiffWeight (isBasepointFreeFamily_p1TwistingOneSection K)
      (isBasepointFreeFamily_p1TwistingOneSection K) twoDimCoordForms twoDimSignForms l
      (p1ChartZeroPoint K 1) ![0, 1] := by
  have h0 : pointwiseDiffWeight (isBasepointFreeFamily_p1TwistingOneSection K)
      (isBasepointFreeFamily_p1TwistingOneSection K) twoDimCoordForms twoDimSignForms l
      (p1ChartZeroPoint K 0) ![0, 1] = 0 :=
    (diffSupportWeight_eq_diffLinearForm_of_maximizer twoDimCoordForms twoDimSignForms l _ _
      (by simp : (0 : Fin 2) ∈ _)
      (fun j hj ↦ by
        rw [sectionActiveSupport_p1TwistingOneSection_zero, Finset.mem_singleton] at hj
        subst hj; exact le_rfl)
      (by simp : (0 : Fin 2) ∈ _)
      (fun m hm ↦ by
        rw [sectionActiveSupport_p1TwistingOneSection_zero, Finset.mem_singleton] at hm
        subst hm; exact le_rfl)).trans (by simp)
  have h1 : pointwiseDiffWeight (isBasepointFreeFamily_p1TwistingOneSection K)
      (isBasepointFreeFamily_p1TwistingOneSection K) twoDimCoordForms twoDimSignForms l
      (p1ChartZeroPoint K 1) ![0, 1] = 1 :=
    (diffSupportWeight_eq_diffLinearForm_of_maximizer twoDimCoordForms twoDimSignForms l _ _
      (by simp : (1 : Fin 2) ∈ _) (fun j _ ↦ by fin_cases j <;> norm_num)
      (by simp : (0 : Fin 2) ∈ _) (fun m _ ↦ by fin_cases m <;> norm_num)).trans (by simp)
  rw [h0, h1]; norm_num

/-- Sharpness witness on $\mathbb{P}^1_K$: repeating the single nonzero section $X_0$ fails
`IsBasepointFreeFamily` because $X_0$ vanishes at the chart-one origin $[0 : 1]$. -/
theorem not_isBasepointFreeFamily_p1TwistingOneSection_const_zero :
    ¬ IsBasepointFreeFamily (Proj.twistingSheaf 𝒜 1)
        (fun _ : Fin 2 ↦ p1TwistingOneSection K 0) := by
  rw [isBasepointFreeFamily_iff]; intro hbp
  let p : Spec (.of K) := default
  let q := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : K))) p
  obtain ⟨_, hi⟩ := hbp (projectiveLine.polynomialChartι K 1 q)
  rw [nonvanishingLocus_p1TwistingOneSection,
    ← projectiveLine.opensRange_polynomialChartι K 0] at hi
  have hmem := projectiveLine.polynomialChartι_mem_range_iff K 1 q
  change _ ↔ Polynomial.X ∉ Ideal.comap (Polynomial.evalRingHom (0 : K)) p.asIdeal at hmem
  exact hmem.mp hi (by simp [Ideal.mem_comap])
end P1ChamberWitnesses
end ConcreteWitnesses

end AlgebraicGeometry
