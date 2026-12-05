module

public import Mathlib.Geometry.Convex.Cone.Dual
public import Mathlib.LinearAlgebra.Matrix.Dual

import TauCeti.Geometry.Convex.Cone.FiniteDuality
import TauCeti.Geometry.Convex.Cone.Slice

/-!
# Algebraic Polar Duality, Reflexive Lattice Polytopes, and Lattice Minkowski Sums

Algebraic polar duality over linearly ordered fields via cone homogenization and finite-dimensional
conic bipolarity, Batyrev reflexive lattice polytopes in $\mathbb{Q}^d$ with polar involutivity and
unique radial-interior lattice point $0$, and general lattice Minkowski decomposition predicates and
convex-hull additivity.

## Main declarations

- `LinearMap.lowerPolar`, `LinearMap.convex_lowerPolar`, `LinearMap.zero_mem_lowerPolar`,
  `LinearMap.lowerPolar_antitone`, `LinearMap.lowerPolar_convexHull_insert_zero`,
  `LinearMap.homogenizedPairing`, `LinearMap.mem_lowerPolar_iff_prod_one_mem_dual_hull`,
  `LinearMap.lowerPolar_flip_lowerPolar_eval`, `LinearMap.lowerPolar_flip_lowerPolar_dotProduct`,
  `LinearMap.exists_mem_lowerPolar_and_not_mem_rat`.
- `AlgebraicGeometry.intToRatVec`, `AlgebraicGeometry.ratLatticePolytope`,
  `AlgebraicGeometry.HasZeroInRadialInterior`, `AlgebraicGeometry.ratPolarDual`,
  `AlgebraicGeometry.IsReflexiveRatPolytope`,
  `AlgebraicGeometry.IsReflexiveRatPolytope.ratPolarDual_ratPolarDual`,
  `AlgebraicGeometry.IsReflexiveRatPolytope.ratPolarDual`,
  `AlgebraicGeometry.IsReflexiveRatPolytope.not_smul_intToRatVec_mem_of_one_lt`,
  `AlgebraicGeometry.IsReflexiveRatPolytope.radialInterior_intToRatVec_eq_singleton_zero`.
- `AlgebraicGeometry.HasNontrivialLatticeMinkowskiDecomp`,
  `AlgebraicGeometry.IsLatticeMinkowskiIndecomposable`,
  `AlgebraicGeometry.hasNontrivialLatticeMinkowskiDecomp_iff_card`,
  `AlgebraicGeometry.isAddTorsionFree_of_injective_ratModule`,
  `AlgebraicGeometry.convexHull_finset_add`, `AlgebraicGeometry.convexHull_image_finset_add`,
  `AlgebraicGeometry.ratLatticePolytope_add`.
-/

@[expose] public section

open Set PointedCone
open scoped Pointwise

namespace LinearMap

section Preorder
variable {K V W : Type*} [CommRing K] [PartialOrder K]
  [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module K W] (B : V →ₗ[K] W →ₗ[K] K)
/-- Lower polar set $S^\circ = \{w \in W \mid \forall v \in S,\; -1 \le B(v, w)\}$; symmetric
dualization of $T \subseteq W$ is `B.flip.lowerPolar T`. -/
def lowerPolar (S : Set V) : Set W := {w : W | ∀ v ∈ S, -1 ≤ B v w}

/-- Definitional equation for `LinearMap.lowerPolar`. -/
theorem lowerPolar_def (S : Set V) : B.lowerPolar S = {w : W | ∀ v ∈ S, -1 ≤ B v w} := rfl

/-- Membership characterization for `LinearMap.lowerPolar`. -/
@[simp, grind =] theorem mem_lowerPolar_iff {S : Set V} {w : W} :
    w ∈ B.lowerPolar S ↔ ∀ v ∈ S, -1 ≤ B v w := Iff.rfl

/-- The lower polar of the empty set is `Set.univ`. -/
@[simp, grind =] theorem lowerPolar_empty : B.lowerPolar ∅ = univ := by ext w; simp

/-- Lower polarity reverses subset inclusions. -/
theorem lowerPolar_antitone : Antitone B.lowerPolar := fun _ _ h₁₂ _ hw v hv ↦ hw v (h₁₂ hv)

/-- Evaluation inclusion $S \subseteq (S^\circ)^\circ$ into the flipped bipolar. -/
theorem subset_flip_lowerPolar_lowerPolar (S : Set V) :
    S ⊆ B.flip.lowerPolar (B.lowerPolar S) := fun v hv _ hw ↦ hw v hv

/-- The lower polar of a union is the intersection of the lower polars. -/
@[simp, grind =] theorem lowerPolar_union (S₁ S₂ : Set V) :
    B.lowerPolar (S₁ ∪ S₂) = B.lowerPolar S₁ ∩ B.lowerPolar S₂ := by
  ext w; simp only [mem_lowerPolar_iff, mem_union, or_imp, forall_and, mem_inter_iff]
end Preorder

section OrderedRing
variable {K V W : Type*} [CommRing K] [PartialOrder K] [IsOrderedRing K]
  [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module K W] (B : V →ₗ[K] W →ₗ[K] K)
/-- The origin $0 \in W$ belongs to $S^\circ$. -/
theorem zero_mem_lowerPolar (S : Set V) : (0 : W) ∈ B.lowerPolar S := fun v _ ↦ by
  rw [map_zero]; exact neg_nonpos.mpr zero_le_one

/-- The lower polar of `{0}` is `Set.univ`. -/
@[simp, grind =] theorem lowerPolar_singleton_zero : B.lowerPolar {(0 : V)} = univ := by
  ext w; simp [neg_nonpos.mpr (zero_le_one : (0 : K) ≤ 1)]

/-- Inserting `0` does not change the lower polar of a set. -/
@[simp, grind =] theorem lowerPolar_insert_zero (S : Set V) :
    B.lowerPolar (insert (0 : V) S) = B.lowerPolar S := by
  rw [← singleton_union, lowerPolar_union, lowerPolar_singleton_zero, univ_inter]

/-- The lower polar $S^\circ \subseteq W$ is convex over $K$. -/
theorem convex_lowerPolar (S : Set V) : Convex K (B.lowerPolar S) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab v hv; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  calc -1 = a * (-1) + b * (-1) := by rw [← add_mul, hab, one_mul]
    _ ≤ a * B v w₁ + b * B v w₂ := add_le_add
      (mul_le_mul_of_nonneg_left (hw₁ v hv) ha) (mul_le_mul_of_nonneg_left (hw₂ v hv) hb)

/-- Taking the convex hull preserves the lower polar: $(\mathrm{conv}_K(S))^\circ = S^\circ$. -/
@[simp, grind =] theorem lowerPolar_convexHull (S : Set V) :
    B.lowerPolar (convexHull K S) = B.lowerPolar S := by
  refine Subset.antisymm (B.lowerPolar_antitone (subset_convexHull K S)) fun w hw ↦ ?_
  refine convexHull_min (s := S) (t := {v : V | -1 ≤ B v w}) (fun v hv ↦ hw v hv) ?_
  intro v₁ hv₁ v₂ hv₂ a b ha hb hab; simp only [mem_ofPred_eq, map_add, map_smul] at hv₁ hv₂ ⊢
  change -1 ≤ a * B v₁ w + b * B v₂ w
  calc -1 = a * (-1) + b * (-1) := by rw [← add_mul, hab, one_mul]
    _ ≤ a * B v₁ w + b * B v₂ w :=
      add_le_add (mul_le_mul_of_nonneg_left hv₁ ha) (mul_le_mul_of_nonneg_left hv₂ hb)

/-- Adjoining $0$ and taking the convex hull preserves the lower polar. -/
theorem lowerPolar_convexHull_insert_zero (S : Set V) :
    B.lowerPolar (convexHull K (insert (0 : V) S)) = B.lowerPolar S := by
  rw [lowerPolar_convexHull, lowerPolar_insert_zero]
end OrderedRing

section HomogenizedPairing
variable {K V W : Type*} [CommSemiring K]
  [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module K W] (B : V →ₗ[K] W →ₗ[K] K)
/-- Height-homogenized bilinear pairing $\widehat{B}((v, t), (w, s)) = B(v, w) + t s$. -/
def homogenizedPairing : (V × K) →ₗ[K] (W × K) →ₗ[K] K :=
  B.compl₁₂ (LinearMap.fst K V K) (LinearMap.fst K W K) +
    (LinearMap.mul K K).compl₁₂ (LinearMap.snd K V K) (LinearMap.snd K W K)

/-- Definitional equation for `LinearMap.homogenizedPairing`. -/
theorem homogenizedPairing_def :
    B.homogenizedPairing = B.compl₁₂ (LinearMap.fst K V K) (LinearMap.fst K W K) +
      (LinearMap.mul K K).compl₁₂ (LinearMap.snd K V K) (LinearMap.snd K W K) := rfl

/-- Evaluation formula for `LinearMap.homogenizedPairing` on product pairs. -/
@[simp, grind =] theorem homogenizedPairing_apply (vt : V × K) (ws : W × K) :
    B.homogenizedPairing vt ws = B vt.1 ws.1 + vt.2 * ws.2 := rfl
end HomogenizedPairing

section ConeHomogenization
variable {K V W : Type*} [CommRing K] [PartialOrder K] [IsOrderedRing K]
  [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module K W] (B : V →ₗ[K] W →ₗ[K] K)
/-- Height-$1$ cone homogenization: $w \in S^\circ$ iff $(w, 1)$ belongs to the dual cone of
$\mathrm{cone}_K(\{(v, 1) \mid v \in S\})$ under `B.homogenizedPairing`. -/
theorem mem_lowerPolar_iff_prod_one_mem_dual_hull (S : Set V) (w : W) :
    w ∈ B.lowerPolar S ↔ (w, (1 : K)) ∈ PointedCone.dual B.homogenizedPairing
      (PointedCone.hull K ((fun v ↦ (v, (1 : K))) '' S)) := by
  rw [PointedCone.dual_hull]
  simp only [mem_lowerPolar_iff, PointedCone.mem_dual, mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, homogenizedPairing_apply, mul_one]
  exact forall₂_congr fun _ _ ↦ ⟨neg_le_iff_add_nonneg.mp, neg_le_iff_add_nonneg.mpr⟩
end ConeHomogenization

section Bipolarity
private lemma convexHull_insert_zero_of_zero_mem {K V : Type*} [Field K] [LinearOrder K]
    [AddCommGroup V] [Module K V] {S : Set V} (h0 : (0 : V) ∈ convexHull K S) :
    convexHull K (insert (0 : V) S) = convexHull K S :=
  Subset.antisymm
    (convexHull_min (insert_subset h0 (subset_convexHull K S)) (convex_convexHull K S))
    (convexHull_mono (subset_insert 0 S))

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V]
/-- **Algebraic Polytope Bipolarity for Dual Evaluation**: over any linearly ordered field $K$ and
$K$-vector space $V$, every finite convex hull $P = \mathrm{conv}_K(F)$ with $0 \in P$ satisfies
$(P^\circ)^\circ = P$ under `Module.Dual.eval K V`. -/
theorem lowerPolar_flip_lowerPolar_eval (F : Finset V) (h0 : (0 : V) ∈ convexHull K (F : Set V)) :
    (Module.Dual.eval K V).flip.lowerPolar
      ((Module.Dual.eval K V).lowerPolar (convexHull K (F : Set V))) =
      convexHull K (F : Set V) := by
  classical
  set P : Set V := convexHull K (F : Set V)
  refine Subset.antisymm ?_ (subset_flip_lowerPolar_lowerPolar (Module.Dual.eval K V) P)
  let s : Finset (V × K) := (insert (0 : V) F).image (fun v ↦ (v, (1 : K)))
  let C : PointedCone K (V × K) := PointedCone.hull K (s : Set (V × K))
  have hs_nonneg : ∀ z ∈ s, (0 : K) ≤ z.2 := fun z hz ↦ by
    rcases Finset.mem_image.mp hz with ⟨_, _, rfl⟩; exact zero_le_one
  have hpos : s.positiveSliceGenerators = insert (0 : V) F := by
    ext v; simp only [Finset.mem_positiveSliceGenerators, s, Finset.mem_image]
    exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, _, h⟩ ↦ by simpa [← h] using hu,
      fun hv ↦ ⟨(v, 1), ⟨v, hv, rfl⟩, zero_lt_one, by simp⟩⟩
  have hzero : s.zeroSliceGenerators = ∅ := by
    ext v; simp only [Finset.mem_zeroSliceGenerators, Finset.notMem_empty, iff_false, s,
      Finset.mem_image]; rintro ⟨_, ⟨_, _, rfl⟩, h10, _⟩; exact one_ne_zero h10
  have hslice : {x : V | (x, (1 : K)) ∈ C} = P := by
    have h1 := Finset.setOf_prod_one_mem_hull_eq_convexHull_add s hs_nonneg
    have hbot : (PointedCone.hull K (∅ : Set V) : Set V) = {(0 : V)} := by
      change (Submodule.span {c : K // 0 ≤ c} (∅ : Set V) : Set V) = {(0 : V)}; simp
    rw [hpos, hzero, Finset.coe_empty, hbot] at h1
    simpa [P, Finset.coe_insert, convexHull_insert_zero_of_zero_mem h0] using h1
  have hFG : C.FG := Submodule.fg_def.mpr ⟨s, Finset.finite_toSet s, rfl⟩
  have hPF : (Module.Dual.eval K V).lowerPolar P =
      (Module.Dual.eval K V).lowerPolar (F : Set V) := lowerPolar_convexHull _ _
  intro x hx; rw [← hslice]; change (x, (1 : K)) ∈ C; rw [← hFG.cone_dual_dual_flip_id]; intro ψ hψ
  let φ : Module.Dual K V := ψ.comp (LinearMap.inl K V K); let r : K := ψ (0, 1)
  have hψ_eq : ∀ v : V, ∀ t : K, ψ (v, t) = φ v + t * r := fun v t ↦ by
    rw [show (v, t) = LinearMap.inl K V K v + t • ((0 : V), (1 : K)) by ext <;> simp,
      map_add, map_smul, smul_eq_mul]; rfl
  have hr_nonneg : 0 ≤ r :=
    hψ (PointedCone.subset_hull (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨0, by simp, rfl⟩)))
  have hv_nonneg : ∀ v ∈ F, 0 ≤ φ v + r := fun v hv ↦ by
    simpa [hψ_eq v 1] using hψ (PointedCone.subset_hull
      (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨v, Finset.mem_insert_of_mem hv, rfl⟩)))
  change 0 ≤ ψ (x, 1); rw [hψ_eq x 1, one_mul]; rcases eq_or_lt_of_le hr_nonneg with hr0 | hr_pos
  · rw [← hr0, add_zero]; by_contra hneg; push Not at hneg
    let t : K := 2 * (-φ x)⁻¹
    have ht_pos : 0 < t := mul_pos zero_lt_two (inv_pos.mpr (neg_pos.mpr hneg))
    have htφ : t • φ ∈ (Module.Dual.eval K V).lowerPolar P := by
      rw [hPF]; exact fun v hv ↦ le_trans (by norm_num : (-1 : K) ≤ 0)
        (mul_nonneg ht_pos.le (by simpa [← hr0] using hv_nonneg v hv))
    have htx : -1 ≤ (t • φ) x := hx (t • φ) htφ
    have hcalc : (t • φ) x = -2 := by
      have hne : φ x ≠ 0 := hneg.ne
      change (2 * (-φ x)⁻¹) * φ x = -2; field_simp [neg_ne_zero.mpr hne]
    rw [hcalc] at htx; norm_num at htx
  · have hrinv : r⁻¹ • φ ∈ (Module.Dual.eval K V).lowerPolar P := by
      rw [hPF]; intro v hv
      have h1 := mul_le_mul_of_nonneg_left (hv_nonneg v hv) (inv_nonneg.mpr hr_pos.le)
      rw [mul_zero, mul_add, inv_mul_cancel₀ hr_pos.ne'] at h1; change -1 ≤ r⁻¹ * φ v; linarith
    have hx_pair : -1 ≤ r⁻¹ * φ x := hx (r⁻¹ • φ) hrinv
    have hmul := mul_le_mul_of_nonneg_left hx_pair hr_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul] at hmul; linarith

/-- **Algebraic Polytope Bipolarity for the Coordinate Dot Pairing**: over any linearly ordered
field $K$, every finite convex hull $P = \mathrm{conv}_K(F) \subseteq K^d$ with $0 \in P$ satisfies
$(P^\circ)^\circ = P$ under `dotProductBilin K K`. -/
theorem lowerPolar_flip_lowerPolar_dotProduct {d : ℕ} (F : Finset (Fin d → K))
    (h0 : (0 : Fin d → K) ∈ convexHull K (F : Set (Fin d → K))) :
    (dotProductBilin K K).flip.lowerPolar
      ((dotProductBilin K K).lowerPolar (convexHull K (F : Set (Fin d → K)))) =
      convexHull K (F : Set (Fin d → K)) := by
  have hsymm : ∀ (φ : Module.Dual K (Fin d → K)) (v : Fin d → K),
      φ v = v ⬝ᵥ (dotProductEquiv K (Fin d)).symm φ := fun φ v ↦ by
    rw [← congrArg (fun f : Module.Dual K (Fin d → K) ↦ f v)
      ((dotProductEquiv K (Fin d)).apply_symm_apply φ)]
    exact dotProduct_comm ((dotProductEquiv K (Fin d)).symm φ) v
  have hflip : (dotProductBilin K K : (Fin d → K) →ₗ[K] (Fin d → K) →ₗ[K] K).flip =
      dotProductBilin K K := by ext v w; simp [dotProduct_comm]
  have heq : (dotProductBilin K K).lowerPolar (convexHull K (F : Set (Fin d → K))) =
      (dotProductEquiv K (Fin d)).symm ''
        ((Module.Dual.eval K (Fin d → K)).lowerPolar (convexHull K (F : Set (Fin d → K)))) := by
    ext w; simp only [mem_lowerPolar_iff, mem_image]
    exact ⟨fun hw ↦ ⟨dotProductEquiv K (Fin d) w,
      fun v hv ↦ by simpa [dotProduct_comm] using hw v hv,
      (dotProductEquiv K (Fin d)).symm_apply_apply w⟩,
      fun ⟨φ, hφ, h⟩ v hv ↦ h ▸ by simpa [hsymm φ v] using hφ v hv⟩
  rw [hflip, heq]
  have hbip : (dotProductBilin K K).lowerPolar ((dotProductEquiv K (Fin d)).symm ''
      (Module.Dual.eval K (Fin d → K)).lowerPolar (convexHull K (F : Set (Fin d → K)))) =
      (Module.Dual.eval K (Fin d → K)).flip.lowerPolar
        ((Module.Dual.eval K (Fin d → K)).lowerPolar (convexHull K (F : Set (Fin d → K)))) := by
    ext x; simp only [mem_lowerPolar_iff, mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, dotProductBilin_apply_apply, LinearMap.flip_apply,
      Module.Dual.eval_apply]
    exact forall₂_congr fun φ _ ↦ by
      rw [dotProduct_comm ((dotProductEquiv K (Fin d)).symm φ) x, ← hsymm φ x]
  rw [hbip, lowerPolar_flip_lowerPolar_eval F h0]
end Bipolarity

/-- Positive and negative witnesses for `LinearMap.lowerPolar` on $\mathbb{Q}$. -/
theorem exists_mem_lowerPolar_and_not_mem_rat :
    (∃ w : ℚ, w ∈ (LinearMap.mul ℚ ℚ).lowerPolar {(1 : ℚ)}) ∧
      (∃ z : ℚ, z ∉ (LinearMap.mul ℚ ℚ).lowerPolar {(1 : ℚ)}) := ⟨⟨0, by simp⟩, ⟨-2, by simp⟩⟩

end LinearMap

namespace AlgebraicGeometry

section RatPolytopes
/-- Coordinatewise additive embedding $\iota_d : \mathbb{Z}^d \hookrightarrow \mathbb{Q}^d$. -/
def intToRatVec (d : ℕ) : (Fin d → ℤ) →+ (Fin d → ℚ) where
  toFun m i := (m i : ℚ)
  map_zero' := by ext i; simp
  map_add' m₁ m₂ := by ext i; simp

/-- Definitional equation for `intToRatVec`. -/
theorem intToRatVec_def (d : ℕ) (m : Fin d → ℤ) : intToRatVec d m = fun i ↦ (m i : ℚ) := rfl

/-- Coordinatewise evaluation of `intToRatVec`. -/
@[simp, grind =] theorem intToRatVec_apply (d : ℕ) (m : Fin d → ℤ) (i : Fin d) :
    intToRatVec d m i = (m i : ℚ) := rfl

/-- Injectivity of the canonical lattice inclusion $\mathbb{Z}^d \hookrightarrow \mathbb{Q}^d$. -/
theorem intToRatVec_injective (d : ℕ) : Function.Injective (intToRatVec d) :=
  fun _ _ h ↦ funext fun i ↦ Int.cast_injective (congrArg (fun f ↦ f i) h)

/-- Equality of images under `intToRatVec` is equivalent to equality in $\mathbb{Z}^d$. -/
@[simp, grind =] theorem intToRatVec_eq_iff {d : ℕ} {m₁ m₂ : Fin d → ℤ} :
    intToRatVec d m₁ = intToRatVec d m₂ ↔ m₁ = m₂ := (intToRatVec_injective d).eq_iff

/-- An integer vector maps to `0` under `intToRatVec` iff it is `0`. -/
@[simp, grind =] theorem intToRatVec_eq_zero_iff {d : ℕ} {m : Fin d → ℤ} :
    intToRatVec d m = 0 ↔ m = 0 := by rw [← map_zero (intToRatVec d), intToRatVec_eq_iff]

/-- The dot product of embedded integer vectors equals the cast integer dot product. -/
@[simp, grind =] theorem dotProduct_intToRatVec {d : ℕ} (m₁ m₂ : Fin d → ℤ) :
    intToRatVec d m₁ ⬝ᵥ intToRatVec d m₂ = ((m₁ ⬝ᵥ m₂ : ℤ) : ℚ) := by simp [dotProduct]

/-- Rational lattice polytope $\mathrm{conv}_{\mathbb{Q}}(\iota_d(A)) \subseteq \mathbb{Q}^d$. -/
def ratLatticePolytope {d : ℕ} (A : Finset (Fin d → ℤ)) : Set (Fin d → ℚ) :=
  convexHull ℚ (intToRatVec d '' (A : Set (Fin d → ℤ)))

/-- Definitional equation for `ratLatticePolytope`. -/
theorem ratLatticePolytope_def {d : ℕ} (A : Finset (Fin d → ℤ)) :
    ratLatticePolytope A = convexHull ℚ (intToRatVec d '' (A : Set (Fin d → ℤ))) := rfl

/-- The rational lattice polytope of the empty finset is empty. -/
@[simp, grind =] theorem ratLatticePolytope_empty {d : ℕ} :
    ratLatticePolytope (∅ : Finset (Fin d → ℤ)) = ∅ := by simp [ratLatticePolytope_def]

/-- The rational lattice polytope of a singleton `{m}` is `{intToRatVec d m}`. -/
@[simp, grind =] theorem ratLatticePolytope_singleton {d : ℕ} (m : Fin d → ℤ) :
    ratLatticePolytope ({m} : Finset (Fin d → ℤ)) = {intToRatVec d m} := by
  simp [ratLatticePolytope_def]

/-- Every vertex in $A$ embeds into `ratLatticePolytope A`. -/
theorem intToRatVec_mem_ratLatticePolytope {d : ℕ} {A : Finset (Fin d → ℤ)} {m : Fin d → ℤ}
    (hm : m ∈ A) : intToRatVec d m ∈ ratLatticePolytope A := subset_convexHull ℚ _ ⟨m, hm, rfl⟩

/-- Every rational lattice polytope is convex over $\mathbb{Q}$. -/
theorem convex_ratLatticePolytope {d : ℕ} (A : Finset (Fin d → ℤ)) :
    Convex ℚ (ratLatticePolytope A) := convex_convexHull ℚ _

/-- Algebraic (radial) interior condition at $0$: every direction $x \in V$ admits $\varepsilon > 0$
with $\varepsilon \cdot x \in P$. -/
def HasZeroInRadialInterior (K : Type*) {V : Type*} [Zero K] [LT K] [SMul K V] (P : Set V) : Prop :=
  ∀ x : V, ∃ ε : K, 0 < ε ∧ ε • x ∈ P

/-- Definitional characterization of `HasZeroInRadialInterior`. -/
theorem hasZeroInRadialInterior_def (K : Type*) {V : Type*} [Zero K] [LT K] [SMul K V] (P : Set V) :
    HasZeroInRadialInterior K P ↔ ∀ x : V, ∃ ε : K, 0 < ε ∧ ε • x ∈ P := Iff.rfl

/-- Unfolding equivalence for `HasZeroInRadialInterior`. -/
@[grind =] theorem hasZeroInRadialInterior_iff {K V : Type*} [Zero K] [LT K] [SMul K V]
    {P : Set V} : HasZeroInRadialInterior K P ↔ ∀ x : V, ∃ ε : K, 0 < ε ∧ ε • x ∈ P := Iff.rfl

/-- If $0$ lies in the radial interior of $P$, then $0 \in P$. -/
theorem HasZeroInRadialInterior.zero_mem {K V : Type*} [Semiring K] [PartialOrder K]
    [AddCommMonoid V] [Module K V] {P : Set V} (hP : HasZeroInRadialInterior K P) :
    (0 : V) ∈ P := by obtain ⟨ε, _, hmem⟩ := hP 0; simpa using hmem

/-- Polar dual $P^\circ = \{w \in \mathbb{Q}^d \mid \forall v \in P,\; \langle v, w \rangle \ge
-1\}$. -/
def ratPolarDual {d : ℕ} (P : Set (Fin d → ℚ)) : Set (Fin d → ℚ) :=
  (dotProductBilin ℚ ℚ).lowerPolar P

/-- Definitional equation for `ratPolarDual` via `dotProductBilin ℚ ℚ`. -/
theorem ratPolarDual_def {d : ℕ} (P : Set (Fin d → ℚ)) :
    ratPolarDual P = (dotProductBilin ℚ ℚ).lowerPolar P := rfl

/-- Membership characterization for `ratPolarDual`. -/
@[simp, grind =] theorem mem_ratPolarDual_iff {d : ℕ} {P : Set (Fin d → ℚ)} {w : Fin d → ℚ} :
    w ∈ ratPolarDual P ↔ ∀ v ∈ P, -1 ≤ v ⬝ᵥ w := Iff.rfl

/-- Vertex reduction for the polar dual of a rational lattice polytope. -/
theorem ratPolarDual_ratLatticePolytope {d : ℕ} (A : Finset (Fin d → ℤ)) :
    ratPolarDual (ratLatticePolytope A) = {w : Fin d → ℚ | ∀ v ∈ A, -1 ≤ intToRatVec d v ⬝ᵥ w} := by
  rw [ratPolarDual_def, ratLatticePolytope_def, LinearMap.lowerPolar_convexHull]
  ext w; simp [LinearMap.mem_lowerPolar_iff]

/-- For every finite $A \subseteq \mathbb{Z}^d$, $0$ lies in the radial interior of
$(\mathrm{conv}_{\mathbb{Q}}(\iota_d(A)))^\circ$. -/
theorem hasZeroInRadialInterior_ratPolarDual_ratLatticePolytope {d : ℕ}
    (A : Finset (Fin d → ℤ)) : HasZeroInRadialInterior ℚ (ratPolarDual (ratLatticePolytope A)) := by
  rw [ratPolarDual_ratLatticePolytope]; intro u
  let M : ℚ := ∑ v ∈ A, |intToRatVec d v ⬝ᵥ u|
  have hpos : 0 < M + 1 := by
    have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _; linarith
  refine ⟨(M + 1)⁻¹, inv_pos.mpr hpos, fun v hv ↦ ?_⟩
  rw [dotProduct_smul, smul_eq_mul]
  have hv_le : |intToRatVec d v ⬝ᵥ u| ≤ M :=
    Finset.single_le_sum (f := fun a ↦ |intToRatVec d a ⬝ᵥ u|) (fun _ _ ↦ abs_nonneg _) hv
  have hmul := mul_le_mul_of_nonneg_left
    (by linarith [neg_abs_le (intToRatVec d v ⬝ᵥ u)] : -(M + 1) ≤ intToRatVec d v ⬝ᵥ u)
    (inv_nonneg.mpr hpos.le)
  rwa [mul_neg, inv_mul_cancel₀ hpos.ne'] at hmul

/-- Bipolar identity $(P^\circ)^\circ = P$ for any rational lattice polytope containing $0$. -/
theorem ratPolarDual_ratPolarDual_ratLatticePolytope {d : ℕ} (A : Finset (Fin d → ℤ))
    (h0 : (0 : Fin d → ℚ) ∈ ratLatticePolytope A) :
    ratPolarDual (ratPolarDual (ratLatticePolytope A)) = ratLatticePolytope A := by
  classical
  let F : Finset (Fin d → ℚ) := A.image (intToRatVec d)
  have hP : ratLatticePolytope A = convexHull ℚ (F : Set (Fin d → ℚ)) := by
    rw [ratLatticePolytope_def, Finset.coe_image]
  have hflip : (dotProductBilin ℚ ℚ : (Fin d → ℚ) →ₗ[ℚ] (Fin d → ℚ) →ₗ[ℚ] ℚ).flip =
      dotProductBilin ℚ ℚ := by ext v w; simp [dotProduct_comm]
  rw [hP] at h0 ⊢
  calc ratPolarDual (ratPolarDual (convexHull ℚ (F : Set (Fin d → ℚ))))
      = (dotProductBilin ℚ ℚ).flip.lowerPolar
          ((dotProductBilin ℚ ℚ).lowerPolar (convexHull ℚ (F : Set (Fin d → ℚ)))) := by
        rw [ratPolarDual_def, ratPolarDual_def, hflip]
    _ = convexHull ℚ (F : Set (Fin d → ℚ)) := LinearMap.lowerPolar_flip_lowerPolar_dotProduct F h0

/-- Batyrev's reflexivity predicate on $P \subseteq \mathbb{Q}^d$: $P$ and $P^\circ$ are rational
lattice polytopes and $0$ lies in the radial interior of $P$. -/
def IsReflexiveRatPolytope {d : ℕ} (P : Set (Fin d → ℚ)) : Prop :=
  (∃ A : Finset (Fin d → ℤ), P = ratLatticePolytope A) ∧ HasZeroInRadialInterior ℚ P ∧
    (∃ Adual : Finset (Fin d → ℤ), ratPolarDual P = ratLatticePolytope Adual)

/-- Definitional characterization of `IsReflexiveRatPolytope`. -/
theorem isReflexiveRatPolytope_def {d : ℕ} (P : Set (Fin d → ℚ)) :
    IsReflexiveRatPolytope P ↔ (∃ A : Finset (Fin d → ℤ), P = ratLatticePolytope A) ∧
      HasZeroInRadialInterior ℚ P ∧
      (∃ Adual : Finset (Fin d → ℤ), ratPolarDual P = ratLatticePolytope Adual) := Iff.rfl

/-- Unfolding equivalence for `IsReflexiveRatPolytope`. -/
@[grind =] theorem isReflexiveRatPolytope_iff {d : ℕ} {P : Set (Fin d → ℚ)} :
    IsReflexiveRatPolytope P ↔ (∃ A : Finset (Fin d → ℤ), P = ratLatticePolytope A) ∧
      HasZeroInRadialInterior ℚ P ∧
      (∃ Adual : Finset (Fin d → ℤ), ratPolarDual P = ratLatticePolytope Adual) := Iff.rfl

/-- Every reflexive rational lattice polytope contains $0$. -/
theorem IsReflexiveRatPolytope.zero_mem {d : ℕ} {P : Set (Fin d → ℚ)}
    (hP : IsReflexiveRatPolytope P) : (0 : Fin d → ℚ) ∈ P := hP.2.1.zero_mem

/-- Every reflexive rational lattice polytope is convex over $\mathbb{Q}$. -/
theorem IsReflexiveRatPolytope.convex {d : ℕ} {P : Set (Fin d → ℚ)}
    (hP : IsReflexiveRatPolytope P) : Convex ℚ P := by
  rcases hP.1 with ⟨A, rfl⟩; exact convex_ratLatticePolytope A

/-- Bipolar involutivity $(P^\circ)^\circ = P$ for every reflexive rational lattice polytope $P$. -/
theorem IsReflexiveRatPolytope.ratPolarDual_ratPolarDual {d : ℕ} {P : Set (Fin d → ℚ)}
    (hP : IsReflexiveRatPolytope P) :
    AlgebraicGeometry.ratPolarDual (AlgebraicGeometry.ratPolarDual P) = P := by
  have h0 := hP.zero_mem; rcases hP.1 with ⟨A, rfl⟩
  exact ratPolarDual_ratPolarDual_ratLatticePolytope A h0

/-- **Reflexive Polar Involutivity**: if $P \subseteq \mathbb{Q}^d$ is a reflexive lattice polytope,
then $P^\circ \subseteq \mathbb{Q}^d$ is also a reflexive lattice polytope. -/
theorem IsReflexiveRatPolytope.ratPolarDual {d : ℕ} {P : Set (Fin d → ℚ)}
    (hP : IsReflexiveRatPolytope P) :
    IsReflexiveRatPolytope (AlgebraicGeometry.ratPolarDual P) := by
  refine ⟨hP.2.2, ?_, by rw [hP.ratPolarDual_ratPolarDual]; exact hP.1⟩
  rcases hP.1 with ⟨A, rfl⟩; exact hasZeroInRadialInterior_ratPolarDual_ratLatticePolytope A

/-- **Unique Radial-Interior Lattice Point (Ray Exclusion)**: for any reflexive lattice polytope
$P \subseteq \mathbb{Q}^d$, nonzero $m \in \mathbb{Z}^d$, and rational $c > 1$, one has
$c \cdot \iota_d(m) \notin P$. -/
theorem IsReflexiveRatPolytope.not_smul_intToRatVec_mem_of_one_lt {d : ℕ} {P : Set (Fin d → ℚ)}
    (hP : IsReflexiveRatPolytope P) {m : Fin d → ℤ} (hm : m ≠ 0) {c : ℚ} (hc : 1 < c) :
    c • intToRatVec d m ∉ P := by
  intro hmem; rcases hP.2.2 with ⟨Adual, hAdual⟩
  have hm_sq_pos : 0 < intToRatVec d m ⬝ᵥ intToRatVec d m := by
    have hex : ∃ i : Fin d, m i ≠ 0 := by by_contra hall; push Not at hall; exact hm (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    exact lt_of_lt_of_le (mul_self_pos.mpr (Int.cast_ne_zero.mpr hi₀))
      (Finset.single_le_sum (f := fun i : Fin d ↦ (m i : ℚ) * (m i : ℚ))
        (fun i _ ↦ mul_self_nonneg (m i : ℚ)) (Finset.mem_univ i₀))
  obtain ⟨ε, hε_pos, hε_mem⟩ := hP.ratPolarDual.2.1 (-intToRatVec d m); rw [hAdual] at hε_mem
  have hlt : intToRatVec d m ⬝ᵥ (ε • (-intToRatVec d m)) < 0 := by
    rw [dotProduct_smul, dotProduct_neg, smul_eq_mul]; nlinarith
  have hex_b : ∃ b ∈ Adual, (m ⬝ᵥ b : ℤ) < 0 := by
    by_contra hnone; push Not at hnone
    refine (not_le_of_gt hlt) (convexHull_min (s := intToRatVec d '' (Adual : Set (Fin d → ℤ)))
      (t := {y : Fin d → ℚ | 0 ≤ intToRatVec d m ⬝ᵥ y}) ?_ ?_ hε_mem)
    · rintro _ ⟨b, hb, rfl⟩; change 0 ≤ intToRatVec d m ⬝ᵥ intToRatVec d b
      rw [dotProduct_intToRatVec]; exact_mod_cast hnone b hb
    · intro y₁ hy₁ y₂ hy₂ a₁ a₂ ha₁ ha₂ _
      simp only [mem_ofPred_eq, dotProduct_add, dotProduct_smul, smul_eq_mul] at hy₁ hy₂ ⊢
      nlinarith
  rcases hex_b with ⟨b, hb, hmb_lt⟩
  have hmb_le : intToRatVec d m ⬝ᵥ intToRatVec d b ≤ -1 := by
    rw [dotProduct_intToRatVec]; exact_mod_cast Int.le_sub_one_of_lt hmb_lt
  have hb_dual : intToRatVec d b ∈ AlgebraicGeometry.ratPolarDual P :=
    hAdual ▸ intToRatVec_mem_ratLatticePolytope hb
  have hge : -1 ≤ (c • intToRatVec d m) ⬝ᵥ intToRatVec d b := hb_dual _ hmem
  rw [smul_dotProduct, smul_eq_mul] at hge; nlinarith

/-- Set-theoretic uniqueness of $0 \in \mathbb{Z}^d$ as the sole lattice point in the radial
interior of any reflexive lattice polytope $P \subseteq \mathbb{Q}^d$. -/
theorem IsReflexiveRatPolytope.radialInterior_intToRatVec_eq_singleton_zero {d : ℕ}
    {P : Set (Fin d → ℚ)} (hP : IsReflexiveRatPolytope P) :
    {m : Fin d → ℤ | ∀ x : Fin d → ℚ, ∃ ε : ℚ, 0 < ε ∧ intToRatVec d m + ε • x ∈ P} = {0} := by
  ext m; simp only [mem_ofPred_eq, mem_singleton_iff]; refine ⟨fun hm ↦ ?_, fun hm x ↦ ?_⟩
  · by_contra hne; obtain ⟨ε, hε_pos, hmem⟩ := hm (intToRatVec d m)
    exact hP.not_smul_intToRatVec_mem_of_one_lt hne (by linarith : (1 : ℚ) < 1 + ε)
      (by rwa [add_smul, one_smul])
  · subst hm; simpa using hP.2.1 x
end RatPolytopes

section LatticeMinkowski
/-- Given $\iota : L \to V$ into a $\mathbb{Q}$-vector space $V$, a finite subset $A \subseteq L$
admits a **nontrivial lattice Minkowski decomposition** if nonempty finite $A_0, A_1 \subseteq L$
with non-singleton rational hulls sum to $\mathrm{conv}_{\mathbb{Q}}(\iota(A))$. -/
def HasNontrivialLatticeMinkowskiDecomp {L V : Type*} [AddCommGroup L] [AddCommGroup V]
    [Module ℚ V] (ι : L →+ V) (A : Finset L) : Prop :=
  ∃ A₀ A₁ : Finset L, A₀.Nonempty ∧ A₁.Nonempty ∧
    ¬ (convexHull ℚ (ι '' (A₀ : Set L))).Subsingleton ∧
    ¬ (convexHull ℚ (ι '' (A₁ : Set L))).Subsingleton ∧
    convexHull ℚ (ι '' (A : Set L)) =
      convexHull ℚ (ι '' (A₀ : Set L)) + convexHull ℚ (ι '' (A₁ : Set L))

/-- Definitional characterization of `HasNontrivialLatticeMinkowskiDecomp`. -/
theorem hasNontrivialLatticeMinkowskiDecomp_def {L V : Type*} [AddCommGroup L] [AddCommGroup V]
    [Module ℚ V] (ι : L →+ V) (A : Finset L) :
    HasNontrivialLatticeMinkowskiDecomp ι A ↔ ∃ A₀ A₁ : Finset L, A₀.Nonempty ∧ A₁.Nonempty ∧
      ¬ (convexHull ℚ (ι '' (A₀ : Set L))).Subsingleton ∧
      ¬ (convexHull ℚ (ι '' (A₁ : Set L))).Subsingleton ∧
      convexHull ℚ (ι '' (A : Set L)) =
        convexHull ℚ (ι '' (A₀ : Set L)) + convexHull ℚ (ι '' (A₁ : Set L)) := Iff.rfl

/-- Unfolding equivalence for `HasNontrivialLatticeMinkowskiDecomp`. -/
@[grind =] theorem hasNontrivialLatticeMinkowskiDecomp_iff {L V : Type*} [AddCommGroup L]
    [AddCommGroup V] [Module ℚ V] {ι : L →+ V} {A : Finset L} :
    HasNontrivialLatticeMinkowskiDecomp ι A ↔ ∃ A₀ A₁ : Finset L, A₀.Nonempty ∧ A₁.Nonempty ∧
      ¬ (convexHull ℚ (ι '' (A₀ : Set L))).Subsingleton ∧
      ¬ (convexHull ℚ (ι '' (A₁ : Set L))).Subsingleton ∧
      convexHull ℚ (ι '' (A : Set L)) =
        convexHull ℚ (ι '' (A₀ : Set L)) + convexHull ℚ (ι '' (A₁ : Set L)) := Iff.rfl

/-- A finite subset $A \subseteq L$ is **lattice Minkowski-indecomposable** along $\iota : L \to V$
if its rational convex hull admits no nontrivial lattice Minkowski decomposition. -/
def IsLatticeMinkowskiIndecomposable {L V : Type*} [AddCommGroup L] [AddCommGroup V]
    [Module ℚ V] (ι : L →+ V) (A : Finset L) : Prop := ¬ HasNontrivialLatticeMinkowskiDecomp ι A

/-- Definitional characterization of `IsLatticeMinkowskiIndecomposable`. -/
theorem isLatticeMinkowskiIndecomposable_def {L V : Type*} [AddCommGroup L] [AddCommGroup V]
    [Module ℚ V] (ι : L →+ V) (A : Finset L) :
    IsLatticeMinkowskiIndecomposable ι A ↔ ¬ HasNontrivialLatticeMinkowskiDecomp ι A := Iff.rfl

/-- Unfolding equivalence for `IsLatticeMinkowskiIndecomposable`. -/
@[grind =] theorem isLatticeMinkowskiIndecomposable_iff {L V : Type*} [AddCommGroup L]
    [AddCommGroup V] [Module ℚ V] {ι : L →+ V} {A : Finset L} :
    IsLatticeMinkowskiIndecomposable ι A ↔ ¬ HasNontrivialLatticeMinkowskiDecomp ι A := Iff.rfl

/-- For injective $\iota : L \hookrightarrow V$, $\mathrm{conv}_{\mathbb{Q}}(\iota(B))$ is
non-singleton iff $|B| \ge 2$. -/
theorem not_subsingleton_convexHull_image_iff_two_le_card {L V : Type*} [AddCommGroup L]
    [AddCommGroup V] [Module ℚ V] {ι : L →+ V} (hι : Function.Injective ι) {B : Finset L} :
    ¬ (convexHull ℚ (ι '' (B : Set L))).Subsingleton ↔ 2 ≤ B.card := by
  classical
  refine ⟨fun hns ↦ ?_, fun hcard hsub ↦ ?_⟩
  · by_contra hlt; apply hns
    have hBsub : (B : Set L).Subsingleton := Finset.card_le_one.mp (by omega)
    rcases (hBsub.image ι).eq_empty_or_singleton with he | ⟨x, hx⟩
    · rw [he, convexHull_empty]; exact subsingleton_empty
    · rw [hx, convexHull_singleton]; exact subsingleton_singleton
  · obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < B.card)
    exact hab (hι (hsub (subset_convexHull ℚ _ ⟨a, ha, rfl⟩) (subset_convexHull ℚ _ ⟨b, hb, rfl⟩)))

/-- Cardinality characterization ($|A_0| \ge 2$, $|A_1| \ge 2$) of nontrivial lattice Minkowski
decompositions along an injective embedding $\iota : L \hookrightarrow V$. -/
theorem hasNontrivialLatticeMinkowskiDecomp_iff_card {L V : Type*} [AddCommGroup L]
    [AddCommGroup V] [Module ℚ V] {ι : L →+ V} (hι : Function.Injective ι) {A : Finset L} :
    HasNontrivialLatticeMinkowskiDecomp ι A ↔ ∃ A₀ A₁ : Finset L, 2 ≤ A₀.card ∧ 2 ≤ A₁.card ∧
      convexHull ℚ (ι '' (A : Set L)) =
        convexHull ℚ (ι '' (A₀ : Set L)) + convexHull ℚ (ι '' (A₁ : Set L)) := by
  rw [hasNontrivialLatticeMinkowskiDecomp_iff]
  refine exists_congr fun A₀ ↦ exists_congr fun A₁ ↦ ?_
  rw [not_subsingleton_convexHull_image_iff_two_le_card hι,
    not_subsingleton_convexHull_image_iff_two_le_card hι]
  exact ⟨fun ⟨_, _, h0, h1, hsum⟩ ↦ ⟨h0, h1, hsum⟩, fun ⟨h0, h1, hsum⟩ ↦
    ⟨Finset.card_pos.mp (by omega), Finset.card_pos.mp (by omega), h0, h1, hsum⟩⟩

/-- Every abelian group admitting an injective additive homomorphism into a $\mathbb{Q}$-vector
space is torsion-free. -/
theorem isAddTorsionFree_of_injective_ratModule {L V : Type*} [AddCommGroup L] [AddCommGroup V]
    [Module ℚ V] {ι : L →+ V} (hι : Function.Injective ι) : IsAddTorsionFree L :=
  ⟨fun n hn _ _ _ hns ↦ hι <| smul_right_injective V (Nat.cast_ne_zero.mpr hn : (n : ℚ) ≠ 0) <| by
    simpa [Nat.cast_smul_eq_nsmul ℚ n] using congrArg ι hns⟩

/-- Finite-subset Minkowski hull additivity over a linearly ordered field $K$. -/
theorem convexHull_finset_add {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommGroup V] [Module K V] [DecidableEq V] (A₀ A₁ : Finset V) :
    convexHull K ((A₀ + A₁ : Finset V) : Set V) =
      convexHull K (A₀ : Set V) + convexHull K (A₁ : Set V) := by
  rw [Finset.coe_add, convexHull_add]

/-- Minkowski hull additivity along any additive homomorphism $\iota : L \to V$. -/
theorem convexHull_image_finset_add {L V : Type*} [AddCommGroup L] [DecidableEq L]
    [AddCommGroup V] [Module ℚ V] (ι : L →+ V) (A₀ A₁ : Finset L) :
    convexHull ℚ (ι '' ((A₀ + A₁ : Finset L) : Set L)) =
      convexHull ℚ (ι '' (A₀ : Set L)) + convexHull ℚ (ι '' (A₁ : Set L)) := by
  rw [Finset.coe_add, image_add ι, convexHull_add]

/-- Minkowski additivity for rational lattice polytopes in $\mathbb{Q}^d$. -/
@[simp, grind =] theorem ratLatticePolytope_add {d : ℕ} (A₀ A₁ : Finset (Fin d → ℤ)) :
    ratLatticePolytope (A₀ + A₁) = ratLatticePolytope A₀ + ratLatticePolytope A₁ := by
  rw [ratLatticePolytope_def, ratLatticePolytope_def, ratLatticePolytope_def,
    convexHull_image_finset_add]
end LatticeMinkowski

end AlgebraicGeometry
