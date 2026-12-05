module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.Block

import PaperLib.Analysis.Matrix.FractionalPower
import PaperLib.Analysis.Matrix.SpectralPseudoinverse
import PaperLib.Optimization.Conic.SymmFrobenius
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Ellitopes, Spectratopes, and Symmetric Matrix Pencils

Bounding sets (`EllitopeBoundingSet`), basic and projected ellitopes (`EllitopeBase`, `Ellitope`),
symmetric matrix pencil operators (`symmPencilEval`, `symmPencilPlus`, `symmPencilDual`), basic
and projected spectratopes (`BasicSpectratope`, `Spectratope`), convexity/compactness/nonempty
interior, and concrete `Fin 2` witnesses (Juditsky & Nemirovski 2020, Ch. 4).
-/

@[expose] public section
noncomputable section
open Filter Matrix Set
open scoped InnerProductSpace Matrix MatrixOrder
namespace Optimization

/-! ### 1. Monotone Compact Convex Bounding Sets and Support Functions -/
/-- A monotone compact convex bounding set `T ⊆ ℝ₊^ι` with nonempty interior. -/
@[ext] structure EllitopeBoundingSet (ι : Type*) [Fintype ι] where
  /-- Underlying subset of `ι → ℝ`. -/ carrier : Set (ι → ℝ)
  /-- Nonnegative coordinates. -/ nonneg : ∀ t ∈ carrier, ∀ k, 0 ≤ t k
  /-- Convexity over `ℝ`. -/ convex : Convex ℝ carrier
  /-- Compactness in `ι → ℝ`. -/ isCompact : IsCompact carrier
  /-- Downward monotonicity. -/ monotone_nonneg :
    ∀ {t' t : ι → ℝ}, (∀ k, 0 ≤ t' k) → (∀ k, t' k ≤ t k) → t ∈ carrier → t' ∈ carrier
  /-- Nonempty interior. -/ interior_nonempty : (interior carrier).Nonempty
namespace EllitopeBoundingSet
/-- Smart constructor building an `EllitopeBoundingSet` from a positive-coordinate point. -/
def ofExistsPos {ι : Type*} [Fintype ι] (carrier : Set (ι → ℝ))
    (nonneg : ∀ t ∈ carrier, ∀ k, 0 ≤ t k) (convex : Convex ℝ carrier)
    (isCompact : IsCompact carrier) (monotone_nonneg : ∀ (t' t : ι → ℝ),
      (∀ k, 0 ≤ t' k) → (∀ k, t' k ≤ t k) → t ∈ carrier → t' ∈ carrier)
    (hex : ∃ t ∈ carrier, ∀ k, 0 < t k) : EllitopeBoundingSet ι :=
  ⟨carrier, nonneg, convex, isCompact, fun h0 hle ht ↦ monotone_nonneg _ _ h0 hle ht,
    let ⟨t, ht, hp⟩ := hex; ⟨fun k ↦ t k / 2, mem_interior.mpr ⟨⋂ k, {u | 0 < u k ∧ u k < t k},
      fun _ hu ↦ monotone_nonneg _ t (fun k ↦ (mem_iInter.mp hu k).1.le)
        (fun k ↦ (mem_iInter.mp hu k).2.le) ht, isOpen_iInter_of_finite fun _ ↦
        (isOpen_lt continuous_const (continuous_apply _)).inter
          (isOpen_lt (continuous_apply _) continuous_const),
      mem_iInter.mpr fun k ↦ ⟨half_pos (hp k), half_lt_self (hp k)⟩⟩⟩⟩

/-- The unit hypercube `[0, 1]^ι` as an `EllitopeBoundingSet`. -/
def unitCube (ι : Type*) [Fintype ι] : EllitopeBoundingSet ι :=
  ofExistsPos {t | ∀ k, 0 ≤ t k ∧ t k ≤ 1} (fun _ ht k ↦ (ht k).1)
    (by simpa [Set.Icc, Pi.le_def, forall_and] using convex_Icc (0 : ι → ℝ) 1)
    (by simpa [Set.Icc, Pi.le_def, forall_and] using isCompact_Icc (a := (0 : ι → ℝ)) (b := 1))
    (fun _ _ h0 hle ht k ↦ ⟨h0 k, (hle k).trans (ht k).2⟩)
    ⟨1, fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ ↦ zero_lt_one⟩

@[simp, grind =] theorem mem_unitCube_iff {ι : Type*} [Fintype ι] {t : ι → ℝ} :
    t ∈ (unitCube ι).carrier ↔ ∀ k, 0 ≤ t k ∧ t k ≤ 1 := .rfl

/-- The nonnegative unit `ℓ¹`-ball `{t ≥ 0 | ∑ k, t k ≤ 1}` as an `EllitopeBoundingSet`. -/
def simplex (ι : Type*) [Fintype ι] : EllitopeBoundingSet ι :=
  ofExistsPos {t | (∀ k, 0 ≤ t k) ∧ ∑ k, t k ≤ 1} (fun _ ht k ↦ ht.1 k)
    (fun _ hx _ hy _ _ ha hb _ ↦ ⟨fun k ↦ add_nonneg (mul_nonneg ha (hx.1 k))
      (mul_nonneg hb (hy.1 k)), by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum]; nlinarith [hx.2, hy.2]⟩)
    (IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)) ((isClosed_le
      continuous_const continuous_id).inter (isClosed_Iic.preimage (by fun_prop :
        Continuous fun t : ι → ℝ ↦ ∑ k, t k))) fun _ ht ↦ ⟨ht.1, fun k ↦
      (Finset.single_le_sum (fun j _ ↦ ht.1 j) (Finset.mem_univ k)).trans ht.2⟩)
    (fun _ _ h0 hle ht ↦ ⟨h0, (Finset.sum_le_sum fun k _ ↦ hle k).trans ht.2⟩)
    ⟨fun _ ↦ 1 / ((Fintype.card ι : ℝ) + 1), ⟨fun _ ↦ by positivity, by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]
      rw [div_le_one (by positivity)]; linarith⟩, fun _ ↦ by positivity⟩

@[simp, grind =] theorem mem_simplex_iff {ι : Type*} [Fintype ι] {t : ι → ℝ} :
    t ∈ (simplex ι).carrier ↔ (∀ k, 0 ≤ t k) ∧ ∑ k, t k ≤ 1 := .rfl
section BoundingSetAPI
variable {ι : Type*} [Fintype ι] (T : EllitopeBoundingSet ι)
@[simp] theorem zero_mem : (0 : ι → ℝ) ∈ T.carrier :=
  let ⟨t, ht⟩ := T.interior_nonempty.mono interior_subset
  T.monotone_nonneg (fun _ ↦ le_rfl) (T.nonneg t ht) ht

/-- Every `EllitopeBoundingSet` contains a point with strictly positive coordinates. -/
theorem exists_forall_pos : ∃ t ∈ T.carrier, ∀ k, 0 < t k :=
  let ⟨t₀, ht₀⟩ := T.interior_nonempty
  let ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ht₀)
  ⟨fun k ↦ t₀ k + r / 2, hb ((dist_pi_lt_iff hr).mpr fun k ↦ by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]; exact half_lt_self hr),
    fun k ↦ by linarith [T.nonneg t₀ (interior_subset ht₀) k, half_pos hr]⟩

/-- Support function `φ_T(μ) = sup_{t ∈ T} μ ⬝ᵥ t` of an `EllitopeBoundingSet`. -/
def supportFun (μ : ι → ℝ) : ℝ := sSup ((fun t ↦ μ ⬝ᵥ t) '' T.carrier)

theorem supportFun_def (μ : ι → ℝ) :
    T.supportFun μ = sSup ((fun t ↦ μ ⬝ᵥ t) '' T.carrier) := rfl

private lemma isCompact_dot (μ : ι → ℝ) : IsCompact ((fun t ↦ μ ⬝ᵥ t) '' T.carrier) :=
  T.isCompact.image (by simp only [dotProduct]; fun_prop)

/-- Dot product `μ ⬝ᵥ t` for `t ∈ T` is bounded above by `T.supportFun μ`. -/
theorem dotProduct_le_supportFun {t : ι → ℝ} (ht : t ∈ T.carrier) (μ : ι → ℝ) :
    μ ⬝ᵥ t ≤ T.supportFun μ := le_csSup (T.isCompact_dot μ).bddAbove ⟨t, ht, rfl⟩

/-- Attainment of `T.supportFun μ` on `T.carrier`. -/
theorem exists_mem_dotProduct_eq_supportFun (μ : ι → ℝ) :
    ∃ t ∈ T.carrier, μ ⬝ᵥ t = T.supportFun μ :=
  (T.isCompact_dot μ).sSup_mem ((T.interior_nonempty.mono interior_subset).image _)

/-- Characterization of upper bounds on `T.supportFun μ`. -/
theorem supportFun_le_iff {μ : ι → ℝ} {c : ℝ} :
    T.supportFun μ ≤ c ↔ ∀ t ∈ T.carrier, μ ⬝ᵥ t ≤ c := by
  rw [supportFun_def, csSup_le_iff (T.isCompact_dot μ).bddAbove
    ((T.interior_nonempty.mono interior_subset).image _), forall_mem_image]

/-- Nonnegativity of `T.supportFun μ`. -/
theorem supportFun_nonneg (μ : ι → ℝ) : 0 ≤ T.supportFun μ := by
  simpa using T.dotProduct_le_supportFun T.zero_mem μ

@[simp] theorem supportFun_zero : T.supportFun 0 = 0 :=
  le_antisymm (T.supportFun_le_iff.mpr fun _ _ ↦ by simp) (T.supportFun_nonneg 0)

/-- Positive homogeneity of `T.supportFun`. -/
theorem supportFun_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (μ : ι → ℝ) :
    T.supportFun (c • μ) = c * T.supportFun μ := le_antisymm (T.supportFun_le_iff.mpr fun t ht ↦ by
  simpa [smul_dotProduct] using mul_le_mul_of_nonneg_left (T.dotProduct_le_supportFun ht μ) hc)
  (let ⟨t, ht, hEq⟩ := T.exists_mem_dotProduct_eq_supportFun μ
  by simpa [smul_dotProduct, hEq] using T.dotProduct_le_supportFun ht (c • μ))

/-- Subadditivity of `T.supportFun`. -/
theorem supportFun_add_le (μ₁ μ₂ : ι → ℝ) :
    T.supportFun (μ₁ + μ₂) ≤ T.supportFun μ₁ + T.supportFun μ₂ :=
  T.supportFun_le_iff.mpr fun _ ht ↦ (add_dotProduct _ _ _).trans_le
    (add_le_add (T.dotProduct_le_supportFun ht μ₁) (T.dotProduct_le_supportFun ht μ₂))

/-- Coordinatewise monotonicity of `T.supportFun`. -/
theorem supportFun_mono {μ₁ μ₂ : ι → ℝ} (h : ∀ k, μ₁ k ≤ μ₂ k) :
    T.supportFun μ₁ ≤ T.supportFun μ₂ := T.supportFun_le_iff.mpr fun t ht ↦
  (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (h k) (T.nonneg t ht k)).trans
    (T.dotProduct_le_supportFun ht μ₂)

/-- Truncating negative entries of `μ` to `0` leaves `T.supportFun` unchanged. -/
theorem supportFun_max_zero (μ : ι → ℝ) :
    T.supportFun (fun k ↦ max (μ k) 0) = T.supportFun μ := by
  refine le_antisymm
    (T.supportFun_le_iff.mpr fun t ht ↦ ?_) (T.supportFun_mono fun _ ↦ le_max_left _ _)
  let t' : ι → ℝ := fun k ↦ if 0 ≤ μ k then t k else 0
  have ht' : t' ∈ T.carrier := T.monotone_nonneg
    (fun k ↦ by dsimp [t']; split_ifs <;> [exact T.nonneg t ht k; exact le_rfl])
    (fun k ↦ by dsimp [t']; split_ifs <;> [exact le_rfl; exact T.nonneg t ht k]) ht
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans_le (T.dotProduct_le_supportFun ht' μ)
  dsimp [t']; split_ifs with hk <;> [rw [max_eq_left hk]; simp [le_of_not_ge hk]]

/-- Continuity (in fact Lipschitz continuity) of `T.supportFun`. -/
theorem continuous_supportFun : Continuous T.supportFun := by
  have hbd (δ : ι → ℝ) : T.supportFun δ ≤ T.supportFun 1 * ‖δ‖ := T.supportFun_le_iff.mpr fun t ht ↦
    (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (norm_le_pi_norm δ k)) (T.nonneg t ht k)).trans (by
      rw [← Finset.mul_sum, mul_comm]; simpa [dotProduct] using
        mul_le_mul_of_nonneg_right (T.dotProduct_le_supportFun ht 1) (norm_nonneg δ))
  let K : NNReal := Real.toNNReal (T.supportFun 1)
  have hK : (K : ℝ) = T.supportFun 1 := Real.coe_toNNReal _ (T.supportFun_nonneg 1)
  refine (LipschitzWith.of_dist_le_mul (K := K) fun ν μ ↦ ?_).continuous
  rw [Real.dist_eq, abs_le, dist_eq_norm, hK]
  have h1 := add_sub_cancel μ ν ▸ T.supportFun_add_le μ (ν - μ)
  have h2 := add_sub_cancel ν μ ▸ T.supportFun_add_le ν (μ - ν)
  exact ⟨by linarith [norm_sub_rev ν μ ▸ hbd (μ - ν)], by linarith [hbd (ν - μ)]⟩

/-- Coercivity of `T.supportFun` on the nonnegative orthant. -/
theorem exists_pos_mul_sum_le_supportFun :
    ∃ r > 0, ∀ μ : ι → ℝ, (∀ k, 0 ≤ μ k) → r * ∑ k, μ k ≤ T.supportFun μ := by
  obtain ⟨t₀, ht₀, hpos⟩ := T.exists_forall_pos; rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨1, zero_lt_one, fun μ _ ↦ by simp [T.supportFun_nonneg μ]⟩
  · refine ⟨Finset.univ.inf' Finset.univ_nonempty t₀, (Finset.lt_inf'_iff _).mpr fun k _ ↦ hpos k,
      fun μ hμ ↦ (Finset.mul_sum ..).trans_le ((Finset.sum_le_sum fun k _ ↦ ?_).trans
        (T.dotProduct_le_supportFun ht₀ μ))⟩
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (Finset.inf'_le t₀ (Finset.mem_univ k)) (hμ k)

/-- **Hahn–Banach membership converse** for `EllitopeBoundingSet`. -/
theorem mem_of_nonneg_of_forall_le_supportFun {u : ι → ℝ} (hu : ∀ k, 0 ≤ u k)
    (hle : ∀ μ : ι → ℝ, (∀ k, 0 ≤ μ k) → μ ⬝ᵥ u ≤ T.supportFun μ) : u ∈ T.carrier := by
  classical
  by_contra hnot
  obtain ⟨f, c, hfc, hcu⟩ := geometric_hahn_banach_closed_point T.convex T.isCompact.isClosed hnot
  let μ : ι → ℝ := fun k ↦ f (Pi.single k 1)
  have hf (x : ι → ℝ) : f x = μ ⬝ᵥ x := by
    conv_lhs => rw [show x = ∑ k, x k • Pi.single k (1 : ℝ) by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
    simp [map_smul, μ, dotProduct, mul_comm]
  have hlt := (T.supportFun_le_iff.mpr fun t ht ↦ hf t ▸ (hfc t ht).le).trans_lt (hf u ▸ hcu)
  have hle_max := (hle (fun k ↦ max (μ k) 0) (fun _ ↦ le_max_right _ _)).trans_eq
    (T.supportFun_max_zero μ)
  simp only [dotProduct] at hlt hle_max
  have hle_u : ∑ k, μ k * u k ≤ ∑ k, max (μ k) 0 * u k :=
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (le_max_left (μ k) 0) (hu k)
  linarith
end BoundingSetAPI
end EllitopeBoundingSet

/-! ### 2. Basic Ellitopes and Ellitopes -/
/-- A basic ellitope `{y ∈ ℝ^n | ∃ t ∈ T, ∀ k, yᵀ Q_k y ≤ t_k}` generated by PSD `Q_k`. -/
@[ext] structure EllitopeBase (n ι : Type*) [Fintype n] [Fintype ι] where
  /-- Bounding set. -/ bound : EllitopeBoundingSet ι
  /-- Quadratic matrices. -/ quad : ι → Matrix n n ℝ
  /-- PSD condition. -/ posSemidef : ∀ k, (quad k).PosSemidef
  /-- Positive-definite sum. -/ sum_posDef : (∑ k, quad k).PosDef

private lemma rayleigh_pos_of_posDef {n : Type*} [Fintype n] {S : Matrix n n ℝ} (hS : S.PosDef) :
    ∃ c > 0, ∀ y : n → ℝ, c * (y ⬝ᵥ y) ≤ y ⬝ᵥ (S *ᵥ y) := by
  classical
  obtain ⟨ω, hω, hpsd⟩ := hS.exists_nonneg_posSemidef_add_smul
    (isHermitian_iff_isSymm.mpr isSymm_one.neg)
  have hsub : ((ω + 1)⁻¹ • ((ω + 1) • S - 1)).PosSemidef := by
    refine (PosSemidef.smul ?_ (by positivity : 0 ≤ (ω + 1)⁻¹))
    convert hpsd.add hS.posSemidef using 1; rw [add_smul, one_smul]; abel
  refine ⟨(ω + 1)⁻¹, by positivity, fun y ↦ ?_⟩
  have h := hsub.dotProduct_mulVec_nonneg y
  rw [star_trivial, smul_sub, smul_smul, inv_mul_cancel₀ (by positivity), one_smul, sub_mulVec,
    smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at h
  exact h

private lemma isCompact_of_isClosed_dotProduct_le {n : Type*} [Fintype n] {S : Matrix n n ℝ}
    (hS : S.PosDef) {A : Set (n → ℝ)} (hAc : IsClosed A) {B : ℝ} (hB : 0 ≤ B)
    (hle : ∀ y ∈ A, y ⬝ᵥ (S *ᵥ y) ≤ B) : IsCompact A := by
  obtain ⟨c, hc, hray⟩ := rayleigh_pos_of_posDef hS; let R := Real.sqrt (B / c)
  refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := -R) (b := R))
    hAc fun y hy i _ ↦ abs_le.mp ?_
  have hsq : y i ^ 2 ≤ R ^ 2 := (Finset.single_le_sum (fun j _ ↦ sq_nonneg (y j))
    (Finset.mem_univ i)).trans ((by simp [dotProduct, sq] : y ⬝ᵥ y = ∑ j, y j ^ 2) ▸
      ((le_div_iff₀' hc).mpr ((hray y).trans (hle y hy))).trans_eq
        (Real.sq_sqrt (div_nonneg hB hc.le)).symm)
  simpa only [R, Real.sqrt_sq (Real.sqrt_nonneg _)] using Real.abs_le_sqrt hsq
namespace EllitopeBase
section BasicEllitopeAPI
variable {n ι : Type*} [Fintype n] [Fintype ι] (Y : EllitopeBase n ι)
/-- Underlying subset `{y ∈ ℝ^n | ∃ t ∈ Y.bound.carrier, ∀ k, y ⬝ᵥ (Y.quad k *ᵥ y) ≤ t k}`. -/
def toSet : Set (n → ℝ) := {y | ∃ t ∈ Y.bound.carrier, ∀ k, y ⬝ᵥ (Y.quad k *ᵥ y) ≤ t k}

@[grind =] theorem mem_toSet_iff {y : n → ℝ} :
    y ∈ Y.toSet ↔ ∃ t ∈ Y.bound.carrier, ∀ k, y ⬝ᵥ (Y.quad k *ᵥ y) ≤ t k := .rfl

@[simp] theorem zero_mem_toSet : (0 : n → ℝ) ∈ Y.toSet := ⟨0, Y.bound.zero_mem, fun _ ↦ by simp⟩

/-- Central symmetry of `Y.toSet`. -/
theorem neg_mem_toSet {y : n → ℝ} (hy : y ∈ Y.toSet) : -y ∈ Y.toSet :=
  let ⟨t, ht, hle⟩ := hy; ⟨t, ht, fun k ↦ by simpa [mulVec_neg, neg_dotProduct] using hle k⟩

/-- Every basic ellitope is convex. -/
theorem convex_toSet : Convex ℝ Y.toSet := fun y₁ ⟨_, ht₁, h₁⟩ y₂ ⟨_, ht₂, h₂⟩ a b ha hb hab ↦
  ⟨_, Y.bound.convex ht₁ ht₂ ha hb hab, fun k ↦ by
    have hQ := Y.posSemidef k
    have h0 : 0 ≤ (y₁ - y₂) ⬝ᵥ (Y.quad k *ᵥ (y₁ - y₂)) := by
      simpa using hQ.dotProduct_mulVec_nonneg (y₁ - y₂)
    have hc : y₂ ⬝ᵥ (Y.quad k *ᵥ y₁) = y₁ ⬝ᵥ (Y.quad k *ᵥ y₂) := by
      rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hQ.isHermitian.isSymm]
    simp only [mulVec_add, mulVec_smul, mulVec_sub, add_dotProduct, dotProduct_add, sub_dotProduct,
      dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hc, Pi.add_apply,
      Pi.smul_apply] at h0 ⊢
    set p := y₁ ⬝ᵥ (Y.quad k *ᵥ y₁); set q := y₁ ⬝ᵥ (Y.quad k *ᵥ y₂)
    set r := y₂ ⬝ᵥ (Y.quad k *ᵥ y₂)
    have hid : a * (a * p + b * q) + b * (a * q + b * r) =
        a * p + b * r - a * b * ((p - q) - (q - r)) := by rw [eq_sub_of_add_eq hab]; ring
    rw [hid]; linarith [mul_le_mul_of_nonneg_left (h₁ k) ha, mul_le_mul_of_nonneg_left (h₂ k) hb,
      mul_nonneg (mul_nonneg ha hb) h0]⟩

/-- Every basic ellitope is compact. -/
theorem isCompact_toSet : IsCompact Y.toSet := by
  refine isCompact_of_isClosed_dotProduct_le Y.sum_posDef ?_ (Y.bound.supportFun_nonneg 1)
    fun y ⟨t, ht, hle⟩ ↦ ?_
  · rw [show Y.toSet = (fun (y : n → ℝ) k ↦ y ⬝ᵥ (Y.quad k *ᵥ y)) ⁻¹' Y.bound.carrier from Set.ext
      fun y ↦ ⟨fun ⟨t, ht, hle⟩ ↦ Y.bound.monotone_nonneg (fun k ↦ by
        simpa using (Y.posSemidef k).dotProduct_mulVec_nonneg y) hle ht,
        fun h ↦ ⟨_, h, fun _ ↦ le_rfl⟩⟩]
    exact Y.bound.isCompact.isClosed.preimage
      (continuous_pi fun _ ↦ by simp only [dotProduct, mulVec]; fun_prop)
  · rw [sum_mulVec, dotProduct_sum]; exact (Finset.sum_le_sum fun k _ ↦ by simpa using hle k).trans
      (Y.bound.dotProduct_le_supportFun ht 1)

/-- The topological interior of every basic ellitope is nonempty. -/
theorem interior_toSet_nonempty : (interior Y.toSet).Nonempty :=
  let ⟨t₀, ht₀, hpos⟩ := Y.bound.exists_forall_pos
  ⟨0, mem_interior.mpr ⟨⋂ k, {y | y ⬝ᵥ (Y.quad k *ᵥ y) < t₀ k},
    fun _ hy ↦ ⟨t₀, ht₀, fun k ↦ (mem_iInter.mp hy k).le⟩, isOpen_iInter_of_finite fun _ ↦
      isOpen_lt (by simp only [dotProduct, mulVec]; fun_prop) continuous_const,
    mem_iInter.mpr fun k ↦ by simpa using hpos k⟩⟩
end BasicEllitopeAPI
end EllitopeBase
/-- An ellitope `X = {P y | y ∈ Y} ⊆ ℝ^m`, defined as the linear image of a `EllitopeBase`. -/
structure Ellitope (m n ι : Type*) [Fintype n] [Fintype ι] where
  /-- Basic ellitope. -/ base : EllitopeBase n ι
  /-- Projection matrix. -/ proj : Matrix m n ℝ

/-- Canonical embedding of a `EllitopeBase` as an `Ellitope` with `proj = 1`. -/
def EllitopeBase.toEllitope {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    (Y : EllitopeBase n ι) : Ellitope n n ι := ⟨Y, 1⟩

@[simp] theorem EllitopeBase.base_toEllitope {n ι : Type*} [Fintype n] [DecidableEq n]
    [Fintype ι] (Y : EllitopeBase n ι) : Y.toEllitope.base = Y := rfl

@[simp] theorem EllitopeBase.proj_toEllitope {n ι : Type*} [Fintype n] [DecidableEq n]
    [Fintype ι] (Y : EllitopeBase n ι) : Y.toEllitope.proj = 1 := rfl
namespace Ellitope
section EllitopeAPI
variable {m n ι : Type*} [Fintype n] [Fintype ι] (X : Ellitope m n ι)
/-- Underlying subset `(fun y ↦ X.proj *ᵥ y) '' X.base.toSet` in `m → ℝ`. -/
def toSet : Set (m → ℝ) := (fun y ↦ X.proj *ᵥ y) '' X.base.toSet

@[grind =] theorem mem_toSet_iff {x : m → ℝ} :
    x ∈ X.toSet ↔ ∃ y ∈ X.base.toSet, X.proj *ᵥ y = x := .rfl

@[simp] theorem toSet_toEllitope [DecidableEq n] (Y : EllitopeBase n ι) :
    Y.toEllitope.toSet = Y.toSet := by ext; simp [toSet]

@[simp] theorem zero_mem_toSet : (0 : m → ℝ) ∈ X.toSet := ⟨0, X.base.zero_mem_toSet, by simp⟩

/-- Central symmetry of `X.toSet`. -/
theorem neg_mem_toSet {x : m → ℝ} (hx : x ∈ X.toSet) : -x ∈ X.toSet :=
  let ⟨y, hy, hEq⟩ := hx; ⟨-y, X.base.neg_mem_toSet hy, by simp only [mulVec_neg, hEq]⟩

/-- Every ellitope is convex. -/
theorem convex_toSet : Convex ℝ X.toSet :=
  X.base.convex_toSet.linear_image (Matrix.mulVecLin X.proj)

/-- Every ellitope is compact. -/
theorem isCompact_toSet : IsCompact X.toSet :=
  X.base.isCompact_toSet.image (continuous_pi fun _ ↦ by simp only [mulVec, dotProduct]; fun_prop)
end EllitopeAPI
end Ellitope

/-! ### 3. Symmetric Matrix Pencils, Basic Spectratopes, and Spectratopes -/
section PencilOperators
private lemma posSemidefRpow_half_mul_self {d : Type*} [Fintype d] [DecidableEq d]
    {Y : Matrix d d ℝ} (hY : Y.PosSemidef) :
    Matrix.posSemidefRpow (1 / 2) Y * Matrix.posSemidefRpow (1 / 2) Y = Y := by
  rw [Matrix.posSemidefRpow_mul_posSemidefRpow hY (1 / 2) (1 / 2),
    show (1 / 2 : ℝ) + 1 / 2 = 1 by ring, Matrix.posSemidefRpow_one hY.isHermitian]
section Eval
variable {N d : Type*} [Fintype N]
/-- Linear symmetric matrix pencil evaluation `S[y] = ∑ j, y j • S j`. -/
def symmPencilEval (S : N → Matrix d d ℝ) (y : N → ℝ) : Matrix d d ℝ := ∑ j, y j • S j

theorem symmPencilEval_def (S : N → Matrix d d ℝ) (y : N → ℝ) :
    symmPencilEval S y = ∑ j, y j • S j := rfl

@[simp, grind =] theorem symmPencilEval_apply (S : N → Matrix d d ℝ) (y : N → ℝ) (a b : d) :
    symmPencilEval S y a b = ∑ j, y j * S j a b := by simp [symmPencilEval, Matrix.sum_apply]

/-- Symmetry of `symmPencilEval S y` when each `S j` is symmetric. -/
theorem isSymm_symmPencilEval {S : N → Matrix d d ℝ} (hS : ∀ j, (S j).IsSymm) (y : N → ℝ) :
    (symmPencilEval S y).IsSymm := by ext a b; simp [symmPencilEval_apply, (hS _).apply a b]
end Eval
section Plus
variable {N d : Type*} [Fintype N] [Fintype d]
/-- Lifted quadratic pencil operator `S^+[Y] = ∑ i, ∑ j, Y i j • (S i * S j)`. -/
def symmPencilPlus (S : N → Matrix d d ℝ) (Y : Matrix N N ℝ) : Matrix d d ℝ :=
  ∑ i, ∑ j, Y i j • (S i * S j)

theorem symmPencilPlus_def (S : N → Matrix d d ℝ) (Y : Matrix N N ℝ) :
    symmPencilPlus S Y = ∑ i, ∑ j, Y i j • (S i * S j) := rfl

@[simp, grind =] theorem symmPencilPlus_apply (S : N → Matrix d d ℝ) (Y : Matrix N N ℝ) (a b : d) :
    symmPencilPlus S Y a b = ∑ i, ∑ j, Y i j * (S i * S j) a b := by
  simp [symmPencilPlus, Matrix.sum_apply]

/-- Rank-one identity `S^+[y yᵀ] = S[y]^2`. -/
theorem symmPencilPlus_vecMulVec (S : N → Matrix d d ℝ) (y : N → ℝ) :
    symmPencilPlus S (Matrix.vecMulVec y y) = symmPencilEval S y * symmPencilEval S y := by
  ext a b; simp only [symmPencilPlus_apply, vecMulVec_apply, Matrix.mul_apply, symmPencilEval_apply]
  calc ∑ i, ∑ j, y i * y j * ∑ c, S i a c * S j c b
      = ∑ i, ∑ j, ∑ c, y i * S i a c * (y j * S j c b) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by ring
    _ = ∑ i, ∑ c, ∑ j, y i * S i a c * (y j * S j c b) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ c, ∑ i, ∑ j, y i * S i a c * (y j * S j c b) := Finset.sum_comm
    _ = ∑ c, (∑ i, y i * S i a c) * ∑ j, y j * S j c b := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]

/-- Gram factorization identity `S^+[R Rᵀ] = ∑ m, S[R_{·, m}]^2`. -/
theorem symmPencilPlus_mul_transpose {K : Type*} [Fintype K] (S : N → Matrix d d ℝ)
    (R : Matrix N K ℝ) : symmPencilPlus S (R * Rᵀ) =
      ∑ m : K, symmPencilEval S (fun i ↦ R i m) * symmPencilEval S (fun i ↦ R i m) := by
  simp_rw [← symmPencilPlus_vecMulVec]; ext a b
  simp only [symmPencilPlus_apply, Matrix.mul_apply, transpose_apply, Matrix.sum_apply,
    vecMulVec_apply, Finset.sum_mul]
  exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

/-- Positive semidefiniteness of `symmPencilPlus S Y` for symmetric `S` and PSD `Y`. -/
theorem posSemidef_symmPencilPlus {S : N → Matrix d d ℝ} (hS : ∀ i, (S i).IsSymm)
    {Y : Matrix N N ℝ} (hY : Y.PosSemidef) : (symmPencilPlus S Y).PosSemidef := by
  classical
  have hR : Matrix.posSemidefRpow (1 / 2) Y * (Matrix.posSemidefRpow (1 / 2) Y)ᵀ = Y := by
    rw [(Matrix.isSymm_posSemidefRpow (1 / 2) Y).eq, posSemidefRpow_half_mul_self hY]
  rw [← hR, symmPencilPlus_mul_transpose]; refine posSemidef_sum Finset.univ fun m _ ↦ ?_
  nth_rw 1 [← (isHermitian_iff_isSymm.mpr (isSymm_symmPencilEval hS _)).eq]
  exact posSemidef_conjTranspose_mul_self _
end Plus
section Dual
variable {N d : Type*} [Fintype d]
/-- Trace-adjoint pencil operator `(S^{+,*}[V])_{i j} = Tr(V S_i S_j)`. -/
def symmPencilDual (S : N → Matrix d d ℝ) (V : Matrix d d ℝ) : Matrix N N ℝ :=
  Matrix.of fun i j ↦ (V * S i * S j).trace

theorem symmPencilDual_def (S : N → Matrix d d ℝ) (V : Matrix d d ℝ) :
    symmPencilDual S V = Matrix.of fun i j ↦ (V * S i * S j).trace := rfl

@[simp, grind =] theorem symmPencilDual_apply (S : N → Matrix d d ℝ) (V : Matrix d d ℝ) (i j : N) :
    symmPencilDual S V i j = (V * S i * S j).trace := rfl

/-- Symmetry of `symmPencilDual S V` for symmetric `S` and `V`. -/
theorem isSymm_symmPencilDual {S : N → Matrix d d ℝ} (hS : ∀ i, (S i).IsSymm) {V : Matrix d d ℝ}
    (hV : V.IsSymm) : (symmPencilDual S V).IsSymm := by
  ext i j; simp only [transpose_apply, symmPencilDual_apply]
  rw [← trace_transpose (V * S j * S i), transpose_mul, transpose_mul, (hS i).eq, (hS j).eq,
    hV.eq, ← Matrix.mul_assoc, trace_mul_comm (S i * S j) V, Matrix.mul_assoc]

/-- Exact trace-adjoint identity `Tr(V S^+[Y]) = Tr(S^{+,*}[V] Y)` for symmetric `S` and `V`. -/
theorem trace_mul_symmPencilPlus [Fintype N] {S : N → Matrix d d ℝ} (hS : ∀ i, (S i).IsSymm)
    {V : Matrix d d ℝ} (hV : V.IsSymm) (Y : Matrix N N ℝ) :
    (V * symmPencilPlus S Y).trace = (symmPencilDual S V * Y).trace := by
  rw [show (V * symmPencilPlus S Y).trace = ∑ i, ∑ j, Y i j * symmPencilDual S V i j by simp
    [symmPencilPlus, Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, ← Matrix.mul_assoc],
    Finset.sum_comm]; simp only [Matrix.trace, diag_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
    rw [(isSymm_symmPencilDual hS hV).apply i j, mul_comm]

/-- Quadratic evaluation `yᵀ S^{+,*}[V] y = Tr(V S[y]^2)` for symmetric `S` and `V`. -/
theorem dotProduct_symmPencilDual_mulVec [Fintype N] {S : N → Matrix d d ℝ}
    (hS : ∀ i, (S i).IsSymm) {V : Matrix d d ℝ} (hV : V.IsSymm) (y : N → ℝ) :
    y ⬝ᵥ (symmPencilDual S V *ᵥ y) = (V * (symmPencilEval S y * symmPencilEval S y)).trace := by
  rw [← symmPencilPlus_vecMulVec, trace_mul_symmPencilPlus hS hV]
  simp only [dotProduct, mulVec, Matrix.trace, diag_apply, Matrix.mul_apply, vecMulVec_apply,
    Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Positive semidefiniteness of `symmPencilDual S V` for symmetric `S` and PSD `V`. -/
theorem posSemidef_symmPencilDual [Finite N] {S : N → Matrix d d ℝ} (hS : ∀ i, (S i).IsSymm)
    {V : Matrix d d ℝ} (hV : V.PosSemidef) : (symmPencilDual S V).PosSemidef := by
  cases nonempty_fintype N; refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (isSymm_symmPencilDual hS hV.isHermitian.isSymm)) fun y ↦ ?_
  rw [star_trivial, dotProduct_symmPencilDual_mulVec hS hV.isHermitian.isSymm]
  nth_rw 1 [← (isHermitian_iff_isSymm.mpr (isSymm_symmPencilEval hS y)).eq]
  exact hV.trace_mul_nonneg (posSemidef_conjTranspose_mul_self _)

/-- Schur-complement equivalence `[[s I, M], [M, I]] ⪰ 0 ↔ M^2 ≤ s I` for symmetric `M`. -/
theorem posSemidef_fromBlocks_smul_one_iff [DecidableEq d] {M : Matrix d d ℝ} (hM : M.IsSymm)
    (s : ℝ) : (Matrix.fromBlocks (s • (1 : Matrix d d ℝ)) M M (1 : Matrix d d ℝ)).PosSemidef ↔
      M * M ≤ s • (1 : Matrix d d ℝ) := by
  let _ : Invertible (1 : Matrix d d ℝ) := invertibleOne
  have hMH : Mᴴ = M := isHermitian_iff_isSymm.mpr hM
  rw [show Matrix.fromBlocks (s • (1 : Matrix d d ℝ)) M M 1 = Matrix.fromBlocks (s • 1) M Mᴴ 1 by
    rw [hMH], PosDef.one.fromBlocks₂₂ (s • 1) M, inv_one, Matrix.mul_one, hMH, Matrix.le_iff]
end Dual
end PencilOperators
/-- A basic spectratope `{y ∈ ℝ^N | ∃ t ∈ T, ∀ k, S_k[y]^2 ≤ t_k I}` with trivial common ker. -/
structure BasicSpectratope (N ι : Type*) (f : ι → Type*) [Fintype N]
    [Fintype ι] [∀ k, Fintype (f k)] [∀ k, DecidableEq (f k)] where
  /-- Bounding set. -/ bound : EllitopeBoundingSet ι
  /-- Symmetric pencils. -/ pencil : ∀ k : ι, N → Matrix (f k) (f k) ℝ
  /-- Generator symmetry. -/ isSymm : ∀ k j, (pencil k j).IsSymm
  /-- Trivial common kernel. -/
  ker_trivial : ∀ y : N → ℝ, y ≠ 0 → ∃ k, symmPencilEval (pencil k) y ≠ 0
namespace BasicSpectratope
section BasicSpectratopeAPI
open scoped Matrix.Norms.L2Operator
variable {N ι : Type*} {f : ι → Type*} [Fintype N] [Fintype ι]
  [∀ k, Fintype (f k)] [∀ k, DecidableEq (f k)] (Y : BasicSpectratope N ι f)
/-- Positive definiteness of `∑ k, symmPencilDual (Y.pencil k) 1` from `Y.ker_trivial`. -/
theorem sum_symmPencilDual_one_posDef : (∑ k, symmPencilDual (Y.pencil k) 1).PosDef := by
  have hpsd (k : ι) := posSemidef_symmPencilDual (Y.isSymm k) PosDef.one.posSemidef
  refine PosDef.of_dotProduct_mulVec_pos
    (posSemidef_sum Finset.univ fun k _ ↦ hpsd k).isHermitian fun y hy ↦ ?_
  rw [star_trivial, sum_mulVec, dotProduct_sum]; obtain ⟨k₀, hk₀⟩ := Y.ker_trivial y hy
  obtain ⟨a₀, b₀, hab₀⟩ : ∃ a b : f k₀, symmPencilEval (Y.pencil k₀) y a b ≠ 0 := by
    by_contra! hall; exact hk₀ (Matrix.ext hall)
  refine Finset.sum_pos' (fun k _ ↦ by simpa using (hpsd k).dotProduct_mulVec_nonneg y)
    ⟨k₀, Finset.mem_univ k₀, ?_⟩
  rw [dotProduct_symmPencilDual_mulVec (Y.isSymm k₀) isSymm_one, Matrix.one_mul,
    show (symmPencilEval (Y.pencil k₀) y * symmPencilEval (Y.pencil k₀) y).trace =
      ∑ a, ∑ b, (symmPencilEval (Y.pencil k₀) y a b) ^ 2 by
        simp only [Matrix.trace, diag_apply, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
          rw [(isSymm_symmPencilEval (Y.isSymm k₀) y).apply b a, sq]]
  exact Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ⟨a₀, Finset.mem_univ _,
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨b₀, Finset.mem_univ _, sq_pos_of_ne_zero hab₀⟩⟩

/-- Underlying subset `{y ∈ ℝ^N | ∃ t ∈ T, ∀ k, S_k[y]^2 ≤ t_k • 1}`. -/
def toSet : Set (N → ℝ) := {y | ∃ t ∈ Y.bound.carrier,
  ∀ k, symmPencilEval (Y.pencil k) y * symmPencilEval (Y.pencil k) y ≤ t k • 1}

@[grind =] theorem mem_toSet_iff {y : N → ℝ} : y ∈ Y.toSet ↔ ∃ t ∈ Y.bound.carrier,
    ∀ k, symmPencilEval (Y.pencil k) y * symmPencilEval (Y.pencil k) y ≤ t k • 1 := .rfl

private lemma symm_mul_self_le_smul_one_iff {d : Type*} [Fintype d] [DecidableEq d]
    {M : Matrix d d ℝ} (hM : M.IsSymm) {r : ℝ} (hr : 0 ≤ r) :
    M * M ≤ r • (1 : Matrix d d ℝ) ↔ ‖M‖ ≤ Real.sqrt r := by
  let hMH : M.IsHermitian := isHermitian_iff_isSymm.mpr hM
  let U : Matrix d d ℝ := hMH.eigenvectorUnitary
  let lam : d → ℝ := hMH.eigenvalues
  let Φ := Unitary.conjStarAlgAut ℝ (Matrix d d ℝ) hMH.eigenvectorUnitary
  have hsp : M = Φ (diagonal lam) := by
    simpa [Φ, lam, RCLike.ofReal_real_eq_id] using hMH.spectral_theorem
  have hUhU : Uᴴ * U = 1 := by simpa [U, star_eq_conjTranspose] using hMH.eigenvectorUnitary.2.1
  have hdiff : r • (1 : Matrix d d ℝ) - M * M = Φ (diagonal (fun i ↦ r - lam i ^ 2)) := by
    rw [hsp, ← map_mul, diagonal_mul_diagonal, ← map_one Φ, ← map_smul Φ, ← map_sub Φ]
    congr 1; ext i j; by_cases hij : i = j <;> simp [hij, sq]
  have hpsd_iff : (r • (1 : Matrix d d ℝ) - M * M).PosSemidef ↔ ∀ i, lam i ^ 2 ≤ r := by
    rw [hdiff]; constructor
    · intro h
      have hdiag : (diagonal (fun i ↦ r - lam i ^ 2)).PosSemidef := by
        have h1 := h.conjTranspose_mul_mul_same U
        have heq : Uᴴ * Φ (diagonal (fun i ↦ r - lam i ^ 2)) * U =
            diagonal (fun i ↦ r - lam i ^ 2) := by
          simp only [Φ, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
          change Uᴴ * (U * diagonal (fun i ↦ r - lam i ^ 2) * Uᴴ) * U = _
          rw [← Matrix.mul_assoc Uᴴ (U * _) Uᴴ, ← Matrix.mul_assoc Uᴴ U, hUhU, Matrix.one_mul,
            Matrix.mul_assoc _ Uᴴ U, hUhU, Matrix.mul_one]
        exact heq ▸ h1
      exact fun i ↦ sub_nonneg.mp (posSemidef_diagonal_iff.mp hdiag i)
    · intro h
      simpa [Φ, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
        (posSemidef_diagonal_iff.mpr fun i ↦ sub_nonneg.mpr (h i)).mul_mul_conjTranspose_same U
  rw [Matrix.le_iff, hpsd_iff, hMH.l2_opNorm_eq_norm_eigenvalues,
    pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg r)]
  refine forall_congr' fun i ↦ ?_
  rw [Real.norm_eq_abs, Real.le_sqrt (abs_nonneg _) hr, sq_abs]

private lemma mem_toSet_iff_opNorm_sq {y : N → ℝ} :
    y ∈ Y.toSet ↔ (fun k ↦ ‖symmPencilEval (Y.pencil k) y‖ ^ 2) ∈ Y.bound.carrier := by
  refine ⟨fun ⟨t, ht, hle⟩ ↦ Y.bound.monotone_nonneg (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) ht,
    fun h ↦ ⟨_, h, fun k ↦ (symm_mul_self_le_smul_one_iff
      (isSymm_symmPencilEval (Y.isSymm k) y) (sq_nonneg _)).mpr (Real.le_sqrt_of_sq_le le_rfl)⟩⟩
  have h1 := (symm_mul_self_le_smul_one_iff
    (isSymm_symmPencilEval (Y.isSymm k) y) (Y.bound.nonneg t ht k)).mp (hle k)
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (Real.sq_sqrt (Y.bound.nonneg t ht k))

@[simp] theorem zero_mem_toSet : (0 : N → ℝ) ∈ Y.toSet :=
  ⟨0, Y.bound.zero_mem, fun _ ↦ by simp [symmPencilEval]⟩

/-- Central symmetry of `Y.toSet`. -/
theorem neg_mem_toSet {y : N → ℝ} (hy : y ∈ Y.toSet) : -y ∈ Y.toSet := let ⟨t, ht, hle⟩ := hy
  ⟨t, ht, fun k ↦ by simpa [symmPencilEval, Finset.sum_neg_distrib] using hle k⟩

/-- Every basic spectratope is convex. -/
theorem convex_toSet : Convex ℝ Y.toSet := by
  rintro y₁ ⟨t₁, ht₁, h₁⟩ y₂ ⟨t₂, ht₂, h₂⟩ a b ha hb hab
  refine ⟨a • t₁ + b • t₂, Y.bound.convex ht₁ ht₂ ha hb hab, fun k ↦ ?_⟩
  rw [← posSemidef_fromBlocks_smul_one_iff (isSymm_symmPencilEval (Y.isSymm k) _)]
  convert (((posSemidef_fromBlocks_smul_one_iff (isSymm_symmPencilEval (Y.isSymm k) y₁) _).mpr
    (h₁ k)).smul ha).add (((posSemidef_fromBlocks_smul_one_iff
      (isSymm_symmPencilEval (Y.isSymm k) y₂) _).mpr (h₂ k)).smul hb) using 1
  rw [show symmPencilEval (Y.pencil k) (a • y₁ + b • y₂) = a • symmPencilEval (Y.pencil k) y₁ +
    b • symmPencilEval (Y.pencil k) y₂ by ext; simp [Finset.sum_add_distrib, Finset.mul_sum,
      add_mul, mul_assoc], fromBlocks_smul, fromBlocks_smul, fromBlocks_add, ← add_smul, hab,
    one_smul]; simp [Pi.add_apply, Pi.smul_apply, add_smul, smul_smul]

/-- Every basic spectratope is compact. -/
theorem isCompact_toSet : IsCompact Y.toSet := by
  refine isCompact_of_isClosed_dotProduct_le Y.sum_symmPencilDual_one_posDef ?_
    (Y.bound.supportFun_nonneg (fun k ↦ (Fintype.card (f k) : ℝ))) fun y ⟨t, ht, hle⟩ ↦ ?_
  · rw [show Y.toSet = (fun (y : N → ℝ) k ↦ ‖symmPencilEval (Y.pencil k) y‖ ^ 2) ⁻¹' Y.bound.carrier
      from Set.ext fun _ ↦ Y.mem_toSet_iff_opNorm_sq]
    exact Y.bound.isCompact.isClosed.preimage
      (continuous_pi fun _ ↦ by simp only [symmPencilEval_def]; fun_prop)
  · rw [sum_mulVec, dotProduct_sum]; refine (Finset.sum_le_sum fun k _ ↦ ?_).trans
      (Y.bound.dotProduct_le_supportFun ht (fun k ↦ (Fintype.card (f k) : ℝ)))
    rw [dotProduct_symmPencilDual_mulVec (Y.isSymm k) isSymm_one, Matrix.one_mul]
    have hnn := (Matrix.le_iff.mp (hle k)).trace_nonneg
    rw [trace_sub, trace_smul, trace_one, smul_eq_mul, sub_nonneg] at hnn; linarith

/-- The topological interior of every basic spectratope is nonempty. -/
theorem interior_toSet_nonempty : (interior Y.toSet).Nonempty :=
  let ⟨t₀, ht₀, hpos⟩ := Y.bound.exists_forall_pos
  ⟨0, mem_interior.mpr ⟨⋂ k, {y | ‖symmPencilEval (Y.pencil k) y‖ ^ 2 < t₀ k},
    fun _ hy ↦ Y.mem_toSet_iff_opNorm_sq.mpr (Y.bound.monotone_nonneg (fun _ ↦ sq_nonneg _)
      (fun k ↦ (mem_iInter.mp hy k).le) ht₀), isOpen_iInter_of_finite fun _ ↦ isOpen_lt
      (by simp only [symmPencilEval_def]; fun_prop) continuous_const,
    mem_iInter.mpr fun k ↦ by simpa [symmPencilEval] using hpos k⟩⟩
end BasicSpectratopeAPI
end BasicSpectratope
/-- A spectratope `X = {P y | y ∈ Y} ⊆ ℝ^m`, defined as the linear image of a `BasicSpectratope`. -/
structure Spectratope (m N ι : Type*) (f : ι → Type*) [Fintype N]
    [Fintype ι] [∀ k, Fintype (f k)] [∀ k, DecidableEq (f k)] where
  /-- Basic spectratope. -/ base : BasicSpectratope N ι f
  /-- Projection matrix. -/ proj : Matrix m N ℝ

/-- Canonical embedding of a `BasicSpectratope` as a `Spectratope` with identity projection. -/
def BasicSpectratope.toSpectratope {N ι : Type*} {f : ι → Type*} [Fintype N] [DecidableEq N]
    [Fintype ι] [∀ k, Fintype (f k)] [∀ k, DecidableEq (f k)]
    (Y : BasicSpectratope N ι f) : Spectratope N N ι f := ⟨Y, 1⟩

@[simp] theorem BasicSpectratope.base_toSpectratope {N ι : Type*} {f : ι → Type*} [Fintype N]
    [DecidableEq N] [Fintype ι] [∀ k, Fintype (f k)] [∀ k, DecidableEq (f k)]
    (Y : BasicSpectratope N ι f) : Y.toSpectratope.base = Y := rfl

@[simp] theorem BasicSpectratope.proj_toSpectratope {N ι : Type*} {f : ι → Type*} [Fintype N]
    [DecidableEq N] [Fintype ι] [∀ k, Fintype (f k)] [∀ k, DecidableEq (f k)]
    (Y : BasicSpectratope N ι f) : Y.toSpectratope.proj = 1 := rfl
namespace Spectratope
section SpectratopeAPI
variable {m N ι : Type*} {f : ι → Type*} [Fintype N] [Fintype ι]
  [∀ k, Fintype (f k)] [∀ k, DecidableEq (f k)] (X : Spectratope m N ι f)
/-- Underlying subset `(fun y ↦ X.proj *ᵥ y) '' X.base.toSet` in `m → ℝ`. -/
def toSet : Set (m → ℝ) := (fun y ↦ X.proj *ᵥ y) '' X.base.toSet

@[grind =] theorem mem_toSet_iff {x : m → ℝ} :
    x ∈ X.toSet ↔ ∃ y ∈ X.base.toSet, X.proj *ᵥ y = x := .rfl

@[simp] theorem toSet_toSpectratope [DecidableEq N] (Y : BasicSpectratope N ι f) :
    Y.toSpectratope.toSet = Y.toSet := by ext; simp [toSet, BasicSpectratope.toSpectratope]

@[simp] theorem zero_mem_toSet : (0 : m → ℝ) ∈ X.toSet := ⟨0, X.base.zero_mem_toSet, by simp⟩

/-- Central symmetry of `X.toSet`. -/
theorem neg_mem_toSet {x : m → ℝ} (hx : x ∈ X.toSet) : -x ∈ X.toSet :=
  let ⟨y, hy, hEq⟩ := hx; ⟨-y, X.base.neg_mem_toSet hy, by simp only [mulVec_neg, hEq]⟩

/-- Every spectratope is convex. -/
theorem convex_toSet : Convex ℝ X.toSet :=
  X.base.convex_toSet.linear_image (Matrix.mulVecLin X.proj)

/-- Every spectratope is compact. -/
theorem isCompact_toSet : IsCompact X.toSet :=
  X.base.isCompact_toSet.image (continuous_pi fun _ ↦ by simp only [mulVec, dotProduct]; fun_prop)
end SpectratopeAPI
end Spectratope

/-! ### 4. Concrete `Fin 2` Ellitope and Spectratope Witnesses -/
section Witnesses
/-- The planar unit square `[-1, 1]^2` realized as a `EllitopeBase`. -/
def unitSquareBasicEllitope : EllitopeBase (Fin 2) (Fin 2) where
  bound := EllitopeBoundingSet.unitCube (Fin 2)
  quad := fun k ↦ Matrix.of fun i j ↦ if i = k ∧ j = k then 1 else 0
  posSemidef := fun k ↦ PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (by ext; simp [and_comm])) fun _ ↦ by
      simp only [dotProduct, mulVec, Matrix.of_apply, Fin.sum_univ_two]
      fin_cases k <;> simp <;> nlinarith
  sum_posDef := by
    rw [show (∑ k : Fin 2, Matrix.of fun i j : Fin 2 ↦ if i = k ∧ j = k then (1 : ℝ) else 0) = 1 by
      ext i j; fin_cases i <;> fin_cases j <;> simp]; exact PosDef.one

@[simp] theorem unitSquareBasicEllitope_bound :
    unitSquareBasicEllitope.bound = EllitopeBoundingSet.unitCube (Fin 2) := rfl

@[simp] theorem unitSquareBasicEllitope_quad (k i j : Fin 2) :
    unitSquareBasicEllitope.quad k i j = if i = k ∧ j = k then 1 else 0 := rfl

/-- Membership characterization `y ∈ unitSquareBasicEllitope.toSet ↔ ∀ k, |y k| ≤ 1`. -/
theorem mem_unitSquareBasicEllitope_iff (y : Fin 2 → ℝ) :
    y ∈ unitSquareBasicEllitope.toSet ↔ ∀ k : Fin 2, |y k| ≤ 1 := by
  simp only [EllitopeBase.mem_toSet_iff, EllitopeBoundingSet.mem_unitCube_iff,
    unitSquareBasicEllitope, dotProduct, mulVec, Matrix.of_apply, Fin.sum_univ_two]
  refine ⟨fun ⟨t, ht, hle⟩ k ↦ ?_,
    fun hall ↦ ⟨fun _ ↦ 1, fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun k ↦ ?_⟩⟩
  · have hk := hle k; fin_cases k <;> simp at hk ⊢ <;> [have := (ht 0).2; have := (ht 1).2] <;>
      nlinarith [sq_abs (y 0), sq_abs (y 1), abs_nonneg (y 0), abs_nonneg (y 1)]
  · fin_cases k <;> simp <;> [have := hall 0; have := hall 1] <;>
      nlinarith [sq_abs (y 0), sq_abs (y 1), abs_nonneg (y 0), abs_nonneg (y 1)]

/-- The `2 × 2` spectral-norm unit ball realized via the Jordan–Wielandt symmetric pencil. -/
def spectralBallBasicSpectratope :
    BasicSpectratope (Fin 2 × Fin 2) (Fin 1) (fun _ ↦ Fin 2 ⊕ Fin 2) where
  bound := EllitopeBoundingSet.unitCube (Fin 1)
  pencil := fun _ e ↦ Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℝ)
    (Matrix.of fun i j ↦ if i = e.1 ∧ j = e.2 then 1 else 0)
    (Matrix.of fun i j ↦ if i = e.2 ∧ j = e.1 then 1 else 0) 0
  isSymm := fun _ _ ↦ Matrix.IsSymm.fromBlocks isSymm_zero (by ext; simp [and_comm]) isSymm_zero
  ker_trivial := fun _ hw ↦ ⟨0, fun h0 ↦ hw (funext fun ⟨i, j⟩ ↦ by
    have h := congr_fun (congr_fun h0 (Sum.inl i)) (Sum.inr j)
    fin_cases i <;> fin_cases j <;>
      simpa [symmPencilEval, Fintype.sum_prod_type, Fin.sum_univ_two] using h)⟩

/-- Membership characterization of the `2 × 2` spectral-norm unit ball spectratope. -/
theorem mem_spectralBallBasicSpectratope_iff (w : Fin 2 × Fin 2 → ℝ) :
    let W : Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦ w (i, j)
    w ∈ spectralBallBasicSpectratope.toSet ↔ W * Wᵀ ≤ 1 ∧ Wᵀ * W ≤ 1 := by
  intro W
  have heval : symmPencilEval (spectralBallBasicSpectratope.pencil 0) w =
      Matrix.fromBlocks 0 W Wᵀ 0 := by
    ext i j; cases i <;> cases j <;> rename_i a b <;> fin_cases a <;> fin_cases b <;>
      simp [symmPencilEval, spectralBallBasicSpectratope, Fintype.sum_prod_type,
        Fin.sum_univ_two, W] <;> rfl
  have hsub : (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) -
      Matrix.fromBlocks (W * Wᵀ) 0 0 (Wᵀ * W) =
      Matrix.fromBlocks (1 - W * Wᵀ) 0 0 (1 - Wᵀ * W) := by
    ext i j; cases i <;> cases j <;> simp [Matrix.one_apply]
  simp only [BasicSpectratope.mem_toSet_iff, spectralBallBasicSpectratope,
    EllitopeBoundingSet.mem_unitCube_iff, Fin.forall_fin_one]
  rw [show symmPencilEval (fun e : Fin 2 × Fin 2 ↦ Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℝ)
      (Matrix.of fun i j ↦ if i = e.1 ∧ j = e.2 then (1 : ℝ) else 0)
      (Matrix.of fun i j ↦ if i = e.2 ∧ j = e.1 then (1 : ℝ) else 0) 0) w =
      Matrix.fromBlocks 0 W Wᵀ 0 from heval, fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  refine ⟨fun ⟨t, ht, hle⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩⟩
  · have ht1 : t 0 • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) ≤ 1 :=
      Matrix.le_iff.mpr (by
        rw [show (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) - t 0 • 1 = (1 - t 0) • 1 by
          rw [sub_smul, one_smul]]
        exact PosDef.one.posSemidef.smul (sub_nonneg.mpr ht.2))
    have h1 := hle.trans ht1
    rwa [Matrix.le_iff, hsub, Matrix.posSemidef_fromBlocks_zero_iff, ← Matrix.le_iff,
      ← Matrix.le_iff] at h1
  · rwa [Pi.one_apply, one_smul, Matrix.le_iff, hsub, Matrix.posSemidef_fromBlocks_zero_iff,
      ← Matrix.le_iff, ← Matrix.le_iff]
end Witnesses
end Optimization
