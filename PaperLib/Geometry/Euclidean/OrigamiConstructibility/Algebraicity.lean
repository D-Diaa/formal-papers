module

public import PaperLib.Geometry.Euclidean.OrigamiConstructibility.Defs
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Algebraic.Defs

import PaperLib.Geometry.Euclidean.OrigamiConstructibility.Subfield
import Mathlib.Basic.Complex.Basic
import Mathlib.FieldTheory.IntermediateField.Algebraic

/-!
# Alperin's Origami Algebraicity Theorem (`2^a * 3^b`) and O6 Sharpness (`Algebraicity`)

Alperin's cubic-tower algebraicity theorem for Huzita–Justin–Hatori straight-line origami
constructibility (operations O1–O7) and the non-incidence sharpness witness for O6:

1. **Lines defined over subfields**: `PaperLib.EuclideanGeometry.PlanarLine.IsDefinedOver` and its
   monotonicity along intermediate fields of `ℝ / ℚ`.
2. **Alperin's `2^a * 3^b` degree bound**:
   `IsOrigamiPoint.exists_intermediateField_finrank_two_pow_mul_three_pow` and
   `PlanarLine.IsOrigamiLine.exists_intermediateField_finrank_two_pow_mul_three_pow` (in
   `PaperLib.EuclideanGeometry`), together with
   `PaperLib.Real.IsOrigamiConstructible.exists_intermediateField_finrank_two_pow_mul_three_pow`,
   `PaperLib.Real.IsOrigamiConstructible.isAlgebraic`, and
   `PaperLib.Real.not_isOrigamiConstructible_of_transcendental`.
3. **Sharpness of the O6 non-incidence condition**:
   `PaperLib.EuclideanGeometry.vertLine_reflect_mem_horizLine_zero_and_one`.

## Main definitions

* `PaperLib.EuclideanGeometry.PlanarLine.IsDefinedOver`: a planar line with normal and offset in
  an intermediate field `ℚ ≤ K ≤ ℝ`.

## Main results

* `PaperLib.EuclideanGeometry.PlanarLine.IsDefinedOver.mono`: monotonicity of line definability
  under intermediate field inclusions.
* `IsOrigamiPoint.exists_intermediateField_finrank_two_pow_mul_three_pow`
  (in `PaperLib.EuclideanGeometry`): every origami-constructible point has coordinates in a
  degree `2 ^ a * 3 ^ b` extension of `ℚ`.
* `PlanarLine.IsOrigamiLine.exists_intermediateField_finrank_two_pow_mul_three_pow`
  (in `PaperLib.EuclideanGeometry`): every origami-constructible line is defined over a
  degree `2 ^ a * 3 ^ b` extension of `ℚ`.
* `PaperLib.Real.IsOrigamiConstructible.exists_intermediateField_finrank_two_pow_mul_three_pow`,
  `PaperLib.Real.IsOrigamiConstructible.isAlgebraic`,
  `PaperLib.Real.not_isOrigamiConstructible_of_transcendental`: algebraicity of
  origami-constructible real numbers and non-constructibility of transcendental reals.
* `PaperLib.EuclideanGeometry.vertLine_reflect_mem_horizLine_zero_and_one`: sharpness of the O6
  non-incidence hypothesis.

## References

* Roger C. Alperin, *A Mathematical Theory of Origami Constructions and Numbers*, New York J. Math.
  6 (2000), 119–133.
* Thomas C. Hull, *Solving Cubics With Creases: The Work of Beloch and Lill*, Amer. Math. Monthly
  118 (2011), no. 4, 307–315, DOI `10.4169/amer.math.monthly.118.04.307`.
* George E. Martin, *Geometric Constructions*, Springer, New York, 1998,
  DOI `10.1007/978-1-4612-0629-3`.
* Robin Hartshorne, *Geometry: Euclid and Beyond*, Springer, New York, 2000,
  DOI `10.1007/978-0-387-22676-7`.
* David A. Cox, *Galois Theory*, 2nd ed., Wiley, 2012, DOI `10.1002/9781118218457`.
-/

public section

open Polynomial Set
open scoped IntermediateField RealInnerProductSpace

namespace PaperLib.EuclideanGeometry

noncomputable section

private theorem rat_mem_subfield (S : Subfield ℝ) (q : ℚ) : (q : ℝ) ∈ S := by simp

private theorem inner_mem_subfield {S : Subfield ℝ} {p q : EuclideanSpace ℝ (Fin 2)}
    (hp0 : p 0 ∈ S) (hp1 : p 1 ∈ S) (hq0 : q 0 ∈ S) (hq1 : q 1 ∈ S) : inner ℝ p q ∈ S := by
  rw [inner_eq_coord_mul_add]; exact S.add_mem (S.mul_mem hp0 hq0) (S.mul_mem hp1 hq1)

private theorem norm_sq_mem_subfield {S : Subfield ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hp0 : p 0 ∈ S) (hp1 : p 1 ∈ S) : ‖p‖ ^ 2 ∈ S := by
  rw [norm_sq_eq_coord_sq_add]; exact S.add_mem (S.pow_mem hp0 2) (S.pow_mem hp1 2)

private theorem IsDegBoundTower.finrank_two_pow_mul_three_pow {K : IntermediateField ℚ ℝ}
    (hK : IsDegBoundTower 3 K) :
    FiniteDimensional ℚ K ∧ ∃ a b : ℕ, Module.finrank ℚ K = 2 ^ a * 3 ^ b := by
  induction hK with
  | bot => exact ⟨inferInstance, 0, 0, by simp⟩
  | @step F _ α P hP0 hPdeg hα ih =>
    obtain ⟨hfdF, a, b, hab⟩ := ih
    obtain ⟨hfdQ, hmul, hpos, hle⟩ := finrank_step α hP0 hα hfdF
    have hcases : (minpoly F α).natDegree = 1 ∨ (minpoly F α).natDegree = 2 ∨
        (minpoly F α).natDegree = 3 := by omega
    rcases hcases with h1 | h2 | h3
    · exact ⟨hfdQ, a, b, by rw [hmul, hab, h1, mul_one]⟩
    · exact ⟨hfdQ, a + 1, b, by rw [hmul, hab, h2]; ring⟩
    · exact ⟨hfdQ, a, b + 1, by rw [hmul, hab, h3]; ring⟩

/-- A planar line `L` is defined over an intermediate field `ℚ ≤ K ≤ ℝ` if `L = ofNormal u hu c`
for some nonzero normal `u` and offset `c` with `u 0, u 1, c ∈ K`. -/
def PlanarLine.IsDefinedOver (K : IntermediateField ℚ ℝ) (L : PlanarLine) : Prop :=
  ∃ u : EuclideanSpace ℝ (Fin 2), ∃ hu : u ≠ 0, ∃ c : ℝ,
    u 0 ∈ K ∧ u 1 ∈ K ∧ c ∈ K ∧ L = PlanarLine.ofNormal u hu c

/-- Definitional unfolding of `PlanarLine.IsDefinedOver`. -/
theorem PlanarLine.isDefinedOver_def (K : IntermediateField ℚ ℝ) (L : PlanarLine) :
    L.IsDefinedOver K ↔ ∃ u : EuclideanSpace ℝ (Fin 2), ∃ hu : u ≠ 0, ∃ c : ℝ,
      u 0 ∈ K ∧ u 1 ∈ K ∧ c ∈ K ∧ L = PlanarLine.ofNormal u hu c := Iff.rfl

theorem PlanarLine.IsDefinedOver.mono {K₁ K₂ : IntermediateField ℚ ℝ} (hle : K₁ ≤ K₂)
    {L : PlanarLine} (hL : L.IsDefinedOver K₁) : L.IsDefinedOver K₂ := by
  obtain ⟨u, hu, c, hu0, hu1, hc, rfl⟩ := hL
  exact ⟨u, hu, c, hle hu0, hle hu1, hle hc, rfl⟩

private theorem complex_add_mul_I_ne_zero {x y : ℝ} (h : x ≠ 0 ∨ y ≠ 0) :
    (x : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun h0 ↦
  h.elim (fun hx ↦ hx (by simpa using congrArg Complex.re h0))
    (fun hy ↦ hy (by simpa using congrArg Complex.im h0))

private theorem reflect_ofNormal_one_inner (p n : EuclideanSpace ℝ (Fin 2)) (t c : ℝ) :
    inner ℝ ((PlanarLine.ofNormal (planarPt 1 t) (planarPt_one_ne_zero t) c).reflect p) n =
      inner ℝ p n + 2 * (c - (p 0 + p 1 * t)) * (n 0 + n 1 * t) / (1 + t ^ 2) := by
  rw [PlanarLine.reflect_ofNormal_apply, norm_sq_planarPt, inner_add_left, inner_smul_left,
    conj_trivial, inner_eq_coord_mul_add p (planarPt 1 t), inner_eq_coord_mul_add (planarPt 1 t) n]
  simp only [planarPt_apply_zero, planarPt_apply_one]; ring

private theorem poly_natDegree_le_three_of_cubic (F : Type*) [CommRing F]
    (a b c₁ c₂ d₁ d₂ e₁ e₂ : F) :
    ((1 + (X : Polynomial F) ^ 2) * ((C a * (C d₁ + C d₂ * X)) - (C b * (C c₁ + C c₂ * X))) +
      2 * (C e₁ + C e₂ * X) * (C c₁ + C c₂ * X) * (C d₁ + C d₂ * X)).natDegree ≤ 3 := by
  have hlin : ∀ u v : F, (C u + C v * X).natDegree ≤ 1 := fun u v ↦ by compute_degree!
  have h1 : (1 + (X : Polynomial F) ^ 2).natDegree ≤ 2 := by compute_degree!
  have h2 : ((C a * (C d₁ + C d₂ * X)) - (C b * (C c₁ + C c₂ * X))).natDegree ≤ 1 := by
    compute_degree!
  have h3 : (2 * (C e₁ + C e₂ * X)).natDegree ≤ 1 := by compute_degree!
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact Polynomial.natDegree_mul_le.trans (by omega)
  · exact Polynomial.natDegree_mul_le.trans
      (Nat.add_le_add (Polynomial.natDegree_mul_le.trans
        (Nat.add_le_add h3 (hlin c₁ c₂))) (hlin d₁ d₂))

private theorem o3_definedOver_tower {L₁ L₂ L : PlanarLine} {K : IntermediateField ℚ ℝ}
    (hK : IsDegBoundTower 3 K) (hL₁ : L₁.IsDefinedOver K) (hL₂ : L₂.IsDefinedOver K)
    (hne : L₁ ≠ L₂)
    (himg : L.reflect '' (L₁ : Set (EuclideanSpace ℝ (Fin 2))) = (L₂ : Set _)) :
    ∃ K' : IntermediateField ℚ ℝ, IsDegBoundTower 3 K' ∧ L.IsDefinedOver K' := by
  obtain ⟨n₁, hn₁, a₁, hn₁0, hn₁1, ha₁, rfl⟩ := hL₁
  obtain ⟨n₂, hn₂, a₂, hn₂0, hn₂1, ha₂, rfl⟩ := hL₂
  let N₁ := n₁ 0 ^ 2 + n₁ 1 ^ 2; let N₂ := n₂ 0 ^ 2 + n₂ 1 ^ 2
  have hN₁K : N₁ ∈ K := K.add_mem (K.pow_mem hn₁0 2) (K.pow_mem hn₁1 2)
  have hN₂K : N₂ ∈ K := K.add_mem (K.pow_mem hn₂0 2) (K.pow_mem hn₂1 2)
  let K₁ := (IntermediateField.adjoin K ({√N₁} : Set ℝ)).restrictScalars ℚ
  have hK₁ : IsDegBoundTower 3 K₁ := hK.adjoin_sqrt (by omega) hN₁K
  have le₁ : K ≤ K₁ := fun x hx ↦
    IntermediateField.algebraMap_mem (IntermediateField.adjoin K ({√N₁} : Set ℝ)) ⟨x, hx⟩
  let K' := (IntermediateField.adjoin K₁ ({√N₂} : Set ℝ)).restrictScalars ℚ
  have hK' : IsDegBoundTower 3 K' := hK₁.adjoin_sqrt (by omega) (le₁ hN₂K)
  have le₂ : K₁ ≤ K' := fun x hx ↦
    IntermediateField.algebraMap_mem (IntermediateField.adjoin K₁ ({√N₂} : Set ℝ)) ⟨x, hx⟩
  have leK : K ≤ K' := le₁.trans le₂
  have hs₁K : ‖n₁‖ ∈ K' := by
    rw [← Real.sqrt_sq (norm_nonneg n₁), norm_sq_eq_coord_sq_add]
    exact le₂ (IntermediateField.mem_adjoin_simple_self K (√N₁))
  have hs₂K : ‖n₂‖ ∈ K' := by
    rw [← Real.sqrt_sq (norm_nonneg n₂), norm_sq_eq_coord_sq_add]
    exact IntermediateField.mem_adjoin_simple_self K₁ (√N₂)
  have hs₁0 : ‖n₁‖ ≠ 0 := norm_ne_zero_iff.mpr hn₁
  have hs₂0 : ‖n₂‖ ≠ 0 := norm_ne_zero_iff.mpr hn₂
  let u₁ := ‖n₁‖⁻¹ • n₁; let c₁ := ‖n₁‖⁻¹ * a₁
  let u₂ := ‖n₂‖⁻¹ • n₂; let c₂ := ‖n₂‖⁻¹ * a₂
  have hu₁1 : ‖u₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hs₁0]
  have hu₂1 : ‖u₂‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hs₂0]
  have hu₁_ne : u₁ ≠ 0 := smul_ne_zero (inv_ne_zero hs₁0) hn₁
  have hu₂_ne : u₂ ≠ 0 := smul_ne_zero (inv_ne_zero hs₂0) hn₂
  rw [(PlanarLine.ofNormal_smul hn₁ (inv_ne_zero hs₁0) a₁).symm,
    (PlanarLine.ofNormal_smul hn₂ (inv_ne_zero hs₂0) a₂).symm] at hne himg
  obtain ⟨u, hu, c, hu1, rfl⟩ := PlanarLine.exists_unit_normal L
  rw [PlanarLine.reflect_image_eq_iff] at himg
  let v : EuclideanSpace ℝ (Fin 2) := u₁ - (2 * inner ℝ u u₁) • u
  have hv1 : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [v, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        conj_trivial, real_inner_comm u₁ u, real_inner_self_eq_norm_sq, hu1, hu₁1]; ring
    nlinarith [norm_nonneg v]
  have hv0 : v ≠ 0 := fun h0 ↦ zero_ne_one (by rw [h0, norm_zero] at hv1; exact hv1)
  have hline : PlanarLine.ofNormal u₂ hu₂_ne c₂ =
      PlanarLine.ofNormal v hv0 (c₁ - 2 * c * inner ℝ u u₁) := by
    ext p
    rw [himg, PlanarLine.mem_ofNormal, PlanarLine.mem_ofNormal,
      PlanarLine.reflect_ofNormal_apply_of_norm_eq_one hu hu1]
    simp only [v, inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial,
      u₁, c₁, inner_smul_right]
    have hinv : ‖n₁‖⁻¹ * (inner ℝ p n₁ + 2 * (c - inner ℝ p u) * inner ℝ u n₁) =
        ‖n₁‖⁻¹ * inner ℝ p n₁ + 2 * (c - inner ℝ p u) * (‖n₁‖⁻¹ * inner ℝ u n₁) := by ring
    rw [hinv]
    constructor <;> intro h <;> linarith
  obtain ⟨ε, hε0, hεu, hεc⟩ := PlanarLine.ofNormal_eq_ofNormal_iff.mp hline.symm
  have hε_abs : |ε| = 1 := by
    have := congrArg norm hεu
    rwa [hv1, norm_smul, Real.norm_eq_abs, hu₂1, mul_one, eq_comm] at this
  have hεK : ε ∈ K' := by
    rcases (abs_eq (zero_le_one' ℝ)).mp hε_abs with rfl | rfl <;>
      [exact K'.one_mem; exact K'.neg_mem K'.one_mem]
  set lam : ℝ := 2 * inner ℝ u u₁
  have hlam_u : lam • u = u₁ - ε • u₂ := by
    ext i; have hi := congrArg (fun x ↦ x i) hεu
    simp only [v, lam, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢; linarith
  have hlam_c : lam * c = c₁ - ε * c₂ := by dsimp only [lam]; linarith
  have hlam0 : lam ≠ 0 := fun h0 ↦ hne <| PlanarLine.ofNormal_eq_ofNormal_iff.mpr
    ⟨ε, hε0, by rw [h0, zero_smul] at hlam_u; exact (sub_eq_zero.mp hlam_u.symm),
      by rw [h0, zero_mul] at hlam_c; exact (sub_eq_zero.mp hlam_c.symm)⟩
  have hdiff_ne : u₁ - ε • u₂ ≠ 0 := hlam_u ▸ smul_ne_zero hlam0 hu
  have hL_eq : PlanarLine.ofNormal u hu c =
      PlanarLine.ofNormal (u₁ - ε • u₂) hdiff_ne (c₁ - ε * c₂) := by
    rw [← PlanarLine.ofNormal_smul hu hlam0 c]
    exact PlanarLine.ofNormal_eq_ofNormal_iff.mpr
      ⟨1, one_ne_zero, by simp [hlam_u], by simp [hlam_c]⟩
  exact ⟨K', hK', u₁ - ε • u₂, hdiff_ne, c₁ - ε * c₂,
    K'.sub_mem (K'.mul_mem (K'.inv_mem hs₁K) (leK hn₁0))
      (K'.mul_mem hεK (K'.mul_mem (K'.inv_mem hs₂K) (leK hn₂0))),
    K'.sub_mem (K'.mul_mem (K'.inv_mem hs₁K) (leK hn₁1))
      (K'.mul_mem hεK (K'.mul_mem (K'.inv_mem hs₂K) (leK hn₂1))),
    K'.sub_mem (K'.mul_mem (K'.inv_mem hs₁K) (leK ha₁))
      (K'.mul_mem hεK (K'.mul_mem (K'.inv_mem hs₂K) (leK ha₂))), hL_eq⟩

private theorem o5_definedOver_tower {p₁ p₂ : EuclideanSpace ℝ (Fin 2)} {L₁ L : PlanarLine}
    {K : IntermediateField ℚ ℝ} (hK : IsDegBoundTower 3 K)
    (hp₁0 : p₁ 0 ∈ K) (hp₁1 : p₁ 1 ∈ K) (hp₂0 : p₂ 0 ∈ K) (hp₂1 : p₂ 1 ∈ K)
    (hL₁ : L₁.IsDefinedOver K) (hp₁₂ : p₁ ≠ p₂) (hp₂L : p₂ ∈ L) (hrefl : L.reflect p₁ ∈ L₁) :
    ∃ K' : IntermediateField ℚ ℝ, IsDegBoundTower 3 K' ∧ L.IsDefinedOver K' := by
  obtain ⟨n₁, hn₁, a₁, hn₁0, hn₁1, ha₁, rfl⟩ := hL₁
  rcases PlanarLine.exists_eq_horizLine_or_ofNormal_one L with ⟨c, rfl⟩ | ⟨t, c, rfl⟩
  · exact ⟨K, hK, planarPt 0 1, planarPt_ne_zero_of_snd_one 0, c, K.zero_mem, K.one_mem,
      (mem_horizLine.mp hp₂L).symm ▸ hp₂1, horizLine_eq_ofNormal c⟩
  · have hc_eq : c = p₂ 0 + p₂ 1 * t := by
      have hm := PlanarLine.mem_ofNormal.mp hp₂L
      rw [inner_eq_coord_mul_add] at hm; simp only [planarPt_apply_zero, planarPt_apply_one] at hm
      linarith
    let δx := p₂ 0 - p₁ 0; let δy := p₂ 1 - p₁ 1
    let b₁ := a₁ - inner ℝ p₁ n₁
    have hδxK : δx ∈ K := K.sub_mem hp₂0 hp₁0; have hδyK : δy ∈ K := K.sub_mem hp₂1 hp₁1
    have hb₁K : b₁ ∈ K := K.sub_mem ha₁ (inner_mem_subfield (S := K.toSubfield) hp₁0 hp₁1 hn₁0 hn₁1)
    have ht_eq : (1 + t ^ 2) * b₁ - 2 * (δx + δy * t) * (n₁ 0 + n₁ 1 * t) = 0 := by
      rw [PlanarLine.mem_ofNormal, reflect_ofNormal_one_inner, hc_eq] at hrefl
      have ht2 : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
      dsimp only [b₁, δx, δy]; field_simp [ht2] at hrefl; linarith
    let cb₁ : K := ⟨b₁, hb₁K⟩; let cδx : K := ⟨δx, hδxK⟩; let cδy : K := ⟨δy, hδyK⟩
    let cn₀ : K := ⟨n₁ 0, hn₁0⟩; let cn₁ : K := ⟨n₁ 1, hn₁1⟩
    let P : Polynomial K := (1 + X ^ 2) * C cb₁ - 2 * (C cδx + C cδy * X) * (C cn₀ + C cn₁ * X)
    have hPdeg : P.natDegree ≤ 3 := by
      have h1 : ((1 + (X : Polynomial K) ^ 2) * C cb₁).natDegree ≤ 2 := by compute_degree!
      have ha : (2 * (C cδx + C cδy * X)).natDegree ≤ 1 := by compute_degree!
      have hb : (C cn₀ + C cn₁ * X).natDegree ≤ 1 := by compute_degree!
      have h2 := Polynomial.natDegree_mul_le.trans (Nat.add_le_add ha hb)
      exact (Polynomial.natDegree_sub_le _ _).trans (by omega)
    have hProot : Polynomial.aeval t P = 0 := by
      simpa [P, cb₁, cδx, cδy, cn₀, cn₁, map_ofNat, IntermediateField.algebraMap_apply] using ht_eq
    have hP0 : P ≠ 0 := fun h0 ↦ by
      let φ : K →+* ℂ := Complex.ofRealHom.comp (algebraMap K ℝ)
      have heval := congrArg (Polynomial.eval₂ φ Complex.I) h0
      simp only [P, cb₁, cδx, cδy, cn₀, cn₁, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
        Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_X_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_C, Polynomial.eval₂_ofNat, Polynomial.eval₂_zero, Complex.I_sq,
        add_neg_cancel, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero, φ, RingHom.comp_apply,
        Complex.ofRealHom_eq_coe, IntermediateField.algebraMap_apply] at heval
      have hδ_ne : δx ≠ 0 ∨ δy ≠ 0 := by
        by_contra hboth; push Not at hboth
        exact hp₁₂ (planar_ext_iff.mpr ⟨by linarith [hboth.1], by linarith [hboth.2]⟩)
      have hn_ne : n₁ 0 ≠ 0 ∨ n₁ 1 ≠ 0 := by
        rw [← planarPt_eta n₁, planarPt_ne_zero_iff] at hn₁; exact hn₁
      rcases heval with (h2 | hδ) | hn
      · norm_num at h2
      · exact complex_add_mul_I_ne_zero hδ_ne hδ
      · exact complex_add_mul_I_ne_zero hn_ne hn
    let K' := (IntermediateField.adjoin K ({t} : Set ℝ)).restrictScalars ℚ
    have hK' : IsDegBoundTower 3 K' := IsDegBoundTower.step hK t hP0 hPdeg hProot
    have leK : K ≤ K' := fun x hx ↦
      IntermediateField.algebraMap_mem (IntermediateField.adjoin K ({t} : Set ℝ)) ⟨x, hx⟩
    have htK' : t ∈ K' := IntermediateField.mem_adjoin_simple_self K t
    exact ⟨K', hK', planarPt 1 t, planarPt_one_ne_zero t, c, K'.one_mem, htK',
      hc_eq ▸ K'.add_mem (leK hp₂0) (K'.mul_mem (leK hp₂1) htK'), rfl⟩

private theorem o6_definedOver_tower {p₁ p₂ : EuclideanSpace ℝ (Fin 2)} {L₁ L₂ L : PlanarLine}
    {K : IntermediateField ℚ ℝ} (hK : IsDegBoundTower 3 K)
    (hp₁0 : p₁ 0 ∈ K) (hp₁1 : p₁ 1 ∈ K) (hp₂0 : p₂ 0 ∈ K) (hp₂1 : p₂ 1 ∈ K)
    (hL₁ : L₁.IsDefinedOver K) (hL₂ : L₂.IsDefinedOver K)
    (hp₁_not : p₁ ∉ L₁) (hp₂_not : p₂ ∉ L₂) (hdistinct : p₁ ≠ p₂ ∨ L₁ ≠ L₂)
    (hrefl₁ : L.reflect p₁ ∈ L₁) (hrefl₂ : L.reflect p₂ ∈ L₂) :
    ∃ K' : IntermediateField ℚ ℝ, IsDegBoundTower 3 K' ∧ L.IsDefinedOver K' := by
  obtain ⟨n₁, hn₁, a₁, hn₁0, hn₁1, ha₁, rfl⟩ := hL₁
  obtain ⟨n₂, hn₂, a₂, hn₂0, hn₂1, ha₂, rfl⟩ := hL₂
  let b₁ : ℝ := a₁ - inner ℝ p₁ n₁; let b₂ : ℝ := a₂ - inner ℝ p₂ n₂
  have hb₁0 : b₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm (PlanarLine.mem_ofNormal.not.mp hp₁_not))
  have hb₂0 : b₂ ≠ 0 := sub_ne_zero.mpr (Ne.symm (PlanarLine.mem_ofNormal.not.mp hp₂_not))
  have hb₁K : b₁ ∈ K := K.sub_mem ha₁ (inner_mem_subfield (S := K.toSubfield) hp₁0 hp₁1 hn₁0 hn₁1)
  have hb₂K : b₂ ∈ K := K.sub_mem ha₂ (inner_mem_subfield (S := K.toSubfield) hp₂0 hp₂1 hn₂0 hn₂1)
  rcases PlanarLine.exists_eq_horizLine_or_ofNormal_one L with ⟨c, rfl⟩ | ⟨t, c, rfl⟩
  · have h1 : 2 * (c - p₁ 1) * n₁ 1 = b₁ := by
      rw [PlanarLine.mem_ofNormal, ← planarPt_eta p₁, horizLine_reflect_planarPt,
        inner_eq_coord_mul_add] at hrefl₁
      simp only [planarPt_apply_zero, planarPt_apply_one] at hrefl₁
      dsimp only [b₁]; rw [inner_eq_coord_mul_add]; linarith
    have hn₁1_ne : n₁ 1 ≠ 0 := fun h0 ↦ hb₁0 (by rw [h0, mul_zero] at h1; exact h1.symm)
    have hc_eq : c = p₁ 1 + b₁ / (2 * n₁ 1) := by
      have h2n : 2 * n₁ 1 ≠ 0 := mul_ne_zero two_ne_zero hn₁1_ne
      field_simp [h2n]; linarith
    have hcK : c ∈ K := hc_eq ▸ K.add_mem hp₁1
      (K.div_mem hb₁K (K.mul_mem (rat_mem_subfield K.toSubfield 2) hn₁1))
    exact ⟨K, hK, planarPt 0 1, planarPt_ne_zero_of_snd_one 0, c, K.zero_mem, K.one_mem, hcK,
      horizLine_eq_ofNormal c⟩
  · have ht2 : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
    have hE₁ : 2 * (c - (p₁ 0 + p₁ 1 * t)) * (n₁ 0 + n₁ 1 * t) = (1 + t ^ 2) * b₁ := by
      rw [PlanarLine.mem_ofNormal, reflect_ofNormal_one_inner] at hrefl₁
      dsimp only [b₁]; field_simp [ht2] at hrefl₁; linarith
    have hE₂ : 2 * (c - (p₂ 0 + p₂ 1 * t)) * (n₂ 0 + n₂ 1 * t) = (1 + t ^ 2) * b₂ := by
      rw [PlanarLine.mem_ofNormal, reflect_ofNormal_one_inner] at hrefl₂
      dsimp only [b₂]; field_simp [ht2] at hrefl₂; linarith
    have hnt₁_ne : n₁ 0 + n₁ 1 * t ≠ 0 := fun h0 ↦
      mul_ne_zero ht2 hb₁0 (by rw [h0, mul_zero] at hE₁; exact hE₁.symm)
    let dx := p₁ 0 - p₂ 0; let dy := p₁ 1 - p₂ 1
    let cb₁ : K := ⟨b₁, hb₁K⟩; let cb₂ : K := ⟨b₂, hb₂K⟩
    let cdx : K := ⟨dx, K.sub_mem hp₁0 hp₂0⟩; let cdy : K := ⟨dy, K.sub_mem hp₁1 hp₂1⟩
    let cn₁₀ : K := ⟨n₁ 0, hn₁0⟩; let cn₁₁ : K := ⟨n₁ 1, hn₁1⟩
    let cn₂₀ : K := ⟨n₂ 0, hn₂0⟩; let cn₂₁ : K := ⟨n₂ 1, hn₂1⟩
    let F : Polynomial K :=
      (1 + X ^ 2) * (C cb₁ * (C cn₂₀ + C cn₂₁ * X) - C cb₂ * (C cn₁₀ + C cn₁₁ * X)) +
      2 * (C cdx + C cdy * X) * (C cn₁₀ + C cn₁₁ * X) * (C cn₂₀ + C cn₂₁ * X)
    have hFdeg : F.natDegree ≤ 3 :=
      poly_natDegree_le_three_of_cubic K cb₁ cb₂ cn₁₀ cn₁₁ cn₂₀ cn₂₁ cdx cdy
    have hFroot : Polynomial.aeval t F = 0 := by
      have helim : (1 + t ^ 2) * (b₁ * (n₂ 0 + n₂ 1 * t) - b₂ * (n₁ 0 + n₁ 1 * t)) +
          2 * (dx + dy * t) * (n₁ 0 + n₁ 1 * t) * (n₂ 0 + n₂ 1 * t) = 0 := by
        dsimp only [dx, dy]
        linear_combination -(n₂ 0 + n₂ 1 * t) * hE₁ + (n₁ 0 + n₁ 1 * t) * hE₂
      simpa [F, cb₁, cb₂, cdx, cdy, cn₁₀, cn₁₁, cn₂₀, cn₂₁, map_ofNat,
        IntermediateField.algebraMap_apply] using helim
    have hF0 : F ≠ 0 := fun h0 ↦ by
      by_cases hp₁₂ : p₁ = p₂
      · have hL_ne : PlanarLine.ofNormal n₁ hn₁ a₁ ≠ PlanarLine.ofNormal n₂ hn₂ a₂ :=
          hdistinct.resolve_left (not_not.mpr hp₁₂)
        have hdx0 : dx = 0 := sub_eq_zero.mpr (congrArg (· 0) hp₁₂)
        have hdy0 : dy = 0 := sub_eq_zero.mpr (congrArg (· 1) hp₁₂)
        have heval0 : Polynomial.aeval (0 : ℝ) F = 0 := by rw [h0, map_zero]
        have heval1 : Polynomial.aeval (1 : ℝ) F = 0 := by rw [h0, map_zero]
        simp only [F, cb₁, cb₂, cdx, cdy, cn₁₀, cn₁₁, cn₂₀, cn₂₁, map_add, map_sub, map_mul,
          map_one, map_pow, aeval_X, aeval_C, map_ofNat, IntermediateField.algebraMap_apply,
          hdx0, hdy0] at heval0 heval1
        have hbn0 : b₁ * n₂ 0 = b₂ * n₁ 0 := by linarith
        have hbn1 : b₁ * n₂ 1 = b₂ * n₁ 1 := by linarith
        have hba : b₁ * a₂ = b₂ * a₁ := by
          have ha₁_eq : a₁ = b₁ + (p₁ 0 * n₁ 0 + p₁ 1 * n₁ 1) := by
            dsimp only [b₁]; rw [inner_eq_coord_mul_add]; ring
          have ha₂_eq : a₂ = b₂ + (p₁ 0 * n₂ 0 + p₁ 1 * n₂ 1) := by
            dsimp only [b₂]; rw [← hp₁₂, inner_eq_coord_mul_add]; ring
          rw [ha₁_eq, ha₂_eq]; linear_combination p₁ 0 * hbn0 + p₁ 1 * hbn1
        apply hL_ne
        rw [PlanarLine.ofNormal_eq_ofNormal_iff]
        refine ⟨b₁ / b₂, div_ne_zero hb₁0 hb₂0, ?_, by field_simp [hb₂0]; linarith⟩
        refine planar_ext_iff.mpr ⟨?_, ?_⟩ <;> simp only [PiLp.smul_apply, smul_eq_mul] <;>
          (field_simp [hb₂0]; linarith)
      · let φ : K →+* ℂ := Complex.ofRealHom.comp (algebraMap K ℝ)
        have heval := congrArg (Polynomial.eval₂ φ Complex.I) h0
        simp only [F, cb₁, cb₂, cdx, cdy, cn₁₀, cn₁₁, cn₂₀, cn₂₁, Polynomial.eval₂_add,
          Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_one, Polynomial.eval₂_X_pow,
          Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_ofNat, Polynomial.eval₂_zero,
          Complex.I_sq, add_neg_cancel, zero_mul, zero_add, mul_eq_zero, φ, RingHom.comp_apply,
          Complex.ofRealHom_eq_coe, IntermediateField.algebraMap_apply] at heval
        have hd_ne : dx ≠ 0 ∨ dy ≠ 0 := by
          by_contra hboth; push Not at hboth
          exact hp₁₂ (planar_ext_iff.mpr ⟨by linarith [hboth.1], by linarith [hboth.2]⟩)
        have hn₁_ne : n₁ 0 ≠ 0 ∨ n₁ 1 ≠ 0 := by
          rw [← planarPt_eta n₁, planarPt_ne_zero_iff] at hn₁; exact hn₁
        have hn₂_ne : n₂ 0 ≠ 0 ∨ n₂ 1 ≠ 0 := by
          rw [← planarPt_eta n₂, planarPt_ne_zero_iff] at hn₂; exact hn₂
        rcases heval with ((h2 | hd) | hn1) | hn2
        · norm_num at h2
        · exact complex_add_mul_I_ne_zero hd_ne hd
        · exact complex_add_mul_I_ne_zero hn₁_ne hn1
        · exact complex_add_mul_I_ne_zero hn₂_ne hn2
    let K' := (IntermediateField.adjoin K ({t} : Set ℝ)).restrictScalars ℚ
    have hK' : IsDegBoundTower 3 K' := IsDegBoundTower.step hK t hF0 hFdeg hFroot
    have leK : K ≤ K' := fun x hx ↦
      IntermediateField.algebraMap_mem (IntermediateField.adjoin K ({t} : Set ℝ)) ⟨x, hx⟩
    have htK' : t ∈ K' := IntermediateField.mem_adjoin_simple_self K t
    have hc_eq : c = p₁ 0 + p₁ 1 * t + (1 + t ^ 2) * b₁ / (2 * (n₁ 0 + n₁ 1 * t)) := by
      have h2n : 2 * (n₁ 0 + n₁ 1 * t) ≠ 0 := mul_ne_zero two_ne_zero hnt₁_ne
      apply eq_add_of_sub_eq'
      exact (eq_div_iff h2n).mpr (by linarith)
    have hcK' : c ∈ K' := hc_eq ▸ K'.add_mem (K'.add_mem (leK hp₁0) (K'.mul_mem (leK hp₁1) htK'))
      (K'.div_mem (K'.mul_mem (K'.add_mem K'.one_mem (K'.pow_mem htK' 2)) (leK hb₁K))
        (K'.mul_mem (rat_mem_subfield K'.toSubfield 2)
          (K'.add_mem (leK hn₁0) (K'.mul_mem (leK hn₁1) htK'))))
    exact ⟨K', hK', planarPt 1 t, planarPt_one_ne_zero t, c, K'.one_mem, htK', hcK', rfl⟩

mutual

private theorem isOrigamiPoint_exists_tower :
    ∀ {p : EuclideanSpace ℝ (Fin 2)}, IsOrigamiPoint p →
      ∃ K : IntermediateField ℚ ℝ, IsDegBoundTower 3 K ∧ p 0 ∈ K ∧ p 1 ∈ K
  | _, .origin =>
    ⟨⊥, .bot, (⊥ : IntermediateField ℚ ℝ).zero_mem, (⊥ : IntermediateField ℚ ℝ).zero_mem⟩
  | _, .unitX =>
    ⟨⊥, .bot, (⊥ : IntermediateField ℚ ℝ).one_mem, (⊥ : IntermediateField ℚ ℝ).zero_mem⟩
  | _, .inter hL₁ hL₂ huniq hp₁ hp₂ => by
    obtain ⟨K₁, hK₁, hd₁⟩ := isOrigamiLine_exists_tower hL₁
    obtain ⟨K₂, hK₂, hd₂⟩ := isOrigamiLine_exists_tower hL₂
    let K := K₁ ⊔ K₂
    obtain ⟨u₁, hu₁, c₁, hu₁0, hu₁1, hc₁, rfl⟩ := hd₁.mono le_sup_left
    obtain ⟨u₂, hu₂, c₂, hu₂0, hu₂1, hc₂, rfl⟩ := hd₂.mono le_sup_right
    exact ⟨K, hK₁.sup hK₂, cramer_mem_subfield (S := K.toSubfield) huniq ⟨hp₁, hp₂⟩
      hu₁0 hu₁1 hc₁ hu₂0 hu₂1 hc₂⟩

private theorem isOrigamiLine_exists_tower :
    ∀ {L : PlanarLine}, L.IsOrigamiLine →
      ∃ K : IntermediateField ℚ ℝ, IsDegBoundTower 3 K ∧ L.IsDefinedOver K
  | _, .o1 (p₁ := p₁) (p₂ := p₂) hp₁ hp₂ hp₁₂ => by
    obtain ⟨K₁, hK₁, hp₁0, hp₁1⟩ := isOrigamiPoint_exists_tower hp₁
    obtain ⟨K₂, hK₂, hp₂0, hp₂1⟩ := isOrigamiPoint_exists_tower hp₂
    let K := K₁ ⊔ K₂
    let le₁ : K₁ ≤ K := le_sup_left; let le₂ : K₂ ≤ K := le_sup_right
    let u := perpVec (p₂ - p₁)
    have hu0 : u 0 ∈ K := K.neg_mem (K.sub_mem (le₂ hp₂1) (le₁ hp₁1))
    have hu1 : u 1 ∈ K := K.sub_mem (le₂ hp₂0) (le₁ hp₁0)
    exact ⟨K, hK₁.sup hK₂, u, perpVec_eq_zero_iff.not.mpr (sub_ne_zero.mpr hp₁₂.symm),
      inner ℝ p₁ u, hu0, hu1,
      inner_mem_subfield (S := K.toSubfield) (le₁ hp₁0) (le₁ hp₁1) hu0 hu1,
      PlanarLine.through_eq_ofNormal hp₁₂⟩
  | L, .o2 (p₁ := p₁) (p₂ := p₂) hp₁ hp₂ hp₁₂ hrefl => by
    obtain ⟨K₁, hK₁, hp₁0, hp₁1⟩ := isOrigamiPoint_exists_tower hp₁
    obtain ⟨K₂, hK₂, hp₂0, hp₂1⟩ := isOrigamiPoint_exists_tower hp₂
    let K := K₁ ⊔ K₂
    let le₁ : K₁ ≤ K := le_sup_left; let le₂ : K₂ ≤ K := le_sup_right
    have hL_eq : L = PlanarLine.perpBisector hp₁₂ :=
      (PlanarLine.reflect_eq_iff_eq_perpBisector hp₁₂).mp hrefl
    have hc : (‖p₂‖ ^ 2 - ‖p₁‖ ^ 2) / 2 ∈ K := K.div_mem
      (K.sub_mem (norm_sq_mem_subfield (S := K.toSubfield) (le₂ hp₂0) (le₂ hp₂1))
        (norm_sq_mem_subfield (S := K.toSubfield) (le₁ hp₁0) (le₁ hp₁1)))
      (rat_mem_subfield K.toSubfield 2)
    exact ⟨K, hK₁.sup hK₂, p₂ - p₁, sub_ne_zero.mpr hp₁₂.symm, (‖p₂‖ ^ 2 - ‖p₁‖ ^ 2) / 2,
      K.sub_mem (le₂ hp₂0) (le₁ hp₁0), K.sub_mem (le₂ hp₂1) (le₁ hp₁1), hc,
      hL_eq.trans (PlanarLine.perpBisector_eq_ofNormal hp₁₂)⟩
  | _, .o3 hL₁ hL₂ hne himg => by
    obtain ⟨K₁, hK₁, hd₁⟩ := isOrigamiLine_exists_tower hL₁
    obtain ⟨K₂, hK₂, hd₂⟩ := isOrigamiLine_exists_tower hL₂
    exact o3_definedOver_tower (hK₁.sup hK₂) (hd₁.mono le_sup_left) (hd₂.mono le_sup_right)
      hne himg
  | L, .o4 (p₁ := p₁) hp₁ hL₁ hp₁L hne himg => by
    obtain ⟨K₁, hK₁, hp₁0, hp₁1⟩ := isOrigamiPoint_exists_tower hp₁
    obtain ⟨K₂, hK₂, hd₁⟩ := isOrigamiLine_exists_tower hL₁
    let K := K₁ ⊔ K₂; let le₁ : K₁ ≤ K := le_sup_left
    obtain ⟨n₁, hn₁, a₁, hn₁0, hn₁1, _, hL₁_eq⟩ := hd₁.mono le_sup_right
    have hL_eq : L = (PlanarLine.ofNormal n₁ hn₁ a₁).perpThrough p₁ :=
      hL₁_eq ▸ (PlanarLine.eq_perpThrough_iff_of_mem hp₁L).mp ⟨hne, himg⟩
    exact ⟨K, hK₁.sup hK₂, perpVec n₁, perpVec_eq_zero_iff.not.mpr hn₁,
      inner ℝ p₁ (perpVec n₁), K.neg_mem hn₁1, hn₁0,
      inner_mem_subfield (S := K.toSubfield) (le₁ hp₁0) (le₁ hp₁1) (K.neg_mem hn₁1) hn₁0,
      hL_eq.trans (PlanarLine.perpThrough_ofNormal n₁ hn₁ a₁ p₁)⟩
  | _, .o5 hp₁ hp₂ hL₁ hp₁₂ hp₂L hrefl => by
    obtain ⟨K₁, hK₁, hp₁0, hp₁1⟩ := isOrigamiPoint_exists_tower hp₁
    obtain ⟨K₂, hK₂, hp₂0, hp₂1⟩ := isOrigamiPoint_exists_tower hp₂
    obtain ⟨K₃, hK₃, hd₁⟩ := isOrigamiLine_exists_tower hL₁
    let K := (K₁ ⊔ K₂) ⊔ K₃
    let le₁ : K₁ ≤ K := le_sup_left.trans le_sup_left
    let le₂ : K₂ ≤ K := le_sup_right.trans le_sup_left
    exact o5_definedOver_tower ((hK₁.sup hK₂).sup hK₃)
      (le₁ hp₁0) (le₁ hp₁1) (le₂ hp₂0) (le₂ hp₂1) (hd₁.mono le_sup_right) hp₁₂ hp₂L hrefl
  | _, .o6 hp₁ hp₂ hL₁ hL₂ hp₁_not hp₂_not hdistinct hrefl₁ hrefl₂ => by
    obtain ⟨K₁, hK₁, hp₁0, hp₁1⟩ := isOrigamiPoint_exists_tower hp₁
    obtain ⟨K₂, hK₂, hp₂0, hp₂1⟩ := isOrigamiPoint_exists_tower hp₂
    obtain ⟨K₃, hK₃, hd₁⟩ := isOrigamiLine_exists_tower hL₁
    obtain ⟨K₄, hK₄, hd₂⟩ := isOrigamiLine_exists_tower hL₂
    let K := (K₁ ⊔ K₂) ⊔ (K₃ ⊔ K₄)
    let le₁ : K₁ ≤ K := le_sup_left.trans le_sup_left
    let le₂ : K₂ ≤ K := le_sup_right.trans le_sup_left
    exact o6_definedOver_tower ((hK₁.sup hK₂).sup (hK₃.sup hK₄))
      (le₁ hp₁0) (le₁ hp₁1) (le₂ hp₂0) (le₂ hp₂1)
      (hd₁.mono (le_sup_left.trans le_sup_right)) (hd₂.mono (le_sup_right.trans le_sup_right))
      hp₁_not hp₂_not hdistinct hrefl₁ hrefl₂
  | L, .o7 (p₁ := p₁) hp₁ hL₁ hL₂ _ hdir_ne hrefl₁ hne himg => by
    obtain ⟨K₁, hK₁, hp₁0, hp₁1⟩ := isOrigamiPoint_exists_tower hp₁
    obtain ⟨K₂, hK₂, hd₁⟩ := isOrigamiLine_exists_tower hL₁
    obtain ⟨K₃, hK₃, hd₂⟩ := isOrigamiLine_exists_tower hL₂
    let K := (K₁ ⊔ K₂) ⊔ K₃
    let le₁ : K₁ ≤ K := le_sup_left.trans le_sup_left
    obtain ⟨n₁, hn₁, a₁, hn₁0, hn₁1, ha₁, hL₁_eq⟩ := hd₁.mono (le_sup_right.trans le_sup_left)
    obtain ⟨n₂, hn₂, a₂, hn₂0, hn₂1, _, hL₂_eq⟩ := hd₂.mono le_sup_right
    subst hL₁_eq hL₂_eq
    obtain ⟨p₀, hp₀⟩ := L.nonempty
    have hL_eq : L = (PlanarLine.ofNormal n₂ hn₂ a₂).perpThrough p₀ :=
      (PlanarLine.eq_perpThrough_iff_of_mem hp₀).mp ⟨hne, himg⟩
    let m := perpVec n₂
    have hm : m ≠ 0 := perpVec_eq_zero_iff.not.mpr hn₂
    let c := inner ℝ p₀ m
    have hL_norm : L = PlanarLine.ofNormal m hm c :=
      hL_eq.trans (PlanarLine.perpThrough_ofNormal n₂ hn₂ a₂ p₀)
    have hdet : planarDet n₁ n₂ ≠ 0 := PlanarLine.direction_ofNormal_ne_iff.mp hdir_ne
    have hmn₁ : inner ℝ m n₁ ≠ 0 := by
      rw [inner_perpVec_left]; intro h0
      exact hdet (by rw [show planarDet n₁ n₂ = -planarDet n₂ n₁ by simp [planarDet_def]; ring,
        h0, neg_zero])
    have hrefl' : inner ℝ p₁ n₁ + 2 * (c - inner ℝ p₁ m) / ‖m‖ ^ 2 * inner ℝ m n₁ = a₁ := by
      rw [hL_norm, PlanarLine.mem_ofNormal, PlanarLine.reflect_ofNormal_apply, inner_add_left,
        inner_smul_left, conj_trivial] at hrefl₁; linarith
    have hm_norm0 : ‖m‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hm)
    have hc_eq : c = inner ℝ p₁ m + (a₁ - inner ℝ p₁ n₁) * ‖m‖ ^ 2 / (2 * inner ℝ m n₁) := by
      have h2mn : 2 * inner ℝ m n₁ ≠ 0 := mul_ne_zero two_ne_zero hmn₁
      field_simp [h2mn, hm_norm0] at hrefl' ⊢; linarith
    have hp₁0' : p₁ 0 ∈ K := le₁ hp₁0; have hp₁1' : p₁ 1 ∈ K := le₁ hp₁1
    have hm0 : m 0 ∈ K := K.neg_mem hn₂1; have hm1 : m 1 ∈ K := hn₂0
    have hcK : c ∈ K := hc_eq ▸ K.add_mem
      (inner_mem_subfield (S := K.toSubfield) hp₁0' hp₁1' hm0 hm1)
      (K.div_mem (K.mul_mem (K.sub_mem ha₁
        (inner_mem_subfield (S := K.toSubfield) hp₁0' hp₁1' hn₁0 hn₁1))
        (norm_sq_mem_subfield (S := K.toSubfield) hm0 hm1))
        (K.mul_mem (rat_mem_subfield K.toSubfield 2)
          (inner_mem_subfield (S := K.toSubfield) hm0 hm1 hn₁0 hn₁1)))
    exact ⟨K, (hK₁.sup hK₂).sup hK₃, m, hm, c, hm0, hm1, hcK, hL_norm⟩

end

/-- **Alperin's origami algebraicity theorem (point form)**: every origami-constructible planar
point has coordinates in a finite-dimensional intermediate field `ℚ ≤ K ≤ ℝ` of degree
`2 ^ a * 3 ^ b`. -/
theorem IsOrigamiPoint.exists_intermediateField_finrank_two_pow_mul_three_pow
    {p : EuclideanSpace ℝ (Fin 2)} (hp : IsOrigamiPoint p) :
    ∃ K : IntermediateField ℚ ℝ, FiniteDimensional ℚ K ∧ p 0 ∈ K ∧ p 1 ∈ K ∧
      ∃ a b : ℕ, Module.finrank ℚ K = 2 ^ a * 3 ^ b := by
  obtain ⟨K, hK, hp0, hp1⟩ := isOrigamiPoint_exists_tower hp
  obtain ⟨hfd, a, b, hab⟩ := hK.finrank_two_pow_mul_three_pow
  exact ⟨K, hfd, hp0, hp1, a, b, hab⟩

/-- **Alperin's origami algebraicity theorem (line form)**: every origami-constructible planar
line is defined over a finite-dimensional intermediate field `ℚ ≤ K ≤ ℝ` of degree
`2 ^ a * 3 ^ b`. -/
theorem PlanarLine.IsOrigamiLine.exists_intermediateField_finrank_two_pow_mul_three_pow
    {L : PlanarLine} (hL : L.IsOrigamiLine) :
    ∃ K : IntermediateField ℚ ℝ, FiniteDimensional ℚ K ∧ L.IsDefinedOver K ∧
      ∃ a b : ℕ, Module.finrank ℚ K = 2 ^ a * 3 ^ b := by
  obtain ⟨K, hK, hd⟩ := isOrigamiLine_exists_tower hL
  obtain ⟨hfd, a, b, hab⟩ := hK.finrank_two_pow_mul_three_pow
  exact ⟨K, hfd, hd, a, b, hab⟩

/-- **Sharpness of the O6 non-incidence condition `p₁ ∉ L₁` and `p₂ ∉ L₂`**: for the origami lines
`L₁ = horizLine 0` and `L₂ = horizLine 1` and distinct origami points `p₁ = (0, 0) ∈ L₁` and
`p₂ = (0, 1) ∈ L₂`, every vertical line `vertLine x` (`x ∈ ℝ`, including transcendental `x`)
reflects `p₁` into `L₁` and `p₂` into `L₂`. -/
theorem vertLine_reflect_mem_horizLine_zero_and_one (x : ℝ) :
    IsOrigamiPoint (planarPt 0 0) ∧ IsOrigamiPoint (planarPt 0 1) ∧
    (horizLine 0).IsOrigamiLine ∧ (horizLine 1).IsOrigamiLine ∧
    planarPt 0 0 ≠ planarPt 0 1 ∧ horizLine 0 ≠ horizLine 1 ∧
    planarPt 0 0 ∈ horizLine 0 ∧ planarPt 0 1 ∈ horizLine 1 ∧
    (vertLine x).reflect (planarPt 0 0) ∈ horizLine 0 ∧
    (vertLine x).reflect (planarPt 0 1) ∈ horizLine 1 :=
  ⟨IsOrigamiPoint.origin, isOrigamiPoint_unitY, horizLine_zero_isOrigamiLine,
    horizLine_one_isOrigamiLine, by simp, by simp, by simp, by simp, by simp, by simp⟩

end

end PaperLib.EuclideanGeometry

namespace PaperLib.Real

open PaperLib.EuclideanGeometry

/-- **Alperin's theorem (real number form)**: every origami-constructible real number lies in a
finite-dimensional intermediate field `ℚ ≤ K ≤ ℝ` of degree `2 ^ a * 3 ^ b`. -/
theorem IsOrigamiConstructible.exists_intermediateField_finrank_two_pow_mul_three_pow {x : ℝ}
    (hx : IsOrigamiConstructible x) :
    ∃ K : IntermediateField ℚ ℝ, FiniteDimensional ℚ K ∧ x ∈ K ∧
      ∃ a b : ℕ, Module.finrank ℚ K = 2 ^ a * 3 ^ b := by
  obtain ⟨K, hfd, hxK, _, a, b, hab⟩ :=
    ((isOrigamiConstructible_def x).mp hx).exists_intermediateField_finrank_two_pow_mul_three_pow
  exact ⟨K, hfd, hxK, a, b, hab⟩

/-- Every origami-constructible real number is algebraic over `ℚ`. -/
theorem IsOrigamiConstructible.isAlgebraic {x : ℝ} (hx : IsOrigamiConstructible x) :
    IsAlgebraic ℚ x := by
  obtain ⟨K, hfd, hxK, _⟩ := hx.exists_intermediateField_finrank_two_pow_mul_three_pow
  let kx : K := ⟨x, hxK⟩
  have halg : IsAlgebraic ℚ kx := Algebra.IsAlgebraic.isAlgebraic kx
  exact (isAlgebraic_algebraMap_iff (IntermediateField.val K).injective).mpr halg

/-- No transcendental real number over `ℚ` is origami-constructible. -/
theorem not_isOrigamiConstructible_of_transcendental {x : ℝ} (hx : Transcendental ℚ x) :
    ¬IsOrigamiConstructible x := fun h ↦ hx h.isAlgebraic

end PaperLib.Real
