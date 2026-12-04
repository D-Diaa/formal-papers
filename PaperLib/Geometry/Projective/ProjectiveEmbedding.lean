module

public import PaperLib.Geometry.Projective.FubiniStudyMetric
public import TauCeti.Topology.ComplexProjectiveSpace.Homogeneous
public import TauCeti.Topology.QuaternionicProjectiveSpace.Homogeneous

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Rank-One Projector Embeddings, Geodesics, and Orthogonal Actions on Projective Spaces

Building on `PaperLib.Geometry.Projective.FubiniStudyMetric`, this module constructs:

1. **Canonical rank-one Hermitian projector embeddings**: `realEmbed`, `complexEmbed`, and
   `quaternionicEmbed` from `ℝℙ^n`, `ℂℙ^n`, and `ℍℙ^n` into Frobenius Euclidean spaces
   `EuclideanSpace ℝ (Fin M)` (`M = (n + 1) ^ 2`, `2 * (n + 1) ^ 2`, `4 * (n + 1) ^ 2`), proving
   continuity, injectivity, and the exact inner-product identity
   `⟪embed x, embed y⟫ = Real.cos (dist x y) ^ 2`.
2. **Isometric group actions and linear orthogonal ambient extensions**: `realAction` of
   `O(n + 1)` on `ℝℙ^n` together with the `TauCeti` actions of `U(n + 1)` on `ℂℙ^n` and
   `Sp(n + 1)` on `ℍℙ^n`, preserving geodesic distances and extending equivariantly to linear
   orthogonal equivalences `realEmbedAction`, `complexEmbedAction`, and `quaternionicEmbedAction`
   on `EuclideanSpace ℝ (Fin M)`.
3. **Canonical unit-speed geodesics and sign-flip isometries** (`1 ≤ n`): `realGeodesicPoint`,
   `complexGeodesicPoint`, `quaternionicGeodesicPoint` with
   `dist (geodesicPoint 0) (geodesicPoint θ) = θ` on `[0, π / 2]`, trigonometric projector
   expansion `embed (geodesicPoint θ) = cos² θ • E₀ + sin² θ • E₁ + (sin θ * cos θ) • E₂`, and
   sign-flip isometries fixing `geodesicPoint 0` and negating `θ`.

All results are proved under standard Lean axioms.

## Main declarations

* `ProjectiveSpaceMetric.realMatrixToEuclidean`, `ProjectiveSpaceMetric.complexMatrixToEuclidean`,
  `ProjectiveSpaceMetric.quaternionicMatrixToEuclidean`,
  `ProjectiveSpaceMetric.inner_realMatrixToEuclidean`,
  `ProjectiveSpaceMetric.inner_complexMatrixToEuclidean`,
  `ProjectiveSpaceMetric.inner_quaternionicMatrixToEuclidean`: Frobenius matrix-to-Euclidean linear
  equivalences and inner product formulas.
* `ProjectiveSpaceMetric.realEmbed`, `ProjectiveSpaceMetric.complexEmbed`,
  `ProjectiveSpaceMetric.quaternionicEmbed`, `ProjectiveSpaceMetric.inner_realEmbed`,
  `ProjectiveSpaceMetric.inner_complexEmbed`, `ProjectiveSpaceMetric.inner_quaternionicEmbed`,
  `ProjectiveSpaceMetric.continuous_realEmbed`, `ProjectiveSpaceMetric.continuous_complexEmbed`,
  `ProjectiveSpaceMetric.continuous_quaternionicEmbed`,
  `ProjectiveSpaceMetric.injective_realEmbed`, `ProjectiveSpaceMetric.injective_complexEmbed`,
  `ProjectiveSpaceMetric.injective_quaternionicEmbed`: canonical rank-one projector embeddings.
* `ProjectiveSpaceMetric.realAction`, `ProjectiveSpaceMetric.realDist_realAction`,
  `ProjectiveSpaceMetric.quaternionicDist_smul`, `ProjectiveSpaceMetric.realEmbedAction`,
  `ProjectiveSpaceMetric.complexEmbedAction`, `ProjectiveSpaceMetric.quaternionicEmbedAction`,
  `ProjectiveSpaceMetric.realEmbed_realAction`, `ProjectiveSpaceMetric.complexEmbed_smul`,
  `ProjectiveSpaceMetric.quaternionicEmbed_smul`: isometric group actions and equivariance.
* `ProjectiveSpaceMetric.realGeodesicPoint`, `ProjectiveSpaceMetric.complexGeodesicPoint`,
  `ProjectiveSpaceMetric.quaternionicGeodesicPoint`, `ProjectiveSpaceMetric.realE₀`,
  `ProjectiveSpaceMetric.realE₁`, `ProjectiveSpaceMetric.realE₂`,
  `ProjectiveSpaceMetric.complexE₀`, `ProjectiveSpaceMetric.complexE₁`,
  `ProjectiveSpaceMetric.complexE₂`, `ProjectiveSpaceMetric.quaternionicE₀`,
  `ProjectiveSpaceMetric.quaternionicE₁`, `ProjectiveSpaceMetric.quaternionicE₂`,
  `ProjectiveSpaceMetric.realEmbed_geodesicPoint`,
  `ProjectiveSpaceMetric.complexEmbed_geodesicPoint`,
  `ProjectiveSpaceMetric.quaternionicEmbed_geodesicPoint`,
  `ProjectiveSpaceMetric.realSignFlip`, `ProjectiveSpaceMetric.complexSignFlip`,
  `ProjectiveSpaceMetric.quaternionicSignFlip`: canonical geodesics, projector frame, and
  sign-flip reflections.
-/

public section

open Matrix Metric Set Quaternion
open scoped Quaternion RealInnerProductSpace RightActions

namespace ProjectiveSpaceMetric

noncomputable section

/-! ### 1. Frobenius Matrix-to-Euclidean Equivalences and Projector Embeddings -/

section Embeddings

private def realMatrixEquiv (n : ℕ) : Fin (n + 1) × Fin (n + 1) ≃ Fin ((n + 1) ^ 2) :=
  finProdFinEquiv.trans (finCongr (sq (n + 1)).symm)

private def complexMatrixEquiv (n : ℕ) :
    (Fin (n + 1) × Fin (n + 1)) × Fin 2 ≃ Fin (2 * (n + 1) ^ 2) :=
  ((realMatrixEquiv n).prodCongr (Equiv.refl (Fin 2))).trans
    (finProdFinEquiv.trans (finCongr (mul_comm _ 2)))

private def quaternionicMatrixEquiv (n : ℕ) :
    (Fin (n + 1) × Fin (n + 1)) × Fin 4 ≃ Fin (4 * (n + 1) ^ 2) :=
  ((realMatrixEquiv n).prodCongr (Equiv.refl (Fin 4))).trans
    (finProdFinEquiv.trans (finCongr (mul_comm _ 4)))

/-- Frobenius coordinate identification of `(n + 1) × (n + 1)` real matrices with
`EuclideanSpace ℝ (Fin ((n + 1) ^ 2))`. -/
def realMatrixToEuclidean (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin ((n + 1) ^ 2)) where
  toFun M := WithLp.toLp 2 fun k ↦ M ((realMatrixEquiv n).symm k).1 ((realMatrixEquiv n).symm k).2
  invFun v i j := v (realMatrixEquiv n (i, j))
  map_add' _ _ := by ext k; rfl
  map_smul' _ _ := by ext k; rfl
  left_inv M := by ext i j; simp
  right_inv v := by ext k; simp

/-- Frobenius coordinate identification of `(n + 1) × (n + 1)` complex matrices with
`EuclideanSpace ℝ (Fin (2 * (n + 1) ^ 2))`. -/
def complexMatrixToEuclidean (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * (n + 1) ^ 2)) where
  toFun M := WithLp.toLp 2 fun k ↦
    let p := (complexMatrixEquiv n).symm k
    if p.2 = 0 then (M p.1.1 p.1.2).re else (M p.1.1 p.1.2).im
  invFun v i j :=
    ⟨v (complexMatrixEquiv n ((i, j), 0)), v (complexMatrixEquiv n ((i, j), 1))⟩
  map_add' M N := by
    ext k
    simp only [PiLp.add_apply, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' r M := by
    ext k
    simp only [PiLp.smul_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  left_inv M := by
    ext i j; simp
  right_inv v := by
    ext k
    set p := (complexMatrixEquiv n).symm k with hp
    have hk : complexMatrixEquiv n p = k := Equiv.apply_symm_apply _ k
    rcases p with ⟨⟨i, j⟩, a⟩
    fin_cases a <;> simp [← hk]

/-- Frobenius coordinate identification of `(n + 1) × (n + 1)` quaternionic matrices with
`EuclideanSpace ℝ (Fin (4 * (n + 1) ^ 2))`. -/
def quaternionicMatrixToEuclidean (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (4 * (n + 1) ^ 2)) where
  toFun M := WithLp.toLp 2 fun k ↦
    let p := (quaternionicMatrixEquiv n).symm k
    Quaternion.linearIsometryEquivTuple (M p.1.1 p.1.2) p.2
  invFun v i j := Quaternion.linearIsometryEquivTuple.symm
    (WithLp.toLp 2 fun a ↦ v (quaternionicMatrixEquiv n ((i, j), a)))
  map_add' M N := by
    ext k
    simp only [PiLp.add_apply, Matrix.add_apply, map_add]
  map_smul' r M := by
    ext k
    simp only [PiLp.smul_apply, Matrix.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply]
  left_inv M := by
    apply Matrix.ext; intro i j
    simp only [Equiv.symm_apply_apply]
    have h : (WithLp.toLp 2 fun a : Fin 4 ↦
        Quaternion.linearIsometryEquivTuple (M i j) a) =
        Quaternion.linearIsometryEquivTuple (M i j) := by ext a; rfl
    rw [h, Quaternion.linearIsometryEquivTuple.symm_apply_apply]
  right_inv v := by
    ext k
    set p := (quaternionicMatrixEquiv n).symm k with hp
    have hk : quaternionicMatrixEquiv n p = k := Equiv.apply_symm_apply _ k
    rcases p with ⟨⟨i, j⟩, a⟩
    simp only [PiLp.toLp_apply, LinearIsometryEquiv.apply_symm_apply, ← hk, Equiv.symm_apply_apply]

private lemma realMatrixToEuclidean_apply_equiv (n : ℕ)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i j : Fin (n + 1)) :
    (realMatrixToEuclidean n M) (realMatrixEquiv n (i, j)) = M i j := by
  change M ((realMatrixEquiv n).symm (realMatrixEquiv n (i, j))).1
    ((realMatrixEquiv n).symm (realMatrixEquiv n (i, j))).2 = M i j
  rw [Equiv.symm_apply_apply]

private lemma complexMatrixToEuclidean_apply_equiv_zero (n : ℕ)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (i j : Fin (n + 1)) :
    (complexMatrixToEuclidean n M) (complexMatrixEquiv n ((i, j), 0)) = (M i j).re := by
  change (if ((complexMatrixEquiv n).symm (complexMatrixEquiv n ((i, j), 0))).2 = 0 then
    (M ((complexMatrixEquiv n).symm (complexMatrixEquiv n ((i, j), 0))).1.1
      ((complexMatrixEquiv n).symm (complexMatrixEquiv n ((i, j), 0))).1.2).re else _) = (M i j).re
  rw [Equiv.symm_apply_apply]; simp

private lemma complexMatrixToEuclidean_apply_equiv_one (n : ℕ)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (i j : Fin (n + 1)) :
    (complexMatrixToEuclidean n M) (complexMatrixEquiv n ((i, j), 1)) = (M i j).im := by
  change (if ((complexMatrixEquiv n).symm (complexMatrixEquiv n ((i, j), 1))).2 = 0 then _ else
    (M ((complexMatrixEquiv n).symm (complexMatrixEquiv n ((i, j), 1))).1.1
      ((complexMatrixEquiv n).symm (complexMatrixEquiv n ((i, j), 1))).1.2).im) = (M i j).im
  rw [Equiv.symm_apply_apply]; simp

private lemma quaternionicMatrixToEuclidean_apply_equiv (n : ℕ)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ) (i j : Fin (n + 1)) (a : Fin 4) :
    (quaternionicMatrixToEuclidean n M) (quaternionicMatrixEquiv n ((i, j), a)) =
      Quaternion.linearIsometryEquivTuple (M i j) a := by
  change Quaternion.linearIsometryEquivTuple
    (M ((quaternionicMatrixEquiv n).symm (quaternionicMatrixEquiv n ((i, j), a))).1.1
      ((quaternionicMatrixEquiv n).symm (quaternionicMatrixEquiv n ((i, j), a))).1.2)
    ((quaternionicMatrixEquiv n).symm (quaternionicMatrixEquiv n ((i, j), a))).2 = _
  rw [Equiv.symm_apply_apply]

/-- Frobenius inner product on `realMatrixToEuclidean n`. -/
theorem inner_realMatrixToEuclidean (n : ℕ)
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    ⟪realMatrixToEuclidean n A, realMatrixToEuclidean n B⟫ =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), A i j * B i j := by
  rw [PiLp.inner_apply, ← (realMatrixEquiv n).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, realMatrixToEuclidean_apply_equiv,
    realMatrixToEuclidean_apply_equiv, mul_comm]

/-- Frobenius inner product on `complexMatrixToEuclidean n`. -/
theorem inner_complexMatrixToEuclidean (n : ℕ)
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    ⟪complexMatrixToEuclidean n A, complexMatrixToEuclidean n B⟫ =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (star (A i j) * B i j).re := by
  rw [PiLp.inner_apply, ← (complexMatrixEquiv n).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.sum_univ_two, RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial,
    complexMatrixToEuclidean_apply_equiv_zero, complexMatrixToEuclidean_apply_equiv_zero,
    complexMatrixToEuclidean_apply_equiv_one, complexMatrixToEuclidean_apply_equiv_one]
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Frobenius inner product on `quaternionicMatrixToEuclidean n`. -/
theorem inner_quaternionicMatrixToEuclidean (n : ℕ)
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ) :
    ⟪quaternionicMatrixToEuclidean n A, quaternionicMatrixToEuclidean n B⟫ =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (star (A i j) * B i j).re := by
  rw [PiLp.inner_apply, ← (quaternionicMatrixEquiv n).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hq : ∑ a : Fin 4,
      Quaternion.linearIsometryEquivTuple (B i j) a *
        Quaternion.linearIsometryEquivTuple (A i j) a = ⟪A i j, B i j⟫ := by
    rw [← Quaternion.linearIsometryEquivTuple.inner_map_map (A i j) (B i j), PiLp.inner_apply]
    simp [RCLike.inner_apply]
  have hre : ⟪A i j, B i j⟫ = (star (A i j) * B i j).re := by
    rw [Quaternion.inner_def]
    simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star]
    ring
  simp_rw [RCLike.inner_apply, conj_trivial, quaternionicMatrixToEuclidean_apply_equiv]
  exact hq.trans hre

/-- Canonical rank-one projector embedding `ℝℙ^n → EuclideanSpace ℝ (Fin ((n + 1) ^ 2))`,
sending `[u]` to the matrix `u uᵀ` in Frobenius coordinates. -/
def realEmbed (n : ℕ) : TauCeti.RealProjectiveSpace n → EuclideanSpace ℝ (Fin ((n + 1) ^ 2)) :=
  TauCeti.RealProjectiveSpace.lift n
    (fun u ↦ realMatrixToEuclidean n (Matrix.of fun i j ↦ u.1 i * u.1 j))
    (fun u ↦ by
      congr 1; ext i j
      change (-u.1 i) * (-u.1 j) = u.1 i * u.1 j; ring)

/-- On sphere representatives, `realEmbed n (mk n u)` encodes the matrix `u i * u j`. -/
theorem realEmbed_mk (n : ℕ) (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    realEmbed n (TauCeti.RealProjectiveSpace.mk n u) =
      realMatrixToEuclidean n (Matrix.of fun i j ↦ u.1 i * u.1 j) :=
  TauCeti.RealProjectiveSpace.lift_mk n _ _ u

/-- Frobenius inner product identity on `ℝℙ^n`:
`⟪realEmbed n x, realEmbed n y⟫ = Real.cos (realDist x y) ^ 2`. -/
theorem inner_realEmbed (n : ℕ) (x y : TauCeti.RealProjectiveSpace n) :
    ⟪realEmbed n x, realEmbed n y⟫ = Real.cos (realDist x y) ^ 2 := by
  induction x using TauCeti.RealProjectiveSpace.inductionOn with | h u =>
  induction y using TauCeti.RealProjectiveSpace.inductionOn with | h v =>
  rw [realEmbed_mk, realEmbed_mk, inner_realMatrixToEuclidean, cos_realDist, realOverlap_mk,
    sq_abs, PiLp.inner_apply]
  simp only [Matrix.of_apply, RCLike.inner_apply, conj_trivial]
  have hfac : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), u.1 i * u.1 j * (v.1 i * v.1 j) =
      (∑ i : Fin (n + 1), v.1 i * u.1 i) * (∑ j : Fin (n + 1), v.1 j * u.1 j) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfac, sq]

/-- `realEmbed n` is continuous. -/
@[continuity, fun_prop]
theorem continuous_realEmbed (n : ℕ) : Continuous (realEmbed n) := by
  rw [(TauCeti.RealProjectiveSpace.isOpenQuotientMap_mk n).isQuotientMap.continuous_iff]
  have hcomp : realEmbed n ∘ TauCeti.RealProjectiveSpace.mk n =
      fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
        realMatrixToEuclidean n (Matrix.of fun i j ↦ u.1 i * u.1 j) := funext (realEmbed_mk n)
  rw [hcomp]
  exact (realMatrixToEuclidean n).toContinuousLinearEquiv.continuous.comp
    (continuous_pi fun i ↦ continuous_pi fun j ↦
      ((EuclideanSpace.proj i).continuous.comp continuous_subtype_val).mul
        ((EuclideanSpace.proj j).continuous.comp continuous_subtype_val))

/-- `realEmbed n` is injective. -/
theorem injective_realEmbed (n : ℕ) : Function.Injective (realEmbed n) := by
  intro x y hxy
  have h1 : Real.cos (realDist x y) ^ 2 = 1 := by
    rw [← inner_realEmbed, hxy, inner_realEmbed, realDist_self, Real.cos_zero, one_pow]
  have hcos : Real.cos (realDist x y) = 1 := by
    have hnn : 0 ≤ Real.cos (realDist x y) := by rw [cos_realDist]; exact realOverlap_nonneg x y
    nlinarith
  rw [cos_realDist, realOverlap_eq_one_iff] at hcos
  exact hcos

/-- Canonical rank-one Hermitian projector embedding
`ℂℙ^n → EuclideanSpace ℝ (Fin (2 * (n + 1) ^ 2))`, sending `[u]` to `u u*`. -/
def complexEmbed (n : ℕ) :
    TauCeti.ComplexProjectiveSpace n → EuclideanSpace ℝ (Fin (2 * (n + 1) ^ 2)) :=
  TauCeti.ComplexProjectiveSpace.lift n
    (fun u ↦ complexMatrixToEuclidean n (Matrix.of fun i j ↦ u.1 i * star (u.1 j)))
    (fun c u ↦ by
      congr 1; ext i j
      simp only [Matrix.of_apply, TauCeti.Sphere.coe_sphere_smul, PiLp.smul_apply, smul_eq_mul,
        star_mul]
      have hc : (c : ℂ) * star (c : ℂ) = 1 := by
        rw [mul_comm, Complex.star_def, RCLike.conj_mul, norm_eq_of_mem_sphere c]
        norm_num
      calc (c : ℂ) * u.1 i * (star (u.1 j) * star (c : ℂ))
          = ((c : ℂ) * star (c : ℂ)) * (u.1 i * star (u.1 j)) := by ring
        _ = u.1 i * star (u.1 j) := by rw [hc, one_mul])

/-- On sphere representatives, `complexEmbed n (mk n u)` encodes `u i * star (u j)`. -/
theorem complexEmbed_mk (n : ℕ) (u : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    complexEmbed n (TauCeti.ComplexProjectiveSpace.mk n u) =
      complexMatrixToEuclidean n (Matrix.of fun i j ↦ u.1 i * star (u.1 j)) :=
  TauCeti.ComplexProjectiveSpace.lift_mk n _ _ u

/-- Frobenius inner product identity on `ℂℙ^n`:
`⟪complexEmbed n x, complexEmbed n y⟫ =
  Real.cos (TauCeti.ComplexProjectiveSpace.fubiniStudyDist x y) ^ 2`. -/
theorem inner_complexEmbed (n : ℕ) (x y : TauCeti.ComplexProjectiveSpace n) :
    ⟪complexEmbed n x, complexEmbed n y⟫ =
      Real.cos (TauCeti.ComplexProjectiveSpace.fubiniStudyDist x y) ^ 2 := by
  induction x using TauCeti.ComplexProjectiveSpace.inductionOn with | h u =>
  induction y using TauCeti.ComplexProjectiveSpace.inductionOn with | h v =>
  rw [complexEmbed_mk, complexEmbed_mk, inner_complexMatrixToEuclidean,
    TauCeti.ComplexProjectiveSpace.cos_fubiniStudyDist,
    TauCeti.ComplexProjectiveSpace.innerNorm_mk]
  have hsum :
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        (star (u.1 i * star (u.1 j)) * (v.1 i * star (v.1 j))).re =
      (inner ℂ (u : EuclideanSpace ℂ (Fin (n + 1))) (v : EuclideanSpace ℂ (Fin (n + 1))) *
        star (inner ℂ (u : EuclideanSpace ℂ (Fin (n + 1)))
          (v : EuclideanSpace ℂ (Fin (n + 1))))).re := by
    simp_rw [← Complex.re_sum]
    congr 1
    rw [PiLp.inner_apply, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [RCLike.inner_apply, Complex.star_def, star_mul,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  simp only [Matrix.of_apply]
  rw [hsum, mul_comm, Complex.star_def, RCLike.conj_mul]
  norm_cast

/-- `complexEmbed n` is continuous. -/
@[continuity, fun_prop]
theorem continuous_complexEmbed (n : ℕ) : Continuous (complexEmbed n) := by
  rw [(TauCeti.ComplexProjectiveSpace.isOpenQuotientMap_mk n).isQuotientMap.continuous_iff]
  have hcomp : complexEmbed n ∘ TauCeti.ComplexProjectiveSpace.mk n =
      fun u : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ↦
        complexMatrixToEuclidean n (Matrix.of fun i j ↦ u.1 i * star (u.1 j)) :=
    funext (complexEmbed_mk n)
  rw [hcomp]
  exact (complexMatrixToEuclidean n).toContinuousLinearEquiv.continuous.comp
    (continuous_pi fun i ↦ continuous_pi fun j ↦
      ((EuclideanSpace.proj i).continuous.comp continuous_subtype_val).mul
        (continuous_star.comp ((EuclideanSpace.proj j).continuous.comp continuous_subtype_val)))

/-- `complexEmbed n` is injective. -/
theorem injective_complexEmbed (n : ℕ) : Function.Injective (complexEmbed n) := by
  intro x y hxy
  have h1 : Real.cos (TauCeti.ComplexProjectiveSpace.fubiniStudyDist x y) ^ 2 = 1 := by
    rw [← inner_complexEmbed, hxy, inner_complexEmbed,
      TauCeti.ComplexProjectiveSpace.fubiniStudyDist_self, Real.cos_zero, one_pow]
  have hcos : Real.cos (TauCeti.ComplexProjectiveSpace.fubiniStudyDist x y) = 1 := by
    have hnn : 0 ≤ Real.cos (TauCeti.ComplexProjectiveSpace.fubiniStudyDist x y) := by
      rw [TauCeti.ComplexProjectiveSpace.cos_fubiniStudyDist]
      exact TauCeti.ComplexProjectiveSpace.innerNorm_nonneg x y
    nlinarith
  rw [TauCeti.ComplexProjectiveSpace.cos_fubiniStudyDist,
    TauCeti.ComplexProjectiveSpace.innerNorm_eq_one_iff] at hcos
  exact hcos

/-- Canonical rank-one Hermitian projector embedding
`ℍℙ^n → EuclideanSpace ℝ (Fin (4 * (n + 1) ^ 2))`, sending `[u]` to `u u*`. -/
def quaternionicEmbed (n : ℕ) :
    TauCeti.QuaternionicProjectiveSpace n → EuclideanSpace ℝ (Fin (4 * (n + 1) ^ 2)) :=
  TauCeti.QuaternionicProjectiveSpace.lift n
    (fun u ↦ quaternionicMatrixToEuclidean n (Matrix.of fun i j ↦ u.1 i * star (u.1 j)))
    (fun q u ↦ by
      congr 1; apply Matrix.ext; intro i j
      have hq : (q : ℍ) * star (q : ℍ) = 1 := by
        rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self,
          norm_eq_of_mem_sphere q, mul_one, Quaternion.coe_one]
      change (u.1 i * (q : ℍ)) * star (u.1 j * (q : ℍ)) = u.1 i * star (u.1 j)
      rw [star_mul, ← mul_assoc, mul_assoc (u.1 i), hq, mul_one])

/-- On sphere representatives, `quaternionicEmbed n (mk n u)` encodes `u i * star (u j)`. -/
theorem quaternionicEmbed_mk (n : ℕ) (u : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1) :
    quaternionicEmbed n (TauCeti.QuaternionicProjectiveSpace.mk n u) =
      quaternionicMatrixToEuclidean n (Matrix.of fun i j ↦ u.1 i * star (u.1 j)) :=
  TauCeti.QuaternionicProjectiveSpace.lift_mk n _ _ u

private lemma quat_re_mul_comm (p q : ℍ) : (p * q).re = (q * p).re := by
  simp only [Quaternion.re_mul]; ring

/-- Frobenius inner product identity on `ℍℙ^n`:
`⟪quaternionicEmbed n x, quaternionicEmbed n y⟫ = Real.cos (quaternionicDist x y) ^ 2`. -/
theorem inner_quaternionicEmbed (n : ℕ) (x y : TauCeti.QuaternionicProjectiveSpace n) :
    ⟪quaternionicEmbed n x, quaternionicEmbed n y⟫ = Real.cos (quaternionicDist x y) ^ 2 := by
  induction x using TauCeti.QuaternionicProjectiveSpace.inductionOn with | h u =>
  induction y using TauCeti.QuaternionicProjectiveSpace.inductionOn with | h v =>
  rw [quaternionicEmbed_mk, quaternionicEmbed_mk, inner_quaternionicMatrixToEuclidean,
    cos_quaternionicDist, quaternionicOverlap_mk]
  let reHom : ℍ →+ ℝ := ⟨⟨QuaternionAlgebra.re, rfl⟩, fun _ _ ↦ rfl⟩
  have hterm : ∀ i j : Fin (n + 1),
      (star (u.1 i * star (u.1 j)) * (v.1 i * star (v.1 j))).re =
        ((star (v.1 j) * u.1 j) * (star (u.1 i) * v.1 i)).re := fun i j ↦ by
    rw [star_mul, star_star]
    calc ((u.1 j * star (u.1 i)) * (v.1 i * star (v.1 j))).re
        = ((u.1 j * (star (u.1 i) * v.1 i)) * star (v.1 j)).re := by
          rw [← mul_assoc (u.1 j * star (u.1 i)), mul_assoc (u.1 j)]
      _ = (star (v.1 j) * (u.1 j * (star (u.1 i) * v.1 i))).re := quat_re_mul_comm _ _
      _ = ((star (v.1 j) * u.1 j) * (star (u.1 i) * v.1 i)).re := by rw [← mul_assoc]
  have hsum :
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        (star (u.1 i * star (u.1 j)) * (v.1 i * star (v.1 j))).re =
      (star (∑ i : Fin (n + 1), star (u.1 i) * v.1 i) *
        (∑ i : Fin (n + 1), star (u.1 i) * v.1 i)).re := by
    simp_rw [hterm]
    rw [Finset.sum_comm]
    change ∑ j : Fin (n + 1), ∑ i : Fin (n + 1),
      reHom ((star (v.1 j) * u.1 j) * (star (u.1 i) * v.1 i)) =
      reHom (star (∑ i : Fin (n + 1), star (u.1 i) * v.1 i) *
        (∑ i : Fin (n + 1), star (u.1 i) * v.1 i))
    simp_rw [← map_sum]
    congr 1
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, star_mul, star_star]
  simp only [Matrix.of_apply]
  rw [hsum, Quaternion.star_mul_self, Quaternion.re_coe, Quaternion.normSq_eq_norm_mul_self, sq]

/-- `quaternionicEmbed n` is continuous. -/
@[continuity, fun_prop]
theorem continuous_quaternionicEmbed (n : ℕ) : Continuous (quaternionicEmbed n) := by
  rw [(TauCeti.QuaternionicProjectiveSpace.isOpenQuotientMap_mk n).isQuotientMap.continuous_iff]
  have hcomp : quaternionicEmbed n ∘ TauCeti.QuaternionicProjectiveSpace.mk n =
      fun u : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1 ↦
        quaternionicMatrixToEuclidean n (Matrix.of fun i j ↦ u.1 i * star (u.1 j)) :=
    funext (quaternionicEmbed_mk n)
  rw [hcomp]
  exact (quaternionicMatrixToEuclidean n).toContinuousLinearEquiv.continuous.comp
    (continuous_pi fun i ↦ continuous_pi fun j ↦
      ((continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)).mul
        (continuous_star.comp ((continuous_apply j).comp
          ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val))))

/-- `quaternionicEmbed n` is injective. -/
theorem injective_quaternionicEmbed (n : ℕ) : Function.Injective (quaternionicEmbed n) := by
  intro x y hxy
  have h1 : Real.cos (quaternionicDist x y) ^ 2 = 1 := by
    rw [← inner_quaternionicEmbed, hxy, inner_quaternionicEmbed, quaternionicDist_self,
      Real.cos_zero, one_pow]
  have hcos : Real.cos (quaternionicDist x y) = 1 := by
    have hnn : 0 ≤ Real.cos (quaternionicDist x y) := by
      rw [cos_quaternionicDist]; exact quaternionicOverlap_nonneg x y
    nlinarith
  rw [cos_quaternionicDist, quaternionicOverlap_eq_one_iff] at hcos
  exact hcos

end Embeddings

/-! ### 2. Group Actions and Ambient Linear Orthogonal Extensions -/

section GroupActions

/-- Orthogonal group action on `TauCeti.RealProjectiveSpace n`. -/
def realAction {n : ℕ} (A : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) :
    TauCeti.RealProjectiveSpace n → TauCeti.RealProjectiveSpace n :=
  TauCeti.RealProjectiveSpace.lift n
    (fun u ↦ TauCeti.RealProjectiveSpace.mk n (Matrix.UnitaryGroup.toLinearIsometryEquiv A • u))
    (fun u ↦ by
      have hneg : Matrix.UnitaryGroup.toLinearIsometryEquiv A • (-u) =
          -(Matrix.UnitaryGroup.toLinearIsometryEquiv A • u) := Subtype.ext (by
        ext k
        simp [LinearIsometryEquiv.coe_smul_unitSphere,
          Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.mulVec_neg])
      rw [hneg, TauCeti.RealProjectiveSpace.mk_neg])

/-- Action of `O(n + 1)` on sphere representatives of `ℝℙ^n`. -/
@[simp]
theorem realAction_mk {n : ℕ} (A : Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    realAction A (TauCeti.RealProjectiveSpace.mk n u) =
      TauCeti.RealProjectiveSpace.mk n (Matrix.UnitaryGroup.toLinearIsometryEquiv A • u) :=
  TauCeti.RealProjectiveSpace.lift_mk n _ _ u

/-- Identity action property for `realAction`. -/
@[simp]
theorem realAction_one {n : ℕ} (x : TauCeti.RealProjectiveSpace n) :
    realAction (1 : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) x = x := by
  induction x using TauCeti.RealProjectiveSpace.inductionOn with | h u =>
  rw [realAction_mk, map_one, one_smul]

/-- Associativity of `realAction` with respect to multiplication in `O(n + 1)`. -/
theorem realAction_mul {n : ℕ} (A B : Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (x : TauCeti.RealProjectiveSpace n) :
    realAction (A * B) x = realAction A (realAction B x) := by
  induction x using TauCeti.RealProjectiveSpace.inductionOn with | h u =>
  rw [realAction_mk, realAction_mk, realAction_mk, map_mul, mul_smul]

/-- Continuity of `realAction A`. -/
@[continuity, fun_prop]
theorem continuous_realAction {n : ℕ} (A : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) :
    Continuous (realAction A) := by
  rw [(TauCeti.RealProjectiveSpace.isOpenQuotientMap_mk n).isQuotientMap.continuous_iff]
  have hcomp : realAction A ∘ TauCeti.RealProjectiveSpace.mk n =
      TauCeti.RealProjectiveSpace.mk n ∘
        (Matrix.UnitaryGroup.toLinearIsometryEquiv A).unitSphereIsometryEquiv :=
    funext fun u ↦ by rw [Function.comp_apply, Function.comp_apply, realAction_mk,
      LinearIsometryEquiv.unitSphereIsometryEquiv_apply_eq_smul]
  rw [hcomp]
  exact (TauCeti.RealProjectiveSpace.continuous_mk n).comp
    (Matrix.UnitaryGroup.toLinearIsometryEquiv A).unitSphereIsometryEquiv.continuous

/-- `O(n + 1)` acts by isometries for `realDist`. -/
@[simp]
theorem realDist_realAction {n : ℕ} (A : Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (x y : TauCeti.RealProjectiveSpace n) :
    realDist (realAction A x) (realAction A y) = realDist x y := by
  induction x using TauCeti.RealProjectiveSpace.inductionOn with | h u =>
  induction y using TauCeti.RealProjectiveSpace.inductionOn with | h v =>
  rw [realAction_mk, realAction_mk, realDist_mk, realDist_mk,
    LinearIsometryEquiv.coe_smul_unitSphere, LinearIsometryEquiv.coe_smul_unitSphere,
    LinearIsometryEquiv.inner_map_map]

/-- `Sp(n + 1)` acts by isometries for `quaternionicDist`. -/
@[simp]
theorem quaternionicDist_smul {n : ℕ}
    (A : unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ))
    (x y : TauCeti.QuaternionicProjectiveSpace n) :
    quaternionicDist (A • x) (A • y) = quaternionicDist x y := by
  induction x using TauCeti.QuaternionicProjectiveSpace.inductionOn with | h u =>
  induction y using TauCeti.QuaternionicProjectiveSpace.inductionOn with | h v =>
  rw [TauCeti.QuaternionicProjectiveSpace.smul_mk, TauCeti.QuaternionicProjectiveSpace.smul_mk,
    quaternionicDist_mk, quaternionicDist_mk]
  congr 2
  simp only [TauCeti.coe_quaternionUnitary_smul_sphere, TauCeti.quaternionUnitaryIsometry_apply,
    PiLp.toLp_apply]
  change star (A.1 *ᵥ WithLp.ofLp u.1) ⬝ᵥ (A.1 *ᵥ WithLp.ofLp v.1) =
    star (WithLp.ofLp u.1) ⬝ᵥ WithLp.ofLp v.1
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    ← Matrix.star_eq_conjTranspose, A.2.1, Matrix.vecMul_one]

private lemma sum_norm_sq_unitary_mul {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix.unitaryGroup (Fin (n + 1)) 𝕜) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) :
    ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ‖(A.1 * M) i j‖ ^ 2 =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ‖M i j‖ ^ 2 := by
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i j ↦ ‖M i j‖ ^ 2)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcol := congrArg (fun x : ℝ ↦ x ^ 2)
    ((Matrix.UnitaryGroup.toLinearIsometryEquiv A).norm_map (WithLp.toLp 2 (M.col j)))
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] at hcol
  simpa [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.mul_apply, Matrix.mulVec,
    dotProduct, Matrix.col_apply] using hcol

private lemma sum_norm_sq_unitary_conj {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix.unitaryGroup (Fin (n + 1)) 𝕜) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) :
    ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ‖(A.1 * M * star A.1) i j‖ ^ 2 =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ‖M i j‖ ^ 2 := by
  have hstar : ∀ N : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜,
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ‖(star N) i j‖ ^ 2 =
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ‖N i j‖ ^ 2 := fun N ↦ by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Matrix.star_apply]
  calc ∑ i, ∑ j, ‖(A.1 * M * star A.1) i j‖ ^ 2
      = ∑ i, ∑ j, ‖(star (A.1 * M * star A.1)) i j‖ ^ 2 := (hstar _).symm
    _ = ∑ i, ∑ j, ‖(A.1 * star (A.1 * M)) i j‖ ^ 2 := by simp only [star_mul, star_star]
    _ = ∑ i, ∑ j, ‖(star (A.1 * M)) i j‖ ^ 2 := sum_norm_sq_unitary_mul A _
    _ = ∑ i, ∑ j, ‖(A.1 * M) i j‖ ^ 2 := hstar _
    _ = ∑ i, ∑ j, ‖M i j‖ ^ 2 := sum_norm_sq_unitary_mul A M

private lemma sum_norm_sq_quat_unitary_mul {n : ℕ}
    (A : unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ))
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ) :
    ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ‖(A.1 * M) i j‖ ^ 2 =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ‖M i j‖ ^ 2 := by
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i j ↦ ‖M i j‖ ^ 2)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcol := congrArg (fun x : ℝ ↦ x ^ 2)
    ((TauCeti.quaternionUnitaryIsometry (Fin (n + 1)) A).norm_map (WithLp.toLp 2 (M.col j)))
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] at hcol
  simpa [TauCeti.quaternionUnitaryIsometry_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Matrix.col_apply] using hcol

private lemma sum_norm_sq_quat_unitary_conj {n : ℕ}
    (A : unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ))
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ) :
    ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ‖(A.1 * M * star A.1) i j‖ ^ 2 =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ‖M i j‖ ^ 2 := by
  have hstar : ∀ N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ,
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ‖(star N) i j‖ ^ 2 =
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ‖N i j‖ ^ 2 := fun N ↦ by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Matrix.star_apply]
  calc ∑ i, ∑ j, ‖(A.1 * M * star A.1) i j‖ ^ 2
      = ∑ i, ∑ j, ‖(star (A.1 * M * star A.1)) i j‖ ^ 2 := (hstar _).symm
    _ = ∑ i, ∑ j, ‖(A.1 * star (A.1 * M)) i j‖ ^ 2 := by simp only [star_mul, star_star]
    _ = ∑ i, ∑ j, ‖(star (A.1 * M)) i j‖ ^ 2 := sum_norm_sq_quat_unitary_mul A _
    _ = ∑ i, ∑ j, ‖(A.1 * M) i j‖ ^ 2 := hstar _
    _ = ∑ i, ∑ j, ‖M i j‖ ^ 2 := sum_norm_sq_quat_unitary_mul A M

private def realMatConj {n : ℕ} (A : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ ≃ₗ[ℝ] Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ where
  toFun M := A.1 * M * star A.1
  invFun M := star A.1 * M * A.1
  map_add' M N := by simp [mul_add, add_mul]
  map_smul' r M := by simp
  left_inv M := by
    have h1 : star A.1 * A.1 = 1 := A.2.1
    have h2 : A.1 * star A.1 = 1 := A.2.2
    calc star A.1 * (A.1 * M * star A.1) * A.1
        = (star A.1 * A.1) * M * (star A.1 * A.1) := by simp only [mul_assoc]
      _ = M := by rw [h1, one_mul, mul_one]
  right_inv M := by
    have h2 : A.1 * star A.1 = 1 := A.2.2
    calc A.1 * (star A.1 * M * A.1) * star A.1
        = (A.1 * star A.1) * M * (A.1 * star A.1) := by simp only [mul_assoc]
      _ = M := by rw [h2, one_mul, mul_one]

/-- Linear orthogonal extension on `EuclideanSpace ℝ (Fin ((n + 1) ^ 2))` of the `O(n + 1)`
action on `ℝℙ^n` via conjugation `M ↦ A M Aᵀ`. -/
def realEmbedAction {n : ℕ} (A : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) :
    EuclideanSpace ℝ (Fin ((n + 1) ^ 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin ((n + 1) ^ 2)) where
  toLinearEquiv :=
    ((realMatrixToEuclidean n).symm.trans (realMatConj A)).trans (realMatrixToEuclidean n)
  norm_map' v := by
    set M := (realMatrixToEuclidean n).symm v
    have hv : realMatrixToEuclidean n M = v := (realMatrixToEuclidean n).apply_symm_apply v
    have hsq : ‖realMatrixToEuclidean n (A.1 * M * star A.1)‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_realMatrixToEuclidean, ← hv,
        ← real_inner_self_eq_norm_sq, inner_realMatrixToEuclidean]
      simpa only [← sq, Real.norm_eq_abs, sq_abs] using sum_norm_sq_unitary_conj A M
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Equivariance of `realEmbed n` under `O(n + 1)`. -/
theorem realEmbed_realAction {n : ℕ} (A : Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (x : TauCeti.RealProjectiveSpace n) :
    realEmbed n (realAction A x) = realEmbedAction A (realEmbed n x) := by
  induction x using TauCeti.RealProjectiveSpace.inductionOn with | h u =>
  rw [realAction_mk, realEmbed_mk, realEmbed_mk]
  change realMatrixToEuclidean n _ =
    realMatrixToEuclidean n (A.1 * ((realMatrixToEuclidean n).symm
      (realMatrixToEuclidean n _)) * star A.1)
  rw [(realMatrixToEuclidean n).symm_apply_apply]
  congr 1; apply Matrix.ext; intro i j
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.star_apply, star_trivial,
    LinearIsometryEquiv.coe_smul_unitSphere, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply,
    PiLp.toLp_apply, Matrix.mulVec, dotProduct]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private def complexMatConj {n : ℕ} (A : Matrix.unitaryGroup (Fin (n + 1)) ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ ≃ₗ[ℝ] Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ where
  toFun M := A.1 * M * star A.1
  invFun M := star A.1 * M * A.1
  map_add' M N := by simp [mul_add, add_mul]
  map_smul' r M := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, Complex.real_smul, RingHom.id_apply,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  left_inv M := by
    have h1 : star A.1 * A.1 = 1 := A.2.1
    calc star A.1 * (A.1 * M * star A.1) * A.1
        = (star A.1 * A.1) * M * (star A.1 * A.1) := by simp only [mul_assoc]
      _ = M := by rw [h1, one_mul, mul_one]
  right_inv M := by
    have h2 : A.1 * star A.1 = 1 := A.2.2
    calc A.1 * (star A.1 * M * A.1) * star A.1
        = (A.1 * star A.1) * M * (A.1 * star A.1) := by simp only [mul_assoc]
      _ = M := by rw [h2, one_mul, mul_one]

/-- Linear orthogonal extension on `EuclideanSpace ℝ (Fin (2 * (n + 1) ^ 2))` of the `U(n + 1)`
action on `ℂℙ^n` via conjugation `M ↦ A M A*`. -/
def complexEmbedAction {n : ℕ} (A : Matrix.unitaryGroup (Fin (n + 1)) ℂ) :
    EuclideanSpace ℝ (Fin (2 * (n + 1) ^ 2)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (2 * (n + 1) ^ 2)) where
  toLinearEquiv :=
    ((complexMatrixToEuclidean n).symm.trans (complexMatConj A)).trans (complexMatrixToEuclidean n)
  norm_map' v := by
    set M := (complexMatrixToEuclidean n).symm v
    have hv : complexMatrixToEuclidean n M = v := (complexMatrixToEuclidean n).apply_symm_apply v
    have hsq : ‖complexMatrixToEuclidean n (A.1 * M * star A.1)‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_complexMatrixToEuclidean, ← hv,
        ← real_inner_self_eq_norm_sq, inner_complexMatrixToEuclidean]
      have hre_sq : ∀ N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
          ∑ i, ∑ j, (star (N i j) * N i j).re = ∑ i, ∑ j, ‖N i j‖ ^ 2 := fun N ↦
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [Complex.star_def, RCLike.conj_mul]; norm_cast
      rw [hre_sq, hre_sq]
      exact sum_norm_sq_unitary_conj A M
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Equivariance of `complexEmbed n` under `U(n + 1)`. -/
theorem complexEmbed_smul {n : ℕ} (A : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (x : TauCeti.ComplexProjectiveSpace n) :
    complexEmbed n (A • x) = complexEmbedAction A (complexEmbed n x) := by
  induction x using TauCeti.ComplexProjectiveSpace.inductionOn with | h u =>
  rw [TauCeti.ComplexProjectiveSpace.smul_mk, complexEmbed_mk, complexEmbed_mk]
  change complexMatrixToEuclidean n _ =
    complexMatrixToEuclidean n (A.1 * ((complexMatrixToEuclidean n).symm
      (complexMatrixToEuclidean n _)) * star A.1)
  rw [(complexMatrixToEuclidean n).symm_apply_apply]
  congr 1; apply Matrix.ext; intro i j
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.star_apply,
    LinearIsometryEquiv.coe_smul_unitSphere, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply,
    PiLp.toLp_apply, Matrix.mulVec, dotProduct, star_sum, star_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private def quatMatConj {n : ℕ} (A : unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ ≃ₗ[ℝ] Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ where
  toFun M := A.1 * M * star A.1
  invFun M := star A.1 * M * A.1
  map_add' M N := by simp [mul_add, add_mul]
  map_smul' r M := by simp
  left_inv M := by
    have h1 : star A.1 * A.1 = 1 := A.2.1
    calc star A.1 * (A.1 * M * star A.1) * A.1
        = (star A.1 * A.1) * M * (star A.1 * A.1) := by simp only [mul_assoc]
      _ = M := by rw [h1, one_mul, mul_one]
  right_inv M := by
    have h2 : A.1 * star A.1 = 1 := A.2.2
    calc A.1 * (star A.1 * M * A.1) * star A.1
        = (A.1 * star A.1) * M * (A.1 * star A.1) := by simp only [mul_assoc]
      _ = M := by rw [h2, one_mul, mul_one]

/-- Linear orthogonal extension on `EuclideanSpace ℝ (Fin (4 * (n + 1) ^ 2))` of the `Sp(n + 1)`
action on `ℍℙ^n` via conjugation `M ↦ A M A*`. -/
def quaternionicEmbedAction {n : ℕ} (A : unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ)) :
    EuclideanSpace ℝ (Fin (4 * (n + 1) ^ 2)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (4 * (n + 1) ^ 2)) where
  toLinearEquiv :=
    ((quaternionicMatrixToEuclidean n).symm.trans (quatMatConj A)).trans
      (quaternionicMatrixToEuclidean n)
  norm_map' v := by
    set M := (quaternionicMatrixToEuclidean n).symm v
    have hv : quaternionicMatrixToEuclidean n M = v :=
      (quaternionicMatrixToEuclidean n).apply_symm_apply v
    have hsq : ‖quaternionicMatrixToEuclidean n (A.1 * M * star A.1)‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_quaternionicMatrixToEuclidean, ← hv,
        ← real_inner_self_eq_norm_sq, inner_quaternionicMatrixToEuclidean]
      have hre_sq : ∀ N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ,
          ∑ i, ∑ j, (star (N i j) * N i j).re = ∑ i, ∑ j, ‖N i j‖ ^ 2 := fun N ↦
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [Quaternion.star_mul_self, Quaternion.re_coe, Quaternion.normSq_eq_norm_mul_self, sq]
      rw [hre_sq, hre_sq]
      exact sum_norm_sq_quat_unitary_conj A M
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Equivariance of `quaternionicEmbed n` under `Sp(n + 1)`. -/
theorem quaternionicEmbed_smul {n : ℕ} (A : unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ))
    (x : TauCeti.QuaternionicProjectiveSpace n) :
    quaternionicEmbed n (A • x) = quaternionicEmbedAction A (quaternionicEmbed n x) := by
  induction x using TauCeti.QuaternionicProjectiveSpace.inductionOn with | h u =>
  rw [TauCeti.QuaternionicProjectiveSpace.smul_mk, quaternionicEmbed_mk, quaternionicEmbed_mk]
  change quaternionicMatrixToEuclidean n _ =
    quaternionicMatrixToEuclidean n (A.1 * ((quaternionicMatrixToEuclidean n).symm
      (quaternionicMatrixToEuclidean n _)) * star A.1)
  rw [(quaternionicMatrixToEuclidean n).symm_apply_apply]
  congr 1; apply Matrix.ext; intro i j
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.star_apply,
    TauCeti.coe_quaternionUnitary_smul_sphere, TauCeti.quaternionUnitaryIsometry_apply,
    PiLp.toLp_apply, Matrix.mulVec, dotProduct, star_sum, star_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ by simp only [mul_assoc]

end GroupActions

/-! ### 3. Canonical Geodesics and Sign-Flip Isometries -/

section Geodesics

private def idx1 {n : ℕ} (hn : 1 ≤ n) : Fin (n + 1) := ⟨1, Nat.succ_lt_succ hn⟩

private lemma zero_ne_idx1 {n : ℕ} (hn : 1 ≤ n) : (0 : Fin (n + 1)) ≠ idx1 hn := by
  intro h; have := congrArg Fin.val h; simp [idx1] at this

/-- Sphere representative `cos θ · e₀ + sin θ · e₁` for the canonical geodesic in `ℝℙ^n`. -/
def realGeodesicSphere {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  ⟨Real.cos θ • EuclideanSpace.single 0 1 + Real.sin θ • EuclideanSpace.single (idx1 hn) 1, by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖Real.cos θ • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) +
        Real.sin θ • EuclideanSpace.single (idx1 hn) (1 : ℝ)‖ ^ 2 = 1 := by
      have hne := zero_ne_idx1 hn
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        EuclideanSpace.inner_single_left, PiLp.single_apply, ite_eq_right_iff.mpr (fun h ↦
          absurd h hne)]
      simp [Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (Real.cos θ • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) +
      Real.sin θ • EuclideanSpace.single (idx1 hn) (1 : ℝ))]⟩

/-- Underlying Euclidean vector of `realGeodesicSphere hn θ`. -/
@[simp]
theorem realGeodesicSphere_coe {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    (realGeodesicSphere hn θ : EuclideanSpace ℝ (Fin (n + 1))) =
      Real.cos θ • EuclideanSpace.single 0 1 +
        Real.sin θ • EuclideanSpace.single ⟨1, Nat.succ_lt_succ hn⟩ 1 := by rfl

/-- Canonical unit-speed geodesic `θ ↦ [cos θ · e₀ + sin θ · e₁]` in `ℝℙ^n` (`1 ≤ n`). -/
def realGeodesicPoint {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) : TauCeti.RealProjectiveSpace n :=
  TauCeti.RealProjectiveSpace.mk n (realGeodesicSphere hn θ)

/-- Definitional formula for `realGeodesicPoint hn θ`. -/
theorem realGeodesicPoint_def {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    realGeodesicPoint hn θ = TauCeti.RealProjectiveSpace.mk n (realGeodesicSphere hn θ) := by rfl

/-- `realDist (realGeodesicPoint hn 0) (realGeodesicPoint hn θ) = θ` for `θ ∈ [0, π / 2]`. -/
theorem realDist_geodesicPoint {n : ℕ} (hn : 1 ≤ n) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
    realDist (realGeodesicPoint hn 0) (realGeodesicPoint hn θ) = θ := by
  rw [realGeodesicPoint_def, realGeodesicPoint_def, realDist_mk]
  have hinner :
      ⟪(realGeodesicSphere hn 0 : EuclideanSpace ℝ (Fin (n + 1))),
        (realGeodesicSphere hn θ : EuclideanSpace ℝ (Fin (n + 1)))⟫ = Real.cos θ := by
    have hne := zero_ne_idx1 hn
    simp [realGeodesicSphere, inner_add_right, inner_smul_right,
      EuclideanSpace.inner_single_left, hne]
  rw [hinner, abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩)]
  exact Real.arccos_cos hθ.1 (by linarith [Real.pi_pos, hθ.2])

/-- Basis projector `E₀ = realEmbed n (realGeodesicPoint hn 0)` in Frobenius space. -/
def realE₀ {n : ℕ} (hn : 1 ≤ n) : EuclideanSpace ℝ (Fin ((n + 1) ^ 2)) :=
  realEmbed n (realGeodesicPoint hn 0)

/-- Basis projector `E₁ = realEmbed n (realGeodesicPoint hn (π / 2))` in Frobenius space. -/
def realE₁ {n : ℕ} (hn : 1 ≤ n) : EuclideanSpace ℝ (Fin ((n + 1) ^ 2)) :=
  realEmbed n (realGeodesicPoint hn (Real.pi / 2))

/-- Off-diagonal symmetric Frobenius basis vector `E₂ = E_{0,1} + E_{1,0}` for `ℝℙ^n`. -/
def realE₂ {n : ℕ} (hn : 1 ≤ n) : EuclideanSpace ℝ (Fin ((n + 1) ^ 2)) :=
  realMatrixToEuclidean n (Matrix.of fun i j ↦
    if (i = 0 ∧ j = idx1 hn) ∨ (i = idx1 hn ∧ j = 0) then 1 else 0)

/-- Exact trigonometric expansion of the embedded geodesic in `ℝℙ^n`:
`realEmbed n (realGeodesicPoint hn θ) = cos² θ • E₀ + sin² θ • E₁ + (sin θ * cos θ) • E₂`. -/
theorem realEmbed_geodesicPoint {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    realEmbed n (realGeodesicPoint hn θ) =
      Real.cos θ ^ 2 • realE₀ hn + Real.sin θ ^ 2 • realE₁ hn +
        (Real.sin θ * Real.cos θ) • realE₂ hn := by
  simp only [realGeodesicPoint, realE₀, realE₁, realE₂, realEmbed_mk, ← map_smul, ← map_add]
  congr 1; ext i j
  have hne : (0 : Fin (n + 1)) ≠ idx1 hn := zero_ne_idx1 hn
  simp only [realGeodesicSphere, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, Real.cos_zero, Real.sin_zero,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  by_cases hi0 : i = 0 <;> by_cases hi1 : i = idx1 hn <;>
    by_cases hj0 : j = 0 <;> by_cases hj1 : j = idx1 hn <;>
    simp_all [hne.symm] <;> ring

/-- Sign-flip orthogonal matrix `diag(1, -1, 1, ..., 1)` in `O(n + 1)`. -/
def realSignFlip {n : ℕ} (hn : 1 ≤ n) : Matrix.orthogonalGroup (Fin (n + 1)) ℝ :=
  ⟨Matrix.diagonal (fun k : Fin (n + 1) ↦ if k = idx1 hn then (-1 : ℝ) else 1), by
    let d : Fin (n + 1) → ℝ := fun k ↦ if k = idx1 hn then (-1 : ℝ) else 1
    have hstar : star (Matrix.diagonal d) = Matrix.diagonal d := by
      apply Matrix.ext; intro i j
      simp only [Matrix.star_apply, Matrix.diagonal_apply, star_trivial]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    have hmul : Matrix.diagonal d * Matrix.diagonal d = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one (n := Fin (n + 1)) (α := ℝ) using 1
      congr 1; funext k; dsimp only [d]; split_ifs <;> norm_num
    exact ⟨by rw [hstar, hmul], by rw [hstar, hmul]⟩⟩

/-- `realSignFlip hn` fixes `realGeodesicPoint hn 0` and negates the geodesic parameter `θ`. -/
theorem realAction_realSignFlip_geodesicPoint {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    realAction (realSignFlip hn) (realGeodesicPoint hn 0) = realGeodesicPoint hn 0 ∧
      realAction (realSignFlip hn) (realGeodesicPoint hn θ) = realGeodesicPoint hn (-θ) := by
  have hstep : ∀ φ : ℝ,
      realAction (realSignFlip hn) (realGeodesicPoint hn φ) = realGeodesicPoint hn (-φ) := by
    intro φ
    rw [realGeodesicPoint_def, realGeodesicPoint_def, realAction_mk]
    congr 1; apply Subtype.ext; ext k
    simp only [LinearIsometryEquiv.coe_smul_unitSphere,
      Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, realSignFlip, realGeodesicSphere,
      PiLp.toLp_apply, Matrix.mulVec_diagonal, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply, Real.cos_neg, Real.sin_neg]
    by_cases hk1 : k = idx1 hn
    · subst hk1; simp [(zero_ne_idx1 hn).symm]
    · simp [hk1]
  exact ⟨by simpa using hstep 0, hstep θ⟩

/-- Sphere representative `cos θ · e₀ + sin θ · e₁` for the canonical geodesic in `ℂℙ^n`. -/
def complexGeodesicSphere {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 :=
  ⟨(Real.cos θ : ℂ) • EuclideanSpace.single 0 1 +
      (Real.sin θ : ℂ) • EuclideanSpace.single (idx1 hn) 1, by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(Real.cos θ : ℂ) • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℂ) +
        (Real.sin θ : ℂ) • EuclideanSpace.single (idx1 hn) (1 : ℂ)‖ ^ 2 = 1 := by
      rw [norm_add_sq (𝕜 := ℂ), norm_smul, norm_smul, EuclideanSpace.single,
        EuclideanSpace.single, PiLp.norm_single, PiLp.norm_single, norm_one, mul_one, mul_one,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
        inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_left, PiLp.single_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (zero_ne_idx1 hn))]
      simp [Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg ((Real.cos θ : ℂ) • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℂ) +
      (Real.sin θ : ℂ) • EuclideanSpace.single (idx1 hn) (1 : ℂ))]⟩

/-- Underlying complex Euclidean vector of `complexGeodesicSphere hn θ`. -/
@[simp]
theorem complexGeodesicSphere_coe {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    (complexGeodesicSphere hn θ : EuclideanSpace ℂ (Fin (n + 1))) =
      (Real.cos θ : ℂ) • EuclideanSpace.single 0 1 +
        (Real.sin θ : ℂ) • EuclideanSpace.single ⟨1, Nat.succ_lt_succ hn⟩ 1 := by rfl

/-- Canonical unit-speed geodesic `θ ↦ [cos θ · e₀ + sin θ · e₁]` in `ℂℙ^n` (`1 ≤ n`). -/
def complexGeodesicPoint {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) : TauCeti.ComplexProjectiveSpace n :=
  TauCeti.ComplexProjectiveSpace.mk n (complexGeodesicSphere hn θ)

/-- Definitional formula for `complexGeodesicPoint hn θ`. -/
theorem complexGeodesicPoint_def {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    complexGeodesicPoint hn θ =
      TauCeti.ComplexProjectiveSpace.mk n (complexGeodesicSphere hn θ) := by rfl

/-- `TauCeti.ComplexProjectiveSpace.fubiniStudyDist (complexGeodesicPoint hn 0)
(complexGeodesicPoint hn θ) = θ` on `[0, π / 2]`. -/
theorem complexDist_geodesicPoint {n : ℕ} (hn : 1 ≤ n) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
    TauCeti.ComplexProjectiveSpace.fubiniStudyDist (complexGeodesicPoint hn 0)
      (complexGeodesicPoint hn θ) = θ := by
  rw [complexGeodesicPoint_def, complexGeodesicPoint_def,
    TauCeti.ComplexProjectiveSpace.fubiniStudyDist_def,
    TauCeti.ComplexProjectiveSpace.innerNorm_mk]
  have hinner :
      inner ℂ (complexGeodesicSphere hn 0 : EuclideanSpace ℂ (Fin (n + 1)))
        (complexGeodesicSphere hn θ : EuclideanSpace ℂ (Fin (n + 1))) = (Real.cos θ : ℂ) := by
    have hne := zero_ne_idx1 hn
    simp [complexGeodesicSphere, inner_add_right, inner_smul_right,
      EuclideanSpace.inner_single_left, hne]
  rw [hinner, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩)]
  exact Real.arccos_cos hθ.1 (by linarith [Real.pi_pos, hθ.2])

/-- Basis projector `E₀ = complexEmbed n (complexGeodesicPoint hn 0)`. -/
def complexE₀ {n : ℕ} (hn : 1 ≤ n) : EuclideanSpace ℝ (Fin (2 * (n + 1) ^ 2)) :=
  complexEmbed n (complexGeodesicPoint hn 0)

/-- Basis projector `E₁ = complexEmbed n (complexGeodesicPoint hn (π / 2))`. -/
def complexE₁ {n : ℕ} (hn : 1 ≤ n) : EuclideanSpace ℝ (Fin (2 * (n + 1) ^ 2)) :=
  complexEmbed n (complexGeodesicPoint hn (Real.pi / 2))

/-- Off-diagonal symmetric Frobenius basis vector `E₂ = E_{0,1} + E_{1,0}` for `ℂℙ^n`. -/
def complexE₂ {n : ℕ} (hn : 1 ≤ n) : EuclideanSpace ℝ (Fin (2 * (n + 1) ^ 2)) :=
  complexMatrixToEuclidean n (Matrix.of fun i j ↦
    if (i = 0 ∧ j = idx1 hn) ∨ (i = idx1 hn ∧ j = 0) then (1 : ℂ) else 0)

/-- Exact trigonometric expansion of the embedded geodesic in `ℂℙ^n`:
`complexEmbed n (complexGeodesicPoint hn θ) = cos² θ • E₀ + sin² θ • E₁ + (sin θ * cos θ) • E₂`. -/
theorem complexEmbed_geodesicPoint {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    complexEmbed n (complexGeodesicPoint hn θ) =
      Real.cos θ ^ 2 • complexE₀ hn + Real.sin θ ^ 2 • complexE₁ hn +
        (Real.sin θ * Real.cos θ) • complexE₂ hn := by
  simp only [complexGeodesicPoint, complexE₀, complexE₁, complexE₂, complexEmbed_mk, ← map_smul,
    ← map_add]
  congr 1; apply Matrix.ext; intro i j
  have hne : (0 : Fin (n + 1)) ≠ idx1 hn := zero_ne_idx1 hn
  have hval : ∀ (φ : ℝ) (k : Fin (n + 1)),
      (complexGeodesicSphere hn φ : EuclideanSpace ℂ (Fin (n + 1))) k =
        ((if k = 0 then Real.cos φ else if k = idx1 hn then Real.sin φ else 0 : ℝ) : ℂ) := by
    intro φ k
    simp only [complexGeodesicSphere, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply]
    by_cases hk0 : k = 0
    · subst hk0; simp [hne]
    · by_cases hk1 : k = idx1 hn
      · subst hk1; simp [hk0]
      · simp [hk0, hk1]
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
    Complex.star_def, hval, Complex.conj_ofReal, Real.cos_zero, Real.sin_zero,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hite : (if (i = 0 ∧ j = idx1 hn) ∨ (i = idx1 hn ∧ j = 0) then (1 : ℂ) else 0) =
      ((if (i = 0 ∧ j = idx1 hn) ∨ (i = idx1 hn ∧ j = 0) then (1 : ℝ) else 0 : ℝ) : ℂ) := by
    split_ifs <;> simp
  rw [hite]
  norm_cast
  by_cases hi0 : i = 0
  · subst hi0
    by_cases hj0 : j = 0
    · subst hj0; simp [hne, sq]
    · by_cases hj1 : j = idx1 hn
      · subst hj1; simp [hne, hne.symm, mul_comm]
      · simp [hne, hj0, hj1]
  · by_cases hi1 : i = idx1 hn
    · subst hi1
      by_cases hj0 : j = 0
      · subst hj0; simp [hne, hne.symm]
      · by_cases hj1 : j = idx1 hn
        · subst hj1; simp [hne.symm, sq]
        · simp [hne.symm, hj0, hj1]
    · simp [hi0, hi1]

/-- Sign-flip unitary matrix `diag(1, -1, 1, ..., 1)` in `U(n + 1)`. -/
def complexSignFlip {n : ℕ} (hn : 1 ≤ n) : Matrix.unitaryGroup (Fin (n + 1)) ℂ :=
  ⟨Matrix.diagonal (fun k : Fin (n + 1) ↦ if k = idx1 hn then (-1 : ℂ) else 1), by
    let d : Fin (n + 1) → ℂ := fun k ↦ if k = idx1 hn then (-1 : ℂ) else 1
    have hstar : star (Matrix.diagonal d) = Matrix.diagonal d := by
      apply Matrix.ext; intro i j
      simp only [Matrix.star_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; dsimp only [d]; split_ifs <;> simp
      · simp [hij, Ne.symm hij]
    have hmul : Matrix.diagonal d * Matrix.diagonal d = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one (n := Fin (n + 1)) (α := ℂ) using 1
      congr 1; funext k; dsimp only [d]; split_ifs <;> norm_num
    exact ⟨by rw [hstar, hmul], by rw [hstar, hmul]⟩⟩

/-- `complexSignFlip hn` fixes `complexGeodesicPoint hn 0` and negates `θ`. -/
theorem smul_complexSignFlip_geodesicPoint {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    complexSignFlip hn • complexGeodesicPoint hn 0 = complexGeodesicPoint hn 0 ∧
      complexSignFlip hn • complexGeodesicPoint hn θ = complexGeodesicPoint hn (-θ) := by
  have hstep : ∀ φ : ℝ,
      complexSignFlip hn • complexGeodesicPoint hn φ = complexGeodesicPoint hn (-φ) := by
    intro φ
    rw [complexGeodesicPoint_def, complexGeodesicPoint_def, TauCeti.ComplexProjectiveSpace.smul_mk]
    congr 1; apply Subtype.ext; ext k
    simp only [LinearIsometryEquiv.coe_smul_unitSphere,
      Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, complexSignFlip, complexGeodesicSphere,
      PiLp.toLp_apply, Matrix.mulVec_diagonal, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    by_cases hk1 : k = idx1 hn
    · subst hk1; simp [(zero_ne_idx1 hn).symm]
    · simp [hk1]
  exact ⟨by simpa using hstep 0, hstep θ⟩

/-- Sphere representative `cos θ · e₀ + sin θ · e₁` for the canonical geodesic in `ℍℙ^n`. -/
def quaternionicGeodesicSphere {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1 :=
  ⟨Real.cos θ • WithLp.toLp 2 (Pi.single (M := fun _ : Fin (n + 1) ↦ ℍ) 0 1) +
      Real.sin θ • WithLp.toLp 2 (Pi.single (M := fun _ : Fin (n + 1) ↦ ℍ) (idx1 hn) 1), by
    rw [mem_sphere_zero_iff_norm]
    let e0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ :=
      WithLp.toLp 2 (Pi.single (M := fun _ : Fin (n + 1) ↦ ℍ) 0 1)
    let e1 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ :=
      WithLp.toLp 2 (Pi.single (M := fun _ : Fin (n + 1) ↦ ℍ) (idx1 hn) 1)
    have hsq : ‖Real.cos θ • e0 + Real.sin θ • e1‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hterm : ∀ k : Fin (n + 1),
          ‖(Real.cos θ • e0 + Real.sin θ • e1) k‖ ^ 2 =
            (if k = 0 then Real.cos θ ^ 2 else 0) +
              (if k = idx1 hn then Real.sin θ ^ 2 else 0) := fun k ↦ by
        simp only [e0, e1, PiLp.add_apply, PiLp.smul_apply, Pi.single_apply]
        by_cases hk0 : k = 0 <;> by_cases hk1 : k = idx1 hn
        · exact absurd (hk0.symm.trans hk1) (zero_ne_idx1 hn)
        · subst hk0; simp [zero_ne_idx1 hn, norm_smul, Real.norm_eq_abs, sq_abs]
        · subst hk1; simp [(zero_ne_idx1 hn).symm, norm_smul, Real.norm_eq_abs, sq_abs]
        · simp [hk0, hk1]
      simp_rw [hterm]
      simp [Finset.sum_add_distrib, Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (Real.cos θ • e0 + Real.sin θ • e1)]⟩

/-- Underlying quaternionic `L²` vector of `quaternionicGeodesicSphere hn θ`. -/
@[simp]
theorem quaternionicGeodesicSphere_coe {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    (quaternionicGeodesicSphere hn θ : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) =
      Real.cos θ • WithLp.toLp 2 (Pi.single (M := fun _ : Fin (n + 1) ↦ ℍ) 0 1) +
        Real.sin θ •
          WithLp.toLp 2 (Pi.single (M := fun _ : Fin (n + 1) ↦ ℍ) ⟨1, Nat.succ_lt_succ hn⟩ 1) := by
  rfl

/-- Canonical unit-speed geodesic `θ ↦ [cos θ · e₀ + sin θ · e₁]` in `ℍℙ^n` (`1 ≤ n`). -/
def quaternionicGeodesicPoint {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    TauCeti.QuaternionicProjectiveSpace n :=
  TauCeti.QuaternionicProjectiveSpace.mk n (quaternionicGeodesicSphere hn θ)

/-- Definitional formula for `quaternionicGeodesicPoint hn θ`. -/
theorem quaternionicGeodesicPoint_def {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    quaternionicGeodesicPoint hn θ =
      TauCeti.QuaternionicProjectiveSpace.mk n (quaternionicGeodesicSphere hn θ) := by rfl

/-- `quaternionicDist (quaternionicGeodesicPoint hn 0) (quaternionicGeodesicPoint hn θ) = θ` on
`[0, π / 2]`. -/
theorem quaternionicDist_geodesicPoint {n : ℕ} (hn : 1 ≤ n) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
    quaternionicDist (quaternionicGeodesicPoint hn 0) (quaternionicGeodesicPoint hn θ) = θ := by
  rw [quaternionicGeodesicPoint_def, quaternionicGeodesicPoint_def, quaternionicDist_mk]
  have hsum :
      ∑ i : Fin (n + 1), star ((quaternionicGeodesicSphere hn 0).1 i) *
        (quaternionicGeodesicSphere hn θ).1 i = (Real.cos θ : ℍ) := by
    rw [Finset.sum_eq_single (0 : Fin (n + 1))]
    · simp [quaternionicGeodesicSphere, zero_ne_idx1 hn, ← Quaternion.coe_mul_eq_smul]
    · intro k _ hk0; simp [quaternionicGeodesicSphere, hk0]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, Quaternion.norm_coe, Real.norm_eq_abs,
    abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩)]
  exact Real.arccos_cos hθ.1 (by linarith [Real.pi_pos, hθ.2])

/-- Basis projector `E₀ = quaternionicEmbed n (quaternionicGeodesicPoint hn 0)`. -/
def quaternionicE₀ {n : ℕ} (hn : 1 ≤ n) : EuclideanSpace ℝ (Fin (4 * (n + 1) ^ 2)) :=
  quaternionicEmbed n (quaternionicGeodesicPoint hn 0)

/-- Basis projector `E₁ = quaternionicEmbed n (quaternionicGeodesicPoint hn (π / 2))`. -/
def quaternionicE₁ {n : ℕ} (hn : 1 ≤ n) : EuclideanSpace ℝ (Fin (4 * (n + 1) ^ 2)) :=
  quaternionicEmbed n (quaternionicGeodesicPoint hn (Real.pi / 2))

/-- Off-diagonal symmetric Frobenius basis vector `E₂ = E_{0,1} + E_{1,0}` for `ℍℙ^n`. -/
def quaternionicE₂ {n : ℕ} (hn : 1 ≤ n) : EuclideanSpace ℝ (Fin (4 * (n + 1) ^ 2)) :=
  quaternionicMatrixToEuclidean n (Matrix.of fun i j ↦
    if (i = 0 ∧ j = idx1 hn) ∨ (i = idx1 hn ∧ j = 0) then (1 : ℍ) else 0)

/-- Exact trigonometric expansion of the embedded geodesic in `ℍℙ^n`:
`quaternionicEmbed n (quaternionicGeodesicPoint hn θ) =
  cos² θ • E₀ + sin² θ • E₁ + (sin θ * cos θ) • E₂`. -/
theorem quaternionicEmbed_geodesicPoint {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    quaternionicEmbed n (quaternionicGeodesicPoint hn θ) =
      Real.cos θ ^ 2 • quaternionicE₀ hn + Real.sin θ ^ 2 • quaternionicE₁ hn +
        (Real.sin θ * Real.cos θ) • quaternionicE₂ hn := by
  simp only [quaternionicGeodesicPoint, quaternionicE₀, quaternionicE₁, quaternionicE₂,
    quaternionicEmbed_mk, ← map_smul, ← map_add]
  congr 1; apply Matrix.ext; intro i j
  have hne : (0 : Fin (n + 1)) ≠ idx1 hn := zero_ne_idx1 hn
  simp only [quaternionicGeodesicSphere, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
    PiLp.add_apply, PiLp.smul_apply, Pi.single_apply, Real.cos_zero,
    Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two]
  by_cases hi0 : i = 0 <;> by_cases hi1 : i = idx1 hn <;>
    by_cases hj0 : j = 0 <;> by_cases hj1 : j = idx1 hn <;>
    simp_all [hne.symm, ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul, sq, mul_comm]

/-- Sign-flip symplectic matrix `diag(1, -1, 1, ..., 1)` in `Sp(n + 1)`. -/
def quaternionicSignFlip {n : ℕ} (hn : 1 ≤ n) :
    unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ) :=
  ⟨Matrix.diagonal (fun k : Fin (n + 1) ↦ if k = idx1 hn then (-1 : ℍ) else 1), by
    let d : Fin (n + 1) → ℍ := fun k ↦ if k = idx1 hn then (-1 : ℍ) else 1
    have hstar : star (Matrix.diagonal d) = Matrix.diagonal d := by
      apply Matrix.ext; intro i j
      simp only [Matrix.star_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; dsimp only [d]; split_ifs <;> simp
      · simp [hij, Ne.symm hij]
    have hmul : Matrix.diagonal d * Matrix.diagonal d = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one (n := Fin (n + 1)) (α := ℍ) using 1
      congr 1; funext k; dsimp only [d]; split_ifs <;> norm_num
    exact ⟨by rw [hstar, hmul], by rw [hstar, hmul]⟩⟩

/-- `quaternionicSignFlip hn` fixes `quaternionicGeodesicPoint hn 0` and negates `θ`. -/
theorem smul_quaternionicSignFlip_geodesicPoint {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    quaternionicSignFlip hn • quaternionicGeodesicPoint hn 0 =
        quaternionicGeodesicPoint hn 0 ∧
      quaternionicSignFlip hn • quaternionicGeodesicPoint hn θ =
        quaternionicGeodesicPoint hn (-θ) := by
  have hstep : ∀ φ : ℝ,
      quaternionicSignFlip hn • quaternionicGeodesicPoint hn φ =
        quaternionicGeodesicPoint hn (-φ) := by
    intro φ
    rw [quaternionicGeodesicPoint_def, quaternionicGeodesicPoint_def,
      TauCeti.QuaternionicProjectiveSpace.smul_mk]
    congr 1; apply Subtype.ext; ext k : 1
    simp only [TauCeti.coe_quaternionUnitary_smul_sphere,
      TauCeti.quaternionUnitaryIsometry_apply, quaternionicSignFlip, quaternionicGeodesicSphere,
      PiLp.toLp_apply, Matrix.mulVec_diagonal, PiLp.add_apply, PiLp.smul_apply, Pi.single_apply,
      Real.cos_neg, Real.sin_neg]
    by_cases hk1 : k = idx1 hn
    · subst hk1; simp [(zero_ne_idx1 hn).symm, ← Quaternion.coe_mul_eq_smul]
    · simp [hk1]
  exact ⟨by simpa using hstep 0, hstep θ⟩

end Geodesics

end

end ProjectiveSpaceMetric
