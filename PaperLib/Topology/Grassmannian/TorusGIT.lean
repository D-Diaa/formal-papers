module

public import PaperLib.Topology.Grassmannian.EqualNorm

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Complex Torus Action, Kempf--Ness Theorem, and Hilbert--Mumford GIT Criterion

This module develops the diagonal torus action on finite Grassmannians `TauCeti.finiteGrassmannian`
and proves **unconditionally under standard Lean axioms** both directions of the Kempf--Ness /
Hilbert--Mumford
polytope theorem for the complex torus `(ℂˣ)^n` acting on `TauCeti.finiteGrassmannian ℂ d n`:

1. **Diagonal torus action and GIT semistability**: `diagScaleEquiv`, `diagTorusAction`,
   invariance of the Plücker basis support `pluckerSupport_diagTorusAction`, and the GIT
   `c`-semistability predicate `IsGITSemistable` (orbit closure meets `equalNormLocus ℂ d n`).
2. **Unconditional Kempf--Ness / Hilbert--Mumford equivalence**:
   - Forward direction (`isHilbertMumfordSemistable_of_isGITSemistable`): closedness of rank loci
     and Schur--Horn exclusion.
   - Reverse direction (`isGITSemistable_of_isHilbertMumfordSemistable`): proved via the
     Kempf--Ness log-Gram potential `Ψ(x) = (1/2) log det(A(x) A(x)ᴴ) - ⟪x, equalNormTarget d n⟫`,
     Hermitian Cauchy--Binet (`TauCeti.det_mul_conjTranspose_eq_sum_plucker_mul_star`) for a global
     lower bound from `equalNormTarget d n ∈ pluckerPolytope V`, Sylvester's rank-one determinant
     identity (`Matrix.det_one_add_replicateCol_mul_replicateRow`) and Parseval's identity for the
     coordinate derivative `∂_i Ψ(x) = momentMap (g(x) · V) i - d / n`, quadratic-penalty
     minimization on closed balls, and compactness of `finiteGrassmannian ℂ d n`.
   - Full equivalences `isGITSemistable_iff_isHilbertMumfordSemistable` and
     `isGITSemistable_iff_notMem_unstableLocus`.
3. **Witnesses (under standard Lean axioms)**: `equalNormLocus_subset_isGITSemistable` together with
   positive and
   negative witnesses on the `[Nontrivial]` carrier `finiteGrassmannian ℂ 1 2` (`toComplex diagLine`
   vs `toComplex axisLine`).

## Main declarations

* `TauCeti.finiteGrassmannian.diagScaleEquiv`
* `TauCeti.finiteGrassmannian.diagTorusAction`
* `TauCeti.finiteGrassmannian.pluckerSupport_diagTorusAction`
* `TauCeti.finiteGrassmannian.IsGITSemistable`
* `TauCeti.finiteGrassmannian.isHilbertMumfordSemistable_of_isGITSemistable`
* `TauCeti.finiteGrassmannian.isGITSemistable_of_isHilbertMumfordSemistable`
* `TauCeti.finiteGrassmannian.isGITSemistable_iff_isHilbertMumfordSemistable`
* `TauCeti.finiteGrassmannian.isGITSemistable_iff_notMem_unstableLocus`
* `TauCeti.finiteGrassmannian.equalNormLocus_subset_isGITSemistable`
-/

@[expose] public section

noncomputable section

open Module Set Topology
open scoped InnerProductSpace Matrix

namespace TauCeti.finiteGrassmannian

/-! ### 1. Diagonal torus action and GIT semistability -/

section TorusAction

variable {𝕜 : Type*} [Field 𝕜] {d n : ℕ}

/-- Diagonal linear automorphism of `Fin n → 𝕜` scaling coordinate `i` by `(g i : 𝕜)`. -/
def diagScaleEquiv (g : Fin n → 𝕜ˣ) : (Fin n → 𝕜) ≃ₗ[𝕜] (Fin n → 𝕜) where
  toFun v i := (g i : 𝕜) * v i
  invFun v i := ((g i)⁻¹ : 𝕜ˣ) * v i
  left_inv v := funext fun i ↦ by simp
  right_inv v := funext fun i ↦ by simp
  map_add' u v := funext fun i ↦ mul_add _ _ _
  map_smul' c v := funext fun i ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Definitional formula for `diagScaleEquiv`. -/
theorem diagScaleEquiv_def (g : Fin n → 𝕜ˣ) (v : Fin n → 𝕜) :
    diagScaleEquiv g v = fun i ↦ (g i : 𝕜) * v i :=
  rfl

/-- Coordinate evaluation of `diagScaleEquiv`. -/
@[simp, grind =]
theorem diagScaleEquiv_apply (g : Fin n → 𝕜ˣ) (v : Fin n → 𝕜) (i : Fin n) :
    diagScaleEquiv g v i = (g i : 𝕜) * v i :=
  rfl

/-- Coordinate evaluation of `(diagScaleEquiv g).symm`. -/
@[simp, grind =]
theorem diagScaleEquiv_symm_apply (g : Fin n → 𝕜ˣ) (v : Fin n → 𝕜) (i : Fin n) :
    (diagScaleEquiv g).symm v i = ((g i)⁻¹ : 𝕜ˣ) * v i :=
  rfl

/-- Action of the diagonal torus `(𝕜ˣ)^n` on `finiteGrassmannian 𝕜 d n`. -/
def diagTorusAction (g : Fin n → 𝕜ˣ) (V : finiteGrassmannian 𝕜 d n) :
    finiteGrassmannian 𝕜 d n :=
  ⟨V.1.map (diagScaleEquiv g).toLinearMap,
    (V.1.equivMapOfInjective _ (diagScaleEquiv g).injective).finrank_eq.symm.trans V.2⟩

/-- Definitional formula for `diagTorusAction`. -/
theorem diagTorusAction_def (g : Fin n → 𝕜ˣ) (V : finiteGrassmannian 𝕜 d n) :
    (diagTorusAction g V).1 = V.1.map (diagScaleEquiv g).toLinearMap :=
  rfl

/-- Vector membership characterization for `diagTorusAction`. -/
@[simp, grind =]
theorem mem_diagTorusAction_iff (g : Fin n → 𝕜ˣ) (V : finiteGrassmannian 𝕜 d n)
    (v : Fin n → 𝕜) :
    v ∈ (diagTorusAction g V).1 ↔ (fun i ↦ ((g i)⁻¹ : 𝕜ˣ) * v i) ∈ V.1 := by
  rw [diagTorusAction_def, Submodule.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    convert hw using 1; ext i; simp
  · intro hv
    refine ⟨fun i ↦ ((g i)⁻¹ : 𝕜ˣ) * v i, hv, funext fun i ↦ ?_⟩; simp

/-- The identity torus element acts trivially on `finiteGrassmannian 𝕜 d n`. -/
@[simp]
theorem diagTorusAction_one (V : finiteGrassmannian 𝕜 d n) :
    diagTorusAction (1 : Fin n → 𝕜ˣ) V = V := by
  ext v
  simp [mem_diagTorusAction_iff]

/-- Multiplication in `(𝕜ˣ)^n` corresponds to composition of `diagTorusAction`. -/
theorem diagTorusAction_mul (g h : Fin n → 𝕜ˣ) (V : finiteGrassmannian 𝕜 d n) :
    diagTorusAction (g * h) V = diagTorusAction g (diagTorusAction h V) := by
  ext v
  simp [mem_diagTorusAction_iff, mul_inv_rev, mul_assoc]

end TorusAction

section PluckerSupportInvariance

variable {𝕜 : Type*} [RCLike 𝕜] {d n : ℕ}

/-- The diagonal torus action preserves the Plücker basis support `pluckerSupport V`. -/
@[simp]
theorem pluckerSupport_diagTorusAction (g : Fin n → 𝕜ˣ) (V : finiteGrassmannian 𝕜 d n) :
    pluckerSupport (diagTorusAction g V) = pluckerSupport V := by
  ext B
  simp only [mem_pluckerSupport_iff]
  refine and_congr Iff.rfl ?_
  have hfin1 := finrank_projCoordSpan_add_finrank_inf_compl (diagTorusAction g V) B
  have hfin2 := finrank_projCoordSpan_add_finrank_inf_compl V B
  have heq : (diagTorusAction g V).toEuclidean ⊓ coordSubspace 𝕜 n Bᶜ = ⊥ ↔
      V.toEuclidean ⊓ coordSubspace 𝕜 n Bᶜ = ⊥ := by
    rw [eq_bot_iff, eq_bot_iff]
    constructor
    · intro h x hx
      rw [Submodule.mem_inf, mem_toEuclidean, mem_coordSubspace_iff] at hx
      let y : EuclideanSpace 𝕜 (Fin n) := WithLp.toLp 2 fun i ↦ (g i : 𝕜) * x i
      have hy : y ∈ ⊥ := h ⟨mem_toEuclidean.mpr
        ((mem_diagTorusAction_iff g V _).mpr (by convert hx.1 using 1; ext i; simp [y])),
        (mem_coordSubspace_iff _ _).mpr fun i hi ↦ by simp [y, hx.2 i hi]⟩
      rw [Submodule.mem_bot] at hy ⊢; ext i
      simpa [y] using congrArg (fun z : EuclideanSpace 𝕜 (Fin n) ↦ z i) hy
    · intro h x hx
      rw [Submodule.mem_inf, mem_toEuclidean, mem_diagTorusAction_iff, mem_coordSubspace_iff] at hx
      let y : EuclideanSpace 𝕜 (Fin n) := WithLp.toLp 2 fun i ↦ ((g i)⁻¹ : 𝕜ˣ) * x i
      have hy : y ∈ ⊥ := h ⟨mem_toEuclidean.mpr hx.1,
        (mem_coordSubspace_iff _ _).mpr fun i hi ↦ by simp [y, hx.2 i hi]⟩
      rw [Submodule.mem_bot] at hy ⊢; ext i
      simpa [y] using congrArg (fun z : EuclideanSpace 𝕜 (Fin n) ↦ z i) hy
  have hzero : Module.finrank 𝕜
      ↥((diagTorusAction g V).toEuclidean ⊓ coordSubspace 𝕜 n Bᶜ) = 0 ↔
      Module.finrank 𝕜 ↥(V.toEuclidean ⊓ coordSubspace 𝕜 n Bᶜ) = 0 := by
    rw [Submodule.finrank_eq_zero, Submodule.finrank_eq_zero, heq]
  omega

end PluckerSupportInvariance

section GITSemistability

/-- GIT `c`-semistability on `finiteGrassmannian ℂ d n`: the `(ℂˣ)^n`-orbit closure of `V`
meets `equalNormLocus ℂ d n`. -/
def IsGITSemistable {d n : ℕ} (V : finiteGrassmannian ℂ d n) : Prop :=
  (closure (Set.range fun g : Fin n → ℂˣ ↦ diagTorusAction g V) ∩ equalNormLocus ℂ d n).Nonempty

/-- Definitional formula for `IsGITSemistable`. -/
theorem isGITSemistable_def {d n : ℕ} (V : finiteGrassmannian ℂ d n) :
    IsGITSemistable V =
      (closure (Set.range fun g : Fin n → ℂˣ ↦ diagTorusAction g V) ∩
        equalNormLocus ℂ d n).Nonempty :=
  rfl

/-- Characterization of `IsGITSemistable`. -/
@[simp, grind =]
theorem isGITSemistable_iff {d n : ℕ} (V : finiteGrassmannian ℂ d n) :
    IsGITSemistable V ↔
      (closure (Set.range fun g : Fin n → ℂˣ ↦ diagTorusAction g V) ∩
        equalNormLocus ℂ d n).Nonempty :=
  Iff.rfl

/-- Every point of `equalNormLocus ℂ d n` is GIT `c`-semistable. -/
theorem equalNormLocus_subset_isGITSemistable {d n : ℕ} :
    equalNormLocus ℂ d n ⊆ {V | IsGITSemistable V} :=
  fun V hV ↦ ⟨V, subset_closure ⟨1, diagTorusAction_one V⟩, hV⟩

/-- **Forward Hilbert--Mumford / Kempf--Ness direction**: every GIT `c`-semistable complex
`d`-plane is Hilbert--Mumford semistable (`equalNormTarget d n ∈ pluckerPolytope V`). -/
theorem isHilbertMumfordSemistable_of_isGITSemistable {d n : ℕ}
    {V : finiteGrassmannian ℂ d n} (h : IsGITSemistable V) :
    IsHilbertMumfordSemistable V := by
  obtain ⟨W, hW_clos, hW_eq⟩ := h
  have hsub : pluckerSupport W ⊆ pluckerSupport V := by
    intro B hBW
    by_contra hBV
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · obtain rfl : B = ∅ := Finset.card_eq_zero.mp ((mem_pluckerSupport_iff W B).mp hBW).1
      exact hBV ((mem_pluckerSupport_iff V ∅).mpr ⟨rfl, by
        rw [projCoordSpan_def, Finset.coe_empty, Set.image_empty, Submodule.span_empty,
          finrank_bot]⟩)
    · have hBcard : B.card = d := ((mem_pluckerSupport_iff W B).mp hBW).1
      have hmem_rank : ∀ g : Fin n → ℂˣ,
          diagTorusAction g V ∈ rankLocus ℂ d n (d - 1) B := fun g ↦ by
        rw [mem_rankLocus_iff]
        have hnot : B ∉ pluckerSupport (diagTorusAction g V) := by
          rwa [pluckerSupport_diagTorusAction]
        have hne : Module.finrank ℂ (projCoordSpan (diagTorusAction g V) B) ≠ d := fun heq ↦
          hnot ((mem_pluckerSupport_iff _ B).mpr ⟨hBcard, heq⟩)
        have hle := (Submodule.finrank_mono
          (projCoordSpan_le_toEuclidean (diagTorusAction g V) B)).trans_eq (finrank_toEuclidean _)
        omega
      have hW_rank := (isClosed_rankLocus (d - 1) B).closure_subset_iff.mpr
        (Set.range_subset_iff.mpr hmem_rank) hW_clos
      rw [mem_rankLocus_iff] at hW_rank
      have hWd := ((mem_pluckerSupport_iff W B).mp hBW).2
      omega
  have hpoly : pluckerPolytope W ⊆ pluckerPolytope V := by
    rw [pluckerPolytope_def, pluckerPolytope_def]
    exact convexHull_mono (Set.image_mono hsub)
  rw [isHilbertMumfordSemistable_iff]
  apply hpoly
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hd0 : d = 0 := Nat.le_zero.mp ((nonempty_iff_le (𝕜 := ℂ)).mp ⟨V⟩)
    subst hd0
    refine subset_convexHull ℝ _ ⟨∅, (mem_pluckerSupport_iff W ∅).mpr
      ⟨rfl, by rw [projCoordSpan_def]; simp⟩, ?_⟩
    ext i; exact Fin.elim0 i
  · exact (isHilbertMumfordSemistable_iff_notMem_unstableLocus hn W).mpr
      (equalNormLocus_subset_compl_unstableLocus hW_eq)

end GITSemistability

/-! ### 2. Unconditional Kempf--Ness variational proof of the converse -/

section KempfNessConverse

private def gExp {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : Fin n → ℂˣ :=
  fun j ↦ Units.mk0 ((Real.exp (x j) : ℝ) : ℂ) (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))

private def scaledFrame {d n : ℕ} (U : Fin d → Fin n → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) : Fin d → Fin n → ℂ :=
  fun a j ↦ (Real.exp (x j) : ℂ) * U a j

private def gramDetRe {d n : ℕ} (U : Fin d → Fin n → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((Matrix.of (scaledFrame U x) * (Matrix.of (scaledFrame U x)).conjTranspose).det).re

private theorem plucker_scaledFrame {d n : ℕ} (U : Fin d → Fin n → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) (s : Set.powersetCard (Fin n) d) :
    plucker (scaledFrame U x) s =
      plucker U s * (Real.exp ⟪x, basisIndicator s.1⟫_ℝ : ℂ) := by
  let emb := Set.powersetCard.ofFinEmbEquiv.symm s
  have hmat : Matrix.of (fun a b ↦ scaledFrame U x a (emb b)) =
      Matrix.of (fun a b ↦ U a (emb b)) *
        Matrix.diagonal (fun b ↦ (Real.exp (x (emb b)) : ℂ)) := by
    ext a b
    simp [scaledFrame, Matrix.mul_diagonal, mul_comm]
  rw [plucker_apply, hmat, Matrix.det_mul, Matrix.det_diagonal, ← plucker_apply]
  congr 1
  have himg : Finset.univ.image emb = s.1 := by
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s j)
  have hsum : ∑ b : Fin d, x (emb b) = ⟪x, basisIndicator s.1⟫_ℝ := by
    rw [inner_basisIndicator, ← himg, Finset.sum_image (fun b _ b' _ h ↦ emb.injective h)]
  rw [← hsum, Real.exp_sum, Complex.ofReal_prod]

private theorem gramDet_eq_sum_plucker_sq {d n : ℕ} (U : Fin d → Fin n → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (Matrix.of (scaledFrame U x) * (Matrix.of (scaledFrame U x)).conjTranspose).det =
      ((∑ s : Set.powersetCard (Fin n) d,
        ‖plucker U s‖ ^ 2 * Real.exp (2 * ⟪x, basisIndicator s.1⟫_ℝ) : ℝ) : ℂ) := by
  rw [det_mul_conjTranspose_eq_sum_plucker_mul_star, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [plucker_scaledFrame, star_mul, RCLike.star_def, Complex.conj_ofReal]
  have hmul : (plucker U s * (Real.exp ⟪x, basisIndicator s.1⟫_ℝ : ℂ)) *
      ((Real.exp ⟪x, basisIndicator s.1⟫_ℝ : ℂ) * (starRingEnd ℂ) (plucker U s)) =
      (plucker U s * (starRingEnd ℂ) (plucker U s)) *
        ((Real.exp ⟪x, basisIndicator s.1⟫_ℝ * Real.exp ⟪x, basisIndicator s.1⟫_ℝ : ℝ) : ℂ) := by
    push_cast; ring
  rw [hmul, Complex.mul_conj', ← Real.exp_add, ← two_mul, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul]

private theorem gramDetRe_eq_sum {d n : ℕ} (U : Fin d → Fin n → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    gramDetRe U x = ∑ s : Set.powersetCard (Fin n) d,
      ‖plucker U s‖ ^ 2 * Real.exp (2 * ⟪x, basisIndicator s.1⟫_ℝ) := by
  rw [gramDetRe, gramDet_eq_sum_plucker_sq, Complex.ofReal_re]

@[fun_prop]
private theorem continuous_gramDetRe {d n : ℕ} (U : Fin d → Fin n → ℂ) :
    Continuous (gramDetRe U) := by
  have heq : gramDetRe U = fun x ↦ ∑ s : Set.powersetCard (Fin n) d,
      ‖plucker U s‖ ^ 2 * Real.exp (2 * ⟪x, basisIndicator s.1⟫_ℝ) :=
    funext (gramDetRe_eq_sum U)
  rw [heq]
  refine continuous_finsetSum Finset.univ fun s _ ↦ continuous_const.mul <|
    Real.continuous_exp.comp ?_
  exact continuous_const.mul (continuous_id.inner continuous_const)

private theorem exists_pluckerSupport_inner_ge {d n : ℕ} {V : finiteGrassmannian ℂ d n}
    (hHM : IsHilbertMumfordSemistable V) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ B ∈ pluckerSupport V, ⟪x, equalNormTarget d n⟫_ℝ ≤ ⟪x, basisIndicator B⟫_ℝ := by
  by_contra hnot
  push Not at hnot
  have hconv : Convex ℝ {y : EuclideanSpace ℝ (Fin n) | ⟪x, y⟫_ℝ < ⟪x, equalNormTarget d n⟫_ℝ} := by
    intro y hy z hz a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hy hz ⊢
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [show b = 1 by linarith, zero_mul, one_mul, zero_add]; exact hz
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · rw [show a = 1 by linarith, one_mul, zero_mul, add_zero]; exact hy
      · have h1 := mul_lt_mul_of_pos_left hy ha_pos
        have h2 := mul_lt_mul_of_pos_left hz hb_pos
        have hsum : a * ⟪x, equalNormTarget d n⟫_ℝ + b * ⟪x, equalNormTarget d n⟫_ℝ =
            ⟪x, equalNormTarget d n⟫_ℝ := by
          rw [← add_mul, hab, one_mul]
        linarith
  have hmem : equalNormTarget d n ∈
      {y : EuclideanSpace ℝ (Fin n) | ⟪x, y⟫_ℝ < ⟪x, equalNormTarget d n⟫_ℝ} := by
    refine convexHull_min ?_ hconv hHM
    rintro _ ⟨B, hB, rfl⟩
    exact hnot B hB
  exact lt_irrefl _ (Set.mem_ofPred_eq ▸ hmem)

private theorem gramDetRe_line {d n : ℕ} (fU : finiteFullRankFrame ℂ d n)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) (t : ℝ) :
    gramDetRe fU.1 (x + t • EuclideanSpace.single i (1 : ℝ)) =
      gramDetRe fU.1 x *
        (1 + (Real.exp (2 * t) - 1) * momentMap (diagTorusAction (gExp x) (frameSpan fU)) i) := by
  classical
  let W := diagTorusAction (gExp x) (frameSpan fU)
  let w : OrthonormalBasis (Fin d) ℂ W.toEuclidean :=
    (stdOrthonormalBasis ℂ W.toEuclidean).reindex (finCongr (finrank_toEuclidean W))
  let Wmat : Matrix (Fin d) (Fin n) ℂ := Matrix.of fun a j ↦ (w a : EuclideanSpace ℂ (Fin n)) j
  have hAx_mem : ∀ a : Fin d, WithLp.toLp 2 (scaledFrame fU.1 x a) ∈ W.toEuclidean := fun a ↦ by
    rw [mem_toEuclidean, mem_diagTorusAction_iff]
    have hinv : (fun j ↦ (((gExp x j)⁻¹ : ℂˣ) : ℂ) * scaledFrame fU.1 x a j) = fU.1 a := by
      ext j
      simp [gExp, scaledFrame]
    rw [hinv, coe_frameSpan]
    exact Submodule.subset_span (Set.mem_range_self a)
  let M : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.of fun a b ↦ w.repr ⟨WithLp.toLp 2 (scaledFrame fU.1 x a), hAx_mem a⟩ b
  have hAx_eq : Matrix.of (scaledFrame fU.1 x) = M * Wmat := by
    ext a j
    have hrep := (w.sum_repr' ⟨WithLp.toLp 2 (scaledFrame fU.1 x a), hAx_mem a⟩).symm
    have hj := congrArg (fun v : W.toEuclidean ↦ (v : EuclideanSpace ℂ (Fin n)) j) hrep
    simpa [M, Wmat, Matrix.mul_apply, w.repr_apply_apply] using hj
  let D : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal fun j ↦ (Real.exp (if j = i then t else 0) : ℂ)
  have hAxt_eq : Matrix.of (scaledFrame fU.1 (x + t • EuclideanSpace.single i (1 : ℝ))) =
      M * (Wmat * D) := by
    rw [← Matrix.mul_assoc, ← hAx_eq]
    ext a j
    by_cases hj : j = i
    · subst hj
      simp [scaledFrame, D, Matrix.mul_diagonal, Real.exp_add]
      ring
    · simp [scaledFrame, D, Matrix.mul_diagonal, hj]
  have hWW : Wmat * Wmat.conjTranspose = 1 := by
    ext a b
    have hinner : ⟪(w b : EuclideanSpace ℂ (Fin n)), (w a : EuclideanSpace ℂ (Fin n))⟫_ℂ =
        ∑ j : Fin n, Wmat a j * star (Wmat b j) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Wmat, RCLike.inner_apply]
    change ∑ j : Fin n, Wmat a j * star (Wmat b j) = (1 : Matrix (Fin d) (Fin d) ℂ) a b
    rw [← hinner]
    change ⟪w b, w a⟫_ℂ = if a = b then (1 : ℂ) else 0
    simp [w.inner_eq_ite, eq_comm]
  have hDD : D * D.conjTranspose =
      1 + Matrix.single i i ((Real.exp (2 * t) - 1 : ℝ) : ℂ) := by
    have hD_conj : D.conjTranspose = D := by
      ext p q
      by_cases hpq : p = q
      · subst hpq
        simp only [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq, RCLike.star_def,
          Complex.conj_ofReal]
      · simp [D, hpq, Ne.symm hpq]
    rw [hD_conj]
    ext j k
    simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.add_apply,
      Matrix.one_apply, Matrix.single_apply]
    by_cases hjk : j = k
    · subst hjk
      by_cases hj : j = i
      · subst hj
        simp only [↓reduceIte, true_and, ← Complex.ofReal_mul, ← Real.exp_add, ← two_mul]
        push_cast; ring
      · simp [hj, Ne.symm hj]
    · have hik : ¬ (i = j ∧ i = k) := fun h ↦ hjk (h.1.symm.trans h.2)
      simp [hjk, hik]
  let α : ℂ := ((Real.exp (2 * t) - 1 : ℝ) : ℂ)
  let col : Fin d → ℂ := fun a ↦ Wmat a i
  have hH_eq : (Wmat * D) * (Wmat * D).conjTranspose =
      1 + Matrix.replicateCol (Fin 1) (α • col) * Matrix.replicateRow (Fin 1) (star col) := by
    have hmid : Wmat * Matrix.single i i α =
        Matrix.of (fun a k ↦ if k = i then Wmat a i * α else 0) := by
      ext a k
      by_cases hk : k = i
      · subst hk; simp [Matrix.mul_apply, Matrix.single_apply]
      · simp [Matrix.mul_apply, hk, Ne.symm hk]
    calc (Wmat * D) * (Wmat * D).conjTranspose
        = Wmat * (D * D.conjTranspose) * Wmat.conjTranspose := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = Wmat * Wmat.conjTranspose + (Wmat * Matrix.single i i α) * Wmat.conjTranspose := by
          rw [hDD, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul]
      _ = 1 + Matrix.replicateCol (Fin 1) (α • col) * Matrix.replicateRow (Fin 1) (star col) := by
          rw [hWW, hmid]
          congr 1
          ext a b
          simp [Matrix.mul_apply, col, mul_assoc, mul_left_comm]
  have hdet_H : ((Wmat * D) * (Wmat * D).conjTranspose).det =
      1 + α * ((∑ a : Fin d, ‖Wmat a i‖ ^ 2 : ℝ) : ℂ) := by
    rw [hH_eq, Matrix.det_one_add_mul_comm, Matrix.det_unique]
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.replicateRow_mul_replicateCol_apply,
      dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only [col]
    rw [mul_left_comm, Complex.star_def, mul_comm ((starRingEnd ℂ) (Wmat a i)) (Wmat a i),
      Complex.mul_conj', Complex.ofReal_pow, mul_comm]
  have hsum_norm : ∑ a : Fin d, ‖Wmat a i‖ ^ 2 = momentMap W i := by
    let ei : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single i (1 : ℂ)
    let pi : W.toEuclidean :=
      ⟨W.toEuclidean.starProjection ei, W.toEuclidean.starProjection_apply_mem ei⟩
    have hparseval := w.sum_sq_norm_inner_right pi
    rw [momentMap_apply]
    have hnorm_pi : ‖pi‖ ^ 2 = ‖W.toEuclidean.starProjection ei‖ ^ 2 := rfl
    rw [← hnorm_pi, ← hparseval]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hinner_eq : ⟪w a, pi⟫_ℂ = star (Wmat a i) := by
      change ⟪(w a : EuclideanSpace ℂ (Fin n)), W.toEuclidean.starProjection ei⟫_ℂ = star (Wmat a i)
      rw [← inner_conj_symm, Submodule.inner_starProjection_left_eq_right W.toEuclidean,
        Submodule.starProjection_eq_self_iff.mpr (w a).2, EuclideanSpace.inner_single_left,
        map_one, one_mul]
      rfl
    rw [hinner_eq, norm_star]
  have hG_prod : (Matrix.of (scaledFrame fU.1 (x + t • EuclideanSpace.single i (1 : ℝ))) *
      (Matrix.of (scaledFrame fU.1 (x + t • EuclideanSpace.single i (1 : ℝ)))).conjTranspose).det =
      (Matrix.of (scaledFrame fU.1 x) *
        (Matrix.of (scaledFrame fU.1 x)).conjTranspose).det *
        ((1 + (Real.exp (2 * t) - 1) * momentMap W i : ℝ) : ℂ) := by
    have hGx_det : (Matrix.of (scaledFrame fU.1 x) *
        (Matrix.of (scaledFrame fU.1 x)).conjTranspose).det =
        M.det * M.conjTranspose.det := by
      rw [hAx_eq, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wmat, hWW,
        Matrix.one_mul, Matrix.det_mul]
    rw [hAxt_eq, Matrix.conjTranspose_mul, Matrix.mul_assoc M,
      ← Matrix.mul_assoc (Wmat * D), Matrix.det_mul, Matrix.det_mul, hdet_H, hsum_norm,
      hGx_det]
    simp only [α, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_sub]
    ring
  rw [gramDetRe, hG_prod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero]
  rfl

private theorem hasDerivAt_log_gramDetRe_sub {d n : ℕ} (fU : finiteFullRankFrame ℂ d n)
    (x : EuclideanSpace ℝ (Fin n)) (hpos : ∀ y, 0 < gramDetRe fU.1 y) (i : Fin n) :
    HasDerivAt
      (fun t : ℝ ↦ (1 / 2 : ℝ) *
        Real.log (gramDetRe fU.1 (x + t • EuclideanSpace.single i (1 : ℝ))) -
        ⟪x + t • EuclideanSpace.single i (1 : ℝ), equalNormTarget d n⟫_ℝ)
      (momentMap (diagTorusAction (gExp x) (frameSpan fU)) i - equalNormTarget d n i) 0 := by
  let μi := momentMap (diagTorusAction (gExp x) (frameSpan fU)) i
  let q : ℝ → ℝ := fun t ↦ 1 + (Real.exp (2 * t) - 1) * μi
  have hq_pos : ∀ t : ℝ, 0 < q t := fun t ↦ by
    have hmul : gramDetRe fU.1 x * q t =
        gramDetRe fU.1 (x + t • EuclideanSpace.single i (1 : ℝ)) :=
      (gramDetRe_line fU x i t).symm
    exact pos_of_mul_pos_right (hmul ▸ hpos _) (hpos x).le
  have hfn_eq : (fun t : ℝ ↦ (1 / 2 : ℝ) *
      Real.log (gramDetRe fU.1 (x + t • EuclideanSpace.single i (1 : ℝ))) -
      ⟪x + t • EuclideanSpace.single i (1 : ℝ), equalNormTarget d n⟫_ℝ) =
      fun t : ℝ ↦ ((1 / 2 : ℝ) * Real.log (gramDetRe fU.1 x) - ⟪x, equalNormTarget d n⟫_ℝ) +
        ((1 / 2 : ℝ) * Real.log (q t) - t * equalNormTarget d n i) := by
    ext t
    rw [gramDetRe_line fU x i t, Real.log_mul (hpos x).ne' (hq_pos t).ne',
      inner_add_left, inner_smul_left]
    have hei : ⟪EuclideanSpace.single i (1 : ℝ), equalNormTarget d n⟫_ℝ =
        equalNormTarget d n i := by
      simp [EuclideanSpace.inner_single_left]
    rw [hei]
    change (1 / 2 : ℝ) * (Real.log (gramDetRe fU.1 x) + Real.log (q t)) -
        (⟪x, equalNormTarget d n⟫_ℝ + t * equalNormTarget d n i) = _
    ring
  rw [hfn_eq]
  have hq_deriv : HasDerivAt q (2 * μi) 0 := by
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (2 * t) - 1) 2 0 := by
      simpa using (h2.exp).sub_const 1
    simpa [q] using (hexp.mul_const μi).const_add 1
  have hlog_deriv : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log (q t)) μi 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.log (q t)) (2 * μi) 0 := by
      have hcomp := (Real.hasDerivAt_log (hq_pos 0).ne').comp (0 : ℝ) hq_deriv
      simpa [q, Function.comp_def] using hcomp
    have h2 := h1.const_mul (1 / 2 : ℝ)
    convert h2 using 1
    ring
  have hlin : HasDerivAt (fun t : ℝ ↦ t * equalNormTarget d n i) (equalNormTarget d n i) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (equalNormTarget d n i)
  have htot := (hlog_deriv.sub hlin).const_add
    ((1 / 2 : ℝ) * Real.log (gramDetRe fU.1 x) - ⟪x, equalNormTarget d n⟫_ℝ)
  convert htot using 1

private theorem exists_approx_critical_point {d n : ℕ} (fU : finiteFullRankFrame ℂ d n)
    (hdet_pos : ∀ y : EuclideanSpace ℝ (Fin n), 0 < gramDetRe fU.1 y)
    {C₀ : ℝ}
    (hΨ_lb : ∀ x : EuclideanSpace ℝ (Fin n),
      C₀ ≤ (1 / 2 : ℝ) * Real.log (gramDetRe fU.1 x) - ⟪x, equalNormTarget d n⟫_ℝ)
    (hΨ_cont : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
      (1 / 2 : ℝ) * Real.log (gramDetRe fU.1 x) - ⟪x, equalNormTarget d n⟫_ℝ)
    {ε : ℝ} (hε_pos : 0 < ε) :
    ∃ x : EuclideanSpace ℝ (Fin n),
      ‖momentMap (diagTorusAction (gExp x) (frameSpan fU)) - equalNormTarget d n‖ ^ 2 ≤
        2 * ε * max 0
          (((1 / 2 : ℝ) * Real.log (gramDetRe fU.1 0) - ⟪0, equalNormTarget d n⟫_ℝ) - C₀) := by
  let Ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    (1 / 2 : ℝ) * Real.log (gramDetRe fU.1 x) - ⟪x, equalNormTarget d n⟫_ℝ
  let Φ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Ψ x + (ε / 2) * ‖x‖ ^ 2
  have hΦ_cont : Continuous Φ :=
    hΨ_cont.add (continuous_const.mul (continuous_norm.pow 2))
  let M₀ : ℝ := max 0 (Ψ 0 - C₀)
  have hM₀_nonneg : 0 ≤ M₀ := le_max_left _ _
  let R : ℝ := Real.sqrt (2 * (M₀ + 1) / ε)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : (ε / 2) * R ^ 2 = M₀ + 1 := by
    rw [Real.sq_sqrt (by positivity)]
    field_simp [hε_pos.ne']
  have hK_ne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hR_pos.le⟩
  obtain ⟨xk, hxk_mem, hxk_min⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).exists_isMinOn hK_ne
      hΦ_cont.continuousOn
  have hΦ0 : Φ xk ≤ Φ 0 := hxk_min (Metric.mem_closedBall_self hR_pos.le)
  have hΦ_lb : ∀ x : EuclideanSpace ℝ (Fin n), C₀ + (ε / 2) * ‖x‖ ^ 2 ≤ Φ x := fun x ↦
    add_le_add_left (hΨ_lb x) _
  have hnorm_lt : ‖xk‖ < R := by
    by_contra hge
    push Not at hge
    have hsq : R ^ 2 ≤ ‖xk‖ ^ 2 := by nlinarith [hR_pos.le, norm_nonneg xk]
    have h1 : Φ 0 < C₀ + (ε / 2) * R ^ 2 := by
      have hΦ0_eq : Φ 0 = Ψ 0 := by simp [Φ]
      have hle_M₀ : Ψ 0 - C₀ ≤ M₀ := le_max_right _ _
      linarith
    have h2 : C₀ + (ε / 2) * R ^ 2 ≤ Φ xk :=
      le_trans (by gcongr) (hΦ_lb xk)
    linarith
  have hxk_loc : IsLocalMin Φ xk :=
    IsMinOn.isLocalMin hxk_min
      (Metric.closedBall_mem_nhds_of_mem
        (by simpa [Metric.mem_ball, dist_zero_right] using hnorm_lt))
  have hcoord : ∀ i : Fin n,
      momentMap (diagTorusAction (gExp xk) (frameSpan fU)) i - equalNormTarget d n i =
        -(ε * xk i) := by
    intro i
    let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ xk + t • EuclideanSpace.single i (1 : ℝ)
    have hγ_loc : IsLocalMin (Φ ∘ γ) 0 := by
      have hγ_cont : ContinuousAt γ 0 :=
        continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      have hγ0 : γ 0 = xk := by simp [γ]
      exact IsMinFilter.comp_of_tendsto (hγ0.symm ▸ hxk_loc) hγ_cont.tendsto
    have hnorm_sq : (fun t : ℝ ↦ (ε / 2) * ‖γ t‖ ^ 2) =
        fun t : ℝ ↦ (ε / 2) * (‖xk‖ ^ 2 + 2 * t * xk i + t ^ 2) := by
      ext t
      have heq := norm_add_sq_real xk (t • EuclideanSpace.single i (1 : ℝ))
      have hinner : ⟪xk, t • EuclideanSpace.single i (1 : ℝ)⟫_ℝ = t * xk i := by
        rw [inner_smul_right, EuclideanSpace.inner_single_right, starRingEnd_apply,
          star_trivial, one_mul, mul_comm]
      have hsingle : ‖t • EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = t ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one, sq_abs]
      rw [hinner, hsingle] at heq
      dsimp only [γ]
      rw [heq]
      ring
    have hpen_deriv : HasDerivAt (fun t : ℝ ↦ (ε / 2) * ‖γ t‖ ^ 2) (ε * xk i) 0 := by
      rw [hnorm_sq]
      have h1 : HasDerivAt (fun t : ℝ ↦ ‖xk‖ ^ 2 + 2 * t * xk i + t ^ 2) (2 * xk i) 0 := by
        have ha : HasDerivAt (fun t : ℝ ↦ 2 * t * xk i) (2 * xk i) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (xk i)
        have hb : HasDerivAt (fun t : ℝ ↦ t ^ 2) 0 0 := by
          simpa using (hasDerivAt_pow 2 (0 : ℝ))
        have hab := (ha.const_add (‖xk‖ ^ 2)).add hb
        convert hab using 1; ring
      convert h1.const_mul (ε / 2) using 1
      ring
    have hΨ_deriv := hasDerivAt_log_gramDetRe_sub fU xk hdet_pos i
    have hΦ_deriv : HasDerivAt (Φ ∘ γ)
        (momentMap (diagTorusAction (gExp xk) (frameSpan fU)) i - equalNormTarget d n i +
          ε * xk i) 0 :=
      hΨ_deriv.add hpen_deriv
    have hzero := hγ_loc.hasDerivAt_eq_zero hΦ_deriv
    linarith
  have hnorm_eq : ‖momentMap (diagTorusAction (gExp xk) (frameSpan fU)) - equalNormTarget d n‖ ^ 2 =
      ε ^ 2 * ‖xk‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (momentMap (diagTorusAction (gExp xk) (frameSpan fU)) - equalNormTarget d n) i =
        -(ε * xk i) :=
      hcoord i
    rw [hi, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs]
    ring
  have hbound_xk : (ε / 2) * ‖xk‖ ^ 2 ≤ M₀ := by
    have hΦ0_eq : Φ 0 = Ψ 0 := by simp [Φ]
    have hle_M₀ : Ψ 0 - C₀ ≤ M₀ := le_max_right _ _
    linarith [hΦ_lb xk]
  refine ⟨xk, ?_⟩
  rw [hnorm_eq]
  calc ε ^ 2 * ‖xk‖ ^ 2 = 2 * ε * ((ε / 2) * ‖xk‖ ^ 2) := by ring
    _ ≤ 2 * ε * M₀ := by gcongr

/-- **Unconditional Kempf--Ness / Hilbert--Mumford converse**: every Hilbert--Mumford semistable
complex `d`-plane is GIT `c`-semistable. -/
theorem isGITSemistable_of_isHilbertMumfordSemistable {d n : ℕ}
    {V : finiteGrassmannian ℂ d n} (hHM : IsHilbertMumfordSemistable V) :
    IsGITSemistable V := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hd0 : d = 0 := Nat.le_zero.mp ((nonempty_iff_le (𝕜 := ℂ)).mp ⟨V⟩)
    subst hd0
    refine equalNormLocus_subset_isGITSemistable ?_
    rw [mem_equalNormLocus_iff_forall_momentMap_eq]
    intro i; exact Fin.elim0 i
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine equalNormLocus_subset_isGITSemistable ?_
    rw [mem_equalNormLocus_iff_momentMap_eq hn]
    ext i
    have hbot : V.toEuclidean = ⊥ := Submodule.finrank_eq_zero.mp (finrank_toEuclidean V)
    simp [momentMap_apply, hbot, equalNormTarget_apply]
  -- Now `0 < d` and `0 < n`. Choose an orthonormal basis `u` of `V.toEuclidean`.
  let u : OrthonormalBasis (Fin d) ℂ V.toEuclidean :=
    (stdOrthonormalBasis ℂ V.toEuclidean).reindex (finCongr (finrank_toEuclidean V))
  let U : Fin d → Fin n → ℂ := fun a j ↦ (u a : EuclideanSpace ℂ (Fin n)) j
  have hU_li : LinearIndependent ℂ U := by
    have h1 : LinearIndependent ℂ (fun a ↦ (u a : EuclideanSpace ℂ (Fin n))) :=
      u.toBasis.linearIndependent.map' V.toEuclidean.subtype V.toEuclidean.ker_subtype
    exact h1.map' (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).toLinearMap
      (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).ker
  let fU : finiteFullRankFrame ℂ d n := ⟨U, hU_li⟩
  have hfU : frameSpan fU = V := toEuclidean_injective <| by
    rw [toEuclidean_frameSpan]
    have hrange : Set.range (fun a ↦ WithLp.toLp 2 (fU.1 a)) =
        (V.toEuclidean.subtype '' Set.range u.toBasis) := by
      ext y; simp [fU, U]
    rw [hrange, ← Submodule.map_span, u.toBasis.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  -- Define the strictly positive lower bound `m₀ = min_{B ∈ S(V)} ‖plucker U B‖^2`.
  let S : Finset (Set.powersetCard (Fin n) d) :=
    Finset.univ.filter fun s ↦ s.1 ∈ pluckerSupport V
  obtain ⟨B₀, hB₀⟩ := nonempty_pluckerSupport V
  have hS_ne : S.Nonempty := ⟨⟨B₀, hB₀.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB₀⟩⟩
  let m₀ : ℝ := S.inf' hS_ne fun s ↦ ‖plucker U s‖ ^ 2
  have hm₀_pos : 0 < m₀ := by
    rw [Finset.lt_inf'_iff]
    intro s hs
    have hsV : s.1 ∈ pluckerSupport (frameSpan fU) := hfU ▸ (Finset.mem_filter.mp hs).2
    have hne : plucker U s ≠ 0 := (mem_pluckerSupport_iff_plucker_ne_zero fU s.2).mp hsV
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  -- Lower bound `gramDetRe U x ≥ m₀ * exp (2 * ⟪x, c⟫) > 0` for all `x`.
  have hdet_lb : ∀ x : EuclideanSpace ℝ (Fin n),
      m₀ * Real.exp (2 * ⟪x, equalNormTarget d n⟫_ℝ) ≤ gramDetRe U x := fun x ↦ by
    obtain ⟨B, hBV, hinner⟩ := exists_pluckerSupport_inner_ge hHM x
    let s : Set.powersetCard (Fin n) d := ⟨B, hBV.1⟩
    have hsS : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBV⟩
    have hm₀_le : m₀ ≤ ‖plucker U s‖ ^ 2 := Finset.inf'_le _ hsS
    have hterm_le : ‖plucker U s‖ ^ 2 * Real.exp (2 * ⟪x, basisIndicator s.1⟫_ℝ) ≤
        gramDetRe U x := by
      rw [gramDetRe_eq_sum]
      exact Finset.single_le_sum (f := fun t : Set.powersetCard (Fin n) d ↦
          ‖plucker U t‖ ^ 2 * Real.exp (2 * ⟪x, basisIndicator t.1⟫_ℝ))
        (fun t _ ↦ by positivity) (Finset.mem_univ s)
    calc m₀ * Real.exp (2 * ⟪x, equalNormTarget d n⟫_ℝ)
        ≤ ‖plucker U s‖ ^ 2 * Real.exp (2 * ⟪x, equalNormTarget d n⟫_ℝ) := by gcongr
      _ ≤ ‖plucker U s‖ ^ 2 * Real.exp (2 * ⟪x, basisIndicator s.1⟫_ℝ) := by gcongr
      _ ≤ gramDetRe U x := hterm_le
  have hdet_pos : ∀ x : EuclideanSpace ℝ (Fin n), 0 < gramDetRe U x := fun x ↦
    lt_of_lt_of_le (mul_pos hm₀_pos (Real.exp_pos _)) (hdet_lb x)
  -- Kempf--Ness potential `Ψ(x) = (1/2) log det(x) - ⟪x, c⟫ ≥ C₀`.
  let Ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    (1 / 2 : ℝ) * Real.log (gramDetRe U x) - ⟪x, equalNormTarget d n⟫_ℝ
  let C₀ : ℝ := (1 / 2 : ℝ) * Real.log m₀
  have hΨ_lb : ∀ x : EuclideanSpace ℝ (Fin n), C₀ ≤ Ψ x := fun x ↦ by
    have hlog := Real.log_le_log (mul_pos hm₀_pos (Real.exp_pos _)) (hdet_lb x)
    rw [Real.log_mul hm₀_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    dsimp only [Ψ, C₀]
    linarith
  have hΨ_cont : Continuous Ψ :=
    (continuous_const.mul ((continuous_gramDetRe U).log fun x ↦ (hdet_pos x).ne')).sub
      (continuous_id.inner continuous_const)
  -- For each `k : ℕ`, minimize `Φ_ε(x) = Ψ(x) + (ε/2) ‖x‖^2` with `ε = 1 / (k + 1)`.
  have hexists_xk : ∀ k : ℕ, ∃ x : EuclideanSpace ℝ (Fin n),
      let ε : ℝ := 1 / ((k : ℝ) + 1)
      ‖momentMap (diagTorusAction (gExp x) V) - equalNormTarget d n‖ ^ 2 ≤
        2 * ε * max 0 (Ψ 0 - C₀) := fun k ↦ by
    simpa [hfU, Ψ] using
      exists_approx_critical_point fU hdet_pos hΨ_lb hΨ_cont
        (ε := 1 / ((k : ℝ) + 1)) (by positivity)
  choose xSeq hxSeq using hexists_xk
  let WSeq : ℕ → finiteGrassmannian ℂ d n := fun k ↦ diagTorusAction (gExp (xSeq k)) V
  obtain ⟨W, hW_cl⟩ := exists_clusterPt_of_compactSpace (Filter.map WSeq Filter.atTop)
  have hW_map : MapClusterPt W Filter.atTop WSeq := hW_cl
  have hW_clos : W ∈ closure (Set.range fun g : Fin n → ℂˣ ↦ diagTorusAction g V) :=
    isClosed_closure.mem_of_mapClusterPt hW_map
      (Filter.Eventually.of_forall fun k ↦ subset_closure ⟨gExp (xSeq k), rfl⟩)
  have hW_mu_cl : MapClusterPt (momentMap W) Filter.atTop (momentMap ∘ WSeq) :=
    MapClusterPt.continuousAt_comp continuous_momentMap.continuousAt hW_map
  have hbound_tendsto : Filter.Tendsto
      (fun k : ℕ ↦ 2 * (1 / ((k : ℝ) + 1)) * max 0 (Ψ 0 - C₀)) Filter.atTop (𝓝 0) := by
    have hinv : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using (tendsto_const_nhds.mul hinv).mul tendsto_const_nhds
  have hdist_tendsto : Filter.Tendsto
      (fun k : ℕ ↦ ‖momentMap (WSeq k) - equalNormTarget d n‖) Filter.atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsq : Filter.Tendsto
        (fun k : ℕ ↦ ‖momentMap (WSeq k) - equalNormTarget d n‖ ^ 2) Filter.atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound_tendsto
        (fun k ↦ sq_nonneg _) hxSeq
    have hsqrt := hsq.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have hmu_tendsto : Filter.Tendsto (momentMap ∘ WSeq) Filter.atTop (𝓝 (equalNormTarget d n)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hdist_tendsto
  have hmu_eq : momentMap W = equalNormTarget d n :=
    eq_of_nhds_neBot (hW_mu_cl.neBot.mono (inf_le_inf_left _ hmu_tendsto))
  exact ⟨W, hW_clos, (mem_equalNormLocus_iff_momentMap_eq hn W).mpr hmu_eq⟩

/-- **`thm:Hilber_Mumford`**: Hilbert--Mumford polytope characterization of GIT `c`-semistability
on `finiteGrassmannian ℂ d n`. -/
theorem isGITSemistable_iff_isHilbertMumfordSemistable {d n : ℕ}
    (V : finiteGrassmannian ℂ d n) :
    IsGITSemistable V ↔ IsHilbertMumfordSemistable V :=
  ⟨isHilbertMumfordSemistable_of_isGITSemistable, isGITSemistable_of_isHilbertMumfordSemistable⟩

/-- **`thm:complement_of_Z_is_semistable`**: when `0 < n`, the GIT `c`-semistable locus in
`finiteGrassmannian ℂ d n` is `(unstableLocus ℂ d n)ᶜ`. -/
theorem isGITSemistable_iff_notMem_unstableLocus {d n : ℕ} (hn : 0 < n)
    (V : finiteGrassmannian ℂ d n) :
    IsGITSemistable V ↔ V ∉ unstableLocus ℂ d n :=
  (isGITSemistable_iff_isHilbertMumfordSemistable V).trans
    (isHilbertMumfordSemistable_iff_notMem_unstableLocus hn V)

end KempfNessConverse

/-! ### 3. Under standard Lean axioms, non-vacuity and separation witnesses on `Gr_1(ℂ^2)` -/

section Witnesses

/-- Non-vacuity witness on `finiteGrassmannian ℂ 1 2`: `toComplex diagLine` is GIT `c`-semistable.
-/
theorem isGITSemistable_toComplex_diagLine : IsGITSemistable (toComplex diagLine) :=
  equalNormLocus_subset_isGITSemistable
    ((toComplex_mem_equalNormLocus_iff diagLine).mpr diagLine_mem_equalNormLocus)

/-- Separation witness on `finiteGrassmannian ℂ 1 2`: `toComplex axisLine` is not GIT
`c`-semistable. -/
theorem not_isGITSemistable_toComplex_axisLine : ¬ IsGITSemistable (toComplex axisLine) := by
  rw [isGITSemistable_iff_notMem_unstableLocus (by norm_num), not_not,
    toComplex_mem_unstableLocus_iff]
  exact axisLine_mem_unstableLocus

end Witnesses

end TauCeti.finiteGrassmannian
