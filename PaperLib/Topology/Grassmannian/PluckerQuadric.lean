module

public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.Topology.Grassmannian.Oriented

import PaperLib.LinearAlgebra.ExteriorAlgebra.PluckerQuadric.Basic

/-!
# Unit-Sphere Plücker Embeddings, the Plücker–Klein Quadric, and Totally Nonnegative Contractibility

This module develops three layers of the real Plücker geometry and topology of finite oriented
Grassmannians:

1. **Unit-sphere Plücker closed embedding in arbitrary rank `(r, N)`**:
   For any `r : ℕ+` and `N : ℕ`, Cauchy–Binet and `SO(r)`-invariance descend the Plücker map on
   orthonormal frames `V_r(ℝ^N)` to `orientedPluckerMap r N : finiteOrientedGrassmannian r N →
   S^{C(N, r) - 1}`, which negates under `VectorBundleOrientationCover.deck`, is injective, and is
   a closed topological embedding.
2. **The `(2, 4)` Plücker–Klein quadric sphere and `S² × S²` splitting**:
   Transporting `orientedPluckerMap 2 4` along `powersetCardFourTwoEquiv : Set.powersetCard (Fin 4)
   2 ≃ Fin 6` identifies `Set.range orientedPluckerSix` with `pluckerQuadricSphere` via rank-`4`
   Klein bivector decomposability and positive-determinant `2 × 2` Gram–Schmidt orthonormalization,
   yielding `pluckerQuadricHomeomorph`, `pluckerQuadricSphereHomeomorphProd`, and
   `sphereProdHomeomorph : finiteOrientedGrassmannian 2 4 ≃ₜ S² × S²`.
3. **Totally nonnegative and totally positive Plücker quadrics**:
   Under `pluckerQuadricSphereHomeomorphProd`, `totallyNonnegPluckerQuadric` and
   `totallyPosPluckerQuadric` map homeomorphically onto `totallyNonnegSphereProd` and
   `totallyPosSphereProd` in `S² × S²`. An explicit two-stage contraction to
   `((1/√2, 0, 1/√2), (0, 1, 0))` proves `closure totallyPosPluckerQuadric =
   totallyNonnegPluckerQuadric`, `ContractibleSpace`, and `TauCeti.eulerChar = 1` for
   `totallyNonnegPluckerQuadric`, `totallyNonnegOrientedGrassmannian`, and
   `totallyPosPluckerQuadric`.

## Main declarations

- `TauCeti.finiteOrientedGrassmannian.sum_plucker_sq_orthonormalFrame`,
  `TauCeti.finiteOrientedGrassmannian.plucker_specialOrthogonal_smul`,
  `TauCeti.finiteOrientedGrassmannian.orientedPluckerMap`,
  `TauCeti.finiteOrientedGrassmannian.orientedPluckerMap_deck`,
  `TauCeti.finiteOrientedGrassmannian.orientedPluckerMap_injective`,
  `TauCeti.finiteOrientedGrassmannian.isClosedEmbedding_orientedPluckerMap`
- `TauCeti.finiteOrientedGrassmannian.powersetCardFourTwoEquiv`,
  `TauCeti.finiteOrientedGrassmannian.orientedPluckerSix`,
  `TauCeti.finiteOrientedGrassmannian.pluckerQuadricSphere`,
  `TauCeti.finiteOrientedGrassmannian.range_orientedPluckerSix`,
  `TauCeti.finiteOrientedGrassmannian.pluckerQuadricHomeomorph`,
  `TauCeti.finiteOrientedGrassmannian.pluckerQuadricSphereHomeomorphProd`,
  `TauCeti.finiteOrientedGrassmannian.sphereProdHomeomorph`
- `TauCeti.finiteOrientedGrassmannian.totallyNonnegPluckerQuadric`,
  `TauCeti.finiteOrientedGrassmannian.totallyPosPluckerQuadric`,
  `TauCeti.finiteOrientedGrassmannian.totallyNonnegOrientedGrassmannian`,
  `TauCeti.finiteOrientedGrassmannian.totallyNonnegOrientedGrassmannianHomeomorph`,
  `TauCeti.finiteOrientedGrassmannian.closure_totallyPosPluckerQuadric_eq`,
  `TauCeti.finiteOrientedGrassmannian.instContractibleSpaceTotallyNonnegPluckerQuadric`,
  `TauCeti.finiteOrientedGrassmannian.instContractibleSpaceTotallyNonnegOrientedGrassmannian`,
  `TauCeti.finiteOrientedGrassmannian.instContractibleSpaceTotallyPosPluckerQuadric`,
  `TauCeti.finiteOrientedGrassmannian.eulerChar_totallyNonnegPluckerQuadric`,
  `TauCeti.finiteOrientedGrassmannian.eulerChar_totallyNonnegOrientedGrassmannian`,
  `TauCeti.finiteOrientedGrassmannian.eulerChar_totallyPosPluckerQuadric`
-/

public section

noncomputable section

open Function Matrix Metric Set Topology unitInterval
open scoped RealInnerProductSpace

namespace TauCeti

namespace finiteOrientedGrassmannian

/-! ### 1. Unit-sphere Plücker embedding of `finiteOrientedGrassmannian r N` -/

section UnitSpherePlucker

/-- For any real orthonormal `r`-frame `f` in `ℝ^N`, the sum of the squares of its Plücker
coordinates equals `1`, by the Cauchy–Binet Gram-determinant formula. -/
theorem sum_plucker_sq_orthonormalFrame {r N : ℕ} (f : finiteOrthonormalFrame ℝ r N) :
    ∑ s : Set.powersetCard (Fin N) r, (TauCeti.plucker f.1 s) ^ 2 = 1 := by
  have hgram : Matrix.of f.1 * (Matrix.of f.1).transpose = 1 := by
    ext i j
    have horth := orthonormal_iff_ite.1 f.2 i j
    rw [PiLp.inner_apply] at horth
    simp only [RCLike.inner_apply, conj_trivial] at horth
    simpa only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.one_apply,
      mul_comm (f.1 i _)] using horth
  have hcb := Matrix.det_mul_transpose_eq_sum_plucker_sq (Matrix.of f.1)
  rw [hgram, Matrix.det_one] at hcb
  exact hcb.symm

/-- Acting on a real orthonormal `r`-frame by a special orthogonal matrix leaves all Plücker
coordinates unchanged. -/
@[simp, grind =]
theorem plucker_specialOrthogonal_smul {r N : ℕ}
    (A : Matrix.specialOrthogonalGroup (Fin r) ℝ) (f : finiteOrthonormalFrame ℝ r N)
    (s : Set.powersetCard (Fin N) r) :
    TauCeti.plucker (A • f).1 s = TauCeti.plucker f.1 s := by
  rw [finiteOrthonormalFrame.specialUnitaryGroup_smul_def, finiteOrthonormalFrame.coe_smul,
    Submonoid.coe_inclusion, TauCeti.plucker_sum_smul,
    (Matrix.mem_specialUnitaryGroup_iff.1 A.2).2, one_mul]

/-- The Euclidean Plücker vector of any real orthonormal `r`-frame lies on the unit sphere in
`EuclideanSpace ℝ (Set.powersetCard (Fin N) r)`. -/
theorem mem_sphere_toLp_plucker_orthonormalFrame {r N : ℕ} (f : finiteOrthonormalFrame ℝ r N) :
    (WithLp.toLp 2 (TauCeti.plucker f.1) : EuclideanSpace ℝ (Set.powersetCard (Fin N) r)) ∈
      Metric.sphere 0 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hsq : ‖(WithLp.toLp 2 (TauCeti.plucker f.1) :
      EuclideanSpace ℝ (Set.powersetCard (Fin N) r))‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simpa only [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs] using
      sum_plucker_sq_orthonormalFrame f
  nlinarith [norm_nonneg (WithLp.toLp 2 (TauCeti.plucker f.1) :
    EuclideanSpace ℝ (Set.powersetCard (Fin N) r))]

/-- **Unit-sphere oriented Plücker map** sending an oriented `r`-plane in `ℝ^N` to the unit
Euclidean Plücker vector of any positively oriented orthonormal basis, descended along
`specialOrthogonalOrbitHomeomorph r N`. -/
def orientedPluckerMap (r : ℕ+) (N : ℕ) :
    finiteOrientedGrassmannian r N →
      Metric.sphere (0 : EuclideanSpace ℝ (Set.powersetCard (Fin N) r)) 1 := fun V ↦
  Quotient.lift
    (fun f : finiteOrthonormalFrame ℝ r N ↦
      ⟨WithLp.toLp 2 (TauCeti.plucker f.1), mem_sphere_toLp_plucker_orthonormalFrame f⟩)
    (fun a b hab ↦ by
      obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.1 hab
      ext s
      exact plucker_specialOrthogonal_smul g b s)
    ((specialOrthogonalOrbitHomeomorph r N).symm V)

/-- Definitional unfolding of `orientedPluckerMap`. -/
theorem orientedPluckerMap_def (r : ℕ+) (N : ℕ) (V : finiteOrientedGrassmannian r N) :
    orientedPluckerMap r N V =
      Quotient.lift
        (fun f : finiteOrthonormalFrame ℝ r N ↦
          ⟨WithLp.toLp 2 (TauCeti.plucker f.1), mem_sphere_toLp_plucker_orthonormalFrame f⟩)
        (fun a b hab ↦ by
          obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.1 hab
          ext s
          exact plucker_specialOrthogonal_smul g b s)
        ((specialOrthogonalOrbitHomeomorph r N).symm V) := by
  rfl

/-- Evaluating `orientedPluckerMap r N` on the oriented span of an orthonormal frame recovers its
unit Euclidean Plücker vector. -/
@[simp, grind =]
theorem orientedPluckerMap_orientedFrameSpan_toFullRankFrame {r : ℕ+} {N : ℕ}
    (f : finiteOrthonormalFrame ℝ r N) :
    orientedPluckerMap r N (orientedFrameSpan f.toFullRankFrame) =
      ⟨WithLp.toLp 2 (TauCeti.plucker f.1), mem_sphere_toLp_plucker_orthonormalFrame f⟩ := by
  rw [orientedPluckerMap_def, specialOrthogonalOrbitHomeomorph_symm_orientedFrameSpan]
  rfl

/-- The unit-sphere oriented Plücker map `orientedPluckerMap r N` is continuous. -/
@[fun_prop]
theorem continuous_orientedPluckerMap (r : ℕ+) (N : ℕ) :
    Continuous (orientedPluckerMap r N) := by
  refine isQuotientMap_orientedFrameSpan_toFullRankFrame.continuous_iff.2 ?_
  have hcont : Continuous fun f : finiteOrthonormalFrame ℝ r N ↦
      (⟨WithLp.toLp 2 (TauCeti.plucker f.1), mem_sphere_toLp_plucker_orthonormalFrame f⟩ :
        Metric.sphere (0 : EuclideanSpace ℝ (Set.powersetCard (Fin N) r)) 1) :=
    Continuous.subtype_mk
      ((PiLp.continuous_toLp 2 _).comp (TauCeti.continuous_plucker.comp continuous_subtype_val))
      mem_sphere_toLp_plucker_orthonormalFrame
  simpa only [Function.comp_def, orientedPluckerMap_orientedFrameSpan_toFullRankFrame] using hcont

/-- The orientation-reversing deck involution `VectorBundleOrientationCover.deck` negates the
unit-sphere oriented Plücker vector. -/
@[simp, grind =]
theorem orientedPluckerMap_deck {r : ℕ+} {N : ℕ} (V : finiteOrientedGrassmannian r N) :
    orientedPluckerMap r N (VectorBundleOrientationCover.deck V) = -orientedPluckerMap r N V := by
  obtain ⟨f, rfl⟩ := surjective_orientedFrameSpan_toFullRankFrame V
  let i₀ : Fin r := ⟨0, r.pos⟩
  let d : Fin r → ℝ := Function.update 1 i₀ (-1)
  have hd (i : Fin r) : d i * d i = 1 := by
    by_cases hi : i = i₀ <;> simp [d, hi, Function.update_of_ne]
  let A : Matrix.unitaryGroup (Fin r) ℝ := ⟨Matrix.diagonal d, Matrix.mem_unitaryGroup_iff.2 <| by
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, star_trivial,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext hd)⟩
  have hdet : (A : Matrix (Fin r) (Fin r) ℝ).det = -1 := by
    simp [A, d, Matrix.det_diagonal, Finset.prod_update_of_mem]
  have hA : (Unitary.toUnits A : Matrix (Fin r) (Fin r) ℝ).det < 0 := by
    rw [Unitary.val_toUnits_apply, hdet]; norm_num
  have hdeck : orientedFrameSpan (A • f).toFullRankFrame =
      VectorBundleOrientationCover.deck (orientedFrameSpan f.toFullRankFrame) := by
    rw [finiteOrthonormalFrame.toFullRankFrame_smul, orientedFrameSpan_smul_of_det_neg hA]
  rw [← hdeck, orientedPluckerMap_orientedFrameSpan_toFullRankFrame,
    orientedPluckerMap_orientedFrameSpan_toFullRankFrame]
  ext s
  simp [finiteOrthonormalFrame.coe_smul, TauCeti.plucker_sum_smul, hdet]

/-- The unit-sphere oriented Plücker map `orientedPluckerMap r N` is injective. -/
theorem orientedPluckerMap_injective (r : ℕ+) (N : ℕ) :
    Function.Injective (orientedPluckerMap r N) := by
  intro V W hVW
  obtain ⟨f, rfl⟩ := surjective_orientedFrameSpan_toFullRankFrame V
  obtain ⟨g, rfl⟩ := surjective_orientedFrameSpan_toFullRankFrame W
  dsimp only at hVW ⊢
  have hpl : TauCeti.plucker f.1 = TauCeti.plucker g.1 := by
    ext s
    have hs := congrArg (fun x :
        Metric.sphere (0 : EuclideanSpace ℝ (Set.powersetCard (Fin N) r)) 1 ↦ x.1 s) hVW
    simpa only [orientedPluckerMap_orientedFrameSpan_toFullRankFrame, WithLp.ofLp_toLp] using hs
  have hspan : finiteGrassmannian.frameSpan f.toFullRankFrame =
      finiteGrassmannian.frameSpan g.toFullRankFrame := by
    apply finiteGrassmannian.pluckerMap_injective
    rw [finiteGrassmannian.pluckerMap_frameSpan, finiteGrassmannian.pluckerMap_frameSpan,
      Projectivization.mk_eq_mk_iff]
    exact ⟨1, by simp [finiteOrthonormalFrame.coe_toFullRankFrame, hpl]⟩
  have hproj : (orientedFrameSpan f.toFullRankFrame).proj =
      (orientedFrameSpan g.toFullRankFrame).proj := by
    simpa only [proj_orientedFrameSpan] using hspan
  rcases VectorBundleOrientationCover.eq_or_eq_deck (by simp) hproj with heq | hdeck
  · exact heq
  · exfalso
    rw [hdeck, orientedPluckerMap_deck] at hVW
    have hval : (orientedPluckerMap r N (orientedFrameSpan g.toFullRankFrame)).1 = 0 := by
      have hneg := congrArg Subtype.val hVW
      ext s
      have hs := congrFun (congrArg WithLp.ofLp hneg) s
      simp only [coe_neg_sphere, PiLp.neg_apply] at hs
      rw [PiLp.zero_apply]; linarith
    have hnorm : ‖(orientedPluckerMap r N (orientedFrameSpan g.toFullRankFrame)).1‖ = 1 :=
      mem_sphere_zero_iff_norm.1 (orientedPluckerMap r N (orientedFrameSpan g.toFullRankFrame)).2
    rw [hval, norm_zero] at hnorm
    exact zero_ne_one hnorm

/-- The unit-sphere oriented Plücker map `orientedPluckerMap r N` is a closed topological
embedding, as a continuous injection from a compact space into a Hausdorff space. -/
theorem isClosedEmbedding_orientedPluckerMap (r : ℕ+) (N : ℕ) :
    Topology.IsClosedEmbedding (orientedPluckerMap r N) :=
  (continuous_orientedPluckerMap r N).isClosedEmbedding (orientedPluckerMap_injective r N)

end UnitSpherePlucker

/-! ### 2. The `(2, 4)` Plücker–Klein quadric sphere and homeomorphism `Gr_+(2, 4) ≃ₜ S² × S²` -/

section PluckerQuadricFourTwo

private lemma finset_card_two_fin_four {t : Finset (Fin 4)} (ht : t.card = 2) :
    t = {0, 1} ∨ t = {0, 2} ∨ t = {0, 3} ∨ t = {1, 2} ∨ t = {1, 3} ∨ t = {2, 3} := by
  rw [Finset.card_eq_two] at ht
  obtain ⟨i, j, hij, rfl⟩ := ht
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · fin_cases i <;> fin_cases j <;> first | exact absurd hlt (by decide) | simp
  · rw [Finset.pair_comm]
    fin_cases j <;> fin_cases i <;> first | exact absurd hgt (by decide) | simp

/-- Lexicographic equivalence `Set.powersetCard (Fin 4) 2 ≃ Fin 6` sending `{0, 1} ↦ 0`,
`{0, 2} ↦ 1`, `{0, 3} ↦ 2`, `{1, 2} ↦ 3`, `{1, 3} ↦ 4`, and `{2, 3} ↦ 5`. -/
def powersetCardFourTwoEquiv : Set.powersetCard (Fin 4) 2 ≃ Fin 6 where
  toFun s :=
    if s.1 = {0, 1} then 0 else if s.1 = {0, 2} then 1 else if s.1 = {0, 3} then 2
    else if s.1 = {1, 2} then 3 else if s.1 = {1, 3} then 4 else 5
  invFun :=
    ![⟨{0, 1}, Set.powersetCard.mem_iff.mpr (by decide)⟩,
      ⟨{0, 2}, Set.powersetCard.mem_iff.mpr (by decide)⟩,
      ⟨{0, 3}, Set.powersetCard.mem_iff.mpr (by decide)⟩,
      ⟨{1, 2}, Set.powersetCard.mem_iff.mpr (by decide)⟩,
      ⟨{1, 3}, Set.powersetCard.mem_iff.mpr (by decide)⟩,
      ⟨{2, 3}, Set.powersetCard.mem_iff.mpr (by decide)⟩]
  left_inv s := by
    apply Subtype.ext
    dsimp only
    rcases finset_card_two_fin_four (Set.powersetCard.mem_iff.mp s.2) with h | h | h | h | h | h <;>
      · rw [h]; decide
  right_inv k := by fin_cases k <;> decide

@[simp, grind =]
theorem powersetCardFourTwoEquiv_symm_zero :
    powersetCardFourTwoEquiv.symm 0 = ⟨{0, 1}, Set.powersetCard.mem_iff.mpr (by decide)⟩ := by
  rfl

@[simp, grind =]
theorem powersetCardFourTwoEquiv_symm_one :
    powersetCardFourTwoEquiv.symm 1 = ⟨{0, 2}, Set.powersetCard.mem_iff.mpr (by decide)⟩ := by
  rfl

@[simp, grind =]
theorem powersetCardFourTwoEquiv_symm_two :
    powersetCardFourTwoEquiv.symm 2 = ⟨{0, 3}, Set.powersetCard.mem_iff.mpr (by decide)⟩ := by
  rfl

@[simp, grind =]
theorem powersetCardFourTwoEquiv_symm_three :
    powersetCardFourTwoEquiv.symm 3 = ⟨{1, 2}, Set.powersetCard.mem_iff.mpr (by decide)⟩ := by
  rfl

@[simp, grind =]
theorem powersetCardFourTwoEquiv_symm_four :
    powersetCardFourTwoEquiv.symm 4 = ⟨{1, 3}, Set.powersetCard.mem_iff.mpr (by decide)⟩ := by
  rfl

@[simp, grind =]
theorem powersetCardFourTwoEquiv_symm_five :
    powersetCardFourTwoEquiv.symm 5 = ⟨{2, 3}, Set.powersetCard.mem_iff.mpr (by decide)⟩ := by
  rfl

@[simp, grind =]
theorem powersetCardFourTwoEquiv_zero_one
    {h : ({0, 1} : Finset (Fin 4)) ∈ Set.powersetCard (Fin 4) 2} :
    powersetCardFourTwoEquiv ⟨{0, 1}, h⟩ = 0 := by
  have hs : (⟨{0, 1}, h⟩ : _) = powersetCardFourTwoEquiv.symm 0 := Subtype.ext rfl
  exact hs ▸ powersetCardFourTwoEquiv.apply_symm_apply 0

@[simp, grind =]
theorem powersetCardFourTwoEquiv_zero_two
    {h : ({0, 2} : Finset (Fin 4)) ∈ Set.powersetCard (Fin 4) 2} :
    powersetCardFourTwoEquiv ⟨{0, 2}, h⟩ = 1 := by
  have hs : (⟨{0, 2}, h⟩ : _) = powersetCardFourTwoEquiv.symm 1 := Subtype.ext rfl
  exact hs ▸ powersetCardFourTwoEquiv.apply_symm_apply 1

@[simp, grind =]
theorem powersetCardFourTwoEquiv_zero_three
    {h : ({0, 3} : Finset (Fin 4)) ∈ Set.powersetCard (Fin 4) 2} :
    powersetCardFourTwoEquiv ⟨{0, 3}, h⟩ = 2 := by
  have hs : (⟨{0, 3}, h⟩ : _) = powersetCardFourTwoEquiv.symm 2 := Subtype.ext rfl
  exact hs ▸ powersetCardFourTwoEquiv.apply_symm_apply 2

@[simp, grind =]
theorem powersetCardFourTwoEquiv_one_two
    {h : ({1, 2} : Finset (Fin 4)) ∈ Set.powersetCard (Fin 4) 2} :
    powersetCardFourTwoEquiv ⟨{1, 2}, h⟩ = 3 := by
  have hs : (⟨{1, 2}, h⟩ : _) = powersetCardFourTwoEquiv.symm 3 := Subtype.ext rfl
  exact hs ▸ powersetCardFourTwoEquiv.apply_symm_apply 3

@[simp, grind =]
theorem powersetCardFourTwoEquiv_one_three
    {h : ({1, 3} : Finset (Fin 4)) ∈ Set.powersetCard (Fin 4) 2} :
    powersetCardFourTwoEquiv ⟨{1, 3}, h⟩ = 4 := by
  have hs : (⟨{1, 3}, h⟩ : _) = powersetCardFourTwoEquiv.symm 4 := Subtype.ext rfl
  exact hs ▸ powersetCardFourTwoEquiv.apply_symm_apply 4

@[simp, grind =]
theorem powersetCardFourTwoEquiv_two_three
    {h : ({2, 3} : Finset (Fin 4)) ∈ Set.powersetCard (Fin 4) 2} :
    powersetCardFourTwoEquiv ⟨{2, 3}, h⟩ = 5 := by
  have hs : (⟨{2, 3}, h⟩ : _) = powersetCardFourTwoEquiv.symm 5 := Subtype.ext rfl
  exact hs ▸ powersetCardFourTwoEquiv.apply_symm_apply 5

/-- Six-coordinate Euclidean Plücker map on `finiteOrientedGrassmannian 2 4`, transporting
`(orientedPluckerMap 2 4 ·).1` along `powersetCardFourTwoEquiv`. -/
def orientedPluckerSix (V : finiteOrientedGrassmannian 2 4) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 fun k : Fin 6 ↦
    ((orientedPluckerMap 2 4 V).1 : EuclideanSpace ℝ (Set.powersetCard (Fin 4) 2))
      (powersetCardFourTwoEquiv.symm k)

/-- Definitional unfolding of `orientedPluckerSix`. -/
theorem orientedPluckerSix_def (V : finiteOrientedGrassmannian 2 4) :
    orientedPluckerSix V =
      WithLp.toLp 2 fun k : Fin 6 ↦
        ((orientedPluckerMap 2 4 V).1 : EuclideanSpace ℝ (Set.powersetCard (Fin 4) 2))
          (powersetCardFourTwoEquiv.symm k) := by
  rfl

@[simp, grind =]
theorem orientedPluckerSix_apply (V : finiteOrientedGrassmannian 2 4) (k : Fin 6) :
    orientedPluckerSix V k =
      ((orientedPluckerMap 2 4 V).1 : EuclideanSpace ℝ (Set.powersetCard (Fin 4) 2))
        (powersetCardFourTwoEquiv.symm k) := by
  rfl

theorem orientedPluckerSix_orientedFrameSpan_toFullRankFrame
    (f : finiteOrthonormalFrame ℝ (2 : ℕ+) 4) (k : Fin 6) :
    orientedPluckerSix (orientedFrameSpan f.toFullRankFrame) k =
      TauCeti.plucker f.1 (powersetCardFourTwoEquiv.symm k) := by
  rw [orientedPluckerSix_apply, orientedPluckerMap_orientedFrameSpan_toFullRankFrame]

/-- Continuity of `orientedPluckerSix`. -/
@[fun_prop]
theorem continuous_orientedPluckerSix : Continuous orientedPluckerSix :=
  (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun k ↦
    (continuous_apply (powersetCardFourTwoEquiv.symm k)).comp <|
      (PiLp.continuous_ofLp 2 _).comp
        (continuous_subtype_val.comp (continuous_orientedPluckerMap 2 4))

@[simp, grind =]
theorem norm_orientedPluckerSix (V : finiteOrientedGrassmannian 2 4) :
    ‖orientedPluckerSix V‖ = 1 := by
  let u : EuclideanSpace ℝ (Set.powersetCard (Fin 4) 2) := (orientedPluckerMap 2 4 V).1
  have hu : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 (orientedPluckerMap 2 4 V).2
  have hsq : ‖orientedPluckerSix V‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [orientedPluckerSix_apply]
    change ∑ k : Fin 6, ‖u (powersetCardFourTwoEquiv.symm k)‖ ^ 2 = 1
    rw [powersetCardFourTwoEquiv.symm.sum_comp fun s ↦ ‖u s‖ ^ 2,
      ← PiLp.norm_sq_eq_of_L2, hu, one_pow]
  nlinarith [norm_nonneg (orientedPluckerSix V)]

/-- Orientation reversal negates the six-coordinate Plücker vector `orientedPluckerSix`. -/
@[grind =]
theorem orientedPluckerSix_deck (V : finiteOrientedGrassmannian 2 4) :
    orientedPluckerSix (VectorBundleOrientationCover.deck V) = -orientedPluckerSix V := by
  ext k
  rw [PiLp.neg_apply, orientedPluckerSix_apply, orientedPluckerSix_apply, orientedPluckerMap_deck]
  rfl

/-- Injectivity of `orientedPluckerSix`. -/
theorem orientedPluckerSix_injective : Function.Injective orientedPluckerSix := by
  intro V W h
  apply orientedPluckerMap_injective 2 4
  ext s
  have hs := congrArg (fun x : EuclideanSpace ℝ (Fin 6) ↦ x (powersetCardFourTwoEquiv s)) h
  rw [orientedPluckerSix_apply, orientedPluckerSix_apply] at hs
  have hsymm : powersetCardFourTwoEquiv.symm (powersetCardFourTwoEquiv s) = s :=
    powersetCardFourTwoEquiv.symm_apply_apply s
  exact hsymm ▸ hs

/-- `orientedPluckerSix` is a closed topological embedding into `EuclideanSpace ℝ (Fin 6)`. -/
theorem isClosedEmbedding_orientedPluckerSix : Topology.IsClosedEmbedding orientedPluckerSix :=
  continuous_orientedPluckerSix.isClosedEmbedding orientedPluckerSix_injective

/-- **The unit Plücker–Klein quadric sphere** in `EuclideanSpace ℝ (Fin 6)`, cut out on the unit
`5`-sphere by the homogeneous Plücker relation `p 0 * p 5 - p 1 * p 4 + p 2 * p 3 = 0`. -/
@[expose] def pluckerQuadricSphere : Set (EuclideanSpace ℝ (Fin 6)) :=
  {p | ‖p‖ = 1 ∧ p 0 * p 5 - p 1 * p 4 + p 2 * p 3 = 0}

/-- Definitional unfolding of `pluckerQuadricSphere`. -/
theorem pluckerQuadricSphere_def :
    pluckerQuadricSphere =
      {p : EuclideanSpace ℝ (Fin 6) | ‖p‖ = 1 ∧ p 0 * p 5 - p 1 * p 4 + p 2 * p 3 = 0} :=
  rfl

@[simp, grind =]
theorem mem_pluckerQuadricSphere_iff {p : EuclideanSpace ℝ (Fin 6)} :
    p ∈ pluckerQuadricSphere ↔ ‖p‖ = 1 ∧ p 0 * p 5 - p 1 * p 4 + p 2 * p 3 = 0 :=
  Iff.rfl

private lemma plucker_pair_eq_bivectorCoord (x : Fin 2 → Fin 4 → ℝ) {i j : Fin 4}
    (hij : i < j := by decide)
    {h : ({i, j} : Finset (Fin 4)) ∈ Set.powersetCard (Fin 4) 2} :
    TauCeti.plucker x ⟨{i, j}, h⟩ =
      (Pi.basisFun ℝ (Fin 4)).bivectorCoord i j hij (_root_.exteriorPower.ιMulti ℝ 2 x) := by
  rw [TauCeti.plucker_eq_repr_ιMulti, Module.Basis.bivectorCoord_def, Module.Basis.coord_apply]

/-- **Exact image of `orientedPluckerSix`**: the image of `finiteOrientedGrassmannian 2 4` under
`orientedPluckerSix` equals `pluckerQuadricSphere`. -/
theorem range_orientedPluckerSix : Set.range orientedPluckerSix = pluckerQuadricSphere := by
  ext p
  simp only [Set.mem_range, mem_pluckerQuadricSphere_iff]
  let b := Pi.basisFun ℝ (Fin 4)
  constructor
  · rintro ⟨V, rfl⟩
    obtain ⟨f, rfl⟩ := surjective_orientedFrameSpan_toFullRankFrame V
    dsimp only
    refine ⟨norm_orientedPluckerSix _, ?_⟩
    let x : Fin 2 → Fin 4 → ℝ := f.1
    have hxpair : ![x 0, x 1] = x := by ext i; fin_cases i <;> rfl
    have hq := b.pluckerQuadraticForm_ιMulti (x 0) (x 1)
    rw [b.pluckerQuadraticForm_apply, hxpair] at hq
    simp only [orientedPluckerSix_orientedFrameSpan_toFullRankFrame,
      powersetCardFourTwoEquiv_symm_zero, powersetCardFourTwoEquiv_symm_one,
      powersetCardFourTwoEquiv_symm_two, powersetCardFourTwoEquiv_symm_three,
      powersetCardFourTwoEquiv_symm_four, powersetCardFourTwoEquiv_symm_five]
    change TauCeti.plucker x _ * TauCeti.plucker x _ -
      TauCeti.plucker x _ * TauCeti.plucker x _ +
      TauCeti.plucker x _ * TauCeti.plucker x _ = 0
    rw [plucker_pair_eq_bivectorCoord, plucker_pair_eq_bivectorCoord,
      plucker_pair_eq_bivectorCoord, plucker_pair_eq_bivectorCoord,
      plucker_pair_eq_bivectorCoord, plucker_pair_eq_bivectorCoord]
    exact hq
  · rintro ⟨hnorm, hquad⟩
    let ω : ⋀[ℝ]^2 (Fin 4 → ℝ) :=
      p 0 • b.bivector 0 1 + p 1 • b.bivector 0 2 + p 2 • b.bivector 0 3 +
        p 3 • b.bivector 1 2 + p 4 • b.bivector 1 3 + p 5 • b.bivector 2 3
    have hω0 : b.bivectorCoord 0 1 (by decide) ω = p 0 := by simp [ω]
    have hω1 : b.bivectorCoord 0 2 (by decide) ω = p 1 := by simp [ω]
    have hω2 : b.bivectorCoord 0 3 (by decide) ω = p 2 := by simp [ω]
    have hω3 : b.bivectorCoord 1 2 (by decide) ω = p 3 := by simp [ω]
    have hω4 : b.bivectorCoord 1 3 (by decide) ω = p 4 := by simp [ω]
    have hω5 : b.bivectorCoord 2 3 (by decide) ω = p 5 := by simp [ω]
    have hQω : b.pluckerQuadraticForm ω = 0 := by
      rw [b.pluckerQuadraticForm_apply, hω0, hω1, hω2, hω3, hω4, hω5]; exact hquad
    obtain ⟨u, y, huy⟩ := (b.exists_ιMulti_eq_iff_pluckerQuadraticForm_eq_zero ω).mpr hQω
    have hpl_uy : ∀ k : Fin 6, TauCeti.plucker ![u, y] (powersetCardFourTwoEquiv.symm k) = p k := by
      intro k
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · rw [powersetCardFourTwoEquiv_symm_zero, plucker_pair_eq_bivectorCoord, huy]; exact hω0
      · rw [powersetCardFourTwoEquiv_symm_one, plucker_pair_eq_bivectorCoord, huy]; exact hω1
      · rw [powersetCardFourTwoEquiv_symm_two, plucker_pair_eq_bivectorCoord, huy]; exact hω2
      · rw [powersetCardFourTwoEquiv_symm_three, plucker_pair_eq_bivectorCoord, huy]; exact hω3
      · rw [powersetCardFourTwoEquiv_symm_four, plucker_pair_eq_bivectorCoord, huy]; exact hω4
      · rw [powersetCardFourTwoEquiv_symm_five, plucker_pair_eq_bivectorCoord, huy]; exact hω5
    have hpl_ne : TauCeti.plucker ![u, y] ≠ 0 := fun hzero ↦ by
      have hp0 : p = 0 := by ext k; simpa [hzero] using (hpl_uy k).symm
      rw [hp0, norm_zero] at hnorm; exact zero_ne_one hnorm
    have hli : LinearIndependent ℝ ![u, y] := (TauCeti.plucker_ne_zero_iff ![u, y]).mp hpl_ne
    let uE : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 u
    let yE : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 y
    have hliE : LinearIndependent ℝ ![uE, yE] := by
      convert hli.map' (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toLinearMap
        (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.ker using 1
      ext i; fin_cases i <;> rfl
    have huE_pos : 0 < ‖uE‖ := norm_pos_iff.mpr (hliE.ne_zero 0)
    let q₀E : EuclideanSpace ℝ (Fin 4) := ‖uE‖⁻¹ • uE
    have hq₀_norm : ‖q₀E‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr huE_pos),
        inv_mul_cancel₀ huE_pos.ne']
    have hq₀_inner : ⟪q₀E, q₀E⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hq₀_norm, one_pow]
    let zE : EuclideanSpace ℝ (Fin 4) := yE - ⟪q₀E, yE⟫ • q₀E
    have hzE_ne : zE ≠ 0 := fun hz0 ↦ by
      have hsub : yE = ⟪q₀E, yE⟫ • q₀E := sub_eq_zero.mp hz0
      have hy_eq : (-(⟪q₀E, yE⟫ * ‖uE‖⁻¹)) • uE + (1 : ℝ) • yE = 0 := by
        nth_rw 2 [hsub]
        simp [q₀E, smul_smul]
      exact one_ne_zero <| Fintype.linearIndependent_iff.mp hliE ![-(⟪q₀E, yE⟫ * ‖uE‖⁻¹), 1]
        (by simpa [Fin.sum_univ_two] using hy_eq) 1
    have hzE_pos : 0 < ‖zE‖ := norm_pos_iff.mpr hzE_ne
    let q₁E : EuclideanSpace ℝ (Fin 4) := ‖zE‖⁻¹ • zE
    have hq₁_norm : ‖q₁E‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hzE_pos),
        inv_mul_cancel₀ hzE_pos.ne']
    have hq₁_inner : ⟪q₁E, q₁E⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hq₁_norm, one_pow]
    have hq₀₁_orth : ⟪q₀E, q₁E⟫ = 0 := by
      dsimp only [q₁E, zE]
      rw [inner_smul_right, inner_sub_right, inner_smul_right, hq₀_inner]; ring
    let f : finiteOrthonormalFrame ℝ (2 : ℕ+) 4 :=
      ⟨![WithLp.ofLp q₀E, WithLp.ofLp q₁E], orthonormal_iff_ite.mpr fun i j ↦ by
        fin_cases i <;> fin_cases j
        · simpa using hq₀_inner
        · simpa using hq₀₁_orth
        · simpa [real_inner_comm] using hq₀₁_orth
        · simpa using hq₁_inner⟩
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of ![![‖uE‖⁻¹, 0], ![-(‖zE‖⁻¹ * ⟪q₀E, yE⟫ * ‖uE‖⁻¹), ‖zE‖⁻¹]]
    let g : Fin 2 → Fin 4 → ℝ := f.1
    have hf_row : g = fun i ↦ ∑ k : Fin 2, M i k • ![u, y] k := by
      ext i j; fin_cases i <;>
        simp [g, f, M, q₀E, q₁E, zE, uE, yE, Fin.sum_univ_two, sub_eq_add_neg]; ring
    have hM_pos : 0 < M.det := by
      rw [Matrix.det_fin_two]; simpa [M] using mul_pos (inv_pos.mpr huE_pos) (inv_pos.mpr hzE_pos)
    have hsix_smul : orientedPluckerSix (orientedFrameSpan f.toFullRankFrame) = M.det • p := by
      ext k
      rw [orientedPluckerSix_orientedFrameSpan_toFullRankFrame, PiLp.smul_apply, smul_eq_mul]
      change TauCeti.plucker g (powersetCardFourTwoEquiv.symm k) = M.det * p k
      rw [hf_row, TauCeti.plucker_sum_smul, hpl_uy]
    have hM_det_one : M.det = 1 := by
      have hn := congrArg norm hsix_smul
      rw [norm_orientedPluckerSix, norm_smul, Real.norm_eq_abs, abs_of_pos hM_pos, hnorm,
        mul_one] at hn
      exact hn.symm
    exact ⟨orientedFrameSpan f.toFullRankFrame, by rw [hsix_smul, hM_det_one, one_smul]⟩

/-- `pluckerQuadricSphere` is compact in `EuclideanSpace ℝ (Fin 6)`. -/
theorem isCompact_pluckerQuadricSphere : IsCompact pluckerQuadricSphere := by
  rw [← range_orientedPluckerSix]; exact isCompact_range continuous_orientedPluckerSix

/-- `pluckerQuadricSphere` is closed in `EuclideanSpace ℝ (Fin 6)`. -/
theorem isClosed_pluckerQuadricSphere : IsClosed pluckerQuadricSphere :=
  isCompact_pluckerQuadricSphere.isClosed

/-- `pluckerQuadricSphere` is a compact topological space. -/
instance instCompactSpacePluckerQuadricSphere : CompactSpace pluckerQuadricSphere :=
  isCompact_iff_compactSpace.mp isCompact_pluckerQuadricSphere

/-- **Homeomorphism `finiteOrientedGrassmannian 2 4 ≃ₜ pluckerQuadricSphere`** obtained by
restricting the closed embedding `orientedPluckerSix` to its exact range `pluckerQuadricSphere`. -/
def pluckerQuadricHomeomorph : finiteOrientedGrassmannian 2 4 ≃ₜ pluckerQuadricSphere :=
  isClosedEmbedding_orientedPluckerSix.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr range_orientedPluckerSix)

/-- Definitional unfolding of `pluckerQuadricHomeomorph`. -/
theorem pluckerQuadricHomeomorph_def :
    pluckerQuadricHomeomorph =
      isClosedEmbedding_orientedPluckerSix.isEmbedding.toHomeomorph.trans
        (Homeomorph.setCongr range_orientedPluckerSix) := by
  rfl

@[simp, grind =]
theorem coe_pluckerQuadricHomeomorph_apply (V : finiteOrientedGrassmannian 2 4) :
    (pluckerQuadricHomeomorph V : EuclideanSpace ℝ (Fin 6)) = orientedPluckerSix V := by
  rfl

@[simp, grind =]
theorem orientedPluckerSix_pluckerQuadricHomeomorph_symm (p : pluckerQuadricSphere) :
    orientedPluckerSix (pluckerQuadricHomeomorph.symm p) = p.1 :=
  congrArg Subtype.val (pluckerQuadricHomeomorph.apply_symm_apply p)

private lemma norm_fin_six_sq (p : EuclideanSpace ℝ (Fin 6)) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 + p 4 ^ 2 + p 5 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_six]; simp only [Real.norm_eq_abs, sq_abs]

private lemma norm_fin_three_sq (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]; simp only [Real.norm_eq_abs, sq_abs]

private lemma sphere_three_sq (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    v.1 0 ^ 2 + v.1 1 ^ 2 + v.1 2 ^ 2 = 1 := by
  rw [← norm_fin_three_sq, mem_sphere_zero_iff_norm.1 v.2, one_pow]

private lemma mem_sphere_three_of_sq {a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    (WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3)) ∈ Metric.sphere 0 1 := by
  rw [mem_sphere_zero_iff_norm]
  set v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, b, c]
  have hv : ‖v‖ ^ 2 = 1 := by rw [norm_fin_three_sq]; simpa [v] using h
  nlinarith [norm_nonneg v]

private lemma mem_sphere_pluckerSplitFst (p : pluckerQuadricSphere) :
    (WithLp.toLp 2 ![p.1 0 + p.1 5, p.1 1 - p.1 4, p.1 2 + p.1 3] :
      EuclideanSpace ℝ (Fin 3)) ∈ Metric.sphere 0 1 := by
  obtain ⟨hp_norm, hp_quad⟩ := p.2
  have hp_sq : p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 + p.1 3 ^ 2 + p.1 4 ^ 2 + p.1 5 ^ 2 = 1 := by
    rw [← norm_fin_six_sq, hp_norm, one_pow]
  exact mem_sphere_three_of_sq (by nlinarith)

private lemma mem_sphere_pluckerSplitSnd (p : pluckerQuadricSphere) :
    (WithLp.toLp 2 ![p.1 0 - p.1 5, p.1 1 + p.1 4, p.1 2 - p.1 3] :
      EuclideanSpace ℝ (Fin 3)) ∈ Metric.sphere 0 1 := by
  obtain ⟨hp_norm, hp_quad⟩ := p.2
  have hp_sq : p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 + p.1 3 ^ 2 + p.1 4 ^ 2 + p.1 5 ^ 2 = 1 := by
    rw [← norm_fin_six_sq, hp_norm, one_pow]
  exact mem_sphere_three_of_sq (by nlinarith)

private lemma mem_pluckerQuadricSphere_of_sphereProd
    (vw : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (WithLp.toLp 2 ![(vw.1.1 0 + vw.2.1 0) / 2, (vw.1.1 1 + vw.2.1 1) / 2,
      (vw.1.1 2 + vw.2.1 2) / 2, (vw.1.1 2 - vw.2.1 2) / 2,
      (vw.2.1 1 - vw.1.1 1) / 2, (vw.1.1 0 - vw.2.1 0) / 2] :
      EuclideanSpace ℝ (Fin 6)) ∈ pluckerQuadricSphere := by
  have hv_sq := sphere_three_sq vw.1
  have hw_sq := sphere_three_sq vw.2
  set q : EuclideanSpace ℝ (Fin 6) :=
    WithLp.toLp 2 ![(vw.1.1 0 + vw.2.1 0) / 2, (vw.1.1 1 + vw.2.1 1) / 2,
      (vw.1.1 2 + vw.2.1 2) / 2, (vw.1.1 2 - vw.2.1 2) / 2,
      (vw.2.1 1 - vw.1.1 1) / 2, (vw.1.1 0 - vw.2.1 0) / 2]
  have hq_sq : ‖q‖ ^ 2 = 1 := by
    rw [norm_fin_six_sq]
    simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; nlinarith
  refine ⟨by nlinarith [norm_nonneg q], ?_⟩
  simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; nlinarith

/-- **Explicit orthogonal splitting homeomorphism `pluckerQuadricSphere ≃ₜ S² × S²`** sending
`p` to `((p₀ + p₅, p₁ - p₄, p₂ + p₃), (p₀ - p₅, p₁ + p₄, p₂ - p₃))`. -/
def pluckerQuadricSphereHomeomorphProd :
    pluckerQuadricSphere ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 where
  toFun p :=
    (⟨WithLp.toLp 2 ![p.1 0 + p.1 5, p.1 1 - p.1 4, p.1 2 + p.1 3],
        mem_sphere_pluckerSplitFst p⟩,
     ⟨WithLp.toLp 2 ![p.1 0 - p.1 5, p.1 1 + p.1 4, p.1 2 - p.1 3],
        mem_sphere_pluckerSplitSnd p⟩)
  invFun vw :=
    ⟨WithLp.toLp 2 ![(vw.1.1 0 + vw.2.1 0) / 2, (vw.1.1 1 + vw.2.1 1) / 2,
      (vw.1.1 2 + vw.2.1 2) / 2, (vw.1.1 2 - vw.2.1 2) / 2,
      (vw.2.1 1 - vw.1.1 1) / 2, (vw.1.1 0 - vw.2.1 0) / 2],
      mem_pluckerQuadricSphere_of_sphereProd vw⟩
  left_inv p := by
    ext i; fin_cases i <;>
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]; ring
  right_inv vw := by
    apply Prod.ext <;> ext i <;> fin_cases i <;>
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]; ring
  continuous_toFun := by
    refine Continuous.prodMk ?_ ?_
    · refine Continuous.subtype_mk
        ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)) mem_sphere_pluckerSplitFst
      fin_cases i <;> · dsimp; fun_prop
    · refine Continuous.subtype_mk
        ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)) mem_sphere_pluckerSplitSnd
      fin_cases i <;> · dsimp; fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_))
      mem_pluckerQuadricSphere_of_sphereProd
    fin_cases i <;> · dsimp; fun_prop

@[simp, grind =]
theorem coe_fst_pluckerQuadricSphereHomeomorphProd_apply (p : pluckerQuadricSphere) :
    ((pluckerQuadricSphereHomeomorphProd p).1 : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 ![p.1 0 + p.1 5, p.1 1 - p.1 4, p.1 2 + p.1 3] := by
  rfl

@[simp, grind =]
theorem coe_snd_pluckerQuadricSphereHomeomorphProd_apply (p : pluckerQuadricSphere) :
    ((pluckerQuadricSphereHomeomorphProd p).2 : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 ![p.1 0 - p.1 5, p.1 1 + p.1 4, p.1 2 - p.1 3] := by
  rfl

@[simp, grind =]
theorem coe_pluckerQuadricSphereHomeomorphProd_symm_apply
    (vw : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (pluckerQuadricSphereHomeomorphProd.symm vw : EuclideanSpace ℝ (Fin 6)) =
      WithLp.toLp 2 ![(vw.1.1 0 + vw.2.1 0) / 2, (vw.1.1 1 + vw.2.1 1) / 2,
        (vw.1.1 2 + vw.2.1 2) / 2, (vw.1.1 2 - vw.2.1 2) / 2,
        (vw.2.1 1 - vw.1.1 1) / 2, (vw.1.1 0 - vw.2.1 0) / 2] := by
  rfl

/-- **Homeomorphism `finiteOrientedGrassmannian 2 4 ≃ₜ S² × S²`** obtained by composing
`pluckerQuadricHomeomorph` with `pluckerQuadricSphereHomeomorphProd`. -/
def sphereProdHomeomorph :
    finiteOrientedGrassmannian 2 4 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  pluckerQuadricHomeomorph.trans pluckerQuadricSphereHomeomorphProd

/-- Definitional unfolding of `sphereProdHomeomorph`. -/
theorem sphereProdHomeomorph_def :
    sphereProdHomeomorph = pluckerQuadricHomeomorph.trans pluckerQuadricSphereHomeomorphProd := by
  rfl

@[simp, grind =]
theorem sphereProdHomeomorph_apply (V : finiteOrientedGrassmannian 2 4) :
    sphereProdHomeomorph V = pluckerQuadricSphereHomeomorphProd (pluckerQuadricHomeomorph V) := by
  rfl

@[simp, grind =]
theorem sphereProdHomeomorph_symm_apply
    (vw : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphereProdHomeomorph.symm vw =
      pluckerQuadricHomeomorph.symm (pluckerQuadricSphereHomeomorphProd.symm vw) := by
  rfl

end PluckerQuadricFourTwo

/-! ### 3. Contractibility and Euler characteristic `1` of totally nonnegative and totally positive
Plücker quadrics -/

section TotallyNonnegPluckerQuadric

/-- **Totally nonnegative Plücker quadric**: points of `pluckerQuadricSphere` with all six
coordinates nonnegative. -/
@[expose] def totallyNonnegPluckerQuadric : Set (EuclideanSpace ℝ (Fin 6)) :=
  {p | p ∈ pluckerQuadricSphere ∧ ∀ i, 0 ≤ p i}

/-- Definitional unfolding of `totallyNonnegPluckerQuadric`. -/
theorem totallyNonnegPluckerQuadric_def :
    totallyNonnegPluckerQuadric = {p | p ∈ pluckerQuadricSphere ∧ ∀ i, 0 ≤ p i} := rfl

@[simp, grind =]
theorem mem_totallyNonnegPluckerQuadric_iff {p : EuclideanSpace ℝ (Fin 6)} :
    p ∈ totallyNonnegPluckerQuadric ↔ p ∈ pluckerQuadricSphere ∧ ∀ i, 0 ≤ p i := Iff.rfl

/-- **Totally positive Plücker quadric**: points of `pluckerQuadricSphere` with all six coordinates
strictly positive. -/
@[expose] def totallyPosPluckerQuadric : Set (EuclideanSpace ℝ (Fin 6)) :=
  {p | p ∈ pluckerQuadricSphere ∧ ∀ i, 0 < p i}

/-- Definitional unfolding of `totallyPosPluckerQuadric`. -/
theorem totallyPosPluckerQuadric_def :
    totallyPosPluckerQuadric = {p | p ∈ pluckerQuadricSphere ∧ ∀ i, 0 < p i} := rfl

@[simp, grind =]
theorem mem_totallyPosPluckerQuadric_iff {p : EuclideanSpace ℝ (Fin 6)} :
    p ∈ totallyPosPluckerQuadric ↔ p ∈ pluckerQuadricSphere ∧ ∀ i, 0 < p i := Iff.rfl

theorem totallyPosPluckerQuadric_subset_totallyNonnegPluckerQuadric :
    totallyPosPluckerQuadric ⊆ totallyNonnegPluckerQuadric :=
  fun _ ⟨hp, hpos⟩ ↦ ⟨hp, fun i ↦ (hpos i).le⟩

/-- **Totally nonnegative oriented Grassmannian** in rank `(2, 4)`: oriented `2`-planes in `ℝ^4`
all six of whose Plücker coordinates are nonnegative. -/
@[expose] def totallyNonnegOrientedGrassmannian : Set (finiteOrientedGrassmannian 2 4) :=
  {V | ∀ i, 0 ≤ orientedPluckerSix V i}

/-- Definitional unfolding of `totallyNonnegOrientedGrassmannian`. -/
theorem totallyNonnegOrientedGrassmannian_def :
    totallyNonnegOrientedGrassmannian = {V | ∀ i, 0 ≤ orientedPluckerSix V i} := rfl

@[simp, grind =]
theorem mem_totallyNonnegOrientedGrassmannian_iff {V : finiteOrientedGrassmannian 2 4} :
    V ∈ totallyNonnegOrientedGrassmannian ↔ ∀ i, 0 ≤ orientedPluckerSix V i := Iff.rfl

private lemma inv_totallyNonnegOrientedGrassmannian (p : totallyNonnegPluckerQuadric) :
    pluckerQuadricHomeomorph.symm ⟨p.1, p.2.1⟩ ∈ totallyNonnegOrientedGrassmannian := fun i ↦ by
  rw [orientedPluckerSix_pluckerQuadricHomeomorph_symm]; exact p.2.2 i

/-- Homeomorphism between `totallyNonnegOrientedGrassmannian` and `totallyNonnegPluckerQuadric`
induced by `pluckerQuadricHomeomorph`. -/
def totallyNonnegOrientedGrassmannianHomeomorph :
    totallyNonnegOrientedGrassmannian ≃ₜ totallyNonnegPluckerQuadric where
  toFun V := ⟨orientedPluckerSix V.1, (pluckerQuadricHomeomorph V.1).2, V.2⟩
  invFun p := ⟨pluckerQuadricHomeomorph.symm ⟨p.1, p.2.1⟩, inv_totallyNonnegOrientedGrassmannian p⟩
  left_inv V := Subtype.ext (pluckerQuadricHomeomorph.symm_apply_apply V.1)
  right_inv p := Subtype.ext (orientedPluckerSix_pluckerQuadricHomeomorph_symm ⟨p.1, p.2.1⟩)
  continuous_toFun := Continuous.subtype_mk
    (continuous_orientedPluckerSix.comp continuous_subtype_val)
    fun V ↦ ⟨(pluckerQuadricHomeomorph V.1).2, V.2⟩
  continuous_invFun := Continuous.subtype_mk
    (pluckerQuadricHomeomorph.symm.continuous.comp
      (Continuous.subtype_mk continuous_subtype_val fun p ↦ p.2.1))
    inv_totallyNonnegOrientedGrassmannian

@[simp, grind =]
theorem coe_totallyNonnegOrientedGrassmannianHomeomorph_apply
    (V : totallyNonnegOrientedGrassmannian) :
    (totallyNonnegOrientedGrassmannianHomeomorph V : EuclideanSpace ℝ (Fin 6)) =
      orientedPluckerSix V.1 := by
  rfl

@[simp, grind =]
theorem coe_totallyNonnegOrientedGrassmannianHomeomorph_symm_apply
    (p : totallyNonnegPluckerQuadric) :
    (totallyNonnegOrientedGrassmannianHomeomorph.symm p : finiteOrientedGrassmannian 2 4) =
      pluckerQuadricHomeomorph.symm ⟨p.1, p.2.1⟩ := by
  rfl

/-- `totallyNonnegPluckerQuadric` is closed in `EuclideanSpace ℝ (Fin 6)`. -/
theorem isClosed_totallyNonnegPluckerQuadric : IsClosed totallyNonnegPluckerQuadric := by
  change IsClosed (pluckerQuadricSphere ∩ {p | ∀ i, 0 ≤ p i})
  refine isClosed_pluckerQuadricSphere.inter ?_
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun i ↦
    isClosed_le continuous_const ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _))

/-- `totallyNonnegPluckerQuadric` is compact in `EuclideanSpace ℝ (Fin 6)`. -/
theorem isCompact_totallyNonnegPluckerQuadric : IsCompact totallyNonnegPluckerQuadric :=
  isCompact_pluckerQuadricSphere.of_isClosed_subset isClosed_totallyNonnegPluckerQuadric
    fun _ hp ↦ hp.1

/-- `totallyNonnegPluckerQuadric` is a compact topological space. -/
instance instCompactSpaceTotallyNonnegPluckerQuadric :
    CompactSpace totallyNonnegPluckerQuadric :=
  isCompact_iff_compactSpace.mp isCompact_totallyNonnegPluckerQuadric

/-- `totallyNonnegOrientedGrassmannian` is a compact topological space. -/
instance instCompactSpaceTotallyNonnegOrientedGrassmannian :
    CompactSpace totallyNonnegOrientedGrassmannian :=
  totallyNonnegOrientedGrassmannianHomeomorph.symm.compactSpace

/-- Image of `totallyNonnegPluckerQuadric` in `S² × S²` under
`pluckerQuadricSphereHomeomorphProd`. -/
@[expose] def totallyNonnegSphereProd :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  {vw | |vw.2.1 0| ≤ vw.1.1 0 ∧ |vw.2.1 2| ≤ vw.1.1 2 ∧ 0 ≤ vw.2.1 1}

/-- Definitional unfolding of `totallyNonnegSphereProd`. -/
theorem totallyNonnegSphereProd_def :
    totallyNonnegSphereProd =
      {vw : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        |vw.2.1 0| ≤ vw.1.1 0 ∧ |vw.2.1 2| ≤ vw.1.1 2 ∧ 0 ≤ vw.2.1 1} := rfl

@[simp, grind =]
theorem mem_totallyNonnegSphereProd_iff
    {vw : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} :
    vw ∈ totallyNonnegSphereProd ↔
      |vw.2.1 0| ≤ vw.1.1 0 ∧ |vw.2.1 2| ≤ vw.1.1 2 ∧ 0 ≤ vw.2.1 1 := Iff.rfl

/-- Image of `totallyPosPluckerQuadric` in `S² × S²` under `pluckerQuadricSphereHomeomorphProd`. -/
@[expose] def totallyPosSphereProd :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  {vw | |vw.2.1 0| < vw.1.1 0 ∧ |vw.2.1 2| < vw.1.1 2 ∧ |vw.1.1 1| < vw.2.1 1}

/-- Definitional unfolding of `totallyPosSphereProd`. -/
theorem totallyPosSphereProd_def :
    totallyPosSphereProd =
      {vw : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        |vw.2.1 0| < vw.1.1 0 ∧ |vw.2.1 2| < vw.1.1 2 ∧ |vw.1.1 1| < vw.2.1 1} := rfl

@[simp, grind =]
theorem mem_totallyPosSphereProd_iff
    {vw : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} :
    vw ∈ totallyPosSphereProd ↔
      |vw.2.1 0| < vw.1.1 0 ∧ |vw.2.1 2| < vw.1.1 2 ∧ |vw.1.1 1| < vw.2.1 1 := Iff.rfl

/-- On `S² × S²`, under `|w₀| ≤ v₀` and `|w₂| ≤ v₂`, the condition `0 ≤ w₁` is equivalent to
`|v₁| ≤ w₁`, because `w₁² = 1 - w₀² - w₂² ≥ 1 - v₀² - v₂² = v₁²`. -/
theorem mem_totallyNonnegSphereProd_iff_abs_le
    {vw : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} :
    vw ∈ totallyNonnegSphereProd ↔
      |vw.2.1 0| ≤ vw.1.1 0 ∧ |vw.2.1 2| ≤ vw.1.1 2 ∧ |vw.1.1 1| ≤ vw.2.1 1 := by
  rw [mem_totallyNonnegSphereProd_iff]
  refine and_congr_right fun h0 ↦ and_congr_right fun h2 ↦ ⟨fun hw1 ↦ ?_, (abs_nonneg _).trans⟩
  have hv_sq := sphere_three_sq vw.1; have hw_sq := sphere_three_sq vw.2
  have hsq0 : vw.2.1 0 ^ 2 ≤ vw.1.1 0 ^ 2 := by
    rw [← sq_abs (vw.2.1 0)]; nlinarith [abs_nonneg (vw.2.1 0)]
  have hsq2 : vw.2.1 2 ^ 2 ≤ vw.1.1 2 ^ 2 := by
    rw [← sq_abs (vw.2.1 2)]; nlinarith [abs_nonneg (vw.2.1 2)]
  have hsq1 : |vw.1.1 1| ^ 2 ≤ vw.2.1 1 ^ 2 := by rw [sq_abs]; nlinarith
  nlinarith [abs_nonneg (vw.1.1 1)]

private lemma mem_totallyPosSphereProd_of_lt_of_nonneg
    {vw : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (h0 : |vw.2.1 0| < vw.1.1 0) (h2 : |vw.2.1 2| < vw.1.1 2) (hw1 : 0 ≤ vw.2.1 1) :
    vw ∈ totallyPosSphereProd := by
  refine ⟨h0, h2, ?_⟩
  have hv_sq := sphere_three_sq vw.1; have hw_sq := sphere_three_sq vw.2
  have hsq0 : vw.2.1 0 ^ 2 < vw.1.1 0 ^ 2 := by
    rw [← sq_abs (vw.2.1 0)]; nlinarith [abs_nonneg (vw.2.1 0)]
  have hsq2 : vw.2.1 2 ^ 2 < vw.1.1 2 ^ 2 := by
    rw [← sq_abs (vw.2.1 2)]; nlinarith [abs_nonneg (vw.2.1 2)]
  have hsq1 : |vw.1.1 1| ^ 2 < vw.2.1 1 ^ 2 := by rw [sq_abs]; nlinarith
  nlinarith [abs_nonneg (vw.1.1 1)]

theorem pluckerQuadricSphereHomeomorphProd_mem_totallyNonnegSphereProd_iff
    (p : pluckerQuadricSphere) :
    pluckerQuadricSphereHomeomorphProd p ∈ totallyNonnegSphereProd ↔
      p.1 ∈ totallyNonnegPluckerQuadric := by
  rw [mem_totallyNonnegSphereProd_iff_abs_le, mem_totallyNonnegPluckerQuadric_iff,
    and_iff_right p.2]
  simp only [coe_fst_pluckerQuadricSphereHomeomorphProd_apply,
    coe_snd_pluckerQuadricSphereHomeomorphProd_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, abs_le]
  refine ⟨fun ⟨⟨h0a, h0b⟩, ⟨h2a, h2b⟩, ⟨h1a, h1b⟩⟩ i ↦ ?_, fun hp ↦ ?_⟩
  · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  · have h0 := hp 0; have h1 := hp 1; have h2 := hp 2
    have h3 := hp 3; have h4 := hp 4; have h5 := hp 5
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem pluckerQuadricSphereHomeomorphProd_mem_totallyPosSphereProd_iff
    (p : pluckerQuadricSphere) :
    pluckerQuadricSphereHomeomorphProd p ∈ totallyPosSphereProd ↔
      p.1 ∈ totallyPosPluckerQuadric := by
  rw [mem_totallyPosSphereProd_iff, mem_totallyPosPluckerQuadric_iff, and_iff_right p.2]
  simp only [coe_fst_pluckerQuadricSphereHomeomorphProd_apply,
    coe_snd_pluckerQuadricSphereHomeomorphProd_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, abs_lt]
  refine ⟨fun ⟨⟨h0a, h0b⟩, ⟨h2a, h2b⟩, ⟨h1a, h1b⟩⟩ i ↦ ?_, fun hp ↦ ?_⟩
  · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  · have h0 := hp 0; have h1 := hp 1; have h2 := hp 2
    have h3 := hp 3; have h4 := hp 4; have h5 := hp 5
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private def restrictQuadricSphereHomeomorph
    (S : Set (EuclideanSpace ℝ (Fin 6))) (hS : S ⊆ pluckerQuadricSphere)
    (T : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hST : ∀ p : pluckerQuadricSphere, pluckerQuadricSphereHomeomorphProd p ∈ T ↔ p.1 ∈ S) :
    S ≃ₜ T where
  toFun p := ⟨pluckerQuadricSphereHomeomorphProd ⟨p.1, hS p.2⟩, (hST ⟨p.1, hS p.2⟩).mpr p.2⟩
  invFun vw := ⟨(pluckerQuadricSphereHomeomorphProd.symm vw.1).1, (hST _).mp (by simp)⟩
  left_inv p := Subtype.ext <| by
    dsimp only
    exact congrArg Subtype.val (pluckerQuadricSphereHomeomorphProd.symm_apply_apply ⟨p.1, hS p.2⟩)
  right_inv vw := Subtype.ext (pluckerQuadricSphereHomeomorphProd.apply_symm_apply vw.1)
  continuous_toFun := Continuous.subtype_mk
    (pluckerQuadricSphereHomeomorphProd.continuous.comp
      (Continuous.subtype_mk continuous_subtype_val fun p ↦ hS p.2))
    fun p ↦ (hST ⟨p.1, hS p.2⟩).mpr p.2
  continuous_invFun := Continuous.subtype_mk
    (continuous_subtype_val.comp
      (pluckerQuadricSphereHomeomorphProd.symm.continuous.comp continuous_subtype_val))
    fun vw ↦ (hST _).mp (by simp)

/-- Restriction of `pluckerQuadricSphereHomeomorphProd` to a homeomorphism
`totallyNonnegPluckerQuadric ≃ₜ totallyNonnegSphereProd`. -/
def totallyNonnegSphereProdHomeomorph :
    totallyNonnegPluckerQuadric ≃ₜ totallyNonnegSphereProd :=
  restrictQuadricSphereHomeomorph totallyNonnegPluckerQuadric (fun _ hp ↦ hp.1)
    totallyNonnegSphereProd pluckerQuadricSphereHomeomorphProd_mem_totallyNonnegSphereProd_iff

@[simp, grind =]
theorem coe_totallyNonnegSphereProdHomeomorph_apply (p : totallyNonnegPluckerQuadric) :
    (totallyNonnegSphereProdHomeomorph p).1 = pluckerQuadricSphereHomeomorphProd ⟨p.1, p.2.1⟩ := by
  rfl

@[simp, grind =]
theorem coe_totallyNonnegSphereProdHomeomorph_symm_apply (vw : totallyNonnegSphereProd) :
    (totallyNonnegSphereProdHomeomorph.symm vw : EuclideanSpace ℝ (Fin 6)) =
      (pluckerQuadricSphereHomeomorphProd.symm vw.1).1 := by
  rfl

/-- Restriction of `pluckerQuadricSphereHomeomorphProd` to a homeomorphism
`totallyPosPluckerQuadric ≃ₜ totallyPosSphereProd`. -/
def totallyPosSphereProdHomeomorph :
    totallyPosPluckerQuadric ≃ₜ totallyPosSphereProd :=
  restrictQuadricSphereHomeomorph totallyPosPluckerQuadric (fun _ hp ↦ hp.1)
    totallyPosSphereProd pluckerQuadricSphereHomeomorphProd_mem_totallyPosSphereProd_iff

@[simp, grind =]
theorem coe_totallyPosSphereProdHomeomorph_apply (p : totallyPosPluckerQuadric) :
    (totallyPosSphereProdHomeomorph p).1 = pluckerQuadricSphereHomeomorphProd ⟨p.1, p.2.1⟩ := by
  rfl

@[simp, grind =]
theorem coe_totallyPosSphereProdHomeomorph_symm_apply (vw : totallyPosSphereProd) :
    (totallyPosSphereProdHomeomorph.symm vw : EuclideanSpace ℝ (Fin 6)) =
      (pluckerQuadricSphereHomeomorphProd.symm vw.1).1 := by
  rfl

private def baseSphereFst : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨WithLp.toLp 2 ![1 / Real.sqrt 2, 0, 1 / Real.sqrt 2], mem_sphere_three_of_sq <| by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num⟩

private def baseSphereSnd : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨WithLp.toLp 2 ![0, 1, 0], mem_sphere_three_of_sq (by norm_num)⟩

private lemma baseSpherePair_mem_totallyPosSphereProd :
    (baseSphereFst, baseSphereSnd) ∈ totallyPosSphereProd := by
  simp [totallyPosSphereProd, baseSphereFst, baseSphereSnd]

private lemma totallyPosSphereProd_subset_totallyNonnegSphereProd :
    totallyPosSphereProd ⊆ totallyNonnegSphereProd :=
  fun _ ⟨h0, h2, h1⟩ ↦ ⟨h0.le, h2.le, (abs_nonneg _).trans h1.le⟩

private lemma radicand_stage1_nonneg (s : I)
    (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    0 ≤ 1 - (1 - (s : ℝ)) ^ 2 * (w.1 0 ^ 2 + w.1 2 ^ 2) := by
  have hw_sq := sphere_three_sq w
  have hs0 : 0 ≤ 1 - (s : ℝ) := unitInterval.one_sub_nonneg s
  have hs1 : 1 - (s : ℝ) ≤ 1 := sub_le_self 1 s.2.1
  have hs_sq : (1 - (s : ℝ)) ^ 2 ≤ 1 := by nlinarith
  have hw02 : 0 ≤ w.1 0 ^ 2 + w.1 2 ^ 2 := by positivity
  have hw02_le : w.1 0 ^ 2 + w.1 2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (w.1 1)]
  nlinarith [mul_le_mul hs_sq hw02_le hw02 (by norm_num : (0 : ℝ) ≤ 1)]

private def stage1Coord (sw : I × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : Fin 3 → ℝ :=
  ![(1 - (sw.1 : ℝ)) * sw.2.1 0,
    Real.sqrt (1 - (1 - (sw.1 : ℝ)) ^ 2 * (sw.2.1 0 ^ 2 + sw.2.1 2 ^ 2)),
    (1 - (sw.1 : ℝ)) * sw.2.1 2]

private lemma continuous_stage1Coord : Continuous stage1Coord :=
  continuous_pi fun i ↦ by fin_cases i <;> · dsimp [stage1Coord]; fun_prop

private def stage1Vec (s : I) (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (stage1Coord (s, w))

private lemma mem_sphere_stage1Vec (s : I) (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    stage1Vec s w ∈ Metric.sphere 0 1 :=
  mem_sphere_three_of_sq <| by rw [Real.sq_sqrt (radicand_stage1_nonneg s w)]; ring

private def stage1SphereSnd (s : I) (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨stage1Vec s w, mem_sphere_stage1Vec s w⟩

private lemma continuous_stage1SphereSnd :
    Continuous fun sw : I × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      stage1SphereSnd sw.1 sw.2 :=
  Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp continuous_stage1Coord)
    fun sw ↦ mem_sphere_stage1Vec sw.1 sw.2

private lemma stage1SphereSnd_zero {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hw1 : 0 ≤ w.1 1) : stage1SphereSnd 0 w = w := by
  have hw_sq := sphere_three_sq w
  have h1 : 1 - (w.1 0 ^ 2 + w.1 2 ^ 2) = w.1 1 ^ 2 := by linarith
  ext i; fin_cases i
  · simp [stage1SphereSnd, stage1Vec, stage1Coord]
  · simp [stage1SphereSnd, stage1Vec, stage1Coord, h1, Real.sqrt_sq hw1]
  · simp [stage1SphereSnd, stage1Vec, stage1Coord]

private lemma stage1SphereSnd_one (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    stage1SphereSnd 1 w = baseSphereSnd := by
  ext i; fin_cases i <;> simp [stage1SphereSnd, stage1Vec, stage1Coord, baseSphereSnd]

private def stage2Chord (s : I) (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    EuclideanSpace ℝ (Fin 3) :=
  (1 - (s : ℝ)) • v.1 + (s : ℝ) • baseSphereFst.1

private lemma norm_stage2Chord_pos_of_nonneg (s : I)
    {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hv0 : 0 ≤ v.1 0) (hv2 : 0 ≤ v.1 2) :
    0 < ‖stage2Chord s v‖ := by
  have hv_norm : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.1 v.2
  have hb_norm : ‖baseSphereFst.1‖ = 1 := mem_sphere_zero_iff_norm.1 baseSphereFst.2
  have hinner : 0 ≤ ⟪v.1, baseSphereFst.1⟫ := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [baseSphereFst, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    have hsqrt : 0 ≤ 1 / Real.sqrt 2 := by positivity
    nlinarith
  have hsq : 1 / 2 ≤ ‖stage2Chord s v‖ ^ 2 := by
    rw [stage2Chord, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (unitInterval.one_sub_nonneg s), abs_of_nonneg s.2.1, hv_norm, hb_norm,
      mul_one, mul_one, inner_smul_left, inner_smul_right, conj_trivial]
    have hs_prod : 0 ≤ (1 - (s : ℝ)) * (s : ℝ) * ⟪v.1, baseSphereFst.1⟫ :=
      mul_nonneg (mul_nonneg (unitInterval.one_sub_nonneg s) s.2.1) hinner
    nlinarith [sq_nonneg ((s : ℝ) - 1 / 2)]
  have hne : ‖stage2Chord s v‖ ≠ 0 := fun h0 ↦ by rw [h0] at hsq; norm_num at hsq
  exact lt_of_le_of_ne (norm_nonneg _) hne.symm

private lemma norm_stage2Chord_le_one (s : I)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ‖stage2Chord s v‖ ≤ 1 := by
  have hv_norm : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.1 v.2
  have hb_norm : ‖baseSphereFst.1‖ = 1 := mem_sphere_zero_iff_norm.1 baseSphereFst.2
  calc
    ‖stage2Chord s v‖ ≤ ‖(1 - (s : ℝ)) • v.1‖ + ‖(s : ℝ) • baseSphereFst.1‖ := norm_add_le _ _
    _ = 1 := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (unitInterval.one_sub_nonneg s), abs_of_nonneg s.2.1, hv_norm, hb_norm]; ring

private def stage2SphereFst (s : I) {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hv0 : 0 ≤ v.1 0) (hv2 : 0 ≤ v.1 2) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨‖stage2Chord s v‖⁻¹ • stage2Chord s v, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_stage2Chord_pos_of_nonneg s hv0 hv2)),
      inv_mul_cancel₀ (norm_stage2Chord_pos_of_nonneg s hv0 hv2).ne']⟩

private lemma stage2SphereFst_zero {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hv0 : 0 ≤ v.1 0) (hv2 : 0 ≤ v.1 2) : stage2SphereFst 0 hv0 hv2 = v := by
  apply Subtype.ext
  have hc : stage2Chord 0 v = v.1 := by simp [stage2Chord]
  simp [stage2SphereFst, hc, mem_sphere_zero_iff_norm.1 v.2]

private lemma stage2SphereFst_one {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hv0 : 0 ≤ v.1 0) (hv2 : 0 ≤ v.1 2) : stage2SphereFst 1 hv0 hv2 = baseSphereFst := by
  apply Subtype.ext
  have hc : stage2Chord 1 v = baseSphereFst.1 := by simp [stage2Chord]
  simp [stage2SphereFst, hc, mem_sphere_zero_iff_norm.1 baseSphereFst.2]

private lemma stage1_mem_totallyNonnegSphereProd (s : I)
    {vw : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hvw : vw ∈ totallyNonnegSphereProd) :
    (vw.1, stage1SphereSnd s vw.2) ∈ totallyNonnegSphereProd := by
  obtain ⟨h0, h2, _⟩ := hvw
  have hs0 : 0 ≤ 1 - (s : ℝ) := unitInterval.one_sub_nonneg s
  have hs1 : 1 - (s : ℝ) ≤ 1 := sub_le_self 1 s.2.1
  refine ⟨?_, ?_, Real.sqrt_nonneg _⟩
  · simp only [stage1SphereSnd, stage1Vec, stage1Coord, Matrix.cons_val_zero, abs_mul,
      abs_of_nonneg hs0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs1).trans h0
  · simp only [stage1SphereSnd, stage1Vec, stage1Coord, Matrix.cons_val, abs_mul,
      abs_of_nonneg hs0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs1).trans h2

private lemma stage1_mem_totallyPosSphereProd (s : I)
    {vw : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hvw : vw ∈ totallyPosSphereProd) :
    (vw.1, stage1SphereSnd s vw.2) ∈ totallyPosSphereProd := by
  obtain ⟨h0, h2, _⟩ := hvw
  have hs0 : 0 ≤ 1 - (s : ℝ) := unitInterval.one_sub_nonneg s
  have hs1 : 1 - (s : ℝ) ≤ 1 := sub_le_self 1 s.2.1
  refine mem_totallyPosSphereProd_of_lt_of_nonneg ?_ ?_ (Real.sqrt_nonneg _)
  · simp only [stage1SphereSnd, stage1Vec, stage1Coord, Matrix.cons_val_zero, abs_mul,
      abs_of_nonneg hs0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs1).trans_lt h0
  · simp only [stage1SphereSnd, stage1Vec, stage1Coord, Matrix.cons_val, abs_mul,
      abs_of_nonneg hs0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs1).trans_lt h2

private lemma stage2_mem_totallyNonnegSphereProd (s : I)
    {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hv0 : 0 ≤ v.1 0) (hv2 : 0 ≤ v.1 2) :
    (stage2SphereFst s hv0 hv2, baseSphereSnd) ∈ totallyNonnegSphereProd := by
  have hinv_pos : 0 ≤ ‖stage2Chord s v‖⁻¹ :=
    inv_nonneg.mpr (norm_stage2Chord_pos_of_nonneg s hv0 hv2).le
  have hs0 : 0 ≤ 1 - (s : ℝ) := unitInterval.one_sub_nonneg s
  have hs_nonneg : 0 ≤ (s : ℝ) := s.2.1
  refine ⟨?_, ?_, by simp [baseSphereSnd]⟩
  · simp only [baseSphereSnd, stage2SphereFst, stage2Chord, baseSphereFst, Matrix.cons_val_zero,
      abs_zero, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; positivity
  · simp only [baseSphereSnd, stage2SphereFst, stage2Chord, baseSphereFst, Matrix.cons_val,
      abs_zero, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; positivity

private lemma stage2_mem_totallyPosSphereProd (s : I)
    {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hv0 : 0 < v.1 0) (hv2 : 0 < v.1 2) :
    (stage2SphereFst s hv0.le hv2.le, baseSphereSnd) ∈ totallyPosSphereProd := by
  have hinv_pos : 0 < ‖stage2Chord s v‖⁻¹ :=
    inv_pos.mpr (norm_stage2Chord_pos_of_nonneg s hv0.le hv2.le)
  have hsqrt_pos : 0 < 1 / Real.sqrt 2 := div_pos zero_lt_one (Real.sqrt_pos.mpr two_pos)
  have hs0 : 0 ≤ 1 - (s : ℝ) := unitInterval.one_sub_nonneg s
  have hs_nonneg : 0 ≤ (s : ℝ) := s.2.1
  have hcomb0 : 0 < (1 - (s : ℝ)) * v.1 0 + (s : ℝ) * (1 / Real.sqrt 2) := by
    rcases eq_or_lt_of_le hs_nonneg with hs_eq | hs_pos
    · rw [← hs_eq]; linarith
    · nlinarith
  have hcomb2 : 0 < (1 - (s : ℝ)) * v.1 2 + (s : ℝ) * (1 / Real.sqrt 2) := by
    rcases eq_or_lt_of_le hs_nonneg with hs_eq | hs_pos
    · rw [← hs_eq]; linarith
    · nlinarith
  refine mem_totallyPosSphereProd_of_lt_of_nonneg ?_ ?_ (by simp [baseSphereSnd])
  · simp only [baseSphereSnd, stage2SphereFst, stage2Chord, baseSphereFst, Matrix.cons_val_zero,
      abs_zero, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; exact mul_pos hinv_pos hcomb0
  · simp only [baseSphereSnd, stage2SphereFst, stage2Chord, baseSphereFst, Matrix.cons_val,
      abs_zero, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; exact mul_pos hinv_pos hcomb2

private lemma simultaneous_mem_totallyPosSphereProd {t : I} (ht : 0 < (t : ℝ))
    (vw : totallyNonnegSphereProd) :
    (stage2SphereFst t ((abs_nonneg _).trans vw.2.1) ((abs_nonneg _).trans vw.2.2.1),
      stage1SphereSnd t vw.1.2) ∈ totallyPosSphereProd := by
  obtain ⟨h0, h2, _⟩ := vw.2
  have hv0 : 0 ≤ vw.1.1.1 0 := (abs_nonneg _).trans h0
  have hv2 : 0 ≤ vw.1.1.1 2 := (abs_nonneg _).trans h2
  have hinv_ge_one : 1 ≤ ‖stage2Chord t vw.1.1‖⁻¹ :=
    (one_le_inv₀ (norm_stage2Chord_pos_of_nonneg t hv0 hv2)).mpr
      (norm_stage2Chord_le_one t vw.1.1)
  have ht0 : 0 ≤ 1 - (t : ℝ) := unitInterval.one_sub_nonneg t
  have hsqrt_pos : 0 < (t : ℝ) * (1 / Real.sqrt 2) :=
    mul_pos ht (div_pos zero_lt_one (Real.sqrt_pos.mpr two_pos))
  refine mem_totallyPosSphereProd_of_lt_of_nonneg ?_ ?_ (Real.sqrt_nonneg _)
  · simp only [stage1SphereSnd, stage1Vec, stage1Coord, stage2SphereFst, stage2Chord,
      baseSphereFst, Matrix.cons_val_zero, abs_mul, abs_of_nonneg ht0, PiLp.smul_apply,
      PiLp.add_apply, smul_eq_mul]
    have hnum_pos : 0 < (1 - (t : ℝ)) * vw.1.1.1 0 + (t : ℝ) * (1 / Real.sqrt 2) :=
      add_pos_of_nonneg_of_pos (mul_nonneg ht0 hv0) hsqrt_pos
    calc
      (1 - (t : ℝ)) * |vw.1.2.1 0| ≤ (1 - (t : ℝ)) * vw.1.1.1 0 :=
        mul_le_mul_of_nonneg_left h0 ht0
      _ < (1 - (t : ℝ)) * vw.1.1.1 0 + (t : ℝ) * (1 / Real.sqrt 2) :=
        lt_add_of_pos_right _ hsqrt_pos
      _ ≤ ‖stage2Chord t vw.1.1‖⁻¹ *
          ((1 - (t : ℝ)) * vw.1.1.1 0 + (t : ℝ) * (1 / Real.sqrt 2)) :=
        le_mul_of_one_le_left hnum_pos.le hinv_ge_one
  · simp only [stage1SphereSnd, stage1Vec, stage1Coord, stage2SphereFst, stage2Chord,
      baseSphereFst, Matrix.cons_val, abs_mul, abs_of_nonneg ht0, PiLp.smul_apply, PiLp.add_apply,
      smul_eq_mul]
    have hnum_pos : 0 < (1 - (t : ℝ)) * vw.1.1.1 2 + (t : ℝ) * (1 / Real.sqrt 2) :=
      add_pos_of_nonneg_of_pos (mul_nonneg ht0 hv2) hsqrt_pos
    calc
      (1 - (t : ℝ)) * |vw.1.2.1 2| ≤ (1 - (t : ℝ)) * vw.1.1.1 2 :=
        mul_le_mul_of_nonneg_left h2 ht0
      _ < (1 - (t : ℝ)) * vw.1.1.1 2 + (t : ℝ) * (1 / Real.sqrt 2) :=
        lt_add_of_pos_right _ hsqrt_pos
      _ ≤ ‖stage2Chord t vw.1.1‖⁻¹ *
          ((1 - (t : ℝ)) * vw.1.1.1 2 + (t : ℝ) * (1 / Real.sqrt 2)) :=
        le_mul_of_one_le_left hnum_pos.le hinv_ge_one

/-- **Closure identity**: the closure of `totallyPosPluckerQuadric` in `EuclideanSpace ℝ (Fin 6)`
equals `totallyNonnegPluckerQuadric`. -/
theorem closure_totallyPosPluckerQuadric_eq :
    closure totallyPosPluckerQuadric = totallyNonnegPluckerQuadric := by
  refine Subset.antisymm
    (closure_minimal totallyPosPluckerQuadric_subset_totallyNonnegPluckerQuadric
      isClosed_totallyNonnegPluckerQuadric)
    fun p hp ↦ ?_
  let vw : totallyNonnegSphereProd :=
    ⟨pluckerQuadricSphereHomeomorphProd ⟨p, hp.1⟩,
      (pluckerQuadricSphereHomeomorphProd_mem_totallyNonnegSphereProd_iff ⟨p, hp.1⟩).mpr hp⟩
  have hv0 : 0 ≤ vw.1.1.1 0 := (abs_nonneg _).trans vw.2.1
  have hv2 : 0 ≤ vw.1.1.1 2 := (abs_nonneg _).trans vw.2.2.1
  let γ : I → EuclideanSpace ℝ (Fin 6) := fun t ↦
    (pluckerQuadricSphereHomeomorphProd.symm
      (stage2SphereFst t hv0 hv2, stage1SphereSnd t vw.1.2)).1
  have hγ_cont : Continuous γ := by
    have hchord_cont : Continuous fun t : I ↦ stage2Chord t vw.1.1 := by
      unfold stage2Chord; fun_prop
    have hv_cont : Continuous fun t : I ↦ stage2SphereFst t hv0 hv2 :=
      Continuous.subtype_mk
        ((hchord_cont.norm.inv₀ fun t ↦ (norm_stage2Chord_pos_of_nonneg t hv0 hv2).ne').smul
          hchord_cont)
        fun t ↦ (stage2SphereFst t hv0 hv2).2
    have hw_cont : Continuous fun t : I ↦ stage1SphereSnd t vw.1.2 :=
      continuous_stage1SphereSnd.comp (continuous_id.prodMk continuous_const)
    exact continuous_subtype_val.comp
      (pluckerQuadricSphereHomeomorphProd.symm.continuous.comp (hv_cont.prodMk hw_cont))
  have hγ_zero : γ 0 = p := by
    dsimp only [γ]
    rw [stage2SphereFst_zero hv0 hv2, stage1SphereSnd_zero vw.2.2.2]
    exact congrArg Subtype.val
      (pluckerQuadricSphereHomeomorphProd.symm_apply_apply ⟨p, hp.1⟩)
  have hγ_pos : ∀ t : I, 0 < (t : ℝ) → γ t ∈ totallyPosPluckerQuadric := fun t ht ↦
    (pluckerQuadricSphereHomeomorphProd_mem_totallyPosSphereProd_iff _).mp
      (by simpa [pluckerQuadricSphereHomeomorphProd.apply_symm_apply] using
        simultaneous_mem_totallyPosSphereProd ht vw)
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hγ_cont.continuousAt ε hε
  let r : ℝ := min (1 / 2) (δ / 2)
  have hr_pos : 0 < r := lt_min (by norm_num) (half_pos hδ)
  let t₀ : I := ⟨r, hr_pos.le, (min_le_left _ _).trans (by norm_num)⟩
  refine ⟨γ t₀, hγ_pos t₀ hr_pos, ?_⟩
  rw [dist_comm, ← hγ_zero]
  apply hball
  rw [Subtype.dist_eq, Icc.coe_zero, dist_zero_right, Real.norm_eq_abs, abs_of_pos hr_pos]
  exact (min_le_right _ _).trans_lt (half_lt_self hδ)

private lemma contractibleSpace_of_twoStage
    {S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    (hsub : S ⊆ totallyNonnegSphereProd)
    (hbp : (baseSphereFst, baseSphereSnd) ∈ S)
    (hstage1 : ∀ (s : I) (x : S), (x.1.1, stage1SphereSnd s x.1.2) ∈ S)
    (hstage2 : ∀ (s : I) (x : S),
      (stage2SphereFst s ((abs_nonneg _).trans (hsub x.2).1)
        ((abs_nonneg _).trans (hsub x.2).2.1), baseSphereSnd) ∈ S) :
    ContractibleSpace S := by
  rw [contractible_iff_id_nullhomotopic]
  let bp : S := ⟨(baseSphereFst, baseSphereSnd), hbp⟩
  have hmid : ∀ x : S, (x.1.1, baseSphereSnd) ∈ S := fun x ↦ by
    have hm := hstage2 0 x; rwa [stage2SphereFst_zero] at hm
  let fMid : C(S, S) :=
    ⟨fun x ↦ ⟨(x.1.1, baseSphereSnd), hmid x⟩,
      Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prodMk continuous_const)
        hmid⟩
  have h1 : (ContinuousMap.id S).Homotopic fMid :=
    ⟨{ toFun := fun sx ↦ ⟨(sx.2.1.1, stage1SphereSnd sx.1 sx.2.1.2), hstage1 sx.1 sx.2⟩
       continuous_toFun := Continuous.subtype_mk
         ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
           (continuous_stage1SphereSnd.comp
             (continuous_fst.prodMk
               (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))))
         fun sx ↦ hstage1 sx.1 sx.2
       map_zero_left := fun x ↦ Subtype.ext (Prod.ext rfl (stage1SphereSnd_zero (hsub x.2).2.2))
       map_one_left := fun x ↦ Subtype.ext (Prod.ext rfl (stage1SphereSnd_one x.1.2)) }⟩
  have hchord : Continuous fun sx : I × S ↦ stage2Chord sx.1 sx.2.1.1 := by
    unfold stage2Chord
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))).add
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
  have hv_cont : Continuous fun sx : I × S ↦
      stage2SphereFst sx.1 ((abs_nonneg _).trans (hsub sx.2.2).1)
        ((abs_nonneg _).trans (hsub sx.2.2).2.1) :=
    Continuous.subtype_mk
      ((hchord.norm.inv₀ fun sx ↦
        (norm_stage2Chord_pos_of_nonneg sx.1
          ((abs_nonneg _).trans (hsub sx.2.2).1)
          ((abs_nonneg _).trans (hsub sx.2.2).2.1)).ne').smul hchord)
      fun sx ↦ (stage2SphereFst sx.1 ((abs_nonneg _).trans (hsub sx.2.2).1)
        ((abs_nonneg _).trans (hsub sx.2.2).2.1)).2
  have h2 : fMid.Homotopic (ContinuousMap.const S bp) :=
    ⟨{ toFun := fun sx ↦
         ⟨(stage2SphereFst sx.1 ((abs_nonneg _).trans (hsub sx.2.2).1)
             ((abs_nonneg _).trans (hsub sx.2.2).2.1), baseSphereSnd), hstage2 sx.1 sx.2⟩
       continuous_toFun := Continuous.subtype_mk (hv_cont.prodMk continuous_const)
         fun sx ↦ hstage2 sx.1 sx.2
       map_zero_left := fun x ↦ Subtype.ext <| Prod.ext
         (stage2SphereFst_zero ((abs_nonneg _).trans (hsub x.2).1)
           ((abs_nonneg _).trans (hsub x.2).2.1)) rfl
       map_one_left := fun x ↦ Subtype.ext <| Prod.ext
         (stage2SphereFst_one ((abs_nonneg _).trans (hsub x.2).1)
           ((abs_nonneg _).trans (hsub x.2).2.1)) rfl }⟩
  exact ⟨bp, h1.trans h2⟩

private instance instContractibleSpaceTotallyNonnegSphereProd :
    ContractibleSpace totallyNonnegSphereProd :=
  contractibleSpace_of_twoStage Subset.rfl
    (totallyPosSphereProd_subset_totallyNonnegSphereProd baseSpherePair_mem_totallyPosSphereProd)
    (fun s x ↦ stage1_mem_totallyNonnegSphereProd s x.2)
    (fun s x ↦ stage2_mem_totallyNonnegSphereProd s
      ((abs_nonneg _).trans x.2.1) ((abs_nonneg _).trans x.2.2.1))

private instance instContractibleSpaceTotallyPosSphereProd :
    ContractibleSpace totallyPosSphereProd :=
  contractibleSpace_of_twoStage totallyPosSphereProd_subset_totallyNonnegSphereProd
    baseSpherePair_mem_totallyPosSphereProd
    (fun s x ↦ stage1_mem_totallyPosSphereProd s x.2)
    (fun s x ↦ stage2_mem_totallyPosSphereProd s
      ((abs_nonneg _).trans_lt x.2.1) ((abs_nonneg _).trans_lt x.2.2.1))

/-- **Contractibility of `totallyNonnegPluckerQuadric`**. -/
instance instContractibleSpaceTotallyNonnegPluckerQuadric :
    ContractibleSpace totallyNonnegPluckerQuadric :=
  totallyNonnegSphereProdHomeomorph.contractibleSpace

/-- **Contractibility of `totallyNonnegOrientedGrassmannian`**. -/
instance instContractibleSpaceTotallyNonnegOrientedGrassmannian :
    ContractibleSpace totallyNonnegOrientedGrassmannian :=
  totallyNonnegOrientedGrassmannianHomeomorph.contractibleSpace

/-- **Contractibility of `totallyPosPluckerQuadric`**. -/
instance instContractibleSpaceTotallyPosPluckerQuadric :
    ContractibleSpace totallyPosPluckerQuadric :=
  totallyPosSphereProdHomeomorph.contractibleSpace

/-- **Euler characteristic of `totallyNonnegPluckerQuadric` equals `1`**. -/
@[simp, grind =]
theorem eulerChar_totallyNonnegPluckerQuadric :
    TauCeti.eulerChar totallyNonnegPluckerQuadric = 1 :=
  TauCeti.eulerChar_of_contractibleSpace

/-- **Euler characteristic of `totallyNonnegOrientedGrassmannian` equals `1`**. -/
@[simp, grind =]
theorem eulerChar_totallyNonnegOrientedGrassmannian :
    TauCeti.eulerChar totallyNonnegOrientedGrassmannian = 1 :=
  TauCeti.eulerChar_of_contractibleSpace

/-- **Euler characteristic of `totallyPosPluckerQuadric` equals `1`**. -/
@[simp, grind =]
theorem eulerChar_totallyPosPluckerQuadric :
    TauCeti.eulerChar totallyPosPluckerQuadric = 1 :=
  TauCeti.eulerChar_of_contractibleSpace

/-! ### 4. Domain-authentic positive, negative, and nontriviality witnesses -/

/-- Witness that `totallyPosPluckerQuadric` is nonempty. -/
theorem exists_mem_totallyPosPluckerQuadric :
    ∃ p : EuclideanSpace ℝ (Fin 6), p ∈ totallyPosPluckerQuadric := by
  let x : totallyPosPluckerQuadric :=
    totallyPosSphereProdHomeomorph.symm ⟨(baseSphereFst, baseSphereSnd),
      baseSpherePair_mem_totallyPosSphereProd⟩
  exact ⟨x.1, x.2⟩

/-- Witness of a point on `pluckerQuadricSphere` that does not belong to
`totallyNonnegPluckerQuadric`. -/
theorem exists_mem_pluckerQuadricSphere_notMem_totallyNonnegPluckerQuadric :
    ∃ p ∈ pluckerQuadricSphere, p ∉ totallyNonnegPluckerQuadric := by
  obtain ⟨p, hp_quad, hp_pos⟩ := exists_mem_totallyPosPluckerQuadric
  refine ⟨-p, ?_, ?_⟩
  · rw [mem_pluckerQuadricSphere_iff, norm_neg, hp_quad.1]
    refine ⟨rfl, ?_⟩
    simp only [PiLp.neg_apply]; linear_combination hp_quad.2
  · rw [mem_totallyNonnegPluckerQuadric_iff, not_and_or]
    right; push Not; exact ⟨0, by simpa using hp_pos 0⟩

/-- Witness of a point on the unit `5`-sphere in `EuclideanSpace ℝ (Fin 6)` that does not satisfy
the Plücker–Klein quadric relation. -/
theorem exists_sphere_notMem_pluckerQuadricSphere :
    ∃ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 6)) 1, p.1 ∉ pluckerQuadricSphere := by
  let q : EuclideanSpace ℝ (Fin 6) :=
    WithLp.toLp 2 ![1 / Real.sqrt 2, 0, 0, 0, 0, 1 / Real.sqrt 2]
  have hq_norm : ‖q‖ = 1 := by
    have hsq : ‖q‖ ^ 2 = 1 := by
      rw [norm_fin_six_sq]
      simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, div_pow, one_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    nlinarith [norm_nonneg q]
  refine ⟨⟨q, mem_sphere_zero_iff_norm.mpr hq_norm⟩, ?_⟩
  rw [mem_pluckerQuadricSphere_iff]
  rintro ⟨-, hrel⟩
  simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hrel
  have hmul : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

/-- `totallyPosPluckerQuadric` contains at least two distinct points. -/
instance instNontrivialTotallyPosPluckerQuadric : Nontrivial totallyPosPluckerQuadric := by
  let vAlt : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨WithLp.toLp 2 ![3 / 5, 0, 4 / 5], mem_sphere_three_of_sq (by norm_num)⟩
  have hvAlt_mem : (vAlt, baseSphereSnd) ∈ totallyPosSphereProd := by
    simp [totallyPosSphereProd, vAlt, baseSphereSnd]
  let x₀ : totallyPosSphereProd := ⟨(baseSphereFst, baseSphereSnd),
    baseSpherePair_mem_totallyPosSphereProd⟩
  let x₁ : totallyPosSphereProd := ⟨(vAlt, baseSphereSnd), hvAlt_mem⟩
  refine ⟨totallyPosSphereProdHomeomorph.symm x₀, totallyPosSphereProdHomeomorph.symm x₁,
    fun h ↦ ?_⟩
  have h0 : baseSphereFst.1 0 = vAlt.1 0 :=
    congrArg (fun x : totallyPosSphereProd ↦ x.1.1.1 0)
      (totallyPosSphereProdHomeomorph.symm.injective h)
  simp only [baseSphereFst, vAlt, Matrix.cons_val_zero] at h0
  have hsq := congrArg (· ^ 2) h0
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq; norm_num at hsq

/-- `totallyNonnegPluckerQuadric` contains at least two distinct points. -/
instance instNontrivialTotallyNonnegPluckerQuadric : Nontrivial totallyNonnegPluckerQuadric := by
  obtain ⟨x, y, hxy⟩ := instNontrivialTotallyPosPluckerQuadric
  refine ⟨⟨x.1, totallyPosPluckerQuadric_subset_totallyNonnegPluckerQuadric x.2⟩,
    ⟨y.1, totallyPosPluckerQuadric_subset_totallyNonnegPluckerQuadric y.2⟩, fun h ↦ hxy ?_⟩
  exact Subtype.ext (congrArg (Subtype.val : totallyNonnegPluckerQuadric → _) h)

/-- `totallyNonnegOrientedGrassmannian` contains at least two distinct oriented `2`-planes. -/
instance instNontrivialTotallyNonnegOrientedGrassmannian :
    Nontrivial totallyNonnegOrientedGrassmannian := by
  obtain ⟨x, y, hxy⟩ := instNontrivialTotallyNonnegPluckerQuadric
  exact ⟨totallyNonnegOrientedGrassmannianHomeomorph.symm x,
    totallyNonnegOrientedGrassmannianHomeomorph.symm y,
    fun h ↦ hxy (totallyNonnegOrientedGrassmannianHomeomorph.symm.injective h)⟩

/-- `pluckerQuadricSphere` contains at least two distinct points. -/
instance instNontrivialPluckerQuadricSphere : Nontrivial pluckerQuadricSphere := by
  obtain ⟨x, y, hxy⟩ := instNontrivialTotallyNonnegPluckerQuadric
  refine ⟨⟨x.1, x.2.1⟩, ⟨y.1, y.2.1⟩, fun h ↦ hxy ?_⟩
  exact Subtype.ext (congrArg (Subtype.val : pluckerQuadricSphere → _) h)

end TotallyNonnegPluckerQuadric

end finiteOrientedGrassmannian

end TauCeti

end
