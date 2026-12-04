module

public import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldBMY
public import PaperLib.LinearAlgebra.Projectivization.CrossRatio
public import PaperLib.LinearAlgebra.Projectivization.Frame
public import PaperLib.LinearAlgebra.Projectivization.SubspaceAvoidance
public import Mathlib.Combinatorics.Configuration
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
public import TauCeti.LinearAlgebra.Projectivization.BaseChange

import PaperLib.Geometry.HyperplaneArrangement.Melchior
import Mathlib.NumberTheory.Real.Irrational

/-!
# Projective Plane Geometry: Duality, Four-Point Frames, Cross-Ratios, and Sylvester–Gallai

Reusable projective-plane geometry on `ℙ K (Fin 3 → K)` over fields `K`, bridging
`Subspace`, `Frame`, `CrossRatio`, `OrbifoldBMY`, `Melchior`, and `Configuration.ofField`:
point–line duality equivalence and cross-product incidence, `PGL(n, K)` subspace action and
contragredient `dualLine` equivariance, four-point frame / `3`-general-position rigidity in
`PGL(3, K)`, field-embedding equivariance and real descent for `PGL(3, ℝ)` inside `PGL(3, ℂ)`,
collinear cross-ratios with non-rationality obstruction, real projective Sylvester–Gallai
ordinary-line bounds, and witnesses (under standard Lean axioms) over `ℚ`, `ℝ`, and `ZMod 2`.

## Main declarations

* `Projectivization.dualLineEquiv`, `Projectivization.dualLine_cross`,
  `Projectivization.cross_mem_dualLine_iff`, `Projectivization.existsUnique_mem_dualLine_inter`,
  `Projectivization.existsUnique_dualLine_of_ne`
* `Matrix.ProjGenLinGroup.inverseTranspose`, `Matrix.ProjGenLinGroup.map_injective`,
  `Projectivization.instMulActionProjGenLinGroupSubspace`,
  `Projectivization.mem_projGenLinGroup_smul_subspace_iff`,
  `Projectivization.finrank_submodule_pgl_smul`, `Projectivization.pgl_smul_dualLine`
* `Projectivization.inGeneralPosition_three_finFour_iff_not_collinear`,
  `Projectivization.isProjectiveFrame_finFour_iff_inGeneralPosition_three`,
  `Projectivization.existsUnique_pgl_smul_eq_of_inGeneralPosition_three`,
  `Projectivization.eq_one_of_smul_eq_of_inGeneralPosition_three`
* `Projectivization.mapPGL`, `Projectivization.mapPGL_injective`,
  `Projectivization.mapPGL_smul_mapProjPoint`,
  `Projectivization.existsUnique_pgl_of_ringHom_frame`,
  `Projectivization.existsUnique_pgl_real_of_pgl_complex_frame`
* `Projectivization.lineCrossRatio`, `Projectivization.lineCrossRatio_eq_crossRatio_of_linearEquiv`,
  `Projectivization.lineCrossRatio_pgl_smul`, `Projectivization.lineCrossRatio_mapProjPoint`,
  `Projectivization.lineCrossRatio_proj_finTwo`,
  `Projectivization.not_exists_pgl_smul_subset_range_mapProjPoint_of_notMem_range_lineCrossRatio`
* `Projectivization.three_le_projLineMultiplicityCount_two`,
  `Projectivization.exists_ordinaryLine_projPoints`,
  `Projectivization.exists_dualLine_ordinary_projPoints`
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization Matrix MatrixGroups OnePoint

/-! ### 1. Matrix `PGL` Inverse Transpose and Map Injectivity -/

namespace Matrix.ProjGenLinGroup

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- The contragredient involution `g ↦ (g⁻¹)ᵀ` descended to `PGL(n, R)`. -/
def inverseTranspose : PGL(n, R) ≃* PGL(n, R) :=
  QuotientGroup.congr (Subgroup.center (GL n R)) (Subgroup.center (GL n R))
    Matrix.GeneralLinearGroup.inverseTranspose
    (Subgroup.map_center_eq Matrix.GeneralLinearGroup.inverseTranspose)

@[simp, grind =]
theorem inverseTranspose_mk (g : GL n R) :
    inverseTranspose (mk g) = mk (Matrix.GeneralLinearGroup.inverseTranspose g) := rfl

@[simp, grind =]
theorem inverseTranspose_inverseTranspose (γ : PGL(n, R)) :
    inverseTranspose (inverseTranspose γ) = γ := by
  induction γ using induction_on with | mk g => simp

@[simp]
theorem inverseTranspose_symm :
    (inverseTranspose : PGL(n, R) ≃* PGL(n, R)).symm = inverseTranspose :=
  MulEquiv.ext fun γ ↦ by rw [MulEquiv.symm_apply_eq, inverseTranspose_inverseTranspose]

/-- `Matrix.ProjGenLinGroup.map σ : PGL(n, R) →* PGL(n, S)` is injective whenever `σ` is. -/
theorem map_injective {S : Type*} [CommRing S] {σ : R →+* S} (hσ : Function.Injective σ) :
    Function.Injective (Matrix.ProjGenLinGroup.map (n := n) σ) := by
  refine (injective_iff_map_eq_one _).mpr fun γ hγ ↦ ?_
  induction γ using induction_on with | mk g =>
  rw [map_mk, mk_eq_one, Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar] at hγ
  cases isEmpty_or_nonempty n with
  | inl _ => exact (mk_surjective.subsingleton).elim _ _
  | inr hne =>
    obtain ⟨i₀⟩ := hne; obtain ⟨c, hc⟩ := hγ
    have h00 : σ ((g : Matrix n n R) i₀ i₀) = c := by
      simpa [Matrix.GeneralLinearGroup.map_apply] using (congrFun (congrFun hc i₀) i₀).symm
    rw [mk_eq_one, Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
    refine ⟨(g : Matrix n n R) i₀ i₀, Matrix.ext fun i j ↦ hσ ?_⟩
    have hij : (if i = j then c else 0) = σ ((g : Matrix n n R) i j) := by
      simpa [Matrix.GeneralLinearGroup.map_apply, Matrix.GeneralLinearGroup.coe_scalar,
        Matrix.diagonal_apply] using congrFun (congrFun hc i) j
    by_cases heq : i = j
    · subst heq; simpa [h00] using hij
    · simpa [heq] using hij

end Matrix.ProjGenLinGroup

namespace Projectivization

/-! ### 2. Duality Equivalence and Cross-Product Incidence in `ℙ K (Fin 3 → K)` -/

section DualityAndCross

/-- Canonical duality equivalence between points of `ℙ K (Fin 3 → K)` and projective lines
`{L : Subspace K (Fin 3 → K) // Module.finrank K L.submodule = 2}`, sending `a ↦ dualLine a`. -/
noncomputable def dualLineEquiv (K : Type*) [Field K] :
    ℙ K (Fin 3 → K) ≃ {L : Subspace K (Fin 3 → K) // Module.finrank K L.submodule = 2} :=
  Equiv.ofBijective (fun a ↦ ⟨dualLine a, finrank_submodule_dualLine a⟩)
    ⟨fun _ _ h ↦ dualLine_injective (congrArg Subtype.val h),
     fun ⟨_, hL⟩ ↦ let ⟨a, ha⟩ := exists_dualLine_eq_of_finrank_two hL; ⟨a, Subtype.ext ha.symm⟩⟩

variable {K : Type*} [Field K]

/-- Definitional unfolding of `dualLineEquiv`. -/
theorem dualLineEquiv_def (a : ℙ K (Fin 3 → K)) :
    (dualLineEquiv K a : Subspace K (Fin 3 → K)) = dualLine a := rfl

@[simp]
theorem dualLineEquiv_apply (a : ℙ K (Fin 3 → K)) :
    (dualLineEquiv K a : Subspace K (Fin 3 → K)) = dualLine a := rfl

@[simp, grind =]
theorem dualLine_dualLineEquiv_symm
    (L : {L : Subspace K (Fin 3 → K) // Module.finrank K L.submodule = 2}) :
    dualLine ((dualLineEquiv K).symm L) = L.1 :=
  congrArg Subtype.val ((dualLineEquiv K).apply_symm_apply L)

@[simp, grind =]
theorem dualLineEquiv_symm_dualLine (a : ℙ K (Fin 3 → K)) :
    (dualLineEquiv K).symm ⟨dualLine a, finrank_submodule_dualLine a⟩ = a :=
  (dualLineEquiv K).symm_apply_apply a

@[grind =]
theorem dualLineEquiv_symm_mem_iff
    (L : {L : Subspace K (Fin 3 → K) // Module.finrank K L.submodule = 2})
    (p : ℙ K (Fin 3 → K)) :
    (dualLineEquiv K).symm L ∈ dualLine p ↔ p ∈ L.1 := by
  rw [mem_dualLine_iff, orthogonal_comm, ← mem_dualLine_iff, dualLine_dualLineEquiv_symm]

private lemma joinLine_eq_of_finrank_two_aux {p q : ℙ K (Fin 3 → K)} {L : Subspace K (Fin 3 → K)}
    (hpq : p ≠ q) (hL : Module.finrank K L.submodule = 2) (hp : p ∈ L) (hq : q ∈ L) :
    joinLine p q = L :=
  Subspace.submodule.injective <| Submodule.eq_of_le_of_finrank_eq
    (Subspace.submodule.monotone (joinLine_le_iff.mpr ⟨hp, hq⟩))
    ((finrank_submodule_joinLine_eq_two_iff.mpr hpq).trans hL.symm)

/-- For distinct `p ≠ q : ℙ K (Fin 3 → K)`, `dualLine (cross p q) = joinLine p q`. -/
theorem dualLine_cross [DecidableEq K] {p q : ℙ K (Fin 3 → K)} (hpq : p ≠ q) :
    dualLine (cross p q) = joinLine p q :=
  (joinLine_eq_of_finrank_two_aux hpq (finrank_submodule_dualLine (cross p q))
    (mem_dualLine_iff.mpr (orthogonal_cross_left hpq))
    (mem_dualLine_iff.mpr (orthogonal_cross_right hpq))).symm

/-- `Configuration.HasLines.mkLine` in `ℙ K (Fin 3 → K)` satisfies
`dualLine (mkLine hpq) = joinLine p q`. -/
theorem dualLine_mkLine [DecidableEq K] {p q : ℙ K (Fin 3 → K)} (hpq : p ≠ q) :
    dualLine (Configuration.HasLines.mkLine (L := ℙ K (Fin 3 → K)) hpq) = joinLine p q :=
  dualLine_cross hpq

/-- For distinct `a ≠ b : ℙ K (Fin 3 → K)`, `cross a b ∈ dualLine c ↔ c ∈ joinLine a b`. -/
theorem cross_mem_dualLine_iff [DecidableEq K] {a b c : ℙ K (Fin 3 → K)} (hab : a ≠ b) :
    cross a b ∈ dualLine c ↔ c ∈ joinLine a b := by
  rw [mem_dualLine_iff, orthogonal_comm, ← mem_dualLine_iff, dualLine_cross hab]

/-- A point `p` lies on both `dualLine a` and `dualLine b` (`a ≠ b`) iff `p = cross a b`. -/
theorem mem_dualLine_and_mem_dualLine_iff_eq_cross [DecidableEq K] {a b p : ℙ K (Fin 3 → K)}
    (hab : a ≠ b) : p ∈ dualLine a ∧ p ∈ dualLine b ↔ p = cross a b :=
  ⟨fun ⟨hpa, hpb⟩ ↦ (Configuration.ofField.eq_or_eq_of_orthogonal
      (mem_dualLine_iff.mp hpa) (cross_orthogonal_left hab)
      (mem_dualLine_iff.mp hpb) (cross_orthogonal_right hab)).resolve_right hab,
   fun h ↦ h ▸ ⟨mem_dualLine_iff.mpr (cross_orthogonal_left hab),
     mem_dualLine_iff.mpr (cross_orthogonal_right hab)⟩⟩

private lemma mem_dualLine_pair_iff_eq_cross [DecidableEq K] {a p q : ℙ K (Fin 3 → K)}
    (hpq : p ≠ q) : p ∈ dualLine a ∧ q ∈ dualLine a ↔ a = cross p q := by
  simpa only [mem_dualLine_iff, orthogonal_comm] using
    mem_dualLine_and_mem_dualLine_iff_eq_cross (a := p) (b := q) (p := a) hpq

/-- Any two distinct dual lines `dualLine a` and `dualLine b` intersect in a unique point. -/
theorem existsUnique_mem_dualLine_inter {a b : ℙ K (Fin 3 → K)} (hab : a ≠ b) :
    ∃! p : ℙ K (Fin 3 → K), p ∈ dualLine a ∧ p ∈ dualLine b := by
  classical
  exact ⟨cross a b, (mem_dualLine_and_mem_dualLine_iff_eq_cross hab).mpr rfl,
    fun _ hp ↦ (mem_dualLine_and_mem_dualLine_iff_eq_cross hab).mp hp⟩

/-- Any two distinct points `p ≠ q` in `ℙ K (Fin 3 → K)` lie on a unique dual line `dualLine a`. -/
theorem existsUnique_dualLine_of_ne {p q : ℙ K (Fin 3 → K)} (hpq : p ≠ q) :
    ∃! a : ℙ K (Fin 3 → K), p ∈ dualLine a ∧ q ∈ dualLine a := by
  classical
  exact ⟨cross p q, (mem_dualLine_pair_iff_eq_cross hpq).mpr rfl,
    fun _ ha ↦ (mem_dualLine_pair_iff_eq_cross hpq).mp ha⟩

/-- Any two distinct projective lines in `ℙ K (Fin 3 → K)` intersect in a unique point. -/
theorem existsUnique_mem_inter_of_finrank_two_ne {L₁ L₂ : Subspace K (Fin 3 → K)}
    (h₁ : Module.finrank K L₁.submodule = 2) (h₂ : Module.finrank K L₂.submodule = 2)
    (hne : L₁ ≠ L₂) : ∃! p : ℙ K (Fin 3 → K), p ∈ L₁ ∧ p ∈ L₂ := by
  obtain ⟨a, rfl⟩ := exists_dualLine_eq_of_finrank_two h₁
  obtain ⟨b, rfl⟩ := exists_dualLine_eq_of_finrank_two h₂
  exact existsUnique_mem_dualLine_inter fun h ↦ hne (congrArg dualLine h)

/-- Any two distinct points `p ≠ q` in `ℙ K (Fin 3 → K)` lie on a unique projective line. -/
theorem existsUnique_line_of_ne {p q : ℙ K (Fin 3 → K)} (hpq : p ≠ q) :
    ∃! L : Subspace K (Fin 3 → K), Module.finrank K L.submodule = 2 ∧ p ∈ L ∧ q ∈ L :=
  ⟨joinLine p q, ⟨finrank_submodule_joinLine_eq_two_iff.mpr hpq,
    mem_joinLine_left p q, mem_joinLine_right p q⟩,
   fun _ ⟨hL, hp, hq⟩ ↦ (joinLine_eq_of_finrank_two_aux hpq hL hp hq).symm⟩

end DualityAndCross

/-! ### 3. `PGL(n, K)` Action on `Subspace K (n → K)` and `dualLine` Equivariance -/

section PGLSubspaceAction

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]

/-- Left action of `PGL(n, K)` on projective subspaces `Subspace K (n → K)` via
`p ∈ g • L ↔ g⁻¹ • p ∈ L`. -/
instance instMulActionProjGenLinGroupSubspace :
    MulAction PGL(n, K) (Subspace K (n → K)) where
  smul g L :=
    { carrier := {p | g⁻¹ • p ∈ L}
      mem_add' v w hv hw hvw hvL hwL := by
        induction g using Matrix.ProjGenLinGroup.induction_on with | mk A =>
        rw [Set.mem_ofPred_eq, ← map_inv, PGL.mk_smul_mk] at hvL hwL ⊢
        have hadd := L.mem_add (A⁻¹ • v) (A⁻¹ • w) ((smul_ne_zero_iff_ne A⁻¹).mpr hv)
          ((smul_ne_zero_iff_ne A⁻¹).mpr hw)
          (by rw [← smul_add]; exact (smul_ne_zero_iff_ne A⁻¹).mpr hvw) hvL hwL
        convert hadd using 2; exact smul_add A⁻¹ v w }
  one_smul L := SetLike.ext fun p ↦ by change (1 : PGL(n, K))⁻¹ • p ∈ L ↔ p ∈ L; simp
  mul_smul g h L := SetLike.ext fun p ↦ by
    change (g * h)⁻¹ • p ∈ L ↔ g⁻¹ • p ∈ {q | h⁻¹ • q ∈ L}
    simp [mul_inv_rev, mul_smul]

@[simp, grind =]
theorem mem_projGenLinGroup_smul_subspace_iff {g : PGL(n, K)} {L : Subspace K (n → K)}
    {p : ℙ K (n → K)} : p ∈ g • L ↔ g⁻¹ • p ∈ L := Iff.rfl

@[grind =]
theorem smul_mem_projGenLinGroup_smul_subspace_iff {g : PGL(n, K)} {L : Subspace K (n → K)}
    {p : ℙ K (n → K)} : g • p ∈ g • L ↔ p ∈ L := by
  rw [mem_projGenLinGroup_smul_subspace_iff, inv_smul_smul]

/-- For `g : GL n K`, the underlying submodule of `Matrix.ProjGenLinGroup.mk g • L` is the linear
image of `L.submodule` under `g`. -/
theorem submodule_projGenLinGroup_mk_smul (g : GL n K) (L : Subspace K (n → K)) :
    (Matrix.ProjGenLinGroup.mk g • L).submodule =
      L.submodule.map (DistribMulAction.toLinearEquiv K (n → K) g).toLinearMap := by
  ext v; by_cases hv : v = 0
  · subst hv; simp
  · rw [Subspace.mem_submodule_iff _ hv, mem_projGenLinGroup_smul_subspace_iff, ← map_inv,
      PGL.mk_smul_mk, ← Subspace.mem_submodule_iff L ((smul_ne_zero_iff_ne g⁻¹).mpr hv)]
    refine ⟨fun h ↦ ⟨g⁻¹ • v, h, by simp⟩, fun ⟨w, hw, h⟩ ↦ ?_⟩
    change g⁻¹ • v ∈ L.submodule; simpa [← h, inv_smul_smul] using hw

/-- `PGL(n, K)` preserves the dimension of the underlying submodule of every projective subspace. -/
@[simp]
theorem finrank_submodule_pgl_smul (g : PGL(n, K)) (L : Subspace K (n → K)) :
    Module.finrank K (g • L).submodule = Module.finrank K L.submodule := by
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk A =>
  rw [submodule_projGenLinGroup_mk_smul]
  exact LinearEquiv.finrank_map_eq (DistribMulAction.toLinearEquiv K (n → K) A) L.submodule

/-- `PGL(n, K)` preserves projective join lines: `g • joinLine p q = joinLine (g • p) (g • q)`. -/
@[simp, grind =]
theorem pgl_smul_joinLine (g : PGL(n, K)) (p q : ℙ K (n → K)) :
    g • joinLine p q = joinLine (g • p) (g • q) := by
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk A =>
  apply Subspace.submodule.injective
  rw [submodule_projGenLinGroup_mk_smul, submodule_joinLine, Submodule.map_sup]
  have hmap : ∀ x : ℙ K (n → K),
      x.submodule.map (DistribMulAction.toLinearEquiv K (n → K) A).toLinearMap =
        (Matrix.ProjGenLinGroup.mk A • x).submodule := fun x ↦ by
    induction x using ind with | h v hv =>
    rw [PGL.mk_smul_mk, submodule_mk, submodule_mk, Submodule.map_span, Set.image_singleton]; rfl
  rw [hmap p, hmap q, ← submodule_joinLine]

end PGLSubspaceAction

section DualLineEquivariance

variable {K : Type*} [Field K]

/-- Equivariance of `dualLine` under `Matrix.ProjGenLinGroup.mk g`: pushing `dualLine a` forward
by `mk g` gives the dual line of `mk (inverseTranspose g) • a`. -/
theorem pgl_smul_dualLine (g : GL (Fin 3) K) (a : ℙ K (Fin 3 → K)) :
    Matrix.ProjGenLinGroup.mk g • dualLine a =
      dualLine (Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.inverseTranspose g) • a) := by
  refine SetLike.ext fun p ↦ ?_
  induction p using ind with | h v hv => induction a using ind with | h u hu =>
  rw [mem_projGenLinGroup_smul_subspace_iff, ← map_inv, PGL.mk_smul_mk, PGL.mk_smul_mk,
    mem_dualLine_iff, mem_dualLine_iff, orthogonal_mk, orthogonal_mk]
  change ((g⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) *ᵥ v ⬝ᵥ u = 0 ↔
    v ⬝ᵥ ((Matrix.GeneralLinearGroup.inverseTranspose g : GL (Fin 3) K) :
      Matrix (Fin 3) (Fin 3) K) *ᵥ u = 0
  simp only [Matrix.GeneralLinearGroup.coe_inverseTranspose, dotProduct, Matrix.mulVec,
    Fin.sum_univ_three, Matrix.transpose_apply]
  exact Eq.congr_left (by ring)

/-- Equivariance of `dualLine` under arbitrary `γ : PGL(3, K)`:
`γ • dualLine a = dualLine (Matrix.ProjGenLinGroup.inverseTranspose γ • a)`. -/
theorem pgl_smul_dualLine' (γ : PGL(3, K)) (a : ℙ K (Fin 3 → K)) :
    γ • dualLine a = dualLine (Matrix.ProjGenLinGroup.inverseTranspose γ • a) := by
  induction γ using Matrix.ProjGenLinGroup.induction_on with | mk g => exact pgl_smul_dualLine g a

end DualLineEquivariance

/-! ### 4. Four-Point Frames, General Position, and `PGL(3, K)` Rigidity -/

section GeneralPositionAndFrames

section General

variable {K V ι : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- Over any division ring, `f : ι → ℙ K V` is in `3`-general position iff it is injective and no
three distinct indices are collinear. -/
theorem inGeneralPosition_three_iff_not_collinear_triple {f : ι → ℙ K V} :
    InGeneralPosition 3 f ↔
      Function.Injective f ∧
        ∀ i j k : ι, i ≠ j → i ≠ k → j ≠ k → ¬ IsCollinear ({f i, f j, f k} : Set (ℙ K V)) := by
  classical
  refine ⟨fun hgp ↦ ⟨inGeneralPosition_two_iff_injective.mp (hgp.mono (by decide)), ?_⟩,
    fun ⟨hinj, hnc⟩ s hs ↦ ?_⟩
  · intro i j k hij hik hjk hcol
    rcases (IsCollinear_iff _).mp hcol with ⟨M, _, hM2, hsub⟩
    let s : Finset ι := {i, j, k}
    have hs3 : s.card = 3 := by simp [s, Finset.card_insert_of_notMem, hij, hik, hjk]
    have hmem : ∀ x : s, (f x.1).rep ∈ M.submodule := fun ⟨x, hx⟩ ↦
      (Subspace.mem_submodule_iff M (rep_ne_zero (f x))).mpr <| by
        rw [mk_rep]; apply hsub
        simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> simp
    have hliM : LinearIndependent K (fun x : s ↦ (⟨(f x.1).rep, hmem x⟩ : M.submodule)) :=
      LinearIndependent.of_comp M.submodule.subtype (by
        convert independent_iff.mp (hgp s (by omega)) using 1; funext x; rfl)
    have hle := hliM.fintype_card_le_finrank
    rw [Fintype.card_coe, hs3] at hle; omega
  · rcases le_or_gt s.card 2 with hs2 | hs2
    · exact inGeneralPosition_two_iff_injective.mpr hinj s hs2
    · obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := Finset.card_eq_three.mp (by omega : s.card = 3)
      by_contra hdep
      have h12 : LinearIndependent K ![(f i).rep, (f j).rep] :=
        (independent_mk_iff_LinearIndependent (rep_ne_zero (f i)) (rep_ne_zero (f j))).mp
          (by simpa [mk_rep] using (independent_pair_iff_ne (f i) (f j)).mpr (hinj.ne hij))
      have hv3 : (f k).rep ∈ Submodule.span K {(f i).rep, (f j).rep} := by
        by_contra hnot
        have hli3 : LinearIndependent K ![(f k).rep, (f i).rep, (f j).rep] := by
          have hcons := (linearIndependent_finCons (n := 2) (v := ![(f i).rep, (f j).rep])
            (x := (f k).rep)).mpr ⟨h12, by rwa [Matrix.range_cons_cons_empty]⟩
          convert hcons using 1; ext m; fin_cases m <;> rfl
        let emb : ({i, j, k} : Finset ι) → Fin 3 :=
          fun x ↦ if x.1 = k then 0 else if x.1 = i then 1 else 2
        have hemb : Function.Injective emb := by
          rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy; apply Subtype.ext
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
            simp [emb, hik, hjk, hij.symm] at hxy ⊢
        refine hdep (independent_iff.mpr ?_)
        convert hli3.comp emb hemb using 1; ext ⟨x, hx⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> simp [emb, hik, hjk, hij.symm]
      refine hnc i j k hij hik hjk <| (IsCollinear_iff _).mpr ⟨joinLine (f i) (f j), inferInstance,
        (finrank_submodule_joinLine_eq_two_iff.mpr (hinj.ne hij)).le, fun p hp ↦ ?_⟩
      rcases hp with rfl | rfl | rfl
      · exact mem_joinLine_left _ _
      · exact mem_joinLine_right _ _
      · change f k ∈ joinLine (f i) (f j)
        rw [← mk_rep (f k), ← Subspace.mem_submodule_iff _ (rep_ne_zero (f k)), submodule_joinLine,
          submodule_eq, submodule_eq]
        rw [Set.insert_eq, Submodule.span_union] at hv3; exact hv3

end General

section PlaneFourPoint

variable {K : Type*} [Field K]

private lemma exists_dualLine_superset_of_finrank_le_two {L : Subspace K (Fin 3 → K)}
    (hL : Module.finrank K L.submodule ≤ 2) : ∃ a : ℙ K (Fin 3 → K), L ≤ dualLine a := by
  have hsum := Subspace.finrank_submodule_add_finrank_dualAnnihilator L
  rw [Module.finrank_fin_fun] at hsum
  have hpos : 0 < Module.finrank K L.dualAnnihilator.submodule := by omega
  obtain ⟨φ, hφmem, hφ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := L.dualAnnihilator.submodule) fun hb ↦ by rw [hb, finrank_bot] at hpos; omega
  let u : Fin 3 → K := fun i ↦ φ (Pi.single i 1)
  have hdot : ∀ v : Fin 3 → K, v ⬝ᵥ u = φ v := fun v ↦ by
    have hv : v = ∑ i : Fin 3, v i • Pi.single i (1 : K) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    calc v ⬝ᵥ u = ∑ i : Fin 3, v i * φ (Pi.single i 1) := rfl
      _ = φ (∑ i : Fin 3, v i • Pi.single i 1) := by rw [map_sum]; simp [smul_eq_mul]
      _ = φ v := by rw [← hv]
  have hu0 : u ≠ 0 := fun h0 ↦
    hφ0 <| LinearMap.ext fun v ↦ by rw [← hdot v, h0, dotProduct_zero]; rfl
  refine ⟨mk K u hu0, fun p hp ↦ ?_⟩
  induction p using ind with | h v hv =>
  rw [mem_dualLine_iff, orthogonal_mk hv hu0, hdot v]
  exact (Subspace.mk_mem_dualAnnihilator_iff hφ0).mp
    ((Subspace.mem_submodule_iff L.dualAnnihilator hφ0).mp hφmem)
    v ((Subspace.mem_submodule_iff L hv).mpr hp)

/-- In `ℙ K (Fin 3 → K)`, `f : Fin 4 → ℙ K (Fin 3 → K)` is in `3`-general position iff it is
injective and no three distinct indices lie on a common `dualLine a`. -/
theorem inGeneralPosition_three_finFour_iff_not_collinear {f : Fin 4 → ℙ K (Fin 3 → K)} :
    InGeneralPosition 3 f ↔
      Function.Injective f ∧
        ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
          ¬ ∃ a : ℙ K (Fin 3 → K), f i ∈ dualLine a ∧ f j ∈ dualLine a ∧ f k ∈ dualLine a := by
  rw [inGeneralPosition_three_iff_not_collinear_triple]
  refine and_congr_right fun _ ↦ forall₅_congr fun i j k _ _ ↦ forall_congr' fun _ ↦ ?_
  refine not_congr ⟨fun hcol ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
  · rcases (IsCollinear_iff _).mp hcol with ⟨M, _, hM2, hsub⟩
    obtain ⟨a, haM⟩ := exists_dualLine_superset_of_finrank_le_two hM2
    exact ⟨a, haM (hsub (by simp)), haM (hsub (by simp)), haM (hsub (by simp))⟩
  · refine (IsCollinear_iff _).mpr ⟨dualLine a, inferInstance,
      (finrank_submodule_dualLine a).le, fun p hp ↦ ?_⟩
    rcases hp with rfl | rfl | rfl <;> [exact ha.1; exact ha.2.1; exact ha.2.2]

private lemma fin3_comb_ne_zero_of_inGeneralPosition_three {f : Fin 4 → ℙ K (Fin 3 → K)}
    (hg : InGeneralPosition 3 f) {a b : Fin 4} (ha3 : a ≠ 3) (hb3 : b ≠ 3) (hab : a ≠ b)
    (ca cb : K) (hsum : ca • (f a).rep + cb • (f b).rep - (f 3).rep = 0) : False := by
  classical
  let s : Finset (Fin 4) := {a, b, 3}
  have hind := Fintype.linearIndependent_iff.mp (independent_iff.mp (hg s Finset.card_le_three))
  let g : Fin 4 → K := fun x ↦ if x = a then ca else if x = b then cb else -1
  have hg0 : ∑ x : s, g x.1 • (f x.1).rep = 0 := by
    rw [Finset.sum_coe_sort s (fun x ↦ g x • (f x).rep),
      Finset.sum_insert (by simp [hab, ha3]), Finset.sum_insert (by simp [hb3]),
      Finset.sum_singleton]
    have hsum' : ca • (f a).rep + cb • (f b).rep + (-1 : K) • (f 3).rep = 0 := by
      simpa [sub_eq_add_neg] using hsum
    simpa [g, hab.symm, ha3.symm, hb3.symm, add_assoc] using hsum'
  have h3 := hind (fun x ↦ g x.1) hg0 ⟨3, by simp [s]⟩
  simp [g, ha3.symm, hb3.symm] at h3

/-- A four-point family `f : Fin 4 → ℙ K (Fin 3 → K)` is a projective frame iff it is in
`3`-general position. -/
theorem isProjectiveFrame_finFour_iff_inGeneralPosition_three {f : Fin 4 → ℙ K (Fin 3 → K)} :
    IsProjectiveFrame f ↔ InGeneralPosition 3 f := by
  classical
  refine ⟨fun hf ↦ by simpa using hf.inGeneralPosition, fun hg ↦ ?_⟩
  let s012 : Finset (Fin 4) := {0, 1, 2}
  have hind := independent_iff.mp (hg s012 (by decide))
  let emb : Fin 3 → s012 := fun i ↦ ⟨i.castSucc, by fin_cases i <;> simp [s012]⟩
  have hli : LinearIndependent K (fun i : Fin 3 ↦ (f i.castSucc).rep) :=
    hind.comp emb fun i j h ↦
      Fin.ext (by simpa [emb] using congrArg (fun x : s012 ↦ x.1.1) h)
  let b₀ : Module.Basis (Fin 3) K (Fin 3 → K) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by rw [Module.finrank_fin_fun, Fintype.card_fin])
  let c : Fin 3 → K := fun i ↦ b₀.repr (f 3).rep i
  have hrep3 : c 0 • (f 0).rep + c 1 • (f 1).rep + c 2 • (f 2).rep = (f 3).rep := by
    have hsr := b₀.sum_repr (f 3).rep; rw [Fin.sum_univ_three] at hsr; simpa [c, b₀] using hsr
  have hc0 : c 0 ≠ 0 := fun hi0 ↦ fin3_comb_ne_zero_of_inGeneralPosition_three hg (a := 1) (b := 2)
    (by decide) (by decide) (by decide) (c 1) (c 2)
    (by rw [hi0, zero_smul, zero_add] at hrep3; exact sub_eq_zero.mpr hrep3)
  have hc1 : c 1 ≠ 0 := fun hi0 ↦ fin3_comb_ne_zero_of_inGeneralPosition_three hg (a := 0) (b := 2)
    (by decide) (by decide) (by decide) (c 0) (c 2)
    (by rw [hi0, zero_smul, add_zero] at hrep3; exact sub_eq_zero.mpr hrep3)
  have hc2 : c 2 ≠ 0 := fun hi0 ↦ fin3_comb_ne_zero_of_inGeneralPosition_three hg (a := 0) (b := 1)
    (by decide) (by decide) (by decide) (c 0) (c 1)
    (by rw [hi0, zero_smul, add_zero] at hrep3; exact sub_eq_zero.mpr hrep3)
  have hc_ne : ∀ i : Fin 3, c i ≠ 0 := fun i ↦ by fin_cases i <;> assumption
  let v : Fin 4 → (Fin 3 → K) :=
    ![(-c 0) • (f 0).rep, (-c 1) • (f 1).rep, (-c 2) • (f 2).rep, (f 3).rep]
  have hv0 : ∀ i : Fin 4, v i ≠ 0 := fun i ↦ by
    fin_cases i <;> first
      | exact smul_ne_zero (neg_ne_zero.mpr (hc_ne _)) (rep_ne_zero _) | exact rep_ne_zero _
  have hli_v : LinearIndependent K (fun i : Fin 3 ↦ v i.castSucc) := by
    convert hli.units_smul (fun i : Fin 3 ↦ Units.mk0 (-c i) (neg_ne_zero.mpr (hc_ne i))) using 1
    ext i m; fin_cases i <;> simp [v, Units.smul_def]
  refine ⟨by decide, v, ⟨hv0, fun i ↦ ?_⟩, ?_, fun d ↦ ?_⟩
  · fin_cases i
    · exact ((mk_eq_mk_iff' K _ _ (hv0 0) (rep_ne_zero _)).mpr ⟨-c 0, rfl⟩).trans (mk_rep (f 0))
    · exact ((mk_eq_mk_iff' K _ _ (hv0 1) (rep_ne_zero _)).mpr ⟨-c 1, rfl⟩).trans (mk_rep (f 1))
    · exact ((mk_eq_mk_iff' K _ _ (hv0 2) (rep_ne_zero _)).mpr ⟨-c 2, rfl⟩).trans (mk_rep (f 2))
    · exact mk_rep (f 3)
  · rw [eq_top_iff, ← b₀.span_eq, Submodule.span_le]; rintro _ ⟨i, rfl⟩
    have hbi : b₀ i = (-c i)⁻¹ • v i.castSucc := by
      fin_cases i <;> simp [b₀, v, smul_smul, inv_mul_cancel₀ (hc_ne _)]
    rw [hbi]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.castSucc, rfl⟩)
  · have hv3 : v 3 = -(v 0 + v 1 + v 2) := by simp [v, neg_smul, ← hrep3]; module
    rw [show ∑ i : Fin 4, d i • v i = ∑ i : Fin 3, (d i.castSucc - d 3) • v i.castSucc by
      simp [Fin.sum_univ_four, Fin.sum_univ_three, hv3]; module]
    refine ⟨fun h0 ↦ ⟨d 3, fun i ↦ ?_⟩, fun ⟨a, ha⟩ ↦ by simp [ha]⟩
    have hd := Fintype.linearIndependent_iff.mp hli_v (fun i ↦ d i.castSucc - d 3) h0
    fin_cases i
    · exact sub_eq_zero.mp (hd 0)
    · exact sub_eq_zero.mp (hd 1)
    · exact sub_eq_zero.mp (hd 2)
    · rfl

end PlaneFourPoint

section PGLThreeRigidity

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]

/-- Compatibility of `LinearMap.ProjGenLinGroup K (n → K)` and `PGL(n, K)` actions along
`LinearMap.ProjGenLinGroup.equivMatrixPGL (Pi.basisFun K n)`. -/
@[simp, grind =]
theorem equivMatrixPGL_symm_smul (γ : PGL(n, K)) (p : ℙ K (n → K)) :
    (LinearMap.ProjGenLinGroup.equivMatrixPGL (Pi.basisFun K n)).symm γ • p = γ • p := by
  induction γ using Matrix.ProjGenLinGroup.induction_on with | mk g =>
  induction p using ind with | h v hv =>
  rw [LinearMap.ProjGenLinGroup.equivMatrixPGL_symm_mk, projGenLinGroup_mk_smul, PGL.mk_smul_mk,
    smul_mk]
  congr 1

/-- Action of `PGL(n, K)` preserves `IsProjectiveFrame`. -/
theorem IsProjectiveFrame.pgl_smul {ι : Type*} [Fintype ι] {f : ι → ℙ K (n → K)}
    (hf : IsProjectiveFrame f) (γ : PGL(n, K)) : IsProjectiveFrame (fun i ↦ γ • f i) := by
  convert hf.projGenLinGroup_smul
    ((LinearMap.ProjGenLinGroup.equivMatrixPGL (Pi.basisFun K n)).symm γ) using 1
  ext i; exact (equivMatrixPGL_symm_smul γ (f i)).symm

/-- Regular transitivity of `PGL(n, K)` on projective frames of `ℙ K (n → K)`. -/
theorem existsUnique_pgl_smul_eq_of_isProjectiveFrame {ι : Type*} [Fintype ι]
    {f f' : ι → ℙ K (n → K)} (hf : IsProjectiveFrame f) (hf' : IsProjectiveFrame f') :
    ∃! γ : PGL(n, K), ∀ i : ι, γ • f i = f' i := by
  let e := LinearMap.ProjGenLinGroup.equivMatrixPGL (Pi.basisFun K n)
  obtain ⟨g, hg, huniq⟩ := existsUnique_projGenLinGroup_smul_eq_of_isProjectiveFrame hf hf'
  refine ⟨e g, fun i ↦ ?_, fun γ hγ ↦ ?_⟩
  · rw [← equivMatrixPGL_symm_smul, e.symm_apply_apply]; exact hg i
  · exact (e.symm_apply_eq).mp (huniq (e.symm γ) fun i ↦ by
      rw [equivMatrixPGL_symm_smul]; exact hγ i)

@[simp]
theorem pgl_smul_eq_self_iff_eq_one {ι : Type*} [Fintype ι] {f : ι → ℙ K (n → K)}
    (hf : IsProjectiveFrame f) {γ : PGL(n, K)} : (∀ i : ι, γ • f i = f i) ↔ γ = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ fun _ ↦ one_smul _ _⟩
  obtain ⟨_, _, huniq⟩ := existsUnique_pgl_smul_eq_of_isProjectiveFrame hf hf
  exact (huniq γ h).trans (huniq 1 (fun _ ↦ one_smul _ _)).symm

/-- Regular transitivity of `PGL(3, K)` on four-point configurations in `3`-general position. -/
theorem existsUnique_pgl_smul_eq_of_inGeneralPosition_three
    {f f' : Fin 4 → ℙ K (Fin 3 → K)} (hf : InGeneralPosition 3 f) (hf' : InGeneralPosition 3 f') :
    ∃! g : PGL(3, K), ∀ i : Fin 4, g • f i = f' i :=
  existsUnique_pgl_smul_eq_of_isProjectiveFrame
    (isProjectiveFrame_finFour_iff_inGeneralPosition_three.mpr hf)
    (isProjectiveFrame_finFour_iff_inGeneralPosition_three.mpr hf')

/-- Rigidity in `PGL(3, K)`: any `g : PGL(3, K)` fixing four points in `3`-general position equals
`1`. -/
theorem eq_one_of_smul_eq_of_inGeneralPosition_three {f : Fin 4 → ℙ K (Fin 3 → K)}
    (hf : InGeneralPosition 3 f) {g : PGL(3, K)} (hg : ∀ i : Fin 4, g • f i = f i) : g = 1 :=
  (pgl_smul_eq_self_iff_eq_one
    (isProjectiveFrame_finFour_iff_inGeneralPosition_three.mpr hf)).mp hg

end PGLThreeRigidity

end GeneralPositionAndFrames

/-! ### 5. Field Embeddings and Real Descent for `PGL(3, ℝ)` / `PGL(3, ℂ)` -/

section FieldEmbeddingsAndDescent

/-- Group homomorphism `PGL(n, R) →* PGL(n, S)` induced by a ring homomorphism `σ : R →+* S`. -/
abbrev mapPGL {R S : Type*} [CommRing R] [CommRing S] (σ : R →+* S)
    {n : Type*} [Fintype n] [DecidableEq n] : PGL(n, R) →* PGL(n, S) :=
  Matrix.ProjGenLinGroup.map σ

/-- Definitional unfolding of `Projectivization.mapPGL`. -/
theorem mapPGL_def {R S : Type*} [CommRing R] [CommRing S] (σ : R →+* S)
    {n : Type*} [Fintype n] [DecidableEq n] :
    mapPGL σ (n := n) = Matrix.ProjGenLinGroup.map σ := rfl

/-- `Projectivization.mapPGL σ` is injective whenever `σ` is injective. -/
theorem mapPGL_injective {R S : Type*} [CommRing R] [CommRing S] (σ : R →+* S)
    (hσ : Function.Injective σ) {n : Type*} [Fintype n] [DecidableEq n] :
    Function.Injective (mapPGL σ (n := n)) :=
  Matrix.ProjGenLinGroup.map_injective hσ

section FieldMaps

variable {K L : Type*} [Field K] [Field L]

private lemma mapProjPoint_eq_mapProjective (σ : K →+* L) (p : ℙ K (Fin 3 → K)) :
    mapProjPoint σ p = σ.mapProjective p := by
  induction p using ind with | h v hv => rw [mapProjPoint_mk, RingHom.mapProjective_mk]

/-- `RingHom.mapProjective σ` is equivariant with respect to `mapPGL σ` on `ℙ K (n → K)`. -/
theorem mapProjective_pgl_smul {n : Type*} [Fintype n] [DecidableEq n] (σ : K →+* L)
    (g : PGL(n, K)) (p : ℙ K (n → K)) :
    mapPGL σ g • σ.mapProjective p = σ.mapProjective (g • p) := by
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk A =>
  induction p using ind with | h v hv =>
  rw [Matrix.ProjGenLinGroup.map_mk, RingHom.mapProjective_mk, PGL.mk_smul_mk, PGL.mk_smul_mk,
    RingHom.mapProjective_mk]
  congr 1; ext i
  change ∑ j : n, σ (A i j) * σ (v j) = σ (∑ j : n, A i j * v j)
  rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ (map_mul σ _ _).symm

@[simp, grind =]
theorem mapPGL_smul_mapProjPoint (σ : K →+* L) (g : PGL(3, K)) (p : ℙ K (Fin 3 → K)) :
    mapPGL σ g • mapProjPoint σ p = mapProjPoint σ (g • p) := by
  simpa only [mapProjPoint_eq_mapProjective] using mapProjective_pgl_smul σ g p

private lemma linearIndependent_map_ringHom {d : ℕ} (σ : K →+* L) {κ : Type*}
    {u : κ → (Fin d → K)} (hli : LinearIndependent K u) :
    LinearIndependent L (fun k ↦ σ ∘ u k) := by
  classical
  let hli_on := hli.linearIndepOn_id
  let s := hli_on.extend (Set.subset_univ _)
  let b₀ : Module.Basis s K (Fin d → K) := Module.Basis.extend hli_on
  have _ : Finite s := Module.Finite.finite_basis b₀
  have _ : Fintype s := Fintype.ofFinite s
  have hfin : Fintype.card s = d := by
    rw [← Module.finrank_eq_card_basis b₀, Module.finrank_fin_fun]
  let b : Module.Basis (Fin d) K (Fin d → K) := b₀.reindex (Fintype.equivFinOfCardEq hfin)
  have hdet0 : (Matrix.of b).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp
      ((Matrix.linearIndependent_row_iff_isUnit).mp b.linearIndependent)).ne_zero
  have hmap_det : (Matrix.of (fun i : Fin d ↦ σ ∘ b i)).det ≠ 0 := by
    rw [show Matrix.of (fun i : Fin d ↦ σ ∘ b i) = σ.mapMatrix (Matrix.of b) by
        ext i j; simp [RingHom.mapMatrix_apply],
      ← RingHom.map_det]
    exact (map_ne_zero σ).mpr hdet0
  have hli_b : LinearIndependent L (fun i : Fin d ↦ σ ∘ b i) :=
    (Matrix.linearIndependent_row_iff_isUnit).mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr hmap_det.isUnit)
  let emb : κ → Fin d := fun k ↦
    (Fintype.equivFinOfCardEq hfin) ⟨u k, hli_on.subset_extend (Set.subset_univ _) ⟨k, rfl⟩⟩
  convert hli_b.comp emb (fun _ _ h ↦ hli.injective
    (Subtype.ext_iff.mp ((Fintype.equivFinOfCardEq hfin).injective h))) using 1
  ext k i
  dsimp [b, b₀, emb]
  rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.coe_extend]

@[simp, grind =]
theorem inGeneralPosition_mapProjPoint_iff (σ : K →+* L) {ι : Type*} {m : ℕ}
    {f : ι → ℙ K (Fin 3 → K)} :
    InGeneralPosition m (mapProjPoint σ ∘ f) ↔ InGeneralPosition m f := by
  classical
  rw [inGeneralPosition_iff, inGeneralPosition_iff]
  refine forall₂_congr fun s _ ↦ ?_; rw [independent_iff, independent_iff]
  have hne : ∀ j : s, σ ∘ (f j.1).rep ≠ 0 := fun j h0 ↦ (f j.1).rep_ne_zero
    (funext fun r ↦ σ.injective (by simpa using congrFun h0 r))
  have hrep : ∀ j : s, mk L (σ ∘ (f j.1).rep) (hne j) = mapProjPoint σ (f j.1) := fun j ↦ by
    conv_rhs => rw [← mk_rep (f j.1), mapProjPoint_mk]
  choose a ha using fun j : s ↦ exists_smul_eq_mk_rep L (σ ∘ (f j.1).rep) (hne j)
  have ha' : ∀ j : s, a j • (σ ∘ (f j.1).rep) = (mapProjPoint σ (f j.1)).rep := fun j ↦ by
    simpa only [hrep j] using ha j
  constructor
  · intro h; rw [Fintype.linearIndependent_iff] at h ⊢; intro c hc i
    have hsum : ∑ j : s, σ (c j) • (σ ∘ (f j.1).rep) = 0 := by
      ext r; simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul] using
        congrArg σ (congrFun hc r)
    have h0 : ∑ j : s, (σ (c j) * (a j : L)⁻¹) • (mapProjPoint σ (f j.1)).rep = 0 := by
      simpa only [← ha', Units.smul_def, smul_smul, mul_assoc,
        inv_mul_cancel₀ (a _).ne_zero, mul_one] using hsum
    exact σ.injective ((map_zero σ).symm ▸
      ((mul_eq_zero.mp (h _ h0 i)).resolve_right (inv_ne_zero (a i).ne_zero)))
  · intro h; convert (linearIndependent_map_ringHom σ h).units_smul a using 1
    ext j r; exact (congrFun (ha' j) r).symm

@[simp, grind =]
theorem isProjectiveFrame_mapProjPoint_iff (σ : K →+* L) {f : Fin 4 → ℙ K (Fin 3 → K)} :
    IsProjectiveFrame (mapProjPoint σ ∘ f) ↔ IsProjectiveFrame f := by
  rw [isProjectiveFrame_finFour_iff_inGeneralPosition_three,
    isProjectiveFrame_finFour_iff_inGeneralPosition_three, inGeneralPosition_mapProjPoint_iff]

/-- **Subfield descent for `PGL(3)`**: for any field homomorphism `σ : K →+* L`, if
`f : Fin 4 → ℙ K (Fin 3 → K)` is in `3`-general position and `g : PGL(3, L)` maps every
`mapProjPoint σ (f i)` into `Set.range (mapProjPoint σ)`, then `g` descends uniquely to `PGL(3, K)`.
-/
theorem existsUnique_pgl_of_ringHom_frame (σ : K →+* L) {f : Fin 4 → ℙ K (Fin 3 → K)}
    (hf : InGeneralPosition 3 f) {g : PGL(3, L)}
    (hg : ∀ i : Fin 4, g • mapProjPoint σ (f i) ∈ Set.range (mapProjPoint σ)) :
    ∃! h : PGL(3, K), mapPGL σ h = g := by
  choose f' hf' using hg
  have hfL : InGeneralPosition 3 (mapProjPoint σ ∘ f) :=
    (inGeneralPosition_mapProjPoint_iff σ).mpr hf
  have hf'L : IsProjectiveFrame (mapProjPoint σ ∘ f') := by
    convert (isProjectiveFrame_finFour_iff_inGeneralPosition_three.mpr hfL).pgl_smul g using 1
    ext i; exact hf' i
  have hf'K : InGeneralPosition 3 f' :=
    isProjectiveFrame_finFour_iff_inGeneralPosition_three.mp
      ((isProjectiveFrame_mapProjPoint_iff σ).mp hf'L)
  obtain ⟨h, hh, -⟩ := existsUnique_pgl_smul_eq_of_inGeneralPosition_three hf hf'K
  have heq : mapPGL σ h = g := by
    have hfix : ∀ i : Fin 4, ((mapPGL σ h)⁻¹ * g) • (mapProjPoint σ ∘ f) i =
        (mapProjPoint σ ∘ f) i := fun i ↦ by
      rw [mul_smul, Function.comp_apply, ← hf' i, ← hh i, ← mapPGL_smul_mapProjPoint, inv_smul_smul]
    exact inv_mul_eq_one.mp (eq_one_of_smul_eq_of_inGeneralPosition_three hfL hfix)
  exact ⟨h, heq, fun h' hh' ↦ mapPGL_injective σ σ.injective (hh'.trans heq.symm)⟩

/-- **Real descent for `PGL(3, ℝ)` inside `PGL(3, ℂ)`**: if `f : Fin 4 → ℙ ℝ (Fin 3 → ℝ)` is in
`3`-general position and `g : PGL(3, ℂ)` maps every `mapProjPoint Complex.ofRealHom (f i)` into
`Set.range (mapProjPoint Complex.ofRealHom)`, then there exists a unique `h : PGL(3, ℝ)` with
`mapPGL Complex.ofRealHom h = g`. -/
theorem existsUnique_pgl_real_of_pgl_complex_frame {f : Fin 4 → ℙ ℝ (Fin 3 → ℝ)}
    (hf : InGeneralPosition 3 f) {g : PGL(3, ℂ)}
    (hg : ∀ i : Fin 4,
      g • mapProjPoint Complex.ofRealHom (f i) ∈ Set.range (mapProjPoint Complex.ofRealHom)) :
    ∃! h : PGL(3, ℝ), mapPGL Complex.ofRealHom h = g :=
  existsUnique_pgl_of_ringHom_frame Complex.ofRealHom hf hg

end FieldMaps

end FieldEmbeddingsAndDescent

/-! ### 6. Collinear Cross-Ratio on `ℙ K (Fin 3 → K)` and Non-Rationality Obstruction -/

section LineCrossRatio

variable {K : Type*} [Field K]

/-- Cross-ratio of four points `p₁, p₂, p₃, p₄ : ℙ K (Fin 3 → K)` along a projective line
`L : Subspace K (Fin 3 → K)` (`Module.finrank K L.submodule = 2`), defined via a `K`-linear
equivalence `(Fin 2 → K) ≃ₗ[K] L.submodule` and returning `∞` if any point lies outside `L`. -/
noncomputable def lineCrossRatio {L : Subspace K (Fin 3 → K)}
    (hL : Module.finrank K L.submodule = 2) (p₁ p₂ p₃ p₄ : ℙ K (Fin 3 → K)) : OnePoint K := by
  classical
  let e : (Fin 2 → K) ≃ₗ[K] L.submodule :=
    (Module.finBasisOfFinrankEq K L.submodule hL).equivFun.symm
  exact if h : p₁ ∈ L ∧ p₂ ∈ L ∧ p₃ ∈ L ∧ p₄ ∈ L then
    crossRatio
      (mapEquiv e.symm ((Subspace.equivProjectivizationSubmodule L).symm ⟨p₁, h.1⟩))
      (mapEquiv e.symm ((Subspace.equivProjectivizationSubmodule L).symm ⟨p₂, h.2.1⟩))
      (mapEquiv e.symm ((Subspace.equivProjectivizationSubmodule L).symm ⟨p₃, h.2.2.1⟩))
      (mapEquiv e.symm ((Subspace.equivProjectivizationSubmodule L).symm ⟨p₄, h.2.2.2⟩))
  else ∞

/-- Definitional unfolding of `Projectivization.lineCrossRatio`. -/
theorem lineCrossRatio_def {L : Subspace K (Fin 3 → K)} (hL : Module.finrank K L.submodule = 2)
    [DecidablePred (· ∈ L)] (p₁ p₂ p₃ p₄ : ℙ K (Fin 3 → K)) :
    lineCrossRatio hL p₁ p₂ p₃ p₄ =
      let e : (Fin 2 → K) ≃ₗ[K] L.submodule :=
        (Module.finBasisOfFinrankEq K L.submodule hL).equivFun.symm
      if h : p₁ ∈ L ∧ p₂ ∈ L ∧ p₃ ∈ L ∧ p₄ ∈ L then
        crossRatio
          (mapEquiv e.symm ((Subspace.equivProjectivizationSubmodule L).symm ⟨p₁, h.1⟩))
          (mapEquiv e.symm ((Subspace.equivProjectivizationSubmodule L).symm ⟨p₂, h.2.1⟩))
          (mapEquiv e.symm ((Subspace.equivProjectivizationSubmodule L).symm ⟨p₃, h.2.2.1⟩))
          (mapEquiv e.symm ((Subspace.equivProjectivizationSubmodule L).symm ⟨p₄, h.2.2.2⟩))
      else ∞ := by
  classical dsimp only [lineCrossRatio]; split_ifs <;> rfl

/-- `lineCrossRatio` returns `∞` whenever any of the four points fails to lie on `L`. -/
theorem lineCrossRatio_eq_infty_of_not_forall_mem {L : Subspace K (Fin 3 → K)}
    (hL : Module.finrank K L.submodule = 2) {p₁ p₂ p₃ p₄ : ℙ K (Fin 3 → K)}
    (h : ¬ (p₁ ∈ L ∧ p₂ ∈ L ∧ p₃ ∈ L ∧ p₄ ∈ L)) :
    lineCrossRatio hL p₁ p₂ p₃ p₄ = ∞ := by
  classical rw [lineCrossRatio_def, dite_eq_right h]

/-- Congruence of `lineCrossRatio` under equality of projective lines. -/
theorem lineCrossRatio_congr {L₁ L₂ : Subspace K (Fin 3 → K)}
    (hL₁ : Module.finrank K L₁.submodule = 2) (hL₂ : Module.finrank K L₂.submodule = 2)
    (hEq : L₁ = L₂) (p₁ p₂ p₃ p₄ : ℙ K (Fin 3 → K)) :
    lineCrossRatio hL₁ p₁ p₂ p₃ p₄ = lineCrossRatio hL₂ p₁ p₂ p₃ p₄ := by
  subst hEq; rfl

private lemma mapEquiv_symm_comp_equiv_eq_gl_smul {L : Subspace K (Fin 3 → K)}
    (e₁ e₂ : (Fin 2 → K) ≃ₗ[K] L.submodule) :
    ∃ A : GL (Fin 2) K, ∀ q : ℙ K L.submodule, mapEquiv e₁.symm q = A • mapEquiv e₂.symm q := by
  let A : GL (Fin 2) K := (Matrix.GeneralLinearGroup.toLin' (Pi.basisFun K (Fin 2))).symm
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv K (Fin 2 → K)).symm (e₂.trans e₁.symm))
  refine ⟨A, fun q ↦ ?_⟩; induction q using ind with | h v hv =>
  rw [mapEquiv_mk, mapEquiv_mk, smul_mk]; refine (mk_eq_mk_iff' K _ _ _ _).mpr ⟨1, ?_⟩
  have htoLin : (Matrix.GeneralLinearGroup.toLin' (Pi.basisFun K (Fin 2)) A).toLinearEquiv =
      e₂.trans e₁.symm := by
    have hgl := (Matrix.GeneralLinearGroup.toLin' (Pi.basisFun K (Fin 2))).apply_symm_apply
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv K (Fin 2 → K)).symm (e₂.trans e₁.symm))
    exact (congrArg LinearMap.GeneralLinearGroup.toLinearEquiv hgl).trans
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv K (Fin 2 → K)).apply_symm_apply _)
  have hmul : A • e₂.symm v = (e₂.trans e₁.symm) (e₂.symm v) := by
    rw [← htoLin, Matrix.GeneralLinearGroup.toLin'_apply]
    ext i; simp only [Fintype.linearCombination_apply, Fin.sum_univ_two, Matrix.mulVec_fin_two]
    fin_cases i <;> simp
  rw [one_smul, hmul]; simp

/-- Independence of `lineCrossRatio` from the chosen linear equivalence
`e : (Fin 2 → K) ≃ₗ[K] L.submodule`, via `CrossRatio.crossRatio_gl_smul`. -/
theorem lineCrossRatio_eq_crossRatio_of_linearEquiv {L : Subspace K (Fin 3 → K)}
    (hL : Module.finrank K L.submodule = 2) (e : (Fin 2 → K) ≃ₗ[K] L.submodule)
    {p₁ p₂ p₃ p₄ : ℙ K (Fin 3 → K)} (hp₁ : p₁ ∈ L) (hp₂ : p₂ ∈ L) (hp₃ : p₃ ∈ L)
    (hp₄ : p₄ ∈ L) :
    lineCrossRatio hL p₁ p₂ p₃ p₄ =
      crossRatio
        (mapEquiv e.symm ((Subspace.equivProjectivizationSubmodule L).symm ⟨p₁, hp₁⟩))
        (mapEquiv e.symm ((Subspace.equivProjectivizationSubmodule L).symm ⟨p₂, hp₂⟩))
        (mapEquiv e.symm ((Subspace.equivProjectivizationSubmodule L).symm ⟨p₃, hp₃⟩))
        (mapEquiv e.symm ((Subspace.equivProjectivizationSubmodule L).symm ⟨p₄, hp₄⟩)) := by
  classical
  let e₀ : (Fin 2 → K) ≃ₗ[K] L.submodule :=
    (Module.finBasisOfFinrankEq K L.submodule hL).equivFun.symm
  obtain ⟨A, hA⟩ := mapEquiv_symm_comp_equiv_eq_gl_smul e₀ e
  rw [lineCrossRatio_def, dite_eq_left ⟨hp₁, hp₂, hp₃, hp₄⟩]
  change crossRatio (mapEquiv e₀.symm _) (mapEquiv e₀.symm _)
      (mapEquiv e₀.symm _) (mapEquiv e₀.symm _) = _
  rw [hA, hA, hA, hA, crossRatio_gl_smul]

/-- `PGL(3, K)`-invariance of `Projectivization.lineCrossRatio`. -/
theorem lineCrossRatio_pgl_smul {L : Subspace K (Fin 3 → K)}
    (hL : Module.finrank K L.submodule = 2) (g : PGL(3, K)) (p₁ p₂ p₃ p₄ : ℙ K (Fin 3 → K))
    {hgL : Module.finrank K (g • L).submodule = 2} :
    lineCrossRatio hgL (g • p₁) (g • p₂) (g • p₃) (g • p₄) = lineCrossRatio hL p₁ p₂ p₃ p₄ := by
  by_cases hp : p₁ ∈ L ∧ p₂ ∈ L ∧ p₃ ∈ L ∧ p₄ ∈ L
  · rcases hp with ⟨hp₁, hp₂, hp₃, hp₄⟩
    induction g using Matrix.ProjGenLinGroup.induction_on with | mk A =>
    let e₀ : (Fin 2 → K) ≃ₗ[K] L.submodule :=
      (Module.finBasisOfFinrankEq K L.submodule hL).equivFun.symm
    let eA : L.submodule ≃ₗ[K] (Matrix.ProjGenLinGroup.mk A • L).submodule :=
      { toFun := fun v ↦ ⟨A • v.1, (submodule_projGenLinGroup_mk_smul A L).symm ▸ ⟨v.1, v.2, rfl⟩⟩
        invFun := fun w ↦ ⟨A⁻¹ • w.1, by
          rcases w with ⟨w₀, hw₀⟩; rw [submodule_projGenLinGroup_mk_smul] at hw₀
          rcases hw₀ with ⟨v, hv, hAv⟩
          change A⁻¹ • w₀ ∈ L.submodule; simpa [← hAv, inv_smul_smul] using hv⟩
        map_add' := fun _ _ ↦ Subtype.ext (smul_add A _ _)
        map_smul' := fun c v ↦ Subtype.ext (smul_comm A c v.1)
        left_inv := fun v ↦ Subtype.ext (inv_smul_smul A v.1)
        right_inv := fun w ↦ Subtype.ext (smul_inv_smul A w.1) }
    let e' := e₀.trans eA
    have hpt : ∀ (p : ℙ K (Fin 3 → K)) (hp : p ∈ L),
        mapEquiv e'.symm ((Subspace.equivProjectivizationSubmodule
          (Matrix.ProjGenLinGroup.mk A • L)).symm
          ⟨Matrix.ProjGenLinGroup.mk A • p, smul_mem_projGenLinGroup_smul_subspace_iff.mpr hp⟩) =
        mapEquiv e₀.symm ((Subspace.equivProjectivizationSubmodule L).symm ⟨p, hp⟩) := fun p hp ↦ by
      induction p using ind with | h v hv =>
      simp only [PGL.mk_smul_mk, Subspace.equivProjectivizationSubmodule_symm_mk, mapEquiv_mk]
      refine (mk_eq_mk_iff' K _ _ _ _).mpr ⟨1, ?_⟩
      rw [one_smul]; apply (e'.eq_symm_apply).mpr; apply Subtype.ext
      dsimp [e', eA]; rw [e₀.apply_symm_apply]
    rw [lineCrossRatio_eq_crossRatio_of_linearEquiv hgL e'
        (smul_mem_projGenLinGroup_smul_subspace_iff.mpr hp₁)
        (smul_mem_projGenLinGroup_smul_subspace_iff.mpr hp₂)
        (smul_mem_projGenLinGroup_smul_subspace_iff.mpr hp₃)
        (smul_mem_projGenLinGroup_smul_subspace_iff.mpr hp₄),
      hpt p₁ hp₁, hpt p₂ hp₂, hpt p₃ hp₃, hpt p₄ hp₄,
      ← lineCrossRatio_eq_crossRatio_of_linearEquiv hL e₀ hp₁ hp₂ hp₃ hp₄]
  · rw [lineCrossRatio_eq_infty_of_not_forall_mem hL hp,
      lineCrossRatio_eq_infty_of_not_forall_mem hgL]
    simpa only [smul_mem_projGenLinGroup_smul_subspace_iff] using hp

/-- Computation of `lineCrossRatio` via coordinate projection `v ↦ ![v c₁, v c₂]` whenever that
projection is injective on `L.submodule`. -/
theorem lineCrossRatio_proj_finTwo {L : Subspace K (Fin 3 → K)}
    (hL : Module.finrank K L.submodule = 2) (c₁ c₂ : Fin 3)
    (hinj : Function.Injective (fun v : L.submodule ↦ ![v.1 c₁, v.1 c₂]))
    {v₁ v₂ v₃ v₄ : Fin 3 → K}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hv₃ : v₃ ≠ 0) (hv₄ : v₄ ≠ 0)
    (h₁ : v₁ ∈ L.submodule) (h₂ : v₂ ∈ L.submodule)
    (h₃ : v₃ ∈ L.submodule) (h₄ : v₄ ∈ L.submodule)
    (hw₁ : ![v₁ c₁, v₁ c₂] ≠ 0) (hw₂ : ![v₂ c₁, v₂ c₂] ≠ 0)
    (hw₃ : ![v₃ c₁, v₃ c₂] ≠ 0) (hw₄ : ![v₄ c₁, v₄ c₂] ≠ 0) :
    lineCrossRatio hL (mk K v₁ hv₁) (mk K v₂ hv₂) (mk K v₃ hv₃) (mk K v₄ hv₄) =
      crossRatio (mk K ![v₁ c₁, v₁ c₂] hw₁) (mk K ![v₂ c₁, v₂ c₂] hw₂)
        (mk K ![v₃ c₁, v₃ c₂] hw₃) (mk K ![v₄ c₁, v₄ c₂] hw₄) := by
  let f : L.submodule →ₗ[K] (Fin 2 → K) :=
    { toFun := fun v ↦ ![v.1 c₁, v.1 c₂]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }
  have hfin : Module.finrank K L.submodule = Module.finrank K (Fin 2 → K) := by
    rw [hL, Module.finrank_fin_fun]
  have _ : Module.Finite K L.submodule := Module.finite_of_finrank_eq_succ hL
  let e : (Fin 2 → K) ≃ₗ[K] L.submodule := (LinearEquiv.ofBijective f
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩).symm
  have hp : ∀ {v : Fin 3 → K} (hv : v ≠ 0) (hvL : v ∈ L.submodule) (hw : ![v c₁, v c₂] ≠ 0),
      mapEquiv e.symm ((Subspace.equivProjectivizationSubmodule L).symm
        ⟨mk K v hv, (Subspace.mem_submodule_iff L hv).mp hvL⟩) = mk K ![v c₁, v c₂] hw :=
    fun hv hvL hw ↦ by
      rw [Subspace.equivProjectivizationSubmodule_symm_mk, mapEquiv_mk]
      exact (mk_eq_mk_iff' K _ _ _ hw).mpr ⟨1, by rw [one_smul]; rfl⟩
  rw [lineCrossRatio_eq_crossRatio_of_linearEquiv hL e
      ((Subspace.mem_submodule_iff L hv₁).mp h₁) ((Subspace.mem_submodule_iff L hv₂).mp h₂)
      ((Subspace.mem_submodule_iff L hv₃).mp h₃) ((Subspace.mem_submodule_iff L hv₄).mp h₄),
    hp hv₁ h₁ hw₁, hp hv₂ h₂ hw₂, hp hv₃ h₃ hw₃, hp hv₄ h₄ hw₄]

/-- Coordinate-projection injectivity criterion on `dualLine a`. -/
theorem injOn_projFinTwo_dualLine {a : ℙ K (Fin 3 → K)} {c₁ c₂ c₃ : Fin 3}
    (hc₁₂ : c₁ ≠ c₂) (hc₁ : c₁ ≠ c₃) (hc₂ : c₂ ≠ c₃)
    (hnot : mk K (Pi.single c₃ 1) (by intro h; simpa using congrFun h c₃) ∉ dualLine a) :
    Function.Injective (fun v : (dualLine a).submodule ↦ ![v.1 c₁, v.1 c₂]) := by
  intro u v huv
  have hdiff : u.1 - v.1 ∈ (dualLine a).submodule := (dualLine a).submodule.sub_mem u.2 v.2
  have h01 : (u.1 - v.1) c₁ = 0 := sub_eq_zero.mpr (by simpa using congrFun huv 0)
  have h02 : (u.1 - v.1) c₂ = 0 := sub_eq_zero.mpr (by simpa using congrFun huv 1)
  have hmul : u.1 - v.1 = ((u.1 - v.1) c₃) • Pi.single c₃ (1 : K) := by
    ext i
    have hi : i = c₁ ∨ i = c₂ ∨ i = c₃ := by
      by_contra h; push Not at h; rcases h with ⟨h1, h2, h3⟩
      have hcard : ({c₁, c₂, c₃} : Finset (Fin 3)).card = 3 := by
        simp [Finset.card_insert_of_notMem, hc₁₂, hc₁, hc₂]
      have huniv := Finset.eq_univ_of_card ({c₁, c₂, c₃} : Finset (Fin 3)) (by simpa using hcard)
      exact absurd (Finset.mem_univ i) (by rw [← huniv]; simp [h1, h2, h3])
    rcases hi with rfl | rfl | rfl <;>
      simp [h01, h02, Pi.single_eq_of_ne hc₁, Pi.single_eq_of_ne hc₂]
  by_cases hc3 : (u.1 - v.1) c₃ = 0
  · exact Subtype.ext (sub_eq_zero.mp (by rw [hmul, hc3, zero_smul]))
  · exfalso; apply hnot; rw [← Subspace.mem_submodule_iff _ _]
    have hsm := (dualLine a).submodule.smul_mem (((u.1 - v.1) c₃)⁻¹) hdiff
    nth_rw 2 [hmul] at hsm
    rwa [smul_smul, inv_mul_cancel₀ hc3, one_smul] at hsm

private lemma crossRatio_mapProjective {F : Type*} [Field F] (σ : K →+* F)
    (q₁ q₂ q₃ q₄ : ℙ K (Fin 2 → K)) :
    crossRatio (σ.mapProjective q₁) (σ.mapProjective q₂)
        (σ.mapProjective q₃) (σ.mapProjective q₄) =
      OnePoint.map σ (crossRatio q₁ q₂ q₃ q₄) := by
  classical
  induction q₁ using ind with | h v₁ hv₁ => induction q₂ using ind with | h v₂ hv₂ =>
  induction q₃ using ind with | h v₃ hv₃ => induction q₄ using ind with | h v₄ hv₄ =>
  simp only [RingHom.mapProjective_mk, crossRatio_mk]
  have hdet : ∀ x y : Fin 2 → K, detFinTwo (σ ∘ x) (σ ∘ y) = σ (detFinTwo x y) := fun x y ↦ by
    simp [detFinTwo_def]
  rw [hdet, hdet, hdet, hdet, ← map_mul σ, ← map_mul σ, map_eq_zero_iff σ σ.injective]
  split_ifs with h <;> simp [map_div₀]

/-- Functoriality of `lineCrossRatio` under field embeddings `σ : K →+* F`. -/
theorem lineCrossRatio_mapProjPoint {F : Type*} [Field F] (σ : K →+* F)
    {L : Subspace K (Fin 3 → K)} (hL : Module.finrank K L.submodule = 2)
    (hL' : Module.finrank F (mapProjLine σ L).submodule = 2) (p₁ p₂ p₃ p₄ : ℙ K (Fin 3 → K)) :
    lineCrossRatio hL' (mapProjPoint σ p₁) (mapProjPoint σ p₂)
        (mapProjPoint σ p₃) (mapProjPoint σ p₄) =
      OnePoint.map σ (lineCrossRatio hL p₁ p₂ p₃ p₄) := by
  by_cases hp : p₁ ∈ L ∧ p₂ ∈ L ∧ p₃ ∈ L ∧ p₄ ∈ L
  · rcases hp with ⟨hp₁, hp₂, hp₃, hp₄⟩
    let b := Module.finBasisOfFinrankEq K L.submodule hL
    have hli : LinearIndependent K ![(b 0).1, (b 1).1] := by
      have hcomp : (![(b 0).1, (b 1).1] : Fin 2 → Fin 3 → K) = Subtype.val ∘ b :=
        funext fun i ↦ by fin_cases i <;> rfl
      rw [hcomp]; exact b.linearIndependent.map' L.submodule.subtype (Submodule.ker_subtype _)
    have hmem : ∀ i : Fin 2, σ ∘ (b i).1 ∈ (mapProjLine σ L).submodule := fun i ↦ by
      have hi0 : (b i).1 ≠ 0 := Subtype.coe_injective.ne (b.ne_zero i)
      have hi' := (mem_mapProjLine_iff σ hL (mk K (b i).1 hi0)).mpr
        ((Subspace.mem_submodule_iff L hi0).mp (b i).2)
      rw [mapProjPoint_mk] at hi'; exact (Subspace.mem_submodule_iff (mapProjLine σ L) _).mpr hi'
    have hli_sub' : LinearIndependent F
        (![⟨σ ∘ (b 0).1, hmem 0⟩, ⟨σ ∘ (b 1).1, hmem 1⟩] : Fin 2 → (mapProjLine σ L).submodule) :=
      LinearIndependent.of_comp (mapProjLine σ L).submodule.subtype (by
        convert linearIndependent_map_ringHom σ hli using 1; ext i; fin_cases i <;> rfl)
    let b' : Module.Basis (Fin 2) F (mapProjLine σ L).submodule :=
      basisOfLinearIndependentOfCardEqFinrank hli_sub' (by rw [hL', Fintype.card_fin])
    let e := b.equivFun.symm; let e' := b'.equivFun.symm
    have hpt : ∀ (p : ℙ K (Fin 3 → K)) (hp : p ∈ L),
        mapEquiv e'.symm ((Subspace.equivProjectivizationSubmodule (mapProjLine σ L)).symm
          ⟨mapProjPoint σ p, (mem_mapProjLine_iff σ hL p).mpr hp⟩) =
        σ.mapProjective (mapEquiv e.symm
          ((Subspace.equivProjectivizationSubmodule L).symm ⟨p, hp⟩)) := fun p hp ↦ by
      induction p using ind with | h v hv =>
      have hvL : v ∈ L.submodule := (Subspace.mem_submodule_iff L hv).mpr hp
      simp only [mapProjPoint_mk, Subspace.equivProjectivizationSubmodule_symm_mk,
        mapEquiv_mk, RingHom.mapProjective_mk]
      refine (mk_eq_mk_iff' F _ _ _ _).mpr ⟨1, ?_⟩
      rw [one_smul]; apply (e'.eq_symm_apply).mpr; apply Subtype.ext
      have hv_comb : v = e.symm ⟨v, hvL⟩ 0 • (b 0).1 + e.symm ⟨v, hvL⟩ 1 • (b 1).1 := by
        have hs := (congrArg Subtype.val (b.sum_repr ⟨v, hvL⟩)).symm
        rw [Fin.sum_univ_two] at hs; exact hs
      have he' : (e' (σ ∘ e.symm ⟨v, hvL⟩)).1 =
          σ (e.symm ⟨v, hvL⟩ 0) • (σ ∘ (b 0).1) + σ (e.symm ⟨v, hvL⟩ 1) • (σ ∘ (b 1).1) := by
        simp [e', b', Fin.sum_univ_two]
      change (e' (σ ∘ e.symm ⟨v, hvL⟩)).1 = σ ∘ v
      rw [he']; conv_rhs => rw [hv_comb]
      ext j; simp [map_add, map_mul]
    rw [lineCrossRatio_eq_crossRatio_of_linearEquiv hL' e'
        ((mem_mapProjLine_iff σ hL p₁).mpr hp₁) ((mem_mapProjLine_iff σ hL p₂).mpr hp₂)
        ((mem_mapProjLine_iff σ hL p₃).mpr hp₃) ((mem_mapProjLine_iff σ hL p₄).mpr hp₄),
      hpt p₁ hp₁, hpt p₂ hp₂, hpt p₃ hp₃, hpt p₄ hp₄, crossRatio_mapProjective,
      ← lineCrossRatio_eq_crossRatio_of_linearEquiv hL e hp₁ hp₂ hp₃ hp₄]
  · have hp' : ¬ (mapProjPoint σ p₁ ∈ mapProjLine σ L ∧ mapProjPoint σ p₂ ∈ mapProjLine σ L ∧
        mapProjPoint σ p₃ ∈ mapProjLine σ L ∧ mapProjPoint σ p₄ ∈ mapProjLine σ L) := by
      simpa only [mem_mapProjLine_iff σ hL] using hp
    rw [lineCrossRatio_eq_infty_of_not_forall_mem hL hp,
      lineCrossRatio_eq_infty_of_not_forall_mem hL' hp']; rfl

/-- **Non-rationality obstruction for four collinear points**: if four points on
`L : Subspace K (Fin 3 → K)` with `p₁ ≠ p₂` have finite cross-ratio `r : K` lying outside the image
of `σ : F →+* K` (which in particular forces `p₁, p₂, p₃, p₄ ∈ L`), no `g : PGL(3, K)` maps
`{p₁, p₂, p₃, p₄}` into `Set.range (mapProjPoint σ)`. -/
theorem not_exists_pgl_smul_subset_range_mapProjPoint_of_notMem_range_lineCrossRatio
    {F : Type*} [Field F] (σ : F →+* K)
    {L : Subspace K (Fin 3 → K)} (hL : Module.finrank K L.submodule = 2)
    {p₁ p₂ p₃ p₄ : ℙ K (Fin 3 → K)} (h₁₂ : p₁ ≠ p₂)
    {r : K} (hcr : lineCrossRatio hL p₁ p₂ p₃ p₄ = (r : OnePoint K)) (hr : r ∉ Set.range σ) :
    ¬ ∃ g : PGL(3, K),
      ({g • p₁, g • p₂, g • p₃, g • p₄} : Set (ℙ K (Fin 3 → K))) ⊆ Set.range (mapProjPoint σ) := by
  have hpmem : p₁ ∈ L ∧ p₂ ∈ L ∧ p₃ ∈ L ∧ p₄ ∈ L := by
    by_contra hnot
    exact OnePoint.coe_ne_infty r
      (hcr.symm.trans (lineCrossRatio_eq_infty_of_not_forall_mem hL hnot))
  rcases hpmem with ⟨hp₁, hp₂, -, -⟩
  rintro ⟨g, hsub⟩
  have hmem : ∀ x ∈ ({g • p₁, g • p₂, g • p₃, g • p₄} : Set (ℙ K (Fin 3 → K))),
      x ∈ Set.range (mapProjPoint σ) := fun x hx ↦ hsub hx
  obtain ⟨q₁, hq₁⟩ := hmem (g • p₁) (by simp); obtain ⟨q₂, hq₂⟩ := hmem (g • p₂) (by simp)
  obtain ⟨q₃, hq₃⟩ := hmem (g • p₃) (by simp); obtain ⟨q₄, hq₄⟩ := hmem (g • p₄) (by simp)
  have hq₁₂ : q₁ ≠ q₂ := fun h ↦ h₁₂ <| (MulAction.injective g) <|
    hq₁.symm.trans ((congrArg (mapProjPoint σ) h).trans hq₂)
  let L₀ : Subspace F (Fin 3 → F) := joinLine q₁ q₂
  have hL₀ : Module.finrank F L₀.submodule = 2 := finrank_submodule_joinLine_eq_two_iff.mpr hq₁₂
  obtain ⟨a₀, ha₀⟩ := exists_dualLine_eq_of_finrank_two hL₀
  have hL₀' : Module.finrank K (mapProjLine σ L₀).submodule = 2 := by
    rw [ha₀, mapProjLine_dualLine]; exact finrank_submodule_dualLine _
  have hgL : Module.finrank K (g • L).submodule = 2 := (finrank_submodule_pgl_smul g L).trans hL
  have hline : mapProjLine σ L₀ = g • L :=
    (joinLine_eq_of_finrank_two_aux ((MulAction.injective g).ne h₁₂) hL₀'
      (hq₁ ▸ (mem_mapProjLine_iff σ hL₀ q₁).mpr (mem_joinLine_left q₁ q₂))
      (hq₂ ▸ (mem_mapProjLine_iff σ hL₀ q₂).mpr (mem_joinLine_right q₁ q₂))).symm.trans
      (joinLine_eq_of_finrank_two_aux ((MulAction.injective g).ne h₁₂) hgL
        (smul_mem_projGenLinGroup_smul_subspace_iff.mpr hp₁)
        (smul_mem_projGenLinGroup_smul_subspace_iff.mpr hp₂))
  have hcr_map := lineCrossRatio_mapProjPoint σ hL₀ hL₀' q₁ q₂ q₃ q₄
  rw [hq₁, hq₂, hq₃, hq₄, lineCrossRatio_congr hL₀' hgL hline,
    lineCrossRatio_pgl_smul hL g p₁ p₂ p₃ p₄, hcr] at hcr_map
  cases hqcr : lineCrossRatio hL₀ q₁ q₂ q₃ q₄ with
  | infty => rw [hqcr] at hcr_map; exact OnePoint.coe_ne_infty r hcr_map
  | coe t => rw [hqcr] at hcr_map; exact hr ⟨t, (OnePoint.coe_injective hcr_map).symm⟩

end LineCrossRatio

/-! ### 7. Real Projective Sylvester–Gallai -/

section SylvesterGallai

/-- **Real projective Sylvester–Gallai multiplicity bound**: every finite non-collinear subset
`S : Finset (ℙ ℝ (Fin 3 → ℝ))` determines at least `3` ordinary projective lines. -/
theorem three_le_projLineMultiplicityCount_two {S : Finset (ℙ ℝ (Fin 3 → ℝ))}
    (hnc : ¬ IsCollinear (S : Set (ℙ ℝ (Fin 3 → ℝ)))) :
    3 ≤ projLineMultiplicityCount S 2 := by
  have hmel := melchior_inequality_projPoints hnc
  have hle : ∑ k ∈ Finset.Icc 2 S.card, (3 - (k : ℤ)) * (projLineMultiplicityCount S k : ℤ) ≤
      (projLineMultiplicityCount S 2 : ℤ) :=
    (Finset.sum_le_sum (g := fun k ↦ if k = 2 then (projLineMultiplicityCount S 2 : ℤ) else 0)
      fun k hk ↦ by
        by_cases hk2 : k = 2
        · subst hk2; simp
        · simp only [hk2, ↓reduceIte]
          have hk3 : (3 : ℤ) ≤ (k : ℤ) := by have := (Finset.mem_Icc.mp hk).1; omega
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)).trans
      (by rw [Finset.sum_ite_eq']; split_ifs <;> [exact le_rfl; exact Nat.cast_nonneg _])
  omega

/-- **Real projective Sylvester–Gallai theorem**: every finite non-collinear subset
`S : Finset (ℙ ℝ (Fin 3 → ℝ))` determines a projective line `L` with `projPointCount S L = 2`. -/
theorem exists_ordinaryLine_projPoints {S : Finset (ℙ ℝ (Fin 3 → ℝ))}
    (hnc : ¬ IsCollinear (S : Set (ℙ ℝ (Fin 3 → ℝ)))) :
    ∃ L : Subspace ℝ (Fin 3 → ℝ), Module.finrank ℝ L.submodule = 2 ∧ projPointCount S L = 2 := by
  classical
  have hpos : 0 < projLineMultiplicityCount S 2 :=
    lt_of_lt_of_le (by decide) (three_le_projLineMultiplicityCount_two hnc)
  rw [projLineMultiplicityCount_def, Finset.card_pos] at hpos
  obtain ⟨L, hL⟩ := hpos; rcases Finset.mem_filter.mp hL with ⟨hdet, hcnt⟩
  rw [determinedProjLines_def, Finset.mem_image] at hdet
  rcases hdet with ⟨⟨p, q⟩, hpq, rfl⟩
  exact ⟨joinLine p q,
    finrank_submodule_joinLine_eq_two_iff.mpr (Finset.mem_offDiag.mp hpq).2.2, hcnt⟩

/-- Dual-line form of the real projective Sylvester–Gallai theorem. -/
theorem exists_dualLine_ordinary_projPoints {S : Finset (ℙ ℝ (Fin 3 → ℝ))}
    (hnc : ¬ IsCollinear (S : Set (ℙ ℝ (Fin 3 → ℝ)))) :
    ∃ a : ℙ ℝ (Fin 3 → ℝ), projPointCount S (dualLine a) = 2 := by
  obtain ⟨L, hL, hcnt⟩ := exists_ordinaryLine_projPoints hnc
  obtain ⟨a, rfl⟩ := exists_dualLine_eq_of_finrank_two hL; exact ⟨a, hcnt⟩

end SylvesterGallai

/-! ### 8. Under standard Lean axioms Positive and Negative Witnesses -/

section Witnesses

private lemma mem_dualLine_e2_of_third_zero {K : Type*} [Field K] {v : Fin 3 → K} (hv : v ≠ 0)
    (hv2 : v 2 = 0) {h2 : (![(0 : K), 0, 1] : Fin 3 → K) ≠ 0} :
    mk K v hv ∈ dualLine (mk K ![0, 0, 1] h2) := by
  rw [mem_dualLine_iff, orthogonal_mk]; simp [dotProduct, Fin.sum_univ_three, hv2]

private lemma mk_ne_of_coord_zero {K : Type*} [Field K] {u v : Fin 3 → K} {hu : u ≠ 0}
    {hv : v ≠ 0} (i j : Fin 3) (hd : u i * v j ≠ u j * v i) : mk K u hu ≠ mk K v hv := by
  intro h; obtain ⟨c, hc⟩ := (mk_eq_mk_iff' K u v hu hv).mp h
  have hi := congrFun hc i; have hj := congrFun hc j
  simp only [Pi.smul_apply, smul_eq_mul] at hi hj
  exact hd (by linear_combination -v j * hi + v i * hj)

/-- Witness 1 (`ℚ`): `stdProjectiveFrame ℚ 2` is in `3`-general position and fixed only by
`1 : PGL(3, ℚ)`, while a non-identity diagonal matrix moves its fourth point. -/
theorem inGeneralPosition_three_stdProjectiveFrame_rat :
    InGeneralPosition 3 (stdProjectiveFrame ℚ 2) ∧
      (∀ g : PGL(3, ℚ), (∀ i, g • stdProjectiveFrame ℚ 2 i = stdProjectiveFrame ℚ 2 i) →
        g = 1) ∧
      ∃ g : PGL(3, ℚ), g ≠ 1 ∧ g • stdProjectiveFrame ℚ 2 3 ≠ stdProjectiveFrame ℚ 2 3 := by
  have hgp : InGeneralPosition 3 (stdProjectiveFrame ℚ 2) :=
    isProjectiveFrame_finFour_iff_inGeneralPosition_three.mp
      (isProjectiveFrame_stdProjectiveFrame ℚ 2)
  refine ⟨hgp, fun g hg ↦ eq_one_of_smul_eq_of_inGeneralPosition_three hgp hg, ?_⟩
  let A : GL (Fin 3) ℚ := Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal ![1, 2, 1])
    (by simp [Matrix.det_diagonal, Fin.prod_univ_three])
  let g : PGL(3, ℚ) := Matrix.ProjGenLinGroup.mk A
  have hmove : g • stdProjectiveFrame ℚ 2 3 ≠ stdProjectiveFrame ℚ 2 3 := by
    rw [show (3 : Fin 4) = Fin.last 3 by rfl, stdProjectiveFrame_last, PGL.mk_smul_mk]
    intro heq; obtain ⟨c, hc⟩ := (mk_eq_mk_iff' ℚ _ _ _ _).mp heq
    have h0 : c * 1 = (Matrix.diagonal (![1, 2, 1] : Fin 3 → ℚ) *ᵥ 1) 0 := congrFun hc 0
    have h1 : c * 1 = (Matrix.diagonal (![1, 2, 1] : Fin 3 → ℚ) *ᵥ 1) 1 := congrFun hc 1
    simp only [Matrix.mulVec_diagonal, Pi.one_apply, mul_one, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1
    linarith
  exact ⟨g, fun h1 ↦ hmove (by rw [h1, one_smul]), hmove⟩

/-- Witness 2 (`ℚ`): `Frame.planarCollinearFamily` lies on `dualLine [0 : 0 : 1]`, fails
`InGeneralPosition 3`, and has `lineCrossRatio = 1 / 2`. -/
theorem not_inGeneralPosition_three_planarCollinearFamily_plane :
    let a : ℙ ℚ (Fin 3 → ℚ) := mk ℚ ![0, 0, 1] (by intro h; simpa using congrFun h 2)
    (∀ i : Fin 4, planarCollinearFamily i ∈ dualLine a) ∧
      ¬ InGeneralPosition 3 planarCollinearFamily ∧
      lineCrossRatio (finrank_submodule_dualLine a)
        (planarCollinearFamily 0) (planarCollinearFamily 1)
        (planarCollinearFamily 2) (planarCollinearFamily 3) = ((1 / 2 : ℚ) : OnePoint ℚ) := by
  rcases planarCollinearVec_def with ⟨hv0, hv1, hv2, hv3⟩
  let a : ℙ ℚ (Fin 3 → ℚ) := mk ℚ ![0, 0, 1] (by intro h; simpa using congrFun h 2)
  have hmem : ∀ i : Fin 4, planarCollinearFamily i ∈ dualLine a := fun i ↦ by
    rw [planarCollinearFamily_def]
    refine mem_dualLine_e2_of_third_zero (planarCollinearVec_ne_zero i) ?_
    fin_cases i <;> simp [hv0, hv1, hv2, hv3]
  have hnot : (mk ℚ (Pi.single 2 (1 : ℚ)) (by intro h; simpa using congrFun h 2)) ∉
      dualLine a := by
    rw [mem_dualLine_iff, orthogonal_mk]; simp [dotProduct, Fin.sum_univ_three]
  have hinj := injOn_projFinTwo_dualLine (a := a) (c₁ := 0) (c₂ := 1) (c₃ := 2)
    (by decide) (by decide) (by decide) hnot
  refine ⟨hmem, not_inGeneralPosition_three_planarCollinearFamily, ?_⟩
  have hsub : ∀ i : Fin 4, planarCollinearVec i ∈ (dualLine a).submodule := fun i ↦
    (Subspace.mem_submodule_iff (dualLine a) (planarCollinearVec_ne_zero i)).mpr
      (planarCollinearFamily_def i ▸ hmem i)
  have hcr := lineCrossRatio_proj_finTwo (finrank_submodule_dualLine a) 0 1 hinj
    (planarCollinearVec_ne_zero 0) (planarCollinearVec_ne_zero 1)
    (planarCollinearVec_ne_zero 2) (planarCollinearVec_ne_zero 3)
    (hsub 0) (hsub 1) (hsub 2) (hsub 3)
    (by intro h; simpa [hv0] using congrFun h 0) (by intro h; simpa [hv1] using congrFun h 1)
    (by intro h; simpa [hv2] using congrFun h 0) (by intro h; simpa [hv3] using congrFun h 0)
  simp only [← planarCollinearFamily_def] at hcr
  rw [hcr, crossRatio_mk_eq_coe_of_ne_zero _ _ _ _ (by
    simp [detFinTwo_def, hv0, hv1, hv2, hv3])]
  simp [detFinTwo_def, hv0, hv1, hv2, hv3]

/-- Witness 3 (`ℝ`): the four-point frame `stdProjectiveFrame ℝ 2` forms a non-collinear `4`-point
set satisfying `exists_ordinaryLine_projPoints` and `three_le_projLineMultiplicityCount_two`. -/
theorem exists_ordinaryLine_stdProjectiveFrame_real :
    ∃ S : Finset (ℙ ℝ (Fin 3 → ℝ)),
      (∀ i : Fin 4, stdProjectiveFrame ℝ 2 i ∈ S) ∧ S.card = 4 ∧
      ¬ IsCollinear (S : Set (ℙ ℝ (Fin 3 → ℝ))) ∧
      3 ≤ projLineMultiplicityCount S 2 ∧
      ∃ L : Subspace ℝ (Fin 3 → ℝ), Module.finrank ℝ L.submodule = 2 ∧ projPointCount S L = 2 := by
  classical
  let S : Finset (ℙ ℝ (Fin 3 → ℝ)) := Finset.univ.image (stdProjectiveFrame ℝ 2)
  have hgp : InGeneralPosition 3 (stdProjectiveFrame ℝ 2) :=
    isProjectiveFrame_finFour_iff_inGeneralPosition_three.mp
      (isProjectiveFrame_stdProjectiveFrame ℝ 2)
  have hinj : Function.Injective (stdProjectiveFrame ℝ 2) :=
    inGeneralPosition_two_iff_injective.mp (hgp.mono (by decide))
  have hcard : S.card = 4 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hnc : ¬ IsCollinear (S : Set (ℙ ℝ (Fin 3 → ℝ))) := fun hcol ↦ by
    have hsub : ({stdProjectiveFrame ℝ 2 0, stdProjectiveFrame ℝ 2 1,
        stdProjectiveFrame ℝ 2 2} : Set (ℙ ℝ (Fin 3 → ℝ))) ⊆ S := fun _ hx ↦ by
      rcases hx with rfl | rfl | rfl <;>
        exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    exact (inGeneralPosition_three_iff_not_collinear_triple.mp hgp).2 0 1 2
      (by decide) (by decide) (by decide) (isCollinear_subset _ _ hsub hcol)
  exact ⟨S, fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i), hcard, hnc,
    three_le_projLineMultiplicityCount_two hnc, exists_ordinaryLine_projPoints hnc⟩

/-- Witness 4 (`ℚ` / `ℝ`): four collinear points `[1:0:0], [0:1:0], [1:1:0], [√2:1:0]` in
`ℙ ℝ (Fin 3 → ℝ)` have `lineCrossRatio = √2`, obstructing `PGL(3, ℝ)` rationalization to `ℚ`. -/
theorem not_exists_pgl_smul_subset_range_rat_sqrtTwo :
    let a : ℙ ℝ (Fin 3 → ℝ) := mk ℝ ![0, 0, 1] (by intro h; simpa using congrFun h 2)
    let p₁ : ℙ ℝ (Fin 3 → ℝ) := mk ℝ ![1, 0, 0] (by intro h; simpa using congrFun h 0)
    let p₂ : ℙ ℝ (Fin 3 → ℝ) := mk ℝ ![0, 1, 0] (by intro h; simpa using congrFun h 1)
    let p₃ : ℙ ℝ (Fin 3 → ℝ) := mk ℝ ![1, 1, 0] (by intro h; simpa using congrFun h 0)
    let p₄ : ℙ ℝ (Fin 3 → ℝ) :=
      mk ℝ ![Real.sqrt 2, 1, 0] (by intro h; simpa using congrFun h 1)
    p₁ ∈ dualLine a ∧ p₂ ∈ dualLine a ∧ p₃ ∈ dualLine a ∧ p₄ ∈ dualLine a ∧
      lineCrossRatio (finrank_submodule_dualLine a) p₁ p₂ p₃ p₄ =
        ((Real.sqrt 2 : ℝ) : OnePoint ℝ) ∧
      ¬ ∃ g : PGL(3, ℝ),
        ({g • p₁, g • p₂, g • p₃, g • p₄} : Set (ℙ ℝ (Fin 3 → ℝ))) ⊆
          Set.range (mapProjPoint (algebraMap ℚ ℝ)) := by
  have h2 : (![(0 : ℝ), 0, 1] : Fin 3 → ℝ) ≠ 0 := by intro h; simpa using congrFun h 2
  let a : ℙ ℝ (Fin 3 → ℝ) := mk ℝ ![0, 0, 1] h2
  have hv₁ : (![(1 : ℝ), 0, 0] : Fin 3 → ℝ) ≠ 0 := by intro h; simpa using congrFun h 0
  have hv₂ : (![(0 : ℝ), 1, 0] : Fin 3 → ℝ) ≠ 0 := by intro h; simpa using congrFun h 1
  have hv₃ : (![(1 : ℝ), 1, 0] : Fin 3 → ℝ) ≠ 0 := by intro h; simpa using congrFun h 0
  have hv₄ : (![Real.sqrt 2, 1, 0] : Fin 3 → ℝ) ≠ 0 := by intro h; simpa using congrFun h 1
  let p₁ := mk ℝ ![1, 0, 0] hv₁; let p₂ := mk ℝ ![0, 1, 0] hv₂
  let p₃ := mk ℝ ![1, 1, 0] hv₃; let p₄ := mk ℝ ![Real.sqrt 2, 1, 0] hv₄
  have hp₁ : p₁ ∈ dualLine a := mem_dualLine_e2_of_third_zero hv₁ rfl
  have hp₂ : p₂ ∈ dualLine a := mem_dualLine_e2_of_third_zero hv₂ rfl
  have hp₃ : p₃ ∈ dualLine a := mem_dualLine_e2_of_third_zero hv₃ rfl
  have hp₄ : p₄ ∈ dualLine a := mem_dualLine_e2_of_third_zero hv₄ rfl
  have hnot : (mk ℝ (Pi.single 2 (1 : ℝ)) (by intro h; simpa using congrFun h 2)) ∉
      dualLine a := by
    rw [mem_dualLine_iff, orthogonal_mk]; simp [dotProduct, Fin.sum_univ_three]
  have hinj := injOn_projFinTwo_dualLine (a := a) (c₁ := 0) (c₂ := 1) (c₃ := 2)
    (by decide) (by decide) (by decide) hnot
  have hcr : lineCrossRatio (finrank_submodule_dualLine a) p₁ p₂ p₃ p₄ =
      ((Real.sqrt 2 : ℝ) : OnePoint ℝ) := by
    rw [lineCrossRatio_proj_finTwo (finrank_submodule_dualLine a) 0 1 hinj hv₁ hv₂ hv₃ hv₄
      ((Subspace.mem_submodule_iff (dualLine a) hv₁).mpr hp₁)
      ((Subspace.mem_submodule_iff (dualLine a) hv₂).mpr hp₂)
      ((Subspace.mem_submodule_iff (dualLine a) hv₃).mpr hp₃)
      ((Subspace.mem_submodule_iff (dualLine a) hv₄).mpr hp₄)
      (by intro h; simpa using congrFun h 0) (by intro h; simpa using congrFun h 1)
      (by intro h; simpa using congrFun h 0) (by intro h; simpa using congrFun h 1),
      crossRatio_mk_eq_coe_of_ne_zero _ _ _ _ (by simp [detFinTwo_def])]
    simp [detFinTwo_def]
  have hirr : Real.sqrt 2 ∉ Set.range (algebraMap ℚ ℝ) :=
    fun ⟨q, hq⟩ ↦ irrational_sqrt_two ⟨q, hq⟩
  exact ⟨hp₁, hp₂, hp₃, hp₄, hcr,
    not_exists_pgl_smul_subset_range_mapProjPoint_of_notMem_range_lineCrossRatio
      (algebraMap ℚ ℝ) (finrank_submodule_dualLine a)
      (mk_ne_of_coord_zero 0 1 (by norm_num)) hcr hirr⟩

/-- Witness 5 (`ZMod 2`, characteristic-zero sharpness of Sylvester–Gallai): the 7-point Fano
plane in `ℙ (ZMod 2) (Fin 3 → ZMod 2)` is non-collinear, yet every line has `3` points
(`projLineMultiplicityCount S 2 = 0`). -/
theorem not_exists_ordinaryLine_fano_zmodTwo :
    ∃ S : Finset (ℙ (ZMod 2) (Fin 3 → ZMod 2)),
      (∀ p : ℙ (ZMod 2) (Fin 3 → ZMod 2), p ∈ S) ∧ S.card = 7 ∧
      ¬ IsCollinear (S : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2))) ∧
      (∀ L : Subspace (ZMod 2) (Fin 3 → ZMod 2),
        Module.finrank (ZMod 2) L.submodule = 2 → projPointCount S L = 3) ∧
      projLineMultiplicityCount S 2 = 0 ∧
      ¬ ∃ L : Subspace (ZMod 2) (Fin 3 → ZMod 2),
        Module.finrank (ZMod 2) L.submodule = 2 ∧ projPointCount S L = 2 := by
  classical
  have _ : Fintype (ℙ (ZMod 2) (Fin 3 → ZMod 2)) := Fintype.ofFinite _
  let S : Finset (ℙ (ZMod 2) (Fin 3 → ZMod 2)) := Finset.univ
  have hcardS : S.card = 7 := by
    have hmul := sub_one_mul_card_eq_pow_finrank_sub_one (F := ZMod 2) (V := Fin 3 → ZMod 2)
    rw [show Nat.card (ZMod 2) = 2 by simp, Module.finrank_fin_fun] at hmul
    rw [Finset.card_univ, Fintype.card_eq_nat_card]; omega
  have hnc : ¬ IsCollinear (S : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2))) := fun hcol ↦ by
    have hgp := isProjectiveFrame_finFour_iff_inGeneralPosition_three.mp
      (isProjectiveFrame_stdProjectiveFrame (ZMod 2) 2)
    exact (inGeneralPosition_three_iff_not_collinear_triple.mp hgp).2 0 1 2
      (by decide) (by decide) (by decide)
      (isCollinear_subset _ _ (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) hcol)
  have hcnt : ∀ L : Subspace (ZMod 2) (Fin 3 → ZMod 2),
      Module.finrank (ZMod 2) L.submodule = 2 → projPointCount S L = 3 := fun L hL ↦ by
    have hmul := Subspace.sub_one_mul_card_eq_pow_finrank_sub_one
      (F := ZMod 2) (V := Fin 3 → ZMod 2) L
    have hcardZ : Nat.card (ZMod 2) = 2 := by simp
    rw [hcardZ, hL] at hmul
    have hcardL : Nat.card (L : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2))) = 3 := by omega
    rw [projPointCount_def, show (S.filter fun p ↦ p ∈ L).card =
        Nat.card (L : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2))) from by
      rw [← Fintype.card_subtype, Fintype.card_eq_nat_card]
      exact Nat.card_congr
        ⟨fun p ↦ ⟨p.1, p.2⟩, fun p ↦ ⟨p.1, p.2⟩,
         fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩, hcardL]
  have ht2 : projLineMultiplicityCount S 2 = 0 := by
    rw [projLineMultiplicityCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro L hdet; rw [determinedProjLines_def, Finset.mem_image] at hdet
    rcases hdet with ⟨⟨p, q⟩, hpq, rfl⟩
    have h3 := hcnt (joinLine p q)
      (finrank_submodule_joinLine_eq_two_iff.mpr (Finset.mem_offDiag.mp hpq).2.2)
    intro h2; exact absurd (h3.symm.trans h2) (by decide)
  refine ⟨S, fun _ ↦ Finset.mem_univ _, hcardS, hnc, hcnt, ht2, fun ⟨L, hL, h2⟩ ↦ ?_⟩
  have h3 := hcnt L hL; omega

end Witnesses

end Projectivization
