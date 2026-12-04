module

public import TauCeti.Geometry.Manifold.Gluing.Basic
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
public import TauCeti.Geometry.Manifold.Instances.Projectivization

import TauCeti.Geometry.Manifold.Connected
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Instances.OnePoint.Projectivization

/-!
# Simultaneous Point Blow-Ups of the Complex Projective Plane

This file constructs the choice-free simultaneous blow-up `AlgebraicGeometry.ComplexPlaneBlowup pts`
of `ℙ ℂ (Fin 3 → ℂ)` at an injective configuration `pts : Fin r ↪ ℙ ℂ (Fin 3 → ℂ)` of `r` points
as the closed dual-pencil incidence locus inside `ℙ ℂ (Fin 3 → ℂ) × (Fin r → ℙ ℂ (Fin 3 → ℂ))`,
and equips it with its canonical two-dimensional complex analytic manifold structure.

## Main declarations

* `AlgebraicGeometry.projDot`, `AlgebraicGeometry.projContragredient`,
  `AlgebraicGeometry.projOrthogonal`, `AlgebraicGeometry.projCross`,
  `AlgebraicGeometry.projJoiningLine`: projective dot-product incidence, contragredient action,
  cross product, and holomorphic dual joining line (`AlgebraicGeometry.contMDiffOn_projJoiningLine`,
  `AlgebraicGeometry.contMDiffAt_projJoiningLine`).
* `AlgebraicGeometry.existsUnique_linearEquiv_comp_eq_of_ker_eq`,
  `AlgebraicGeometry.det2_apply_eq_zero_iff`: canonical `GL_2(ℂ)` transition between surjective
  quotient projections `ℂ³ →ₗ[ℂ] ℂ²` with equal kernel and `2 × 2` determinant invariance.
* `AlgebraicGeometry.ComplexPlaneBlowup`, `AlgebraicGeometry.ComplexPlaneBlowup.blowdown`,
  `AlgebraicGeometry.ComplexPlaneBlowup.blowupLine`, `AlgebraicGeometry.exceptionalCurve`:
  simultaneous blow-up carrier, projections, exceptional fibers, and topological instances.
* `AlgebraicGeometry.blowupComplementOpens`, `AlgebraicGeometry.liftFromComplement`,
  `AlgebraicGeometry.IsCenteredFrameAt`, `AlgebraicGeometry.framedChartDomain`,
  `AlgebraicGeometry.framedBlowupChartMap`, `AlgebraicGeometry.framedBlowupPartialDiffeomorph`:
  open complement embedding, local blow-up charts in any centered frame at `pts i`, and complex
  manifold instances (`ChartedSpace`, `IsManifold`).
* `AlgebraicGeometry.contMDiff_blowdown`, `AlgebraicGeometry.surjective_blowdown`,
  `AlgebraicGeometry.isProperMap_blowdown`, `AlgebraicGeometry.contMDiff_blowupLine`,
  `AlgebraicGeometry.complexPlaneBlowupEmptyDiffeomorph`, `AlgebraicGeometry.exceptionalCurveMap`,
  `AlgebraicGeometry.complexPlaneBlowupPerm`, `AlgebraicGeometry.complexPlaneBlowupLinear`:
  global morphisms, holomorphic exceptional-curve embeddings, and `S_r` / `GL_3(ℂ)` functoriality.
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold OnePoint LinearAlgebra.Projectivization

namespace AlgebraicGeometry

local notation "ℂ²" => Fin 2 → ℂ
local notation "ℂ³" => Fin 3 → ℂ
local notation "ℙ²" => ℙ ℂ (Fin 3 → ℂ)
local notation "𝓘₂" => 𝓘(ℂ, Fin 2 → ℂ)

/-! ### 1. Projective Point-Hyperplane Incidence, Cross Product, and Joining Lines -/

/-- Standard symmetric bilinear dot product `v 0 * w 0 + v 1 * w 1 + v 2 * w 2` on `Fin 3 → ℂ`. -/
@[expose] noncomputable def projDot (v w : ℂ³) : ℂ := v 0 * w 0 + v 1 * w 1 + v 2 * w 2
theorem projDot_def (v w : ℂ³) : projDot v w = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := rfl
/-- Symmetry of `projDot`. -/
theorem projDot_comm (v w : ℂ³) : projDot v w = projDot w v := by simp only [projDot]; ring
@[simp, grind =] theorem projDot_zero_left (w : ℂ³) : projDot 0 w = 0 := by simp [projDot]
@[simp, grind =] theorem projDot_zero_right (v : ℂ³) : projDot v 0 = 0 := by simp [projDot]

private noncomputable def projTranspose (f : ℂ³ →ₗ[ℂ] ℂ³) : ℂ³ →ₗ[ℂ] ℂ³ where
  toFun w i := projDot (f (Pi.single i 1)) w
  map_add' _ _ := by funext i; simp only [projDot, Pi.add_apply]; ring
  map_smul' _ _ := by
    funext i; simp only [projDot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
private lemma projDot_apply_left_eq_projTranspose (f : ℂ³ →ₗ[ℂ] ℂ³) (v w : ℂ³) :
    projDot (f v) w = projDot v (projTranspose f w) := by
  conv_lhs => rw [show v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 + v 2 • Pi.single 2 1 from
    by funext i; fin_cases i <;> simp]
  simp only [map_add, map_smul, projTranspose, LinearMap.coe_mk, AddHom.coe_mk, projDot,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
private lemma eq_of_forall_projDot_eq {u w : ℂ³} (h : ∀ v : ℂ³, projDot v u = projDot v w) :
    u = w := by
  funext i; have hi := h (Pi.single i 1); fin_cases i <;> simpa [projDot] using hi

/-- Contragredient linear equivalence `(A⁻¹)ᵀ` on `Fin 3 → ℂ`, characterized by
`projDot (A v) (projContragredient A w) = projDot v w`. -/
noncomputable def projContragredient (A : ℂ³ ≃ₗ[ℂ] ℂ³) : ℂ³ ≃ₗ[ℂ] ℂ³ where
  toLinearMap := projTranspose A.symm.toLinearMap
  invFun := projTranspose A.toLinearMap
  left_inv w := eq_of_forall_projDot_eq fun v ↦ by
    change projDot v (projTranspose A.toLinearMap (projTranspose A.symm.toLinearMap w)) = _
    rw [← projDot_apply_left_eq_projTranspose, ← projDot_apply_left_eq_projTranspose]; simp
  right_inv w := eq_of_forall_projDot_eq fun v ↦ by
    change projDot v (projTranspose A.symm.toLinearMap (projTranspose A.toLinearMap w)) = _
    rw [← projDot_apply_left_eq_projTranspose, ← projDot_apply_left_eq_projTranspose]; simp

@[simp, grind =] theorem projContragredient_apply (A : ℂ³ ≃ₗ[ℂ] ℂ³) (w : ℂ³) (i : Fin 3) :
    projContragredient A w i = projDot (A.symm (Pi.single i 1)) w := by rfl
@[simp, grind =] theorem projContragredient_symm (A : ℂ³ ≃ₗ[ℂ] ℂ³) :
    (projContragredient A).symm = projContragredient A.symm := by rfl
@[simp, grind =] theorem projDot_apply_projContragredient (A : ℂ³ ≃ₗ[ℂ] ℂ³) (v w : ℂ³) :
    projDot (A v) (projContragredient A w) = projDot v w := by
  change projDot (A v) (projTranspose A.symm.toLinearMap w) = projDot v w
  rw [← projDot_apply_left_eq_projTranspose]; simp

/-- Projective point-hyperplane incidence on `ℙ ℂ (Fin 3 → ℂ)`: `projDot p.rep L.rep = 0`. -/
@[expose] def projOrthogonal (p L : ℙ²) : Prop := projDot p.rep L.rep = 0
theorem projOrthogonal_def (p L : ℙ²) : projOrthogonal p L ↔ projDot p.rep L.rep = 0 := Iff.rfl

@[simp, grind =] theorem projOrthogonal_mk_iff {v w : ℂ³} (hv : v ≠ 0) (hw : w ≠ 0) :
    projOrthogonal (Projectivization.mk ℂ v hv) (Projectivization.mk ℂ w hw) ↔ projDot v w = 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  obtain ⟨b, hb⟩ := Projectivization.exists_smul_eq_mk_rep ℂ w hw
  have hmul : projDot (Projectivization.mk ℂ v hv).rep (Projectivization.mk ℂ w hw).rep =
      (a : ℂ) * (b : ℂ) * projDot v w := by
    rw [← ha, ← hb, Units.smul_def, Units.smul_def]
    simp only [projDot, Pi.smul_apply, smul_eq_mul]; ring
  rw [projOrthogonal_def, hmul, mul_eq_zero, mul_eq_zero]; simp [a.ne_zero, b.ne_zero]

/-- Symmetry of projective point-hyperplane incidence. -/
theorem projOrthogonal_comm {p L : ℙ²} : projOrthogonal p L ↔ projOrthogonal L p := by
  rw [projOrthogonal_def, projOrthogonal_def, projDot_comm]
@[simp, grind =] theorem projOrthogonal_map_projContragredient_iff (A : ℂ³ ≃ₗ[ℂ] ℂ³) (p L : ℙ²) :
    projOrthogonal (Projectivization.map A.toLinearMap A.injective p)
      (Projectivization.map (projContragredient A).toLinearMap (projContragredient A).injective L) ↔
      projOrthogonal p L := by
  induction p using Projectivization.ind with | h v hv =>
  induction L using Projectivization.ind with | h w hw => simp [Projectivization.map_mk]

/-- The incidence locus `{q : ℙ²(ℂ) × ℙ²(ℂ) | projOrthogonal q.1 q.2}` is closed. -/
theorem isClosed_projOrthogonal : IsClosed {q : ℙ² × ℙ² | projOrthogonal q.1 q.2} := by
  let V0 := {v : ℂ³ // v ≠ 0}
  have : Nonempty V0 := ⟨⟨![1, 0, 0], by simp⟩⟩
  have hq : IsOpenQuotientMap (Prod.map (Projectivization.mk' ℂ (V := ℂ³))
      (Projectivization.mk' ℂ (V := ℂ³))) :=
    isOpenQuotientMap_prodMap_iff.mpr
      ⟨Projectivization.isOpenQuotientMap_mk', Projectivization.isOpenQuotientMap_mk'⟩
  rw [← hq.isQuotientMap.isClosed_preimage, show Prod.map (Projectivization.mk' ℂ)
      (Projectivization.mk' ℂ) ⁻¹' {q | projOrthogonal q.1 q.2} =
      {vw : V0 × V0 | projDot vw.1.1 vw.2.1 = 0} from by
    ext ⟨v, w⟩; simp [Projectivization.mk'_eq_mk]; rfl]
  have hv (i : Fin 3) : Continuous (fun vw : V0 × V0 ↦ vw.1.1 i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
  have hw (i : Fin 3) : Continuous (fun vw : V0 × V0 ↦ vw.2.1 i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  exact isClosed_eq ((((hv 0).mul (hw 0)).add ((hv 1).mul (hw 1))).add ((hv 2).mul (hw 2)))
    continuous_const

/-- Standard three-dimensional cross product on `Fin 3 → ℂ`. -/
@[expose] noncomputable def projCross (v w : ℂ³) : ℂ³ :=
  ![v 1 * w 2 - v 2 * w 1, v 2 * w 0 - v 0 * w 2, v 0 * w 1 - v 1 * w 0]

theorem projCross_def (v w : ℂ³) :
    projCross v w = ![v 1 * w 2 - v 2 * w 1, v 2 * w 0 - v 0 * w 2, v 0 * w 1 - v 1 * w 0] := rfl

@[simp, grind =] theorem projDot_left_projCross (v w : ℂ³) : projDot v (projCross v w) = 0 := by
  simp only [projDot, projCross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

@[simp, grind =] theorem projDot_right_projCross (v w : ℂ³) : projDot w (projCross v w) = 0 := by
  simp only [projDot, projCross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

private lemma projCross_projCross (u v w : ℂ³) :
    projCross u (projCross v w) = projDot w u • v - projDot v u • w := by
  funext i; fin_cases i <;> simp [projCross, projDot] <;> ring

/-- Two nonzero vectors spanning distinct points in `ℙ ℂ (Fin 3 → ℂ)` have nonzero cross product. -/
theorem projCross_ne_zero_of_mk_ne {v w : ℂ³} (hv : v ≠ 0) (hw : w ≠ 0)
    (hne : Projectivization.mk ℂ v hv ≠ Projectivization.mk ℂ w hw) : projCross v w ≠ 0 := by
  intro hzero
  have h0 : v 1 * w 2 - v 2 * w 1 = 0 := by simpa [projCross] using congrFun hzero 0
  have h1 : v 2 * w 0 - v 0 * w 2 = 0 := by simpa [projCross] using congrFun hzero 1
  have h2 : v 0 * w 1 - v 1 * w 0 = 0 := by simpa [projCross] using congrFun hzero 2
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  have hvw : v = (v i / w i) • w := by
    funext j; simp only [Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;>
      simp_all only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk] <;>
      first | exact (div_mul_cancel₀ _ hi).symm
            | (rw [div_mul_eq_mul_div, eq_div_iff hi]; first
                | linear_combination h0 | linear_combination -h0
                | linear_combination h1 | linear_combination -h1
                | linear_combination h2 | linear_combination -h2)
  exact hne ((Projectivization.mk_eq_mk_iff' ℂ v w hv hw).mpr ⟨v i / w i, hvw.symm⟩)

private lemma rep_projCross_ne_zero {p q : ℙ²} (hpq : p ≠ q) : projCross p.rep q.rep ≠ 0 :=
  projCross_ne_zero_of_mk_ne p.rep_ne_zero q.rep_ne_zero
    (by rwa [Projectivization.mk_rep, Projectivization.mk_rep])

/-- The unique dual projective line in `ℙ ℂ (Fin 3 → ℂ)` joining two distinct points `p` and `q`. -/
noncomputable def projJoiningLine (p q : ℙ²) (hpq : p ≠ q) : ℙ² :=
  Projectivization.mk ℂ (projCross p.rep q.rep) (rep_projCross_ne_zero hpq)
theorem projJoiningLine_def (p q : ℙ²) (hpq : p ≠ q) :
    projJoiningLine p q hpq = Projectivization.mk ℂ (projCross p.rep q.rep)
      (projCross_ne_zero_of_mk_ne p.rep_ne_zero q.rep_ne_zero
        (by rwa [Projectivization.mk_rep, Projectivization.mk_rep])) := by rfl

@[simp, grind =] theorem projJoiningLine_mk {v w : ℂ³} (hv : v ≠ 0) (hw : w ≠ 0)
    (hpq : Projectivization.mk ℂ v hv ≠ Projectivization.mk ℂ w hw) :
    projJoiningLine (Projectivization.mk ℂ v hv) (Projectivization.mk ℂ w hw) hpq =
      Projectivization.mk ℂ (projCross v w) (projCross_ne_zero_of_mk_ne hv hw hpq) := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  obtain ⟨b, hb⟩ := Projectivization.exists_smul_eq_mk_rep ℂ w hw
  rw [projJoiningLine_def]; refine (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨a * b, ?_⟩
  rw [← ha, ← hb]; funext i; fin_cases i <;> simp [projCross, Units.smul_def] <;> ring

@[simp] theorem projOrthogonal_left_projJoiningLine (p q : ℙ²) (hpq : p ≠ q) :
    projOrthogonal p (projJoiningLine p q hpq) := by
  have h : projOrthogonal (Projectivization.mk ℂ p.rep p.rep_ne_zero) (projJoiningLine p q hpq) :=
    by rw [projJoiningLine_def, projOrthogonal_mk_iff]; exact projDot_left_projCross p.rep q.rep
  rwa [p.mk_rep] at h
@[simp] theorem projOrthogonal_right_projJoiningLine (p q : ℙ²) (hpq : p ≠ q) :
    projOrthogonal q (projJoiningLine p q hpq) := by
  have h : projOrthogonal (Projectivization.mk ℂ q.rep q.rep_ne_zero) (projJoiningLine p q hpq) :=
    by rw [projJoiningLine_def, projOrthogonal_mk_iff]; exact projDot_right_projCross p.rep q.rep
  rwa [q.mk_rep] at h

/-- Symmetry of `projJoiningLine`. -/
theorem projJoiningLine_comm (p q : ℙ²) (hpq : p ≠ q) :
    projJoiningLine p q hpq = projJoiningLine q p hpq.symm :=
  (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
    ⟨-1, by funext i; fin_cases i <;> simp [projCross] <;> ring⟩

/-- Any dual line orthogonal to two distinct points `p ≠ q` equals `projJoiningLine p q hpq`. -/
theorem eq_projJoiningLine_of_projOrthogonal {p q L : ℙ²} (hpq : p ≠ q)
    (hp : projOrthogonal p L) (hq : projOrthogonal q L) : L = projJoiningLine p q hpq := by
  rw [projJoiningLine_def, ← L.mk_rep]; by_contra hne
  apply projCross_ne_zero_of_mk_ne L.rep_ne_zero (rep_projCross_ne_zero hpq) hne
  rw [projCross_projCross, hq, hp, zero_smul, zero_smul, sub_zero]

/-- Two distinct points `p ≠ q` in `ℙ ℂ (Fin 3 → ℂ)` determine a unique dual line through both. -/
theorem existsUnique_projOrthogonal {p q : ℙ²} (hpq : p ≠ q) :
    ∃! L : ℙ², projOrthogonal p L ∧ projOrthogonal q L :=
  ⟨projJoiningLine p q hpq,
    ⟨projOrthogonal_left_projJoiningLine p q hpq, projOrthogonal_right_projJoiningLine p q hpq⟩,
    fun _ hL ↦ eq_projJoiningLine_of_projOrthogonal hpq hL.1 hL.2⟩

private lemma contMDiffAt_mk_of_eventually {k : ℕ} {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace H] {I : ModelWithCorners ℂ E H} [TopologicalSpace M]
    [ChartedSpace H M] {n : ℕ∞ω} {F : M → Fin (k + 1) → ℂ} {g : M → ℙ ℂ (Fin (k + 1) → ℂ)} {x : M}
    (hF : ContMDiffAt I 𝓘(ℂ, Fin (k + 1) → ℂ) n F x) (hx : F x ≠ 0)
    (hfg : ∀ᶠ y in 𝓝 x, ∃ hy : F y ≠ 0, g y = Projectivization.mk ℂ (F y) hy) :
    ContMDiffAt I 𝓘(ℂ, Fin k → ℂ) n g x := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  have hc (a : Fin (k + 1)) : ContMDiffAt I 𝓘(ℂ) n (fun y ↦ F y a) x :=
    ((ContinuousLinearMap.proj a : (Fin (k + 1) → ℂ) →L[ℂ] ℂ).contDiff.contMDiff.contMDiffAt).comp
      x hF
  have hR : ContMDiffAt I 𝓘(ℂ, Fin k → ℂ) n (fun y a ↦ F y (j.succAbove a) / F y j) x :=
    contMDiffAt_pi_module_iff.mpr fun a ↦ by
      have hdiv : ContDiffAt ℂ n (fun p : ℂ × ℂ ↦ p.1 / p.2) (F x (j.succAbove a), F x j) :=
        contDiffAt_fst.div contDiffAt_snd hj
      exact hdiv.contMDiffAt.comp x ((hc (j.succAbove a)).prodMk_space (hc j))
  refine (((Projectivization.contMDiff_affineChart_symm j n).contMDiffAt).comp x
    hR).congr_of_eventuallyEq ?_
  filter_upwards [Filter.inter_mem hfg
    ((hc j).continuousAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hj))]
    with y ⟨⟨hy_ne, hgy⟩, hyj⟩
  have hmk := Projectivization.affineChart_mk j (hv := hy_ne)
  simp only [Function.comp_apply, hgy, ← hmk]
  exact ((Projectivization.affineChart j).left_inv
    (by rw [Projectivization.affineChart_source, Projectivization.mk_mem_affineOpen_iff];
        exact hyj)).symm

private lemma mk_insertNth_affineChart {m : ℕ} {i : Fin (m + 1)} {y : ℙ ℂ (Fin (m + 1) → ℂ)}
    (hy : y ∈ Projectivization.affineOpen i) :
    Projectivization.mk ℂ (Fin.insertNth (α := fun _ ↦ ℂ) i 1 (Projectivization.affineChart i y))
      (Fin.insertNth_one_ne_zero i _) = y := by
  rw [← Projectivization.affineChart_symm_apply]
  exact (Projectivization.affineChart i).left_inv (by rwa [Projectivization.affineChart_source])

private lemma contMDiff_projectivizationMap {m k : ℕ} {n : ℕ∞ω}
    (f : (Fin (m + 1) → ℂ) →ₗ[ℂ] (Fin (k + 1) → ℂ)) (hf : Function.Injective f) :
    ContMDiff 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin k → ℂ) n (Projectivization.map f hf) := fun x ↦ by
  obtain ⟨i, hi⟩ := Projectivization.exists_mem_affineOpen x
  let G : (Fin m → ℂ) → Fin (k + 1) → ℂ := fun z ↦ f (Fin.insertNth (α := fun _ ↦ ℂ) i 1 z)
  have hG : ContMDiff 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin (k + 1) → ℂ) n G :=
    (f.toContinuousLinearMap.contDiff.comp
      ((contDiff_const (c := (1 : ℂ))).finInsertNth (F := fun _ ↦ ℂ) i contDiff_id)).contMDiff
  have hci := (Projectivization.contMDiffOn_affineChart i n).contMDiffAt
    ((Projectivization.isOpen_affineOpen i).mem_nhds hi)
  refine contMDiffAt_mk_of_eventually (F := G ∘ Projectivization.affineChart i)
    (hG.contMDiffAt.comp x hci) ((map_ne_zero_iff f hf).mpr (Fin.insertNth_one_ne_zero i _)) ?_
  filter_upwards [(Projectivization.isOpen_affineOpen i).mem_nhds hi] with y hy
  refine ⟨(map_ne_zero_iff f hf).mpr (Fin.insertNth_one_ne_zero i _), ?_⟩
  conv_lhs => rw [← mk_insertNth_affineChart hy]
  simp [Projectivization.map_mk, G]

private lemma projectivization_map_symm_apply (A : ℂ³ ≃ₗ[ℂ] ℂ³) (x : ℙ²) :
    Projectivization.map A.symm.toLinearMap A.symm.injective
      (Projectivization.map A.toLinearMap A.injective x) = x := by
  induction x using Projectivization.ind with | h v hv => simp [Projectivization.map_mk]

private lemma projectivization_map_apply_symm (A : ℂ³ ≃ₗ[ℂ] ℂ³) (x : ℙ²) :
    Projectivization.map A.toLinearMap A.injective
      (Projectivization.map A.symm.toLinearMap A.symm.injective x) = x := by
  induction x using Projectivization.ind with | h v hv => simp [Projectivization.map_mk]

/-- Totalized version of `projJoiningLine p` on `ℙ ℂ (Fin 3 → ℂ)`, agreeing with
`projJoiningLine p q hpq` for `q ≠ p` and returning `p` at `q = p`. -/
noncomputable def projJoiningLineOn (p q : ℙ²) : ℙ² := by
  classical exact if h : p ≠ q then projJoiningLine p q h else p

@[simp, grind =] theorem projJoiningLineOn_of_ne {p q : ℙ²} (hpq : p ≠ q) :
    projJoiningLineOn p q = projJoiningLine p q hpq := by
  unfold projJoiningLineOn; split_ifs; rfl

/-- Pointwise holomorphicity of `projJoiningLineOn p` at any `q ≠ p`. -/
theorem contMDiffAt_projJoiningLine {p q : ℙ²} (hpq : p ≠ q) :
    ContMDiffAt 𝓘₂ 𝓘₂ ω (projJoiningLineOn p) q := by
  obtain ⟨i, hi⟩ := Projectivization.exists_mem_affineOpen q
  let crossCLM : ℂ³ →L[ℂ] ℂ³ := LinearMap.toContinuousLinearMap
    { toFun := projCross p.rep
      map_add' := fun _ _ ↦ by funext a; fin_cases a <;> simp [projCross] <;> ring
      map_smul' := fun _ _ ↦ by
        funext a; fin_cases a <;> simp [projCross, RingHom.id_apply] <;> ring }
  let G : ℂ² → ℂ³ := fun z ↦ crossCLM (Fin.insertNth (α := fun _ ↦ ℂ) i 1 z)
  have hG : ContMDiff 𝓘₂ 𝓘(ℂ, ℂ³) ω G := (crossCLM.contDiff.comp
    ((contDiff_const (c := (1 : ℂ))).finInsertNth (F := fun _ ↦ ℂ) i contDiff_id)).contMDiff
  have hci := (Projectivization.contMDiffOn_affineChart i ω).contMDiffAt
    ((Projectivization.isOpen_affineOpen i).mem_nhds hi)
  have hne_G {y} (hy : y ∈ Projectivization.affineOpen i) (hyp : p ≠ y) :
      G (Projectivization.affineChart i y) ≠ 0 :=
    projCross_ne_zero_of_mk_ne p.rep_ne_zero _
      (by rw [p.mk_rep, mk_insertNth_affineChart hy]; exact hyp)
  refine contMDiffAt_mk_of_eventually (F := G ∘ Projectivization.affineChart i)
    (hG.contMDiffAt.comp q hci) (hne_G hi hpq) ?_
  filter_upwards [Filter.inter_mem ((Projectivization.isOpen_affineOpen i).mem_nhds hi)
    (isOpen_compl_singleton.mem_nhds hpq.symm)] with y ⟨hy, hyp⟩
  refine ⟨hne_G hy (Ne.symm hyp), (projJoiningLineOn_of_ne (Ne.symm hyp)).trans ?_⟩
  let w := Fin.insertNth (α := fun _ ↦ ℂ) i 1 (Projectivization.affineChart i y)
  have hne' : Projectivization.mk ℂ p.rep p.rep_ne_zero ≠
      Projectivization.mk ℂ w (Fin.insertNth_one_ne_zero i _) := by
    rw [p.mk_rep, mk_insertNth_affineChart hy]; exact Ne.symm hyp
  refine (?_ : projJoiningLine p y (Ne.symm hyp) =
    projJoiningLine (Projectivization.mk ℂ p.rep p.rep_ne_zero)
      (Projectivization.mk ℂ w (Fin.insertNth_one_ne_zero i _)) hne').trans
    (projJoiningLine_mk p.rep_ne_zero _ hne')
  congr 1 <;> [exact p.mk_rep.symm; exact (mk_insertNth_affineChart hy).symm]

/-- Sending `q ≠ p` to `projJoiningLineOn p q` is holomorphic on `{p}ᶜ`. -/
theorem contMDiffOn_projJoiningLine (p : ℙ²) : ContMDiffOn 𝓘₂ 𝓘₂ ω (projJoiningLineOn p) {p}ᶜ :=
  fun _ hq ↦ (contMDiffAt_projJoiningLine (Ne.symm hq)).contMDiffWithinAt

private lemma contMDiff_projJoiningLine_comp {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace H] {I : ModelWithCorners ℂ E H} [TopologicalSpace M]
    [ChartedSpace H M] {n : ℕ∞ω} {p : ℙ²} {f : M → ℙ²}
    (hf : ContMDiff I 𝓘₂ n f) (hne : ∀ y, p ≠ f y) :
    ContMDiff I 𝓘₂ n (fun y ↦ projJoiningLine p (f y) (hne y)) := by
  rw [show (fun y ↦ projJoiningLine p (f y) (hne y)) = projJoiningLineOn p ∘ f from
    funext fun y ↦ (projJoiningLineOn_of_ne (hne y)).symm]
  exact fun x ↦ ((contMDiffAt_projJoiningLine (hne x)).of_le le_top).comp x (hf x)

/-- Two surjective `ℂ`-linear maps `π, π' : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)` with equal kernel
differ on the left by a unique linear automorphism `A : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)` satisfying
`A.toLinearMap.comp π = π'`. -/
theorem existsUnique_linearEquiv_comp_eq_of_ker_eq {π π' : ℂ³ →ₗ[ℂ] ℂ²}
    (hπ : Function.Surjective π) (hπ' : Function.Surjective π')
    (hker : LinearMap.ker π = LinearMap.ker π') :
    ∃! A : ℂ² ≃ₗ[ℂ] ℂ², A.toLinearMap.comp π = π' := by
  let A : ℂ² ≃ₗ[ℂ] ℂ² := (π.quotKerEquivOfSurjective hπ).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker).trans (π'.quotKerEquivOfSurjective hπ'))
  have hA : A.toLinearMap.comp π = π' := LinearMap.ext fun v ↦ by
    have hq : (π.quotKerEquivOfSurjective hπ).symm (π v) =
        (Submodule.Quotient.mk v : ℂ³ ⧸ LinearMap.ker π) :=
      (π.quotKerEquivOfSurjective hπ).injective (by simp)
    change (π'.quotKerEquivOfSurjective hπ')
      ((Submodule.quotEquivOfEq _ _ hker) ((π.quotKerEquivOfSurjective hπ).symm (π v))) = π' v
    rw [hq]; rfl
  refine ⟨A, hA, fun B hB ↦ LinearEquiv.ext fun y ↦ ?_⟩
  obtain ⟨v, rfl⟩ := hπ y
  exact (LinearMap.congr_fun hB v).trans (LinearMap.congr_fun hA v).symm

/-- Any linear automorphism `A : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)` preserves vanishing of the `2 × 2`
determinant `x 0 * u 1 - x 1 * u 0`. -/
theorem det2_apply_eq_zero_iff (A : ℂ² ≃ₗ[ℂ] ℂ²) (x u : ℂ²) :
    A x 0 * A u 1 - A x 1 * A u 0 = 0 ↔ x 0 * u 1 - x 1 * u 0 = 0 := by
  have hfac (B : ℂ² →ₗ[ℂ] ℂ²) (p q : ℂ²) : B p 0 * B q 1 - B p 1 * B q 0 =
      (B ![1, 0] 0 * B ![0, 1] 1 - B ![1, 0] 1 * B ![0, 1] 0) * (p 0 * q 1 - p 1 * q 0) := by
    conv_lhs => rw [show p = p 0 • ![1, 0] + p 1 • ![0, 1] by funext i; fin_cases i <;> simp,
      show q = q 0 • ![1, 0] + q 1 • ![0, 1] by funext i; fin_cases i <;> simp]
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  exact ⟨fun h ↦ by simpa [h] using hfac A.symm.toLinearMap (A x) (A u),
    fun h ↦ (hfac A.toLinearMap x u).trans (by rw [h, mul_zero])⟩

/-! ### 2. Simultaneous Blow-Up Carrier and Underlying Topology -/

/-- Choice-free simultaneous blow-up `Bl_{pts}(ℙ²(ℂ))` of the complex projective plane at an
injective configuration `pts : Fin r ↪ ℙ ℂ (Fin 3 → ℂ)` of `r` points, realized as the closed
dual-pencil incidence locus inside `ℙ ℂ (Fin 3 → ℂ) × (Fin r → ℙ ℂ (Fin 3 → ℂ))`. -/
@[expose] def ComplexPlaneBlowup {r : ℕ} (pts : Fin r ↪ ℙ²) : Type :=
  {x : ℙ² × (Fin r → ℙ²) //
    ∀ i : Fin r, projOrthogonal (pts i) (x.2 i) ∧ projOrthogonal x.1 (x.2 i)}

/-- Subspace topology on `ComplexPlaneBlowup pts`. -/
noncomputable instance instTopologicalSpaceComplexPlaneBlowup {r : ℕ} (pts : Fin r ↪ ℙ²) :
    TopologicalSpace (ComplexPlaneBlowup pts) := instTopologicalSpaceSubtype

namespace ComplexPlaneBlowup
section CarrierAPI
variable {r : ℕ} {pts : Fin r ↪ ℙ²}

/-- Blow-down projection `β : ComplexPlaneBlowup pts → ℙ ℂ (Fin 3 → ℂ)` onto the first factor. -/
@[expose] def blowdown (x : ComplexPlaneBlowup pts) : ℙ² := x.1.1
/-- The `i`-th dual-pencil coordinate `ComplexPlaneBlowup pts → ℙ ℂ (Fin 3 → ℂ)`. -/
@[expose] def blowupLine (x : ComplexPlaneBlowup pts) (i : Fin r) : ℙ² := x.1.2 i
@[ext] theorem ext {x y : ComplexPlaneBlowup pts} (h₁ : x.blowdown = y.blowdown)
    (h₂ : ∀ i, x.blowupLine i = y.blowupLine i) : x = y := Subtype.ext (Prod.ext h₁ (funext h₂))
/-- Every `i`-th dual-pencil line of `x` passes through `pts i`. -/
theorem projOrthogonal_pts_blowupLine (x : ComplexPlaneBlowup pts) (i : Fin r) :
    projOrthogonal (pts i) (x.blowupLine i) := (x.2 i).1
/-- Every `i`-th dual-pencil line of `x` passes through `x.blowdown`. -/
theorem projOrthogonal_blowdown_blowupLine (x : ComplexPlaneBlowup pts) (i : Fin r) :
    projOrthogonal x.blowdown (x.blowupLine i) := (x.2 i).2
/-- Away from `pts i`, `x.blowupLine i` equals `projJoiningLine (pts i) x.blowdown`. -/
theorem blowupLine_eq_projJoiningLine {x : ComplexPlaneBlowup pts} {i : Fin r}
    (h : pts i ≠ x.blowdown) : x.blowupLine i = projJoiningLine (pts i) x.blowdown h :=
  eq_projJoiningLine_of_projOrthogonal h (x.projOrthogonal_pts_blowupLine i)
    (x.projOrthogonal_blowdown_blowupLine i)

/-- Two points of `ComplexPlaneBlowup pts` avoiding `{pts k | k ≠ i}` agree when their blow-downs
and `i`-th dual lines agree. -/
theorem eq_of_blowdown_eq_of_blowupLine_eq {x y : ComplexPlaneBlowup pts} {i : Fin r}
    (hbd : x.blowdown = y.blowdown) (hli : x.blowupLine i = y.blowupLine i)
    (hne : ∀ k, k ≠ i → pts k ≠ x.blowdown) : x = y := by
  refine ext hbd fun k ↦ ?_
  by_cases hk : k = i
  · exact hk ▸ hli
  · rw [x.blowupLine_eq_projJoiningLine (hne k hk),
      y.blowupLine_eq_projJoiningLine (hbd ▸ hne k hk)]; congr 1
end CarrierAPI
end ComplexPlaneBlowup

export ComplexPlaneBlowup (blowdown blowupLine)

section TopologyAPI
variable {r : ℕ} (pts : Fin r ↪ ℙ²)
theorem blowdown_def {pts : Fin r ↪ ℙ²} (x : ComplexPlaneBlowup pts) : x.blowdown = x.1.1 := rfl
theorem blowupLine_def {pts : Fin r ↪ ℙ²} (x : ComplexPlaneBlowup pts) (i : Fin r) :
    x.blowupLine i = x.1.2 i := rfl
private lemma continuous_blowdown_top : Continuous (blowdown (pts := pts)) :=
  continuous_fst.comp continuous_subtype_val
private lemma continuous_blowupLine_top (i : Fin r) :
    Continuous (fun x : ComplexPlaneBlowup pts ↦ x.blowupLine i) :=
  (continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)
private lemma continuous_into_complexPlaneBlowup {X : Type*} [TopologicalSpace X]
    {f : X → ComplexPlaneBlowup pts} (hbd : Continuous (blowdown ∘ f))
    (hl : ∀ i : Fin r, Continuous ((fun x : ComplexPlaneBlowup pts ↦ x.blowupLine i) ∘ f)) :
    Continuous f := Continuous.subtype_mk (hbd.prodMk (continuous_pi hl)) _

/-- The `i`-th exceptional curve `E_i = β⁻¹({pts i})` inside `ComplexPlaneBlowup pts`. -/
@[expose] def exceptionalCurve (i : Fin r) : Set (ComplexPlaneBlowup pts) := blowdown ⁻¹' {pts i}
theorem exceptionalCurve_def (i : Fin r) : exceptionalCurve pts i = blowdown ⁻¹' {pts i} := rfl
@[simp, grind =] theorem mem_exceptionalCurve_iff {pts : Fin r ↪ ℙ²} {i : Fin r}
    {x : ComplexPlaneBlowup pts} : x ∈ exceptionalCurve pts i ↔ x.blowdown = pts i := Iff.rfl

/-- The incidence locus defining `ComplexPlaneBlowup pts` is closed in the ambient product. -/
theorem isClosed_complexPlaneBlowup_set :
    IsClosed {x : ℙ² × (Fin r → ℙ²) |
      ∀ i : Fin r, projOrthogonal (pts i) (x.2 i) ∧ projOrthogonal x.1 (x.2 i)} := by
  rw [show {x : ℙ² × (Fin r → ℙ²) |
      ∀ i : Fin r, projOrthogonal (pts i) (x.2 i) ∧ projOrthogonal x.1 (x.2 i)} =
      ⋂ i : Fin r, ((fun x : ℙ² × (Fin r → ℙ²) ↦ (pts i, x.2 i)) ⁻¹' {q | projOrthogonal q.1 q.2}) ∩
        ((fun x : ℙ² × (Fin r → ℙ²) ↦ (x.1, x.2 i)) ⁻¹' {q | projOrthogonal q.1 q.2})
    from by ext x; simp]
  exact isClosed_iInter fun _ ↦ (isClosed_projOrthogonal.preimage (by fun_prop)).inter
    (isClosed_projOrthogonal.preimage (by fun_prop))

/-- `ComplexPlaneBlowup pts` is compact. -/
instance instCompactSpaceComplexPlaneBlowup : CompactSpace (ComplexPlaneBlowup pts) :=
  isCompact_iff_compactSpace.mp (isClosed_complexPlaneBlowup_set pts).isCompact
/-- `ComplexPlaneBlowup pts` is Hausdorff. -/
instance instT2SpaceComplexPlaneBlowup : T2Space (ComplexPlaneBlowup pts) :=
  T2Space.of_injective_continuous Subtype.val_injective continuous_subtype_val
/-- `ComplexPlaneBlowup pts` is second countable. -/
instance instSecondCountableTopologyComplexPlaneBlowup :
    SecondCountableTopology (ComplexPlaneBlowup pts) :=
  TopologicalSpace.secondCountableTopology_induced _ _ Subtype.val
end TopologyAPI

/-! ### 3. Open Complement Embedding, Framed Blow-Up Charts, and Complex Manifold Structure -/

private lemma isOpenEmbedding_of_leftInv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {U : Set Y} {g : U → X} (hf : Continuous f) (hU : IsOpen U) (hfU : ∀ x, f x ∈ U)
    (hg : Continuous g) (hleft : ∀ x, g ⟨f x, hfU x⟩ = x) (hright : ∀ y : U, f (g y) = y.1) :
    Topology.IsOpenEmbedding f := by
  let e : X ≃ₜ U :=
    { toFun := fun x ↦ ⟨f x, hfU x⟩
      invFun := g
      left_inv := hleft
      right_inv := fun y ↦ Subtype.ext (hright y)
      continuous_toFun := hf.subtype_mk hfU
      continuous_invFun := hg }
  exact hU.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

section ComplementAndFrames
variable {r : ℕ} (pts : Fin r ↪ ℙ²)
/-- The open complement `(Set.range pts)ᶜ` of `pts` inside `ℙ ℂ (Fin 3 → ℂ)`. -/
@[expose] noncomputable def blowupComplementOpens : TopologicalSpace.Opens ℙ² :=
  ⟨(Set.range pts)ᶜ, (Set.finite_range pts).isClosed.isOpen_compl⟩
@[simp, grind =] theorem mem_blowupComplementOpens_iff {pts : Fin r ↪ ℙ²} {q : ℙ²} :
    q ∈ blowupComplementOpens pts ↔ q ∉ Set.range pts := Iff.rfl
/-- Canonical section `blowupComplementOpens pts → ComplexPlaneBlowup pts`. -/
noncomputable def liftFromComplement (q : blowupComplementOpens pts) : ComplexPlaneBlowup pts :=
  ⟨(q.1, fun i ↦ projJoiningLine (pts i) q.1 (fun h ↦ q.2 ⟨i, h⟩)),
    fun i ↦ ⟨projOrthogonal_left_projJoiningLine (pts i) q.1 (fun h ↦ q.2 ⟨i, h⟩),
      projOrthogonal_right_projJoiningLine (pts i) q.1 (fun h ↦ q.2 ⟨i, h⟩)⟩⟩
@[simp, grind =] theorem blowdown_liftFromComplement (q : blowupComplementOpens pts) :
    (liftFromComplement pts q).blowdown = q.1 := by rfl
@[simp, grind =] theorem blowupLine_liftFromComplement (q : blowupComplementOpens pts) (i : Fin r) :
    (liftFromComplement pts q).blowupLine i =
      projJoiningLine (pts i) q.1 (fun h ↦ q.2 ⟨i, h⟩) := by rfl
/-- Over `(Set.range pts)ᶜ`, `liftFromComplement pts` is right-inverse to `blowdown`. -/
theorem liftFromComplement_blowdown {pts : Fin r ↪ ℙ²} {x : ComplexPlaneBlowup pts}
    (hx : x.blowdown ∉ Set.range pts) : liftFromComplement pts ⟨x.blowdown, hx⟩ = x :=
  ComplexPlaneBlowup.ext rfl fun i ↦ (x.blowupLine_eq_projJoiningLine (fun h ↦ hx ⟨i, h⟩)).symm
/-- The image of `liftFromComplement pts` is `blowdown ⁻¹' (Set.range pts)ᶜ`. -/
theorem range_liftFromComplement :
    Set.range (liftFromComplement pts) = blowdown ⁻¹' (Set.range pts)ᶜ := by
  ext x; exact ⟨fun ⟨q, hq⟩ ↦ hq ▸ q.2, fun hx ↦ ⟨⟨x.blowdown, hx⟩, liftFromComplement_blowdown hx⟩⟩
/-- `liftFromComplement pts` is an open topological embedding. -/
theorem isOpenEmbedding_liftFromComplement : Topology.IsOpenEmbedding (liftFromComplement pts) :=
  isOpenEmbedding_of_leftInv
    (continuous_into_complexPlaneBlowup pts continuous_subtype_val fun i ↦ by
      rw [show ((fun x : ComplexPlaneBlowup pts ↦ x.blowupLine i) ∘ liftFromComplement pts) =
          fun q : blowupComplementOpens pts ↦ projJoiningLine (pts i) q.1 (fun h ↦ q.2 ⟨i, h⟩)
        from funext fun q ↦ blowupLine_liftFromComplement pts q i]
      exact (contMDiff_projJoiningLine_comp (n := ω) contMDiff_subtype_val _).continuous)
    ((Set.finite_range pts).isClosed.isOpen_compl.preimage (continuous_blowdown_top pts))
    (fun q ↦ q.2)
    (Continuous.subtype_mk ((continuous_blowdown_top pts).comp continuous_subtype_val) fun y ↦ y.2)
    (fun _ ↦ by ext; exact blowdown_liftFromComplement pts _)
    (fun y ↦ liftFromComplement_blowdown y.2)
end ComplementAndFrames

private lemma one_lt_rank_real_fin2_complex : 1 < Module.rank ℝ ℂ² := by
  have hli : LinearIndependent ℝ ![(![1, 0] : ℂ²), ![0, 1]] := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    fin_cases i <;> [have h := congrFun hc 0; have h := congrFun hc 1] <;>
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.add_apply, Pi.smul_apply, Complex.real_smul, mul_one, mul_zero, add_zero, zero_add,
        Pi.zero_apply] at h <;> exact Complex.ofReal_eq_zero.mp h
  exact (show (1 : Cardinal) < 2 by exact_mod_cast (by decide : 1 < 2)).trans_le
    (by simpa using hli.cardinal_le_rank)

/-- `ComplexPlaneBlowup pts` is nonempty for every `r` and `pts`. -/
instance instNonemptyComplexPlaneBlowup {r : ℕ} (pts : Fin r ↪ ℙ²) :
    Nonempty (ComplexPlaneBlowup pts) := by
  let _ : NormedSpace ℝ ℂ² := NormedSpace.restrictScalars ℝ ℂ ℂ²
  have hne := (TauCeti.isPathConnected_compl_of_finite_of_one_lt_rank (E := ℂ²) (X := ℙ²)
    one_lt_rank_real_fin2_complex (Set.finite_range pts)).nonempty
  exact Nonempty.map (liftFromComplement pts) hne.to_subtype
private lemma e0_ne_zero : (![1, 0, 0] : ℂ³) ≠ 0 := fun h ↦ by simpa using congrFun h 0

/-- A linear automorphism `g ∈ GL_3(ℂ)` is a centered projective frame at `p` if `[g e₀] = p`. -/
@[expose] def IsCenteredFrameAt (p : ℙ²) (g : ℂ³ ≃ₗ[ℂ] ℂ³) : Prop :=
  Projectivization.mk ℂ (g ![1, 0, 0])
    (g.map_ne_zero_iff.mpr fun h ↦ by simpa using congrFun h 0) = p
theorem isCenteredFrameAt_def (p : ℙ²) (g : ℂ³ ≃ₗ[ℂ] ℂ³) :
    IsCenteredFrameAt p g ↔ Projectivization.mk ℂ (g ![1, 0, 0])
      (g.map_ne_zero_iff.mpr fun h ↦ by simpa using congrFun h 0) = p := Iff.rfl
/-- Every point `p : ℙ ℂ (Fin 3 → ℂ)` admits a centered projective frame `g ∈ GL_3(ℂ)`. -/
theorem exists_centeredFrameAt (p : ℙ²) : ∃ g : ℂ³ ≃ₗ[ℂ] ℂ³, IsCenteredFrameAt p g := by
  obtain ⟨k, hk⟩ := Projectivization.exists_mem_affineOpen p
  let v := Fin.insertNth (α := fun _ ↦ ℂ) k 1 (Projectivization.affineChart k p)
  let σ := Equiv.swap (0 : Fin 3) k
  let P : ℂ³ ≃ₗ[ℂ] ℂ³ := LinearEquiv.funCongrLeft ℂ ℂ σ
  let w := P v; have hw0 : w 0 = 1 := by change v (σ 0) = 1; simp [σ, v]
  let S : ℂ³ ≃ₗ[ℂ] ℂ³ :=
    { toFun := fun x ↦ ![x 0, x 0 * w 1 + x 1, x 0 * w 2 + x 2]
      map_add' := fun _ _ ↦ by funext m; fin_cases m <;> simp <;> ring
      map_smul' := fun _ _ ↦ by funext m; fin_cases m <;> simp [RingHom.id_apply] <;> ring
      invFun := fun y ↦ ![y 0, y 1 - y 0 * w 1, y 2 - y 0 * w 2]
      left_inv := fun _ ↦ by funext m; fin_cases m <;> simp
      right_inv := fun _ ↦ by funext m; fin_cases m <;> simp }
  have hgv : (S.trans P) ![1, 0, 0] = v := by
    funext m; change (S ![1, 0, 0]) (σ m) = v m
    rw [show S ![1, 0, 0] = w from by funext a; fin_cases a <;> simp [S, hw0]]
    change v (σ (σ m)) = v m; simp [σ]
  exact ⟨S.trans P, ((Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
    ⟨1, by rw [one_smul, hgv]⟩).trans (mk_insertNth_affineChart hk)⟩

private lemma blowupPrimalVec_ne_zero (j : Bool) (z : ℂ²) :
    (if j then ![1, z 0 * z 1, z 1] else ![1, z 0, z 0 * z 1] : ℂ³) ≠ 0 :=
  fun h ↦ by cases j <;> simpa using congrFun h 0
private lemma blowupDualVec_ne_zero (j : Bool) (z : ℂ²) :
    (if j then ![0, 1, -z 0] else ![0, -z 1, 1] : ℂ³) ≠ 0 := by
  cases j <;> intro h <;> [simpa using congrFun h 2; simpa using congrFun h 1]
private noncomputable def framedPrimalMap (g : ℂ³ ≃ₗ[ℂ] ℂ³) (j : Bool) (z : ℂ²) : ℙ² :=
  Projectivization.mk ℂ (g (if j then ![1, z 0 * z 1, z 1] else ![1, z 0, z 0 * z 1]))
    (g.map_ne_zero_iff.mpr (blowupPrimalVec_ne_zero j z))
private noncomputable def framedDualMap (g : ℂ³ ≃ₗ[ℂ] ℂ³) (j : Bool) (z : ℂ²) : ℙ² :=
  Projectivization.mk ℂ (projContragredient g (if j then ![0, 1, -z 0] else ![0, -z 1, 1]))
    ((projContragredient g).map_ne_zero_iff.mpr (blowupDualVec_ne_zero j z))
private lemma framedPrimalMap_eq_center_iff {p : ℙ²} {g : ℂ³ ≃ₗ[ℂ] ℂ³} (hg : IsCenteredFrameAt p g)
    (j : Bool) (z : ℂ²) : framedPrimalMap g j z = p ↔ (if j then z 1 else z 0) = 0 := by
  rw [← hg, framedPrimalMap, Projectivization.mk_eq_mk_iff']
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun hz ↦ ⟨1, ?_⟩⟩
  · have hv := g.injective ((map_smul g c ![1, 0, 0]).trans hc)
    have hc1 : c = 1 := by cases j <;> simpa using congrFun hv 0
    subst hc1; rw [one_smul] at hv
    cases j <;> [exact (congrFun hv 1).symm; exact (congrFun hv 2).symm]
  · rw [one_smul]; apply congrArg g; funext m
    cases j <;> simp only [Bool.false_eq_true, ↓reduceIte] at hz <;> fin_cases m <;> simp [hz]
private lemma contMDiff_framedPrimalMap {n : ℕ∞ω} (g : ℂ³ ≃ₗ[ℂ] ℂ³) (j : Bool) :
    ContMDiff 𝓘₂ 𝓘₂ n (framedPrimalMap g j) := fun z ↦ by
  refine contMDiffAt_mk_of_eventually
    (g.toContinuousLinearMap.contDiff.comp ?_).contMDiff.contMDiffAt
    (g.map_ne_zero_iff.mpr (blowupPrimalVec_ne_zero j z))
    (Filter.Eventually.of_forall fun _ ↦ ⟨_, rfl⟩)
  cases j <;> refine contDiff_pi.mpr fun m ↦ by fin_cases m <;> dsimp <;> fun_prop
private lemma contMDiff_framedDualMap {n : ℕ∞ω} (g : ℂ³ ≃ₗ[ℂ] ℂ³) (j : Bool) :
    ContMDiff 𝓘₂ 𝓘₂ n (framedDualMap g j) := fun z ↦ by
  refine contMDiffAt_mk_of_eventually
    ((projContragredient g).toContinuousLinearMap.contDiff.comp ?_).contMDiff.contMDiffAt
    ((projContragredient g).map_ne_zero_iff.mpr (blowupDualVec_ne_zero j z))
    (Filter.Eventually.of_forall fun _ ↦ ⟨_, rfl⟩)
  cases j <;> refine contDiff_pi.mpr fun m ↦ by fin_cases m <;> dsimp <;> fun_prop

section FramedCharts
variable {r : ℕ} (pts : Fin r ↪ ℙ²) (i : Fin r) (g : ℂ³ ≃ₗ[ℂ] ℂ³)
/-- Open domain in `Fin 2 → ℂ` of the `j`-th local blow-up chart at `pts i` in frame `g`. -/
noncomputable def framedChartDomain (j : Bool) : TopologicalSpace.Opens ℂ² :=
  ⟨framedPrimalMap g j ⁻¹' (pts '' {k : Fin r | k ≠ i})ᶜ,
    ((Set.toFinite {k : Fin r | k ≠ i}).image pts).isClosed.isOpen_compl.preimage
      (contMDiff_framedPrimalMap (n := ω) g j).continuous⟩
@[simp, grind =] theorem mem_framedChartDomain_iff {pts : Fin r ↪ ℙ²} {i : Fin r}
    {g : ℂ³ ≃ₗ[ℂ] ℂ³} {j : Bool} {z : ℂ²} : z ∈ framedChartDomain pts i g j ↔
      Projectivization.mk ℂ (g (if j then ![1, z 0 * z 1, z 1] else ![1, z 0, z 0 * z 1]))
        (g.map_ne_zero_iff.mpr fun h ↦ by cases j <;> simpa using congrFun h 0) ∉
        pts '' {k : Fin r | k ≠ i} := Iff.rfl
/-- The `j`-th local blow-up chart map `framedChartDomain pts i g j → ComplexPlaneBlowup pts` in a
centered projective frame `(g, hg)` at `pts i`. -/
noncomputable def framedBlowupChartMap (hg : IsCenteredFrameAt (pts i) g) (j : Bool)
    (z : framedChartDomain pts i g j) : ComplexPlaneBlowup pts :=
  ⟨(framedPrimalMap g j z.1, fun k ↦ if hk : k = i then framedDualMap g j z.1
      else projJoiningLine (pts k) (framedPrimalMap g j z.1)
        (fun h ↦ (mem_framedChartDomain_iff.mp z.2) ⟨k, hk, h⟩)), fun k ↦ by
      by_cases hk : k = i
      · subst hk; simp only [↓reduceDIte]
        rw [← hg, framedPrimalMap, framedDualMap, projOrthogonal_mk_iff, projOrthogonal_mk_iff,
          projDot_apply_projContragredient, projDot_apply_projContragredient]
        cases j <;> simp [projDot]; ring
      · simp only [hk, ↓reduceDIte]
        exact ⟨projOrthogonal_left_projJoiningLine _ _ _,
          projOrthogonal_right_projJoiningLine _ _ _⟩⟩
@[simp, grind =] theorem blowdown_framedBlowupChartMap (hg : IsCenteredFrameAt (pts i) g)
    (j : Bool) (z : framedChartDomain pts i g j) : (framedBlowupChartMap pts i g hg j z).blowdown =
      Projectivization.mk ℂ
        (g (if j then ![1, z.1 0 * z.1 1, z.1 1] else ![1, z.1 0, z.1 0 * z.1 1]))
        (g.map_ne_zero_iff.mpr fun h ↦ by cases j <;> simpa using congrFun h 0) := by rfl
@[simp, grind =] theorem blowupLine_framedBlowupChartMap_self (hg : IsCenteredFrameAt (pts i) g)
    (j : Bool) (z : framedChartDomain pts i g j) :
    (framedBlowupChartMap pts i g hg j z).blowupLine i = Projectivization.mk ℂ
      (projContragredient g (if j then ![0, 1, -z.1 0] else ![0, -z.1 1, 1]))
      ((projContragredient g).map_ne_zero_iff.mpr fun h ↦ by
        cases j <;> [simpa using congrFun h 2; simpa using congrFun h 1]) := by
  change (if hk : i = i then _ else _) = _; simp [framedDualMap]
@[simp, grind =] theorem blowupLine_framedBlowupChartMap_ne (hg : IsCenteredFrameAt (pts i) g)
    (j : Bool) (z : framedChartDomain pts i g j) {k : Fin r} (hk : k ≠ i) :
    (framedBlowupChartMap pts i g hg j z).blowupLine k = projJoiningLine (pts k)
      (Projectivization.mk ℂ
        (g (if j then ![1, z.1 0 * z.1 1, z.1 1] else ![1, z.1 0, z.1 0 * z.1 1]))
        (g.map_ne_zero_iff.mpr fun h ↦ by cases j <;> simpa using congrFun h 0))
      (fun h ↦ (mem_framedChartDomain_iff.mp z.2) ⟨k, hk, h⟩) := by
  change (if h : k = i then _ else _) = _; simp [hk, framedPrimalMap]

private lemma framedBlowupChartMap_components_contMDiff (n : ℕ∞ω)
    (hg : IsCenteredFrameAt (pts i) g) (j : Bool) :
    ContMDiff 𝓘₂ 𝓘₂ n (blowdown ∘ framedBlowupChartMap pts i g hg j) ∧ ∀ k : Fin r,
      ContMDiff 𝓘₂ 𝓘₂ n ((fun w : ComplexPlaneBlowup pts ↦ w.blowupLine k) ∘
        framedBlowupChartMap pts i g hg j) := by
  refine ⟨(contMDiff_framedPrimalMap g j).comp contMDiff_subtype_val, fun k ↦ ?_⟩
  by_cases hk : k = i
  · subst hk
    rw [show ((fun w : ComplexPlaneBlowup pts ↦ w.blowupLine k) ∘
        framedBlowupChartMap pts k g hg j) = framedDualMap g j ∘ Subtype.val from
      funext (blowupLine_framedBlowupChartMap_self pts k g hg j)]
    exact (contMDiff_framedDualMap g j).comp contMDiff_subtype_val
  · rw [show ((fun w : ComplexPlaneBlowup pts ↦ w.blowupLine k) ∘
        framedBlowupChartMap pts i g hg j) = fun z : framedChartDomain pts i g j ↦
          projJoiningLine (pts k) (framedPrimalMap g j z.1)
            (fun h ↦ (mem_framedChartDomain_iff.mp z.2) ⟨k, hk, h⟩) from
      funext fun z ↦ blowupLine_framedBlowupChartMap_ne pts i g hg j z hk]
    exact contMDiff_projJoiningLine_comp
      ((contMDiff_framedPrimalMap g j).comp contMDiff_subtype_val) _

private def framedBlowupTargetSet (j : Bool) : Set (ComplexPlaneBlowup pts) :=
  {x : ComplexPlaneBlowup pts |
    Projectivization.map g.symm.toLinearMap g.symm.injective x.blowdown ∈
      Projectivization.affineOpen 0 ∧
    Projectivization.map (projContragredient g).symm.toLinearMap
      (projContragredient g).symm.injective (x.blowupLine i) ∈
      Projectivization.affineOpen (if j then 1 else 2) ∧
    x.blowdown ∉ pts '' {k : Fin r | k ≠ i}}
private lemma isOpen_framedBlowupTargetSet (j : Bool) : IsOpen (framedBlowupTargetSet pts i g j) :=
  ((Projectivization.isOpen_affineOpen 0).preimage
    ((contMDiff_projectivizationMap (n := ω) g.symm.toLinearMap g.symm.injective).continuous.comp
      (continuous_blowdown_top pts))).inter
    (((Projectivization.isOpen_affineOpen _).preimage
      ((contMDiff_projectivizationMap (n := ω) (projContragredient g).symm.toLinearMap
        (projContragredient g).symm.injective).continuous.comp
        (continuous_blowupLine_top pts i))).inter
      (((Set.toFinite {k : Fin r | k ≠ i}).image pts).isClosed.isOpen_compl.preimage
        (continuous_blowdown_top pts)))
private noncomputable def framedInvPair (g : ℂ³ ≃ₗ[ℂ] ℂ³) (j : Bool) (q : ℙ² × ℙ²) : ℂ² :=
  let p' := Projectivization.map g.symm.toLinearMap g.symm.injective q.1
  let L' := Projectivization.map (projContragredient g).symm.toLinearMap
    (projContragredient g).symm.injective q.2
  if j then ![-Projectivization.affineChart 1 L' 1, Projectivization.affineChart 0 p' 1]
  else ![Projectivization.affineChart 0 p' 0, -Projectivization.affineChart 2 L' 1]
private noncomputable def framedBlowupChartInv {pts : Fin r ↪ ℙ²} (i : Fin r) (g : ℂ³ ≃ₗ[ℂ] ℂ³)
    (j : Bool) (x : ComplexPlaneBlowup pts) : ℂ² := framedInvPair g j (x.blowdown, x.blowupLine i)

private lemma orth_e0_of_centeredFrame {pts : Fin r ↪ ℙ²} {i : Fin r} {g : ℂ³ ≃ₗ[ℂ] ℂ³}
    (hg : IsCenteredFrameAt (pts i) g) (x : ComplexPlaneBlowup pts) :
    projOrthogonal (Projectivization.mk ℂ ![1, 0, 0] e0_ne_zero)
      (Projectivization.map (projContragredient g).symm.toLinearMap
        (projContragredient g).symm.injective (x.blowupLine i)) := by
  have heq : Projectivization.map g.symm.toLinearMap g.symm.injective (pts i) =
      Projectivization.mk ℂ ![1, 0, 0] e0_ne_zero := by
    rw [← hg, Projectivization.map_mk, Projectivization.mk_eq_mk_iff']; exact ⟨1, by simp⟩
  rw [← heq, projContragredient_symm, projOrthogonal_map_projContragredient_iff]
  exact x.projOrthogonal_pts_blowupLine i
private lemma framedBlowupChartMap_mem_targetSet (hg : IsCenteredFrameAt (pts i) g) (j : Bool)
    (z : framedChartDomain pts i g j) :
    framedBlowupChartMap pts i g hg j z ∈ framedBlowupTargetSet pts i g j := by
  refine ⟨?_, ?_, mem_framedChartDomain_iff.mp z.2⟩
  · change Projectivization.map g.symm.toLinearMap g.symm.injective (framedPrimalMap g j z.1) ∈ _
    simp only [framedPrimalMap, Projectivization.map_mk, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, Projectivization.mk_mem_affineOpen_iff]; cases j <;> simp
  · rw [blowupLine_framedBlowupChartMap_self]
    simp only [Projectivization.map_mk, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      Projectivization.mk_mem_affineOpen_iff]; cases j <;> simp
private lemma framedBlowupChartInv_leftInv (hg : IsCenteredFrameAt (pts i) g) (j : Bool)
    (z : framedChartDomain pts i g j) :
    framedBlowupChartInv i g j (framedBlowupChartMap pts i g hg j z) = z.1 := by
  cases j <;>
    · simp only [framedBlowupChartInv, framedInvPair, Bool.false_eq_true, ↓reduceIte,
        blowupLine_framedBlowupChartMap_self, blowdown_framedBlowupChartMap,
        Projectivization.map_mk, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
      rw [Projectivization.affineChart_mk, Projectivization.affineChart_mk]
      have h21 : Fin.succAbove (2 : Fin 3) 1 = 1 := rfl
      funext m; fin_cases m <;> simp [h21]

private lemma framedBlowupChartInv_rightInv (hg : IsCenteredFrameAt (pts i) g) (j : Bool)
    {x : ComplexPlaneBlowup pts} (hx : x ∈ framedBlowupTargetSet pts i g j) :
    ∃ hw : framedBlowupChartInv i g j x ∈ framedChartDomain pts i g j,
      framedBlowupChartMap pts i g hg j ⟨framedBlowupChartInv i g j x, hw⟩ = x := by
  rcases hx with ⟨hp', hL', hne⟩
  have horth_e0 := orth_e0_of_centeredFrame hg x
  have hmp := projectivization_map_apply_symm g x.blowdown
  have hmL := projectivization_map_apply_symm (projContragredient g) (x.blowupLine i)
  set p' := Projectivization.map g.symm.toLinearMap g.symm.injective x.blowdown
  set L' := Projectivization.map (projContragredient g).symm.toLinearMap
    (projContragredient g).symm.injective (x.blowupLine i)
  set u := Projectivization.affineChart 0 p'
  have hp'_eq : Projectivization.mk ℂ ![1, u 0, u 1] (by simp) = p' :=
    ((Projectivization.mk_eq_mk_iff' ℂ _ _ _ (Fin.insertNth_one_ne_zero 0 u)).mpr
      ⟨1, by rw [one_smul]; funext a; fin_cases a <;> rfl⟩).trans (mk_insertNth_affineChart hp')
  have horth_p' : projOrthogonal p' L' := by
    simpa only [p', L', projContragredient_symm, projOrthogonal_map_projContragredient_iff]
      using x.projOrthogonal_blowdown_blowupLine i
  have hmain : framedPrimalMap g j (framedBlowupChartInv i g j x) = x.blowdown ∧
      framedDualMap g j (framedBlowupChartInv i g j x) = x.blowupLine i := by
    cases j
    · set v := Projectivization.affineChart 2 L'
      have hL'_eq : Projectivization.mk ℂ ![v 0, v 1, 1] (by simp) = L' :=
        ((Projectivization.mk_eq_mk_iff' ℂ _ _ _ (Fin.insertNth_one_ne_zero 2 v)).mpr
          ⟨1, by rw [one_smul]; funext a; fin_cases a <;> rfl⟩).trans (mk_insertNth_affineChart hL')
      rw [← hL'_eq, projOrthogonal_mk_iff] at horth_e0
      rw [← hp'_eq, ← hL'_eq, projOrthogonal_mk_iff] at horth_p'
      have hv0 : v 0 = 0 := by simpa [projDot] using horth_e0
      have hu1 : u 1 = u 0 * (-v 1) := by
        have hd : v 0 + u 0 * v 1 + u 1 = 0 := by simpa [projDot] using horth_p'
        linear_combination hd - hv0
      rw [show framedBlowupChartInv i g false x = ![u 0, -v 1] from rfl]
      exact ⟨by rw [← hmp, ← hp'_eq, Projectivization.map_mk, framedPrimalMap]; congr 1
                apply congrArg g; funext m; fin_cases m <;> simp [hu1],
             by rw [← hmL, ← hL'_eq, Projectivization.map_mk, framedDualMap]; congr 1
                apply congrArg (projContragredient g); funext m; fin_cases m <;> simp [hv0]⟩
    · set v := Projectivization.affineChart 1 L'
      have hL'_eq : Projectivization.mk ℂ ![v 0, 1, v 1] (by simp) = L' :=
        ((Projectivization.mk_eq_mk_iff' ℂ _ _ _ (Fin.insertNth_one_ne_zero 1 v)).mpr
          ⟨1, by rw [one_smul]; funext a; fin_cases a <;> rfl⟩).trans (mk_insertNth_affineChart hL')
      rw [← hL'_eq, projOrthogonal_mk_iff] at horth_e0
      rw [← hp'_eq, ← hL'_eq, projOrthogonal_mk_iff] at horth_p'
      have hv0 : v 0 = 0 := by simpa [projDot] using horth_e0
      have hu0 : u 0 = (-v 1) * u 1 := by
        have hd : v 0 + u 0 + u 1 * v 1 = 0 := by simpa [projDot] using horth_p'
        linear_combination hd - hv0
      rw [show framedBlowupChartInv i g true x = ![-v 1, u 1] from rfl]
      exact ⟨by rw [← hmp, ← hp'_eq, Projectivization.map_mk, framedPrimalMap]; congr 1
                apply congrArg g; funext m; fin_cases m <;> simp [hu0],
             by rw [← hmL, ← hL'_eq, Projectivization.map_mk, framedDualMap]; congr 1
                apply congrArg (projContragredient g); funext m; fin_cases m <;> simp [hv0]⟩
  have hw : framedBlowupChartInv i g j x ∈ framedChartDomain pts i g j := by
    rw [mem_framedChartDomain_iff]
    change framedPrimalMap g j (framedBlowupChartInv i g j x) ∉ pts '' {k : Fin r | k ≠ i}
    rwa [hmain.1]
  refine ⟨hw, ComplexPlaneBlowup.eq_of_blowdown_eq_of_blowupLine_eq hmain.1 ?_
    (fun k hk h ↦ (mem_framedChartDomain_iff.mp hw) ⟨k, hk, h⟩)⟩
  rw [blowupLine_framedBlowupChartMap_self]; exact hmain.2

private lemma contMDiffAt_framedInvPair {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace H] {I : ModelWithCorners ℂ E H} [TopologicalSpace M] [ChartedSpace H M]
    {n : ℕ∞ω} (g : ℂ³ ≃ₗ[ℂ] ℂ³) (j : Bool) {fp fL : M → ℙ²} {x : M}
    (hfp : ContMDiffAt I 𝓘₂ n fp x) (hfL : ContMDiffAt I 𝓘₂ n fL x)
    (hxp : Projectivization.map g.symm.toLinearMap g.symm.injective (fp x) ∈
      Projectivization.affineOpen 0)
    (hxL : Projectivization.map (projContragredient g).symm.toLinearMap
      (projContragredient g).symm.injective (fL x) ∈
      Projectivization.affineOpen (if j then 1 else 2)) :
    ContMDiffAt I 𝓘₂ n (fun y ↦ framedInvPair g j (fp y, fL y)) x := by
  have hcp : ContMDiffAt I 𝓘₂ n (fun y ↦ Projectivization.affineChart 0
      (Projectivization.map g.symm.toLinearMap g.symm.injective (fp y))) x :=
    ((Projectivization.contMDiffOn_affineChart 0 n).contMDiffAt
      ((Projectivization.isOpen_affineOpen 0).mem_nhds hxp)).comp x
      (((contMDiff_projectivizationMap (n := n) g.symm.toLinearMap
        g.symm.injective).contMDiffAt).comp x hfp)
  have hcL : ContMDiffAt I 𝓘₂ n (fun y ↦ Projectivization.affineChart (if j then 1 else 2)
      (Projectivization.map (projContragredient g).symm.toLinearMap
        (projContragredient g).symm.injective (fL y))) x :=
    ((Projectivization.contMDiffOn_affineChart (if j then 1 else 2) n).contMDiffAt
      ((Projectivization.isOpen_affineOpen _).mem_nhds hxL)).comp x
      (((contMDiff_projectivizationMap (n := n) (projContragredient g).symm.toLinearMap
        (projContragredient g).symm.injective).contMDiffAt).comp x hfL)
  have hproj (a : Fin 2) : ContMDiff 𝓘₂ 𝓘(ℂ) n (fun v : ℂ² ↦ v a) :=
    (ContinuousLinearMap.proj a : ℂ² →L[ℂ] ℂ).contDiff.contMDiff
  have hneg : ContMDiff 𝓘(ℂ) 𝓘(ℂ) n (fun c : ℂ ↦ -c) := contDiff_neg.contMDiff
  refine contMDiffAt_pi_module_iff.mpr fun m ↦ ?_
  cases j <;> fin_cases m <;> dsimp [framedInvPair]
  · exact (hproj 0).contMDiffAt.comp x hcp
  · exact hneg.contMDiffAt.comp x ((hproj 1).contMDiffAt.comp x hcL)
  · exact hneg.contMDiffAt.comp x ((hproj 1).contMDiffAt.comp x hcL)
  · exact (hproj 1).contMDiffAt.comp x hcp
/-- Explicit characterization of `Set.range (framedBlowupChartMap pts i g hg j)`. -/
theorem range_framedBlowupChartMap (hg : IsCenteredFrameAt (pts i) g) (j : Bool) :
    Set.range (framedBlowupChartMap pts i g hg j) =
      {x : ComplexPlaneBlowup pts |
        Projectivization.map g.symm.toLinearMap g.symm.injective x.blowdown ∈
          Projectivization.affineOpen 0 ∧
        Projectivization.map (projContragredient g).symm.toLinearMap
          (projContragredient g).symm.injective (x.blowupLine i) ∈
          Projectivization.affineOpen (if j then 1 else 2) ∧
        x.blowdown ∉ pts '' {k : Fin r | k ≠ i}} := by
  ext x
  exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ framedBlowupChartMap_mem_targetSet pts i g hg j z,
    fun hx ↦ ⟨⟨_, (framedBlowupChartInv_rightInv pts i g hg j hx).1⟩,
      (framedBlowupChartInv_rightInv pts i g hg j hx).2⟩⟩

/-- Every framed local blow-up chart map `framedBlowupChartMap pts i g hg j` is an open topological
embedding into `ComplexPlaneBlowup pts`. -/
theorem isOpenEmbedding_framedBlowupChartMap (hg : IsCenteredFrameAt (pts i) g) (j : Bool) :
    Topology.IsOpenEmbedding (framedBlowupChartMap pts i g hg j) := by
  let U := framedBlowupTargetSet pts i g j
  have hcm := framedBlowupChartMap_components_contMDiff pts i g ω hg j
  have hinv_cont : Continuous (fun y : U ↦ (⟨framedBlowupChartInv i g j y.1,
      (framedBlowupChartInv_rightInv pts i g hg j y.2).1⟩ : framedChartDomain pts i g j)) := by
    refine Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun y ↦ ?_) _
    have hpair : ContinuousAt (framedInvPair g j) (y.1.blowdown, y.1.blowupLine i) :=
      (contMDiffAt_framedInvPair (n := ω) g j contMDiffAt_fst contMDiffAt_snd
        y.2.1 y.2.2.1).continuousAt
    exact hpair.comp (f := fun z : U ↦ (z.1.blowdown, z.1.blowupLine i))
      (((continuous_blowdown_top pts).comp continuous_subtype_val).prodMk
        ((continuous_blowupLine_top pts i).comp continuous_subtype_val)).continuousAt
  exact isOpenEmbedding_of_leftInv
    (continuous_into_complexPlaneBlowup pts hcm.1.continuous fun k ↦ (hcm.2 k).continuous)
    (isOpen_framedBlowupTargetSet pts i g j) (framedBlowupChartMap_mem_targetSet pts i g hg j)
    hinv_cont (fun z ↦ Subtype.ext (framedBlowupChartInv_leftInv pts i g hg j z))
    (fun y ↦ (framedBlowupChartInv_rightInv pts i g hg j y.2).2)

/-- Any `x : ComplexPlaneBlowup pts` over `pts i` lies in the image of at least one of the two
local blow-up charts (`j = false` or `j = true`) for any centered frame `(g, hg)` at `pts i`. -/
theorem mem_range_framedBlowupChartMap_of_blowdown_eq (hg : IsCenteredFrameAt (pts i) g)
    {x : ComplexPlaneBlowup pts} (hx : x.blowdown = pts i) :
    ∃ j : Bool, x ∈ Set.range (framedBlowupChartMap pts i g hg j) := by
  have hp' : Projectivization.map g.symm.toLinearMap g.symm.injective x.blowdown ∈
      Projectivization.affineOpen 0 := by
    rw [hx, ← hg, Projectivization.map_mk, Projectivization.mk_mem_affineOpen_iff]; simp
  have hne : x.blowdown ∉ pts '' {k : Fin r | k ≠ i} :=
    fun ⟨k, hk, hkx⟩ ↦ hk (pts.injective (hkx.trans hx))
  have horth := orth_e0_of_centeredFrame hg x
  set L' := Projectivization.map (projContragredient g).symm.toLinearMap
    (projContragredient g).symm.injective (x.blowupLine i)
  have hL'0 : L'.rep 0 = 0 := by
    rw [← L'.mk_rep, projOrthogonal_mk_iff] at horth; simpa [projDot] using horth
  obtain ⟨m, hm⟩ := Projectivization.exists_mem_affineOpen L'
  fin_cases m
  · exact absurd hL'0 ((Projectivization.mem_affineOpen_iff 0 L').mp hm)
  · exact ⟨true, by rw [range_framedBlowupChartMap]; exact ⟨hp', hm, hne⟩⟩
  · exact ⟨false, by rw [range_framedBlowupChartMap]; exact ⟨hp', hm, hne⟩⟩
end FramedCharts

namespace ComplexPlaneBlowup
section AtlasData
variable {r : ℕ} (pts : Fin r ↪ ℙ²)
/-- Index type `Unit ⊕ (Fin r × Bool)` for the gluing atlas of `ComplexPlaneBlowup pts`. -/
abbrev AtlasIdx (r : ℕ) : Type := Unit ⊕ (Fin r × Bool)
/-- Chosen centered projective frame at `pts i` for the canonical gluing atlas. -/
noncomputable def chosenFrame (i : Fin r) : ℂ³ ≃ₗ[ℂ] ℂ³ := (exists_centeredFrameAt (pts i)).choose
/-- `chosenFrame pts i` is a centered projective frame at `pts i`. -/
theorem chosenFrame_spec (i : Fin r) : IsCenteredFrameAt (pts i) (chosenFrame pts i) :=
  (exists_centeredFrameAt (pts i)).choose_spec
/-- Domain piece of the canonical gluing atlas at index `a`. -/
noncomputable def atlasPiece : AtlasIdx r → Type
  | .inl () => blowupComplementOpens pts
  | .inr (i, j) => framedChartDomain pts i (chosenFrame pts i) j
/-- Topological space structure on each canonical gluing-atlas piece. -/
noncomputable instance instTopAtlasPiece (a : AtlasIdx r) :
    TopologicalSpace (atlasPiece pts a) := by
  cases a with
  | inl _ => exact inferInstanceAs (TopologicalSpace (blowupComplementOpens pts))
  | inr ij => exact inferInstanceAs
      (TopologicalSpace (framedChartDomain pts ij.1 (chosenFrame pts ij.1) ij.2))
/-- Complex `Fin 2 → ℂ` charted-space structure on each canonical gluing-atlas piece. -/
noncomputable instance instChartedAtlasPiece (a : AtlasIdx r) :
    ChartedSpace ℂ² (atlasPiece pts a) := by
  cases a with
  | inl _ => exact inferInstanceAs (ChartedSpace ℂ² (blowupComplementOpens pts))
  | inr ij =>
    exact inferInstanceAs (ChartedSpace ℂ² (framedChartDomain pts ij.1 (chosenFrame pts ij.1) ij.2))
/-- Complex manifold structure on each canonical gluing-atlas piece. -/
instance instIsManifoldAtlasPiece (n : ℕ∞ω) (a : AtlasIdx r) :
    IsManifold 𝓘₂ n (atlasPiece pts a) := by
  cases a with
  | inl _ => exact inferInstanceAs (IsManifold 𝓘₂ n (blowupComplementOpens pts))
  | inr ij => exact inferInstanceAs
      (IsManifold 𝓘₂ n (framedChartDomain pts ij.1 (chosenFrame pts ij.1) ij.2))
/-- Open embedding of each canonical gluing-atlas piece into `ComplexPlaneBlowup pts`. -/
noncomputable def atlasMap : (a : AtlasIdx r) → atlasPiece pts a → ComplexPlaneBlowup pts
  | .inl () => liftFromComplement pts
  | .inr (i, j) => framedBlowupChartMap pts i (chosenFrame pts i) (chosenFrame_spec pts i) j
/-- Every canonical gluing-atlas map `atlasMap pts a` is an open topological embedding. -/
theorem isOpenEmbedding_atlasMap : (a : AtlasIdx r) → Topology.IsOpenEmbedding (atlasMap pts a)
  | .inl () => isOpenEmbedding_liftFromComplement pts
  | .inr (i, j) =>
    isOpenEmbedding_framedBlowupChartMap pts i (chosenFrame pts i) (chosenFrame_spec pts i) j
/-- The canonical gluing-atlas pieces cover `ComplexPlaneBlowup pts`. -/
theorem cover_atlasMap (x : ComplexPlaneBlowup pts) :
    ∃ (a : AtlasIdx r) (y : atlasPiece pts a), atlasMap pts a y = x := by
  by_cases hx : x.blowdown ∈ Set.range pts
  · obtain ⟨i, hi⟩ := hx
    obtain ⟨j, y, hy⟩ := mem_range_framedBlowupChartMap_of_blowdown_eq pts i (chosenFrame pts i)
      (chosenFrame_spec pts i) hi.symm
    exact ⟨.inr (i, j), y, hy⟩
  · exact ⟨.inl (), ⟨x.blowdown, hx⟩, liftFromComplement_blowdown hx⟩
end AtlasData
end ComplexPlaneBlowup

open ComplexPlaneBlowup

section ManifoldGluing
variable {r : ℕ} (pts : Fin r ↪ ℙ²)

private lemma atlasMap_components_contMDiff (n : ℕ∞ω) (a : AtlasIdx r) :
    ContMDiff 𝓘₂ 𝓘₂ n (blowdown ∘ atlasMap pts a) ∧
      ∀ k : Fin r, ContMDiff 𝓘₂ 𝓘₂ n
        ((fun w : ComplexPlaneBlowup pts ↦ w.blowupLine k) ∘ atlasMap pts a) := by
  cases a with
  | inl u =>
    cases u; refine ⟨contMDiff_subtype_val, fun k ↦ ?_⟩
    change ContMDiff _ _ _
      ((fun w : ComplexPlaneBlowup pts ↦ w.blowupLine k) ∘ liftFromComplement pts)
    rw [show ((fun w : ComplexPlaneBlowup pts ↦ w.blowupLine k) ∘ liftFromComplement pts) =
        fun q : blowupComplementOpens pts ↦ projJoiningLine (pts k) q.1 (fun h ↦ q.2 ⟨k, h⟩)
      from funext fun q ↦ blowupLine_liftFromComplement pts q k]
    exact contMDiff_projJoiningLine_comp contMDiff_subtype_val _
  | inr ij =>
    exact framedBlowupChartMap_components_contMDiff pts ij.1 (chosenFrame pts ij.1) n
      (chosenFrame_spec pts ij.1) ij.2

private lemma exists_transition_to_liftFromComplement {pts : Fin r ↪ ℙ²}
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace H]
    {I : ModelWithCorners ℂ E H} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
    {f : M → ComplexPlaneBlowup pts} {x : M} {y : blowupComplementOpens pts}
    (hbd : ContMDiffAt I 𝓘₂ n (blowdown ∘ f) x) (hxy : f x = liftFromComplement pts y) :
    ∃ T : M → blowupComplementOpens pts,
      ContMDiffAt I 𝓘₂ n T x ∧ liftFromComplement pts ∘ T =ᶠ[𝓝 x] f := by
  classical
  let T : M → blowupComplementOpens pts :=
    fun z ↦ if hz : (f z).blowdown ∉ Set.range pts then ⟨(f z).blowdown, hz⟩ else y
  have hev : ∀ᶠ z in 𝓝 x, (f z).blowdown ∉ Set.range pts :=
    hbd.continuousAt.preimage_mem_nhds ((blowupComplementOpens pts).isOpen.mem_nhds
      (by dsimp only [Function.comp_apply]; rw [hxy, blowdown_liftFromComplement]; exact y.2))
  have hT_coe : blowdown ∘ f =ᶠ[𝓝 x] Subtype.val ∘ T := by
    filter_upwards [hev] with z hz; dsimp only [Function.comp_apply, T]; split_ifs; rfl
  refine ⟨T, (TauCeti.ContMDiffAt.subtypeVal_comp_iff (blowupComplementOpens pts) T x).mp
    (hbd.congr_of_eventuallyEq hT_coe.symm), ?_⟩
  filter_upwards [hev] with z hz
  dsimp only [Function.comp_apply, T]; split_ifs; exact liftFromComplement_blowdown hz

private lemma exists_transition_to_framedBlowupChartMap {pts : Fin r ↪ ℙ²}
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace H]
    {I : ModelWithCorners ℂ E H} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
    {i : Fin r} {g : ℂ³ ≃ₗ[ℂ] ℂ³} (hg : IsCenteredFrameAt (pts i) g)
    {j : Bool} {f : M → ComplexPlaneBlowup pts} {x : M} {y : framedChartDomain pts i g j}
    (hbd : ContMDiffAt I 𝓘₂ n (blowdown ∘ f) x)
    (hli : ContMDiffAt I 𝓘₂ n ((fun w : ComplexPlaneBlowup pts ↦ w.blowupLine i) ∘ f) x)
    (hxy : f x = framedBlowupChartMap pts i g hg j y) :
    ∃ T : M → framedChartDomain pts i g j,
      ContMDiffAt I 𝓘₂ n T x ∧ framedBlowupChartMap pts i g hg j ∘ T =ᶠ[𝓝 x] f := by
  classical
  have hx_tgt : f x ∈ framedBlowupTargetSet pts i g j :=
    hxy ▸ framedBlowupChartMap_mem_targetSet pts i g hg j y
  have hF : ContMDiffAt I 𝓘₂ n (framedBlowupChartInv i g j ∘ f) x :=
    contMDiffAt_framedInvPair g j hbd hli hx_tgt.1 hx_tgt.2.1
  have hev_tgt : ∀ᶠ z in 𝓝 x, f z ∈ framedBlowupTargetSet pts i g j :=
    Filter.inter_mem
      ((((contMDiff_projectivizationMap (n := n) g.symm.toLinearMap
        g.symm.injective).continuous.continuousAt).comp hbd.continuousAt).preimage_mem_nhds
        ((Projectivization.isOpen_affineOpen 0).mem_nhds hx_tgt.1))
      (Filter.inter_mem
        ((((contMDiff_projectivizationMap (n := n) (projContragredient g).symm.toLinearMap
          (projContragredient g).symm.injective).continuous.continuousAt).comp
          hli.continuousAt).preimage_mem_nhds
          ((Projectivization.isOpen_affineOpen _).mem_nhds hx_tgt.2.1))
        (hbd.continuousAt.preimage_mem_nhds
          (((Set.toFinite {k : Fin r | k ≠ i}).image pts).isClosed.isOpen_compl.mem_nhds
            hx_tgt.2.2)))
  let T : M → framedChartDomain pts i g j :=
    fun z ↦ if hz : framedBlowupChartInv i g j (f z) ∈ framedChartDomain pts i g j then
      ⟨framedBlowupChartInv i g j (f z), hz⟩ else y
  have hT_coe : framedBlowupChartInv i g j ∘ f =ᶠ[𝓝 x] Subtype.val ∘ T := by
    filter_upwards [hev_tgt] with z hz
    have hw := (framedBlowupChartInv_rightInv pts i g hg j hz).1
    dsimp only [Function.comp_apply, T]; split_ifs; rfl
  refine ⟨T, (TauCeti.ContMDiffAt.subtypeVal_comp_iff (framedChartDomain pts i g j) T x).mp
    (hF.congr_of_eventuallyEq hT_coe.symm), ?_⟩
  filter_upwards [hev_tgt] with z hz
  obtain ⟨hw, hzw⟩ := framedBlowupChartInv_rightInv pts i g hg j hz
  dsimp only [Function.comp_apply, T]; split_ifs; exact hzw

private lemma deck_atlasMap (n : ℕ∞ω) (a b : AtlasIdx r)
    (x : atlasPiece pts a) (y : atlasPiece pts b)
    (hxy : atlasMap pts a x = atlasMap pts b y) :
    ∃ T : atlasPiece pts a → atlasPiece pts b,
      ContMDiffAt 𝓘₂ 𝓘₂ n T x ∧ atlasMap pts b ∘ T =ᶠ[𝓝 x] atlasMap pts a := by
  have ha := atlasMap_components_contMDiff pts n a
  cases b with
  | inl _ => exact exists_transition_to_liftFromComplement (ha.1 x) hxy
  | inr ij =>
    exact exists_transition_to_framedBlowupChartMap
      (chosenFrame_spec pts ij.1) (ha.1 x) (ha.2 ij.1 x) hxy

/-- Canonical two-dimensional complex charted-space structure on `ComplexPlaneBlowup pts`. -/
noncomputable instance instChartedSpaceComplexPlaneBlowup :
    ChartedSpace ℂ² (ComplexPlaneBlowup pts) :=
  TauCeti.chartedSpaceOfIsOpenEmbedding (isOpenEmbedding_atlasMap pts) (cover_atlasMap pts)
/-- `ComplexPlaneBlowup pts` is a `C^n` manifold over `ℂ` modeled on `𝓘(ℂ, Fin 2 → ℂ)` for every
`n : ℕ∞ω`, and in particular a two-dimensional complex analytic manifold (`n = ω`). -/
instance instIsManifoldComplexPlaneBlowup (n : ℕ∞ω) : IsManifold 𝓘₂ n (ComplexPlaneBlowup pts) :=
  TauCeti.isManifold_chartedSpaceOfIsOpenEmbedding (isOpenEmbedding_atlasMap pts)
    (cover_atlasMap pts) (deck_atlasMap pts n)
end ManifoldGluing

/-! ### 4. Global Morphisms, Arbitrary Framed Charts, Exceptional Curves, and Biholomorphisms -/

section GlobalMorphisms
variable {r : ℕ} (pts : Fin r ↪ ℙ²)
/-- The blow-down projection `blowdown : ComplexPlaneBlowup pts → ℙ²(ℂ)` is holomorphic. -/
theorem contMDiff_blowdown {pts : Fin r ↪ ℙ²} : ContMDiff 𝓘₂ 𝓘₂ ω (blowdown (pts := pts)) :=
  (TauCeti.contMDiff_iff_chartedSpaceOfIsOpenEmbedding (isOpenEmbedding_atlasMap pts)
    (cover_atlasMap pts) (deck_atlasMap pts ω)).mpr fun a ↦
      (atlasMap_components_contMDiff pts ω a).1
/-- Each `i`-th dual-pencil projection `x ↦ x.blowupLine i` is holomorphic. -/
theorem contMDiff_blowupLine {pts : Fin r ↪ ℙ²} (i : Fin r) :
    ContMDiff 𝓘₂ 𝓘₂ ω (fun x : ComplexPlaneBlowup pts ↦ x.blowupLine i) :=
  (TauCeti.contMDiff_iff_chartedSpaceOfIsOpenEmbedding (isOpenEmbedding_atlasMap pts)
    (cover_atlasMap pts) (deck_atlasMap pts ω)).mpr fun a ↦
      (atlasMap_components_contMDiff pts ω a).2 i
/-- Universal `C^n` characterization of maps into `ComplexPlaneBlowup pts` via `blowdown` and
`blowupLine`. -/
theorem contMDiff_iff_blowdown_and_blowupLine {pts : Fin r ↪ ℙ²}
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace H]
    {I : ModelWithCorners ℂ E H} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
    {f : M → ComplexPlaneBlowup pts} :
    ContMDiff I 𝓘₂ n f ↔ ContMDiff I 𝓘₂ n (blowdown ∘ f) ∧
      ∀ i : Fin r, ContMDiff I 𝓘₂ n ((fun x : ComplexPlaneBlowup pts ↦ x.blowupLine i) ∘ f) := by
  refine ⟨fun hf ↦ ⟨(contMDiff_blowdown.of_le le_top).comp hf,
    fun i ↦ ((contMDiff_blowupLine i).of_le le_top).comp hf⟩, fun ⟨hbd, hli⟩ x ↦ ?_⟩
  obtain ⟨a, y, hy⟩ := cover_atlasMap pts (f x)
  have hφa := TauCeti.contMDiff_chartedSpaceOfIsOpenEmbedding (isOpenEmbedding_atlasMap pts)
    (cover_atlasMap pts) (deck_atlasMap pts n) a
  cases a with
  | inl u =>
    cases u; obtain ⟨T, hT, hTf⟩ := exists_transition_to_liftFromComplement (hbd x) hy.symm
    exact (hφa.contMDiffAt.comp x hT).congr_of_eventuallyEq hTf.symm
  | inr ij =>
    obtain ⟨T, hT, hTf⟩ := exists_transition_to_framedBlowupChartMap
      (chosenFrame_spec pts ij.1) (hbd x) (hli ij.1 x) hy.symm
    exact (hφa.contMDiffAt.comp x hT).congr_of_eventuallyEq hTf.symm
/-- The open-complement lift `liftFromComplement pts` is holomorphic. -/
theorem contMDiff_liftFromComplement : ContMDiff 𝓘₂ 𝓘₂ ω (liftFromComplement pts) :=
  TauCeti.contMDiff_chartedSpaceOfIsOpenEmbedding (isOpenEmbedding_atlasMap pts)
    (cover_atlasMap pts) (deck_atlasMap pts ω) (.inl ())
/-- `liftFromComplement pts` is a holomorphic local diffeomorphism. -/
theorem isLocalDiffeomorph_liftFromComplement :
    IsLocalDiffeomorph 𝓘₂ 𝓘₂ ω (liftFromComplement pts) :=
  TauCeti.isLocalDiffeomorph_chartedSpaceOfIsOpenEmbedding (isOpenEmbedding_atlasMap pts)
    (cover_atlasMap pts) (deck_atlasMap pts ω) (.inl ())
/-- For any centered frame `(g, hg)` at `pts i`, `framedBlowupChartMap pts i g hg j` is
holomorphic. -/
theorem contMDiff_framedBlowupChartMap (i : Fin r) (g : ℂ³ ≃ₗ[ℂ] ℂ³)
    (hg : IsCenteredFrameAt (pts i) g) (j : Bool) :
    ContMDiff 𝓘₂ 𝓘₂ ω (framedBlowupChartMap pts i g hg j) :=
  contMDiff_iff_blowdown_and_blowupLine.mpr
    (framedBlowupChartMap_components_contMDiff pts i g ω hg j)

/-- Local blow-up chart in any centered projective frame `(g, hg)` at `pts i` packaged as a
holomorphic `PartialDiffeomorph` from `Fin 2 → ℂ` to `ComplexPlaneBlowup pts`. -/
noncomputable def framedBlowupPartialDiffeomorph (i : Fin r) (g : ℂ³ ≃ₗ[ℂ] ℂ³)
    (hg : IsCenteredFrameAt (pts i) g) (j : Bool) :
    PartialDiffeomorph 𝓘₂ 𝓘₂ ℂ² (ComplexPlaneBlowup pts) ω where
  toFun := by
    classical exact fun z ↦ if hz : z ∈ framedChartDomain pts i g j then
      framedBlowupChartMap pts i g hg j ⟨z, hz⟩ else Classical.arbitrary (ComplexPlaneBlowup pts)
  invFun := framedBlowupChartInv i g j
  source := (framedChartDomain pts i g j : Set ℂ²)
  target := Set.range (framedBlowupChartMap pts i g hg j)
  map_source' z hz := by
    have hz' : z ∈ framedChartDomain pts i g j := hz
    split_ifs; exact mem_range_self (⟨z, hz'⟩ : framedChartDomain pts i g j)
  map_target' _ hx := (framedBlowupChartInv_rightInv pts i g hg j
    ((range_framedBlowupChartMap pts i g hg j).le hx)).1
  left_inv' z hz := by
    have hz' : z ∈ framedChartDomain pts i g j := hz
    split_ifs; exact framedBlowupChartInv_leftInv pts i g hg j ⟨z, hz'⟩
  right_inv' x hx := by
    obtain ⟨hw, hxw⟩ := framedBlowupChartInv_rightInv pts i g hg j
      ((range_framedBlowupChartMap pts i g hg j).le hx)
    split_ifs; exact hxw
  open_source := (framedChartDomain pts i g j).isOpen
  open_target := (isOpenEmbedding_framedBlowupChartMap pts i g hg j).isOpen_range
  contMDiffOn_toFun z hz := by
    classical
    refine (((contMDiff_framedBlowupChartMap pts i g hg j) ⟨z, hz⟩).extend_subtypeVal
      (fun _ ↦ Classical.arbitrary (ComplexPlaneBlowup pts)) |>.congr_of_eventuallyEq ?_
      ).contMDiffWithinAt
    filter_upwards [(framedChartDomain pts i g j).isOpen.mem_nhds hz] with w hw
    have h1 := Subtype.val_injective.extend_apply (framedBlowupChartMap pts i g hg j)
      (fun _ ↦ Classical.arbitrary (ComplexPlaneBlowup pts)) ⟨w, hw⟩
    have hw' : w ∈ framedChartDomain pts i g j := hw
    split_ifs; exact h1.symm
  contMDiffOn_invFun x hx := by
    have hxt := (range_framedBlowupChartMap pts i g hg j).le hx
    exact (contMDiffAt_framedInvPair g j (contMDiff_blowdown x) (contMDiff_blowupLine i x)
      hxt.1 hxt.2.1).contMDiffWithinAt

@[simp] theorem framedBlowupPartialDiffeomorph_source (i : Fin r) (g : ℂ³ ≃ₗ[ℂ] ℂ³)
    (hg : IsCenteredFrameAt (pts i) g) (j : Bool) :
    (framedBlowupPartialDiffeomorph pts i g hg j).source =
      (framedChartDomain pts i g j : Set ℂ²) := by rfl
@[simp] theorem framedBlowupPartialDiffeomorph_target (i : Fin r) (g : ℂ³ ≃ₗ[ℂ] ℂ³)
    (hg : IsCenteredFrameAt (pts i) g) (j : Bool) :
    (framedBlowupPartialDiffeomorph pts i g hg j).target =
      Set.range (framedBlowupChartMap pts i g hg j) := by rfl
@[simp] theorem framedBlowupPartialDiffeomorph_apply (i : Fin r) (g : ℂ³ ≃ₗ[ℂ] ℂ³)
    (hg : IsCenteredFrameAt (pts i) g) (j : Bool) {z : ℂ²} (hz : z ∈ framedChartDomain pts i g j) :
    framedBlowupPartialDiffeomorph pts i g hg j z =
      framedBlowupChartMap pts i g hg j ⟨z, hz⟩ := by
  change (by classical exact if h : z ∈ framedChartDomain pts i g j then
    framedBlowupChartMap pts i g hg j ⟨z, h⟩ else
    Classical.arbitrary (ComplexPlaneBlowup pts)) = _
  split_ifs; rfl

/-- For any centered projective frame `(g, hg)` at `pts i`, `framedBlowupChartMap pts i g hg j` is
a holomorphic local diffeomorphism. -/
theorem isLocalDiffeomorph_framedBlowupChartMap (i : Fin r) (g : ℂ³ ≃ₗ[ℂ] ℂ³)
    (hg : IsCenteredFrameAt (pts i) g) (j : Bool) :
    IsLocalDiffeomorph 𝓘₂ 𝓘₂ ω (framedBlowupChartMap pts i g hg j) := fun z ↦ by
  rw [show framedBlowupChartMap pts i g hg j =
      ⇑(framedBlowupPartialDiffeomorph pts i g hg j) ∘ Subtype.val from
    funext fun w ↦ (framedBlowupPartialDiffeomorph_apply pts i g hg j w.2).symm]
  exact (TauCeti.isLocalDiffeomorph_subtype_val (I := 𝓘₂) (n := ω)
    (U := framedChartDomain pts i g j) z).comp_iff_right.mpr
    ((framedBlowupPartialDiffeomorph pts i g hg j).isLocalDiffeomorphAt _ _ _ z.2)

/-- A coordinate pair `z` with `(if j then z 1 else z 0) = 0` belongs to `framedChartDomain`. -/
theorem mem_framedChartDomain_of_coord_eq_zero (i : Fin r) (g : ℂ³ ≃ₗ[ℂ] ℂ³)
    (hg : IsCenteredFrameAt (pts i) g) (j : Bool) {z : ℂ²}
    (hz : (if j then z 1 else z 0) = 0) : z ∈ framedChartDomain pts i g j := by
  rw [mem_framedChartDomain_iff]
  change framedPrimalMap g j z ∉ pts '' {k : Fin r | k ≠ i}
  rw [(framedPrimalMap_eq_center_iff hg j z).mpr hz]
  exact fun ⟨k, hk, hki⟩ ↦ hk (pts.injective hki)

/-- The blow-down morphism `blowdown : ComplexPlaneBlowup pts → ℙ ℂ (Fin 3 → ℂ)` is surjective. -/
theorem surjective_blowdown : Function.Surjective (blowdown (pts := pts)) := fun q ↦ by
  by_cases hq : q ∈ Set.range pts
  · obtain ⟨i, rfl⟩ := hq; obtain ⟨g, hg⟩ := exists_centeredFrameAt (pts i)
    exact ⟨framedBlowupChartMap pts i g hg false
      ⟨0, mem_framedChartDomain_of_coord_eq_zero pts i g hg false rfl⟩,
      (framedPrimalMap_eq_center_iff hg false 0).mpr rfl⟩
  · exact ⟨liftFromComplement pts ⟨q, hq⟩, blowdown_liftFromComplement pts ⟨q, hq⟩⟩
/-- The blow-down morphism `blowdown : ComplexPlaneBlowup pts → ℙ ℂ (Fin 3 → ℂ)` is proper. -/
theorem isProperMap_blowdown : IsProperMap (blowdown (pts := pts)) :=
  contMDiff_blowdown.continuous.isProperMap

/-- `Set.range (liftFromComplement pts)` is dense in `ComplexPlaneBlowup pts`. -/
theorem denseRange_liftFromComplement : DenseRange (liftFromComplement pts) := by
  intro x; rw [mem_closure_iff_nhds]; intro U hU
  by_cases hx : x.blowdown ∈ Set.range pts
  · obtain ⟨i, hi⟩ := hx
    obtain ⟨j, z, rfl⟩ := mem_range_framedBlowupChartMap_of_blowdown_eq pts i
      (chosenFrame pts i) (chosenFrame_spec pts i) hi.symm
    let g := chosenFrame pts i
    let hg := chosenFrame_spec pts i
    let φ := framedBlowupChartMap pts i g hg j
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
      (((framedChartDomain pts i g j).isOpen.isOpenEmbedding_subtypeVal.image_mem_nhds).mpr
        ((contMDiff_framedBlowupChartMap pts i g hg j).continuous.continuousAt.preimage_mem_nhds
          hU))
    have hz0 := (framedPrimalMap_eq_center_iff hg j z.1).mp hi.symm
    let δ : ℝ := ε / 2; have hδ : 0 < δ := half_pos hε
    set w : ℂ² := if j then ![z.1 0, (δ : ℂ)] else ![(δ : ℂ), z.1 1]
    have hw_dist : dist w z.1 < ε := by
      rw [dist_pi_lt_iff hε]; intro m
      cases j <;> simp only [Bool.false_eq_true, ↓reduceIte] at hz0 <;> fin_cases m <;>
        simp only [w, Bool.false_eq_true, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, dist_self, hε, hz0, dist_zero_right,
          Complex.norm_real, Real.norm_of_nonneg hδ.le] <;> exact half_lt_self hε
    obtain ⟨u, huU, huw⟩ := hball hw_dist
    rw [range_liftFromComplement]; refine ⟨φ u, huU, fun ⟨k, hku⟩ ↦ ?_⟩
    by_cases hk : k = i
    · subst hk; have hcoord := (framedPrimalMap_eq_center_iff hg j u.1).mp hku.symm
      rw [huw] at hcoord
      cases j <;> simp only [w, Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero,
        Matrix.cons_val_one, Complex.ofReal_eq_zero] at hcoord <;> exact hδ.ne' hcoord
    · exact (mem_framedChartDomain_iff.mp u.2) ⟨k, hk, hku⟩
  · rw [range_liftFromComplement]; exact ⟨x, mem_of_mem_nhds hU, hx⟩

/-- `ComplexPlaneBlowup pts` is path-connected for every `r` and `pts`. -/
instance instPathConnectedSpaceComplexPlaneBlowup :
    PathConnectedSpace (ComplexPlaneBlowup pts) := by
  let _ : NormedSpace ℝ ℂ² := NormedSpace.restrictScalars ℝ ℂ ℂ²
  have : PathConnectedSpace (blowupComplementOpens pts) := isPathConnected_iff_pathConnectedSpace.mp
    (TauCeti.isPathConnected_compl_of_finite_of_one_lt_rank
      (E := ℂ²) (X := ℙ²) one_lt_rank_real_fin2_complex (Set.finite_range pts))
  have hconn : IsConnected (Set.univ : Set (ComplexPlaneBlowup pts)) := by
    rw [← (denseRange_liftFromComplement pts).closure_eq]
    exact (isConnected_range (contMDiff_liftFromComplement pts).continuous).closure
  have := ChartedSpace.locallyPathConnectedSpace ℂ² (ComplexPlaneBlowup pts)
  exact ⟨inferInstance, fun x y ↦
    ((isOpen_univ.isConnected_iff_isPathConnected.mp hconn).joinedIn x trivial y trivial).joined⟩
end GlobalMorphisms

/-- When `r = 0`, `blowdown` is a biholomorphism `ComplexPlaneBlowup pts ≃ₘ^ω ℙ ℂ (Fin 3 → ℂ)`. -/
noncomputable def complexPlaneBlowupEmptyDiffeomorph (pts : Fin 0 ↪ ℙ²) :
    ComplexPlaneBlowup pts ≃ₘ^ω⟮𝓘₂, 𝓘₂⟯ ℙ² where
  toFun := blowdown
  invFun q := ⟨(q, Fin.elim0), fun i ↦ i.elim0⟩
  left_inv _ := ComplexPlaneBlowup.ext rfl fun i ↦ i.elim0
  right_inv _ := rfl
  contMDiff_toFun := contMDiff_blowdown
  contMDiff_invFun := contMDiff_iff_blowdown_and_blowupLine.mpr ⟨contMDiff_id, fun i ↦ i.elim0⟩
@[simp, grind =] theorem complexPlaneBlowupEmptyDiffeomorph_apply (pts : Fin 0 ↪ ℙ²)
    (x : ComplexPlaneBlowup pts) : complexPlaneBlowupEmptyDiffeomorph pts x = x.blowdown := by rfl
@[simp, grind =] theorem blowdown_complexPlaneBlowupEmptyDiffeomorph_symm (pts : Fin 0 ↪ ℙ²)
    (q : ℙ²) : ((complexPlaneBlowupEmptyDiffeomorph pts).symm q).blowdown = q := by rfl

private noncomputable def exceptionalDualEmbed (g : ℂ³ ≃ₗ[ℂ] ℂ³) : ℂ² →ₗ[ℂ] ℂ³ :=
  (projContragredient g).toLinearMap.comp
    ({ toFun := fun u ↦ ![0, -u 0, u 1]
       map_add' := fun _ _ ↦ by funext m; fin_cases m <;> dsimp <;> ring
       map_smul' := fun _ _ ↦ by funext m; fin_cases m <;> dsimp <;> ring } : ℂ² →ₗ[ℂ] ℂ³)
private lemma exceptionalDualEmbed_injective (g : ℂ³ ≃ₗ[ℂ] ℂ³) :
    Function.Injective (exceptionalDualEmbed g) := fun u v huv ↦ by
  have h' := (projContragredient g).injective
    (huv : projContragredient g ![0, -u 0, u 1] = projContragredient g ![0, -v 0, v 1])
  funext m; fin_cases m <;> [exact neg_injective (by simpa using congrFun h' 1);
    simpa using congrFun h' 2]

section ExceptionalAndFunctoriality
variable {r : ℕ} (pts : Fin r ↪ ℙ²)
/-- Holomorphic parameterization `OnePoint ℂ → ComplexPlaneBlowup pts` of `exceptionalCurve pts i`
in a centered projective frame `(g, hg)` at `pts i`. -/
noncomputable def exceptionalCurveMap (i : Fin r) (g : ℂ³ ≃ₗ[ℂ] ℂ³)
    (hg : IsCenteredFrameAt (pts i) g) (t : OnePoint ℂ) : ComplexPlaneBlowup pts :=
  t.elim (framedBlowupChartMap pts i g hg true
      ⟨![0, 0], mem_framedChartDomain_of_coord_eq_zero pts i g hg true rfl⟩)
    (fun z ↦ framedBlowupChartMap pts i g hg false
      ⟨![0, z], mem_framedChartDomain_of_coord_eq_zero pts i g hg false rfl⟩)
@[simp, grind =] theorem exceptionalCurveMap_coe (i : Fin r) (g : ℂ³ ≃ₗ[ℂ] ℂ³)
    (hg : IsCenteredFrameAt (pts i) g) (z : ℂ) :
    exceptionalCurveMap pts i g hg (z : OnePoint ℂ) = framedBlowupChartMap pts i g hg false
      ⟨![0, z], mem_framedChartDomain_of_coord_eq_zero pts i g hg false rfl⟩ := by rfl
@[simp, grind =] theorem exceptionalCurveMap_infty (i : Fin r) (g : ℂ³ ≃ₗ[ℂ] ℂ³)
    (hg : IsCenteredFrameAt (pts i) g) :
    exceptionalCurveMap pts i g hg (∞ : OnePoint ℂ) = framedBlowupChartMap pts i g hg true
      ⟨![0, 0], mem_framedChartDomain_of_coord_eq_zero pts i g hg true rfl⟩ := by rfl
@[simp, grind =] theorem blowdown_exceptionalCurveMap (i : Fin r) (g : ℂ³ ≃ₗ[ℂ] ℂ³)
    (hg : IsCenteredFrameAt (pts i) g) (t : OnePoint ℂ) :
    (exceptionalCurveMap pts i g hg t).blowdown = pts i := by
  induction t using OnePoint.rec with
  | infty => exact (framedPrimalMap_eq_center_iff hg true ![0, 0]).mpr rfl
  | coe z => exact (framedPrimalMap_eq_center_iff hg false ![0, z]).mpr rfl

private lemma blowupLine_self_exceptionalCurveMap (i : Fin r) (g : ℂ³ ≃ₗ[ℂ] ℂ³)
    (hg : IsCenteredFrameAt (pts i) g) (t : OnePoint ℂ) :
    (exceptionalCurveMap pts i g hg t).blowupLine i =
      Projectivization.map (exceptionalDualEmbed g) (exceptionalDualEmbed_injective g)
        (OnePoint.equivProjectivization ℂ t) := by
  classical
  induction t using OnePoint.rec with
  | infty =>
    rw [exceptionalCurveMap_infty, blowupLine_framedBlowupChartMap_self,
      OnePoint.equivProjectivization_apply_infinity, Projectivization.map_mk]
    refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨-1, ?_⟩
    change (-1 : ℂ) • projContragredient g ![0, -1, 0] =
      projContragredient g (if true then ![0, 1, -(0 : ℂ)] else ![0, -(0 : ℂ), 1])
    rw [← map_smul]; apply congrArg (projContragredient g); funext m; fin_cases m <;> simp
  | coe z =>
    rw [exceptionalCurveMap_coe, blowupLine_framedBlowupChartMap_self,
      OnePoint.equivProjectivization_apply_coe, Projectivization.map_mk]
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1, by rw [one_smul]; rfl⟩

/-- `exceptionalCurveMap pts i g hg` is holomorphic (`ContMDiff 𝓘(ℂ) 𝓘(ℂ, Fin 2 → ℂ) ω`). -/
theorem contMDiff_exceptionalCurveMap (i : Fin r) (g : ℂ³ ≃ₗ[ℂ] ℂ³)
    (hg : IsCenteredFrameAt (pts i) g) : ContMDiff 𝓘(ℂ) 𝓘₂ ω (exceptionalCurveMap pts i g hg) := by
  classical
  rw [contMDiff_iff_blowdown_and_blowupLine]
  refine ⟨by rw [show blowdown ∘ exceptionalCurveMap pts i g hg = fun _ ↦ pts i from
    funext (blowdown_exceptionalCurveMap pts i g hg)]; exact contMDiff_const, fun k ↦ ?_⟩
  by_cases hk : k = i
  · subst hk
    rw [show ((fun x : ComplexPlaneBlowup pts ↦ x.blowupLine k) ∘
        exceptionalCurveMap pts k g hg) =
        Projectivization.map (exceptionalDualEmbed g) (exceptionalDualEmbed_injective g) ∘
          OnePoint.equivProjectivization ℂ from
      funext (blowupLine_self_exceptionalCurveMap pts k g hg)]
    exact (contMDiff_projectivizationMap (exceptionalDualEmbed g)
      (exceptionalDualEmbed_injective g)).comp OnePoint.contMDiff_equivProjectivization
  · have hki : pts k ≠ pts i := fun h ↦ hk (pts.injective h)
    rw [show ((fun x : ComplexPlaneBlowup pts ↦ x.blowupLine k) ∘
        exceptionalCurveMap pts i g hg) = fun _ ↦ projJoiningLine (pts k) (pts i) hki from
      funext fun t ↦ by
        have ht : pts k ≠ (exceptionalCurveMap pts i g hg t).blowdown := by
          rwa [blowdown_exceptionalCurveMap]
        rw [Function.comp_apply, ComplexPlaneBlowup.blowupLine_eq_projJoiningLine ht]
        congr 1; exact blowdown_exceptionalCurveMap pts i g hg t]
    exact contMDiff_const

/-- `exceptionalCurveMap pts i g hg` is a closed topological embedding of `OnePoint ℂ`. -/
theorem isClosedEmbedding_exceptionalCurveMap (i : Fin r) (g : ℂ³ ≃ₗ[ℂ] ℂ³)
    (hg : IsCenteredFrameAt (pts i) g) :
    Topology.IsClosedEmbedding (exceptionalCurveMap pts i g hg) := by
  classical
  refine (contMDiff_exceptionalCurveMap pts i g hg).continuous.isClosedEmbedding fun t₁ t₂ h ↦ ?_
  have hl := congrArg (fun x ↦ x.blowupLine i) h
  rw [blowupLine_self_exceptionalCurveMap, blowupLine_self_exceptionalCurveMap] at hl
  exact (OnePoint.equivProjectivization ℂ).injective
    (Projectivization.map_injective (exceptionalDualEmbed g) (exceptionalDualEmbed_injective g) hl)

/-- The image of `exceptionalCurveMap pts i g hg` is `exceptionalCurve pts i`. -/
theorem range_exceptionalCurveMap (i : Fin r) (g : ℂ³ ≃ₗ[ℂ] ℂ³) (hg : IsCenteredFrameAt (pts i) g) :
    Set.range (exceptionalCurveMap pts i g hg) = exceptionalCurve pts i := by
  classical
  ext x; refine ⟨fun ⟨t, ht⟩ ↦ ht ▸ blowdown_exceptionalCurveMap pts i g hg t, fun hx ↦ ?_⟩
  rw [mem_exceptionalCurve_iff] at hx
  have horth := orth_e0_of_centeredFrame hg x
  have hmL := projectivization_map_symm_apply (projContragredient g).symm (x.blowupLine i)
  set L' := Projectivization.map (projContragredient g).symm.toLinearMap
    (projContragredient g).symm.injective (x.blowupLine i)
  have hL'0 : L'.rep 0 = 0 := by
    rw [← L'.mk_rep, projOrthogonal_mk_iff] at horth; simpa [projDot] using horth
  let u : ℂ² := ![-L'.rep 1, L'.rep 2]
  have hu : u ≠ 0 := fun hu0 ↦ L'.rep_ne_zero <| by
    funext m; fin_cases m
    · exact hL'0
    · exact neg_eq_zero.mp (by simpa [u] using congrFun hu0 0)
    · simpa [u] using congrFun hu0 1
  let t : OnePoint ℂ := (OnePoint.equivProjectivization ℂ).symm (Projectivization.mk ℂ u hu)
  refine ⟨t, ComplexPlaneBlowup.eq_of_blowdown_eq_of_blowupLine_eq
    ((blowdown_exceptionalCurveMap pts i g hg t).trans hx.symm) ?_
    (fun k hk hki ↦ hk (pts.injective (hki.trans (blowdown_exceptionalCurveMap pts i g hg t))))⟩
  rw [blowupLine_self_exceptionalCurveMap, Equiv.apply_symm_apply, Projectivization.map_mk,
    ← hmL, ← L'.mk_rep, Projectivization.map_mk]
  congr 1; change projContragredient g ![0, -u 0, u 1] = projContragredient g L'.rep
  apply congrArg (projContragredient g); funext m; fin_cases m <;> simp [u, hL'0]

/-- Each exceptional curve `exceptionalCurve pts i` is closed in `ComplexPlaneBlowup pts`. -/
theorem isClosed_exceptionalCurve (i : Fin r) : IsClosed (exceptionalCurve pts i) :=
  isClosed_singleton.preimage contMDiff_blowdown.continuous
/-- Exceptional curves over distinct base points `i ≠ j` are disjoint. -/
theorem disjoint_exceptionalCurve {pts : Fin r ↪ ℙ²} {i j : Fin r} (hij : i ≠ j) :
    Disjoint (exceptionalCurve pts i) (exceptionalCurve pts j) :=
  Set.disjoint_left.mpr fun _ hxi hxj ↦ hij (pts.injective (hxi.symm.trans hxj))

/-- Reindexing base points by `σ : Equiv.Perm (Fin r)` induces a canonical biholomorphism
commuting with `blowdown` and mapping `exceptionalCurve pts i` to `exceptionalCurve _ (σ i)`. -/
noncomputable def complexPlaneBlowupPerm (σ : Equiv.Perm (Fin r)) :
    ComplexPlaneBlowup pts ≃ₘ^ω⟮𝓘₂, 𝓘₂⟯ ComplexPlaneBlowup (σ.symm.toEmbedding.trans pts) where
  toFun x := ⟨(x.blowdown, fun j ↦ x.blowupLine (σ.symm j)), fun j ↦ x.2 (σ.symm j)⟩
  invFun y := ⟨(y.blowdown, fun i ↦ y.blowupLine (σ i)), fun i ↦ by
    have h := y.2 (σ i)
    simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
      Equiv.symm_apply_apply] at h; exact h⟩
  left_inv x := ComplexPlaneBlowup.ext rfl fun i ↦ by
    change x.blowupLine (σ.symm (σ i)) = x.blowupLine i; simp
  right_inv y := ComplexPlaneBlowup.ext rfl fun j ↦ by
    change y.blowupLine (σ (σ.symm j)) = y.blowupLine j; simp
  contMDiff_toFun :=
    contMDiff_iff_blowdown_and_blowupLine.mpr ⟨contMDiff_blowdown, fun _ ↦ contMDiff_blowupLine _⟩
  contMDiff_invFun :=
    contMDiff_iff_blowdown_and_blowupLine.mpr ⟨contMDiff_blowdown, fun _ ↦ contMDiff_blowupLine _⟩
@[simp, grind =] theorem blowdown_complexPlaneBlowupPerm (σ : Equiv.Perm (Fin r))
    (x : ComplexPlaneBlowup pts) : (complexPlaneBlowupPerm pts σ x).blowdown = x.blowdown := by rfl
@[simp, grind =] theorem blowupLine_complexPlaneBlowupPerm (σ : Equiv.Perm (Fin r))
    (x : ComplexPlaneBlowup pts) (j : Fin r) :
    (complexPlaneBlowupPerm pts σ x).blowupLine j = x.blowupLine (σ.symm j) := by rfl
@[simp, grind =] theorem image_exceptionalCurve_complexPlaneBlowupPerm (σ : Equiv.Perm (Fin r))
    (i : Fin r) : complexPlaneBlowupPerm pts σ '' exceptionalCurve pts i =
      exceptionalCurve (σ.symm.toEmbedding.trans pts) (σ i) := by
  ext y; refine ⟨by rintro ⟨x, hx, rfl⟩; simp [mem_exceptionalCurve_iff.mp hx], fun hy ↦ ?_⟩
  refine ⟨(complexPlaneBlowupPerm pts σ).symm y, ?_,
    (complexPlaneBlowupPerm pts σ).apply_symm_apply y⟩
  rw [mem_exceptionalCurve_iff] at hy ⊢; change y.blowdown = pts i; simpa using hy

/-- Any linear automorphism `A : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)` lifts from `ℙ ℂ (Fin 3 → ℂ)` to a
canonical biholomorphism of `ComplexPlaneBlowup`. -/
noncomputable def complexPlaneBlowupLinear (A : ℂ³ ≃ₗ[ℂ] ℂ³) :
    ComplexPlaneBlowup pts ≃ₘ^ω⟮𝓘₂, 𝓘₂⟯
      ComplexPlaneBlowup (pts.trans ⟨Projectivization.map A.toLinearMap A.injective,
        Projectivization.map_injective A.toLinearMap A.injective⟩) where
  toFun x := ⟨(Projectivization.map A.toLinearMap A.injective x.blowdown,
    fun i ↦ Projectivization.map (projContragredient A).toLinearMap
      (projContragredient A).injective (x.blowupLine i)), fun i ↦ by
      simp only [Function.Embedding.trans_apply, Function.Embedding.coeFn_mk,
        projOrthogonal_map_projContragredient_iff]; exact x.2 i⟩
  invFun y := ⟨(Projectivization.map A.symm.toLinearMap A.symm.injective y.blowdown,
    fun i ↦ Projectivization.map (projContragredient A.symm).toLinearMap
      (projContragredient A.symm).injective (y.blowupLine i)), fun i ↦ by
      have h1 : projOrthogonal (Projectivization.map A.toLinearMap A.injective (pts i))
          (y.blowupLine i) := y.projOrthogonal_pts_blowupLine i
      have h2 : projOrthogonal y.blowdown (y.blowupLine i) := y.projOrthogonal_blowdown_blowupLine i
      refine ⟨?_, ?_⟩
      · rw [← projOrthogonal_map_projContragredient_iff A, ← projContragredient_symm,
          projectivization_map_apply_symm (projContragredient A)]; exact h1
      · rw [← projOrthogonal_map_projContragredient_iff A, ← projContragredient_symm,
          projectivization_map_apply_symm A, projectivization_map_apply_symm (projContragredient A)]
        exact h2⟩
  left_inv x := ComplexPlaneBlowup.ext (projectivization_map_symm_apply A x.blowdown)
    (fun i ↦ projectivization_map_symm_apply (projContragredient A) (x.blowupLine i))
  right_inv y := ComplexPlaneBlowup.ext (projectivization_map_symm_apply A.symm y.blowdown)
    (fun i ↦ projectivization_map_symm_apply (projContragredient A).symm (y.blowupLine i))
  contMDiff_toFun := contMDiff_iff_blowdown_and_blowupLine.mpr
    ⟨(contMDiff_projectivizationMap A.toLinearMap A.injective).comp contMDiff_blowdown,
      fun i ↦ (contMDiff_projectivizationMap (projContragredient A).toLinearMap
        (projContragredient A).injective).comp (contMDiff_blowupLine i)⟩
  contMDiff_invFun := contMDiff_iff_blowdown_and_blowupLine.mpr
    ⟨(contMDiff_projectivizationMap A.symm.toLinearMap A.symm.injective).comp contMDiff_blowdown,
      fun i ↦ (contMDiff_projectivizationMap (projContragredient A.symm).toLinearMap
        (projContragredient A.symm).injective).comp (contMDiff_blowupLine i)⟩
@[simp, grind =] theorem blowdown_complexPlaneBlowupLinear (A : ℂ³ ≃ₗ[ℂ] ℂ³)
    (x : ComplexPlaneBlowup pts) : (complexPlaneBlowupLinear pts A x).blowdown =
      Projectivization.map A.toLinearMap A.injective x.blowdown := by rfl
@[simp, grind =] theorem blowupLine_complexPlaneBlowupLinear (A : ℂ³ ≃ₗ[ℂ] ℂ³)
    (x : ComplexPlaneBlowup pts) (i : Fin r) : (complexPlaneBlowupLinear pts A x).blowupLine i =
      Projectivization.map (projContragredient A).toLinearMap (projContragredient A).injective
        (x.blowupLine i) := by rfl
@[simp, grind =] theorem image_exceptionalCurve_complexPlaneBlowupLinear (A : ℂ³ ≃ₗ[ℂ] ℂ³)
    (i : Fin r) : complexPlaneBlowupLinear pts A '' exceptionalCurve pts i =
      exceptionalCurve (pts.trans ⟨Projectivization.map A.toLinearMap A.injective,
        Projectivization.map_injective A.toLinearMap A.injective⟩) i := by
  ext y; refine ⟨by rintro ⟨x, hx, rfl⟩; simp [mem_exceptionalCurve_iff.mp hx], fun hy ↦ ?_⟩
  refine ⟨(complexPlaneBlowupLinear pts A).symm y, ?_,
    (complexPlaneBlowupLinear pts A).apply_symm_apply y⟩
  rw [mem_exceptionalCurve_iff] at hy ⊢
  have hbd : ((complexPlaneBlowupLinear pts A).symm y).blowdown =
      Projectivization.map A.symm.toLinearMap A.symm.injective y.blowdown := rfl
  rw [hbd, hy]; exact projectivization_map_symm_apply A (pts i)
end ExceptionalAndFunctoriality
end AlgebraicGeometry
