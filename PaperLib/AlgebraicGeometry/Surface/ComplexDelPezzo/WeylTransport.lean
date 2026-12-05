module

public import PaperLib.AlgebraicGeometry.Surface.ComplexDelPezzo.CremonaTransform

/-!
# Framed Cremona Biholomorphisms and Weyl-Group Transport on Plane Blow-Ups

This module lifts general-position framed quadratic Cremona transformations
`cremonaConfig A pts` ($r \ge 3$) to global biholomorphisms `cremonaBlowupEquiv`, defines the
constructive word presentation `DelPezzoWeylWord r` mapping surjectively onto
`delPezzoWeylGroup r`, and builds the corresponding global blow-up biholomorphisms
`weylWordBlowupEquiv`.

## Main declarations

* `AlgebraicGeometry.cremonaPtsEmb`, `AlgebraicGeometry.cremonaBlowupEquiv`,
  `AlgebraicGeometry.blowdown_cremonaBlowupEquiv_of_isInCoordTorus`,
  `AlgebraicGeometry.image_exceptionalCurve_cremonaBlowupEquiv_ge`,
  `AlgebraicGeometry.mem_image_exceptionalCurve_cremonaBlowupEquiv_of_not_mem_range`,
  `AlgebraicGeometry.finite_exceptionalCurve_blowdown_mem_range_cremonaConfig`:
  framed quadratic Cremona biholomorphisms on `ComplexPlaneBlowup` and their exceptional-curve
  images.
* `AlgebraicGeometry.DelPezzoWeylWord`, `AlgebraicGeometry.DelPezzoWeylWord.eval`,
  `AlgebraicGeometry.DelPezzoWeylWord.exists_eval_eq_of_mem`:
  word presentation of `delPezzoWeylGroup r` by permutations and standard Cremona involutions.
* `AlgebraicGeometry.weylWordPts`, `AlgebraicGeometry.isInDelPezzoGeneralPosition_weylWordPts`,
  `AlgebraicGeometry.weylWordBlowupEquiv`:
  Weyl-word transport of general-position configurations and global blow-up biholomorphisms.
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold LinearAlgebra.Projectivization

namespace AlgebraicGeometry

local notation "ℂ³" => Fin 3 → ℂ
local notation "ℙ²" => ℙ ℂ (Fin 3 → ℂ)
local notation "𝓘₂" => 𝓘(ℂ, Fin 2 → ℂ)

section FramedCremona

private lemma projMap_symm (A : ℂ³ ≃ₗ[ℂ] ℂ³) (p : ℙ²) :
    Projectivization.map A.symm.toLinearMap A.symm.injective
      (Projectivization.map A.toLinearMap A.injective p) = p := by
  induction p using Projectivization.ind with | h v hv => simp [Projectivization.map_mk]

private lemma projMap_apply_symm (A : ℂ³ ≃ₗ[ℂ] ℂ³) (p : ℙ²) :
    Projectivization.map A.toLinearMap A.injective
      (Projectivization.map A.symm.toLinearMap A.symm.injective p) = p := by
  induction p using Projectivization.ind with | h v hv => simp [Projectivization.map_mk]

private lemma cremonaConfig_injective {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) (A : ℂ³ ≃ₗ[ℂ] ℂ³)
    (hA : ∀ k : Fin 3,
      Projectivization.map A.toLinearMap A.injective (stdThreePoints k) =
        pts ⟨k.1, by omega⟩) :
    Function.Injective (cremonaConfig A pts) := by
  rw [cremonaConfig_eq_map_stdCremonaPoints A pts]
  let q : Fin r → ℙ² := Projectivization.map A.symm.toLinearMap A.symm.injective ∘ pts
  have hstd_q : ∀ k : Fin 3, q ⟨k.1, by omega⟩ = stdThreePoints k := fun k ↦ by
    simp only [q, Function.comp_apply, ← hA k]
    exact projMap_symm A (stdThreePoints k)
  have htor_q : ∀ j : Fin r, 3 ≤ j.1 → IsInCoordTorus (q j) := fun j hj ↦
    isInCoordTorus_of_isInDelPezzoGeneralPosition_stdThreePoints hr3
      (hgp.map_linearEquiv A.symm) hstd_q hj
  exact (Projectivization.map_injective A.toLinearMap A.injective).comp
    (stdCremonaPoints_injective hr3
      ((Projectivization.map_injective A.symm.toLinearMap A.symm.injective).comp pts.injective)
      hstd_q htor_q)

/-- Embedding of `cremonaConfig A pts` into `ℙ²(ℂ)` for general-position `pts` ($r \ge 3$)
and a vertex-aligning linear frame `A : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)`. -/
noncomputable def cremonaPtsEmb {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) (A : ℂ³ ≃ₗ[ℂ] ℂ³)
    (hA : ∀ k : Fin 3,
      Projectivization.map A.toLinearMap A.injective (stdThreePoints k) =
        pts ⟨k.1, by omega⟩) : Fin r ↪ ℙ² :=
  ⟨cremonaConfig A pts, cremonaConfig_injective hr3 hgp A hA⟩

@[simp, grind =] theorem cremonaPtsEmb_apply {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) (A : ℂ³ ≃ₗ[ℂ] ℂ³)
    (hA : ∀ k : Fin 3,
      Projectivization.map A.toLinearMap A.injective (stdThreePoints k) =
        pts ⟨k.1, by omega⟩) (i : Fin r) :
    cremonaPtsEmb hr3 hgp A hA i = cremonaConfig A pts i := by rfl

@[simp, grind =] theorem image_exceptionalCurve_complexPlaneBlowupCongr {r : ℕ}
    {pts₁ pts₂ : Fin r ↪ ℙ²} (h : ∀ i, pts₁ i = pts₂ i) (i : Fin r) :
    complexPlaneBlowupCongr h '' exceptionalCurve pts₁ i = exceptionalCurve pts₂ i := by
  ext y
  refine ⟨?_, fun hy ↦ ⟨(complexPlaneBlowupCongr h).symm y, ?_,
    (complexPlaneBlowupCongr h).apply_symm_apply y⟩⟩
  · rintro ⟨x, hx, rfl⟩
    rw [mem_exceptionalCurve_iff] at hx ⊢
    rw [blowdown_complexPlaneBlowupCongr, hx, h i]
  · rw [mem_exceptionalCurve_iff] at hy ⊢
    rw [blowdown_complexPlaneBlowupCongr_symm, hy, h i]

private lemma hstd_qEmb {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²} (A : ℂ³ ≃ₗ[ℂ] ℂ³)
    (hA : ∀ k : Fin 3,
      Projectivization.map A.toLinearMap A.injective (stdThreePoints k) = pts ⟨k.1, by omega⟩) :
    ∀ k : Fin 3,
      (pts.trans ⟨Projectivization.map A.symm.toLinearMap A.symm.injective,
        Projectivization.map_injective A.symm.toLinearMap A.symm.injective⟩) ⟨k.1, by omega⟩ =
        stdThreePoints k := fun k ↦ by
  simp only [Function.Embedding.trans_apply, Function.Embedding.coeFn_mk, ← hA k]
  exact projMap_symm A (stdThreePoints k)

private lemma htor_qEmb {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) (A : ℂ³ ≃ₗ[ℂ] ℂ³)
    (hA : ∀ k : Fin 3,
      Projectivization.map A.toLinearMap A.injective (stdThreePoints k) = pts ⟨k.1, by omega⟩) :
    ∀ j : Fin r, 3 ≤ j.1 →
      IsInCoordTorus
        ((pts.trans ⟨Projectivization.map A.symm.toLinearMap A.symm.injective,
          Projectivization.map_injective A.symm.toLinearMap A.symm.injective⟩) j) :=
  fun _ hj ↦ isInCoordTorus_of_isInDelPezzoGeneralPosition_stdThreePoints hr3
    (hgp.map_linearEquiv A.symm) (hstd_qEmb hr3 A hA) hj

/-- General-position framed quadratic Cremona biholomorphism
`ComplexPlaneBlowup pts ≃ₘ^ω ComplexPlaneBlowup (cremonaPtsEmb hr3 hgp A hA)`. -/
noncomputable def cremonaBlowupEquiv {r : ℕ} (hr3 : 3 ≤ r) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) (A : ℂ³ ≃ₗ[ℂ] ℂ³)
    (hA : ∀ k : Fin 3,
      Projectivization.map A.toLinearMap A.injective (stdThreePoints k) =
        pts ⟨k.1, by omega⟩) :
    ComplexPlaneBlowup pts ≃ₘ^ω⟮𝓘₂, 𝓘₂⟯
      ComplexPlaneBlowup (cremonaPtsEmb hr3 hgp A hA) :=
  let Afwd : ℙ² ↪ ℙ² := ⟨Projectivization.map A.toLinearMap A.injective,
    Projectivization.map_injective A.toLinearMap A.injective⟩
  let e1 := complexPlaneBlowupLinear pts A.symm
  let e2 := stdCremonaBlowupEquiv hr3 (hstd_qEmb hr3 A hA) (htor_qEmb hr3 hgp A hA)
  let e3 := complexPlaneBlowupLinear
    (stdCremonaPtsEmb hr3 (hstd_qEmb hr3 A hA) (htor_qEmb hr3 hgp A hA)) A
  let e4 : ComplexPlaneBlowup ((stdCremonaPtsEmb hr3 _ _).trans Afwd) ≃ₘ^ω⟮𝓘₂, 𝓘₂⟯
      ComplexPlaneBlowup (cremonaPtsEmb hr3 hgp A hA) :=
    complexPlaneBlowupCongr fun i ↦ by
      rw [cremonaPtsEmb_apply, cremonaConfig_eq_map_stdCremonaPoints A pts]
      simp only [Afwd, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk,
        stdCremonaPtsEmb_apply, Function.comp_apply]
      exact congrArg (fun fn ↦ Projectivization.map A.toLinearMap A.injective
        (stdCremonaPoints fn i)) (funext fun _ ↦ rfl)
  ((e1.trans e2).trans e3).trans e4

@[simp, grind =] theorem blowdown_cremonaBlowupEquiv_of_isInCoordTorus {r : ℕ} (hr3 : 3 ≤ r)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts) (A : ℂ³ ≃ₗ[ℂ] ℂ³)
    (hA : ∀ k : Fin 3,
      Projectivization.map A.toLinearMap A.injective (stdThreePoints k) = pts ⟨k.1, by omega⟩)
    {x : ComplexPlaneBlowup pts}
    (hx : IsInCoordTorus (Projectivization.map A.symm.toLinearMap A.symm.injective x.blowdown)) :
    (cremonaBlowupEquiv hr3 hgp A hA x).blowdown =
      Projectivization.map A.toLinearMap A.injective
        (cremonaPoint (Projectivization.map A.symm.toLinearMap A.symm.injective x.blowdown)) := by
  dsimp only [cremonaBlowupEquiv]
  simp only [Diffeomorph.coe_trans, Function.comp_apply, blowdown_complexPlaneBlowupCongr,
    blowdown_complexPlaneBlowupLinear]
  have hx' : IsInCoordTorus (complexPlaneBlowupLinear pts A.symm x).blowdown := by
    rwa [blowdown_complexPlaneBlowupLinear]
  rw [blowdown_stdCremonaBlowupEquiv_of_isInCoordTorus hr3 (hstd_qEmb hr3 A hA)
    (htor_qEmb hr3 hgp A hA) hx', blowdown_complexPlaneBlowupLinear]

@[simp, grind =] theorem blowdown_cremonaBlowupEquiv_symm_of_isInCoordTorus {r : ℕ} (hr3 : 3 ≤ r)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts) (A : ℂ³ ≃ₗ[ℂ] ℂ³)
    (hA : ∀ k : Fin 3,
      Projectivization.map A.toLinearMap A.injective (stdThreePoints k) = pts ⟨k.1, by omega⟩)
    {y : ComplexPlaneBlowup (cremonaPtsEmb hr3 hgp A hA)}
    (hy : IsInCoordTorus (Projectivization.map A.symm.toLinearMap A.symm.injective y.blowdown)) :
    ((cremonaBlowupEquiv hr3 hgp A hA).symm y).blowdown =
      Projectivization.map A.toLinearMap A.injective
        (cremonaPoint (Projectivization.map A.symm.toLinearMap A.symm.injective y.blowdown)) := by
  dsimp only [cremonaBlowupEquiv]
  simp only [Diffeomorph.symm_trans', Diffeomorph.coe_trans, Function.comp_apply]
  rw [blowdown_complexPlaneBlowupLinear_symm,
    blowdown_stdCremonaBlowupEquiv_symm_of_isInCoordTorus hr3 (hstd_qEmb hr3 A hA)
      (htor_qEmb hr3 hgp A hA) (by
        rwa [blowdown_complexPlaneBlowupLinear_symm, blowdown_complexPlaneBlowupCongr_symm]),
    blowdown_complexPlaneBlowupLinear_symm, blowdown_complexPlaneBlowupCongr_symm,
    LinearEquiv.symm_symm]

/-- Image of `exceptionalCurve pts i` ($i \ge 3$) under `cremonaBlowupEquiv` equals
`exceptionalCurve (cremonaPtsEmb ...) i`. -/
theorem image_exceptionalCurve_cremonaBlowupEquiv_ge {r : ℕ} (hr3 : 3 ≤ r)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts) (A : ℂ³ ≃ₗ[ℂ] ℂ³)
    (hA : ∀ k : Fin 3,
      Projectivization.map A.toLinearMap A.injective (stdThreePoints k) = pts ⟨k.1, by omega⟩)
    {i : Fin r} (hi : 3 ≤ i.1) :
    cremonaBlowupEquiv hr3 hgp A hA '' exceptionalCurve pts i =
      exceptionalCurve (cremonaPtsEmb hr3 hgp A hA) i := by
  dsimp only [cremonaBlowupEquiv]
  simp only [Diffeomorph.coe_trans, Set.image_comp,
    image_exceptionalCurve_complexPlaneBlowupLinear,
    image_exceptionalCurve_stdCremonaBlowupEquiv_ge hr3 (hstd_qEmb hr3 A hA)
      (htor_qEmb hr3 hgp A hA) hi,
    image_exceptionalCurve_complexPlaneBlowupCongr]

/-- Away from `Set.range (cremonaPtsEmb ...)`, `cremonaBlowupEquiv '' exceptionalCurve pts k`
($k < 3$) coincides with the hyperplane `{y | (A⁻¹ y.blowdown).rep k = 0}`. -/
theorem mem_image_exceptionalCurve_cremonaBlowupEquiv_of_not_mem_range {r : ℕ} (hr3 : 3 ≤ r)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts) (A : ℂ³ ≃ₗ[ℂ] ℂ³)
    (hA : ∀ k : Fin 3,
      Projectivization.map A.toLinearMap A.injective (stdThreePoints k) = pts ⟨k.1, by omega⟩)
    (k : Fin 3) {y : ComplexPlaneBlowup (cremonaPtsEmb hr3 hgp A hA)}
    (hy : y.blowdown ∉ Set.range (cremonaPtsEmb hr3 hgp A hA)) :
    y ∈ cremonaBlowupEquiv hr3 hgp A hA '' exceptionalCurve pts ⟨k.1, by omega⟩ ↔
      (Projectivization.map A.symm.toLinearMap A.symm.injective y.blowdown).rep k = 0 := by
  let Afwd : ℙ² ↪ ℙ² := ⟨Projectivization.map A.toLinearMap A.injective,
    Projectivization.map_injective A.toLinearMap A.injective⟩
  let qEmb := pts.trans ⟨Projectivization.map A.symm.toLinearMap A.symm.injective,
    Projectivization.map_injective A.symm.toLinearMap A.symm.injective⟩
  let sEmb := stdCremonaPtsEmb hr3 (hstd_qEmb hr3 A hA) (htor_qEmb hr3 hgp A hA)
  let e1 := complexPlaneBlowupLinear pts A.symm
  let e2 := stdCremonaBlowupEquiv hr3 (hstd_qEmb hr3 A hA) (htor_qEmb hr3 hgp A hA)
  let e3 := complexPlaneBlowupLinear sEmb A
  let e4 : ComplexPlaneBlowup (sEmb.trans Afwd) ≃ₘ^ω⟮𝓘₂, 𝓘₂⟯
      ComplexPlaneBlowup (cremonaPtsEmb hr3 hgp A hA) :=
    complexPlaneBlowupCongr fun i ↦ by
      rw [cremonaPtsEmb_apply, cremonaConfig_eq_map_stdCremonaPoints A pts]
      simp only [Afwd, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk, sEmb,
        stdCremonaPtsEmb_apply, Function.comp_apply]
      exact congrArg (fun fn ↦ Projectivization.map A.toLinearMap A.injective
        (stdCremonaPoints fn i)) (funext fun _ ↦ rfl)
  let y₀ : ComplexPlaneBlowup sEmb := e3.symm (e4.symm y)
  have hy₀_bd : y₀.blowdown =
      Projectivization.map A.symm.toLinearMap A.symm.injective y.blowdown := by
    dsimp [y₀, e3, e4]
    rw [blowdown_complexPlaneBlowupLinear_symm, blowdown_complexPlaneBlowupCongr_symm]
  have hy₀_not : y₀.blowdown ∉ Set.range sEmb := by
    rintro ⟨i, hi⟩; apply hy; refine ⟨i, ?_⟩
    have := congrArg (Projectivization.map A.toLinearMap A.injective) hi
    rw [hy₀_bd, projMap_apply_symm A] at this
    simpa [sEmb, stdCremonaPtsEmb_apply, cremonaPtsEmb_apply,
      cremonaConfig_eq_map_stdCremonaPoints A pts] using this
  have himg : cremonaBlowupEquiv hr3 hgp A hA '' exceptionalCurve pts ⟨k.1, by omega⟩ =
      (e3.trans e4) '' (e2 '' exceptionalCurve qEmb ⟨k.1, by omega⟩) := by
    change ((e1.trans e2).trans (e3.trans e4)) '' exceptionalCurve pts ⟨k.1, by omega⟩ = _
    simp only [Diffeomorph.coe_trans, Set.image_comp]
    rw [image_exceptionalCurve_complexPlaneBlowupLinear]
  rw [himg]
  constructor
  · rintro ⟨z, hz, hzy⟩
    have hz_eq : z = y₀ := (e3.trans e4).injective (hzy.trans (by simp [y₀]))
    subst hz_eq
    rw [← hy₀_bd]
    exact (mem_image_exceptionalCurve_stdCremonaBlowupEquiv_of_not_mem_range hr3
      (hstd_qEmb hr3 A hA) (htor_qEmb hr3 hgp A hA) k hy₀_not).mp hz
  · intro hk0
    refine ⟨y₀, (mem_image_exceptionalCurve_stdCremonaBlowupEquiv_of_not_mem_range hr3
      (hstd_qEmb hr3 A hA) (htor_qEmb hr3 hgp A hA) k hy₀_not).mpr (hy₀_bd ▸ hk0), ?_⟩
    simp [y₀]

/-- Finite locus on `exceptionalCurve pts ⟨k, _⟩` ($k < 3$) mapping into `Set.range pts'`
under `cremonaBlowupEquiv`. -/
theorem finite_exceptionalCurve_blowdown_mem_range_cremonaConfig {r : ℕ} (hr3 : 3 ≤ r)
    {pts : Fin r ↪ ℙ²} (hgp : IsInDelPezzoGeneralPosition pts) (A : ℂ³ ≃ₗ[ℂ] ℂ³)
    (hA : ∀ k : Fin 3,
      Projectivization.map A.toLinearMap A.injective (stdThreePoints k) = pts ⟨k.1, by omega⟩)
    (k : Fin 3) :
    {x : ComplexPlaneBlowup pts | x ∈ exceptionalCurve pts ⟨k.1, by omega⟩ ∧
      (cremonaBlowupEquiv hr3 hgp A hA x).blowdown ∈
        Set.range (cremonaPtsEmb hr3 hgp A hA)}.Finite := by
  let e1 := complexPlaneBlowupLinear pts A.symm
  let e2 := stdCremonaBlowupEquiv hr3 (hstd_qEmb hr3 A hA) (htor_qEmb hr3 hgp A hA)
  let sEmb := stdCremonaPtsEmb hr3 (hstd_qEmb hr3 A hA) (htor_qEmb hr3 hgp A hA)
  have hfin := finite_exceptionalCurve_blowdown_mem_range_cremona hr3
    (hstd_qEmb hr3 A hA) (htor_qEmb hr3 hgp A hA) k
  refine (hfin.preimage (e1.injective.injOn)).subset ?_
  rintro x ⟨hx, ⟨i, hi⟩⟩
  refine ⟨?_, ⟨i, ?_⟩⟩
  · change (e1 x).blowdown = _
    rw [blowdown_complexPlaneBlowupLinear, mem_exceptionalCurve_iff.mp hx]
    rfl
  · have hbd : (cremonaBlowupEquiv hr3 hgp A hA x).blowdown =
        Projectivization.map A.toLinearMap A.injective (e2 (e1 x)).blowdown := by
      dsimp only [cremonaBlowupEquiv]
      simp only [Diffeomorph.coe_trans, Function.comp_apply, blowdown_complexPlaneBlowupCongr,
        blowdown_complexPlaneBlowupLinear]
      rfl
    rw [cremonaPtsEmb_apply, cremonaConfig_eq_map_stdCremonaPoints A pts, hbd] at hi
    rw [show sEmb i = stdCremonaPoints (Projectivization.map A.symm.toLinearMap A.symm.injective ∘
      pts) i from stdCremonaPtsEmb_apply hr3 (hstd_qEmb hr3 A hA) (htor_qEmb hr3 hgp A hA) i]
    exact Projectivization.map_injective A.toLinearMap A.injective hi

end FramedCremona

section WeylWordsAndTransport

/-- Constructive word presentation of elements in `delPezzoWeylGroup r` using coordinate
permutations and standard three-point Cremona generators. -/
inductive DelPezzoWeylWord (r : ℕ) : Type
  | nil : DelPezzoWeylWord r
  | perm : Equiv.Perm (Fin r) → DelPezzoWeylWord r → DelPezzoWeylWord r
  | cremona : 3 ≤ r → DelPezzoWeylWord r → DelPezzoWeylWord r

namespace DelPezzoWeylWord

/-- Evaluation homomorphism sending a Weyl word to an element of `delPezzoWeylGroup r`. -/
noncomputable def eval {r : ℕ} : DelPezzoWeylWord r → delPezzoWeylGroup r
  | .nil => 1
  | .perm σ w => ⟨delPezzoPermEquiv r σ, delPezzoPermEquiv_mem_delPezzoWeylGroup r σ⟩ * w.eval
  | .cremona hr w =>
    ⟨delPezzoCremonaEquiv r hr, delPezzoCremonaEquiv_mem_delPezzoWeylGroup r hr⟩ * w.eval

@[simp, grind =] theorem eval_nil (r : ℕ) : (nil : DelPezzoWeylWord r).eval = 1 := by rfl

@[simp, grind =] theorem eval_perm {r : ℕ} (σ : Equiv.Perm (Fin r)) (w : DelPezzoWeylWord r) :
    (perm σ w).eval =
      ⟨delPezzoPermEquiv r σ, delPezzoPermEquiv_mem_delPezzoWeylGroup r σ⟩ * w.eval := by rfl

@[simp, grind =] theorem eval_cremona {r : ℕ} (hr : 3 ≤ r) (w : DelPezzoWeylWord r) :
    (cremona hr w).eval =
      ⟨delPezzoCremonaEquiv r hr, delPezzoCremonaEquiv_mem_delPezzoWeylGroup r hr⟩ *
        w.eval := by rfl

/-- Concatenation of Weyl words. -/
def append {r : ℕ} : DelPezzoWeylWord r → DelPezzoWeylWord r → DelPezzoWeylWord r
  | .nil, w₂ => w₂
  | .perm σ w₁, w₂ => .perm σ (w₁.append w₂)
  | .cremona hr w₁, w₂ => .cremona hr (w₁.append w₂)

@[simp, grind =] theorem eval_append {r : ℕ} (w₁ w₂ : DelPezzoWeylWord r) :
    (w₁.append w₂).eval = w₁.eval * w₂.eval := by
  induction w₁ with
  | nil => simp [append]
  | perm σ w₁ ih => simp [append, ih, mul_assoc]
  | cremona hr w₁ ih => simp [append, ih, mul_assoc]

/-- Reversed inverse word in `DelPezzoWeylWord r`. -/
def inv {r : ℕ} : DelPezzoWeylWord r → DelPezzoWeylWord r
  | .nil => .nil
  | .perm σ w => w.inv.append (.perm σ⁻¹ .nil)
  | .cremona hr w => w.inv.append (.cremona hr .nil)

@[simp, grind =] theorem eval_inv {r : ℕ} (w : DelPezzoWeylWord r) :
    w.inv.eval = (w.eval)⁻¹ := by
  induction w with
  | nil => simp [inv]
  | perm σ w ih =>
    simp only [inv, eval_append, eval_perm, eval_nil, mul_one, ih, mul_inv_rev]
    congr 1
  | cremona hr w ih =>
    simp only [inv, eval_append, eval_cremona, eval_nil, mul_one, ih, mul_inv_rev]
    congr 1

/-- Surjectivity of `DelPezzoWeylWord.eval` onto `delPezzoWeylGroup r`. -/
theorem exists_eval_eq_of_mem {r : ℕ} {g : (ℤ × (Fin r → ℤ)) ≃ₗ[ℤ] (ℤ × (Fin r → ℤ))}
    (hg : g ∈ delPezzoWeylGroup r) :
    ∃ w : DelPezzoWeylWord r, w.eval.1 = g := by
  induction hg using Subgroup.closure_induction with
  | mem _ hmem =>
    rcases mem_delPezzoWeylGen_iff.mp hmem with ⟨i, rfl⟩ | ⟨hr, rfl⟩
    · refine ⟨.perm (Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩) .nil, ?_⟩
      simp [delPezzoSwapReflection_def]
    · exact ⟨.cremona hr .nil, by simp⟩
  | one => exact ⟨.nil, rfl⟩
  | mul _ _ _ _ ih₁ ih₂ =>
    obtain ⟨w₁, hw₁⟩ := ih₁
    obtain ⟨w₂, hw₂⟩ := ih₂
    exact ⟨w₁.append w₂, by simp [hw₁, hw₂]⟩
  | inv _ _ ih =>
    obtain ⟨w, hw⟩ := ih
    exact ⟨w.inv, by simp [eval_inv, hw]⟩

end DelPezzoWeylWord

private noncomputable def weylWordConfig {r : ℕ} (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) :
    DelPezzoWeylWord r → { q : Fin r ↪ ℙ² // IsInDelPezzoGeneralPosition q }
  | .nil => ⟨pts, hgp⟩
  | .perm σ w =>
    let c := weylWordConfig hr8 hgp w
    ⟨σ.symm.toEmbedding.trans c.1,
      (isInDelPezzoGeneralPosition_comp_perm_iff σ.symm).mpr c.2⟩
  | .cremona hr3 w =>
    let c := weylWordConfig hr8 hgp w
    let A := cremonaFrameEquiv hr3 c.2
    ⟨cremonaPtsEmb hr3 c.2 A (cremonaFrameEquiv_spec hr3 c.2), by
      rw [show (cremonaPtsEmb hr3 c.2 A (cremonaFrameEquiv_spec hr3 c.2) : Fin r → ℙ²) =
          cremonaConfig A c.1 from
        funext (cremonaPtsEmb_apply hr3 c.2 A (cremonaFrameEquiv_spec hr3 c.2))]
      exact c.2.cremonaConfig_cremonaFrameEquiv hr3 hr8⟩

/-- Base-point configuration transformed along a Weyl word `w : DelPezzoWeylWord r`. -/
noncomputable def weylWordPts {r : ℕ} (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) (w : DelPezzoWeylWord r) : Fin r ↪ ℙ² :=
  (weylWordConfig hr8 hgp w).1

/-- Preservation of del Pezzo general position along `weylWordPts`. -/
theorem isInDelPezzoGeneralPosition_weylWordPts {r : ℕ} (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) (w : DelPezzoWeylWord r) :
    IsInDelPezzoGeneralPosition (weylWordPts hr8 hgp w) :=
  (weylWordConfig hr8 hgp w).2

@[simp, grind =] theorem weylWordPts_nil {r : ℕ} (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) (i : Fin r) :
    weylWordPts hr8 hgp .nil i = pts i := by rfl

@[simp, grind =] theorem weylWordPts_perm {r : ℕ} (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) (σ : Equiv.Perm (Fin r)) (w : DelPezzoWeylWord r)
    (i : Fin r) :
    weylWordPts hr8 hgp (.perm σ w) i = weylWordPts hr8 hgp w (σ.symm i) := by rfl

@[simp, grind =] theorem weylWordPts_cremona {r : ℕ} (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) (hr3 : 3 ≤ r) (w : DelPezzoWeylWord r) (i : Fin r) :
    weylWordPts hr8 hgp (.cremona hr3 w) i =
      cremonaPtsEmb hr3 (isInDelPezzoGeneralPosition_weylWordPts hr8 hgp w)
        (cremonaFrameEquiv hr3 (isInDelPezzoGeneralPosition_weylWordPts hr8 hgp w))
        (cremonaFrameEquiv_spec hr3 (isInDelPezzoGeneralPosition_weylWordPts hr8 hgp w)) i := by
  rfl

/-- Global biholomorphism `ComplexPlaneBlowup pts ≃ₘ^ω ComplexPlaneBlowup (weylWordPts hr8 hgp w)`
realizing any Weyl-group word `w : DelPezzoWeylWord r`. -/
noncomputable def weylWordBlowupEquiv {r : ℕ} (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) :
    (w : DelPezzoWeylWord r) →
      ComplexPlaneBlowup pts ≃ₘ^ω⟮𝓘₂, 𝓘₂⟯ ComplexPlaneBlowup (weylWordPts hr8 hgp w)
  | .nil => complexPlaneBlowupCongr (fun i ↦ (weylWordPts_nil hr8 hgp i).symm)
  | .perm σ w =>
    ((weylWordBlowupEquiv hr8 hgp w).trans
      (complexPlaneBlowupPerm (weylWordPts hr8 hgp w) σ)).trans
      (complexPlaneBlowupCongr (fun i ↦ (weylWordPts_perm hr8 hgp σ w i).symm))
  | .cremona hr3 w =>
    let hgp_w := isInDelPezzoGeneralPosition_weylWordPts hr8 hgp w
    let eC := cremonaBlowupEquiv hr3 hgp_w (cremonaFrameEquiv hr3 hgp_w)
      (cremonaFrameEquiv_spec hr3 hgp_w)
    ((weylWordBlowupEquiv hr8 hgp w).trans eC).trans
      (complexPlaneBlowupCongr (fun i ↦ (weylWordPts_cremona hr8 hgp hr3 w i).symm))

@[simp] theorem weylWordBlowupEquiv_nil_eq {r : ℕ} (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) :
    weylWordBlowupEquiv hr8 hgp .nil =
      complexPlaneBlowupCongr (fun i ↦ (weylWordPts_nil hr8 hgp i).symm) := by rfl

@[simp] theorem weylWordBlowupEquiv_perm_eq {r : ℕ} (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) (σ : Equiv.Perm (Fin r)) (w : DelPezzoWeylWord r) :
    weylWordBlowupEquiv hr8 hgp (.perm σ w) =
      ((weylWordBlowupEquiv hr8 hgp w).trans
        (complexPlaneBlowupPerm (weylWordPts hr8 hgp w) σ)).trans
        (complexPlaneBlowupCongr (fun i ↦ (weylWordPts_perm hr8 hgp σ w i).symm)) := by rfl

@[simp] theorem weylWordBlowupEquiv_cremona_eq {r : ℕ} (hr8 : r ≤ 8) {pts : Fin r ↪ ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) (hr3 : 3 ≤ r) (w : DelPezzoWeylWord r) :
    let hgp_w := isInDelPezzoGeneralPosition_weylWordPts hr8 hgp w
    weylWordBlowupEquiv hr8 hgp (.cremona hr3 w) =
      ((weylWordBlowupEquiv hr8 hgp w).trans
        (cremonaBlowupEquiv hr3 hgp_w (cremonaFrameEquiv hr3 hgp_w)
          (cremonaFrameEquiv_spec hr3 hgp_w))).trans
        (complexPlaneBlowupCongr (fun i ↦ (weylWordPts_cremona hr8 hgp hr3 w i).symm)) := by rfl

end WeylWordsAndTransport

end AlgebraicGeometry
