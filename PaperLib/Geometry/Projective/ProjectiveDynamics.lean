module

public import TauCeti.Topology.Algebra.Projectivization

import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Projective Transformations and Convergence Dynamics

This module develops projective endomorphisms and convergence dynamics following W. M. Goldman,
*Geometric Structures on Manifolds* (AMS GSM 227, 2022), Chapters 2–3, proved under standard Lean
axioms:

- The indeterminacy locus `PaperLib.Projectivization.indeterminacyLocus`, singular and automorphic
  projective transformations (`PaperLib.Projectivization.IsSingularProj`,
  `PaperLib.Projectivization.IsAutProj`), and the partially defined evaluation map
  `PaperLib.Projectivization.projEval` on `ℙ F (V →L[F] V)`.
- The explicit parabolic sequence `φₙ(x) = x / (1 - n x)` on `ℙ¹(F)`
  (`PaperLib.Projectivization.phiEnd`), showing pointwise convergence to `[0 : 1]` everywhere,
  failure of uniform convergence on any subset containing a sequence approaching `[0 : 1]`, and
  convergence in `End(ℙ¹(F))` to the singular transformation `φ_∞`
  (`PaperLib.Projectivization.phiInfty`).
- In arbitrary finite dimension over `ℝ` or `ℂ`, any sequence of projective automorphisms
  converging in `End(ℙ(V))` to a singular limit fails to converge uniformly on any open set
  meeting the indeterminacy locus
  (`PaperLib.Projectivization.not_tendstoUniformly_of_tendsto_singular`,
  `PaperLib.Projectivization.projective_transformations_convergence`).

## Main definitions

- `PaperLib.Projectivization.indeterminacyLocus`, `PaperLib.Projectivization.IsSingularProj`,
  `PaperLib.Projectivization.IsAutProj`, `PaperLib.Projectivization.projEval`
- `PaperLib.Projectivization.affineCoord`, `PaperLib.Projectivization.phiMap`,
  `PaperLib.Projectivization.phiEnd`, `PaperLib.Projectivization.phiInftyMap`,
  `PaperLib.Projectivization.phiInfty`

## Main results

- `PaperLib.Projectivization.continuous_projEval_of_isAutProj`,
  `PaperLib.Projectivization.isAutProj_phiEnd`
- `PaperLib.Projectivization.tendsto_projEval_phiEnd`,
  `PaperLib.Projectivization.not_tendstoUniformly_projEval_phiEnd`,
  `PaperLib.Projectivization.phiInfty_properties_and_tendsto`,
  `PaperLib.Projectivization.not_tendstoUniformly_of_tendsto_singular`,
  `PaperLib.Projectivization.projective_transformations_convergence`,
  `PaperLib.Projectivization.exists_isAutProj_and_isSingularProj`

## References

- W. M. Goldman, *Geometric Structures on Manifolds*, Graduate Studies in Mathematics 227,
  American Mathematical Society, 2022, Chapters 2–3.
-/

public section

open Filter Set Topology
open scoped LinearAlgebra.Projectivization

/-! ### Private helpers for projective representatives and uniform convergence -/

private lemma rep_smul_of_mk (K : Type*) {W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (w : W) (hw : w ≠ 0) :
    ∃ c : Kˣ, (Projectivization.mk K w hw).rep = (c : K) • w := by
  have h := (Projectivization.mk_eq_mk_iff K (Projectivization.mk K w hw).rep w
    (Projectivization.rep_ne_zero _) hw).mp (Projectivization.mk_rep _)
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc.symm⟩

private lemma tendsto_inv_natCast_rclike (F : Type*) [RCLike F] :
    Tendsto (fun n : ℕ ↦ (n : F)⁻¹) atTop (nhds 0) := by
  have h : Tendsto (fun n : ℕ ↦ (algebraMap ℝ F) ((n : ℝ)⁻¹))
      atTop (nhds ((algebraMap ℝ F) 0)) :=
    (RCLike.continuous_ofReal.tendsto 0).comp
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  simpa only [map_inv₀, map_natCast, map_zero] using h

private lemma tendsto_proj_of_eventually_mk {K W : Type*} [DivisionRing K] [AddCommGroup W]
    [Module K W] [TopologicalSpace W] {f : ℕ → ℙ K W} {u : ℕ → W} (hu : ∀ n, u n ≠ 0)
    {w : W} (hw : w ≠ 0) (hf : ∀ᶠ n in atTop, f n = Projectivization.mk K (u n) (hu n))
    (hu_lim : Tendsto u atTop (nhds w)) :
    Tendsto f atTop (nhds (Projectivization.mk K w hw)) :=
  ((Projectivization.continuous_mk'.tendsto ⟨w, hw⟩).comp (tendsto_subtype_rng.mpr hu_lim)).congr'
    (hf.mono fun _ h ↦ h.symm)

private lemma tendsto_apply_seq_of_tendstoUniformly {α β ι κ : Type*} [UniformSpace β]
    {F : ι → α → β} {f : α → β} {p : Filter ι} {q : Filter κ}
    (hf : TendstoUniformly F f p) {idx : κ → ι} (hidx : Tendsto idx q p)
    {x : κ → α} {a : β} (hx : ∀ᶠ j in q, f (x j) = a) :
    Tendsto (fun j ↦ F (idx j) (x j)) q (nhds a) := by
  rw [nhds_eq_comap_uniformity, tendsto_comap_iff, tendsto_iff_forall_eventually_mem]
  intro U hU
  filter_upwards [hidx.eventually (hf U hU), hx] with j hj hxj
  simpa only [Function.comp_apply, hxj] using hj (x j)

private lemma clm_isUnit_apply_ne_zero {F V : Type*} [NontriviallyNormedField F]
    [NormedAddCommGroup V] [NormedSpace F V] {A : V →L[F] V} (hA : IsUnit A)
    {v : V} (hv : v ≠ 0) : A v ≠ 0 := by
  obtain ⟨u, rfl⟩ := hA
  intro h
  apply hv
  have h1 : (↑u⁻¹ : V →L[F] V) ((↑u : V →L[F] V) v) = 0 := by rw [h, map_zero]
  have h2 : ((↑u⁻¹ : V →L[F] V) * ↑u) v = 0 := h1
  rw [Units.inv_mul, one_apply_eq_self] at h2
  exact h2

namespace PaperLib.Projectivization

open _root_.Projectivization

/-! ### Projective endomorphisms and convergence dynamics -/

section ProjectiveEndomorphisms

variable {F V : Type*} [NontriviallyNormedField F] [NormedAddCommGroup V] [NormedSpace F V]

/-- The indeterminacy locus `𝕌([A]) = ℙ(ker A)` of a projective endomorphism
`g = [A] ∈ ℙ F (V →L[F] V)`. -/
def indeterminacyLocus (g : ℙ F (V →L[F] V)) : Set (ℙ F V) :=
  {p : ℙ F V | g.rep p.rep = 0}

/-- Definitional unfolding of `PaperLib.Projectivization.indeterminacyLocus`. -/
theorem indeterminacyLocus_def (g : ℙ F (V →L[F] V)) :
    indeterminacyLocus g = {p : ℙ F V | g.rep p.rep = 0} := by rfl

/-- Membership characterization for `PaperLib.Projectivization.indeterminacyLocus`. -/
@[simp, grind =]
theorem mem_indeterminacyLocus_iff (g : ℙ F (V →L[F] V)) (p : ℙ F V) :
    p ∈ indeterminacyLocus g ↔ g.rep p.rep = 0 := Iff.rfl

/-- Indeterminacy membership in terms of an explicit nonzero continuous linear representative. -/
theorem mem_indeterminacyLocus_mk_iff {A : V →L[F] V} (hA : A ≠ 0) (p : ℙ F V) :
    p ∈ indeterminacyLocus (mk F A hA) ↔ A p.rep = 0 := by
  obtain ⟨cA, hcA⟩ := rep_smul_of_mk F A hA
  simp only [mem_indeterminacyLocus_iff, hcA, smul_apply, smul_eq_zero,
    cA.ne_zero, false_or]

/-- A projective endomorphism `g = [A] ∈ ℙ F (V →L[F] V)` is singular if `A` is not a unit. -/
def IsSingularProj (g : ℙ F (V →L[F] V)) : Prop :=
  ¬ IsUnit g.rep

/-- Definitional unfolding of `PaperLib.Projectivization.IsSingularProj`. -/
theorem isSingularProj_def (g : ℙ F (V →L[F] V)) :
    IsSingularProj g = ¬ IsUnit g.rep := by rfl

/-- Characterization of `PaperLib.Projectivization.IsSingularProj`. -/
@[simp, grind =]
theorem isSingularProj_iff (g : ℙ F (V →L[F] V)) :
    IsSingularProj g ↔ ¬ IsUnit g.rep := Iff.rfl

/-- A projective endomorphism `g = [A] ∈ ℙ F (V →L[F] V)` is a projective automorphism if `A` is
invertible (`IsUnit A`). -/
def IsAutProj (g : ℙ F (V →L[F] V)) : Prop :=
  IsUnit g.rep

/-- Definitional unfolding of `PaperLib.Projectivization.IsAutProj`. -/
theorem isAutProj_def (g : ℙ F (V →L[F] V)) :
    IsAutProj g = IsUnit g.rep := by rfl

/-- Characterization of `PaperLib.Projectivization.IsAutProj`. -/
@[simp, grind =]
theorem isAutProj_iff (g : ℙ F (V →L[F] V)) :
    IsAutProj g ↔ IsUnit g.rep := Iff.rfl

/-- A projective endomorphism is singular if and only if it is not a projective automorphism. -/
theorem isSingularProj_iff_not_isAutProj (g : ℙ F (V →L[F] V)) :
    IsSingularProj g ↔ ¬ IsAutProj g := Iff.rfl

/-- A projective automorphism has empty indeterminacy locus. -/
theorem indeterminacyLocus_eq_empty_of_isAutProj {g : ℙ F (V →L[F] V)} (hg : IsAutProj g) :
    indeterminacyLocus g = ∅ := by
  ext p
  simp only [mem_indeterminacyLocus_iff, mem_empty_iff_false, iff_false]
  exact clm_isUnit_apply_ne_zero hg p.rep_ne_zero

/-- The partially defined projective transformation `[v] ↦ [A v]` associated to
`g = [A] ∈ ℙ F (V →L[F] V)`, returning `[A v]` off the indeterminacy locus `𝕌(g)` and `p` on
`𝕌(g)`. -/
noncomputable def projEval (g : ℙ F (V →L[F] V)) (p : ℙ F V) : ℙ F V := by
  classical exact if h : g.rep p.rep ≠ 0 then mk F (g.rep p.rep) h else p

/-- Definitional unfolding of `PaperLib.Projectivization.projEval`. -/
theorem projEval_def (g : ℙ F (V →L[F] V)) (p : ℙ F V) :
    projEval g p = by
      classical exact if h : g.rep p.rep ≠ 0 then mk F (g.rep p.rep) h else p := by rfl

/-- Evaluating `projEval [A]` at `p` when `A p.rep ≠ 0`. -/
theorem projEval_mk_rep_of_ne_zero {A : V →L[F] V} (hA : A ≠ 0) (p : ℙ F V) (hAp : A p.rep ≠ 0) :
    projEval (mk F A hA) p = mk F (A p.rep) hAp := by
  classical
  obtain ⟨cA, hcA⟩ := rep_smul_of_mk F A hA
  have hne : (mk F A hA).rep p.rep ≠ 0 := by
    rw [hcA, smul_apply]
    exact smul_ne_zero cA.ne_zero hAp
  simp only [projEval, dite_eq_left hne, mk_eq_mk_iff]
  exact ⟨cA, by rw [hcA, smul_apply]; rfl⟩

/-- Evaluating `projEval [A]` at `[v]` when `A v ≠ 0`. -/
theorem projEval_mk_of_apply_ne_zero {A : V →L[F] V} (hA : A ≠ 0) {v : V} (hv : v ≠ 0)
    (hAv : A v ≠ 0) :
    projEval (mk F A hA) (mk F v hv) = mk F (A v) hAv := by
  obtain ⟨cv, hcv⟩ := rep_smul_of_mk F v hv
  have hAp : A (mk F v hv).rep ≠ 0 := by
    rw [hcv, map_smul]
    exact smul_ne_zero cv.ne_zero hAv
  rw [projEval_mk_rep_of_ne_zero hA _ hAp, mk_eq_mk_iff]
  exact ⟨cv, by rw [hcv, map_smul]; rfl⟩

/-- Every projective automorphism acts continuously on `ℙ F V`. -/
theorem continuous_projEval_of_isAutProj {g : ℙ F (V →L[F] V)} (hg : IsAutProj g) :
    Continuous (projEval g) := by
  rw [_root_.Projectivization.continuous_iff]
  let lift : {v : V // v ≠ 0} → {v : V // v ≠ 0} :=
    fun v ↦ ⟨g.rep v.1, clm_isUnit_apply_ne_zero hg v.2⟩
  have hlift : Continuous lift :=
    Continuous.subtype_mk (g.rep.continuous.comp continuous_subtype_val) _
  have hcomp : projEval g ∘ mk' F = mk' F ∘ lift := by
    ext v
    conv_lhs => rw [Function.comp_apply, ← mk_rep g]
    exact projEval_mk_of_apply_ne_zero g.rep_ne_zero v.2 _
  rw [hcomp]
  exact continuous_mk'.comp hlift

end ProjectiveEndomorphisms

/-! ### The explicit parabolic sequence `φₙ(x) = x / (1 - n x)` on `ℙ¹(F)` -/

section ParabolicSequence

/-- The affine coordinate embedding `x ↦ [x : 1]` into `ℙ¹(F) = ℙ F (Fin 2 → F)`. -/
def affineCoord {F : Type*} [Field F] (x : F) : ℙ F (Fin 2 → F) :=
  mk F ![x, 1] (fun h ↦ one_ne_zero (congrFun h 1))

/-- Definitional unfolding of `PaperLib.Projectivization.affineCoord`. -/
theorem affineCoord_def {F : Type*} [Field F] (x : F) :
    affineCoord x = mk F ![x, 1] (fun h ↦ one_ne_zero (congrFun h 1)) := by rfl

/-- The continuous linear endomorphism `(a, b) ↦ (a, -n a + b)` representing
`φₙ(x) = x / (1 - n x)`. -/
noncomputable def phiMap (F : Type*) [NontriviallyNormedField F] (n : ℕ) :
    (Fin 2 → F) →L[F] (Fin 2 → F) :=
  { toFun := fun v ↦ ![v 0, -(n : F) * v 0 + v 1]
    map_add' := fun u v ↦ by
      ext i; fin_cases i
      · simp
      · simp; ring
    map_smul' := fun c v ↦ by
      ext i; fin_cases i
      · simp
      · simp; ring
    cont := continuous_pi fun i ↦ by
      fin_cases i
      · exact continuous_apply 0
      · exact (continuous_const.mul (continuous_apply 0)).add (continuous_apply 1) }

@[simp]
theorem phiMap_apply {F : Type*} [NontriviallyNormedField F] (n : ℕ) (v : Fin 2 → F) :
    phiMap F n v = ![v 0, -(n : F) * v 0 + v 1] := by rfl

/-- The endomorphism `phiMap F n` is nonzero for every `n`. -/
theorem phiMap_ne_zero (F : Type*) [NontriviallyNormedField F] (n : ℕ) :
    phiMap F n ≠ 0 := by
  intro h
  have h1 := congrFun (DFunLike.congr_fun h ![0, 1]) 1
  simp only [phiMap_apply, Matrix.cons_val_zero, mul_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, zero_add, zero_apply, Pi.zero_apply,
    one_ne_zero] at h1

private lemma phiMap_apply_ne_zero {F : Type*} [NontriviallyNormedField F] (n : ℕ)
    {v : Fin 2 → F} (hv : v ≠ 0) : phiMap F n v ≠ 0 := by
  intro h
  have h0 : v 0 = 0 := congrFun h 0
  have h1 : -(n : F) * v 0 + v 1 = 0 := congrFun h 1
  rw [h0, mul_zero, zero_add] at h1
  exact hv (by ext i; fin_cases i <;> assumption)

/-- The projective automorphism `φₙ ∈ ℙ F ((Fin 2 → F) →L[F] (Fin 2 → F))` given in affine
coordinates by `φₙ(x) = x / (1 - n x)`. -/
@[expose] noncomputable def phiEnd (F : Type*) [NontriviallyNormedField F] (n : ℕ) :
    ℙ F ((Fin 2 → F) →L[F] (Fin 2 → F)) :=
  mk F (phiMap F n) (phiMap_ne_zero F n)

/-- Each `φₙ` is a projective automorphism of `ℙ¹(F)` (positive witness for `IsAutProj`). -/
theorem isAutProj_phiEnd (F : Type*) [NontriviallyNormedField F] (n : ℕ) :
    IsAutProj (phiEnd F n) := by
  obtain ⟨c, hc⟩ := rep_smul_of_mk F (phiMap F n) (phiMap_ne_zero F n)
  rw [isAutProj_iff, phiEnd, hc]
  let invMap : (Fin 2 → F) →L[F] (Fin 2 → F) :=
    { toFun := fun v ↦ ![(c : F)⁻¹ * v 0, (c : F)⁻¹ * ((n : F) * v 0 + v 1)]
      map_add' := fun u v ↦ by
        ext i; fin_cases i
        · simp; ring
        · simp; ring
      map_smul' := fun r v ↦ by
        ext i; fin_cases i
        · simp; ring
        · simp; ring
      cont := continuous_pi fun i ↦ by
        fin_cases i
        · exact continuous_const.mul (continuous_apply 0)
        · exact continuous_const.mul
            ((continuous_const.mul (continuous_apply 0)).add (continuous_apply 1)) }
  refine isUnit_iff_exists.mpr ⟨invMap, ?_, ?_⟩
  · ext v i
    fin_cases i
    · simp [invMap]
    · simp only [invMap, Algebra.smul_mul_assoc, Fin.mk_one, Fin.isValue, smul_apply,
        mul_apply_eq_comp, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        phiMap_apply, Nat.succ_eq_add_one, Nat.reduceAdd, neg_mul, Pi.smul_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
        one_apply_eq_self]
      have hc0 : (c : F) * (c : F)⁻¹ = 1 := mul_inv_cancel₀ c.ne_zero
      linear_combination v 1 * hc0
  · ext v i
    fin_cases i
    · simp [invMap]
    · simp [invMap]

/-- The singular continuous linear endomorphism `(a, b) ↦ (0, -a)` representing the limit
`φ_∞`. -/
noncomputable def phiInftyMap (F : Type*) [NontriviallyNormedField F] :
    (Fin 2 → F) →L[F] (Fin 2 → F) :=
  { toFun := fun v ↦ ![0, -v 0]
    map_add' := fun u v ↦ by
      ext i; fin_cases i
      · simp
      · simp; ring
    map_smul' := fun c v ↦ by
      ext i; fin_cases i <;> simp
    cont := continuous_pi fun i ↦ by
      fin_cases i
      · exact continuous_const
      · exact (continuous_apply 0).neg }

@[simp]
theorem phiInftyMap_apply {F : Type*} [NontriviallyNormedField F] (v : Fin 2 → F) :
    phiInftyMap F v = ![0, -v 0] := by rfl

/-- The limiting endomorphism `phiInftyMap F` is nonzero. -/
theorem phiInftyMap_ne_zero (F : Type*) [NontriviallyNormedField F] :
    phiInftyMap F ≠ 0 := by
  intro h
  have h1 := congrFun (DFunLike.congr_fun h ![1, 0]) 1
  simp only [phiInftyMap_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, zero_apply, Pi.zero_apply, neg_eq_zero,
    one_ne_zero] at h1

/-- The limiting singular projective endomorphism `φ_∞ ∈ ℙ F ((Fin 2 → F) →L[F] (Fin 2 → F))`. -/
@[expose] noncomputable def phiInfty (F : Type*) [NontriviallyNormedField F] :
    ℙ F ((Fin 2 → F) →L[F] (Fin 2 → F)) :=
  mk F (phiInftyMap F) (phiInftyMap_ne_zero F)

/-- Pointwise convergence of `φₙ` to the constant value `[0 : 1]` everywhere on `ℙ¹(F)`. -/
theorem tendsto_projEval_phiEnd (F : Type*) [RCLike F] (x : ℙ F (Fin 2 → F)) :
    Tendsto (fun n : ℕ ↦ projEval (phiEnd F n) x) atTop (nhds (affineCoord (0 : F))) := by
  have hv : x.rep ≠ 0 := x.rep_ne_zero
  by_cases h0 : x.rep 0 = 0
  · have hv1 : x.rep 1 ≠ 0 := fun h1 ↦ hv (by ext i; fin_cases i <;> assumption)
    have hconst : ∀ n : ℕ, projEval (phiEnd F n) x = affineCoord (0 : F) := by
      intro n
      rw [phiEnd, projEval_mk_rep_of_ne_zero (phiMap_ne_zero F n) x (phiMap_apply_ne_zero n hv)]
      simp only [affineCoord, mk_eq_mk_iff]
      refine ⟨Units.mk0 (x.rep 1) hv1, ?_⟩
      ext i
      fin_cases i <;> simp [phiMap_apply, h0]
    simp_rw [hconst]
    exact tendsto_const_nhds
  · set u : ℕ → Fin 2 → F := fun n ↦
      ![(-(n : F))⁻¹, 1 - (n : F)⁻¹ * ((x.rep 0)⁻¹ * x.rep 1)]
    have hu_ne : ∀ n : ℕ, u n ≠ 0 := by
      intro n h
      by_cases hn : n = 0
      · subst hn
        have h1 := congrFun h 1
        simp [u] at h1
      · exact inv_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hn)) (congrFun h 0)
    have hu_lim : Tendsto u atTop (nhds ![(0 : F), 1]) := by
      rw [tendsto_pi_nhds]
      intro i
      have hinv := tendsto_inv_natCast_rclike F
      fin_cases i
      · change Tendsto (fun n : ℕ ↦ (-(n : F))⁻¹) atTop (nhds 0)
        simpa using hinv.neg
      · change Tendsto (fun n : ℕ ↦ 1 - (n : F)⁻¹ * ((x.rep 0)⁻¹ * x.rep 1)) atTop (nhds 1)
        simpa only [zero_mul, sub_zero] using
          (tendsto_const_nhds (x := (1 : F))).sub (hinv.mul_const ((x.rep 0)⁻¹ * x.rep 1))
    apply tendsto_proj_of_eventually_mk hu_ne (fun h ↦ one_ne_zero (congrFun h 1)) _ hu_lim
    filter_upwards [eventually_ne_atTop 0] with n hn
    rw [phiEnd, projEval_mk_rep_of_ne_zero (phiMap_ne_zero F n) x (phiMap_apply_ne_zero n hv),
      mk_eq_mk_iff]
    have hnF : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn
    refine ⟨Units.mk0 (-(n : F) * x.rep 0) (mul_ne_zero (neg_ne_zero.mpr hnF) h0), ?_⟩
    ext i
    fin_cases i
    · change -(n : F) * x.rep 0 * (-(n : F))⁻¹ = x.rep 0
      have h1 : (n : F) * (n : F)⁻¹ = 1 := mul_inv_cancel₀ hnF
      rw [inv_neg]
      linear_combination x.rep 0 * h1
    · change -(n : F) * x.rep 0 * (1 - (n : F)⁻¹ * ((x.rep 0)⁻¹ * x.rep 1)) =
        -(n : F) * x.rep 0 + x.rep 1
      have h1 : (n : F) * (n : F)⁻¹ = 1 := mul_inv_cancel₀ hnF
      have h2 : x.rep 0 * (x.rep 0)⁻¹ = 1 := mul_inv_cancel₀ h0
      linear_combination x.rep 1 * (x.rep 0 * (x.rep 0)⁻¹ * h1 + h2)

/-- Failure of uniform convergence of `φₙ` on any subset `S ⊆ ℙ¹(F)` containing a positive
real sequence approaching `[0 : 1]`, with respect to any uniformity compatible with the quotient
topology on `ℙ¹(F)`. -/
theorem not_tendstoUniformly_projEval_phiEnd (F : Type*) [RCLike F]
    (u : UniformSpace (ℙ F (Fin 2 → F)))
    (hu : u.toTopologicalSpace = _root_.Projectivization.instTopologicalSpace)
    (S : Set (ℙ F (Fin 2 → F))) (s : ℕ → ℝ) (hs_pos : ∀ j : ℕ, 0 < s j)
    (hs_tendsto : Tendsto s atTop (nhds 0))
    (hs_mem : ∀ j : ℕ, affineCoord (algebraMap ℝ F (s j)) ∈ S) :
    ¬ ∃ f : S → ℙ F (Fin 2 → F),
      @TendstoUniformly _ _ _ u (fun n (x : S) ↦ projEval (phiEnd F n) x) f atTop := by
  rintro ⟨f, hf⟩
  have hf_const : ∀ x : S, f x = affineCoord (0 : F) := fun x ↦ by
    have h1 : Tendsto (fun n ↦ projEval (phiEnd F n) x) atTop (nhds (f x)) := by
      have := hf.tendsto_at x
      rwa [hu] at this
    exact tendsto_nhds_unique h1 (tendsto_projEval_phiEnd F x)
  set idx : ℕ → ℕ := fun j ↦ ⌊(s j)⁻¹⌋₊
  have hinv_atTop : Tendsto (fun j ↦ (s j)⁻¹) atTop atTop :=
    Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs_tendsto
        (Eventually.of_forall hs_pos))
  have hidx : Tendsto idx atTop atTop :=
    tendsto_atTop.mpr fun N ↦
      (hinv_atTop.eventually_ge_atTop (N : ℝ)).mono fun j hj ↦ Nat.le_floor hj
  have hseq : Tendsto
      (fun j : ℕ ↦ projEval (phiEnd F (idx j)) (affineCoord (algebraMap ℝ F (s j))))
      atTop (nhds (affineCoord (0 : F))) := by
    have := @tendsto_apply_seq_of_tendstoUniformly _ _ _ _ u _ _ _ _ hf _ hidx
      (fun j ↦ ⟨affineCoord (algebraMap ℝ F (s j)), hs_mem j⟩) _
      (Eventually.of_forall fun j ↦ hf_const _)
    rwa [hu] at this
  set K : Set (ℙ F (Fin 2 → F)) := {p | ‖p.rep 1‖ ≤ ‖p.rep 0‖}
  have hK_pre : mk' F ⁻¹' K = {v : {v : Fin 2 → F // v ≠ 0} | ‖v.1 1‖ ≤ ‖v.1 0‖} := by
    ext ⟨v, hv⟩
    change ‖(mk F v hv).rep 1‖ ≤ ‖(mk F v hv).rep 0‖ ↔ ‖v 1‖ ≤ ‖v 0‖
    obtain ⟨c, hc⟩ := rep_smul_of_mk F v hv
    simp only [hc, Pi.smul_apply, norm_smul,
      mul_le_mul_iff_of_pos_left (norm_pos_iff.mpr c.ne_zero)]
  have hK_closed : IsClosed K := by
    rw [← isQuotientMap_mk'.isClosed_preimage, hK_pre]
    exact isClosed_le
      (continuous_norm.comp ((continuous_apply 1).comp continuous_subtype_val))
      (continuous_norm.comp ((continuous_apply 0).comp continuous_subtype_val))
  have hmemK : ∀ j : ℕ,
      projEval (phiEnd F (idx j)) (affineCoord (algebraMap ℝ F (s j))) ∈ K := by
    intro j
    have hv0 : ![(algebraMap ℝ F) (s j), 1] ≠ (0 : Fin 2 → F) :=
      fun h ↦ one_ne_zero (congrFun h 1)
    have hAv : phiMap F (idx j) ![(algebraMap ℝ F) (s j), 1] ≠ 0 :=
      phiMap_apply_ne_zero (idx j) hv0
    rw [phiEnd, affineCoord, projEval_mk_of_apply_ne_zero (phiMap_ne_zero F (idx j)) hv0 hAv]
    change (⟨phiMap F (idx j) ![(algebraMap ℝ F) (s j), 1], hAv⟩ :
      {v : Fin 2 → F // v ≠ 0}) ∈ mk' F ⁻¹' K
    rw [hK_pre]
    simp only [mem_ofPred_eq, phiMap_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have heq : -(idx j : F) * (algebraMap ℝ F) (s j) + 1 =
        (algebraMap ℝ F) (1 - (idx j : ℝ) * s j) := by
      simp only [map_sub, map_one, map_mul, map_natCast]; ring
    rw [heq, RCLike.norm_ofReal, RCLike.norm_ofReal]
    have hsj : 0 < s j := hs_pos j
    have hle1 : (idx j : ℝ) * s j ≤ 1 :=
      (le_div_iff₀ hsj).mp (by simpa only [one_div] using Nat.floor_le (inv_nonneg.mpr hsj.le))
    have hgt1 : 1 < (idx j : ℝ) * s j + s j := by
      have hlt := Nat.lt_floor_add_one (s j)⁻¹
      have := mul_lt_mul_of_pos_right hlt hsj
      simpa [idx, inv_mul_cancel₀ hsj.ne', add_mul] using this
    rw [abs_of_nonneg (sub_nonneg.mpr hle1), abs_of_pos hsj]
    linarith
  have h0_in_K : affineCoord (0 : F) ∈ K :=
    hK_closed.mem_of_tendsto hseq (Eventually.of_forall hmemK)
  have h0_pre : (⟨![(0 : F), 1], fun h ↦ one_ne_zero (congrFun h 1)⟩ :
      {v : Fin 2 → F // v ≠ 0}) ∈ mk' F ⁻¹' K := h0_in_K
  rw [hK_pre] at h0_pre
  simp only [mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    norm_one, norm_zero] at h0_pre
  linarith

/-- The limiting projective endomorphism `φ_∞` is singular (negative witness for `IsAutProj`),
has indeterminacy locus `{[0 : 1]}`, maps `ℙ¹(F) \ {[0 : 1]}` to `[0 : 1]`, and is the limit of
`φₙ` in `End(ℙ¹(F))`. -/
theorem phiInfty_properties_and_tendsto (F : Type*) [RCLike F] :
    IsSingularProj (phiInfty F) ∧
      indeterminacyLocus (phiInfty F) = {affineCoord (0 : F)} ∧
      (∀ x ∉ indeterminacyLocus (phiInfty F), projEval (phiInfty F) x = affineCoord (0 : F)) ∧
      Tendsto (phiEnd F) atTop (nhds (phiInfty F)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hu
    have hv : ![(0 : F), 1] ≠ 0 := fun h ↦ one_ne_zero (congrFun h 1)
    obtain ⟨c, hc⟩ := rep_smul_of_mk F (phiInftyMap F) (phiInftyMap_ne_zero F)
    apply clm_isUnit_apply_ne_zero hu hv
    rw [phiInfty, hc, smul_apply, phiInftyMap_apply]
    ext i; fin_cases i <;> simp
  · ext x
    rw [phiInfty, mem_indeterminacyLocus_mk_iff (phiInftyMap_ne_zero F) x, mem_singleton_iff]
    have hv_ne : x.rep ≠ 0 := x.rep_ne_zero
    constructor
    · intro h
      have ha : x.rep 0 = 0 := by
        rw [phiInftyMap_apply] at h
        exact neg_eq_zero.mp (congrFun h 1)
      have hb : x.rep 1 ≠ 0 := fun hb ↦ hv_ne (by ext i; fin_cases i <;> assumption)
      rw [← mk_rep x, affineCoord, mk_eq_mk_iff]
      refine ⟨Units.mk0 (x.rep 1) hb, ?_⟩
      ext i; fin_cases i <;> simp [ha]
    · rintro rfl
      obtain ⟨c, hc⟩ := rep_smul_of_mk F ![(0 : F), 1] (fun h ↦ one_ne_zero (congrFun h 1))
      rw [affineCoord, hc, map_smul, phiInftyMap_apply]
      ext i; fin_cases i <;> simp
  · intro x hx
    rw [phiInfty, mem_indeterminacyLocus_mk_iff (phiInftyMap_ne_zero F) x] at hx
    rw [phiInfty, projEval_mk_rep_of_ne_zero (phiInftyMap_ne_zero F) x hx,
      affineCoord, mk_eq_mk_iff]
    have hneg : -x.rep 0 ≠ 0 := fun h ↦ hx (by
      rw [phiInftyMap_apply, h]; ext i; fin_cases i <;> rfl)
    refine ⟨Units.mk0 (-x.rep 0) hneg, ?_⟩
    ext i; fin_cases i <;> simp [phiInftyMap_apply]
  · set T : ℕ → (Fin 2 → F) →L[F] (Fin 2 → F) :=
      fun n ↦ (n : F)⁻¹ • ContinuousLinearMap.id F (Fin 2 → F) + phiInftyMap F
    have hT_ne : ∀ n : ℕ, T n ≠ 0 := by
      intro n h
      have h1 := congrFun (DFunLike.congr_fun h ![1, 0]) 1
      simp [T] at h1
    have hT_lim : Tendsto T atTop (nhds (phiInftyMap F)) := by
      have hcont : Tendsto
          (fun n : ℕ ↦ (n : F)⁻¹ • ContinuousLinearMap.id F (Fin 2 → F) + phiInftyMap F)
          atTop (nhds ((0 : F) • ContinuousLinearMap.id F (Fin 2 → F) + phiInftyMap F)) :=
        ((tendsto_inv_natCast_rclike F).smul_const _).add_const _
      have hzero : (0 : F) • ContinuousLinearMap.id F (Fin 2 → F) + phiInftyMap F =
          phiInftyMap F := by ext v; simp
      rwa [hzero] at hcont
    exact tendsto_proj_of_eventually_mk hT_ne (phiInftyMap_ne_zero F)
      ((eventually_ne_atTop 0).mono fun n hn ↦ by
        rw [phiEnd, mk_eq_mk_iff]
        have hnF : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn
        refine ⟨Units.mk0 (n : F) hnF, ?_⟩
        ext v i
        fin_cases i
        · simp only [T, Units.smul_def, Units.val_mk0, Fin.zero_eta, Fin.isValue, smul_apply,
            add_apply, ContinuousLinearMap.id_apply, phiInftyMap_apply, Pi.smul_apply,
            Pi.add_apply, smul_eq_mul, phiMap_apply, Nat.succ_eq_add_one, Nat.reduceAdd, neg_mul,
            Matrix.cons_val_zero, add_zero]
          rw [← mul_assoc, mul_inv_cancel₀ hnF, one_mul]
        · simp only [T, Units.smul_def, Units.val_mk0, Fin.mk_one, Fin.isValue, smul_apply,
            add_apply, ContinuousLinearMap.id_apply, phiInftyMap_apply, Pi.smul_apply,
            Pi.add_apply, smul_eq_mul, phiMap_apply, Nat.succ_eq_add_one, Nat.reduceAdd, neg_mul,
            Matrix.cons_val_one, Matrix.cons_val_fin_one]
          have h1 : (n : F) * (n : F)⁻¹ = 1 := mul_inv_cancel₀ hnF
          linear_combination v 1 * h1)
      hT_lim

end ParabolicSequence

/-! ### Non-uniform convergence near the indeterminacy locus in arbitrary finite dimension -/

section GeneralNonUniformity

private lemma exists_normalized_rep_tendsto {F : Type*} [RCLike F]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace F V]
    (g : ℕ → ℙ F (V →L[F] V)) (g_infty : ℙ F (V →L[F] V))
    (hg_tendsto : Tendsto g atTop (nhds g_infty)) :
    ∃ (u₀ : V) (ℓ : V →L[F] F) (A : ℕ → V →L[F] V),
      g_infty.rep u₀ ≠ 0 ∧ ℓ (g_infty.rep u₀) = 1 ∧
      Tendsto A atTop (nhds g_infty.rep) ∧
      ∀ᶠ n in atTop, ∃ c : Fˣ, A n = (c : F) • (g n).rep ∧ ℓ (A n u₀) = 1 := by
  classical
  set A_infty : V →L[F] V := g_infty.rep
  obtain ⟨u₀, hAu_ne⟩ : ∃ u₀ : V, A_infty u₀ ≠ 0 := by
    by_contra! h
    exact g_infty.rep_ne_zero (ContinuousLinearMap.ext h)
  obtain ⟨ℓ', _, hℓ'_eq⟩ := exists_dual_vector F (A_infty u₀) (norm_ne_zero_iff.mpr hAu_ne)
  set ℓ : V →L[F] F := ((algebraMap ℝ F) ‖A_infty u₀‖)⁻¹ • ℓ'
  have hℓ_Au : ℓ (A_infty u₀) = 1 := by
    simp only [ℓ, smul_apply, hℓ'_eq, smul_eq_mul]
    exact inv_mul_cancel₀ (by
      rw [map_ne_zero_iff _ (RCLike.ofReal_injective (K := F))]
      exact norm_ne_zero_iff.mpr hAu_ne)
  have hPhi_cont : Continuous (fun T : V →L[F] V ↦ ℓ (T u₀)) :=
    ℓ.continuous.comp (ContinuousLinearMap.apply F V u₀).continuous
  let normMap : ℙ F (V →L[F] V) → (V →L[F] V) :=
    Quotient.lift (fun T : {T : V →L[F] V // T ≠ 0} ↦ (ℓ (T.1 u₀))⁻¹ • T.1) (by
      intro a b hab
      obtain ⟨c, hc⟩ := hab
      have hval : a.1 = (c : F) • b.1 := hc.symm
      simp only [hval, smul_apply, map_smul, smul_eq_mul, mul_inv_rev]
      rw [mul_comm, mul_smul, smul_comm, inv_smul_smul₀ c.ne_zero])
  have hnorm_infty : normMap g_infty = A_infty := by
    have hm : normMap (mk F A_infty g_infty.rep_ne_zero) = (ℓ (A_infty u₀))⁻¹ • A_infty := rfl
    rw [mk_rep] at hm
    rw [hm, hℓ_Au, inv_one, one_smul]
  have hA_tendsto : Tendsto (fun n ↦ normMap (g n)) atTop (nhds A_infty) := by
    rw [← hnorm_infty]
    suffices ContinuousAt normMap g_infty from this.tendsto.comp hg_tendsto
    rw [ContinuousAt]
    intro W hW
    rw [mem_nhds_iff] at hW
    obtain ⟨U, hUW, hU_open, hU_mem⟩ := hW
    let O : Set (ℙ F (V →L[F] V)) := {q | ℓ (q.rep u₀) ≠ 0 ∧ normMap q ∈ U}
    have hO_pre : mk' F ⁻¹' O =
        {T : {T : V →L[F] V // T ≠ 0} | ℓ (T.1 u₀) ≠ 0 ∧ (ℓ (T.1 u₀))⁻¹ • T.1 ∈ U} := by
      ext ⟨T, hT⟩
      obtain ⟨c, hc⟩ := rep_smul_of_mk F T hT
      have h1 : ℓ ((mk F T hT).rep u₀) ≠ 0 ↔ ℓ (T u₀) ≠ 0 := by
        rw [hc, show ((c : F) • T) u₀ = (c : F) • T u₀ from rfl, map_smul, smul_eq_mul]
        exact mul_ne_zero_iff_left (b := ℓ (T u₀)) c.ne_zero
      exact and_congr_left' h1
    have hO_open : IsOpen O := by
      rw [← isQuotientMap_mk'.isOpen_preimage, hO_pre]
      have h1 : IsOpen {T : {T : V →L[F] V // T ≠ 0} | ℓ (T.1 u₀) ≠ 0} :=
        isOpen_ne_fun (hPhi_cont.comp continuous_subtype_val) continuous_const
      have h2 : ContinuousOn (fun T : {T : V →L[F] V // T ≠ 0} ↦ (ℓ (T.1 u₀))⁻¹ • T.1)
          {T | ℓ (T.1 u₀) ≠ 0} := by
        rw [continuousOn_iff_continuous_domRestrict]
        exact ((hPhi_cont.comp (continuous_subtype_val.comp continuous_subtype_val)).inv₀
          fun T ↦ T.2).smul (continuous_subtype_val.comp continuous_subtype_val)
      exact h2.isOpen_inter_preimage h1 hU_open
    rw [Filter.mem_map]
    exact Filter.mem_of_superset
      (hO_open.mem_nhds ⟨by rw [hℓ_Au]; exact one_ne_zero, hU_mem⟩)
      fun q hq ↦ hUW hq.2
  refine ⟨u₀, ℓ, fun n ↦ normMap (g n), hAu_ne, hℓ_Au, hA_tendsto, ?_⟩
  have hℓA_lim : Tendsto (fun n ↦ ℓ (normMap (g n) u₀)) atTop (nhds 1) := by
    rw [← hℓ_Au]; exact (hPhi_cont.tendsto _).comp hA_tendsto
  filter_upwards [hℓA_lim.eventually_ne one_ne_zero] with n hn
  have hm : normMap (g n) = (ℓ ((g n).rep u₀))⁻¹ • (g n).rep := by
    conv_lhs => rw [← mk_rep (g n)]
    rfl
  have hc_ne : (ℓ ((g n).rep u₀))⁻¹ ≠ 0 := by
    intro hc0; rw [hm, hc0, zero_smul] at hn; simp at hn
  have hℓ_ne : ℓ ((g n).rep u₀) ≠ 0 := fun h0 ↦ hc_ne (by simp [h0])
  exact ⟨Units.mk0 _ hc_ne, hm, by
    rw [hm, show ((ℓ ((g n).rep u₀))⁻¹ • (g n).rep) u₀ =
      (ℓ ((g n).rep u₀))⁻¹ • (g n).rep u₀ from rfl, map_smul, smul_eq_mul,
      inv_mul_cancel₀ hℓ_ne]⟩

/-- If a sequence of projective automorphisms `gₙ ∈ Aut(ℙ(V))` converges in `End(ℙ(V))` to a
projective endomorphism `g_∞` whose indeterminacy locus meets an open set `S ⊆ ℙ(V)`, then `gₙ`
does not converge uniformly on `S` with respect to any uniformity compatible with the quotient
topology on `ℙ(V)`. -/
theorem not_tendstoUniformly_of_tendsto_singular (F : Type*) [RCLike F]
    (V : Type*) [NormedAddCommGroup V] [NormedSpace F V]
    (u : UniformSpace (ℙ F V))
    (hu : u.toTopologicalSpace = _root_.Projectivization.instTopologicalSpace)
    (g : ℕ → ℙ F (V →L[F] V)) (g_infty : ℙ F (V →L[F] V)) (S : Set (ℙ F V))
    (hg_aut : ∀ n : ℕ, IsAutProj (g n))
    (hg_tendsto : Tendsto g atTop (nhds g_infty))
    (hS_open : IsOpen S)
    (hS_nonempty : (S ∩ indeterminacyLocus g_infty).Nonempty) :
    ¬ ∃ f : S → ℙ F V,
      @TendstoUniformly _ _ _ u (fun n (x : S) ↦ projEval (g n) x) f atTop := by
  classical
  rintro ⟨f, hf⟩
  obtain ⟨p₀, hp₀_S, hp₀_U⟩ := hS_nonempty
  set A_infty : V →L[F] V := g_infty.rep
  set v₀ : V := p₀.rep
  have hv₀_ne : v₀ ≠ 0 := p₀.rep_ne_zero
  have hAv₀ : A_infty v₀ = 0 := hp₀_U
  obtain ⟨u₀, ℓ, A, hAu_ne, hℓ_Au, hA_tendsto, hAn_smul⟩ :=
    exists_normalized_rep_tendsto g g_infty hg_tendsto
  have hv_ne : ∀ t : F, v₀ + t • u₀ ≠ 0 := by
    intro t h
    have hAt : A_infty (v₀ + t • u₀) = 0 := by rw [h, map_zero]
    rw [map_add, hAv₀, zero_add, map_smul] at hAt
    rcases smul_eq_zero.mp hAt with rfl | hAu0
    · exact hv₀_ne (by simpa using h)
    · exact hAu_ne hAu0
  let γ : F → ℙ F V := fun t ↦ mk F (v₀ + t • u₀) (hv_ne t)
  have hγ_cont : Continuous γ :=
    continuous_mk (continuous_const.add (continuous_id.smul continuous_const)) hv_ne
  have hγ0 : γ 0 = p₀ := by
    simp only [γ, zero_smul, add_zero]
    exact mk_rep p₀
  set q₀ : ℙ F V := mk F (A_infty u₀) hAu_ne
  have hf_nonzero : ∀ (t : F) (ht : γ t ∈ S), t ≠ 0 → f ⟨γ t, ht⟩ = q₀ := by
    intro t ht ht_ne
    have hAt_ne : A_infty (v₀ + t • u₀) ≠ 0 := by
      rw [map_add, hAv₀, zero_add, map_smul]
      exact smul_ne_zero ht_ne hAu_ne
    have hAn_t : Tendsto (fun n ↦ A n (v₀ + t • u₀)) atTop (nhds (A_infty (v₀ + t • u₀))) :=
      ((ContinuousLinearMap.apply F V (v₀ + t • u₀)).continuous.tendsto _).comp hA_tendsto
    have hgn_t : Tendsto (fun n ↦ projEval (g n) (γ t)) atTop (nhds q₀) := by
      have hm : mk F (A_infty (v₀ + t • u₀)) hAt_ne = q₀ := by
        rw [mk_eq_mk_iff]
        exact ⟨Units.mk0 t ht_ne, by rw [map_add, hAv₀, zero_add, map_smul]; rfl⟩
      rw [← hm]
      let uVec : ℕ → V := fun n ↦
        if A n (v₀ + t • u₀) ≠ 0 then A n (v₀ + t • u₀) else A_infty u₀
      have huVec_ne : ∀ n, uVec n ≠ 0 := fun n ↦ by
        dsimp only [uVec]
        split_ifs with h
        · exact h
        · exact hAu_ne
      have huVec_lim : Tendsto uVec atTop (nhds (A_infty (v₀ + t • u₀))) :=
        hAn_t.congr' ((hAn_t.eventually_ne hAt_ne).mono fun n hn ↦ by
          dsimp only [uVec]; exact (ite_eq_left hn).symm)
      apply tendsto_proj_of_eventually_mk huVec_ne hAt_ne _ huVec_lim
      filter_upwards [hAn_smul, hAn_t.eventually_ne hAt_ne] with n ⟨c, hc, _⟩ hn_ne
      have hrep_ne : (g n).rep (v₀ + t • u₀) ≠ 0 :=
        clm_isUnit_apply_ne_zero (hg_aut n) (hv_ne t)
      conv_lhs => rw [← mk_rep (g n)]
      rw [projEval_mk_of_apply_ne_zero (g n).rep_ne_zero (hv_ne t) hrep_ne, mk_eq_mk_iff]
      exact ⟨c⁻¹, by
        dsimp only [uVec]
        rw [ite_eq_left hn_ne, hc, smul_apply, Units.smul_def,
          Units.val_inv_eq_inv_val, inv_smul_smul₀ c.ne_zero]⟩
    have hf_at : Tendsto (fun n ↦ projEval (g n) (γ t)) atTop (nhds (f ⟨γ t, ht⟩)) := by
      have := hf.tendsto_at ⟨γ t, ht⟩
      rwa [hu] at this
    exact tendsto_nhds_unique hf_at hgn_t
  have hf_cont : Continuous f := by
    have := hf.continuous (Eventually.of_forall fun n ↦ by
      rw [hu]
      exact (continuous_projEval_of_isAutProj (hg_aut n)).comp continuous_subtype_val).frequently
    rwa [hu] at this
  have hf_all : ∀ (t : F) (ht : γ t ∈ S), f ⟨γ t, ht⟩ = q₀ := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      have hk_tendsto : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : F)⁻¹) atTop (nhds 0) :=
        (tendsto_inv_natCast_rclike F).comp (tendsto_add_atTop_nat 1)
      have hk_mem : ∀ᶠ k : ℕ in atTop, γ (((k + 1 : ℕ) : F)⁻¹) ∈ S :=
        ((hγ_cont.tendsto 0).comp hk_tendsto) (hS_open.mem_nhds ht)
      let sCurve : ℕ → S := fun k ↦
        if hk : γ (((k + 1 : ℕ) : F)⁻¹) ∈ S
          then ⟨γ (((k + 1 : ℕ) : F)⁻¹), hk⟩ else ⟨γ 0, ht⟩
      have hsCurve_lim : Tendsto sCurve atTop (nhds ⟨γ 0, ht⟩) := by
        rw [tendsto_subtype_rng]
        exact ((hγ_cont.tendsto 0).comp hk_tendsto).congr'
          (hk_mem.mono fun k hk ↦ by simp only [sCurve, Function.comp_apply, dite_eq_left hk])
      have hfs_const : Tendsto (fun k ↦ f (sCurve k)) atTop (nhds q₀) :=
        tendsto_const_nhds.congr' (hk_mem.mono fun k hk ↦ by
          dsimp only [sCurve]
          rw [dite_eq_left hk]
          exact (hf_nonzero _ hk (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)))).symm)
      exact tendsto_nhds_unique ((hf_cont.tendsto _).comp hsCurve_lim) hfs_const
    · exact hf_nonzero t ht ht0
  set tSeq : ℕ → F := fun n ↦ -ℓ (A n v₀)
  have ht_tendsto : Tendsto tSeq atTop (nhds 0) := by
    have h1 : Tendsto (fun n ↦ ℓ (A n v₀)) atTop (nhds (ℓ (A_infty v₀))) :=
      (ℓ.continuous.tendsto _).comp
        (((ContinuousLinearMap.apply F V v₀).continuous.tendsto _).comp hA_tendsto)
    rw [hAv₀, map_zero] at h1
    simpa only [tSeq, neg_zero] using h1.neg
  have ht_mem : ∀ᶠ n in atTop, γ (tSeq n) ∈ S :=
    ((hγ_cont.tendsto 0).comp ht_tendsto) (by rwa [hγ0, hS_open.mem_nhds_iff])
  let ySeq : ℕ → S := fun n ↦
    if hn : γ (tSeq n) ∈ S then ⟨γ (tSeq n), hn⟩ else ⟨p₀, hp₀_S⟩
  have hgy_lim : Tendsto (fun n ↦ projEval (g n) (ySeq n)) atTop (nhds q₀) := by
    have := @tendsto_apply_seq_of_tendstoUniformly _ _ _ _ u _ _ _ _ hf _ tendsto_id ySeq q₀
      (ht_mem.mono fun n hn ↦ by simp only [ySeq, dite_eq_left hn]; exact hf_all (tSeq n) hn)
    rwa [hu] at this
  set C : Set (ℙ F V) := {p | ℓ p.rep = 0}
  have hC_pre : mk' F ⁻¹' C = {v : {v : V // v ≠ 0} | ℓ v.1 = 0} := by
    ext ⟨v, hv⟩
    change ℓ (mk F v hv).rep = 0 ↔ ℓ v = 0
    obtain ⟨c, hc⟩ := rep_smul_of_mk F v hv
    simp only [hc, map_smul, smul_eq_mul, mul_eq_zero, c.ne_zero, false_or]
  have hC_closed : IsClosed C := by
    rw [← isQuotientMap_mk'.isClosed_preimage, hC_pre]
    exact isClosed_eq (ℓ.continuous.comp continuous_subtype_val) continuous_const
  have hgy_in_C : ∀ᶠ n in atTop, projEval (g n) (ySeq n) ∈ C := by
    filter_upwards [ht_mem, hAn_smul] with n hn ⟨c, hc, hℓu⟩
    dsimp only [ySeq]
    rw [dite_eq_left hn]
    have hrep_ne : (g n).rep (v₀ + tSeq n • u₀) ≠ 0 :=
      clm_isUnit_apply_ne_zero (hg_aut n) (hv_ne (tSeq n))
    change projEval (g n) (γ (tSeq n)) ∈ C
    conv in projEval (g n) _ =>
      rw [← mk_rep (g n),
        projEval_mk_of_apply_ne_zero (g n).rep_ne_zero (hv_ne (tSeq n)) hrep_ne]
    change (⟨(g n).rep (v₀ + tSeq n • u₀), hrep_ne⟩ : {v : V // v ≠ 0}) ∈ mk' F ⁻¹' C
    rw [hC_pre]
    simp only [mem_ofPred_eq]
    have hA_zero : ℓ (A n (v₀ + tSeq n • u₀)) = 0 := by
      rw [map_add, map_smul, map_add, map_smul, smul_eq_mul, hℓu, mul_one]
      simp only [add_neg_cancel, tSeq]
    rw [hc, show ((c : F) • (g n).rep) (v₀ + tSeq n • u₀) =
      (c : F) • (g n).rep (v₀ + tSeq n • u₀) from rfl, map_smul, smul_eq_mul] at hA_zero
    exact (mul_eq_zero.mp hA_zero).resolve_left c.ne_zero
  have hq₀_in_C : q₀ ∈ C := hC_closed.mem_of_tendsto hgy_lim hgy_in_C
  have hq₀_pre : (⟨A_infty u₀, hAu_ne⟩ : {v : V // v ≠ 0}) ∈ mk' F ⁻¹' C := hq₀_in_C
  rw [hC_pre, mem_ofPred_eq, hℓ_Au] at hq₀_pre
  exact one_ne_zero hq₀_pre

/-- Combined convergence theorem for projective transformations (Goldman):
1. The sequence `φₙ(x) = x / (1 - n x)` converges pointwise to `[0 : 1]` everywhere on `ℙ¹(F)`.
2. `φₙ` fails to converge uniformly on any subset containing a positive real sequence tending to
   `[0 : 1]`.
3. `φₙ → φ_∞` in `End(ℙ¹(F))`, where `φ_∞` is singular with indeterminacy locus `{[0 : 1]}` and
   maps `ℙ¹(F) \ {[0 : 1]}` to `[0 : 1]`.
4. Any sequence of projective automorphisms on `ℙ(V)` converging in `End(ℙ(V))` to a limit
   `g_∞` fails to converge uniformly on any open set meeting `𝕌(g_∞)`. -/
theorem projective_transformations_convergence (F : Type*) [RCLike F]
    (V : Type*) [NormedAddCommGroup V] [NormedSpace F V]
    (u1 : UniformSpace (ℙ F (Fin 2 → F)))
    (hu1 : u1.toTopologicalSpace = _root_.Projectivization.instTopologicalSpace)
    (uV : UniformSpace (ℙ F V))
    (huV : uV.toTopologicalSpace = _root_.Projectivization.instTopologicalSpace) :
    (∀ x : ℙ F (Fin 2 → F),
      Tendsto (fun n : ℕ ↦ projEval (phiEnd F n) x) atTop (nhds (affineCoord (0 : F)))) ∧
    (∀ (S : Set (ℙ F (Fin 2 → F))) (s : ℕ → ℝ),
      (∀ j : ℕ, 0 < s j) →
      Tendsto s atTop (nhds 0) →
      (∀ j : ℕ, affineCoord (algebraMap ℝ F (s j)) ∈ S) →
      ¬ ∃ f : S → ℙ F (Fin 2 → F),
        @TendstoUniformly _ _ _ u1 (fun n (x : S) ↦ projEval (phiEnd F n) x) f atTop) ∧
    (IsSingularProj (phiInfty F) ∧
      indeterminacyLocus (phiInfty F) = {affineCoord (0 : F)} ∧
      (∀ x ∉ indeterminacyLocus (phiInfty F), projEval (phiInfty F) x = affineCoord (0 : F)) ∧
      Tendsto (phiEnd F) atTop (nhds (phiInfty F))) ∧
    (∀ (g : ℕ → ℙ F (V →L[F] V)) (g_infty : ℙ F (V →L[F] V)) (S : Set (ℙ F V)),
      (∀ n : ℕ, IsAutProj (g n)) →
      Tendsto g atTop (nhds g_infty) →
      IsOpen S →
      (S ∩ indeterminacyLocus g_infty).Nonempty →
      ¬ ∃ f : S → ℙ F V,
        @TendstoUniformly _ _ _ uV (fun n (x : S) ↦ projEval (g n) x) f atTop) :=
  ⟨tendsto_projEval_phiEnd F,
   not_tendstoUniformly_projEval_phiEnd F u1 hu1,
   phiInfty_properties_and_tendsto F,
   not_tendstoUniformly_of_tendsto_singular F V uV huV⟩

end GeneralNonUniformity


/-- Witness that `IsAutProj` and `IsSingularProj` are non-vacuous and distinct on `ℙ¹(F)`:
`phiEnd F 0` is a projective automorphism (hence not singular), whereas `phiInfty F` is singular
(hence not an automorphism). -/
theorem exists_isAutProj_and_isSingularProj (F : Type*) [RCLike F] :
    (IsAutProj (phiEnd F 0) ∧ ¬ IsSingularProj (phiEnd F 0)) ∧
    (IsSingularProj (phiInfty F) ∧ ¬ IsAutProj (phiInfty F)) :=
  ⟨⟨isAutProj_phiEnd F 0, not_not.mpr (isAutProj_phiEnd F 0)⟩,
   ⟨(phiInfty_properties_and_tendsto F).1, (phiInfty_properties_and_tendsto F).1⟩⟩

end PaperLib.Projectivization
