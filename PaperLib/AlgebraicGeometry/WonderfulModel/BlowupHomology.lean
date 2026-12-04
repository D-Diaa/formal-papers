module

public import PaperLib.AlgebraicTopology.RationalHomotopy.Rationalization.FieldEquiv
public import TauCeti.Topology.ComplexProjectiveSpace.Homogeneous

import TauCeti.Algebra.Category.ModuleCat.Finrank
import TauCeti.AlgebraicTopology.Singular.Excision
import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic
import TauCeti.AlgebraicTopology.Singular.ProdThomPair
import TauCeti.Analysis.Normed.Module.Ball.Action
import TauCeti.LinearAlgebra.Exact
import TauCeti.Topology.ComplexProjectiveSpace.Charts

/-!
# Division-Ring Singular Homology of Projective Bundles and Blowup Steps

This module establishes the singular homology tools over arbitrary division rings `F : Type` needed
to compute the Betti numbers of projective permutohedral iterated blowups without appealing to
commutative Künneth formulas, Thom classes, or manifold orientations:

1. **Punctured complex projective space (`complexProjectivePuncturedHomotopyEquiv`)**:
   Constructs an explicit homotopy equivalence between `TauCeti.ComplexProjectiveSpace d` and the
   punctured projective space `{TauCeti.ComplexProjectiveSpace.basePoint (d + 1)}ᶜ` in
   `TauCeti.ComplexProjectiveSpace (d + 1)` via coordinate-hyperplane inclusion and normalized
   linear projection on the unit sphere.
2. **Trivial complex projective bundles (`prodComplexProjectiveSpace_bettiNumber`)**:
   For any topological space `Z` with degreewise finite-dimensional singular homology over a
   division ring `F` and vanishing odd Betti numbers, proves by induction on `d` (via relative
   excision on the zeroth affine chart and `TauCeti.prodThomPairSingularHomologyIso`) that
   `Z × TauCeti.ComplexProjectiveSpace d` has degreewise finite-dimensional singular homology over
   `F`, vanishing odd Betti numbers, and even Betti numbers
   `∑ α ∈ Finset.range (min (d + 1) (i + 1)), b_{2(i - α)}(Z; F)`.
3. **Mayer--Vietoris single-center blowup step (`blowupMayerVietoris_bettiNumber`)**:
   Given open covers `X' = U' ∪ V'` and `X = U ∪ V` intertwined by `π : C(X', X)` such that `π`
   induces `F`-homology equivalences on `U' → U` and `U' ∩ V' → U ∩ V` while `V ≃ₕ Z` and
   `V' ≃ₕ Z × ℂP^d` intertwine `π|_{V'}` with `Prod.fst` up to homotopy, proves by a direct
   Mayer--Vietoris diagram chase that `X'` inherits degreewise finite-dimensional homology over `F`,
   vanishing odd Betti numbers, and even Betti numbers
   `b_{2i}(X; F) + ∑ α ∈ Finset.Ico 1 (min (d + 1) (i + 1)), b_{2(i - α)}(Z; F)`.

## Main declarations

* `AlgebraicGeometry.complexProjectivePuncturedHomotopyEquiv`
* `AlgebraicGeometry.prodComplexProjectiveSpace_bettiNumber`
* `AlgebraicGeometry.prodComplexProjectiveSpace_fin1_witness`
* `AlgebraicGeometry.blowupMayerVietoris_bettiNumber`
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Metric Set Topology

namespace AlgebraicGeometry

section PuncturedProjectiveSpace

private lemma unitSphere_ne_zero (c : sphere (0 : ℂ) 1) : (c : ℂ) ≠ 0 :=
  norm_ne_zero_iff.mp <| by
    rw [mem_sphere_zero_iff_norm.mp c.2]
    exact one_ne_zero

private def cpTailVec {d : ℕ} (v : EuclideanSpace ℂ (Fin (d + 2))) :
    EuclideanSpace ℂ (Fin (d + 1)) :=
  WithLp.toLp 2 fun j ↦ v j.succ

private lemma continuous_cpTailVec (d : ℕ) :
    Continuous (cpTailVec (d := d)) :=
  (PiLp.continuous_toLp 2 _).comp <|
    continuous_pi fun j ↦ PiLp.continuous_apply 2 _ j.succ

private lemma cpTailVec_smul {d : ℕ} (c : ℂ) (v : EuclideanSpace ℂ (Fin (d + 2))) :
    cpTailVec (c • v) = c • cpTailVec v := by
  ext j
  simp [cpTailVec]

private lemma cpTailVec_real_smul {d : ℕ} (r : ℝ) (v : EuclideanSpace ℂ (Fin (d + 2))) :
    cpTailVec (r • v) = r • cpTailVec v := by
  ext j
  simp [cpTailVec]

private lemma norm_sq_eq_zero_add_cpTailVec {d : ℕ} (v : EuclideanSpace ℂ (Fin (d + 2))) :
    ‖v‖ ^ 2 = ‖v 0‖ ^ 2 + ‖cpTailVec v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp [cpTailVec]

private lemma mk_eq_basePoint_iff {d : ℕ}
    (v : sphere (0 : EuclideanSpace ℂ (Fin (d + 2))) 1) :
    TauCeti.ComplexProjectiveSpace.mk (d + 1) v =
      TauCeti.ComplexProjectiveSpace.basePoint (d + 1) ↔
      cpTailVec v.1 = 0 := by
  rw [TauCeti.ComplexProjectiveSpace.basePoint_def,
    TauCeti.ComplexProjectiveSpace.mk_eq_mk_iff]
  constructor
  · rintro ⟨c, hc⟩
    have hv := congrArg Subtype.val hc.symm
    ext j
    have hj := congrArg (fun w : EuclideanSpace ℂ (Fin (d + 2)) ↦ w j.succ) hv
    simpa [cpTailVec, TauCeti.Sphere.coe_sphere_smul, EuclideanSpace.single,
      Fin.succ_ne_zero] using hj
  · intro htail
    have hnorm : ‖v.1 0‖ ^ 2 = 1 := by
      have h1 := norm_sq_eq_zero_add_cpTailVec v.1
      rw [mem_sphere_zero_iff_norm.mp v.2, htail, norm_zero] at h1
      linarith
    have hv0 : ‖v.1 0‖ = 1 := by
      nlinarith [norm_nonneg (v.1 0)]
    refine ⟨⟨v.1 0, mem_sphere_zero_iff_norm.mpr hv0⟩, Subtype.ext ?_⟩
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [TauCeti.Sphere.coe_sphere_smul, EuclideanSpace.single]
    · have hj : cpTailVec v.1 j = 0 := by rw [htail, PiLp.zero_apply]
      simpa [cpTailVec, TauCeti.Sphere.coe_sphere_smul, EuclideanSpace.single,
        Fin.succ_ne_zero] using hj.symm

private def cpConsZero {d : ℕ} (u : EuclideanSpace ℂ (Fin (d + 1))) :
    EuclideanSpace ℂ (Fin (d + 2)) :=
  WithLp.toLp 2 (Fin.cons 0 fun j ↦ u j)

private lemma continuous_cpConsZero (d : ℕ) :
    Continuous (cpConsZero (d := d)) :=
  (PiLp.continuous_toLp 2 _).comp <|
    continuous_const.finCons (continuous_pi fun j ↦ PiLp.continuous_apply 2 _ j)

private lemma norm_cpConsZero {d : ℕ} (u : EuclideanSpace ℂ (Fin (d + 1))) :
    ‖cpConsZero u‖ = ‖u‖ := by
  have hsq : ‖cpConsZero u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [norm_sq_eq_zero_add_cpTailVec]
    have h0 : cpConsZero u 0 = 0 := rfl
    have ht : cpTailVec (cpConsZero u) = u := by
      ext j
      rfl
    rw [h0, ht, norm_zero]
    ring
  nlinarith [norm_nonneg (cpConsZero u), norm_nonneg u]

private def cpConsZeroSphere (d : ℕ)
    (u : sphere (0 : EuclideanSpace ℂ (Fin (d + 1))) 1) :
    sphere (0 : EuclideanSpace ℂ (Fin (d + 2))) 1 :=
  ⟨cpConsZero u.1, mem_sphere_zero_iff_norm.mpr <|
    (norm_cpConsZero u.1).trans (mem_sphere_zero_iff_norm.mp u.2)⟩

private def cpHyperplaneMap (d : ℕ) :
    TauCeti.ComplexProjectiveSpace d → TauCeti.ComplexProjectiveSpace (d + 1) :=
  TauCeti.ComplexProjectiveSpace.lift d
    (fun u ↦ TauCeti.ComplexProjectiveSpace.mk (d + 1) (cpConsZeroSphere d u))
    fun c u ↦ by
      have hsmul : cpConsZeroSphere d (c • u) = c • cpConsZeroSphere d u := by
        apply Subtype.ext
        ext i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp [cpConsZeroSphere, cpConsZero, TauCeti.Sphere.coe_sphere_smul]
        · simp [cpConsZeroSphere, cpConsZero, TauCeti.Sphere.coe_sphere_smul]
      rw [hsmul, TauCeti.ComplexProjectiveSpace.mk_smul]

private lemma cpHyperplaneMap_mk (d : ℕ)
    (u : sphere (0 : EuclideanSpace ℂ (Fin (d + 1))) 1) :
    cpHyperplaneMap d (TauCeti.ComplexProjectiveSpace.mk d u) =
      TauCeti.ComplexProjectiveSpace.mk (d + 1) (cpConsZeroSphere d u) :=
  TauCeti.ComplexProjectiveSpace.lift_mk d _ _ u

private lemma continuous_cpHyperplaneMap (d : ℕ) :
    Continuous (cpHyperplaneMap d) := by
  rw [(TauCeti.ComplexProjectiveSpace.isOpenQuotientMap_mk d).isQuotientMap.continuous_iff]
  have hcomp : cpHyperplaneMap d ∘ TauCeti.ComplexProjectiveSpace.mk d =
      fun u ↦ TauCeti.ComplexProjectiveSpace.mk (d + 1) (cpConsZeroSphere d u) :=
    funext (cpHyperplaneMap_mk d)
  rw [hcomp]
  exact (TauCeti.ComplexProjectiveSpace.continuous_mk (d + 1)).comp
    (((continuous_cpConsZero d).comp continuous_subtype_val).subtype_mk _)

private lemma cpHyperplaneMap_ne_basePoint (d : ℕ) (q : TauCeti.ComplexProjectiveSpace d) :
    cpHyperplaneMap d q ≠ TauCeti.ComplexProjectiveSpace.basePoint (d + 1) := by
  obtain ⟨u, rfl⟩ := TauCeti.ComplexProjectiveSpace.mk_surjective d q
  rw [cpHyperplaneMap_mk, Ne, mk_eq_basePoint_iff]
  have ht : cpTailVec (cpConsZeroSphere d u).1 = u.1 := by
    ext j
    rfl
  rw [ht]
  intro hu0
  have h1 := mem_sphere_zero_iff_norm.mp u.2
  rw [hu0, norm_zero] at h1
  exact zero_ne_one h1

private def cpNormalizeSphere {n : ℕ} {w : EuclideanSpace ℂ (Fin (n + 1))} (hw : w ≠ 0) :
    sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 :=
  ⟨(‖w‖⁻¹ : ℝ) • w, mem_sphere_zero_iff_norm.mpr <| by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]⟩

private lemma cpNormalizeSphere_smul {n : ℕ} (c : sphere (0 : ℂ) 1)
    {w : EuclideanSpace ℂ (Fin (n + 1))} (hw : w ≠ 0) :
    cpNormalizeSphere (n := n) (w := (c : ℂ) • w)
        (smul_ne_zero (unitSphere_ne_zero c) hw) =
      c • cpNormalizeSphere hw := by
  apply Subtype.ext
  have hc : ‖(c : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp c.2
  change ((‖(c : ℂ) • w‖⁻¹ : ℝ) • ((c : ℂ) • w)) = (c : ℂ) • ((‖w‖⁻¹ : ℝ) • w)
  rw [norm_smul, hc, one_mul]
  ext j
  simp only [PiLp.smul_apply, Complex.real_smul, smul_eq_mul]
  ring

private def cpRetractSphere (d : ℕ)
    (v : sphere (0 : EuclideanSpace ℂ (Fin (d + 2))) 1) :
    TauCeti.ComplexProjectiveSpace d :=
  if h : cpTailVec v.1 = 0 then
    TauCeti.ComplexProjectiveSpace.basePoint d
  else
    TauCeti.ComplexProjectiveSpace.mk d (cpNormalizeSphere h)

private lemma cpRetractSphere_smul (d : ℕ) (c : sphere (0 : ℂ) 1)
    (v : sphere (0 : EuclideanSpace ℂ (Fin (d + 2))) 1) :
    cpRetractSphere d (c • v) = cpRetractSphere d v := by
  have hc0 : (c : ℂ) ≠ 0 := unitSphere_ne_zero c
  have htail : cpTailVec (c • v).1 = (c : ℂ) • cpTailVec v.1 := cpTailVec_smul (c : ℂ) v.1
  by_cases h : cpTailVec v.1 = 0
  · have h' : cpTailVec (c • v).1 = 0 := by rw [htail, h, smul_zero]
    rw [cpRetractSphere, dite_eq_left h', cpRetractSphere, dite_eq_left h]
  · have h' : cpTailVec (c • v).1 ≠ 0 := by
      rw [htail]
      exact smul_ne_zero hc0 h
    rw [cpRetractSphere, dite_eq_right h', cpRetractSphere, dite_eq_right h]
    have heq : cpNormalizeSphere h' = c • cpNormalizeSphere h := by
      simpa only [htail] using cpNormalizeSphere_smul c h
    rw [heq, TauCeti.ComplexProjectiveSpace.mk_smul]

private def cpRetractTotal (d : ℕ) :
    TauCeti.ComplexProjectiveSpace (d + 1) → TauCeti.ComplexProjectiveSpace d :=
  TauCeti.ComplexProjectiveSpace.lift (d + 1) (cpRetractSphere d) (cpRetractSphere_smul d)

private lemma cpRetractTotal_mk (d : ℕ)
    (v : sphere (0 : EuclideanSpace ℂ (Fin (d + 2))) 1) :
    cpRetractTotal d (TauCeti.ComplexProjectiveSpace.mk (d + 1) v) = cpRetractSphere d v :=
  TauCeti.ComplexProjectiveSpace.lift_mk (d + 1) _ _ v

private lemma continuousOn_cpRetractTotal (d : ℕ) :
    ContinuousOn (cpRetractTotal d) ({TauCeti.ComplexProjectiveSpace.basePoint (d + 1)}ᶜ) := by
  intro p hp
  apply ContinuousAt.continuousWithinAt
  obtain ⟨v, rfl⟩ := TauCeti.ComplexProjectiveSpace.mk_surjective (d + 1) p
  have hv : cpTailVec v.1 ≠ 0 := fun h0 ↦ hp ((mk_eq_basePoint_iff v).mpr h0)
  apply TauCeti.ComplexProjectiveSpace.continuousAt_lift
  let U : Set (sphere (0 : EuclideanSpace ℂ (Fin (d + 2))) 1) :=
    {w | cpTailVec w.1 ≠ 0}
  have hU_open : IsOpen U :=
    isOpen_ne_fun ((continuous_cpTailVec d).comp continuous_subtype_val) continuous_const
  let g : U → TauCeti.ComplexProjectiveSpace d := fun w ↦
    TauCeti.ComplexProjectiveSpace.mk d (cpNormalizeSphere w.2)
  have hg_cont : Continuous g := by
    refine (TauCeti.ComplexProjectiveSpace.continuous_mk d).comp (Continuous.subtype_mk ?_ _)
    have htail_cont : Continuous fun w : U ↦ cpTailVec w.1.1 :=
      (continuous_cpTailVec d).comp (continuous_subtype_val.comp continuous_subtype_val)
    have hinv_cont : Continuous fun w : U ↦ (‖cpTailVec w.1.1‖⁻¹ : ℝ) :=
      htail_cont.norm.inv₀ fun w ↦ norm_ne_zero_iff.mpr w.2
    exact hinv_cont.smul htail_cont
  have hcongr : ContinuousOn (cpRetractSphere d) U := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine hg_cont.congr fun w ↦ ?_
    change g w = cpRetractSphere d w.1
    rw [cpRetractSphere, dite_eq_right w.2]
  exact hcongr.continuousAt (hU_open.mem_nhds hv)

private def cpScaleVec {d : ℕ} (t : ℝ) (v : EuclideanSpace ℂ (Fin (d + 2))) :
    EuclideanSpace ℂ (Fin (d + 2)) :=
  WithLp.toLp 2 (Fin.cons (t • v 0) fun j ↦ v j.succ)

private lemma continuous_cpScaleVec (d : ℕ) :
    Continuous fun tv : ℝ × EuclideanSpace ℂ (Fin (d + 2)) ↦ cpScaleVec tv.1 tv.2 :=
  (PiLp.continuous_toLp 2 _).comp <|
    (continuous_fst.smul ((PiLp.continuous_apply 2 _ 0).comp continuous_snd)).finCons
      (continuous_pi fun j ↦ (PiLp.continuous_apply 2 _ j.succ).comp continuous_snd)

private lemma cpTailVec_cpScaleVec {d : ℕ} (t : ℝ) (v : EuclideanSpace ℂ (Fin (d + 2))) :
    cpTailVec (cpScaleVec t v) = cpTailVec v := by
  ext j
  rfl

private lemma cpScaleVec_ne_zero {d : ℕ} (t : ℝ) {v : EuclideanSpace ℂ (Fin (d + 2))}
    (hv : cpTailVec v ≠ 0) : cpScaleVec t v ≠ 0 := by
  intro h0
  apply hv
  rw [← cpTailVec_cpScaleVec t v, h0]
  ext j
  rfl

private lemma cpScaleVec_smul {d : ℕ} (t : ℝ) (c : ℂ) (v : EuclideanSpace ℂ (Fin (d + 2))) :
    cpScaleVec t (c • v) = c • cpScaleVec t v := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [cpScaleVec, Complex.real_smul, mul_left_comm]
  · simp [cpScaleVec]

private def cpHomotopySphere (d : ℕ)
    (tv : unitInterval × sphere (0 : EuclideanSpace ℂ (Fin (d + 2))) 1) :
    TauCeti.ComplexProjectiveSpace (d + 1) :=
  if h : cpTailVec tv.2.1 = 0 then
    TauCeti.ComplexProjectiveSpace.basePoint (d + 1)
  else
    TauCeti.ComplexProjectiveSpace.mk (d + 1)
      (cpNormalizeSphere (cpScaleVec_ne_zero (tv.1 : ℝ) h))

private lemma cpHomotopySphere_smul (d : ℕ) (t : unitInterval) (c : sphere (0 : ℂ) 1)
    (v : sphere (0 : EuclideanSpace ℂ (Fin (d + 2))) 1) :
    cpHomotopySphere d (t, c • v) = cpHomotopySphere d (t, v) := by
  have hc0 : (c : ℂ) ≠ 0 := unitSphere_ne_zero c
  have htail : cpTailVec (c • v).1 = (c : ℂ) • cpTailVec v.1 := cpTailVec_smul (c : ℂ) v.1
  by_cases h : cpTailVec v.1 = 0
  · have h' : cpTailVec (c • v).1 = 0 := by rw [htail, h, smul_zero]
    change (if h1 : cpTailVec (c • v).1 = 0 then _ else _) =
      (if h2 : cpTailVec v.1 = 0 then _ else _)
    rw [dite_eq_left h', dite_eq_left h]
  · have h' : cpTailVec (c • v).1 ≠ 0 := by
      rw [htail]
      exact smul_ne_zero hc0 h
    change (if h1 : cpTailVec (c • v).1 = 0 then _ else _) =
      (if h2 : cpTailVec v.1 = 0 then _ else _)
    rw [dite_eq_right h', dite_eq_right h]
    have hsc : cpScaleVec (t : ℝ) (c • v).1 = (c : ℂ) • cpScaleVec (t : ℝ) v.1 :=
      cpScaleVec_smul (t : ℝ) (c : ℂ) v.1
    have heq : cpNormalizeSphere (cpScaleVec_ne_zero (t : ℝ) h') =
        c • cpNormalizeSphere (cpScaleVec_ne_zero (t : ℝ) h) := by
      have := cpNormalizeSphere_smul c (cpScaleVec_ne_zero (t : ℝ) h)
      simpa only [hsc] using this
    rw [heq, TauCeti.ComplexProjectiveSpace.mk_smul]

private def cpHomotopyTotal (d : ℕ)
    (tp : unitInterval × TauCeti.ComplexProjectiveSpace (d + 1)) :
    TauCeti.ComplexProjectiveSpace (d + 1) :=
  TauCeti.ComplexProjectiveSpace.lift (d + 1)
    (fun v ↦ cpHomotopySphere d (tp.1, v))
    (cpHomotopySphere_smul d tp.1)
    tp.2

private lemma cpHomotopyTotal_mk (d : ℕ) (t : unitInterval)
    (v : sphere (0 : EuclideanSpace ℂ (Fin (d + 2))) 1) :
    cpHomotopyTotal d (t, TauCeti.ComplexProjectiveSpace.mk (d + 1) v) =
      cpHomotopySphere d (t, v) :=
  TauCeti.ComplexProjectiveSpace.lift_mk (d + 1) _ _ v

private lemma continuous_cpHomotopyRestrict (d : ℕ) :
    Continuous fun tp : unitInterval ×
        ↥({TauCeti.ComplexProjectiveSpace.basePoint (d + 1)}ᶜ :
          Set (TauCeti.ComplexProjectiveSpace (d + 1))) ↦
      cpHomotopyTotal d (tp.1, tp.2.1) := by
  rw [continuous_iff_continuousAt]
  intro tp
  let emb : unitInterval ×
      ↥({TauCeti.ComplexProjectiveSpace.basePoint (d + 1)}ᶜ :
        Set (TauCeti.ComplexProjectiveSpace (d + 1))) →
      unitInterval × TauCeti.ComplexProjectiveSpace (d + 1) :=
    fun q ↦ (q.1, q.2.1)
  have hcont_sub : Continuous emb :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  suffices hcont_at : ContinuousAt (cpHomotopyTotal d) (emb tp) from
    hcont_at.comp (hcont_sub.continuousAt (x := tp))
  rcases tp with ⟨t, ⟨p, hp⟩⟩
  obtain ⟨v, rfl⟩ := TauCeti.ComplexProjectiveSpace.mk_surjective (d + 1) p
  have hv : cpTailVec v.1 ≠ 0 := fun h0 ↦ hp ((mk_eq_basePoint_iff v).mpr h0)
  have hq_id : IsOpenQuotientMap (id : unitInterval → unitInterval) := IsOpenQuotientMap.id
  have hq : IsOpenQuotientMap (Prod.map (id : unitInterval → unitInterval)
      (TauCeti.ComplexProjectiveSpace.mk (d + 1))) :=
    hq_id.prodMap (TauCeti.ComplexProjectiveSpace.isOpenQuotientMap_mk (d + 1))
  refine (hq.continuousAt_comp_iff (g := cpHomotopyTotal d) (x := (t, v))).mp ?_
  have hcomp_eq : cpHomotopyTotal d ∘
      Prod.map id (TauCeti.ComplexProjectiveSpace.mk (d + 1)) = cpHomotopySphere d := by
    ext ⟨s, w⟩
    exact cpHomotopyTotal_mk d s w
  rw [hcomp_eq]
  let W : Set (unitInterval × sphere (0 : EuclideanSpace ℂ (Fin (d + 2))) 1) :=
    {sw | cpTailVec sw.2.1 ≠ 0}
  have hW_open : IsOpen W :=
    isOpen_ne_fun ((continuous_cpTailVec d).comp (continuous_subtype_val.comp continuous_snd))
      continuous_const
  let g : W → TauCeti.ComplexProjectiveSpace (d + 1) := fun sw ↦
    TauCeti.ComplexProjectiveSpace.mk (d + 1)
      (cpNormalizeSphere (cpScaleVec_ne_zero (sw.1.1 : ℝ) sw.2))
  have hg_cont : Continuous g := by
    refine (TauCeti.ComplexProjectiveSpace.continuous_mk (d + 1)).comp (Continuous.subtype_mk ?_ _)
    have hsc_cont : Continuous fun sw : W ↦ cpScaleVec (sw.1.1 : ℝ) sw.1.2.1 :=
      (continuous_cpScaleVec d).comp <|
        (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
    have hinv_cont : Continuous fun sw : W ↦ (‖cpScaleVec (sw.1.1 : ℝ) sw.1.2.1‖⁻¹ : ℝ) :=
      hsc_cont.norm.inv₀ fun sw ↦
        norm_ne_zero_iff.mpr (cpScaleVec_ne_zero (sw.1.1 : ℝ) sw.2)
    exact hinv_cont.smul hsc_cont
  have hcongr : ContinuousOn (cpHomotopySphere d) W := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine hg_cont.congr fun sw ↦ ?_
    change g sw = cpHomotopySphere d sw.1
    rw [cpHomotopySphere, dite_eq_right sw.2]
  exact hcongr.continuousAt (hW_open.mem_nhds hv)

private lemma cpHomotopyTotal_ne_basePoint (d : ℕ) (t : unitInterval)
    (p : ↥({TauCeti.ComplexProjectiveSpace.basePoint (d + 1)}ᶜ :
      Set (TauCeti.ComplexProjectiveSpace (d + 1)))) :
    cpHomotopyTotal d (t, p.1) ≠ TauCeti.ComplexProjectiveSpace.basePoint (d + 1) := by
  rcases p with ⟨p, hp⟩
  obtain ⟨v, rfl⟩ := TauCeti.ComplexProjectiveSpace.mk_surjective (d + 1) p
  have hv : cpTailVec v.1 ≠ 0 := fun h0 ↦ hp ((mk_eq_basePoint_iff v).mpr h0)
  change cpHomotopyTotal d (t, TauCeti.ComplexProjectiveSpace.mk (d + 1) v) ≠ _
  rw [cpHomotopyTotal_mk, cpHomotopySphere, dite_eq_right hv, Ne, mk_eq_basePoint_iff]
  change cpTailVec ((‖cpScaleVec (t : ℝ) v.1‖⁻¹ : ℝ) • cpScaleVec (t : ℝ) v.1) ≠ 0
  rw [cpTailVec_real_smul, cpTailVec_cpScaleVec]
  exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (cpScaleVec_ne_zero (t : ℝ) hv))) hv

/-- **Hyperplane deformation retraction of punctured complex projective space**
(`\label{lem:wond-cp-punctured-homotopy}`): the coordinate hyperplane inclusion
`ℂP^d ↪ ℂP^{d+1} \ {[e₀]}` sending `[z₀ : … : z_d] ↦ [0 : z₀ : … : z_d]` is a homotopy equivalence,
with homotopy inverse given by normalized linear projection away from `basePoint (d + 1)`. -/
@[no_expose]
def complexProjectivePuncturedHomotopyEquiv (d : ℕ) :
    ContinuousMap.HomotopyEquiv (TauCeti.ComplexProjectiveSpace d)
      ↥({TauCeti.ComplexProjectiveSpace.basePoint (d + 1)}ᶜ :
        Set (TauCeti.ComplexProjectiveSpace (d + 1))) :=
  let incl : C(TauCeti.ComplexProjectiveSpace d,
      ↥({TauCeti.ComplexProjectiveSpace.basePoint (d + 1)}ᶜ :
        Set (TauCeti.ComplexProjectiveSpace (d + 1)))) :=
    ⟨fun q ↦ ⟨cpHyperplaneMap d q, cpHyperplaneMap_ne_basePoint d q⟩,
      (continuous_cpHyperplaneMap d).subtype_mk _⟩
  let retr : C(↥({TauCeti.ComplexProjectiveSpace.basePoint (d + 1)}ᶜ :
      Set (TauCeti.ComplexProjectiveSpace (d + 1))),
      TauCeti.ComplexProjectiveSpace d) :=
    ⟨fun p ↦ cpRetractTotal d p.1,
      (continuousOn_iff_continuous_domRestrict.mp (continuousOn_cpRetractTotal d))⟩
  let H : ContinuousMap.Homotopy (incl.comp retr) (ContinuousMap.id _) :=
    { toContinuousMap := ⟨fun tp ↦ ⟨cpHomotopyTotal d (tp.1, tp.2.1),
          cpHomotopyTotal_ne_basePoint d tp.1 tp.2⟩,
        (continuous_cpHomotopyRestrict d).subtype_mk _⟩
      map_zero_left := fun ⟨p, hp⟩ ↦ by
        obtain ⟨v, rfl⟩ := TauCeti.ComplexProjectiveSpace.mk_surjective (d + 1) p
        have hv : cpTailVec v.1 ≠ 0 := fun h0 ↦ hp ((mk_eq_basePoint_iff v).mpr h0)
        apply Subtype.ext
        change cpHomotopyTotal d (0, TauCeti.ComplexProjectiveSpace.mk (d + 1) v) =
          cpHyperplaneMap d (cpRetractTotal d (TauCeti.ComplexProjectiveSpace.mk (d + 1) v))
        rw [cpHomotopyTotal_mk, cpRetractTotal_mk, cpHomotopySphere, dite_eq_right hv,
          cpRetractSphere, dite_eq_right hv, cpHyperplaneMap_mk]
        congr 1
        apply Subtype.ext
        have hsc0 : cpScaleVec 0 v.1 = cpConsZero (cpTailVec v.1) := by
          ext i
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · simp [cpScaleVec, cpConsZero]
          · rfl
        have hnorm0 : ‖cpScaleVec 0 v.1‖ = ‖cpTailVec v.1‖ := by
          rw [hsc0, norm_cpConsZero]
        change ((‖cpScaleVec 0 v.1‖⁻¹ : ℝ) • cpScaleVec 0 v.1) =
          cpConsZero ((‖cpTailVec v.1‖⁻¹ : ℝ) • cpTailVec v.1)
        rw [hnorm0, hsc0]
        ext i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp [cpConsZero]
        · simp [cpConsZero]
      map_one_left := fun ⟨p, hp⟩ ↦ by
        obtain ⟨v, rfl⟩ := TauCeti.ComplexProjectiveSpace.mk_surjective (d + 1) p
        have hv : cpTailVec v.1 ≠ 0 := fun h0 ↦ hp ((mk_eq_basePoint_iff v).mpr h0)
        apply Subtype.ext
        change cpHomotopyTotal d (1, TauCeti.ComplexProjectiveSpace.mk (d + 1) v) =
          TauCeti.ComplexProjectiveSpace.mk (d + 1) v
        rw [cpHomotopyTotal_mk, cpHomotopySphere, dite_eq_right hv]
        congr 1
        apply Subtype.ext
        have hsc1 : cpScaleVec 1 v.1 = v.1 := by
          ext i
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · simp [cpScaleVec]
          · rfl
        change ((‖cpScaleVec 1 v.1‖⁻¹ : ℝ) • cpScaleVec 1 v.1) = v.1
        rw [hsc1, mem_sphere_zero_iff_norm.mp v.2, inv_one, one_smul] }
  { toFun := incl
    invFun := retr
    left_inv := by
      have hcomp : retr.comp incl = ContinuousMap.id _ := by
        ext1 q
        obtain ⟨u, rfl⟩ := TauCeti.ComplexProjectiveSpace.mk_surjective d q
        have htail : cpTailVec (cpConsZeroSphere d u).1 = u.1 := by
          ext j
          rfl
        have hu0 : u.1 ≠ 0 := by
          intro h0
          have h1 := mem_sphere_zero_iff_norm.mp u.2
          rw [h0, norm_zero] at h1
          exact zero_ne_one h1
        have hv : cpTailVec (cpConsZeroSphere d u).1 ≠ 0 := by
          rw [htail]
          exact hu0
        change cpRetractTotal d (cpHyperplaneMap d (TauCeti.ComplexProjectiveSpace.mk d u)) =
          TauCeti.ComplexProjectiveSpace.mk d u
        rw [cpHyperplaneMap_mk, cpRetractTotal_mk, cpRetractSphere, dite_eq_right hv]
        congr 1
        apply Subtype.ext
        simp [cpNormalizeSphere, htail, mem_sphere_zero_iff_norm.mp u.2]
      rw [hcomp]
    right_inv := ⟨H⟩ }

end PuncturedProjectiveSpace

section TrivialProjectiveBundle

private lemma subsingleton_singularHomology_of_betti_zero {F : Type} [DivisionRing F]
    {Y : Type} [TopologicalSpace Y] {n : ℕ}
    (hfin : Module.Finite F
      (((singularHomologyFunctor (ModuleCat.{0} F) n).obj (ModuleCat.of F F)).obj (TopCat.of Y)))
    (hb : TauCeti.bettiNumber F Y n = 0) :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{0} F) n).obj (ModuleCat.of F F)).obj
      (TopCat.of Y)) := by
  let _ := hfin
  rw [TauCeti.bettiNumber_def] at hb
  exact Module.finrank_zero_iff.mp hb

private lemma isZero_ssetHomology_of_betti_zero {F : Type} [DivisionRing F]
    {Y : Type} [TopologicalSpace Y] {n : ℕ}
    (hfin : Module.Finite F
      (((singularHomologyFunctor (ModuleCat.{0} F) n).obj (ModuleCat.of F F)).obj (TopCat.of Y)))
    (hb : TauCeti.bettiNumber F Y n = 0) :
    IsZero ((TopCat.toSSet.obj (TopCat.of Y)).homology (ModuleCat.of F F) n) := by
  let M : ModuleCat.{0} F := (TopCat.toSSet.obj (TopCat.of Y)).homology (ModuleCat.of F F) n
  have hM : M = (((singularHomologyFunctor (ModuleCat.{0} F) n).obj (ModuleCat.of F F)).obj
      (TopCat.of Y)) := rfl
  have : Subsingleton M := by
    rw [hM]
    exact subsingleton_singularHomology_of_betti_zero hfin hb
  exact ModuleCat.isZero_of_subsingleton M

private def homotopyEquivProdRight (Z : Type) [TopologicalSpace Z]
    {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (e : ContinuousMap.HomotopyEquiv A B) :
    ContinuousMap.HomotopyEquiv (Z × A) (Z × B) where
  toFun := (ContinuousMap.id Z).prodMap e.toFun
  invFun := (ContinuousMap.id Z).prodMap e.invFun
  left_inv := by
    obtain ⟨H⟩ := e.left_inv
    refine ⟨{
      toContinuousMap := ⟨fun tza ↦ (tza.2.1, H (tza.1, tza.2.2)),
        (continuous_fst.comp continuous_snd).prodMk
          (H.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))⟩
      map_zero_left := fun za ↦ Prod.ext rfl (H.map_zero_left za.2)
      map_one_left := fun za ↦ Prod.ext rfl (H.map_one_left za.2) }⟩
  right_inv := by
    obtain ⟨H⟩ := e.right_inv
    refine ⟨{
      toContinuousMap := ⟨fun tzb ↦ (tzb.2.1, H (tzb.1, tzb.2.2)),
        (continuous_fst.comp continuous_snd).prodMk
          (H.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))⟩
      map_zero_left := fun zb ↦ Prod.ext rfl (H.map_zero_left zb.2)
      map_one_left := fun zb ↦ Prod.ext rfl (H.map_one_left zb.2) }⟩

private def affineOpenZeroHomeomorph (d : ℕ) :
    ↥(TauCeti.ComplexProjectiveSpace.affineOpen (0 : Fin (d + 2))) ≃ₜ (Fin (d + 1) → ℂ) where
  toFun p := TauCeti.ComplexProjectiveSpace.affineChart (0 : Fin (d + 2)) p.1
  invFun z := ⟨TauCeti.ComplexProjectiveSpace.affineParam (0 : Fin (d + 2)) z, by simp⟩
  left_inv p := Subtype.ext <| by
    change TauCeti.ComplexProjectiveSpace.affineParam 0
        (TauCeti.ComplexProjectiveSpace.affineChart 0 p.1) = p.1
    rw [funext (TauCeti.ComplexProjectiveSpace.affineChart_apply 0 p.1)]
    exact TauCeti.ComplexProjectiveSpace.affineParam_ratio 0 p.2
  right_inv z := by
    ext j
    simp
  continuous_toFun := continuousOn_iff_continuous_domRestrict.mp
    (TauCeti.ComplexProjectiveSpace.affineChart_source (0 : Fin (d + 2)) ▸
      (TauCeti.ComplexProjectiveSpace.affineChart (0 : Fin (d + 2))).continuousOn)
  continuous_invFun := (TauCeti.ComplexProjectiveSpace.continuous_affineParam 0).subtype_mk _

private lemma basePoint_mem_affineOpen_zero (d : ℕ) :
    TauCeti.ComplexProjectiveSpace.basePoint (d + 1) ∈
      TauCeti.ComplexProjectiveSpace.affineOpen (0 : Fin (d + 2)) := by
  rw [TauCeti.ComplexProjectiveSpace.mem_affineOpen_iff,
    TauCeti.ComplexProjectiveSpace.basePoint_def,
    TauCeti.ComplexProjectiveSpace.ratio_mk]
  simp [EuclideanSpace.single]

private lemma basePoint_eq_affineParam_zero (d : ℕ) :
    TauCeti.ComplexProjectiveSpace.basePoint (d + 1) =
      TauCeti.ComplexProjectiveSpace.affineParam (0 : Fin (d + 2)) 0 := by
  have hp := basePoint_mem_affineOpen_zero d
  have hrat := TauCeti.ComplexProjectiveSpace.affineParam_ratio (0 : Fin (d + 2)) hp
  have hzero : (fun j : Fin (d + 1) ↦ TauCeti.ComplexProjectiveSpace.ratio (0 : Fin (d + 2))
      (Fin.succAbove 0 j) (TauCeti.ComplexProjectiveSpace.basePoint (d + 1))) = 0 := by
    ext j
    rw [TauCeti.ComplexProjectiveSpace.basePoint_def,
      TauCeti.ComplexProjectiveSpace.ratio_mk]
    simp [EuclideanSpace.single, Fin.succ_ne_zero]
  rw [hzero] at hrat
  exact hrat.symm

private lemma affineOpenZeroHomeomorph_eq_zero_iff (d : ℕ)
    (p : ↥(TauCeti.ComplexProjectiveSpace.affineOpen (0 : Fin (d + 2)))) :
    affineOpenZeroHomeomorph d p = 0 ↔
      p.1 = TauCeti.ComplexProjectiveSpace.basePoint (d + 1) := by
  rw [basePoint_eq_affineParam_zero d]
  constructor
  · intro h
    have hp := congrArg Subtype.val ((affineOpenZeroHomeomorph d).symm_apply_apply p)
    rw [h] at hp
    exact hp.symm
  · intro h
    have hsub : p = ⟨TauCeti.ComplexProjectiveSpace.affineParam 0 0, by simp⟩ := Subtype.ext h
    rw [hsub]
    exact (affineOpenZeroHomeomorph d).right_inv 0

/-- **Division-ring singular homology of trivial complex projective bundles**
(`\label{prop:wond-prod-cp-betti}`): if `Z` has degreewise finite-dimensional singular homology over
a division ring `F` and vanishing odd Betti numbers, then `Z × ℂP^d` also has degreewise
finite-dimensional singular homology over `F`, vanishing odd Betti numbers, and even Betti numbers
`∑ α ∈ Finset.range (min (d + 1) (i + 1)), b_{2(i - α)}(Z; F)`. -/
theorem prodComplexProjectiveSpace_bettiNumber {Z : Type} [TopologicalSpace Z] (d : ℕ)
    (F : Type) [DivisionRing F]
    (hZ_fin : ∀ j : ℕ, Module.Finite F
      (((singularHomologyFunctor (ModuleCat.{0} F) j).obj (ModuleCat.of F F)).obj (TopCat.of Z)))
    (hZ_odd : ∀ i : ℕ, TauCeti.bettiNumber F Z (2 * i + 1) = 0) :
    (∀ j : ℕ, Module.Finite F
      (((singularHomologyFunctor (ModuleCat.{0} F) j).obj (ModuleCat.of F F)).obj
        (TopCat.of (Z × TauCeti.ComplexProjectiveSpace d)))) ∧
    (∀ i : ℕ,
      TauCeti.bettiNumber F (Z × TauCeti.ComplexProjectiveSpace d) (2 * i + 1) = 0) ∧
    (∀ i : ℕ,
      TauCeti.bettiNumber F (Z × TauCeti.ComplexProjectiveSpace d) (2 * i) =
        ∑ α ∈ Finset.range (min (d + 1) (i + 1)), TauCeti.bettiNumber F Z (2 * (i - α))) := by
  induction d with
  | zero =>
    let _ : Unique (TauCeti.ComplexProjectiveSpace 0) :=
      uniqueOfSubsingleton (TauCeti.ComplexProjectiveSpace.basePoint 0)
    let e0 : (Z × TauCeti.ComplexProjectiveSpace 0) ≃ₜ Z :=
      Homeomorph.prodUnique Z (TauCeti.ComplexProjectiveSpace 0)
    let heqv := e0.toHomotopyEquiv.isFieldHomologyEquiv F
    refine ⟨fun j ↦ (heqv.finite_singularHomology_iff j).mpr (hZ_fin j), fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [heqv.bettiNumber_eq (2 * i + 1)]
      exact hZ_odd i
    · have hmin : min (0 + 1) (i + 1) = 1 := by omega
      rw [heqv.bettiNumber_eq (2 * i), hmin, Finset.range_one, Finset.sum_singleton, Nat.sub_zero]
  | succ d ih =>
    obtain ⟨ih_fin, ih_odd, ih_even⟩ := ih
    let R := ModuleCat.of F F
    let p₀ := TauCeti.ComplexProjectiveSpace.basePoint (d + 1)
    let Xtot := TopCat.of (Z × TauCeti.ComplexProjectiveSpace (d + 1))
    let K : Set Xtot := {q | q.2 = p₀}
    let U₀ : Set Xtot := {q | q.2 ∈ TauCeti.ComplexProjectiveSpace.affineOpen (0 : Fin (d + 2))}
    have hU₀_open : IsOpen U₀ :=
      (TauCeti.ComplexProjectiveSpace.isOpen_affineOpen 0).preimage continuous_snd
    have hK_closed : IsClosed K := isClosed_singleton.preimage continuous_snd
    have hp₀_mem : p₀ ∈ TauCeti.ComplexProjectiveSpace.affineOpen (0 : Fin (d + 2)) :=
      basePoint_mem_affineOpen_zero d
    have hKU₀ : K ⊆ U₀ := fun q hq ↦ by
      have hq2 : q.2 = p₀ := hq
      change q.2 ∈ TauCeti.ComplexProjectiveSpace.affineOpen (0 : Fin (d + 2))
      rw [hq2]
      exact hp₀_mem
    let P : TopPair.{0} := TopPair.ofSubset (X := Xtot) Kᶜ
    have hexc (m : ℕ) : IsIso (TopPair.singularHomologyMap (TopPair.excisionMap U₀ Kᶜ) R m) :=
      TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset R hU₀_open hK_closed hKU₀ m
    let eU₀ : ↥U₀ ≃ₜ Z × (Fin (d + 1) → ℂ) :=
      { toFun := fun q ↦ (q.1.1, affineOpenZeroHomeomorph d ⟨q.1.2, q.2⟩)
        invFun := fun zv ↦ ⟨(zv.1, ((affineOpenZeroHomeomorph d).symm zv.2).1),
          ((affineOpenZeroHomeomorph d).symm zv.2).2⟩
        left_inv := fun q ↦ Subtype.ext (Prod.ext rfl <|
          congrArg Subtype.val ((affineOpenZeroHomeomorph d).symm_apply_apply ⟨q.1.2, q.2⟩))
        right_inv := fun zv ↦ Prod.ext rfl ((affineOpenZeroHomeomorph d).apply_symm_apply zv.2)
        continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
          ((affineOpenZeroHomeomorph d).continuous.comp
            ((continuous_snd.comp continuous_subtype_val).subtype_mk _))
        continuous_invFun := Continuous.subtype_mk
          (continuous_fst.prodMk
            (continuous_subtype_val.comp
              ((affineOpenZeroHomeomorph d).symm.continuous.comp continuous_snd))) _ }
    let eThomPair : TopPair.interPair U₀ Kᶜ ≅ TauCeti.prodThomPair Z (Fin (d + 1) → ℂ) :=
      TopPair.ofSubsetIso eU₀ fun q ↦ by
        change q.1.2 ≠ p₀ ↔ affineOpenZeroHomeomorph d ⟨q.1.2, q.2⟩ ≠ 0
        exact (affineOpenZeroHomeomorph_eq_zero_iff d ⟨q.1.2, q.2⟩).not.symm
    let relThomIso (m : ℕ) :
        P.singularHomology R m ≅ (TauCeti.prodThomPair Z (Fin (d + 1) → ℂ)).singularHomology R m :=
      (@asIso _ _ _ _ _ (hexc m)).symm ≪≫
        asIso (TopPair.singularHomologyMap eThomPair.hom R m)
    have hfr : Module.finrank ℝ (Fin (d + 1) → ℂ) = 2 * (d + 1) := by
      rw [Module.finrank_pi_fintype ℝ]
      simp [Complex.finrank_real_complex, mul_comm]
    have hrel_zero_lt {m : ℕ} (hm : m < 2 * (d + 1)) : IsZero (P.singularHomology R m) :=
      (TauCeti.isZero_singularHomology_prodThomPair R Z (Fin (d + 1) → ℂ)
        (hfr.symm ▸ hm)).of_iso (relThomIso m)
    let relBaseIso (n m : ℕ) (hnm : n + 2 * (d + 1) = m) :
        P.singularHomology R m ≅ ((singularHomologyFunctor (ModuleCat.{0} F) n).obj R).obj
          (TopCat.of Z) :=
      relThomIso m ≪≫ TauCeti.prodThomPairSingularHomologyIso R Z (Fin (d + 1) → ℂ) n m
        (by omega)
    have hrel_fin (m : ℕ) : Module.Finite F ↥(P.singularHomology R m) := by
      by_cases hm : m < 2 * (d + 1)
      · have := ModuleCat.subsingleton_of_isZero (hrel_zero_lt hm)
        exact Module.Finite.of_finite
      · let iso := relBaseIso (m - 2 * (d + 1)) m (by omega)
        exact (Module.Finite.equiv_iff iso.toLinearEquiv).mpr (hZ_fin (m - 2 * (d + 1)))
    have hrel_odd (i : ℕ) : IsZero (P.singularHomology R (2 * i + 1)) := by
      by_cases hm : 2 * i + 1 < 2 * (d + 1)
      · exact hrel_zero_lt hm
      · let iso := relBaseIso (2 * (i - (d + 1)) + 1) (2 * i + 1) (by omega)
        have hsub := subsingleton_singularHomology_of_betti_zero
          (hZ_fin (2 * (i - (d + 1)) + 1)) (hZ_odd (i - (d + 1)))
        have : Subsingleton ↥(P.singularHomology R (2 * i + 1)) :=
          iso.toLinearEquiv.toEquiv.subsingleton
        exact ModuleCat.isZero_of_subsingleton (P.singularHomology R (2 * i + 1))
    let eSubHomeo :
        ↥(Kᶜ : Set Xtot) ≃ₜ Z × ↥({p₀}ᶜ : Set (TauCeti.ComplexProjectiveSpace (d + 1))) :=
      { toFun := fun q ↦ (q.1.1, ⟨q.1.2, q.2⟩)
        invFun := fun zp ↦ ⟨(zp.1, zp.2.1), zp.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
        continuous_invFun := Continuous.subtype_mk
          (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)) _ }
    let eSub : ContinuousMap.HomotopyEquiv ↥(Kᶜ : Set Xtot)
        (Z × TauCeti.ComplexProjectiveSpace d) :=
      eSubHomeo.toHomotopyEquiv.trans
        (homotopyEquivProdRight Z (complexProjectivePuncturedHomotopyEquiv d).symm)
    let heqvSub := eSub.isFieldHomologyEquiv F
    have hSub_fin (j : ℕ) : Module.Finite F
        (((singularHomologyFunctor (ModuleCat.{0} F) j).obj R).obj P.snd) :=
      (heqvSub.finite_singularHomology_iff j).mpr (ih_fin j)
    have hSub_odd_betti (i : ℕ) : TauCeti.bettiNumber F ↥(Kᶜ : Set Xtot) (2 * i + 1) = 0 := by
      rw [heqvSub.bettiNumber_eq (2 * i + 1)]
      exact ih_odd i
    have hSub_even_betti (i : ℕ) : TauCeti.bettiNumber F ↥(Kᶜ : Set Xtot) (2 * i) =
        ∑ α ∈ Finset.range (min (d + 1) (i + 1)), TauCeti.bettiNumber F Z (2 * (i - α)) := by
      rw [heqvSub.bettiNumber_eq (2 * i)]
      exact ih_even i
    have hX_fin (j : ℕ) : Module.Finite F
        (((singularHomologyFunctor (ModuleCat.{0} F) j).obj R).obj Xtot) := by
      have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
        (P.singularHomology_exact_space R j)
      dsimp only [ShortComplex.mk] at hex
      have _ : FiniteDimensional F ↥((TopCat.toSSet.obj P.snd).homology R j) := hSub_fin j
      have _ : FiniteDimensional F ↥(P.singularHomology R j) := hrel_fin j
      exact TauCeti.finiteDimensional_of_exact hex
    have hX_odd (i : ℕ) : TauCeti.bettiNumber F Xtot (2 * i + 1) = 0 := by
      have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
        (P.singularHomology_exact_space R (2 * i + 1))
      dsimp only [ShortComplex.mk] at hex
      have _ : Subsingleton ↥((TopCat.toSSet.obj P.snd).homology R (2 * i + 1)) :=
        subsingleton_singularHomology_of_betti_zero (hSub_fin (2 * i + 1)) (hSub_odd_betti i)
      have _ : Subsingleton ↥(P.singularHomology R (2 * i + 1)) :=
        ModuleCat.subsingleton_of_isZero (hrel_odd i)
      have _ : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} F) (2 * i + 1)).obj R).obj
          Xtot) := TauCeti.subsingleton_of_exact hex
      rw [TauCeti.bettiNumber_def]
      exact Module.finrank_zero_of_subsingleton
    refine ⟨hX_fin, hX_odd, fun i ↦ ?_⟩
    by_cases hdi : d + 1 ≤ i
    · have hmono : Mono (SSet.homologyMap (TopCat.toSSet.map P.map) R (2 * i)) :=
        P.mono_homologyMap_map_of_isZero R (hrel_odd i)
      have hinj : Function.Injective
          (SSet.homologyMap (TopCat.toSSet.map P.map) R (2 * i)).hom :=
        (ModuleCat.mono_iff_injective _).mp hmono
      have hSub_prev_zero : IsZero ((TopPair.toSSetPair.obj P).left.homology R (2 * i - 1)) := by
        have hodd_idx : 2 * i - 1 = 2 * (i - 1) + 1 := by omega
        rw [hodd_idx]
        exact isZero_ssetHomology_of_betti_zero (hSub_fin (2 * (i - 1) + 1))
          (hSub_odd_betti (i - 1))
      have hepi : Epi (P.singularHomologyπ R (2 * i)) :=
        (P.singularHomology_exact_relative R (2 * i) (2 * i - 1) (by omega)).epi_f
          (hSub_prev_zero.eq_of_tgt _ _)
      have hsurj : Function.Surjective (P.singularHomologyπ R (2 * i)).hom :=
        (ModuleCat.epi_iff_surjective _).mp hepi
      have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
        (P.singularHomology_exact_space R (2 * i))
      dsimp only [ShortComplex.mk] at hex
      have _ : FiniteDimensional F ↥((TopCat.toSSet.obj P.fst).homology R (2 * i)) :=
        hX_fin (2 * i)
      have hdim := hex.finrank_eq_add hinj hsurj
      have hrel_dim : Module.finrank F ↥(P.singularHomology R (2 * i)) =
          TauCeti.bettiNumber F Z (2 * (i - (d + 1))) := by
        let iso := relBaseIso (2 * (i - (d + 1))) (2 * i) (by omega)
        rw [TauCeti.bettiNumber_def]
        exact iso.toLinearEquiv.finrank_eq
      have hsub_dim : Module.finrank F ↥((TopCat.toSSet.obj P.snd).homology R (2 * i)) =
          TauCeti.bettiNumber F ↥(Kᶜ : Set Xtot) (2 * i) :=
        (TauCeti.bettiNumber_def F ↥(Kᶜ : Set Xtot) (2 * i)).symm
      have htot_dim : Module.finrank F ↥((TopCat.toSSet.obj P.fst).homology R (2 * i)) =
          TauCeti.bettiNumber F Xtot (2 * i) :=
        (TauCeti.bettiNumber_def F Xtot (2 * i)).symm
      rw [← htot_dim, hdim, hsub_dim, hrel_dim, hSub_even_betti i]
      have hmin1 : min (d + 1 + 1) (i + 1) = d + 1 + 1 := by omega
      have hmin0 : min (d + 1) (i + 1) = d + 1 := by omega
      rw [hmin1, hmin0, Finset.sum_range_succ _ (d + 1)]
    · have hiso : IsIso (SSet.homologyMap (TopCat.toSSet.map P.map) R (2 * i)) :=
        P.isIso_homologyMap_map_of_isZero R (hrel_odd i) (hrel_zero_lt (by omega))
      let eIso := (@asIso _ _ _ _ _ hiso).toLinearEquiv
      have htot_eq : TauCeti.bettiNumber F Xtot (2 * i) =
          TauCeti.bettiNumber F ↥(Kᶜ : Set Xtot) (2 * i) := by
        rw [TauCeti.bettiNumber_def, TauCeti.bettiNumber_def]
        exact eIso.symm.finrank_eq
      have hmin1 : min (d + 1 + 1) (i + 1) = i + 1 := by omega
      have hmin0 : min (d + 1) (i + 1) = i + 1 := by omega
      rw [htot_eq, hSub_even_betti i, hmin1, hmin0]

/-- Non-vacuity witness (`\label{prop:wond-prod-cp-betti}`): over `ℚ`, the product
`ℂP¹ × ℂP¹` satisfies `b₂(ℂP¹ × ℂP¹; ℚ) = 2`. -/
theorem prodComplexProjectiveSpace_fin1_witness :
    TauCeti.bettiNumber ℚ (TauCeti.ComplexProjectiveSpace 1 × TauCeti.ComplexProjectiveSpace 1) 2 =
      2 := by
  have hfin (j : ℕ) : Module.Finite ℚ
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) j).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of (TauCeti.ComplexProjectiveSpace 1))) := by
    rcases Nat.even_or_odd j with hj_even | hj_odd
    · obtain ⟨i, rfl⟩ := hj_even.exists_two_nsmul
      rw [two_nsmul]
      by_cases hi : i ≤ 1
      · have heq : i + i = 2 * i := by omega
        rw [heq]
        have iso := TauCeti.ComplexProjectiveSpace.singularHomologyIso (ModuleCat.of ℚ ℚ) hi
        exact (Module.Finite.equiv_iff iso.toLinearEquiv).mpr (Module.Finite.self ℚ)
      · have hzero := TauCeti.ComplexProjectiveSpace.isZero_singularHomology_of_lt
          (ModuleCat.of ℚ ℚ) (n := 1) (k := i + i) (by omega)
        have := ModuleCat.subsingleton_of_isZero hzero
        exact Module.Finite.of_finite
    · have hzero := TauCeti.ComplexProjectiveSpace.isZero_singularHomology_of_odd
        (ModuleCat.of ℚ ℚ) (n := 1) (k := j) hj_odd
      have := ModuleCat.subsingleton_of_isZero hzero
      exact Module.Finite.of_finite
  have hodd (i : ℕ) : TauCeti.bettiNumber ℚ (TauCeti.ComplexProjectiveSpace 1) (2 * i + 1) = 0 := by
    rw [TauCeti.bettiNumber_complexProjectiveSpace]
    simp
  have h := (prodComplexProjectiveSpace_bettiNumber 1 ℚ hfin hodd).2.2 1
  simpa [TauCeti.bettiNumber_complexProjectiveSpace] using h

end TrivialProjectiveBundle

section BlowupMayerVietoris

private lemma hom_congr_apply {F : Type} [Ring F] {A B : ModuleCat.{0} F}
    {f g : A ⟶ B} (h : f = g) (x : A) : f.hom x = g.hom x :=
  congrArg (fun k : A ⟶ B ↦ k.hom x) h

private lemma hom_comp_eq {F : Type} [Ring F] {A B C D : ModuleCat.{0} F}
    {f : A ⟶ B} {g : B ⟶ D} {f' : A ⟶ C} {g' : C ⟶ D} (h : f ≫ g = f' ≫ g') (x : A) :
    g.hom (f.hom x) = g'.hom (f'.hom x) :=
  hom_congr_apply h x

private lemma hom_comp_zero_apply {F : Type} [Ring F] {A B C : ModuleCat.{0} F}
    {f : A ⟶ B} {g : B ⟶ C} (h : f ≫ g = 0) (x : A) : g.hom (f.hom x) = 0 :=
  hom_congr_apply h x

private lemma hom_comp_id_apply {F : Type} [Ring F] {A B : ModuleCat.{0} F}
    {f : A ⟶ B} {g : B ⟶ A} (h : f ≫ g = 𝟙 A) (x : A) : g.hom (f.hom x) = x :=
  hom_congr_apply h x

private lemma hom_comp_single_apply {F : Type} [Ring F] {A B C : ModuleCat.{0} F}
    {f : A ⟶ B} {g : B ⟶ C} {k : A ⟶ C} (h : f ≫ g = k) (x : A) : g.hom (f.hom x) = k.hom x :=
  hom_congr_apply h x

private lemma biprod_ext_moduleCat {F : Type} [Ring F] {A B : ModuleCat.{0} F}
    {x y : ↥(A ⊞ B)}
    (hfst : (biprod.fst (X := A) (Y := B)).hom x = (biprod.fst (X := A) (Y := B)).hom y)
    (hsnd : (biprod.snd (X := A) (Y := B)).hom x = (biprod.snd (X := A) (Y := B)).hom y) :
    x = y := by
  have hx := hom_congr_apply (biprod.total (X := A) (Y := B)) x
  have hy := hom_congr_apply (biprod.total (X := A) (Y := B)) y
  simp only [ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.id_apply] at hx hy
  rw [← hx, ← hy, hfst, hsnd]

private lemma blowupMayerVietoris_surjective_V
    {V' V Z : Type} [TopologicalSpace V'] [TopologicalSpace V] [TopologicalSpace Z]
    (d : ℕ) (F : Type) [DivisionRing F] (πV : C(V', V))
    (eV : ContinuousMap.HomotopyEquiv V Z)
    (eV' : ContinuousMap.HomotopyEquiv V' (Z × TauCeti.ComplexProjectiveSpace d))
    (hcomm : ContinuousMap.Homotopy (eV.toFun.comp πV)
      ((ContinuousMap.fst : C(Z × TauCeti.ComplexProjectiveSpace d, Z)).comp eV'.toFun))
    (j : ℕ) :
    Function.Surjective
      (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom πV)) (ModuleCat.of F F) j).hom := by
  let R := ModuleCat.of F F
  let Hj := (singularHomologyFunctor (ModuleCat.{0} F) j).obj R
  let secZ : C(Z, Z × TauCeti.ComplexProjectiveSpace d) :=
    ⟨fun z ↦ (z, TauCeti.ComplexProjectiveSpace.basePoint d),
      continuous_id.prodMk continuous_const⟩
  have hsec : (ContinuousMap.fst : C(Z × TauCeti.ComplexProjectiveSpace d, Z)).comp secZ =
      ContinuousMap.id Z := by
    ext1 z
    rfl
  have hfst_surj : Function.Surjective
      (Hj.map (TopCat.ofHom
        (ContinuousMap.fst : C(Z × TauCeti.ComplexProjectiveSpace d, Z)))).hom := fun y ↦
    ⟨(Hj.map (TopCat.ofHom secZ)).hom y,
      congrArg (fun g : Hj.obj (TopCat.of Z) ⟶ Hj.obj (TopCat.of Z) ↦ g.hom y)
        ((Hj.map_comp (TopCat.ofHom secZ) (TopCat.ofHom ContinuousMap.fst)).symm.trans
          ((congrArg (Hj.map ∘ TopCat.ofHom) hsec).trans (Hj.map_id (TopCat.of Z))))⟩
  have hcomm_hom : Hj.map (TopCat.ofHom πV) ≫ Hj.map (TopCat.ofHom eV.toFun) =
      Hj.map (TopCat.ofHom eV'.toFun) ≫ Hj.map (TopCat.ofHom ContinuousMap.fst) := by
    rw [← Hj.map_comp, ← Hj.map_comp, ← TopCat.ofHom_comp, ← TopCat.ofHom_comp]
    exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor hcomm R j
  have hiso_eV : IsIso (Hj.map (TopCat.ofHom eV.toFun)) := (eV.isFieldHomologyEquiv F) j
  have hiso_eV' : IsIso (Hj.map (TopCat.ofHom eV'.toFun)) := (eV'.isFieldHomologyEquiv F) j
  have hrhs_surj : Function.Surjective
      (Hj.map (TopCat.ofHom eV'.toFun) ≫ Hj.map (TopCat.ofHom ContinuousMap.fst)).hom :=
    hfst_surj.comp ((ModuleCat.epi_iff_surjective _).mp (@IsIso.epi_of_iso _ _ _ _ _ hiso_eV'))
  rw [← hcomm_hom] at hrhs_surj
  intro v
  obtain ⟨u, hu⟩ := hrhs_surj ((Hj.map (TopCat.ofHom eV.toFun)).hom v)
  have hinj_eV : Function.Injective (Hj.map (TopCat.ofHom eV.toFun)).hom :=
    (ModuleCat.mono_iff_injective _).mp (@IsIso.mono_of_iso _ _ _ _ _ hiso_eV)
  exact ⟨u, hinj_eV hu⟩

private lemma blowupMayerVietoris_odd_subsingleton
    {X' X : Type} [TopologicalSpace X'] [TopologicalSpace X] (F : Type) [DivisionRing F]
    (π : C(X', X)) {U' V' : Set X'} {U V : Set X}
    (hU' : IsOpen U') (hV' : IsOpen V') (hU'V' : U' ∪ V' = Set.univ)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (hπU : Set.MapsTo π U' U) (hπV : Set.MapsTo π V' V)
    (heqU : (⟨hπU.restrict, π.continuous.restrict hπU⟩ : C(U', U)).IsFieldHomologyEquiv F)
    (heqUV : (⟨(hπU.inter_inter hπV).restrict,
      π.continuous.restrict (hπU.inter_inter hπV)⟩ :
        C(↥(U' ∩ V'), ↥(U ∩ V))).IsFieldHomologyEquiv F)
    (i : ℕ)
    (hX_sub : Subsingleton
      ↥((TopCat.toSSet.obj (TopCat.of X)).homology (ModuleCat.of F F) (2 * i + 1)))
    (hV'_sub : Subsingleton
      ↥((TopCat.toSSet.obj (TopCat.of V')).homology (ModuleCat.of F F) (2 * i + 1))) :
    Subsingleton
      ↥((TopCat.toSSet.obj (TopCat.of X')).homology (ModuleCat.of F F) (2 * i + 1)) := by
  let R := ModuleCat.of F F
  let n := 2 * i + 1
  let πTop : TopCat.of X' ⟶ TopCat.of X := TopCat.ofHom π
  let φUV := TopCat.toSSet.map (TopCat.ofHom
    (⟨(hπU.inter_inter hπV).restrict,
      π.continuous.restrict (hπU.inter_inter hπV)⟩ : C(↥(U' ∩ V'), ↥(U ∩ V))))
  let φU := TopCat.toSSet.map (TopCat.ofHom (⟨hπU.restrict, π.continuous.restrict hπU⟩ : C(U', U)))
  let φV := TopCat.toSSet.map (TopCat.ofHom (⟨hπV.restrict, π.continuous.restrict hπV⟩ : C(V', V)))
  let φX := TopCat.toSSet.map πTop
  have hisoUV (m : ℕ) : IsIso (SSet.homologyMap φUV R m) := heqUV m
  have hisoU (m : ℕ) : IsIso (SSet.homologyMap φU R m) := heqU m
  let t' := TopCat.toSSet.map
    (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (s := U') (t := V'))))
  let l' := TopCat.toSSet.map
    (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := U') (t := V'))))
  let r' := TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U'))
  let b' := TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V'))
  let t := TopCat.toSSet.map
    (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (s := U) (t := V))))
  let l := TopCat.toSSet.map
    (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := U) (t := V))))
  let r := TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U))
  let b := TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V))
  have ht_comm : t' ≫ φU = φUV ≫ t := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  have hr_comm : r' ≫ φX = φU ≫ r := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  have hb_comm : b' ≫ φX = φV ≫ b := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  let HU' := (TopCat.toSSet.obj (TopCat.of U')).homology R n
  let HV' := (TopCat.toSSet.obj (TopCat.of V')).homology R n
  let HU := (TopCat.toSSet.obj (TopCat.of U)).homology R n
  let HV := (TopCat.toSSet.obj (TopCat.of V)).homology R n
  refine Subsingleton.intro fun x y ↦ ?_
  suffices hzero : ∀ z : ↥((TopCat.toSSet.obj (TopCat.of X')).homology R n), z = 0 by
    rw [hzero x, hzero y]
  intro z
  have hπz : (SSet.homologyMap φX R n).hom z = 0 := @Subsingleton.elim _ hX_sub _ _
  have hδnat := hom_comp_eq
    (TopCat.mayerVietorisδ_naturality (X := TopCat.of X') (Y := TopCat.of X)
      R hU' hV' hU'V' hU hV hUV πTop hπU hπV n (2 * i) rfl) z
  rw [hπz, map_zero] at hδnat
  have hinjUV : Function.Injective (SSet.homologyMap φUV R (2 * i)).hom :=
    (ModuleCat.mono_iff_injective _).mp (@IsIso.mono_of_iso _ _ _ _ _ (hisoUV (2 * i)))
  have hδz : (TopCat.mayerVietorisδ (X := TopCat.of X') R hU' hV' hU'V' n (2 * i) rfl).hom z = 0 :=
    hinjUV (hδnat.trans (map_zero _).symm)
  have hex3' := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (TopCat.mayerVietoris_exact₃ (X := TopCat.of X') R hU' hV' hU'V' n (2 * i) rfl)
  dsimp only [ShortComplex.mk] at hex3'
  obtain ⟨w, rfl⟩ := (hex3' z).mp hδz
  let u := (biprod.fst (X := HU') (Y := HV')).hom w
  have hw_eq : w = (biprod.inl (X := HU') (Y := HV')).hom u :=
    biprod_ext_moduleCat (hom_comp_id_apply (biprod.inl_fst (X := HU') (Y := HV')) u).symm
      (@Subsingleton.elim _ hV'_sub _ _)
  have hfrom_nat := hom_comp_eq
    (SSet.mayerVietorisFromBiprod_naturality R φU φV φX hr_comm hb_comm n) w
  rw [hπz, hw_eq,
    hom_comp_eq (biprod.inl_map (SSet.homologyMap φU R n) (SSet.homologyMap φV R n)) u]
    at hfrom_nat
  have hex2 := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (TopCat.mayerVietoris_exact₂ (X := TopCat.of X) R hU hV hUV n)
  dsimp only [ShortComplex.mk] at hex2
  let inl_u := (biprod.inl (X := HU) (Y := HV)).hom ((SSet.homologyMap φU R n).hom u)
  obtain ⟨a, ha⟩ := (hex2 inl_u).mp hfrom_nat.symm
  have ha_fst := congrArg (biprod.fst (X := HU) (Y := HV)).hom ha
  rw [hom_comp_single_apply (SSet.mayerVietorisToBiprod_fst R t l n) a,
    hom_comp_id_apply (biprod.inl_fst (X := HU) (Y := HV)) _] at ha_fst
  let eUV_n := (@asIso _ _ _ _ _ (hisoUV n)).toLinearEquiv
  let a' := eUV_n.symm a
  have ht_a' : (SSet.homologyMap φU R n).hom ((SSet.homologyMap t' R n).hom a') =
      (SSet.homologyMap φU R n).hom u := by
    have hcomm_t := hom_comp_eq
      ((SSet.homologyMap_comp _ _ _ t' φU R n).symm.trans
        ((congrArg (SSet.homologyMap · R n) ht_comm).trans
          (SSet.homologyMap_comp _ _ _ φUV t R n))) a'
    have hsymm : (SSet.homologyMap φUV R n).hom a' = a := eUV_n.apply_symm_apply a
    rw [hcomm_t, hsymm, ha_fst]
  have hinjU : Function.Injective (SSet.homologyMap φU R n).hom :=
    (ModuleCat.mono_iff_injective _).mp (@IsIso.mono_of_iso _ _ _ _ _ (hisoU n))
  have hto_a' : (SSet.mayerVietorisToBiprod R t' l' n).hom a' = w := by
    rw [hw_eq]
    refine biprod_ext_moduleCat ?_ (@Subsingleton.elim _ hV'_sub _ _)
    exact (hom_comp_single_apply (SSet.mayerVietorisToBiprod_fst R t' l' n) a').trans
      ((hinjU ht_a').trans (hom_comp_id_apply (biprod.inl_fst (X := HU') (Y := HV')) u).symm)
  change (SSet.mayerVietorisFromBiprod R r' b' n).hom w = 0
  rw [← hto_a']
  exact hom_comp_zero_apply
    (SSet.mayerVietorisToBiprod_fromBiprod R
      ((TopCat.commSq_ofHom_inter U' V').map TopCat.toSSet) n) a'

private lemma blowupMayerVietoris_even_exact
    {X' X : Type} [TopologicalSpace X'] [TopologicalSpace X]
    (F : Type) [DivisionRing F]
    (π : C(X', X)) {U' V' : Set X'} {U V : Set X}
    (hU' : IsOpen U') (hV' : IsOpen V') (hU'V' : U' ∪ V' = Set.univ)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (hπU : Set.MapsTo π U' U) (hπV : Set.MapsTo π V' V)
    (heqU : (⟨hπU.restrict, π.continuous.restrict hπU⟩ : C(U', U)).IsFieldHomologyEquiv F)
    (heqUV : (⟨(hπU.inter_inter hπV).restrict,
      π.continuous.restrict (hπU.inter_inter hπV)⟩ :
        C(↥(U' ∩ V'), ↥(U ∩ V))).IsFieldHomologyEquiv F)
    (i : ℕ)
    (hsurjV : Function.Surjective
      (SSet.homologyMap
        (TopCat.toSSet.map (TopCat.ofHom (⟨hπV.restrict, π.continuous.restrict hπV⟩ : C(V', V))))
        (ModuleCat.of F F) (2 * i)).hom)
    (hX_odd_sub : Subsingleton
      ↥((TopCat.toSSet.obj (TopCat.of X)).homology (ModuleCat.of F F) (2 * i + 1)))
    (hV'_prev_sub : 0 < i → Subsingleton
      ↥((TopCat.toSSet.obj (TopCat.of V')).homology (ModuleCat.of F F) (2 * i - 1))) :
    let R := ModuleCat.of F F
    let n := 2 * i
    let πV : C(V', V) := ⟨hπV.restrict, π.continuous.restrict hπV⟩
    let φV := TopCat.toSSet.map (TopCat.ofHom πV)
    let K := LinearMap.ker (SSet.homologyMap φV R n).hom
    let HU' := (TopCat.toSSet.obj (TopCat.of U')).homology R n
    let HV' := (TopCat.toSSet.obj (TopCat.of V')).homology R n
    let r' := TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U'))
    let b' := TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V'))
    let gK : K →ₗ[F] ↥((TopCat.toSSet.obj (TopCat.of X')).homology R n) :=
      (SSet.mayerVietorisFromBiprod R r' b' n).hom.comp
        ((biprod.inr (X := HU') (Y := HV')).hom.comp K.subtype)
    let π_n : ↥((TopCat.toSSet.obj (TopCat.of X')).homology R n) →ₗ[F]
        ↥((TopCat.toSSet.obj (TopCat.of X)).homology R n) :=
      (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom π)) R n).hom
    Function.Injective gK ∧ Function.Exact gK π_n ∧ Function.Surjective π_n := by
  intro R n πV φV K HU' HV' r' b' gK π_n
  let πTop : TopCat.of X' ⟶ TopCat.of X := TopCat.ofHom π
  let φUV := TopCat.toSSet.map (TopCat.ofHom
    (⟨(hπU.inter_inter hπV).restrict,
      π.continuous.restrict (hπU.inter_inter hπV)⟩ : C(↥(U' ∩ V'), ↥(U ∩ V))))
  let φU := TopCat.toSSet.map (TopCat.ofHom (⟨hπU.restrict, π.continuous.restrict hπU⟩ : C(U', U)))
  let φX := TopCat.toSSet.map πTop
  have hisoUV (m : ℕ) : IsIso (SSet.homologyMap φUV R m) := heqUV m
  have hisoU (m : ℕ) : IsIso (SSet.homologyMap φU R m) := heqU m
  let t' := TopCat.toSSet.map
    (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (s := U') (t := V'))))
  let l' := TopCat.toSSet.map
    (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := U') (t := V'))))
  let t := TopCat.toSSet.map
    (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (s := U) (t := V))))
  let l := TopCat.toSSet.map
    (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := U) (t := V))))
  let r := TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U))
  let b := TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V))
  let HU := (TopCat.toSSet.obj (TopCat.of U)).homology R n
  let HV := (TopCat.toSSet.obj (TopCat.of V)).homology R n
  let inrMap := (biprod.inr (X := HU') (Y := HV')).hom
  let from' := (SSet.mayerVietorisFromBiprod R r' b' n).hom
  let from_ := (SSet.mayerVietorisFromBiprod R r b n).hom
  have ht_comm : t' ≫ φU = φUV ≫ t := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  have hl_comm : l' ≫ φV = φUV ≫ l := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  have hr_comm : r' ≫ φX = φU ≫ r := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  have hb_comm : b' ≫ φX = φV ≫ b := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  have hgK_inj : Function.Injective gK := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro k hk
    change from' (inrMap k.1) = 0 at hk
    have hex2' := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (TopCat.mayerVietoris_exact₂ (X := TopCat.of X') R hU' hV' hU'V' n)
    dsimp only [ShortComplex.mk] at hex2'
    obtain ⟨a', ha'⟩ := (hex2' (inrMap k.1)).mp hk
    have ha'_snd : -(SSet.homologyMap l' R n).hom a' = k.1 := by
      have h1 := congrArg (biprod.snd (X := HU') (Y := HV')).hom ha'
      have h2 := hom_comp_single_apply (SSet.mayerVietorisToBiprod_snd R t' l' n) a'
      simp only [ModuleCat.hom_neg, LinearMap.neg_apply] at h2
      exact h2.symm.trans (h1.trans (hom_comp_id_apply (biprod.inr_snd (X := HU') (Y := HV')) k.1))
    let a := (SSet.homologyMap φUV R n).hom a'
    have hto_a : (SSet.mayerVietorisToBiprod R t l n).hom a = 0 := by
      have hnat := hom_comp_eq
        (SSet.mayerVietorisToBiprod_naturality R φUV φU φV ht_comm hl_comm n) a'
      have ha'_eq : (SSet.mayerVietorisToBiprod R t' l' n).hom a' = inrMap k.1 := ha'
      rw [← hnat, ha'_eq,
        hom_comp_eq (biprod.inr_map (SSet.homologyMap φU R n) (SSet.homologyMap φV R n)) k.1,
        show (SSet.homologyMap φV R n).hom k.1 = 0 from k.2, map_zero]
    have hex1 := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (TopCat.mayerVietoris_exact₁ (X := TopCat.of X) R hU hV hUV (2 * i + 1) n rfl)
    dsimp only [ShortComplex.mk] at hex1
    obtain ⟨z, hz⟩ := (hex1 a).mp hto_a
    rw [@Subsingleton.elim _ hX_odd_sub z 0, map_zero] at hz
    have hinjUV : Function.Injective (SSet.homologyMap φUV R n).hom :=
      (ModuleCat.mono_iff_injective _).mp (@IsIso.mono_of_iso _ _ _ _ _ (hisoUV n))
    have ha'0 : a' = 0 := hinjUV (hz.symm.trans (map_zero _).symm)
    apply Subtype.ext
    rw [Submodule.coe_zero, ← ha'_snd, ha'0, map_zero, neg_zero]
  have hlift_biprod : Function.Surjective
      (biprod.map (SSet.homologyMap φU R n) (SSet.homologyMap φV R n)).hom := by
    intro w
    let u0 := (biprod.fst (X := HU) (Y := HV)).hom w
    let v0 := (biprod.snd (X := HU) (Y := HV)).hom w
    let eU_n := (@asIso _ _ _ _ _ (hisoU n)).toLinearEquiv
    obtain ⟨v1, hv1⟩ := hsurjV v0
    refine ⟨(biprod.inl (X := HU') (Y := HV')).hom (eU_n.symm u0) +
      (biprod.inr (X := HU') (Y := HV')).hom v1, ?_⟩
    rw [map_add,
      hom_comp_eq (biprod.inl_map (SSet.homologyMap φU R n) (SSet.homologyMap φV R n))
        (eU_n.symm u0),
      hom_comp_eq (biprod.inr_map (SSet.homologyMap φU R n) (SSet.homologyMap φV R n)) v1,
      show (SSet.homologyMap φU R n).hom (eU_n.symm u0) = u0 from eU_n.apply_symm_apply u0, hv1]
    have htot := hom_congr_apply (biprod.total (X := HU) (Y := HV)) w
    simpa only [ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.id_apply] using htot
  have hex_gK_π : Function.Exact gK π_n := by
    intro y'
    constructor
    · intro hy'
      have hw_exists : ∃ w', from' w' = y' := by
        rcases Nat.eq_zero_or_pos i with rfl | hi_pos
        · exact (ModuleCat.epi_iff_surjective _).mp
            (TopCat.epi_mayerVietorisFromBiprod_zero (X := TopCat.of X') R hU'V') y'
        · have hδnat := hom_comp_eq
            (TopCat.mayerVietorisδ_naturality (X := TopCat.of X') (Y := TopCat.of X)
              R hU' hV' hU'V' hU hV hUV πTop hπU hπV n (2 * i - 1) (by omega)) y'
          change (SSet.homologyMap φUV R (2 * i - 1)).hom _ =
            (TopCat.mayerVietorisδ (X := TopCat.of X) R hU hV hUV n (2 * i - 1) (by omega)).hom
              (π_n y') at hδnat
          rw [hy', map_zero] at hδnat
          have hinjUV : Function.Injective (SSet.homologyMap φUV R (2 * i - 1)).hom :=
            (ModuleCat.mono_iff_injective _).mp
              (@IsIso.mono_of_iso _ _ _ _ _ (hisoUV (2 * i - 1)))
          have hex3' := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
            (TopCat.mayerVietoris_exact₃ (X := TopCat.of X')
              R hU' hV' hU'V' n (2 * i - 1) (by omega))
          dsimp only [ShortComplex.mk] at hex3'
          exact (hex3' y').mp (hinjUV (hδnat.trans (map_zero _).symm))
      obtain ⟨w', rfl⟩ := hw_exists
      let w := (biprod.map (SSet.homologyMap φU R n) (SSet.homologyMap φV R n)).hom w'
      have hfrom_w : from_ w = 0 :=
        (hom_comp_eq (SSet.mayerVietorisFromBiprod_naturality R φU φV φX hr_comm hb_comm n)
          w').symm.trans hy'
      have hex2 := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
        (TopCat.mayerVietoris_exact₂ (X := TopCat.of X) R hU hV hUV n)
      dsimp only [ShortComplex.mk] at hex2
      obtain ⟨c, hc⟩ := (hex2 w).mp hfrom_w
      let eUV_n := (@asIso _ _ _ _ _ (hisoUV n)).toLinearEquiv
      let c' := eUV_n.symm c
      have hφUV_c' : (SSet.homologyMap φUV R n).hom c' = c := eUV_n.apply_symm_apply c
      have hmap_diff : (biprod.map (SSet.homologyMap φU R n) (SSet.homologyMap φV R n)).hom
          (w' - (SSet.mayerVietorisToBiprod R t' l' n).hom c') = 0 := by
        rw [map_sub, hom_comp_eq
          (SSet.mayerVietorisToBiprod_naturality R φUV φU φV ht_comm hl_comm n) c', hφUV_c']
        have hc_eq : (SSet.mayerVietorisToBiprod R t l n).hom c = w := hc
        rw [hc_eq, sub_self]
      let diff := w' - (SSet.mayerVietorisToBiprod R t' l' n).hom c'
      have hdiff_fst : (biprod.fst (X := HU') (Y := HV')).hom diff = 0 := by
        have h1 := (congrArg (biprod.fst (X := HU) (Y := HV)).hom hmap_diff).trans (map_zero _)
        have h2 := hom_comp_eq
          (biprod.map_fst (SSet.homologyMap φU R n) (SSet.homologyMap φV R n)) diff
        have hinjU : Function.Injective (SSet.homologyMap φU R n).hom :=
          (ModuleCat.mono_iff_injective _).mp (@IsIso.mono_of_iso _ _ _ _ _ (hisoU n))
        exact hinjU ((h2.symm.trans h1).trans (map_zero _).symm)
      let v1 := (biprod.snd (X := HU') (Y := HV')).hom diff
      have hv1_ker : v1 ∈ K := by
        change (SSet.homologyMap φV R n).hom v1 = 0
        have h1 := (congrArg (biprod.snd (X := HU) (Y := HV)).hom hmap_diff).trans (map_zero _)
        exact (hom_comp_eq
          (biprod.map_snd (SSet.homologyMap φU R n) (SSet.homologyMap φV R n)) diff).symm.trans h1
      have hdiff_eq : diff = inrMap v1 :=
        biprod_ext_moduleCat
          (hdiff_fst.trans (hom_comp_zero_apply (biprod.inr_fst (X := HU') (Y := HV')) v1).symm)
          (hom_comp_id_apply (biprod.inr_snd (X := HU') (Y := HV')) v1).symm
      refine ⟨⟨v1, hv1_ker⟩, ?_⟩
      change from' (inrMap v1) = from' w'
      rw [← hdiff_eq, map_sub]
      have hzero_to : from' ((SSet.mayerVietorisToBiprod R t' l' n).hom c') = 0 :=
        hom_comp_zero_apply
          (SSet.mayerVietorisToBiprod_fromBiprod R
            ((TopCat.commSq_ofHom_inter U' V').map TopCat.toSSet) n) c'
      rw [hzero_to, sub_zero]
    · rintro ⟨k, rfl⟩
      change π_n (from' (inrMap k.1)) = 0
      have hnat : π_n (from' (inrMap k.1)) =
          from_ ((biprod.map (SSet.homologyMap φU R n) (SSet.homologyMap φV R n)).hom
            (inrMap k.1)) :=
        hom_comp_eq (SSet.mayerVietorisFromBiprod_naturality R φU φV φX hr_comm hb_comm n)
          (inrMap k.1)
      rw [hnat, hom_comp_eq (biprod.inr_map (SSet.homologyMap φU R n) (SSet.homologyMap φV R n))
        k.1, show (SSet.homologyMap φV R n).hom k.1 = 0 from k.2, map_zero, map_zero]
  have hπ_surj : Function.Surjective π_n := by
    intro y
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · obtain ⟨w, rfl⟩ := (ModuleCat.epi_iff_surjective _).mp
        (TopCat.epi_mayerVietorisFromBiprod_zero (X := TopCat.of X) R hUV) y
      obtain ⟨w', hw'⟩ := hlift_biprod w
      refine ⟨from' w', ?_⟩
      have hnat : π_n (from' w') =
          from_ ((biprod.map (SSet.homologyMap φU R n) (SSet.homologyMap φV R n)).hom w') :=
        hom_comp_eq (SSet.mayerVietorisFromBiprod_naturality R φU φV φX hr_comm hb_comm n) w'
      rw [hnat, hw']
    · let HU_m := (TopCat.toSSet.obj (TopCat.of U)).homology R (2 * i - 1)
      let HV_m := (TopCat.toSSet.obj (TopCat.of V)).homology R (2 * i - 1)
      let HU'_m := (TopCat.toSSet.obj (TopCat.of U')).homology R (2 * i - 1)
      let HV'_m := (TopCat.toSSet.obj (TopCat.of V')).homology R (2 * i - 1)
      let c := (TopCat.mayerVietorisδ (X := TopCat.of X)
        R hU hV hUV n (2 * i - 1) (by omega)).hom y
      have hto_c : (SSet.mayerVietorisToBiprod R t l (2 * i - 1)).hom c = 0 :=
        hom_comp_zero_apply (TopCat.mayerVietorisδ_toBiprod (X := TopCat.of X)
          R hU hV hUV n (2 * i - 1) (by omega)) y
      have ht_c : (SSet.homologyMap t R (2 * i - 1)).hom c = 0 :=
        (hom_comp_single_apply (SSet.mayerVietorisToBiprod_fst R t l (2 * i - 1)) c).symm.trans
          ((congrArg (biprod.fst (X := HU_m) (Y := HV_m)).hom hto_c).trans (map_zero _))
      let eUV_m := (@asIso _ _ _ _ _ (hisoUV (2 * i - 1))).toLinearEquiv
      let c' := eUV_m.symm c
      have hφUV_c' : (SSet.homologyMap φUV R (2 * i - 1)).hom c' = c := eUV_m.apply_symm_apply c
      have ht_c' : (SSet.homologyMap t' R (2 * i - 1)).hom c' = 0 := by
        have hcomm_t := hom_comp_eq
          ((SSet.homologyMap_comp _ _ _ t' φU R (2 * i - 1)).symm.trans
            ((congrArg (SSet.homologyMap · R (2 * i - 1)) ht_comm).trans
              (SSet.homologyMap_comp _ _ _ φUV t R (2 * i - 1)))) c'
        rw [hφUV_c', ht_c] at hcomm_t
        have hinjU : Function.Injective (SSet.homologyMap φU R (2 * i - 1)).hom :=
          (ModuleCat.mono_iff_injective _).mp
            (@IsIso.mono_of_iso _ _ _ _ _ (hisoU (2 * i - 1)))
        exact hinjU (hcomm_t.trans (map_zero _).symm)
      have hsub_V'm : Subsingleton ↥HV'_m := hV'_prev_sub hi_pos
      have hto_c' : (SSet.mayerVietorisToBiprod R t' l' (2 * i - 1)).hom c' = 0 :=
        biprod_ext_moduleCat
          ((hom_comp_single_apply (SSet.mayerVietorisToBiprod_fst R t' l' (2 * i - 1)) c').trans
            (ht_c'.trans (map_zero _).symm))
          (@Subsingleton.elim _ hsub_V'm _ _)
      have hex1' := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
        (TopCat.mayerVietoris_exact₁ (X := TopCat.of X')
          R hU' hV' hU'V' n (2 * i - 1) (by omega))
      dsimp only [ShortComplex.mk] at hex1'
      obtain ⟨y₀, hy₀⟩ := (hex1' c').mp hto_c'
      have hδ_diff : (TopCat.mayerVietorisδ (X := TopCat.of X)
          R hU hV hUV n (2 * i - 1) (by omega)).hom (y - π_n y₀) = 0 := by
        rw [map_sub]
        have hδnat := hom_comp_eq
          (TopCat.mayerVietorisδ_naturality (X := TopCat.of X') (Y := TopCat.of X)
            R hU' hV' hU'V' hU hV hUV πTop hπU hπV n (2 * i - 1) (by omega)) y₀
        have hy₀_eq : (TopCat.mayerVietorisδ (X := TopCat.of X')
            R hU' hV' hU'V' n (2 * i - 1) (by omega)).hom y₀ = c' := hy₀
        change c - (TopCat.mayerVietorisδ (X := TopCat.of X)
          R hU hV hUV n (2 * i - 1) (by omega)).hom (π_n y₀) = 0
        rw [← hδnat, hy₀_eq, hφUV_c', sub_self]
      have hex3 := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
        (TopCat.mayerVietoris_exact₃ (X := TopCat.of X)
          R hU hV hUV n (2 * i - 1) (by omega))
      dsimp only [ShortComplex.mk] at hex3
      obtain ⟨w₀, hw₀⟩ := (hex3 (y - π_n y₀)).mp hδ_diff
      obtain ⟨w'₀, hw'₀⟩ := hlift_biprod w₀
      refine ⟨y₀ + from' w'₀, ?_⟩
      rw [map_add]
      have hnat : π_n (from' w'₀) =
          from_ ((biprod.map (SSet.homologyMap φU R n) (SSet.homologyMap φV R n)).hom w'₀) :=
        hom_comp_eq (SSet.mayerVietorisFromBiprod_naturality R φU φV φX hr_comm hb_comm n) w'₀
      change π_n y₀ + π_n (from' w'₀) = y
      rw [hnat, hw'₀, show from_ w₀ = y - π_n y₀ from hw₀, add_sub_cancel]
  exact ⟨hgK_inj, hex_gK_π, hπ_surj⟩

/-- **Mayer--Vietoris Betti-number formula for single-center blowup steps**
(`\label{thm:wond-blowup-mv-betti}`): given open covers `X' = U' ∪ V'` and `X = U ∪ V` intertwined
by `π : C(X', X)` such that `π` induces `F`-homology equivalences on `U' → U` and `U' ∩ V' → U ∩ V`
while `V ≃ₕ Z` and `V' ≃ₕ Z × ℂP^d` intertwine `π|_{V'}` with `Prod.fst` up to homotopy, if `X` and
`Z` have degreewise finite-dimensional singular homology over `F` and vanishing odd Betti numbers,
then `X'` also has degreewise finite-dimensional singular homology over `F`, vanishing odd Betti
numbers, and
`b_{2i}(X'; F) = b_{2i}(X; F) + ∑ α ∈ Finset.Ico 1 (min (d + 1) (i + 1)), b_{2(i - α)}(Z; F)`.
-/
theorem blowupMayerVietoris_bettiNumber
    {X' X Z : Type} [TopologicalSpace X'] [TopologicalSpace X] [TopologicalSpace Z]
    (d : ℕ) (F : Type) [DivisionRing F]
    (π : C(X', X)) {U' V' : Set X'} {U V : Set X}
    (hU' : IsOpen U') (hV' : IsOpen V') (hU'V' : U' ∪ V' = Set.univ)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (hπU : Set.MapsTo π U' U) (hπV : Set.MapsTo π V' V)
    (heqU : (⟨hπU.restrict, π.continuous.restrict hπU⟩ : C(U', U)).IsFieldHomologyEquiv F)
    (heqUV : (⟨(hπU.inter_inter hπV).restrict,
      π.continuous.restrict (hπU.inter_inter hπV)⟩ :
        C(↥(U' ∩ V'), ↥(U ∩ V))).IsFieldHomologyEquiv F)
    (eV : ContinuousMap.HomotopyEquiv V Z)
    (eV' : ContinuousMap.HomotopyEquiv V' (Z × TauCeti.ComplexProjectiveSpace d))
    (hcomm : ContinuousMap.Homotopy
      (eV.toFun.comp ⟨hπV.restrict, π.continuous.restrict hπV⟩)
      ((ContinuousMap.fst : C(Z × TauCeti.ComplexProjectiveSpace d, Z)).comp eV'.toFun))
    (hX_fin : ∀ j : ℕ, Module.Finite F
      (((singularHomologyFunctor (ModuleCat.{0} F) j).obj (ModuleCat.of F F)).obj (TopCat.of X)))
    (hX_odd : ∀ i : ℕ, TauCeti.bettiNumber F X (2 * i + 1) = 0)
    (hZ_fin : ∀ j : ℕ, Module.Finite F
      (((singularHomologyFunctor (ModuleCat.{0} F) j).obj (ModuleCat.of F F)).obj (TopCat.of Z)))
    (hZ_odd : ∀ i : ℕ, TauCeti.bettiNumber F Z (2 * i + 1) = 0) :
    (∀ j : ℕ, Module.Finite F
      (((singularHomologyFunctor (ModuleCat.{0} F) j).obj (ModuleCat.of F F)).obj (TopCat.of X'))) ∧
    (∀ i : ℕ, TauCeti.bettiNumber F X' (2 * i + 1) = 0) ∧
    (∀ i : ℕ, TauCeti.bettiNumber F X' (2 * i) =
      TauCeti.bettiNumber F X (2 * i) +
        ∑ α ∈ Finset.Ico 1 (min (d + 1) (i + 1)), TauCeti.bettiNumber F Z (2 * (i - α))) := by
  let R := ModuleCat.of F F
  obtain ⟨hZd_fin, hZd_odd, hZd_even⟩ := prodComplexProjectiveSpace_bettiNumber d F hZ_fin hZ_odd
  let heqvV := eV.isFieldHomologyEquiv F
  let heqvV' := eV'.isFieldHomologyEquiv F
  have hV_fin (j : ℕ) : Module.Finite F
      (((singularHomologyFunctor (ModuleCat.{0} F) j).obj R).obj (TopCat.of V)) :=
    (heqvV.finite_singularHomology_iff j).mpr (hZ_fin j)
  have hV'_fin (j : ℕ) : Module.Finite F
      (((singularHomologyFunctor (ModuleCat.{0} F) j).obj R).obj (TopCat.of V')) :=
    (heqvV'.finite_singularHomology_iff j).mpr (hZd_fin j)
  have hV'_odd (i : ℕ) : TauCeti.bettiNumber F V' (2 * i + 1) = 0 := by
    rw [heqvV'.bettiNumber_eq (2 * i + 1)]
    exact hZd_odd i
  have hV_even (i : ℕ) : TauCeti.bettiNumber F V (2 * i) = TauCeti.bettiNumber F Z (2 * i) :=
    heqvV.bettiNumber_eq (2 * i)
  have hV'_even (i : ℕ) : TauCeti.bettiNumber F V' (2 * i) =
      ∑ α ∈ Finset.range (min (d + 1) (i + 1)), TauCeti.bettiNumber F Z (2 * (i - α)) := by
    rw [heqvV'.bettiNumber_eq (2 * i)]
    exact hZd_even i
  let πV : C(V', V) := ⟨hπV.restrict, π.continuous.restrict hπV⟩
  have hsurjV (j : ℕ) : Function.Surjective
      (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom πV)) R j).hom :=
    blowupMayerVietoris_surjective_V d F πV eV eV' hcomm j
  have hX'_odd_sub (i : ℕ) : Subsingleton
      ↥((TopCat.toSSet.obj (TopCat.of X')).homology R (2 * i + 1)) :=
    blowupMayerVietoris_odd_subsingleton F π hU' hV' hU'V' hU hV hUV hπU hπV heqU heqUV i
      (subsingleton_singularHomology_of_betti_zero (hX_fin (2 * i + 1)) (hX_odd i))
      (subsingleton_singularHomology_of_betti_zero (hV'_fin (2 * i + 1)) (hV'_odd i))
  have hX'_odd_fin (i : ℕ) : Module.Finite F
      (((singularHomologyFunctor (ModuleCat.{0} F) (2 * i + 1)).obj R).obj (TopCat.of X')) := by
    have : Subsingleton
        (((singularHomologyFunctor (ModuleCat.{0} F) (2 * i + 1)).obj R).obj (TopCat.of X')) :=
      hX'_odd_sub i
    exact Module.Finite.of_finite
  have hX'_odd_betti (i : ℕ) : TauCeti.bettiNumber F X' (2 * i + 1) = 0 := by
    have : Subsingleton
        (((singularHomologyFunctor (ModuleCat.{0} F) (2 * i + 1)).obj R).obj (TopCat.of X')) :=
      hX'_odd_sub i
    rw [TauCeti.bettiNumber_def]
    exact Module.finrank_zero_of_subsingleton
  have hX'_even (i : ℕ) :
      Module.Finite F
        (((singularHomologyFunctor (ModuleCat.{0} F) (2 * i)).obj R).obj (TopCat.of X')) ∧
      TauCeti.bettiNumber F X' (2 * i) =
        TauCeti.bettiNumber F X (2 * i) +
          ∑ α ∈ Finset.Ico 1 (min (d + 1) (i + 1)), TauCeti.bettiNumber F Z (2 * (i - α)) := by
    let n := 2 * i
    have hprev : ∀ hpos : 0 < i, Subsingleton
        ↥((TopCat.toSSet.obj (TopCat.of V')).homology R (2 * i - 1)) := by
      intro hpos
      have hodd_idx : 2 * i - 1 = 2 * (i - 1) + 1 := by omega
      rw [hodd_idx]
      exact subsingleton_singularHomology_of_betti_zero
        (hV'_fin (2 * (i - 1) + 1)) (hV'_odd (i - 1))
    obtain ⟨hgK_inj, hex_gK_π, hπ_surj⟩ :=
      blowupMayerVietoris_even_exact F π hU' hV' hU'V' hU hV hUV hπU hπV heqU heqUV i
        (hsurjV n) (subsingleton_singularHomology_of_betti_zero (hX_fin (2 * i + 1)) (hX_odd i))
        hprev
    let fV := (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom πV)) R n).hom
    let K := LinearMap.ker fV
    have _ : FiniteDimensional F ↥((TopCat.toSSet.obj (TopCat.of V')).homology R n) := hV'_fin n
    have _ : FiniteDimensional F ↥((TopCat.toSSet.obj (TopCat.of V)).homology R n) := hV_fin n
    have _ : FiniteDimensional F K := Submodule.finiteDimensional_of_le le_top
    have _ : FiniteDimensional F ↥((TopCat.toSSet.obj (TopCat.of X)).homology R n) := hX_fin n
    have hX'_n_fin : FiniteDimensional F ↥((TopCat.toSSet.obj (TopCat.of X')).homology R n) :=
      TauCeti.finiteDimensional_of_exact hex_gK_π
    have hdim_X' := hex_gK_π.finrank_eq_add hgK_inj hπ_surj
    have hfV_rn := fV.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (hsurjV n), finrank_top] at hfV_rn
    have hV_dim : Module.finrank F ↥((TopCat.toSSet.obj (TopCat.of V)).homology R n) =
        TauCeti.bettiNumber F Z (2 * i) :=
      (TauCeti.bettiNumber_def F V n).symm.trans (hV_even i)
    have hV'_dim : Module.finrank F ↥((TopCat.toSSet.obj (TopCat.of V')).homology R n) =
        ∑ α ∈ Finset.range (min (d + 1) (i + 1)), TauCeti.bettiNumber F Z (2 * (i - α)) :=
      (TauCeti.bettiNumber_def F V' n).symm.trans (hV'_even i)
    have hsum_split :
        ∑ α ∈ Finset.range (min (d + 1) (i + 1)), TauCeti.bettiNumber F Z (2 * (i - α)) =
          TauCeti.bettiNumber F Z (2 * i) +
            ∑ α ∈ Finset.Ico 1 (min (d + 1) (i + 1)), TauCeti.bettiNumber F Z (2 * (i - α)) := by
      have h1 : 1 ≤ min (d + 1) (i + 1) := by omega
      rw [← Finset.sum_range_add_sum_Ico _ h1, Finset.range_one, Finset.sum_singleton, Nat.sub_zero]
    have hK_dim : Module.finrank F K =
        ∑ α ∈ Finset.Ico 1 (min (d + 1) (i + 1)), TauCeti.bettiNumber F Z (2 * (i - α)) := by
      change Module.finrank F (LinearMap.ker fV) = _
      rw [hV_dim, hV'_dim, hsum_split] at hfV_rn
      omega
    refine ⟨hX'_n_fin, ?_⟩
    rw [TauCeti.bettiNumber_def, TauCeti.bettiNumber_def]
    change Module.finrank F ↥((TopCat.toSSet.obj (TopCat.of X')).homology R n) =
      Module.finrank F ↥((TopCat.toSSet.obj (TopCat.of X)).homology R n) + _
    rw [hdim_X', hK_dim, add_comm]
  refine ⟨?_, hX'_odd_betti, fun i ↦ (hX'_even i).2⟩
  intro j
  rcases Nat.even_or_odd j with hj_even | hj_odd
  · obtain ⟨i, rfl⟩ := hj_even.exists_two_nsmul
    rw [two_nsmul, show i + i = 2 * i by omega]
    exact (hX'_even i).1
  · obtain ⟨i, rfl⟩ := hj_odd
    exact hX'_odd_fin i

end BlowupMayerVietoris

end AlgebraicGeometry

end
