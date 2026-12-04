/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Variety.KernelBundle
public import PaperLib.RepresentationTheory.Quiver.BoundQuiver
public import PaperLib.RepresentationTheory.Quiver.RepresentationSpace

import TauCeti.RepresentationTheory.Quiver.FirstArrow
import TauCeti.RepresentationTheory.Quiver.PathAlgebra.PathsInto

/-!
# Radical and Socle Layerings of Bound Quiver Representations

For a field `k`, a finite quiver `Q`, a dimension vector `d : Q → ℕ`, and an ideal
`I : Ideal (pathAlgebra k Q)`, this module develops the Zariski geometry, radical and socle
filtrations, telescoping prefix sums, and dominance-order upper semicontinuity of radical and
socle layerings on `dimensionRepSpace k Q d`.

## Main declarations

* `QuiverLayering.boundRepVariety`, `boundRepVariety_def`, `mem_boundRepVariety_iff`,
  `RepCoord`, `repSpaceCoordEquiv`, `repSpaceZariskiTopology`, `repSpaceZariskiTopology_def`,
  `isClosed_boundRepVariety`.
* `QuiverLayering.radPowSubmodule`, `socPowSubmodule`, `radPowSubmodule_def`,
  `socPowSubmodule_def`, `radPowSubmodule_zero`, `radPowSubmodule_succ`,
  `radPowSubmodule_succ_le`, `radPowSubmodule_anti`, `map_radPowSubmodule_le`,
  `map_evalPath_radPowSubmodule_le`, `socPowSubmodule_zero`, `socPowSubmodule_succ`,
  `socPowSubmodule_le_succ`, `socPowSubmodule_mono`, `mem_socPowSubmodule_iff`,
  `radPowSubmodule_eq_bot_of_arrowIdeal_pow_le`, `socPowSubmodule_eq_top_of_arrowIdeal_pow_le`.
* `QuiverLayering.radLayerDim`, `socLayerDim`, `radLayerDim_def`, `socLayerDim_def`,
  `finrank_radPowSubmodule_le`, `finrank_socPowSubmodule_le`, `finrank_radPowSubmodule_le_d`,
  `sum_radLayerDim_le`, `sum_socLayerDim_le`, `sum_radLayerDim_eq_of_eq_bot`,
  `sum_socLayerDim_eq_of_eq_top`.
* `QuiverLayering.LayerVec`, `LayerVec.instPartialOrder`, `LayerVec.le_iff`,
  `isUpperSemicontinuousPoset_radLayerDim`, `isUpperSemicontinuousPoset_socLayerDim`,
  `isUpperSemicontinuousPoset_radSocPair`.
-/

public section

namespace QuiverLayering

open scoped BigOperators
open TauCeti (RepSpace dimensionRepSpace pathAlgebra pathAlgebraBasis QuiverRep
  arrowIdeal ofPath_mem_arrowIdeal_pow_iff)
open TauCeti.PathAlgebra
open TauCeti.RepSpace (evalPath_nil evalPath_cons evalPath_toPath evalPath_comp mapₗ_toQuiverRep)

universe u v w

/-! ### Bound quiver representation variety and affine Zariski topology -/

private theorem fin_eq_sum_single {k : Type*} [Semiring k] {n : ℕ} (u : Fin n → k) :
    u = ∑ c : Fin n, u c • Pi.single c (1 : k) := by
  ext j; simp [Finset.sum_apply, Pi.single_apply]

section BoundVariety

variable (k : Type u) (Q : Type v) [Field k] [_root_.Quiver.{w} Q]

/-- The bound quiver representation variety $\mathrm{Rep}_k(Q, I, d) \subseteq \mathrm{Rep}_k(Q, d)$
consisting of all coordinate representations `x : dimensionRepSpace k Q d` whose associated
representation `x.toQuiverRep` annihilates `I`. -/
@[expose] def boundRepVariety [Finite Q] (I : Ideal (pathAlgebra k Q)) (d : Q → ℕ) :
    Set (dimensionRepSpace k Q d) :=
  {x | QuiverRep.AnnihilatesIdeal k Q I x.toQuiverRep}

theorem boundRepVariety_def [Finite Q] (I : Ideal (pathAlgebra k Q)) (d : Q → ℕ) :
    boundRepVariety k Q I d = {x | QuiverRep.AnnihilatesIdeal k Q I x.toQuiverRep} := rfl

@[simp, grind =]
theorem mem_boundRepVariety_iff [Finite Q] {I : Ideal (pathAlgebra k Q)} {d : Q → ℕ}
    {x : dimensionRepSpace k Q d} :
    x ∈ boundRepVariety k Q I d ↔ QuiverRep.AnnihilatesIdeal k Q I x.toQuiverRep := Iff.rfl

/-- Coordinate index type for matrix entries of quiver representation spaces. -/
abbrev RepCoord (Q : Type v) [_root_.Quiver.{w} Q] (d : Q → ℕ) : Type (max v w) :=
  Σ a b : Q, (a ⟶ b) × Fin (d b) × Fin (d a)

/-- Linear equivalence identifying `dimensionRepSpace k Q d` with `RepCoord Q d → k`. -/
@[expose] def repSpaceCoordEquiv (d : Q → ℕ) :
    dimensionRepSpace k Q d ≃ₗ[k] (RepCoord Q d → k) where
  toFun x idx := LinearMap.toMatrix' (x idx.1 idx.2.1 idx.2.2.1) idx.2.2.2.1 idx.2.2.2.2
  invFun v a b f := Matrix.toLin' (Matrix.of fun r c ↦ v ⟨a, b, f, r, c⟩)
  left_inv x := TauCeti.RepSpace.ext fun a b f ↦ LinearMap.ext fun u ↦ funext fun r ↦ by
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      LinearMap.toMatrix'_apply]
    conv_rhs => rw [fin_eq_sum_single u, map_sum]
    simp [Finset.sum_apply, mul_comm]
  right_inv v := by ext ⟨a, b, f, r, c⟩; simp
  map_add' x y := by ext ⟨a, b, f, r, c⟩; simp
  map_smul' s x := by ext ⟨a, b, f, r, c⟩; simp

@[simp, grind =]
theorem repSpaceCoordEquiv_apply (d : Q → ℕ) (x : dimensionRepSpace k Q d) (idx : RepCoord Q d) :
    repSpaceCoordEquiv k Q d x idx =
      LinearMap.toMatrix' (x idx.1 idx.2.1 idx.2.2.1) idx.2.2.2.1 idx.2.2.2.2 := rfl

@[simp, grind =]
theorem repSpaceCoordEquiv_symm_apply (d : Q → ℕ) (v : RepCoord Q d → k) (a b : Q) (f : a ⟶ b) :
    (repSpaceCoordEquiv k Q d).symm v a b f =
      Matrix.toLin' (Matrix.of fun r c ↦ v ⟨a, b, f, r, c⟩) := rfl

/-- The affine Zariski topology on `dimensionRepSpace k Q d`, induced along `repSpaceCoordEquiv`.
Intentionally not registered as a global `instance`. -/
@[expose, instance_reducible]
def repSpaceZariskiTopology (d : Q → ℕ) : TopologicalSpace (dimensionRepSpace k Q d) :=
  TopologicalSpace.induced (repSpaceCoordEquiv k Q d)
    (AlgebraicGeometry.affineZariskiTopology k (RepCoord Q d))

theorem repSpaceZariskiTopology_def (d : Q → ℕ) :
    repSpaceZariskiTopology k Q d = TopologicalSpace.induced (repSpaceCoordEquiv k Q d)
      (AlgebraicGeometry.affineZariskiTopology k (RepCoord Q d)) := rfl

private noncomputable def evalPathPolyMatrix (d : Q → ℕ) :
    ∀ {a b : Q}, _root_.Quiver.Path a b →
      Matrix (Fin (d b)) (Fin (d a)) (MvPolynomial (RepCoord Q d) k)
  | _, _, .nil => 1
  | _, _, .cons p f =>
      (Matrix.of fun r c ↦ MvPolynomial.X (R := k) ⟨_, _, f, r, c⟩) * evalPathPolyMatrix d p

private theorem eval_evalPathPolyMatrix (d : Q → ℕ) (x : dimensionRepSpace k Q d)
    {a b : Q} (p : _root_.Quiver.Path a b) (r : Fin (d b)) (c : Fin (d a)) :
    MvPolynomial.eval (repSpaceCoordEquiv k Q d x) (evalPathPolyMatrix k Q d p r c) =
      LinearMap.toMatrix' (x.evalPath p) r c := by
  induction p with
  | nil =>
    simp only [evalPathPolyMatrix, evalPath_nil, LinearMap.toMatrix'_id, Matrix.one_apply]
    split_ifs <;> simp
  | @cons b' c' p f ih =>
    simp only [evalPathPolyMatrix, evalPath_cons, LinearMap.toMatrix'_comp, Matrix.mul_apply,
      Matrix.of_apply, map_sum, map_mul, MvPolynomial.eval_X, repSpaceCoordEquiv_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [ih j]

private noncomputable def pathAlgEntryPoly [DecidableEq Q] (d : Q → ℕ) (q : pathAlgebra k Q)
    (a b : Q) (r : Fin (d b)) (c : Fin (d a)) : MvPolynomial (RepCoord Q d) k :=
  ∑ tp ∈ ((pathAlgebraBasis k Q).repr q).support,
    if h : tp.1 = a ∧ tp.2.1 = b then
      MvPolynomial.C ((pathAlgebraBasis k Q).repr q tp) *
        evalPathPolyMatrix k Q d (h.1 ▸ h.2 ▸ tp.2.2) r c
    else 0

private def vertexEquiv (d : Q → ℕ) (x : dimensionRepSpace k Q d) (a : Q) :
    QuiverRep.vertexSpace k Q x.toQuiverRep a ≃ₗ[k] (Fin (d a) → k) :=
  LinearEquiv.refl k (Fin (d a) → k)

private theorem eval_pathAlgEntryPoly [DecidableEq Q] [Finite Q] (d : Q → ℕ)
    (x : dimensionRepSpace k Q d) (q : pathAlgebra k Q) (a b : Q) (r : Fin (d b)) (c : Fin (d a)) :
    MvPolynomial.eval (repSpaceCoordEquiv k Q d x) (pathAlgEntryPoly k Q d q a b r c) =
      vertexEquiv k Q d x b
        (DirectSum.component k Q (QuiverRep.vertexSpace k Q x.toQuiverRep) b
          (QuiverRep.toEnd k Q x.toQuiverRep q
            (DirectSum.lof k Q (QuiverRep.vertexSpace k Q x.toQuiverRep) a
              ((vertexEquiv k Q d x a).symm (Pi.single c (1 : k)))))) r := by
  have hq : q = ∑ tp ∈ ((pathAlgebraBasis k Q).repr q).support,
      single tp ((pathAlgebraBasis k Q).repr q tp) := by
    conv_lhs => rw [← (pathAlgebraBasis k Q).linearCombination_repr q]
    rw [Finsupp.linearCombination_apply]
    exact Finset.sum_congr rfl fun tp _ ↦ by
      rw [TauCeti.coe_pathAlgebraBasis, single_eq_smul_ofPath]
  rw [pathAlgEntryPoly, map_sum]
  conv_rhs => rw [hq, map_sum, LinearMap.sum_apply, map_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun tp _ ↦ ?_
  obtain ⟨u, v, p⟩ := tp
  simp only [QuiverRep.toEnd_single, LinearMap.smul_apply, QuiverRep.pathEnd_mk_apply,
    map_smul, Pi.smul_apply, smul_eq_mul]
  by_cases h : u = a ∧ v = b
  · obtain ⟨rfl, rfl⟩ := h
    rw [dite_eq_left ⟨rfl, rfl⟩, map_mul, MvPolynomial.eval_C, eval_evalPathPolyMatrix,
      DirectSum.component.lof_self, DirectSum.component.lof_self]
    simp only [mapₗ_toQuiverRep, LinearMap.toMatrix'_apply]; rfl
  · rw [dite_eq_right h, map_zero]
    by_cases huv : u = a
    · subst huv
      have hcomp : DirectSum.component k Q (QuiverRep.vertexSpace k Q x.toQuiverRep) b
          (DirectSum.lof k Q (QuiverRep.vertexSpace k Q x.toQuiverRep) v
            (QuiverRep.mapₗ k Q x.toQuiverRep p
              (DirectSum.component k Q (QuiverRep.vertexSpace k Q x.toQuiverRep) u
                (DirectSum.lof k Q (QuiverRep.vertexSpace k Q x.toQuiverRep) u
                  ((vertexEquiv k Q d x u).symm (Pi.single c (1 : k))))))) = 0 := by
        rw [DirectSum.component.of, dite_eq_right (fun hv ↦ h ⟨rfl, hv⟩)]
      rw [hcomp, map_zero, Pi.zero_apply, mul_zero]
    · have hcomp : DirectSum.component k Q (QuiverRep.vertexSpace k Q x.toQuiverRep) u
          (DirectSum.lof k Q (QuiverRep.vertexSpace k Q x.toQuiverRep) a
            ((vertexEquiv k Q d x a).symm (Pi.single c (1 : k)))) = 0 := by
        rw [DirectSum.component.of, dite_eq_right (Ne.symm huv)]
      rw [hcomp, map_zero, map_zero, map_zero, map_zero, Pi.zero_apply, mul_zero]

/-- **Zariski closedness of the bound quiver representation variety**: for any ideal
`I : Ideal (pathAlgebra k Q)` and dimension vector `d : Q → ℕ`, `boundRepVariety k Q I d` is
closed in `repSpaceZariskiTopology k Q d`. -/
theorem isClosed_boundRepVariety [Finite Q]
    (I : Ideal (pathAlgebra k Q)) (d : Q → ℕ) :
    @IsClosed (dimensionRepSpace k Q d) (repSpaceZariskiTopology k Q d)
      (boundRepVariety k Q I d) := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : TopologicalSpace (RepCoord Q d → k) :=
    AlgebraicGeometry.affineZariskiTopology k (RepCoord Q d)
  let eqns : Set (MvPolynomial (RepCoord Q d) k) :=
    {P | ∃ (q : pathAlgebra k Q) (_ : q ∈ I) (a b : Q) (r : Fin (d b)) (c : Fin (d a)),
      P = pathAlgEntryPoly k Q d q a b r c}
  let Z : Set (RepCoord Q d → k) := MvPolynomial.zeroLocus k (Ideal.span eqns)
  have hpre : boundRepVariety k Q I d = (repSpaceCoordEquiv k Q d) ⁻¹' Z := by
    ext x
    rw [mem_boundRepVariety_iff, QuiverRep.annihilatesIdeal_iff_toEnd, Set.mem_preimage,
      show Z = MvPolynomial.zeroLocus k (Ideal.span eqns) from rfl, MvPolynomial.zeroLocus_span,
      Set.mem_ofPred_eq]
    constructor
    · rintro hx _ ⟨q, hq, a, b, r, c, rfl⟩
      change MvPolynomial.eval (repSpaceCoordEquiv k Q d x) (pathAlgEntryPoly k Q d q a b r c) = 0
      rw [eval_pathAlgEntryPoly, hx q hq]; simp
    · intro hz q hq
      refine LinearMap.ext fun z ↦ DirectSum.ext fun b ↦ ?_
      rw [LinearMap.zero_apply, DirectSum.zero_apply, DirectSum.apply_eq_component k]
      have hz_sum : z = ∑ a : Q,
          DirectSum.lof k Q (QuiverRep.vertexSpace k Q x.toQuiverRep) a
            (DirectSum.component k Q (QuiverRep.vertexSpace k Q x.toQuiverRep) a z) := by
        conv_lhs => rw [← DirectSum.sum_univ_of z]
        exact Finset.sum_congr rfl fun a _ ↦ by
          rw [DirectSum.apply_eq_component k, DirectSum.lof_eq_of]
      rw [hz_sum, map_sum, map_sum]; refine Finset.sum_eq_zero fun a _ ↦ ?_
      let v : Fin (d a) → k := vertexEquiv k Q d x a
        (DirectSum.component k Q (QuiverRep.vertexSpace k Q x.toQuiverRep) a z)
      rw [show DirectSum.component k Q (QuiverRep.vertexSpace k Q x.toQuiverRep) a z =
        (vertexEquiv k Q d x a).symm v from ((vertexEquiv k Q d x a).symm_apply_apply _).symm,
        fin_eq_sum_single v, map_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_eq_zero fun c _ ↦ ?_; rw [map_smul, map_smul, map_smul, map_smul]
      apply (vertexEquiv k Q d x b).injective; rw [map_smul, map_zero]
      ext r; simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have h0 := hz (pathAlgEntryPoly k Q d q a b r c) ⟨q, hq, a, b, r, c, rfl⟩
      change MvPolynomial.eval (repSpaceCoordEquiv k Q d x)
        (pathAlgEntryPoly k Q d q a b r c) = 0 at h0
      rw [eval_pathAlgEntryPoly] at h0; rw [h0, mul_zero]
  rw [hpre]
  exact isClosed_induced_iff.2 ⟨Z, AlgebraicGeometry.isClosed_affineZariski_zeroLocus _, rfl⟩

end BoundVariety

/-! ### Radical and socle filtrations and layerings -/

section RadicalSocleFiltrations

variable {k : Type u} {Q : Type v} [Field k] [_root_.Quiver.{w} Q] {d : Q → ℕ}

/-- The `i`-th radical filtration subspace $(\mathrm{rad}^i x)(a) \subseteq k^{d(a)}$, defined as
the join of the ranges of `x.evalPath p` over all paths `p : b ⟶* a` of length `i`. -/
@[expose] def radPowSubmodule (x : dimensionRepSpace k Q d) (i : ℕ) (a : Q) :
    Submodule k (Fin (d a) → k) :=
  ⨆ (b : Q) (p : _root_.Quiver.Path b a) (_ : p.length = i), LinearMap.range (x.evalPath p)

theorem radPowSubmodule_def (x : dimensionRepSpace k Q d) (i : ℕ) (a : Q) :
    radPowSubmodule x i a =
      ⨆ (b : Q) (p : _root_.Quiver.Path b a) (_ : p.length = i), LinearMap.range (x.evalPath p) :=
  rfl

/-- The `i`-th socle filtration subspace $(\mathrm{soc}^i x)(a) \subseteq k^{d(a)}$, defined as the
intersection of the kernels of `x.evalPath p` over all paths `p : a ⟶* b` of length `i`. -/
@[expose] def socPowSubmodule (x : dimensionRepSpace k Q d) (i : ℕ) (a : Q) :
    Submodule k (Fin (d a) → k) :=
  ⨅ (b : Q) (p : _root_.Quiver.Path a b) (_ : p.length = i), LinearMap.ker (x.evalPath p)

theorem socPowSubmodule_def (x : dimensionRepSpace k Q d) (i : ℕ) (a : Q) :
    socPowSubmodule x i a =
      ⨅ (b : Q) (p : _root_.Quiver.Path a b) (_ : p.length = i), LinearMap.ker (x.evalPath p) :=
  rfl

/-- At step `0`, `radPowSubmodule x 0 a` is the whole vertex space `⊤`. -/
@[simp, grind =]
theorem radPowSubmodule_zero (x : dimensionRepSpace k Q d) (a : Q) :
    radPowSubmodule x 0 a = ⊤ :=
  eq_top_iff.2 <| by
    calc ⊤ = LinearMap.range (x.evalPath (_root_.Quiver.Path.nil : _root_.Quiver.Path a a)) := by
          simp
      _ ≤ radPowSubmodule x 0 a := by
          rw [radPowSubmodule_def]
          exact le_iSup_of_le a (le_iSup_of_le _root_.Quiver.Path.nil (le_iSup_of_le rfl le_rfl))

/-- One-step arrow recursion for the radical filtration:
`radPowSubmodule x (i + 1) a = ⨆ b (f : b ⟶ a), (radPowSubmodule x i b).map (x b a f)`. -/
theorem radPowSubmodule_succ (x : dimensionRepSpace k Q d) (i : ℕ) (a : Q) :
    radPowSubmodule x (i + 1) a =
      ⨆ (b : Q) (f : b ⟶ a), (radPowSubmodule x i b).map (x b a f) := by
  apply le_antisymm
  · rw [radPowSubmodule_def]
    refine iSup_le fun c ↦ iSup_le fun p ↦ iSup_le fun hp ↦ ?_
    cases p with
    | nil => simp at hp
    | @cons b _ q f =>
      rw [evalPath_cons, LinearMap.range_comp]
      refine le_iSup_of_le b (le_iSup_of_le f (Submodule.map_mono ?_))
      rw [radPowSubmodule_def]
      exact le_iSup_of_le c (le_iSup_of_le q (le_iSup_of_le (by simpa using hp) le_rfl))
  · refine iSup_le fun b ↦ iSup_le fun f ↦ ?_
    rw [radPowSubmodule_def, Submodule.map_iSup]; refine iSup_le fun c ↦ ?_
    rw [Submodule.map_iSup]; refine iSup_le fun q ↦ ?_
    rw [Submodule.map_iSup]; refine iSup_le fun hq ↦ ?_
    rw [← LinearMap.range_comp, ← evalPath_cons]
    exact le_iSup_of_le c (le_iSup_of_le (q.cons f) (le_iSup_of_le (by simp [hq]) le_rfl))

/-- One-step inclusion `radPowSubmodule x (i + 1) a ≤ radPowSubmodule x i a`. -/
theorem radPowSubmodule_succ_le (x : dimensionRepSpace k Q d) (i : ℕ) (a : Q) :
    radPowSubmodule x (i + 1) a ≤ radPowSubmodule x i a := by
  induction i generalizing a with
  | zero => simp
  | succ i ih =>
    rw [radPowSubmodule_succ, radPowSubmodule_succ]
    exact iSup_mono fun b ↦ iSup_mono fun f ↦ Submodule.map_mono (ih b)

/-- Antitonicity of `radPowSubmodule` with respect to the step index. -/
theorem radPowSubmodule_anti (x : dimensionRepSpace k Q d) (a : Q) :
    Antitone (fun i ↦ radPowSubmodule x i a) :=
  antitone_nat_of_succ_le fun i ↦ radPowSubmodule_succ_le x i a

/-- Each arrow maps `radPowSubmodule x i a` into `radPowSubmodule x (i + 1) b`. -/
theorem map_radPowSubmodule_le (x : dimensionRepSpace k Q d) (i : ℕ) {a b : Q} (f : a ⟶ b) :
    (radPowSubmodule x i a).map (x a b f) ≤ radPowSubmodule x (i + 1) b := by
  rw [radPowSubmodule_succ]; exact le_iSup_of_le a (le_iSup_of_le f le_rfl)

/-- Every path `p : a ⟶* b` maps `radPowSubmodule x i a` into `radPowSubmodule x (i + p.length) b`.
-/
theorem map_evalPath_radPowSubmodule_le (x : dimensionRepSpace k Q d) (i : ℕ) {a b : Q}
    (p : _root_.Quiver.Path a b) :
    (radPowSubmodule x i a).map (x.evalPath p) ≤ radPowSubmodule x (i + p.length) b := by
  induction p with
  | nil => simp
  | @cons c b q f ih =>
    have hcomp := Submodule.map_comp (x.evalPath q) (x c b f) (radPowSubmodule x i a)
    rw [evalPath_cons, hcomp, _root_.Quiver.Path.length_cons, ← Nat.add_assoc]
    exact (Submodule.map_mono ih).trans (map_radPowSubmodule_le x (i + q.length) f)

/-- At step `0`, `socPowSubmodule x 0 a` is the zero subspace `⊥`. -/
@[simp, grind =]
theorem socPowSubmodule_zero (x : dimensionRepSpace k Q d) (a : Q) :
    socPowSubmodule x 0 a = ⊥ :=
  eq_bot_iff.2 <| by
    rw [socPowSubmodule_def]
    refine iInf_le_of_le a (iInf_le_of_le _root_.Quiver.Path.nil (iInf_le_of_le rfl ?_))
    simp

/-- One-step arrow recursion for the socle filtration:
`socPowSubmodule x (i + 1) a = ⨅ b (f : a ⟶ b), (socPowSubmodule x i b).comap (x a b f)`. -/
theorem socPowSubmodule_succ (x : dimensionRepSpace k Q d) (i : ℕ) (a : Q) :
    socPowSubmodule x (i + 1) a =
      ⨅ (b : Q) (f : a ⟶ b), (socPowSubmodule x i b).comap (x a b f) := by
  apply le_antisymm
  · refine le_iInf fun b ↦ le_iInf fun f ↦ fun v hv ↦ ?_
    simp only [Submodule.mem_comap, socPowSubmodule_def, Submodule.mem_iInf, LinearMap.mem_ker]
      at hv ⊢
    intro c q hq
    have h0 := hv c (f.toPath.comp q) (by
      rw [_root_.Quiver.Path.length_comp, _root_.Quiver.Path.length_toPath, hq, Nat.add_comm])
    rwa [evalPath_comp, evalPath_toPath, LinearMap.comp_apply] at h0
  · rw [socPowSubmodule_def]
    refine le_iInf fun c ↦ le_iInf fun p ↦ le_iInf fun hp ↦ ?_
    cases hsp : TauCeti.pathFirstArrowEquiv a c p with
    | inl h =>
      obtain ⟨rfl⟩ := h
      have hp0 : p = _root_.Quiver.Path.nil := by
        simpa using ((TauCeti.pathFirstArrowEquiv a a).symm_apply_apply p).symm.trans
          (congrArg (TauCeti.pathFirstArrowEquiv a a).symm hsp)
      simp [hp0] at hp
    | inr y =>
      obtain ⟨b, f, q⟩ := y
      have hpq : p = f.toPath.comp q := by
        simpa using congrArg (TauCeti.pathFirstArrowEquiv a c).symm hsp
      have hq : q.length = i := by
        rw [hpq, _root_.Quiver.Path.length_comp, _root_.Quiver.Path.length_toPath] at hp; omega
      rw [hpq, evalPath_comp, evalPath_toPath, LinearMap.ker_comp]
      refine iInf_le_of_le b (iInf_le_of_le f (Submodule.comap_mono ?_))
      rw [socPowSubmodule_def]
      exact iInf_le_of_le c (iInf_le_of_le q (iInf_le_of_le hq le_rfl))

/-- One-step inclusion `socPowSubmodule x i a ≤ socPowSubmodule x (i + 1) a`. -/
theorem socPowSubmodule_le_succ (x : dimensionRepSpace k Q d) (i : ℕ) (a : Q) :
    socPowSubmodule x i a ≤ socPowSubmodule x (i + 1) a := by
  induction i generalizing a with
  | zero => simp
  | succ i ih =>
    rw [socPowSubmodule_succ, socPowSubmodule_succ]
    exact iInf_mono fun b ↦ iInf_mono fun f ↦ Submodule.comap_mono (ih b)

/-- Monotonicity of `socPowSubmodule` with respect to the step index. -/
theorem socPowSubmodule_mono (x : dimensionRepSpace k Q d) (a : Q) :
    Monotone (fun i ↦ socPowSubmodule x i a) :=
  monotone_nat_of_le_succ fun i ↦ socPowSubmodule_le_succ x i a

/-- Membership characterization for `socPowSubmodule`. -/
theorem mem_socPowSubmodule_iff (x : dimensionRepSpace k Q d) (i : ℕ) (a : Q) (v : Fin (d a) → k) :
    v ∈ socPowSubmodule x i a ↔
      ∀ (b : Q) (p : _root_.Quiver.Path a b), p.length = i → x.evalPath p v = 0 := by
  simp [socPowSubmodule_def]

private theorem evalPath_eq_zero_of_arrowIdeal_pow_le [Finite Q]
    {I : Ideal (pathAlgebra k Q)} {m : ℕ} (hI : arrowIdeal k Q ^ m ≤ I)
    {x : dimensionRepSpace k Q d} (hx : x ∈ boundRepVariety k Q I d)
    {a b : Q} (p : _root_.Quiver.Path a b) (hp : p.length = m) :
    x.evalPath p = 0 := by
  classical
  have hann := QuiverRep.annihilatesIdeal_iff_toEnd.1 ((mem_boundRepVariety_iff k Q).1 hx)
  have htoEnd : QuiverRep.toEnd k Q x.toQuiverRep (ofPath ⟨a, b, p⟩) = 0 :=
    hann _ (hI ((ofPath_mem_arrowIdeal_pow_iff (k := k)).2 hp.ge))
  refine LinearMap.ext fun v ↦ (vertexEquiv k Q d x b).injective ?_
  have hcomp := congrArg (fun φ ↦ vertexEquiv k Q d x b
    (DirectSum.component k Q (QuiverRep.vertexSpace k Q x.toQuiverRep) b
      (φ (DirectSum.lof k Q (QuiverRep.vertexSpace k Q x.toQuiverRep) a
        ((vertexEquiv k Q d x a).symm v))))) htoEnd
  rw [QuiverRep.toEnd_ofPath_mk, LinearMap.comp_apply, LinearMap.comp_apply,
    DirectSum.component.lof_self, LinearMap.zero_apply, map_zero, map_zero,
    mapₗ_toQuiverRep] at hcomp
  have hinj := (DirectSum.component.lof_self k a
    ((vertexEquiv k Q d x a).symm v)).trans ((vertexEquiv k Q d x a).apply_symm_apply v)
  change vertexEquiv k Q d x b (x.evalPath p v) = vertexEquiv k Q d x b ((0 : _ →ₗ[k] _) v)
  rw [LinearMap.zero_apply, map_zero]
  exact (congrArg (fun u ↦ vertexEquiv k Q d x b (x.evalPath p u)) hinj.symm).trans hcomp

/-- If `(arrowIdeal k Q) ^ m ≤ I` and `x ∈ boundRepVariety k Q I d`, then every path of length
`m` acts as zero on `x`, so `radPowSubmodule x m a = ⊥` for every vertex `a`. -/
theorem radPowSubmodule_eq_bot_of_arrowIdeal_pow_le [Finite Q]
    {I : Ideal (pathAlgebra k Q)} {m : ℕ} (hI : arrowIdeal k Q ^ m ≤ I)
    {x : dimensionRepSpace k Q d} (hx : x ∈ boundRepVariety k Q I d) (a : Q) :
    radPowSubmodule x m a = ⊥ := by
  rw [radPowSubmodule_def]
  exact eq_bot_iff.2 (iSup_le fun _ ↦ iSup_le fun p ↦ iSup_le fun hp ↦ by
    rw [evalPath_eq_zero_of_arrowIdeal_pow_le hI hx p hp, LinearMap.range_zero])

/-- If `(arrowIdeal k Q) ^ m ≤ I` and `x ∈ boundRepVariety k Q I d`, then
`socPowSubmodule x m a = ⊤` for every vertex `a`. -/
theorem socPowSubmodule_eq_top_of_arrowIdeal_pow_le [Finite Q]
    {I : Ideal (pathAlgebra k Q)} {m : ℕ} (hI : arrowIdeal k Q ^ m ≤ I)
    {x : dimensionRepSpace k Q d} (hx : x ∈ boundRepVariety k Q I d) (a : Q) :
    socPowSubmodule x m a = ⊤ := by
  rw [socPowSubmodule_def]
  exact eq_top_iff.2 (le_iInf fun _ ↦ le_iInf fun p ↦ le_iInf fun hp ↦ by
    rw [evalPath_eq_zero_of_arrowIdeal_pow_le hI hx p hp, LinearMap.ker_zero])

/-- The radical layering dimension vector of `x : dimensionRepSpace k Q d` at length `m`:
`radLayerDim x m i a = finrank (radPowSubmodule x i a) - finrank (radPowSubmodule x (i + 1) a)`. -/
@[expose] noncomputable def radLayerDim (x : dimensionRepSpace k Q d) (m : ℕ) (i : Fin m)
    (a : Q) : ℕ :=
  Module.finrank k (radPowSubmodule x i.1 a) - Module.finrank k (radPowSubmodule x (i.1 + 1) a)

theorem radLayerDim_def (x : dimensionRepSpace k Q d) (m : ℕ) (i : Fin m) (a : Q) :
    radLayerDim x m i a =
      Module.finrank k (radPowSubmodule x i.1 a) -
        Module.finrank k (radPowSubmodule x (i.1 + 1) a) := rfl

/-- The socle layering dimension vector of `x : dimensionRepSpace k Q d` at length `m`:
`socLayerDim x m i a = finrank (socPowSubmodule x (i + 1) a) - finrank (socPowSubmodule x i a)`. -/
@[expose] noncomputable def socLayerDim (x : dimensionRepSpace k Q d) (m : ℕ) (i : Fin m)
    (a : Q) : ℕ :=
  Module.finrank k (socPowSubmodule x (i.1 + 1) a) - Module.finrank k (socPowSubmodule x i.1 a)

theorem socLayerDim_def (x : dimensionRepSpace k Q d) (m : ℕ) (i : Fin m) (a : Q) :
    socLayerDim x m i a =
      Module.finrank k (socPowSubmodule x (i.1 + 1) a) -
        Module.finrank k (socPowSubmodule x i.1 a) := rfl

/-- Dimension inequality `finrank (radPowSubmodule x (i + 1) a) ≤ finrank (radPowSubmodule x i a)`.
-/
theorem finrank_radPowSubmodule_le (x : dimensionRepSpace k Q d) (i : ℕ) (a : Q) :
    Module.finrank k (radPowSubmodule x (i + 1) a) ≤ Module.finrank k (radPowSubmodule x i a) :=
  Submodule.finrank_mono (radPowSubmodule_succ_le x i a)

/-- Dimension inequality `finrank (socPowSubmodule x i a) ≤ finrank (socPowSubmodule x (i + 1) a)`.
-/
theorem finrank_socPowSubmodule_le (x : dimensionRepSpace k Q d) (i : ℕ) (a : Q) :
    Module.finrank k (socPowSubmodule x i a) ≤ Module.finrank k (socPowSubmodule x (i + 1) a) :=
  Submodule.finrank_mono (socPowSubmodule_le_succ x i a)

/-- Ambient vertex dimension upper bound `finrank (radPowSubmodule x i a) ≤ d a`. -/
theorem finrank_radPowSubmodule_le_d (x : dimensionRepSpace k Q d) (i : ℕ) (a : Q) :
    Module.finrank k (radPowSubmodule x i a) ≤ d a := by
  simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le (radPowSubmodule x i a)

private theorem sum_filter_le_zero {m : ℕ} (f : Fin m → ℕ) (h0 : 0 < m) :
    (∑ i ∈ Finset.univ.filter (· ≤ (⟨0, h0⟩ : Fin m)), f i) = f ⟨0, h0⟩ := by
  have hset : Finset.univ.filter (· ≤ (⟨0, h0⟩ : Fin m)) = {⟨0, h0⟩} := by
    ext i; simp [Fin.le_def, Fin.ext_iff]
  rw [hset, Finset.sum_singleton]

private theorem sum_filter_le_succ {m : ℕ} (f : Fin m → ℕ) (n : ℕ) (hn : n + 1 < m) :
    (∑ i ∈ Finset.univ.filter (· ≤ (⟨n + 1, hn⟩ : Fin m)), f i) =
      (∑ i ∈ Finset.univ.filter (· ≤ (⟨n, Nat.lt_of_succ_lt hn⟩ : Fin m)), f i) +
        f ⟨n + 1, hn⟩ := by
  have hdisj : (⟨n + 1, hn⟩ : Fin m) ∉
      Finset.univ.filter (· ≤ (⟨n, Nat.lt_of_succ_lt hn⟩ : Fin m)) := by simp [Fin.le_def]
  have hset : Finset.univ.filter (· ≤ (⟨n + 1, hn⟩ : Fin m)) =
      insert ⟨n + 1, hn⟩ (Finset.univ.filter (· ≤ (⟨n, Nat.lt_of_succ_lt hn⟩ : Fin m))) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def,
      Fin.ext_iff]; omega
  rw [hset, Finset.sum_insert hdisj, add_comm]

/-- Telescoping prefix-sum identity for `radLayerDim`:
`∑ i ≤ j, radLayerDim x m i a = d a - finrank (radPowSubmodule x (j + 1) a)`. -/
theorem sum_radLayerDim_le (x : dimensionRepSpace k Q d) (m : ℕ) (j : Fin m) (a : Q) :
    (∑ i ∈ Finset.univ.filter (· ≤ j), radLayerDim x m i a) =
      d a - Module.finrank k (radPowSubmodule x (j.1 + 1) a) := by
  obtain ⟨n, hn⟩ := j; induction n with
  | zero =>
    rw [sum_filter_le_zero _ hn, radLayerDim_def, radPowSubmodule_zero, finrank_top,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  | succ n ih =>
    rw [sum_filter_le_succ _ n hn, ih (Nat.lt_of_succ_lt hn), radLayerDim_def]; dsimp only
    have h1 := finrank_radPowSubmodule_le x (n + 1) a
    have h2 := finrank_radPowSubmodule_le_d x (n + 1) a; omega

/-- Telescoping prefix-sum identity for `socLayerDim`:
`∑ i ≤ j, socLayerDim x m i a = finrank (socPowSubmodule x (j + 1) a)`. -/
theorem sum_socLayerDim_le (x : dimensionRepSpace k Q d) (m : ℕ) (j : Fin m) (a : Q) :
    (∑ i ∈ Finset.univ.filter (· ≤ j), socLayerDim x m i a) =
      Module.finrank k (socPowSubmodule x (j.1 + 1) a) := by
  obtain ⟨n, hn⟩ := j; induction n with
  | zero =>
    rw [sum_filter_le_zero _ hn, socLayerDim_def, socPowSubmodule_zero, finrank_bot, Nat.sub_zero]
  | succ n ih =>
    rw [sum_filter_le_succ _ n hn, ih (Nat.lt_of_succ_lt hn), socLayerDim_def]
    dsimp only; have h1 := finrank_socPowSubmodule_le x (n + 1) a; omega

/-- Total radical-layer dimension sum equals `d a` whenever `radPowSubmodule x m a = ⊥`. -/
theorem sum_radLayerDim_eq_of_eq_bot (x : dimensionRepSpace k Q d) {m : ℕ} {a : Q}
    (hbot : radPowSubmodule x m a = ⊥) : ∑ i : Fin m, radLayerDim x m i a = d a := by
  cases m with
  | zero =>
    have htop : (⊤ : Submodule k (Fin (d a) → k)) = ⊥ := by simpa [radPowSubmodule_zero] using hbot
    have hfin : d a = 0 := by
      have := congrArg (fun S : Submodule k (Fin (d a) → k) ↦ Module.finrank k S) htop
      simpa [finrank_top, finrank_bot, Module.finrank_fintype_fun_eq_card] using this
    simp [hfin]
  | succ m =>
    have huniv : Finset.univ.filter (· ≤ Fin.last m) = (Finset.univ : Finset (Fin (m + 1))) := by
      ext i; simp [Fin.le_last]
    rw [← huniv, sum_radLayerDim_le, Fin.val_last, hbot, finrank_bot, Nat.sub_zero]

/-- Total socle-layer dimension sum equals `d a` whenever `socPowSubmodule x m a = ⊤`. -/
theorem sum_socLayerDim_eq_of_eq_top (x : dimensionRepSpace k Q d) {m : ℕ} {a : Q}
    (htop : socPowSubmodule x m a = ⊤) : ∑ i : Fin m, socLayerDim x m i a = d a := by
  cases m with
  | zero =>
    have hbot : (⊥ : Submodule k (Fin (d a) → k)) = ⊤ := by simpa [socPowSubmodule_zero] using htop
    have hfin : d a = 0 := by
      have := congrArg (fun S : Submodule k (Fin (d a) → k) ↦ Module.finrank k S) hbot.symm
      simpa [finrank_top, finrank_bot, Module.finrank_fintype_fun_eq_card] using this
    simp [hfin]
  | succ m =>
    have huniv : Finset.univ.filter (· ≤ Fin.last m) = (Finset.univ : Finset (Fin (m + 1))) := by
      ext i; simp [Fin.le_last]
    rw [← huniv, sum_socLayerDim_le, Fin.val_last, htop, finrank_top,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

end RadicalSocleFiltrations

section DominanceAndSemicontinuity

/-- A sequence of `m` dimension vectors on `Q`, equipped with the prefix-sum dominance order. -/
@[ext]
structure LayerVec (m : ℕ) (Q : Type v) where
  /-- The underlying `m`-tuple of dimension vectors `Fin m → Q → ℕ`. -/
  val : Fin m → Q → ℕ

namespace LayerVec

/-- Dominance partial order on `LayerVec m Q` defined by vertexwise prefix sums. -/
instance instPartialOrder (m : ℕ) (Q : Type v) : PartialOrder (LayerVec m Q) where
  le u v := ∀ (j : Fin m) (a : Q),
    (∑ i ∈ Finset.univ.filter (· ≤ j), u.val i a) ≤
      (∑ i ∈ Finset.univ.filter (· ≤ j), v.val i a)
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ huv hvw j a := (huv j a).trans (hvw j a)
  le_antisymm u v huv hvu := by
    ext ⟨n, hn⟩ a
    have hsum (k : ℕ) (hk : k < m) :
        (∑ i ∈ Finset.univ.filter (· ≤ (⟨k, hk⟩ : Fin m)), u.val i a) =
          (∑ i ∈ Finset.univ.filter (· ≤ (⟨k, hk⟩ : Fin m)), v.val i a) :=
      le_antisymm (huv ⟨k, hk⟩ a) (hvu ⟨k, hk⟩ a)
    cases n with
    | zero => simpa [sum_filter_le_zero] using hsum 0 hn
    | succ n =>
      have h1 := hsum (n + 1) hn
      rw [sum_filter_le_succ _ n hn, sum_filter_le_succ _ n hn,
        hsum n (Nat.lt_of_succ_lt hn)] at h1
      exact Nat.add_left_cancel h1

@[simp, grind =]
theorem le_iff {m : ℕ} {Q : Type v} {u v : LayerVec m Q} :
    u ≤ v ↔ ∀ (j : Fin m) (a : Q),
      (∑ i ∈ Finset.univ.filter (· ≤ j), u.val i a) ≤
        (∑ i ∈ Finset.univ.filter (· ≤ j), v.val i a) := Iff.rfl

end LayerVec

section Semicontinuity

variable {k : Type u} {Q : Type v} [Field k] [_root_.Quiver.{w} Q]

private noncomputable def radPolyMatrix (d : Q → ℕ) (n : ℕ) (a : Q) :
    Fin (d a) → (Σ p : PathInto Q n a, Fin (d p.1.1)) →
      MvPolynomial (RepCoord Q d) k :=
  fun r ⟨⟨⟨_, p⟩, _⟩, c⟩ ↦ evalPathPolyMatrix k Q d p r c

private noncomputable def socPolyMatrix (d : Q → ℕ) (n : ℕ) (a : Q) :
    (Σ p : {p : Σ b : Q, _root_.Quiver.Path a b // p.2.length = n}, Fin (d p.1.1)) →
      Fin (d a) → MvPolynomial (RepCoord Q d) k :=
  fun ⟨⟨⟨_, p⟩, _⟩, r⟩ c ↦ evalPathPolyMatrix k Q d p r c

private lemma finite_pathOutOf [Finite Q] [∀ a b : Q, Finite (a ⟶ b)] (n : ℕ) (a : Q) :
    Finite {p : Σ b : Q, _root_.Quiver.Path a b // p.2.length = n} := by
  have _ := (TauCeti.Quiver.finite_setOf_length_le (V := Q) n).to_subtype
  refine Finite.of_injective (fun p : {p : Σ b : Q, _root_.Quiver.Path a b // p.2.length = n} ↦
      (⟨⟨a, p.1.1, p.1.2⟩, p.2.le⟩ : {x : Σ u v : Q, _root_.Quiver.Path u v | x.2.2.length ≤ n}))
    fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h ↦ by cases congrArg Subtype.val h; rfl

private theorem finrank_radPowSubmodule_eq_rank [Finite Q] [∀ a b : Q, Finite (a ⟶ b)]
    (d : Q → ℕ) (n : ℕ) (a : Q) (x : dimensionRepSpace k Q d) :
    let _ : Fintype (Σ p : PathInto Q n a, Fin (d p.1.1)) := Fintype.ofFinite _
    Module.finrank k (radPowSubmodule x n a) =
      (AlgebraicGeometry.evalMatrix (radPolyMatrix (k := k) d n a)
        (repSpaceCoordEquiv k Q d x)).rank := by
  classical
  intro _
  let M := AlgebraicGeometry.evalMatrix (radPolyMatrix (k := k) d n a) (repSpaceCoordEquiv k Q d x)
  have hrange : LinearMap.range M.mulVecLin = radPowSubmodule x n a := by
    apply le_antisymm
    · rintro _ ⟨w, rfl⟩
      have hvec : M.mulVec w = ∑ col, w col • M.col col := by
        ext r; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm, Matrix.col]
      change M.mulVec w ∈ radPowSubmodule x n a; rw [hvec]
      refine Submodule.sum_mem _ fun ⟨⟨⟨b, p⟩, hp⟩, c⟩ _ ↦ Submodule.smul_mem _ _ ?_
      have hcol : M.col ⟨⟨⟨b, p⟩, hp⟩, c⟩ = x.evalPath p (Pi.single c (1 : k)) := by
        ext r; simp only [M, Matrix.col_apply, AlgebraicGeometry.evalMatrix_apply, radPolyMatrix,
          eval_evalPathPolyMatrix, LinearMap.toMatrix'_apply]
      rw [hcol, radPowSubmodule_def]
      exact Submodule.mem_iSup_of_mem b (Submodule.mem_iSup_of_mem p
        (Submodule.mem_iSup_of_mem hp ⟨Pi.single c 1, rfl⟩))
    · rw [radPowSubmodule_def]
      refine iSup_le fun b ↦ iSup_le fun p ↦ iSup_le fun hp ↦ ?_
      rintro _ ⟨v, rfl⟩; rw [fin_eq_sum_single v, map_sum]
      refine Submodule.sum_mem _ fun c _ ↦ ?_
      rw [map_smul]; refine Submodule.smul_mem _ _ ?_
      refine ⟨Pi.single (⟨⟨⟨b, p⟩, hp⟩, c⟩ : Σ p : PathInto Q n a, Fin (d p.1.1)) 1, ?_⟩
      ext r; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, M,
        AlgebraicGeometry.evalMatrix_apply, radPolyMatrix, eval_evalPathPolyMatrix,
        LinearMap.toMatrix'_apply]
  rw [← hrange]; rfl

private theorem ker_socPolyMatrix_eq_socPowSubmodule (d : Q → ℕ) (n : ℕ) (a : Q)
    (x : dimensionRepSpace k Q d) :
    LinearMap.ker (AlgebraicGeometry.evalMatrix (socPolyMatrix (k := k) d n a)
      (repSpaceCoordEquiv k Q d x)).mulVecLin = socPowSubmodule x n a := by
  ext v; rw [LinearMap.mem_ker, mem_socPowSubmodule_iff]
  have hcalc (b : Q) (p : _root_.Quiver.Path a b) (r : Fin (d b)) :
      x.evalPath p v r = ∑ c : Fin (d a), LinearMap.toMatrix' (x.evalPath p) r c * v c := by
    conv_lhs => rw [fin_eq_sum_single v, map_sum]
    simp [Finset.sum_apply, LinearMap.toMatrix'_apply, mul_comm]
  constructor
  · intro hv b p hp; ext r; rw [hcalc b p r]
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, AlgebraicGeometry.evalMatrix_apply,
      socPolyMatrix, eval_evalPathPolyMatrix] using congrFun hv ⟨⟨⟨b, p⟩, hp⟩, r⟩
  · intro hall; ext ⟨⟨⟨b, p⟩, hp⟩, r⟩
    have h0 := congrFun (hall b p hp) r; rw [hcalc b p r] at h0
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, AlgebraicGeometry.evalMatrix_apply,
      socPolyMatrix, eval_evalPathPolyMatrix] using h0

/-- **Poset upper semicontinuity of `radLayerDim`**: the map
`x ↦ ⟨radLayerDim x m⟩ : dimensionRepSpace k Q d → LayerVec m Q` is poset upper semicontinuous
for `repSpaceZariskiTopology k Q d`. -/
theorem isUpperSemicontinuousPoset_radLayerDim [Finite Q] [∀ a b : Q, Finite (a ⟶ b)]
    (d : Q → ℕ) (m : ℕ) :
    @AlgebraicGeometry.IsUpperSemicontinuousPoset (dimensionRepSpace k Q d) (LayerVec m Q)
      (repSpaceZariskiTopology k Q d) _ (fun x ↦ ⟨radLayerDim x m⟩) := by
  let _ : TopologicalSpace (RepCoord Q d → k) :=
    AlgebraicGeometry.affineZariskiTopology k (RepCoord Q d)
  let _ : TopologicalSpace (dimensionRepSpace k Q d) := repSpaceZariskiTopology k Q d
  intro u
  have hpre : (fun x : dimensionRepSpace k Q d ↦ (⟨radLayerDim x m⟩ : LayerVec m Q)) ⁻¹'
      Set.Ici u = ⋂ (j : Fin m) (a : Q), {x : dimensionRepSpace k Q d |
        (∑ i ∈ Finset.univ.filter (· ≤ j), u.val i a) ≤
          d a - Module.finrank k (radPowSubmodule x (j.1 + 1) a)} := by
    ext x; simp only [Set.mem_preimage, Set.mem_Ici, LayerVec.le_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, sum_radLayerDim_le]
  rw [hpre]; refine isClosed_iInter fun j ↦ isClosed_iInter fun a ↦ ?_
  set s := ∑ i ∈ Finset.univ.filter (· ≤ j), u.val i a
  by_cases hs : s ≤ d a
  · let _ : Fintype (Σ p : PathInto Q (j.1 + 1) a, Fin (d p.1.1)) :=
      Fintype.ofFinite _
    have hset : {x : dimensionRepSpace k Q d |
        s ≤ d a - Module.finrank k (radPowSubmodule x (j.1 + 1) a)} =
        (repSpaceCoordEquiv k Q d) ⁻¹' {y : RepCoord Q d → k |
          (AlgebraicGeometry.evalMatrix (radPolyMatrix (k := k) d (j.1 + 1) a) y).rank ≤
            d a - s} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      rw [← finrank_radPowSubmodule_eq_rank d (j.1 + 1) a x]
      have hle := finrank_radPowSubmodule_le_d x (j.1 + 1) a; omega
    rw [hset, repSpaceZariskiTopology_def]
    exact isClosed_induced_iff.2 ⟨_, AlgebraicGeometry.isClosed_affineZariski_rank_le
      (radPolyMatrix (k := k) d (j.1 + 1) a) (d a - s), rfl⟩
  · have hempty : {x : dimensionRepSpace k Q d |
        s ≤ d a - Module.finrank k (radPowSubmodule x (j.1 + 1) a)} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; omega
    rw [hempty]; exact isClosed_empty

/-- **Poset upper semicontinuity of `socLayerDim`**: the map
`x ↦ ⟨socLayerDim x m⟩ : dimensionRepSpace k Q d → LayerVec m Q` is poset upper semicontinuous
for `repSpaceZariskiTopology k Q d`. -/
theorem isUpperSemicontinuousPoset_socLayerDim [Finite Q] [∀ a b : Q, Finite (a ⟶ b)]
    (d : Q → ℕ) (m : ℕ) :
    @AlgebraicGeometry.IsUpperSemicontinuousPoset (dimensionRepSpace k Q d) (LayerVec m Q)
      (repSpaceZariskiTopology k Q d) _ (fun x ↦ ⟨socLayerDim x m⟩) := by
  let _ : TopologicalSpace (RepCoord Q d → k) :=
    AlgebraicGeometry.affineZariskiTopology k (RepCoord Q d)
  let _ : TopologicalSpace (dimensionRepSpace k Q d) := repSpaceZariskiTopology k Q d
  intro u
  have hpre : (fun x : dimensionRepSpace k Q d ↦ (⟨socLayerDim x m⟩ : LayerVec m Q)) ⁻¹'
      Set.Ici u = ⋂ (j : Fin m) (a : Q), {x : dimensionRepSpace k Q d |
        (∑ i ∈ Finset.univ.filter (· ≤ j), u.val i a) ≤
          Module.finrank k (socPowSubmodule x (j.1 + 1) a)} := by
    ext x; simp only [Set.mem_preimage, Set.mem_Ici, LayerVec.le_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, sum_socLayerDim_le]
  rw [hpre]; refine isClosed_iInter fun j ↦ isClosed_iInter fun a ↦ ?_
  let _ : Finite {p : Σ b : Q, _root_.Quiver.Path a b // p.2.length = j.1 + 1} :=
    finite_pathOutOf (Q := Q) (j.1 + 1) a
  set s := ∑ i ∈ Finset.univ.filter (· ≤ j), u.val i a
  have husc := AlgebraicGeometry.isUpperSemicontinuousPoset_finrank_ker
    (socPolyMatrix (k := k) d (j.1 + 1) a)
  have hset : {x : dimensionRepSpace k Q d |
      s ≤ Module.finrank k (socPowSubmodule x (j.1 + 1) a)} =
      (repSpaceCoordEquiv k Q d) ⁻¹' ((fun y : RepCoord Q d → k ↦ Module.finrank k
        (LinearMap.ker (AlgebraicGeometry.evalMatrix
          (socPolyMatrix (k := k) d (j.1 + 1) a) y).mulVecLin)) ⁻¹' Set.Ici s) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici]
    rw [ker_socPolyMatrix_eq_socPowSubmodule]
  rw [hset, repSpaceZariskiTopology_def]; exact isClosed_induced_iff.2 ⟨_, husc s, rfl⟩

/-- **Poset upper semicontinuity of the radical--socle pair**: the map
`x ↦ (⟨radLayerDim x m⟩, ⟨socLayerDim x m⟩)` is poset upper semicontinuous into
`LayerVec m Q × LayerVec m Q` for `repSpaceZariskiTopology k Q d`. -/
theorem isUpperSemicontinuousPoset_radSocPair [Finite Q] [∀ a b : Q, Finite (a ⟶ b)]
    (d : Q → ℕ) (m : ℕ) :
    @AlgebraicGeometry.IsUpperSemicontinuousPoset (dimensionRepSpace k Q d)
      (LayerVec m Q × LayerVec m Q) (repSpaceZariskiTopology k Q d) _
      (fun x ↦ (⟨radLayerDim x m⟩, ⟨socLayerDim x m⟩)) := by
  let _ : TopologicalSpace (dimensionRepSpace k Q d) := repSpaceZariskiTopology k Q d
  exact (isUpperSemicontinuousPoset_radLayerDim (k := k) (Q := Q) d m).prodMk
    (isUpperSemicontinuousPoset_socLayerDim (k := k) (Q := Q) d m)

end Semicontinuity

end DominanceAndSemicontinuity

end QuiverLayering
