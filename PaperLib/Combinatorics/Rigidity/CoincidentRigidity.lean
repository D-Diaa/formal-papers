module

public import PaperLib.Combinatorics.Rigidity.VertexSplittingGeneral
public import PaperLib.Combinatorics.GraphMinor.Contraction

import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Coincident Framework Configurations, Coincident Closures, and $uv$-Admissible Contractions

Develops Euclidean frameworks with two coincident vertices $u, v \in V$, generic $uv$-coincident
configurations, $uv$-coincident $d$-rigidity of graphs, the $uv$-coincident closure
$\mathrm{cl}_d^{uv}(G)$, edge-contraction reduction along $uv$ and along $uv$-admissible
edges, and coincident rigidity gluing.

## Main declarations

* `EuclideanGeometry.IsCoincidentConfig`, `EuclideanGeometry.IsGenericCoincidentConfig`,
  `EuclideanGeometry.exists_isGenericCoincidentConfig`,
  `EuclideanGeometry.linearIndepOn_undirectedRigidityRow_of_isGenericCoincidentConfig`,
  `EuclideanGeometry.finrank_range_asimowRothRigidityMap_le_of_isGenericCoincidentConfig`,
  `EuclideanGeometry.finrank_range_asimowRothRigidityMap_eq_of_isGenericCoincidentConfig`.
* `EuclideanGeometry.IsCoincidentRigid`, `SimpleGraph.IsCoincidentRigidGraph`,
  `SimpleGraph.not_isCoincidentRigidGraph_of_card_le`,
  `SimpleGraph.isCoincidentRigidGraph_iff_forall_isGenericCoincidentConfig`.
* `SimpleGraph.coincidentClosure`, `SimpleGraph.le_coincidentClosure`,
  `SimpleGraph.infinitesimalFlexSubmodule_coincidentClosure_eq`,
  `SimpleGraph.isInfinitesimallyRigid_coincidentClosure_iff`,
  `SimpleGraph.isCoincidentRigidGraph_coincidentClosure_iff`,
  `SimpleGraph.isCoincidentRigidGraph_of_subgraph_coincidentClosure`.
* `SimpleGraph.IsCoincidentRigidGraph.contractEdge`,
  `SimpleGraph.isCoincidentRigidGraph_of_contractEdge_of_ncard_inter`,
  `SimpleGraph.isCoincidentRigidGraph_iff_contractEdge_of_ncard_inter`,
  `SimpleGraph.isCoincidentRigidGraph_of_rigid_subgraphs`.
* `SimpleGraph.IsUVAdmissible`,
  `SimpleGraph.IsUVAdmissible.isCoincidentRigidGraph_of_contractEdge`.
* Nontrivial positive and negative witnesses on `Fin 4`.
-/

open scoped EuclideanGeometry InnerProductSpace Matrix

public section

/-! ### Coincident and generic coincident configurations -/

namespace EuclideanGeometry

section CoincidentConfig

variable {V W : Type*} {d : ℕ}

/-- A configuration `p : V → ℝ^d` is `(u, v)`-coincident if `p u = p v`. -/
def IsCoincidentConfig (u v : V) (p : V → EuclideanSpace ℝ (Fin d)) : Prop := p u = p v

/-- Definitional unfolding of `EuclideanGeometry.IsCoincidentConfig`. -/
theorem isCoincidentConfig_def (u v : V) (p : V → EuclideanSpace ℝ (Fin d)) :
    IsCoincidentConfig u v p = (p u = p v) := by rfl

/-- Unfolding characterization of `EuclideanGeometry.IsCoincidentConfig`. -/
@[simp, grind =]
theorem isCoincidentConfig_iff {u v : V} {p : V → EuclideanSpace ℝ (Fin d)} :
    IsCoincidentConfig u v p ↔ p u = p v := by rfl

/-- Symmetry of `EuclideanGeometry.IsCoincidentConfig`. -/
theorem IsCoincidentConfig.symm {u v : V} {p : V → EuclideanSpace ℝ (Fin d)}
    (h : IsCoincidentConfig u v p) : IsCoincidentConfig v u p := Eq.symm h

/-- Every configuration is `(u, u)`-coincident. -/
theorem isCoincidentConfig_self (u : V) (p : V → EuclideanSpace ℝ (Fin d)) :
    IsCoincidentConfig u u p := by rfl

/-- Commutativity of `EuclideanGeometry.IsCoincidentConfig` in `u` and `v`. -/
theorem isCoincidentConfig_comm (u v : V) (p : V → EuclideanSpace ℝ (Fin d)) :
    IsCoincidentConfig u v p ↔ IsCoincidentConfig v u p := eq_comm

/-- Coincidence is invariant under ambient Euclidean affine isometries. -/
theorem isCoincidentConfig_comp_affineIsometryEquiv (u v : V)
    (Ψ : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (p : V → EuclideanSpace ℝ (Fin d)) :
    IsCoincidentConfig u v (Ψ ∘ p) ↔ IsCoincidentConfig u v p := Ψ.injective.eq_iff

/-- Coincidence transforms covariantly under vertex relabeling along an equivalence. -/
theorem isCoincidentConfig_comp_equiv_iff (e : W ≃ V) (u v : W)
    (p : V → EuclideanSpace ℝ (Fin d)) :
    IsCoincidentConfig u v (p ∘ e) ↔ IsCoincidentConfig (e u) (e v) p := by rfl

/-- A configuration `p : V → ℝ^d` is generic `(u, v)`-coincident if `p u = p v` and the
restriction of `p` to `{x : V // x ≠ v}` is algebraically generic over `ℚ`. -/
def IsGenericCoincidentConfig (u v : V) (p : V → EuclideanSpace ℝ (Fin d)) : Prop :=
  p u = p v ∧ IsGenericConfig (fun w : {x : V // x ≠ v} ↦ p w.1)

/-- Definitional unfolding of `EuclideanGeometry.IsGenericCoincidentConfig`. -/
theorem isGenericCoincidentConfig_def (u v : V) (p : V → EuclideanSpace ℝ (Fin d)) :
    IsGenericCoincidentConfig u v p =
      (p u = p v ∧ IsGenericConfig (fun w : {x : V // x ≠ v} ↦ p w.1)) := by rfl

/-- Unfolding characterization of `EuclideanGeometry.IsGenericCoincidentConfig`. -/
@[simp, grind =]
theorem isGenericCoincidentConfig_iff {u v : V} {p : V → EuclideanSpace ℝ (Fin d)} :
    IsGenericCoincidentConfig u v p ↔
      p u = p v ∧ IsGenericConfig (fun w : {x : V // x ≠ v} ↦ p w.1) := by rfl

/-- Every generic `(u, v)`-coincident configuration is `(u, v)`-coincident. -/
theorem IsGenericCoincidentConfig.isCoincidentConfig {u v : V} {p : V → EuclideanSpace ℝ (Fin d)}
    (hp : IsGenericCoincidentConfig u v p) : IsCoincidentConfig u v p := hp.1

/-- Restriction of a generic `(u, v)`-coincident configuration to `{x : V // x ≠ v}` is generic.
-/
theorem IsGenericCoincidentConfig.isGenericConfig_subtype {u v : V}
    {p : V → EuclideanSpace ℝ (Fin d)} (hp : IsGenericCoincidentConfig u v p) :
    IsGenericConfig (fun w : {x : V // x ≠ v} ↦ p w.1) := hp.2

/-- When `u ≠ v`, `IsGenericCoincidentConfig u v p` is symmetric in `u` and `v`. -/
theorem isGenericCoincidentConfig_comm {u v : V} (huv : u ≠ v)
    {p : V → EuclideanSpace ℝ (Fin d)} :
    IsGenericCoincidentConfig u v p ↔ IsGenericCoincidentConfig v u p := by
  classical
  let e : {x : V // x ≠ u} ≃ {x : V // x ≠ v} :=
    { toFun := fun w ↦ if hw : w.1 = v then ⟨u, huv⟩ else ⟨w.1, hw⟩
      invFun := fun w ↦ if hw : w.1 = u then ⟨v, huv.symm⟩ else ⟨w.1, hw⟩
      left_inv := fun ⟨x, hxu⟩ ↦ Subtype.ext <| by
        by_cases hxv : x = v <;> simp [hxv, hxu]
      right_inv := fun ⟨x, hxv⟩ ↦ Subtype.ext <| by
        by_cases hxu : x = u <;> simp [hxu, hxv] }
  have hcomp : ∀ h : p u = p v,
      (fun w : {x : V // x ≠ v} ↦ p w.1) ∘ e = (fun w : {x : V // x ≠ u} ↦ p w.1) := by
    intro h
    funext ⟨x, hxu⟩
    dsimp only [Function.comp_apply, Equiv.coe_fn_mk, e]
    split_ifs with hx
    · rw [hx, h]
    · rfl
  constructor
  · rintro ⟨hp, hgen⟩
    refine ⟨hp.symm, ?_⟩
    rw [← hcomp hp]
    exact (isGenericConfig_comp_equiv_iff e _).mpr hgen
  · rintro ⟨hp, hgen⟩
    refine ⟨hp.symm, ?_⟩
    have hcomp' :
        (fun w : {x : V // x ≠ v} ↦ p w.1) = (fun w : {x : V // x ≠ u} ↦ p w.1) ∘ e.symm := by
      rw [← hcomp hp.symm, Function.comp_assoc, e.self_comp_symm, Function.comp_id]
    rw [hcomp']
    exact (isGenericConfig_comp_equiv_iff e.symm _).mpr hgen

/-- Every countable vertex type with distinct `u ≠ v` admits a generic `(u, v)`-coincident
configuration in `ℝ^d`. -/
theorem exists_isGenericCoincidentConfig (V : Type*) [Countable V] (d : ℕ) {u v : V}
    (huv : u ≠ v) :
    ∃ p : V → EuclideanSpace ℝ (Fin d), IsGenericCoincidentConfig u v p := by
  classical
  obtain ⟨p₀, hp₀⟩ := exists_isGenericConfig {x : V // x ≠ v} d
  let p : V → EuclideanSpace ℝ (Fin d) := fun x ↦
    if hx : x = v then p₀ ⟨u, huv⟩ else p₀ ⟨x, hx⟩
  refine ⟨p, ?_, ?_⟩
  · simp [p, huv]
  · have hsub : (fun w : {x : V // x ≠ v} ↦ p w.1) = p₀ := by funext w; simp [p, w.2]
    rwa [hsub]

/-- A generic `(u, v)`-coincident configuration on at least `d + 2` vertices (`u ≠ v`) affinely
spans `ℝ^d`. -/
theorem IsGenericCoincidentConfig.affineSpan_eq_top [Fintype V] {u v : V} (huv : u ≠ v)
    (hcard : d + 2 ≤ Fintype.card V) {p : V → EuclideanSpace ℝ (Fin d)}
    (hp : IsGenericCoincidentConfig u v p) : affineSpan ℝ (Set.range p) = ⊤ := by
  classical
  have h1 : Fintype.card {x : V // x = v} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨v, rfl⟩, fun x ↦ Subtype.ext x.2⟩
  have h2 : Fintype.card {x : V // x ≠ v} = Fintype.card V - 1 := by
    have h := Fintype.card_subtype_compl (fun x : V ↦ x = v)
    rwa [h1] at h
  have hsub_card : d + 1 ≤ Fintype.card {x : V // x ≠ v} := by omega
  have htop_sub := hp.isGenericConfig_subtype.affineSpan_eq_top hsub_card
  have hrange : Set.range (fun w : {x : V // x ≠ v} ↦ p w.1) = Set.range p := by
    ext z
    simp only [Set.mem_range, Subtype.exists, ne_eq]
    refine ⟨fun ⟨x, _, hx⟩ ↦ ⟨x, hx⟩, fun ⟨x, hx⟩ ↦ ?_⟩
    by_cases hxv : x = v
    · exact ⟨u, huv, by rw [hp.1, ← hxv, hx]⟩
    · exact ⟨x, hxv, hx⟩
  rwa [← hrange]

end CoincidentConfig

section SymbolicCoincidentRigidity

private noncomputable def symCoincEntry {V V' : Type*} (d : ℕ) (π : V → V') (e : Sym2 V)
    (x : V × Fin d) [DecidableEq V] : MvPolynomial (V' × Fin d) ℚ :=
  Sym2.lift ⟨fun i j ↦
      (if x.1 = i then MvPolynomial.X (π i, x.2) - MvPolynomial.X (π j, x.2) else 0) +
      (if x.1 = j then MvPolynomial.X (π j, x.2) - MvPolynomial.X (π i, x.2) else 0),
    fun _ _ ↦ add_comm _ _⟩ e

private lemma aeval_symCoincEntry {V V' : Type*} [DecidableEq V] {d : ℕ}
    (π : V → V') (g : V' → V) (r : V → EuclideanSpace ℝ (Fin d))
    (hr : ∀ x : V, r x = r (g (π x))) (e : Sym2 V) (x : V × Fin d) :
    MvPolynomial.aeval (fun y : V' × Fin d ↦ r (g y.1) y.2) (symCoincEntry d π e x) =
      undirectedRigidityRow r e (Pi.single x.1 (EuclideanSpace.single x.2 (1 : ℝ))) := by
  induction e using Sym2.inductionOn with | _ i j =>
  rw [symCoincEntry, Sym2.lift_mk, undirectedRigidityRow_mk, PiLp.inner_apply,
    Finset.sum_eq_single x.2]
  · rcases eq_or_ne i x.1 with rfl | hxi <;> rcases eq_or_ne j x.1 with rfl | hxj
    · simp
    · simp [hxj.symm, EuclideanSpace.single, ← hr]
    · simp [hxi.symm, EuclideanSpace.single, ← hr]
    · simp [hxi.symm, hxj.symm]
  · intro k _ hkx
    by_cases hxi : i = x.1 <;> by_cases hxj : j = x.1 <;>
      simp [hxi, hxj, EuclideanSpace.single, hkx]
  · exact fun hx ↦ (hx (Finset.mem_univ x.2)).elim

private lemma evalCoord_coinc_injective {V : Type*} [Finite V] [DecidableEq V] (d : ℕ) :
    Function.Injective (fun (φ : (V → EuclideanSpace ℝ (Fin d)) →ₗ[ℝ] ℝ) (x : V × Fin d) ↦
      φ (Pi.single x.1 (EuclideanSpace.single x.2 (1 : ℝ)))) := by
  let _ : Fintype V := Fintype.ofFinite V
  intro φ₁ φ₂ h
  refine LinearMap.ext fun u ↦ ?_
  have hu : u = ∑ x : V × Fin d, u x.1 x.2 • Pi.single x.1 (EuclideanSpace.single x.2 (1 : ℝ)) := by
    ext i k
    simp [Fintype.sum_prod_type, Finset.sum_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Pi.single_apply, EuclideanSpace.single]
  conv_lhs => rw [hu]
  conv_rhs => rw [hu]
  simp only [map_sum, map_smul]
  exact Finset.sum_congr rfl fun x _ ↦ congrArg (u x.1 x.2 • ·) (congr_fun h x)

private noncomputable def coincEvalCoord {V : Type*} [DecidableEq V] (d : ℕ) :
    ((V → EuclideanSpace ℝ (Fin d)) →ₗ[ℝ] ℝ) →ₗ[ℝ] (V × Fin d → ℝ) where
  toFun φ x := φ (Pi.single x.1 (EuclideanSpace.single x.2 (1 : ℝ)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma coincEvalCoord_ker_eq_bot {V : Type*} [Finite V] [DecidableEq V] (d : ℕ) :
    LinearMap.ker (coincEvalCoord (V := V) d) = ⊥ :=
  LinearMap.ker_eq_bot.mpr (evalCoord_coinc_injective d)

private lemma rank_rigidityMatrix_eq_finrank_range {V : Type*} [Finite V] [DecidableEq V]
    {d : ℕ} (G : SimpleGraph V) (q : V → EuclideanSpace ℝ (Fin d)) :
    let _ : Fintype V := Fintype.ofFinite V
    let M : Matrix G.edgeSet (V × Fin d) ℝ :=
      Matrix.of fun e x ↦
        undirectedRigidityRow q e.1 (Pi.single x.1 (EuclideanSpace.single x.2 (1 : ℝ)))
    M.rank = Module.finrank ℝ (LinearMap.range (asimowRothRigidityMap G q)) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let M : Matrix G.edgeSet (V × Fin d) ℝ :=
    Matrix.of fun e x ↦
      undirectedRigidityRow q e.1 (Pi.single x.1 (EuclideanSpace.single x.2 (1 : ℝ)))
  let coordEquiv : (V → EuclideanSpace ℝ (Fin d)) ≃ₗ[ℝ] (V × Fin d → ℝ) :=
    { toFun := fun f ak ↦ f ak.1 ak.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun g a ↦ WithLp.toLp 2 (fun k ↦ g (a, k))
      left_inv := fun f ↦ funext fun a ↦ by ext k; rfl
      right_inv := fun g ↦ funext fun ak ↦ rfl }
  let row : G.edgeSet → (V → EuclideanSpace ℝ (Fin d)) →ₗ[ℝ] ℝ :=
    fun e ↦ undirectedRigidityRow q e.1
  have hcomp : LinearMap.pi row = M.mulVecLin.comp coordEquiv.toLinearMap := by
    refine LinearMap.ext fun f ↦ funext fun e ↦ ?_
    have hf : f = ∑ ak : V × Fin d,
        f ak.1 ak.2 • Pi.single ak.1 (EuclideanSpace.single ak.2 (1 : ℝ)) := by
      ext a k
      simp [Fintype.sum_prod_type, Finset.sum_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
        Pi.single_apply, EuclideanSpace.single]
    change row e f = ∑ ak : V × Fin d, M e ak * f ak.1 ak.2
    conv_lhs => rw [hf, map_sum]
    simp only [map_smul, smul_eq_mul, M, Matrix.of_apply, mul_comm, row]
  have hrange : LinearMap.range coordEquiv.toLinearMap = ⊤ := by
    rw [LinearEquiv.toLinearMap_eq_ofClass]
    exact coordEquiv.range
  have hM_rank : M.rank = Module.finrank ℝ (LinearMap.range (LinearMap.pi row)) := by
    rw [hcomp, LinearMap.range_comp, hrange, Submodule.map_top]; rfl
  let R₀ := LinearMap.pi row
  have hker : LinearMap.ker (asimowRothRigidityMap G q) = LinearMap.ker R₀ := by
    ext u
    simp only [LinearMap.mem_ker, funext_iff, asimowRothRigidityMap_apply,
      LinearMap.pi_apply, Pi.zero_apply, Subtype.forall, Prod.forall, Sym2.forall,
      SimpleGraph.mem_edgeSet, undirectedRigidityRow_mk, R₀, row]
  exact hM_rank.trans ((asimowRothRigidityMap G q).quotKerEquivRange.symm.trans
    ((Submodule.quotEquivOfEq _ _ hker).trans R₀.quotKerEquivRange)).finrank_eq.symm

/-- Generic `(u, v)`-coincident specialization maximality: if `u ≠ v` and `p` is generic
`(u, v)`-coincident, then any set of undirected rigidity rows linearly independent at an arbitrary
`(u, v)`-coincident configuration `q` remains linearly independent at `p`. -/
theorem linearIndepOn_undirectedRigidityRow_of_isGenericCoincidentConfig {V : Type*} [Finite V]
    {d : ℕ} {u v : V} (huv : u ≠ v) {p q : V → EuclideanSpace ℝ (Fin d)}
    (hp : IsGenericCoincidentConfig u v p) (hq : IsCoincidentConfig u v q) {I : Set (Sym2 V)}
    (hI : LinearIndepOn ℝ (undirectedRigidityRow q) I) :
    LinearIndepOn ℝ (undirectedRigidityRow p) I := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  let V' := {x : V // x ≠ v}
  let π : V → V' := fun x ↦ if hx : x = v then ⟨u, huv⟩ else ⟨x, hx⟩
  have hr_q : ∀ x : V, q x = q (π x).1 := fun x ↦ by
    by_cases hx : x = v
    · subst hx; simp [π, isCoincidentConfig_iff.mp hq]
    · simp [π, hx]
  have hr_p : ∀ x : V, p x = p (π x).1 := fun x ↦ by
    by_cases hx : x = v
    · subst hx; simp [π, hp.1]
    · simp [π, hx]
  have heval_ker := coincEvalCoord_ker_eq_bot (V := V) d
  let A : Matrix I (V × Fin d) (MvPolynomial (V' × Fin d) ℚ) :=
    Matrix.of fun e x ↦ symCoincEntry d π e.1 x
  let φ_q := (MvPolynomial.aeval (R := ℚ) (fun y : V' × Fin d ↦ q y.1.1 y.2)).toRingHom
  let φ_p := (MvPolynomial.aeval (R := ℚ) (fun y : V' × Fin d ↦ p y.1.1 y.2)).toRingHom
  have hrow_q : (A.map φ_q).row = coincEvalCoord d ∘ fun e : I ↦ undirectedRigidityRow q e.1 :=
    funext₂ fun e x ↦ aeval_symCoincEntry π Subtype.val q hr_q e.1 x
  have hrow_p : (A.map φ_p).row = coincEvalCoord d ∘ fun e : I ↦ undirectedRigidityRow p e.1 :=
    funext₂ fun e x ↦ aeval_symCoincEntry π Subtype.val p hr_p e.1 x
  obtain ⟨c, hc⟩ := Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mp
    (hrow_q ▸ (LinearMap.linearIndependent_iff (coincEvalCoord d) heval_ker).mpr hI)
  rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hc
  have hdet_p : ((A.map φ_p).submatrix id c).det ≠ 0 := by
    rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact fun h0 ↦ hc (by rw [algebraicIndependent_iff.mp hp.2 _ h0, map_zero])
  exact (LinearMap.linearIndependent_iff (coincEvalCoord d) heval_ker).mp <|
    hrow_p ▸ Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mpr ⟨c, hdet_p⟩

/-- Invariance of linear independence of undirected rigidity rows across all generic
`(u, v)`-coincident configurations (`u ≠ v`). -/
theorem linearIndepOn_undirectedRigidityRow_iff_of_isGenericCoincidentConfig {V : Type*} [Finite V]
    {d : ℕ} {u v : V} (huv : u ≠ v) {p q : V → EuclideanSpace ℝ (Fin d)}
    (hp : IsGenericCoincidentConfig u v p) (hq : IsGenericCoincidentConfig u v q)
    {I : Set (Sym2 V)} :
    LinearIndepOn ℝ (undirectedRigidityRow p) I ↔
      LinearIndepOn ℝ (undirectedRigidityRow q) I :=
  ⟨fun h ↦ linearIndepOn_undirectedRigidityRow_of_isGenericCoincidentConfig huv hq
      hp.isCoincidentConfig h,
   fun h ↦ linearIndepOn_undirectedRigidityRow_of_isGenericCoincidentConfig huv hp
      hq.isCoincidentConfig h⟩

/-- Every generic `(u, v)`-coincident configuration (`u ≠ v`) maximizes the rigidity rank among all
`(u, v)`-coincident configurations. -/
theorem finrank_range_asimowRothRigidityMap_le_of_isGenericCoincidentConfig {V : Type*} [Finite V]
    {d : ℕ} (G : SimpleGraph V) {u v : V} (huv : u ≠ v) {p q : V → EuclideanSpace ℝ (Fin d)}
    (hp : IsGenericCoincidentConfig u v p) (hq : IsCoincidentConfig u v q) :
    Module.finrank ℝ (LinearMap.range (asimowRothRigidityMap G q)) ≤
      Module.finrank ℝ (LinearMap.range (asimowRothRigidityMap G p)) := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  let M_q : Matrix G.edgeSet (V × Fin d) ℝ :=
    Matrix.of fun e x ↦
      undirectedRigidityRow q e.1 (Pi.single x.1 (EuclideanSpace.single x.2 (1 : ℝ)))
  let M_p : Matrix G.edgeSet (V × Fin d) ℝ :=
    Matrix.of fun e x ↦
      undirectedRigidityRow p e.1 (Pi.single x.1 (EuclideanSpace.single x.2 (1 : ℝ)))
  rw [← rank_rigidityMatrix_eq_finrank_range G q, ← rank_rigidityMatrix_eq_finrank_range G p]
  set r := M_q.rank
  obtain ⟨rows, cols, hdet_q⟩ :=
    Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp (le_rfl : r ≤ M_q.rank)
  have heval_ker := coincEvalCoord_ker_eq_bot (V := V) d
  have hrow_q_sub : LinearIndependent ℝ (fun i : Fin r ↦ (M_q.submatrix rows cols).row i) :=
    Matrix.linearIndependent_rows_of_det_ne_zero hdet_q
  have hrow_q : LinearIndependent ℝ (fun i : Fin r ↦ M_q.row (rows i)) := by
    have hcomp_cols : LinearMap.funLeft ℝ ℝ cols ∘ (fun i : Fin r ↦ M_q.row (rows i)) =
        fun i : Fin r ↦ (M_q.submatrix rows cols).row i := funext₂ fun _ _ ↦ rfl
    exact LinearIndependent.of_comp (LinearMap.funLeft ℝ ℝ cols) (hcomp_cols ▸ hrow_q_sub)
  let e_fn : Fin r → Sym2 V := fun i ↦ (rows i).1
  have he_inj : Function.Injective e_fn := fun i j h ↦ rows.injective (Subtype.ext h)
  have hcomp_q : (fun i : Fin r ↦ M_q.row (rows i)) =
      coincEvalCoord d ∘ (fun i : Fin r ↦ undirectedRigidityRow q (e_fn i)) :=
    funext₂ fun _ _ ↦ rfl
  have hli_q_fn : LinearIndependent ℝ (fun i : Fin r ↦ undirectedRigidityRow q (e_fn i)) :=
    (LinearMap.linearIndependent_iff (coincEvalCoord d) heval_ker).mp (hcomp_q ▸ hrow_q)
  let I : Set (Sym2 V) := Set.range e_fn
  let eI : Fin r ≃ I := Equiv.ofBijective (fun i ↦ ⟨e_fn i, Set.mem_range_self i⟩)
    ⟨fun _ _ h ↦ he_inj (congrArg (fun z : I ↦ z.1) h), fun ⟨_, i, hi⟩ ↦ ⟨i, Subtype.ext hi⟩⟩
  have hli_q_I : LinearIndepOn ℝ (undirectedRigidityRow q) I := by
    change LinearIndependent ℝ (fun x : I ↦ undirectedRigidityRow q x.1)
    have h_eq : (fun x : I ↦ undirectedRigidityRow q x.1) =
        (fun i : Fin r ↦ undirectedRigidityRow q (e_fn i)) ∘ eI.symm := funext fun x ↦ by
      change undirectedRigidityRow q x.1 = undirectedRigidityRow q (eI (eI.symm x)).1
      rw [eI.apply_symm_apply]
    exact h_eq ▸ hli_q_fn.comp eI.symm eI.symm.injective
  have hli_p_I : LinearIndepOn ℝ (undirectedRigidityRow p) I :=
    linearIndepOn_undirectedRigidityRow_of_isGenericCoincidentConfig huv hp hq hli_q_I
  have hli_p_fn : LinearIndependent ℝ (fun i : Fin r ↦ undirectedRigidityRow p (e_fn i)) := by
    have hli_p_sub : LinearIndependent ℝ (fun x : I ↦ undirectedRigidityRow p x.1) := hli_p_I
    exact hli_p_sub.comp eI eI.injective
  have hcomp_p : (fun i : Fin r ↦ M_p.row (rows i)) =
      coincEvalCoord d ∘ (fun i : Fin r ↦ undirectedRigidityRow p (e_fn i)) :=
    funext₂ fun _ _ ↦ rfl
  have hrow_p : LinearIndependent ℝ (fun i : Fin r ↦ (M_p.submatrix rows id).row i) := by
    simpa [Matrix.submatrix_apply] using
      hcomp_p ▸ ((LinearMap.linearIndependent_iff (coincEvalCoord d) heval_ker).mpr hli_p_fn)
  obtain ⟨cols', hdet_p⟩ :=
    Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mp hrow_p
  exact Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨rows, cols', hdet_p⟩

/-- All generic `(u, v)`-coincident configurations (`u ≠ v`) have the exact same rigidity rank for
any finite simple graph `G`. -/
theorem finrank_range_asimowRothRigidityMap_eq_of_isGenericCoincidentConfig {V : Type*} [Finite V]
    {d : ℕ} (G : SimpleGraph V) {u v : V} (huv : u ≠ v) {p q : V → EuclideanSpace ℝ (Fin d)}
    (hp : IsGenericCoincidentConfig u v p) (hq : IsGenericCoincidentConfig u v q) :
    Module.finrank ℝ (LinearMap.range (asimowRothRigidityMap G p)) =
      Module.finrank ℝ (LinearMap.range (asimowRothRigidityMap G q)) :=
  le_antisymm
    (finrank_range_asimowRothRigidityMap_le_of_isGenericCoincidentConfig G huv hq
      hp.isCoincidentConfig)
    (finrank_range_asimowRothRigidityMap_le_of_isGenericCoincidentConfig G huv hp
      hq.isCoincidentConfig)

end SymbolicCoincidentRigidity

section CoincidentRigidFramework

variable {V W : Type*} {d : ℕ}

/-- A framework `(G, p)` is `(u, v)`-coincidentally infinitesimally rigid in `ℝ^d` if
`p u = p v` and `(G, p)` is infinitesimally rigid. -/
def IsCoincidentRigid (G : SimpleGraph V) (u v : V)
    (p : V → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsCoincidentConfig u v p ∧ IsInfinitesimallyRigid G p

/-- Definitional unfolding of `EuclideanGeometry.IsCoincidentRigid`. -/
theorem isCoincidentRigid_def (G : SimpleGraph V) (u v : V)
    (p : V → EuclideanSpace ℝ (Fin d)) :
    IsCoincidentRigid G u v p = (IsCoincidentConfig u v p ∧ IsInfinitesimallyRigid G p) := by
  rfl

/-- Unfolding characterization of `EuclideanGeometry.IsCoincidentRigid`. -/
@[simp, grind =]
theorem isCoincidentRigid_iff {G : SimpleGraph V} {u v : V}
    {p : V → EuclideanSpace ℝ (Fin d)} :
    IsCoincidentRigid G u v p ↔ IsCoincidentConfig u v p ∧ IsInfinitesimallyRigid G p := by
  rfl

/-- Projection to `EuclideanGeometry.IsCoincidentConfig`. -/
theorem IsCoincidentRigid.isCoincidentConfig {G : SimpleGraph V} {u v : V}
    {p : V → EuclideanSpace ℝ (Fin d)} (h : IsCoincidentRigid G u v p) :
    IsCoincidentConfig u v p := h.1

/-- Projection to `EuclideanGeometry.IsInfinitesimallyRigid`. -/
theorem IsCoincidentRigid.isInfinitesimallyRigid {G : SimpleGraph V} {u v : V}
    {p : V → EuclideanSpace ℝ (Fin d)} (h : IsCoincidentRigid G u v p) :
    IsInfinitesimallyRigid G p := h.2

/-- Spanning-subgraph monotonicity of `EuclideanGeometry.IsCoincidentRigid`. -/
theorem IsCoincidentRigid.mono {G H : SimpleGraph V} (hle : G ≤ H) {u v : V}
    {p : V → EuclideanSpace ℝ (Fin d)} (h : IsCoincidentRigid G u v p) :
    IsCoincidentRigid H u v p := ⟨h.1, h.2.mono hle⟩

/-- `(u, v)`-coincident infinitesimal rigidity is invariant under ambient Euclidean affine
isometries. -/
theorem isCoincidentRigid_comp_affineIsometryEquiv_iff (G : SimpleGraph V) (u v : V)
    (Ψ : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (p : V → EuclideanSpace ℝ (Fin d)) :
    IsCoincidentRigid G u v (Ψ ∘ p) ↔ IsCoincidentRigid G u v p :=
  and_congr (isCoincidentConfig_comp_affineIsometryEquiv u v Ψ p)
    (isInfinitesimallyRigid_comp_affineIsometryEquiv_iff G Ψ p)

/-- `(u, v)`-coincident infinitesimal rigidity transfers along graph isomorphisms. -/
theorem isCoincidentRigid_comp_iso_iff {G' : SimpleGraph V} {G : SimpleGraph W}
    (σ : G' ≃g G) (u v : V) (p : W → EuclideanSpace ℝ (Fin d)) :
    IsCoincidentRigid G' u v (p ∘ σ) ↔ IsCoincidentRigid G (σ u) (σ v) p :=
  and_congr Iff.rfl (isInfinitesimallyRigid_comp_iso_iff σ p)

end CoincidentRigidFramework

end EuclideanGeometry

/-! ### Coincident rigidity of graphs, coincident closures, and uv-admissible contractions -/

namespace SimpleGraph

section CoincidentRigidGraph

variable {V W : Type*}

private lemma le_finrank_direction_affineSpan_of_generic_subset {V : Type*} [Finite V] {d : ℕ}
    (hd : 1 ≤ d) {p : V → EuclideanSpace ℝ (Fin d)} {A : Set V}
    (hcard : d ≤ A.ncard) (hpA : EuclideanGeometry.IsGenericConfig (p ∘ Subtype.val : A → _)) :
    A.Nonempty ∧ d - 1 ≤ Module.finrank ℝ (affineSpan ℝ (p '' A)).direction := by
  classical
  have _ : Fintype A := Fintype.ofFinite A
  have hneA : A.Nonempty := (Set.ncard_pos (Set.toFinite A)).mp (by omega)
  have hfinA : d ≤ A.toFinset.card := by rwa [← Set.ncard_eq_toFinset_card']
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hfinA
  let fT : T → A := fun t ↦ ⟨t.1, (Set.mem_toFinset).mp (hTsub t.2)⟩
  have hfT : Function.Injective fT :=
    fun a b h ↦ Subtype.ext (congrArg (fun x : A ↦ x.1) h)
  have haff := ((hpA.comp_injective hfT).inGeneralPosition Finset.univ
    (by simp [hTcard])).comp_embedding
    ⟨fun t : T ↦ (⟨t, Finset.mem_univ t⟩ : ↥(Finset.univ : Finset T)),
     fun _ _ h ↦ congrArg Subtype.val h⟩
  obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  let t₀' : T := ⟨t₀, ht₀⟩
  have hli := (affineIndependent_iff_linearIndependent_vsub ℝ (fun t : T ↦ p t.1) t₀').mp haff
  have hrange : Set.range (fun x : A ↦ p x.1) = p '' A := by ext; simp
  have hdir_eq : (affineSpan ℝ (p '' A)).direction =
      Submodule.span ℝ (Set.range fun x : A ↦ p x.1 - p t₀) := by
    rw [← hrange]
    exact EuclideanGeometry.direction_affineSpan_range_eq_span_sub (fun x : A ↦ p x.1)
      ⟨t₀, (Set.mem_toFinset).mp (hTsub ht₀)⟩
  have hle : Submodule.span ℝ (Set.range fun t : {x : T // x ≠ t₀'} ↦ p t.1.1 - p t₀) ≤
      (affineSpan ℝ (p '' A)).direction := by
    rw [hdir_eq]
    exact Submodule.span_mono fun _ ⟨t, ht⟩ ↦ ⟨⟨t.1.1, (Set.mem_toFinset).mp (hTsub t.1.2)⟩, ht⟩
  have hc1 : Fintype.card {x : T // x = t₀'} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨t₀', rfl⟩, fun x ↦ Subtype.ext x.2⟩
  have hc2 : Fintype.card {x : T // x ≠ t₀'} = Fintype.card T - 1 := by
    have h := Fintype.card_subtype_compl (fun x : T ↦ x = t₀')
    rwa [hc1] at h
  rw [Fintype.card_coe, hTcard] at hc2
  exact ⟨hneA, hc2 ▸ (finrank_span_eq_card hli).symm ▸ Submodule.finrank_mono hle⟩

/-- A graph `G` is `(u, v)`-coincidentally `d`-rigid if there exists a `(u, v)`-coincident
configuration `p : V → ℝ^d` such that `(G, p)` is infinitesimally rigid. -/
def IsCoincidentRigidGraph (G : SimpleGraph V) (d : ℕ) (u v : V) : Prop :=
  ∃ p : V → EuclideanSpace ℝ (Fin d),
    EuclideanGeometry.IsCoincidentConfig u v p ∧ EuclideanGeometry.IsInfinitesimallyRigid G p

/-- Definitional unfolding of `SimpleGraph.IsCoincidentRigidGraph`. -/
theorem isCoincidentRigidGraph_def (G : SimpleGraph V) (d : ℕ) (u v : V) :
    G.IsCoincidentRigidGraph d u v =
      (∃ p : V → EuclideanSpace ℝ (Fin d),
        EuclideanGeometry.IsCoincidentConfig u v p ∧
          EuclideanGeometry.IsInfinitesimallyRigid G p) := by rfl

/-- Unfolding characterization of `SimpleGraph.IsCoincidentRigidGraph`. -/
@[simp, grind =]
theorem isCoincidentRigidGraph_iff {G : SimpleGraph V} {d : ℕ} {u v : V} :
    G.IsCoincidentRigidGraph d u v ↔
      ∃ p : V → EuclideanSpace ℝ (Fin d),
        EuclideanGeometry.IsCoincidentConfig u v p ∧
          EuclideanGeometry.IsInfinitesimallyRigid G p := by rfl

/-- Spanning-subgraph monotonicity of `SimpleGraph.IsCoincidentRigidGraph`. -/
theorem IsCoincidentRigidGraph.mono {G H : SimpleGraph V} (hle : G ≤ H) {d : ℕ} {u v : V}
    (hG : G.IsCoincidentRigidGraph d u v) : H.IsCoincidentRigidGraph d u v :=
  let ⟨p, hco, hrig⟩ := hG; ⟨p, hco, hrig.mono hle⟩

/-- Symmetry of `SimpleGraph.IsCoincidentRigidGraph` in `u` and `v`. -/
theorem isCoincidentRigidGraph_comm {G : SimpleGraph V} {d : ℕ} {u v : V} :
    G.IsCoincidentRigidGraph d u v ↔ G.IsCoincidentRigidGraph d v u := by
  simp only [isCoincidentRigidGraph_iff, EuclideanGeometry.isCoincidentConfig_comm]

/-- Graph isomorphisms preserve `(u, v)`-coincident `d`-rigidity. -/
theorem Iso.isCoincidentRigidGraph_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (σ : G ≃g H) (d : ℕ) (u v : V) :
    G.IsCoincidentRigidGraph d u v ↔ H.IsCoincidentRigidGraph d (σ u) (σ v) := by
  refine ⟨fun ⟨p, hco, hrig⟩ ↦ ⟨p ∘ σ.symm, ?_, ?_⟩, fun ⟨q, hco, hrig⟩ ↦ ⟨q ∘ σ, ?_, ?_⟩⟩
  · simpa [EuclideanGeometry.isCoincidentConfig_iff, Function.comp_apply] using hco
  · exact (EuclideanGeometry.isInfinitesimallyRigid_comp_iso_iff σ.symm p).mpr hrig
  · simpa [EuclideanGeometry.isCoincidentConfig_iff, Function.comp_apply] using hco
  · exact (EuclideanGeometry.isInfinitesimallyRigid_comp_iso_iff σ q).mpr hrig

/-- Every `(u, v)`-coincidentally `d`-rigid graph is generically `d`-rigid. -/
theorem IsCoincidentRigidGraph.isRigidGraph {G : SimpleGraph V} {d : ℕ} {u v : V}
    (hG : G.IsCoincidentRigidGraph d u v) : G.IsRigidGraph d :=
  let ⟨p, _, hrig⟩ := hG; ⟨p, hrig⟩

/-- On at most `d + 1` vertices (`u ≠ v`), no graph can be `(u, v)`-coincidentally
`d`-rigid in `ℝ^d`. -/
theorem not_isCoincidentRigidGraph_of_card_le [Fintype V] {d : ℕ}
    (hV : Fintype.card V ≤ d + 1) {u v : V} (huv : u ≠ v) (G : SimpleGraph V) :
    ¬ G.IsCoincidentRigidGraph d u v := by
  classical
  rintro ⟨q, hco, hrig⟩
  let W := {x : V // x ≠ u ∧ x ≠ v}
  let f : Sum W (Fin 2) → V := Sum.elim Subtype.val ![u, v]
  have hf : Function.Injective f := by
    rintro (w₁ | i₁) (w₂ | i₂) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · fin_cases i₂ <;> [exact (w₁.2.1 h).elim; exact (w₁.2.2 h).elim]
    · fin_cases i₁ <;> [exact (w₂.2.1 h.symm).elim; exact (w₂.2.2 h.symm).elim]
    · fin_cases i₁ <;> fin_cases i₂ <;> first | rfl | exact (huv h).elim | exact (huv h.symm).elim
  have hcard_W : Fintype.card W < d := by
    have hle := Fintype.card_le_of_injective f hf
    rw [Fintype.card_sum, Fintype.card_fin] at hle; omega
  let S := Submodule.span ℝ (Set.range fun w : W ↦ q w.1 - q u)
  have hS_le : Module.finrank ℝ S ≤ Fintype.card W := finrank_range_le_card _
  have horth := S.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at horth
  have hpos : 0 < Module.finrank ℝ Sᗮ := by omega
  have hne : Sᗮ ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hpos; omega
  obtain ⟨n, hn_mem, hn_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let flex : V → EuclideanSpace ℝ (Fin d) := fun x ↦ if x = v then n else 0
  have hco_eq : q u = q v := EuclideanGeometry.isCoincidentConfig_iff.mp hco
  have hflex_ker : flex ∈ LinearMap.ker (EuclideanGeometry.asimowRothRigidityMap G q) := by
    rw [← EuclideanGeometry.infinitesimalFlexSubmodule_def,
      EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff]
    intro a b hab
    by_cases hav : a = v
    · subst hav
      by_cases hbu : b = u
      · subst hbu; rw [hco_eq, sub_self, inner_zero_left]
      · have hbv : b ≠ a := hab.ne.symm
        have hmem : q b - q u ∈ S := Submodule.subset_span ⟨⟨b, hbu, hbv⟩, rfl⟩
        have horth_b : ⟪q b - q u, n⟫_ℝ = 0 := by
          rw [real_inner_comm]; exact (Submodule.mem_orthogonal' S n).mp hn_mem _ hmem
        simp only [flex, ↓reduceIte, ite_eq_right_iff.mpr (fun h ↦ (hbv h).elim), sub_zero]
        rw [← hco_eq, show q u - q b = -(q b - q u) by abel, inner_neg_left, horth_b, neg_zero]
    · by_cases hbv : b = v
      · subst hbv
        by_cases hau : a = u
        · subst hau; rw [hco_eq, sub_self, inner_zero_left]
        · have hmem : q a - q u ∈ S := Submodule.subset_span ⟨⟨a, hau, hav⟩, rfl⟩
          have horth_a : ⟪q a - q u, n⟫_ℝ = 0 := by
            rw [real_inner_comm]; exact (Submodule.mem_orthogonal' S n).mp hn_mem _ hmem
          simp only [flex, ite_eq_right_iff.mpr (fun h ↦ (hav h).elim), ↓reduceIte, zero_sub]
          rw [← hco_eq, inner_neg_right, horth_a, neg_zero]
      · simp [flex, hav, hbv]
  have hflex_triv : flex ∈ EuclideanGeometry.trivialFlexSubmodule q := by
    rwa [← EuclideanGeometry.isInfinitesimallyRigid_iff.mp hrig]
  obtain ⟨g, _, hg_eq⟩ := EuclideanGeometry.mem_trivialFlexSubmodule_iff.mp hflex_triv
  have hfv : g (q v) = flex v := congr_fun hg_eq v
  have hfu : g (q u) = flex u := congr_fun hg_eq u
  rw [← hco_eq, hfu] at hfv
  simp only [flex, ↓reduceIte, ite_eq_right_iff.mpr (fun h ↦ (huv h).elim)] at hfv
  exact hn_ne hfv.symm

/-- Generic characterization of `(u, v)`-coincident `d`-rigidity (`u ≠ v`): on a finite vertex
set, `G` is `(u, v)`-coincidentally `d`-rigid if and only if `(G, p)` is infinitesimally rigid at
every generic `(u, v)`-coincident configuration `p`. -/
theorem isCoincidentRigidGraph_iff_forall_isGenericCoincidentConfig [Finite V] {G : SimpleGraph V}
    {d : ℕ} {u v : V} (huv : u ≠ v) :
    G.IsCoincidentRigidGraph d u v ↔
      ∀ p : V → EuclideanSpace ℝ (Fin d),
        EuclideanGeometry.IsGenericCoincidentConfig u v p →
        EuclideanGeometry.IsInfinitesimallyRigid G p := by
  have _ : Fintype V := Fintype.ofFinite V
  classical
  constructor
  · rintro ⟨q, hco_q, hrig_q⟩ p hp
    by_cases hd0 : d = 0
    · subst hd0
      rw [EuclideanGeometry.isInfinitesimallyRigid_iff]
      refine le_antisymm ?_
        (EuclideanGeometry.trivialFlexSubmodule_le_ker_asimowRothRigidityMap G p)
      intro f _
      have hf0 : f = 0 := funext fun _ ↦ Subsingleton.elim _ _
      rw [hf0]; exact (EuclideanGeometry.trivialFlexSubmodule p).zero_mem
    · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
      by_cases hV : Fintype.card V ≤ d + 1
      · exact (not_isCoincidentRigidGraph_of_card_le hV huv G ⟨q, hco_q, hrig_q⟩).elim
      · have hcard_V : d + 2 ≤ Fintype.card V := by omega
        have hset : ({x : V | x ≠ v} : Set V) = ↑(Finset.univ.erase v) := by
          ext; simp [ne_comm]
        have hsub_ncard : d ≤ ({x : V | x ≠ v} : Set V).ncard := by
          rw [hset, Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ v),
            Finset.card_univ]
          omega
        have hp_sub : EuclideanGeometry.IsGenericConfig
            (p ∘ Subtype.val : ↥({x : V | x ≠ v} : Set V) → _) :=
          hp.isGenericConfig_subtype
        obtain ⟨_, hdir_sub⟩ := le_finrank_direction_affineSpan_of_generic_subset hd1 hsub_ncard
          hp_sub
        have hdir_le : d - 1 ≤ Module.finrank ℝ (affineSpan ℝ (Set.range p)).direction :=
          hdir_sub.trans (Submodule.finrank_mono
            (AffineSubspace.direction_le (affineSpan_mono ℝ (Set.image_subset_range p _))))
        have _ : Nonempty V := ⟨u⟩
        have htriv_p : Module.finrank ℝ (EuclideanGeometry.trivialFlexSubmodule p) =
            (d + 1).choose 2 := by
          have hform := EuclideanGeometry.finrank_trivialFlexSubmodule_add_choose p
          have hch0 : (d - Module.finrank ℝ (affineSpan ℝ (Set.range p)).direction).choose 2 = 0 :=
            Nat.choose_eq_zero_of_lt (by omega)
          omega
        have htriv_q_le : Module.finrank ℝ (EuclideanGeometry.trivialFlexSubmodule q) ≤
            (d + 1).choose 2 := by
          have hform := EuclideanGeometry.finrank_trivialFlexSubmodule_add_choose q
          omega
        have hrn_q := LinearMap.finrank_range_add_finrank_ker
          (EuclideanGeometry.asimowRothRigidityMap G q)
        have hrn_p := LinearMap.finrank_range_add_finrank_ker
          (EuclideanGeometry.asimowRothRigidityMap G p)
        simp only [Module.finrank_pi_fintype, finrank_euclideanSpace_fin, Finset.sum_const,
          Finset.card_univ, smul_eq_mul] at hrn_q hrn_p
        rw [EuclideanGeometry.isInfinitesimallyRigid_iff.mp hrig_q] at hrn_q
        have hle_rng :=
          EuclideanGeometry.finrank_range_asimowRothRigidityMap_le_of_isGenericCoincidentConfig
            G huv hp hco_q
        have htriv_le_ker := Submodule.finrank_mono
          (EuclideanGeometry.trivialFlexSubmodule_le_ker_asimowRothRigidityMap G p)
        rw [EuclideanGeometry.isInfinitesimallyRigid_iff]
        exact (Submodule.eq_of_le_of_finrank_eq
          (EuclideanGeometry.trivialFlexSubmodule_le_ker_asimowRothRigidityMap G p)
          (by omega)).symm
  · intro hall
    obtain ⟨p, hp⟩ := @EuclideanGeometry.exists_isGenericCoincidentConfig V Finite.to_countable
      d u v huv
    exact ⟨p, hp.isCoincidentConfig, hall p hp⟩

end CoincidentRigidGraph

section CoincidentClosure

variable {V : Type*}

/-- The `(u, v)`-coincident closure `cl_d^{uv}(G)` adds all non-loop pairs `s(w, z)` whose
addition preserves the rigidity rank at some generic `(u, v)`-coincident realization `p`. -/
def coincidentClosure (G : SimpleGraph V) (d : ℕ) (u v : V) : SimpleGraph V where
  Adj w z := w ≠ z ∧ (G.Adj w z ∨ ∃ p : V → EuclideanSpace ℝ (Fin d),
    EuclideanGeometry.IsGenericCoincidentConfig u v p ∧
    Module.finrank ℝ (LinearMap.range
      (EuclideanGeometry.asimowRothRigidityMap (G ⊔ SimpleGraph.fromEdgeSet {s(w, z)}) p)) =
      Module.finrank ℝ (LinearMap.range (EuclideanGeometry.asimowRothRigidityMap G p)))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hne, hadj | ⟨p, hp, hrk⟩⟩
    · exact ⟨hne.symm, Or.inl hadj.symm⟩
    · refine ⟨hne.symm, Or.inr ⟨p, hp, ?_⟩⟩
      rw [Sym2.eq_swap]; exact hrk⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

/-- Definitional unfolding of `SimpleGraph.coincidentClosure`. -/
theorem coincidentClosure_def (G : SimpleGraph V) (d : ℕ) (u v : V) :
    (G.coincidentClosure d u v).Adj = fun w z ↦ w ≠ z ∧ (G.Adj w z ∨
      ∃ p : V → EuclideanSpace ℝ (Fin d),
        EuclideanGeometry.IsGenericCoincidentConfig u v p ∧
        Module.finrank ℝ (LinearMap.range
          (EuclideanGeometry.asimowRothRigidityMap (G ⊔ SimpleGraph.fromEdgeSet {s(w, z)}) p)) =
          Module.finrank ℝ (LinearMap.range (EuclideanGeometry.asimowRothRigidityMap G p))) := by
  rfl

/-- Adjacency characterization of `SimpleGraph.coincidentClosure`. -/
@[simp, grind =]
theorem coincidentClosure_adj {G : SimpleGraph V} {d : ℕ} {u v w z : V} :
    (G.coincidentClosure d u v).Adj w z ↔
      w ≠ z ∧ (G.Adj w z ∨ ∃ p : V → EuclideanSpace ℝ (Fin d),
        EuclideanGeometry.IsGenericCoincidentConfig u v p ∧
        Module.finrank ℝ (LinearMap.range
          (EuclideanGeometry.asimowRothRigidityMap (G ⊔ SimpleGraph.fromEdgeSet {s(w, z)}) p)) =
          Module.finrank ℝ (LinearMap.range (EuclideanGeometry.asimowRothRigidityMap G p))) := by
  rfl

/-- Every graph is a spanning subgraph of its `(u, v)`-coincident closure. -/
theorem le_coincidentClosure (G : SimpleGraph V) (d : ℕ) (u v : V) :
    G ≤ G.coincidentClosure d u v := fun _ _ hab ↦ ⟨hab.ne, Or.inl hab⟩

/-- On a countable vertex type with `u ≠ v`, `coincidentClosure` adjacency reduces purely to
the existence of a rank-preserving generic `(u, v)`-coincident realization. -/
theorem coincidentClosure_adj_iff_exists [Countable V] {G : SimpleGraph V} {d : ℕ} {u v w z : V}
    (huv : u ≠ v) :
    (G.coincidentClosure d u v).Adj w z ↔
      w ≠ z ∧ ∃ p : V → EuclideanSpace ℝ (Fin d),
        EuclideanGeometry.IsGenericCoincidentConfig u v p ∧
        Module.finrank ℝ (LinearMap.range
          (EuclideanGeometry.asimowRothRigidityMap (G ⊔ SimpleGraph.fromEdgeSet {s(w, z)}) p)) =
          Module.finrank ℝ (LinearMap.range (EuclideanGeometry.asimowRothRigidityMap G p)) := by
  rw [coincidentClosure_adj]
  refine and_congr_right fun hne ↦ ⟨?_, fun h ↦ Or.inr h⟩
  rintro (hadj | h)
  · obtain ⟨p, hp⟩ := EuclideanGeometry.exists_isGenericCoincidentConfig V d huv
    have hsup : G ⊔ SimpleGraph.fromEdgeSet {s(w, z)} = G := by
      ext a b
      simp only [sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff, ne_eq,
        or_iff_left_iff_imp, and_imp]
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) _
      · exact hadj
      · exact hadj.symm
    exact ⟨p, hp, by rw [hsup]⟩
  · exact h

/-- At any generic `(u, v)`-coincident configuration (`u ≠ v`), `G` and `G.coincidentClosure d u v`
have the exact same space of infinitesimal flexes. -/
theorem infinitesimalFlexSubmodule_coincidentClosure_eq [Finite V] {G : SimpleGraph V} {d : ℕ}
    {u v : V} (huv : u ≠ v) {p : V → EuclideanSpace ℝ (Fin d)}
    (hp : EuclideanGeometry.IsGenericCoincidentConfig u v p) :
    EuclideanGeometry.infinitesimalFlexSubmodule (G.coincidentClosure d u v) p =
      EuclideanGeometry.infinitesimalFlexSubmodule G p := by
  have _ : Fintype V := Fintype.ofFinite V
  have _ : Countable V := Finite.to_countable
  refine le_antisymm ?_ ?_
  · intro f hf
    rw [EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff] at hf ⊢
    intro a b hab
    exact hf a b (G.le_coincidentClosure d u v hab)
  · intro f hf
    rw [EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff]
    intro w z hwz
    let H := G ⊔ SimpleGraph.fromEdgeSet {s(w, z)}
    have hrk_eq : Module.finrank ℝ (LinearMap.range (EuclideanGeometry.asimowRothRigidityMap H p)) =
        Module.finrank ℝ (LinearMap.range (EuclideanGeometry.asimowRothRigidityMap G p)) := by
      rw [coincidentClosure_adj_iff_exists huv] at hwz
      obtain ⟨q, hq, hrk_q⟩ := hwz.2
      rw [EuclideanGeometry.finrank_range_asimowRothRigidityMap_eq_of_isGenericCoincidentConfig
          H huv hp hq]
      dsimp only [H]
      rw [hrk_q,
        EuclideanGeometry.finrank_range_asimowRothRigidityMap_eq_of_isGenericCoincidentConfig
          G huv hq hp]
    have hle_ker : LinearMap.ker (EuclideanGeometry.asimowRothRigidityMap H p) ≤
        LinearMap.ker (EuclideanGeometry.asimowRothRigidityMap G p) := by
      intro g hg
      rw [← EuclideanGeometry.infinitesimalFlexSubmodule_def,
        EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff] at hg ⊢
      intro a b hab
      exact hg a b (Or.inl hab)
    have hrn_H := LinearMap.finrank_range_add_finrank_ker
      (EuclideanGeometry.asimowRothRigidityMap H p)
    have hrn_G := LinearMap.finrank_range_add_finrank_ker
      (EuclideanGeometry.asimowRothRigidityMap G p)
    have hker_eq : LinearMap.ker (EuclideanGeometry.asimowRothRigidityMap H p) =
        LinearMap.ker (EuclideanGeometry.asimowRothRigidityMap G p) :=
      Submodule.eq_of_le_of_finrank_eq hle_ker (by omega)
    have hf_H : f ∈ EuclideanGeometry.infinitesimalFlexSubmodule H p := by
      rw [EuclideanGeometry.infinitesimalFlexSubmodule_def, hker_eq,
        ← EuclideanGeometry.infinitesimalFlexSubmodule_def]
      exact hf
    rw [EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff] at hf_H
    exact hf_H w z (Or.inr ⟨by simp, hwz.1⟩)

/-- At any generic `(u, v)`-coincident configuration (`u ≠ v`), `G.coincidentClosure d u v` is
infinitesimally rigid if and only if `G` is infinitesimally rigid. -/
theorem isInfinitesimallyRigid_coincidentClosure_iff [Finite V] {G : SimpleGraph V} {d : ℕ}
    {u v : V} (huv : u ≠ v) {p : V → EuclideanSpace ℝ (Fin d)}
    (hp : EuclideanGeometry.IsGenericCoincidentConfig u v p) :
    EuclideanGeometry.IsInfinitesimallyRigid (G.coincidentClosure d u v) p ↔
      EuclideanGeometry.IsInfinitesimallyRigid G p := by
  simp only [EuclideanGeometry.isInfinitesimallyRigid_iff,
    ← EuclideanGeometry.infinitesimalFlexSubmodule_def,
    infinitesimalFlexSubmodule_coincidentClosure_eq huv hp]

/-- A finite simple graph `G` is `(u, v)`-coincidentally `d`-rigid (`u ≠ v`) if and only if
its `(u, v)`-coincident closure `G.coincidentClosure d u v` is `(u, v)`-coincidentally
`d`-rigid. -/
theorem isCoincidentRigidGraph_coincidentClosure_iff [Finite V] {G : SimpleGraph V} {d : ℕ}
    {u v : V} (huv : u ≠ v) :
    (G.coincidentClosure d u v).IsCoincidentRigidGraph d u v ↔
      G.IsCoincidentRigidGraph d u v := by
  simp only [isCoincidentRigidGraph_iff_forall_isGenericCoincidentConfig huv]
  refine ⟨fun h p hp ↦ (isInfinitesimallyRigid_coincidentClosure_iff huv hp).mp (h p hp),
    fun h p hp ↦ (isInfinitesimallyRigid_coincidentClosure_iff huv hp).mpr (h p hp)⟩

/-- Any spanning subgraph `H` sandwiched between `G` and `G.coincidentClosure d u v` transfers
`(u, v)`-coincident `d`-rigidity down to `G`. -/
theorem isCoincidentRigidGraph_of_subgraph_coincidentClosure [Finite V] {G H : SimpleGraph V}
    {d : ℕ} {u v : V} (huv : u ≠ v) (hH : H ≤ G.coincidentClosure d u v)
    (hrig : H.IsCoincidentRigidGraph d u v) :
    G.IsCoincidentRigidGraph d u v :=
  (isCoincidentRigidGraph_coincidentClosure_iff huv).mp (hrig.mono hH)

end CoincidentClosure

section ContractionAndAdmissible

variable {V : Type*}

/-- Contraction invariance (forward direction): if `G` is `(u, v)`-coincidentally `d`-rigid,
then the edge contraction `G.contractEdge s(u, v)` is generically `d`-rigid. -/
theorem IsCoincidentRigidGraph.contractEdge {G : SimpleGraph V} {d : ℕ} {u v : V}
    (hG : G.IsCoincidentRigidGraph d u v) :
    (G.contractEdge s(u, v)).IsRigidGraph d := by
  obtain ⟨p, hco, hrig⟩ := hG
  have hwd : ∀ a b : V, (edgeSetoid s(u, v)).r a b → p a = p b := by
    rintro a b (rfl | hab)
    · rfl
    · rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hco
      · exact hco.symm
  let q : Quotient (edgeSetoid s(u, v)) → EuclideanSpace ℝ (Fin d) := Quotient.lift p hwd
  refine ⟨q, ?_⟩
  rw [EuclideanGeometry.isInfinitesimallyRigid_iff]
  refine le_antisymm ?_
    (EuclideanGeometry.trivialFlexSubmodule_le_ker_asimowRothRigidityMap _ q)
  intro f' hf'
  rw [← EuclideanGeometry.infinitesimalFlexSubmodule_def,
    EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff] at hf'
  let f : V → EuclideanSpace ℝ (Fin d) := f' ∘ contractProj s(u, v)
  have hf_ker : f ∈ LinearMap.ker (EuclideanGeometry.asimowRothRigidityMap G p) := by
    rw [← EuclideanGeometry.infinitesimalFlexSubmodule_def,
      EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff]
    intro a b hab
    by_cases heq : contractProj s(u, v) a = contractProj s(u, v) b
    · simp [f, heq]
    · exact hf' (contractProj s(u, v) a) (contractProj s(u, v) b) ⟨heq, a, b, hab, rfl, rfl⟩
  have hf_triv : f ∈ EuclideanGeometry.trivialFlexSubmodule p := by
    rwa [← EuclideanGeometry.isInfinitesimallyRigid_iff.mp hrig]
  obtain ⟨v₀, hv₀, hv₀_eq⟩ := EuclideanGeometry.mem_trivialFlexSubmodule_iff.mp hf_triv
  refine EuclideanGeometry.mem_trivialFlexSubmodule_iff.mpr ⟨v₀, hv₀, funext fun c ↦ ?_⟩
  obtain ⟨a, rfl⟩ := Quotient.mk_surjective c
  exact congr_fun hv₀_eq a

/-- If `u ≠ v` share at least `d` common neighbors in `G` and `G.contractEdge s(u, v)` is
generically `d`-rigid, then `G` is `(u, v)`-coincidentally `d`-rigid. -/
theorem isCoincidentRigidGraph_of_contractEdge_of_ncard_inter [Finite V] {G : SimpleGraph V}
    {d : ℕ} {u v : V} (huv : u ≠ v) (hinter : d ≤ (G.neighborSet u ∩ G.neighborSet v).ncard)
    (hc : (G.contractEdge s(u, v)).IsRigidGraph d) :
    G.IsCoincidentRigidGraph d u v := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have _ : Fintype (Quotient (edgeSetoid s(u, v))) := Fintype.ofFinite _
  obtain ⟨q, hq_gen⟩ := EuclideanGeometry.exists_isGenericConfig (Quotient (edgeSetoid s(u, v))) d
  have hrig_q : EuclideanGeometry.IsInfinitesimallyRigid (G.contractEdge s(u, v)) q :=
    isRigidGraph_iff_forall_isGenericConfig.mp hc q hq_gen
  let p : V → EuclideanSpace ℝ (Fin d) := q ∘ contractProj s(u, v)
  have hp_co : EuclideanGeometry.IsCoincidentConfig u v p := by
    have heq : contractProj s(u, v) u = contractProj s(u, v) v :=
      contractProj_eq_iff.mpr (Or.inr rfl)
    simp [p, heq]
  have hp_rig : EuclideanGeometry.IsInfinitesimallyRigid G p := by
    rw [EuclideanGeometry.isInfinitesimallyRigid_iff]
    refine le_antisymm ?_
      (EuclideanGeometry.trivialFlexSubmodule_le_ker_asimowRothRigidityMap G p)
    intro f hf
    rw [← EuclideanGeometry.infinitesimalFlexSubmodule_def,
      EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff] at hf
    have hf_uv : f u = f v := by
      by_cases hd0 : d = 0
      · subst hd0; exact Subsingleton.elim _ _
      · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
        have _ : Fintype ↥(G.neighborSet u ∩ G.neighborSet v) := Fintype.ofFinite _
        have hfin : d ≤ (G.neighborSet u ∩ G.neighborSet v).toFinset.card := by
          rwa [← Set.ncard_eq_toFinset_card']
        obtain ⟨X, hXsub, hXcard⟩ := Finset.exists_subset_card_eq hfin
        have hXset : (X : Set V) ⊆ G.neighborSet u ∩ G.neighborSet v := fun x hx ↦
          (Set.mem_toFinset).mp (hXsub hx)
        have huX : u ∉ X := fun hu ↦ G.loopless.irrefl u (hXset (Finset.mem_coe.mpr hu)).1
        have hvX : v ∉ X := fun hv ↦ G.loopless.irrefl v (hXset (Finset.mem_coe.mpr hv)).2
        let g : ↥(insert u X : Finset V) → Quotient (edgeSetoid s(u, v)) :=
          fun w ↦ contractProj s(u, v) w.1
        have hg_inj : Function.Injective g := by
          intro a b hab
          rw [contractProj_eq_iff] at hab
          rcases hab with heq | hab
          · exact Subtype.ext heq
          · rcases Sym2.eq_iff.mp hab with ⟨hau, hbv⟩ | ⟨hav, hbu⟩
            · exact (hvX ((Finset.mem_insert.mp (hbv ▸ b.2)).resolve_left huv.symm)).elim
            · exact (hvX ((Finset.mem_insert.mp (hav ▸ a.2)).resolve_left huv.symm)).elim
        have hq_sub : EuclideanGeometry.IsGenericConfig (p ∘ (Subtype.val : ↥(insert u X) → V)) :=
          hq_gen.comp_injective hg_inj
        have haff := (hq_sub.inGeneralPosition Finset.univ (by
          rw [Finset.card_univ, Fintype.card_coe, Finset.card_insert_of_notMem huX,
            hXcard])).comp_embedding
          ⟨fun w : (insert u X : Finset V) ↦
            (⟨w, Finset.mem_univ w⟩ : ↥(Finset.univ : Finset ↥(insert u X : Finset V))),
           fun _ _ h ↦ congrArg Subtype.val h⟩
        let u₀ : ↥(insert u X : Finset V) := ⟨u, Finset.mem_insert_self u X⟩
        have hli := (affineIndependent_iff_linearIndependent_vsub ℝ
          (fun w : ↥(insert u X : Finset V) ↦ p w.1) u₀).mp haff
        simp only [vsub_eq_sub] at hli
        let S := Submodule.span ℝ (Set.range fun w : {x : ↥(insert u X) // x ≠ u₀} ↦
          p w.1.1 - p u)
        have hS_dim : Module.finrank ℝ S = d := by
          have hc1 : Fintype.card {x : ↥(insert u X) // x = u₀} = 1 :=
            Fintype.card_eq_one_iff.mpr ⟨⟨u₀, rfl⟩, fun x ↦ Subtype.ext x.2⟩
          have hc2 : Fintype.card {x : ↥(insert u X) // x ≠ u₀} =
              Fintype.card ↥(insert u X : Finset V) - 1 := by
            have h := Fintype.card_subtype_compl (fun x : ↥(insert u X) ↦ x = u₀)
            rwa [hc1] at h
          rw [Fintype.card_coe, Finset.card_insert_of_notMem huX, hXcard] at hc2
          rw [finrank_span_eq_card hli, hc2]; omega
        have hS_top : S = ⊤ := Submodule.eq_top_of_finrank_eq (by
          rw [hS_dim, finrank_euclideanSpace_fin])
        have horth : ∀ y : EuclideanSpace ℝ (Fin d), ⟪y, f u - f v⟫_ℝ = 0 := fun y ↦ by
          have hy : y ∈ S := hS_top.symm ▸ Submodule.mem_top
          refine Submodule.span_induction (fun _ ⟨w, hw_eq⟩ ↦ ?_) (inner_zero_left _)
            (fun _ _ _ _ ih₁ ih₂ ↦ by rw [inner_add_left, ih₁, ih₂, add_zero])
            (fun r _ _ ih ↦ by rw [real_inner_smul_left, ih, mul_zero]) hy
          rw [← hw_eq]
          have hw_mem : w.1.1 ∈ X := (Finset.mem_insert.mp w.1.2).resolve_left fun heq ↦
            w.2 (Subtype.ext heq)
          have h1 := hf u w.1.1 (hXset (Finset.mem_coe.mpr hw_mem)).1
          have h2 := hf v w.1.1 (hXset (Finset.mem_coe.mpr hw_mem)).2
          have hpu_v : p u = p v := hp_co
          rw [← hpu_v] at h2
          dsimp only
          rw [show p w.1.1 - p u = -(p u - p w.1.1) by abel,
            show f u - f v = (f u - f w.1.1) - (f v - f w.1.1) by abel,
            inner_neg_left, inner_sub_right, h1, h2, sub_self, neg_zero]
        exact sub_eq_zero.mp (inner_self_eq_zero.mp (horth (f u - f v)))
    have hf_wd : ∀ a b : V, (edgeSetoid s(u, v)).r a b → f a = f b := by
      rintro a b (rfl | hab)
      · rfl
      · rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hf_uv
        · exact hf_uv.symm
    let f' : Quotient (edgeSetoid s(u, v)) → EuclideanSpace ℝ (Fin d) := Quotient.lift f hf_wd
    have hf'_ker : f' ∈ LinearMap.ker (EuclideanGeometry.asimowRothRigidityMap
        (G.contractEdge s(u, v)) q) := by
      rw [← EuclideanGeometry.infinitesimalFlexSubmodule_def,
        EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff]
      rintro c₁ c₂ ⟨_, a, b, hab, rfl, rfl⟩
      exact hf a b hab
    have hf'_triv : f' ∈ EuclideanGeometry.trivialFlexSubmodule q := by
      rwa [← EuclideanGeometry.isInfinitesimallyRigid_iff.mp hrig_q]
    obtain ⟨v₀, hv₀, hv₀_eq⟩ := EuclideanGeometry.mem_trivialFlexSubmodule_iff.mp hf'_triv
    refine EuclideanGeometry.mem_trivialFlexSubmodule_iff.mpr ⟨v₀, hv₀, funext fun x ↦ ?_⟩
    exact congr_fun hv₀_eq (contractProj s(u, v) x)
  exact ⟨p, hp_co, hp_rig⟩

/-- Exact edge-contraction characterization of `(u, v)`-coincident `d`-rigidity when `u ≠ v` share
at least `d` common neighbors. -/
theorem isCoincidentRigidGraph_iff_contractEdge_of_ncard_inter [Finite V] {G : SimpleGraph V}
    {d : ℕ} {u v : V} (huv : u ≠ v) (hinter : d ≤ (G.neighborSet u ∩ G.neighborSet v).ncard) :
    G.IsCoincidentRigidGraph d u v ↔ (G.contractEdge s(u, v)).IsRigidGraph d :=
  ⟨fun h ↦ h.contractEdge, fun hc ↦ isCoincidentRigidGraph_of_contractEdge_of_ncard_inter huv
    hinter hc⟩

/-- Gluing theorem for `(u, v)`-coincident rigidity: if `G₁` on `S₁` (`u, v ∈ S₁`) is
`(u, v)`-coincidentally `d`-rigid, `G₂` on `S₂` (not containing both `u` and `v`) is generically
`d`-rigid, and `|S₁ ∩ S₂| ≥ d`, then `G₁ ⊔ G₂` is `(u, v)`-coincidentally `d`-rigid. -/
theorem isCoincidentRigidGraph_of_rigid_subgraphs [Finite V] {d : ℕ} (hd : 1 ≤ d)
    {S₁ S₂ : Set V} (hunion : S₁ ∪ S₂ = Set.univ) {G₁ G₂ : SimpleGraph V}
    (hsupp₁ : ∀ a b, G₁.Adj a b → a ∈ S₁ ∧ b ∈ S₁)
    (hsupp₂ : ∀ a b, G₂.Adj a b → a ∈ S₂ ∧ b ∈ S₂)
    {u v : V} (huv : u ≠ v) (hu₁ : u ∈ S₁) (hv₁ : v ∈ S₁) (hnot₂ : ¬ (u ∈ S₂ ∧ v ∈ S₂))
    (hrig₁ : (G₁.induce S₁).IsCoincidentRigidGraph d ⟨u, hu₁⟩ ⟨v, hv₁⟩)
    (hrig₂ : (G₂.induce S₂).IsRigidGraph d)
    (hcard₁ : d + 1 ≤ S₁.ncard) (hcard₂ : d ≤ S₂.ncard) (hinter : d ≤ (S₁ ∩ S₂).ncard) :
    (G₁ ⊔ G₂).IsCoincidentRigidGraph d u v := by
  classical
  have haux : ∀ {u' v' : V} (huv' : u' ≠ v') (hu₁' : u' ∈ S₁) (hv₁' : v' ∈ S₁)
      (hv₂' : v' ∉ S₂)
      (hrig₁' : (G₁.induce S₁).IsCoincidentRigidGraph d ⟨u', hu₁'⟩ ⟨v', hv₁'⟩),
      (G₁ ⊔ G₂).IsCoincidentRigidGraph d u' v' := by
    intro u' v' huv' hu₁' hv₁' hv₂' hrig₁'
    obtain ⟨p, hp⟩ := @EuclideanGeometry.exists_isGenericCoincidentConfig V Finite.to_countable
      d u' v' huv'
    have hne_sub : ∀ x : S₂, x.1 ≠ v' := fun x hx ↦ hv₂' (hx ▸ x.2)
    have hp₁ : EuclideanGeometry.IsGenericCoincidentConfig ⟨u', hu₁'⟩ ⟨v', hv₁'⟩
        (p ∘ Subtype.val : S₁ → _) := by
      refine ⟨hp.1, ?_⟩
      let f₁ : {x : S₁ // x ≠ ⟨v', hv₁'⟩} → {x : V // x ≠ v'} :=
        fun x ↦ ⟨x.1.1, fun h ↦ x.2 (Subtype.ext h)⟩
      exact hp.isGenericConfig_subtype.comp_injective (f := f₁) fun a b h ↦
        Subtype.ext (Subtype.ext (congrArg (fun z : {x : V // x ≠ v'} ↦ z.1) h))
    have hp₂ : EuclideanGeometry.IsGenericConfig (p ∘ Subtype.val : S₂ → _) :=
      hp.isGenericConfig_subtype.comp_injective
        (f := fun x : S₂ ↦ (⟨x.1, hne_sub x⟩ : {x : V // x ≠ v'}))
        fun a b h ↦ Subtype.ext (congrArg (fun z : {x : V // x ≠ v'} ↦ z.1) h)
    have hinf₁ := (isCoincidentRigidGraph_iff_forall_isGenericCoincidentConfig
      (fun h ↦ huv' (congrArg Subtype.val h))).mp hrig₁' (p ∘ Subtype.val) hp₁
    have hinf₂ := isRigidGraph_iff_forall_isGenericConfig.mp hrig₂ (p ∘ Subtype.val) hp₂
    have hdim₁ : S₁.Nonempty ∧ d - 1 ≤ Module.finrank ℝ (affineSpan ℝ (p '' S₁)).direction := by
      have hS₁_diff : d ≤ (S₁ \ {v'}).ncard := by
        have hnc := Set.ncard_sdiff_add_ncard_of_subset
          (Set.singleton_subset_iff.mpr hv₁') (Set.toFinite S₁)
        rw [Set.ncard_singleton] at hnc; omega
      have hp_diff : EuclideanGeometry.IsGenericConfig (p ∘ Subtype.val : ↥(S₁ \ {v'}) → _) :=
        hp.isGenericConfig_subtype.comp_injective
          (f := fun x : ↥(S₁ \ {v'}) ↦ (⟨x.1, x.2.2⟩ : {x : V // x ≠ v'}))
          fun a b h ↦ Subtype.ext (congrArg (fun z : {x : V // x ≠ v'} ↦ z.1) h)
      obtain ⟨⟨x₀, hx₀⟩, hdim_diff⟩ :=
        le_finrank_direction_affineSpan_of_generic_subset hd hS₁_diff hp_diff
      exact ⟨⟨x₀, hx₀.1⟩, hdim_diff.trans (Submodule.finrank_mono
        (AffineSubspace.direction_le (affineSpan_mono ℝ (Set.image_mono Set.sdiff_subset))))⟩
    obtain ⟨hne₂, hdim₂⟩ := le_finrank_direction_affineSpan_of_generic_subset hd hcard₂ hp₂
    have hp_inter : EuclideanGeometry.IsGenericConfig (p ∘ Subtype.val : ↥(S₁ ∩ S₂) → _) :=
      hp.isGenericConfig_subtype.comp_injective
        (f := fun x : ↥(S₁ ∩ S₂) ↦ (⟨x.1, fun h ↦ hv₂' (h ▸ x.2.2)⟩ : {x : V // x ≠ v'}))
        fun a b h ↦ Subtype.ext (congrArg (fun z : {x : V // x ≠ v'} ↦ z.1) h)
    obtain ⟨hne_inter, hdim_inter⟩ :=
      le_finrank_direction_affineSpan_of_generic_subset hd hinter hp_inter
    exact ⟨p, hp.isCoincidentConfig, (EuclideanGeometry.isInfinitesimallyRigid_sup_iff hd hunion
      hsupp₁ hsupp₂ p hinf₁ hinf₂ hdim₁.2 hdim₂ hdim₁.1 hne₂).mpr ⟨hne_inter, hdim_inter⟩⟩
  by_cases hv₂ : v ∈ S₂
  · have hu₂ : u ∉ S₂ := fun hu₂ ↦ hnot₂ ⟨hu₂, hv₂⟩
    exact isCoincidentRigidGraph_comm.mp
      (haux huv.symm hv₁ hu₁ hu₂ (isCoincidentRigidGraph_comm.mp hrig₁))
  · exact haux huv hu₁ hv₁ hv₂ hrig₁

/-- An edge `s(x, y)` of `G` is `uv`-admissible in dimension `d` if `1 ≤ d`, `G.Adj x y`, and `x`
and `y` have `d - 1` common neighbors forming a `Finset` `N` such that `{u, v} ⊈ N ∪ {x, y}`. -/
def IsUVAdmissible (G : SimpleGraph V) (d : ℕ) (u v x y : V) : Prop :=
  1 ≤ d ∧ G.Adj x y ∧ ∃ N : Finset V,
    N.card = d - 1 ∧ (N : Set V) ⊆ G.neighborSet x ∩ G.neighborSet y ∧
    ¬ ({u, v} : Set V) ⊆ (N : Set V) ∪ {x, y}

/-- Definitional unfolding of `SimpleGraph.IsUVAdmissible`. -/
theorem isUVAdmissible_def (G : SimpleGraph V) (d : ℕ) (u v x y : V) :
    G.IsUVAdmissible d u v x y =
      (1 ≤ d ∧ G.Adj x y ∧ ∃ N : Finset V,
        N.card = d - 1 ∧ (N : Set V) ⊆ G.neighborSet x ∩ G.neighborSet y ∧
        ¬ ({u, v} : Set V) ⊆ (N : Set V) ∪ {x, y}) := by rfl

/-- Unfolding characterization of `SimpleGraph.IsUVAdmissible`. -/
@[simp, grind =]
theorem isUVAdmissible_iff {G : SimpleGraph V} {d : ℕ} {u v x y : V} :
    G.IsUVAdmissible d u v x y ↔
      1 ≤ d ∧ G.Adj x y ∧ ∃ N : Finset V,
        N.card = d - 1 ∧ (N : Set V) ⊆ G.neighborSet x ∩ G.neighborSet y ∧
        ¬ ({u, v} : Set V) ⊆ (N : Set V) ∪ {x, y} := by rfl

/-- Symmetry of `SimpleGraph.IsUVAdmissible` in the edge endpoints `x` and `y`. -/
theorem IsUVAdmissible.symm {G : SimpleGraph V} {d : ℕ} {u v x y : V}
    (h : G.IsUVAdmissible d u v x y) : G.IsUVAdmissible d u v y x := by
  rcases h with ⟨hd, hadj, N, hNcard, hNsub, hNnot⟩
  refine ⟨hd, hadj.symm, N, hNcard, ?_, ?_⟩
  · simpa [Set.inter_comm] using hNsub
  · simpa [Set.pair_comm] using hNnot

private lemma contractProj_eq_self_iff {V : Type*} {x' y' : V} (z : V) :
    contractProj s(x', y') z = contractProj s(x', y') x' ↔ z = x' ∨ z = y' := by
  rw [contractProj_eq_iff, Sym2.eq_iff]
  refine ⟨fun h ↦ by rcases h with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto, fun h ↦ ?_⟩
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)

private lemma contractProj_inj_of_ne {V : Type*} {x' y' a b : V} (hax : a ≠ x') (hay : a ≠ y') :
    contractProj s(x', y') a = contractProj s(x', y') b ↔ a = b := by
  rw [contractProj_eq_iff, Sym2.eq_iff]
  exact ⟨fun h ↦ by rcases h with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      first | rfl | exact (hax rfl).elim | exact (hay rfl).elim,
    fun h ↦ Or.inl h⟩

private noncomputable def contractEdgeSplitIso {G : SimpleGraph V} {x' y' : V}
    (hadj : G.Adj x' y') :
    let Q := Quotient (edgeSetoid s(x', y'))
    let π := contractProj s(x', y')
    let c₀ : Q := π x'
    let N₁ : Set Q := {c : Q | ∃ z, z ≠ y' ∧ G.Adj x' z ∧ π z = c}
    let N₂ : Set Q := {c : Q | ∃ z, z ≠ x' ∧ G.Adj y' z ∧ π z = c}
    G ≃g (G.contractEdge s(x', y')).vertexSplitGraph c₀ N₁ N₂ := by
  classical
  let Q := Quotient (edgeSetoid s(x', y'))
  let π := contractProj s(x', y')
  let c₀ : Q := π x'
  let N₁ : Set Q := {c : Q | ∃ z, z ≠ y' ∧ G.Adj x' z ∧ π z = c}
  let N₂ : Set Q := {c : Q | ∃ z, z ≠ x' ∧ G.Adj y' z ∧ π z = c}
  have hxy_ne : x' ≠ y' := hadj.ne
  have hout_eq : ∀ c : Q, π (Quotient.out c) = c := fun c ↦ by
    change contractProj s(x', y') (Quotient.out c) = c
    rw [contractProj_def]; exact Quotient.out_eq c
  let toOpt : V → Option Q := fun z ↦
    if z = x' then none else if z = y' then some c₀ else some (π z)
  let fromOpt : Option Q → V
    | none => x'
    | some c => if c = c₀ then y' else Quotient.out c
  have hleft : ∀ z : V, fromOpt (toOpt z) = z := fun z ↦ by
    by_cases hzx : z = x'
    · subst hzx; simp [toOpt, fromOpt]
    · by_cases hzy : z = y'
      · subst hzy; simp [toOpt, fromOpt, hzx]
      · have hne : π z ≠ c₀ := fun h ↦ ((contractProj_eq_self_iff z).mp h).elim hzx hzy
        have heq_out : Quotient.out (π z) = z :=
          ((contractProj_inj_of_ne hzx hzy).mp (hout_eq (π z)).symm).symm
        simp [toOpt, fromOpt, hzx, hzy, hne, heq_out]
  have hright : ∀ o : Option Q, toOpt (fromOpt o) = o := by
    rintro (_ | c)
    · simp [toOpt, fromOpt]
    · by_cases hc : c = c₀
      · subst hc; simp [toOpt, fromOpt, hxy_ne.symm]
      · have hout_ne : Quotient.out c ≠ x' ∧ Quotient.out c ≠ y' :=
          ⟨fun h ↦ hc ((hout_eq c).symm.trans (by rw [h])),
           fun h ↦ hc ((hout_eq c).symm.trans
             (by rw [h]; exact contractProj_eq_iff.mpr (Or.inr Sym2.eq_swap)))⟩
        simp [toOpt, fromOpt, hc, hout_ne.1, hout_ne.2, hout_eq c]
  refine { toEquiv := ⟨toOpt, fromOpt, hleft, hright⟩, map_rel_iff' := fun {a b} ↦ ?_ }
  dsimp only [Equiv.coe_fn_mk]
  rw [iff_comm]
  by_cases hax : a = x'
  · have hta : toOpt a = none := by simp [toOpt, hax]
    by_cases hbx : b = x'
    · have htb : toOpt b = none := by simp [toOpt, hbx]
      rw [hta, htb, vertexSplitGraph_adj, vertexSplitAdj_def]
      rw [hax, hbx]; exact ⟨fun h ↦ G.loopless.irrefl x' h, False.elim⟩
    · by_cases hby : b = y'
      · have htb : toOpt b = some c₀ := by rw [hby]; simp [toOpt, hxy_ne.symm]
        rw [hta, htb, vertexSplitGraph_adj, vertexSplitAdj_def]
        dsimp only [c₀, π]
        rw [hax, hby]; exact iff_of_true hadj (Or.inl rfl)
      · have htb : toOpt b = some (π b) := by simp [toOpt, hbx, hby]
        have hne_b : π b ≠ c₀ := fun h ↦ ((contractProj_eq_self_iff b).mp h).elim hbx hby
        rw [hta, htb, vertexSplitGraph_adj, vertexSplitAdj_def]
        dsimp only [c₀, π]
        refine ⟨fun hab ↦ Or.inr ⟨hne_b, b, hby, hax ▸ hab, rfl⟩, fun h ↦ ?_⟩
        rcases h with heq | ⟨_, z, _, hxz, hzb⟩
        · exact absurd heq hne_b
        · rwa [hax, (contractProj_inj_of_ne hbx hby).mp hzb.symm]
  · by_cases hay : a = y'
    · have hta : toOpt a = some c₀ := by rw [hay]; simp [toOpt, hxy_ne.symm]
      by_cases hbx : b = x'
      · have htb : toOpt b = none := by simp [toOpt, hbx]
        rw [hta, htb, vertexSplitGraph_adj, vertexSplitAdj_def]
        dsimp only [c₀, π]
        rw [hay, hbx]; exact iff_of_true hadj.symm (Or.inl rfl)
      · by_cases hby : b = y'
        · have htb : toOpt b = some c₀ := by rw [hby]; simp [toOpt, hxy_ne.symm]
          rw [hta, htb, vertexSplitGraph_adj, vertexSplitAdj_def]
          dsimp only [c₀, π]
          rw [hay, hby]
          refine ⟨fun h ↦ absurd h (G.loopless.irrefl y'), fun h ↦ ?_⟩
          rcases h with ⟨_, hne, _⟩ | ⟨_, hne, _⟩ | ⟨hne, _⟩ <;> exact absurd rfl hne
        · have htb : toOpt b = some (π b) := by simp [toOpt, hbx, hby]
          have hne_b : π b ≠ c₀ := fun h ↦ ((contractProj_eq_self_iff b).mp h).elim hbx hby
          rw [hta, htb, vertexSplitGraph_adj, vertexSplitAdj_def]
          dsimp only [c₀, π]
          refine ⟨fun hab ↦ Or.inl ⟨rfl, hne_b, b, hbx, hay ▸ hab, rfl⟩, fun h ↦ ?_⟩
          rcases h with ⟨_, _, z, _, hyz, hzb⟩ | ⟨heq, _⟩ | ⟨hne, _⟩
          · rwa [hay, (contractProj_inj_of_ne hbx hby).mp hzb.symm]
          · exact absurd heq hne_b
          · exact absurd rfl hne
    · have hta : toOpt a = some (π a) := by simp [toOpt, hax, hay]
      have hne_a : π a ≠ c₀ := fun h ↦ ((contractProj_eq_self_iff a).mp h).elim hax hay
      by_cases hbx : b = x'
      · have htb : toOpt b = none := by simp [toOpt, hbx]
        rw [hta, htb, vertexSplitGraph_adj, vertexSplitAdj_def]
        dsimp only [c₀, π]
        refine ⟨fun hab ↦ Or.inr ⟨hne_a, a, hay, hbx ▸ hab.symm, rfl⟩, fun h ↦ ?_⟩
        rcases h with heq | ⟨_, z, _, hxz, hza⟩
        · exact absurd heq hne_a
        · have hza' := (contractProj_inj_of_ne hax hay).mp hza.symm
          rw [hbx, hza']; exact hxz.symm
      · by_cases hby : b = y'
        · have htb : toOpt b = some c₀ := by rw [hby]; simp [toOpt, hxy_ne.symm]
          rw [hta, htb, vertexSplitGraph_adj, vertexSplitAdj_def]
          dsimp only [c₀, π]
          refine ⟨fun hab ↦ Or.inr (Or.inl ⟨rfl, hne_a, a, hax, hby ▸ hab.symm, rfl⟩),
            fun h ↦ ?_⟩
          rcases h with ⟨heq, _⟩ | ⟨_, _, z, _, hyz, hza⟩ | ⟨_, hne, _⟩
          · exact absurd heq hne_a
          · have hza' := (contractProj_inj_of_ne hax hay).mp hza.symm
            rw [hby, hza']; exact hyz.symm
          · exact absurd rfl hne
        · have htb : toOpt b = some (π b) := by simp [toOpt, hbx, hby]
          have hne_b : π b ≠ c₀ := fun h ↦ ((contractProj_eq_self_iff b).mp h).elim hbx hby
          rw [hta, htb, vertexSplitGraph_adj, vertexSplitAdj_def]
          dsimp only [c₀, π]
          rw [contractEdge_adj_iff]
          refine ⟨fun hab ↦ Or.inr (Or.inr ⟨hne_a, hne_b,
              fun h ↦ hab.ne ((contractProj_inj_of_ne hax hay).mp h), a, b, hab, rfl, rfl⟩),
            fun h ↦ ?_⟩
          rcases h with ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨_, _, _, a', b', ha'b', ha', hb'⟩
          · exact absurd heq hne_a
          · exact absurd heq hne_b
          · rwa [(contractProj_inj_of_ne hax hay).mp ha'.symm,
              (contractProj_inj_of_ne hbx hby).mp hb'.symm]

/-- Vertex-splitting reduction for `uv`-admissible contractions: if `G.IsUVAdmissible d u v x y`
(`u ≠ v`) and `G.contractEdge s(x, y)` is `([u], [v])`-coincidentally `d`-rigid, then `G` is
`(u, v)`-coincidentally `d`-rigid. -/
theorem IsUVAdmissible.isCoincidentRigidGraph_of_contractEdge [Finite V] {G : SimpleGraph V}
    {d : ℕ} {u v x y : V} (huv : u ≠ v) (hadm : G.IsUVAdmissible d u v x y)
    (hc : (G.contractEdge s(x, y)).IsCoincidentRigidGraph d
      (contractProj s(x, y) u) (contractProj s(x, y) v)) :
    G.IsCoincidentRigidGraph d u v := by
  classical
  have haux : ∀ {x' y' : V} (hadm' : G.IsUVAdmissible d u v x' y') (hy' : y' ≠ u ∧ y' ≠ v)
      (hc' : (G.contractEdge s(x', y')).IsCoincidentRigidGraph d
        (contractProj s(x', y') u) (contractProj s(x', y') v)),
      G.IsCoincidentRigidGraph d u v := by
    intro x' y' ⟨hd, hadj, N, hNcard, hNsub, hNnot⟩ hy' hc'
    let Q := Quotient (edgeSetoid s(x', y'))
    let π := contractProj s(x', y')
    let c₀ : Q := π x'
    have hπy : π y' = c₀ := contractProj_eq_iff.mpr (Or.inr Sym2.eq_swap)
    have hπ_uv : π u ≠ π v := fun heq ↦ by
      rw [contractProj_eq_iff] at heq
      rcases heq with rfl | heq
      · exact huv rfl
      · rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact hy'.2 rfl
        · exact hy'.1 rfl
    have hnot_sub_N : ¬ (u ∈ (N : Set V) ∪ {x', y'} ∧ v ∈ (N : Set V) ∪ {x', y'}) := fun h ↦
      hNnot fun t ht ↦ by rcases ht with rfl | rfl <;> [exact h.1; exact h.2]
    let N₁ : Set Q := {c : Q | ∃ z, z ≠ y' ∧ G.Adj x' z ∧ π z = c}
    let N₂ : Set Q := {c : Q | ∃ z, z ≠ x' ∧ G.Adj y' z ∧ π z = c}
    let Gc := G.contractEdge s(x', y')
    have hN₁_sub : N₁ ⊆ Gc.neighborSet c₀ := by
      rintro c ⟨z, hzy, hxz, rfl⟩
      rw [mem_neighborSet, contractEdge_adj_iff]
      exact ⟨fun h ↦ ((contractProj_eq_self_iff z).mp h.symm).elim hxz.ne.symm hzy,
        x', z, hxz, rfl, rfl⟩
    have hN₂_sub : N₂ ⊆ Gc.neighborSet c₀ := by
      rintro c ⟨z, hzx, hyz, rfl⟩
      rw [mem_neighborSet, contractEdge_adj_iff]
      exact ⟨fun h ↦ ((contractProj_eq_self_iff z).mp h.symm).elim hzx hyz.ne.symm,
        y', z, hyz, hπy, rfl⟩
    have hN_union : N₁ ∪ N₂ = Gc.neighborSet c₀ := by
      refine Set.Subset.antisymm (Set.union_subset hN₁_sub hN₂_sub) ?_
      intro c hc_mem
      rw [mem_neighborSet, contractEdge_adj_iff] at hc_mem
      obtain ⟨hne, a, b, hab, ha, hb⟩ := hc_mem
      rcases (contractProj_eq_self_iff a).mp ha with ha_eq | ha_eq
      · rw [ha_eq] at hab
        exact Or.inl ⟨b, fun h ↦ hne (hb.symm.trans ((congrArg π h).trans hπy)).symm, hab, hb⟩
      · rw [ha_eq] at hab
        exact Or.inr ⟨b, fun h ↦ hne (hb.symm.trans (congrArg π h)).symm, hab, hb⟩
    let X_Q : Finset Q := N.image π
    have hX_sub : (X_Q : Set Q) ⊆ N₁ ∩ N₂ := by
      rintro c hc
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, X_Q] at hc
      obtain ⟨z, hzN, rfl⟩ := hc
      exact ⟨⟨z, (hNsub hzN).2.ne.symm, (hNsub hzN).1, rfl⟩,
        ⟨z, (hNsub hzN).1.ne.symm, (hNsub hzN).2, rfl⟩⟩
    have hX_card : X_Q.card = d - 1 := by
      rw [Finset.card_image_of_injOn]
      · exact hNcard
      · exact fun a ha b _ hab ↦
          (contractProj_inj_of_ne (hNsub ha).1.ne.symm (hNsub ha).2.ne.symm).mp hab
    have hsplit : Gc.IsDimVertexSplitAt d c₀ N₁ N₂ := by
      rw [isDimVertexSplitAt_iff_ncard]
      refine ⟨hd, hN₁_sub, hN₂_sub, hN_union, ?_⟩
      have _ : Fintype ↥(N₁ ∩ N₂) := Fintype.ofFinite _
      calc d - 1 = X_Q.card := hX_card.symm
        _ ≤ (N₁ ∩ N₂).toFinset.card := Finset.card_le_card fun c hc ↦
            (Set.mem_toFinset).mpr (hX_sub hc)
        _ = (N₁ ∩ N₂).ncard := (Set.ncard_eq_toFinset_card' _).symm
    let iso := contractEdgeSplitIso hadj
    obtain ⟨q, hq_gen⟩ := @EuclideanGeometry.exists_isGenericCoincidentConfig Q Finite.to_countable
      d (π u) (π v) hπ_uv
    have hrig_q : EuclideanGeometry.IsInfinitesimallyRigid Gc q :=
      (isCoincidentRigidGraph_iff_forall_isGenericCoincidentConfig hπ_uv).mp hc' q hq_gen
    have hc₀_not_X : c₀ ∉ X_Q := fun h ↦ by
      obtain ⟨_, hz_mem, hz⟩ := Finset.mem_image.mp h
      exact ((contractProj_eq_self_iff _).mp hz).elim
        (hNsub hz_mem).1.ne.symm (hNsub hz_mem).2.ne.symm
    have haff_ins : AffineIndependent ℝ (fun w : (insert c₀ X_Q : Finset Q) ↦ q w.1) := by
      have hchoose_w : ∃ w₀ : V, (w₀ = u ∨ w₀ = v) ∧ w₀ ∉ (N : Set V) ∪ {x', y'} := by
        by_cases huN : u ∈ (N : Set V) ∪ {x', y'}
        · exact ⟨v, Or.inr rfl, fun hvN ↦ hnot_sub_N ⟨huN, hvN⟩⟩
        · exact ⟨u, Or.inl rfl, huN⟩
      obtain ⟨w₀, hw₀_uv, hw₀_not⟩ := hchoose_w
      have hw₀_ne : w₀ ≠ x' ∧ w₀ ≠ y' :=
        ⟨fun h ↦ hw₀_not (Or.inr (by simp [h])), fun h ↦ hw₀_not (Or.inr (by simp [h]))⟩
      have hw₀_not_N : w₀ ∉ N := fun h ↦ hw₀_not (Or.inl h)
      have hnot_ins : π w₀ ∉ insert c₀ X_Q := fun hmem ↦ by
        rcases Finset.mem_insert.mp hmem with heq | hmem
        · exact ((contractProj_eq_self_iff w₀).mp heq).elim hw₀_ne.1 hw₀_ne.2
        · obtain ⟨z, hzN, hz⟩ := Finset.mem_image.mp hmem
          exact hw₀_not_N (((contractProj_inj_of_ne hw₀_ne.1 hw₀_ne.2).mp hz.symm) ▸ hzN)
      have hq_gen_w₀ : EuclideanGeometry.IsGenericConfig (fun t : {c : Q // c ≠ π w₀} ↦ q t.1) := by
        rcases hw₀_uv with rfl | rfl
        · exact ((EuclideanGeometry.isGenericCoincidentConfig_comm hπ_uv).mp
            hq_gen).isGenericConfig_subtype
        · exact hq_gen.isGenericConfig_subtype
      let f_ins : ↥(insert c₀ X_Q : Finset Q) → {c : Q // c ≠ π w₀} :=
        fun t ↦ ⟨t.1, fun h ↦ hnot_ins (h ▸ t.2)⟩
      have hsub_gen := hq_gen_w₀.comp_injective (f := f_ins) fun a b h ↦
        Subtype.ext (congrArg (fun z : {c : Q // c ≠ π w₀} ↦ z.1) h)
      have haff_univ := hsub_gen.inGeneralPosition Finset.univ (by
        rw [Finset.card_univ, Fintype.card_coe, Finset.card_insert_of_notMem hc₀_not_X, hX_card]
        omega)
      exact haff_univ.comp_embedding
        ⟨fun w : (insert c₀ X_Q : Finset Q) ↦ (⟨w, Finset.mem_univ w⟩ :
          ↥(Finset.univ : Finset ↥(insert c₀ X_Q : Finset Q))),
         fun _ _ h ↦ congrArg Subtype.val h⟩
    obtain ⟨p', hp'_none, hp'_some, hp'_rig⟩ :=
      EuclideanGeometry.isInfinitesimallyRigid_vertexSplitGraph hrig_q hsplit hX_sub hX_card
        haff_ins
    refine ⟨p' ∘ iso, ?_,
      (EuclideanGeometry.isInfinitesimallyRigid_comp_iso_iff iso p').mpr hp'_rig⟩
    have hp'_eq_π : ∀ z : V, z ≠ y' → p' (iso z) = q (π z) := fun z hzy ↦ by
      change p' (if z = x' then none else if z = y' then some c₀ else some (π z)) = q (π z)
      by_cases hzx : z = x'
      · subst hzx; simp [hp'_none, c₀]
      · have hne : π z ≠ c₀ := fun h ↦ ((contractProj_eq_self_iff z).mp h).elim hzx hzy
        simp [hzx, hzy, hp'_some (π z) hne]
    change p' (iso u) = p' (iso v)
    rw [hp'_eq_π u hy'.1.symm, hp'_eq_π v hy'.2.symm, hq_gen.1]
  by_cases hy : y ≠ u ∧ y ≠ v
  · exact haux hadm hy hc
  · have hx_ne : x ≠ u ∧ x ≠ v := by
      rcases hadm with ⟨_, hadj, N, _, _, hNnot⟩
      have hxy_ne : x ≠ y := hadj.ne
      rcases not_and_or.mp hy with hyu | hyv
      · have hyu' : y = u := not_not.mp hyu
        refine ⟨hyu' ▸ hxy_ne, fun hxv ↦ hNnot fun t ht ↦ ?_⟩
        rcases Set.mem_insert_iff.mp ht with htu | htv
        · exact Or.inr (Or.inr (htu.trans hyu'.symm))
        · exact Or.inr (Or.inl ((Set.mem_singleton_iff.mp htv).trans hxv.symm))
      · have hyv' : y = v := not_not.mp hyv
        refine ⟨fun hxu ↦ hNnot fun t ht ↦ ?_, hyv' ▸ hxy_ne⟩
        rcases Set.mem_insert_iff.mp ht with htu | htv
        · exact Or.inr (Or.inl (htu.trans hxu.symm))
        · exact Or.inr (Or.inr ((Set.mem_singleton_iff.mp htv).trans hyv'.symm))
    have hc_symm : (G.contractEdge s(y, x)).IsCoincidentRigidGraph d
        (contractProj s(y, x) u) (contractProj s(y, x) v) := by
      rw [Sym2.eq_swap]; exact hc
    exact haux hadm.symm hx_ne hc_symm

end ContractionAndAdmissible

section Witnesses

/-- In dimension `d = 2` on `Fin 4`, `K_4 - s(0, 2)` is `(0, 2)`-coincidentally `2`-rigid. -/
theorem isCoincidentRigidGraph_top_deleteEdges_fin_four :
    ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 2)}).IsCoincidentRigidGraph 2 0 2 := by
  let G := (⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 2)}
  let p : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[1, 0], !₂[0, 0], !₂[0, 1]]
  refine ⟨p, by simp [p], ?_⟩
  rw [EuclideanGeometry.isInfinitesimallyRigid_iff]
  refine le_antisymm ?_
    (EuclideanGeometry.trivialFlexSubmodule_le_ker_asimowRothRigidityMap G p)
  intro f hf
  rw [← EuclideanGeometry.infinitesimalFlexSubmodule_def,
    EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff] at hf
  have h01 := hf 0 1 (by decide)
  have h03 := hf 0 3 (by decide)
  have h21 := hf 2 1 (by decide)
  have h23 := hf 2 3 (by decide)
  have h13 := hf 1 3 (by decide)
  simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    PiLp.sub_apply, Matrix.cons_val_fin_one] at h01 h03 h21 h23 h13
  have ha1 : (f 1) 0 = (f 0) 0 := by linarith
  have hb3 : (f 3) 1 = (f 0) 1 := by linarith
  have ha2 : (f 2) 0 = (f 1) 0 := by linarith
  have hb2 : (f 2) 1 = (f 3) 1 := by linarith
  have hc : (f 1) 1 - (f 0) 1 = (f 0) 0 - (f 3) 0 := by linarith
  let c : ℝ := (f 1) 1 - (f 0) 1
  let A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ !₂[-c * x 1, c * x 0]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp <;> ring }
  have hA : EuclideanGeometry.IsSkewSymmetricLinearMap A := fun x y ↦ by
    simp only [A, LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply, Fin.sum_univ_two,
      RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  refine EuclideanGeometry.mem_trivialFlexSubmodule_iff.mpr
    ⟨fun x ↦ A x + f 0, EuclideanGeometry.isInfinitesimalRigidMotion_of_skewSymmetric_add_const
      hA (f 0), funext fun i ↦ ?_⟩
  (fin_cases i <;> ext k <;> fin_cases k <;> simp [A, p, c, ha1, ha2, hb2, hb3, hc]); linarith

/-- In dimension `d = 2` on `Fin 4`, `cycleGraph 4` is not `(0, 2)`-coincidentally `2`-rigid. -/
theorem not_isCoincidentRigidGraph_cycleGraph_four :
    ¬ (cycleGraph 4).IsCoincidentRigidGraph 2 0 2 := by
  rintro ⟨p, _, hrig⟩
  have hrk := EuclideanGeometry.finrank_range_add_choose_of_isInfinitesimallyRigid
    (V := Fin 4) (d := 2) (by decide) hrig
  have hle := EuclideanGeometry.finrank_range_asimowRothRigidityMap_le_card_edgeSet
    (cycleGraph 4) p
  have hedge : Nat.card (cycleGraph 4).edgeSet = 4 := by
    rw [Nat.card_eq_fintype_card, card_edgeSet]; decide
  have hch : (2 + 1).choose 2 = 3 := by decide
  rw [Fintype.card_fin, hch] at hrk
  omega

/-- Concrete `Fin 4` separation witness for `SimpleGraph.IsCoincidentRigidGraph` and
`SimpleGraph.IsUVAdmissible`. -/
theorem exists_isCoincidentRigidGraph_and_not_fin_four :
    ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 2)}).IsCoincidentRigidGraph 2 0 2 ∧
      ¬ (cycleGraph 4).IsCoincidentRigidGraph 2 0 2 ∧
      (⊤ : SimpleGraph (Fin 4)).IsUVAdmissible 2 0 2 1 3 ∧
      ¬ (cycleGraph 4).IsUVAdmissible 2 0 2 0 1 := by
  refine ⟨isCoincidentRigidGraph_top_deleteEdges_fin_four,
    not_isCoincidentRigidGraph_cycleGraph_four, ?_, ?_⟩
  · refine ⟨by decide, by decide, {0}, by decide, fun z hz ↦ ?_, ?_⟩
    · simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hz
      subst hz; exact ⟨by decide, by decide⟩
    · intro hsub
      have h2 : (2 : Fin 4) ∈ (({0} : Finset (Fin 4)) : Set (Fin 4)) ∪ {1, 3} :=
        hsub (Set.mem_insert_of_mem 0 rfl)
      revert h2; decide
  · rintro ⟨_, _, N, hNcard, hNsub, _⟩
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (by omega : N.card = 1)
    have hmem : z ∈ (cycleGraph 4).neighborSet 0 ∩ (cycleGraph 4).neighborSet 1 :=
      hNsub (by simp [hz])
    fin_cases z <;> exact absurd hmem (by decide)

end Witnesses

end SimpleGraph
