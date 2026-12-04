module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.StressMatrix

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix

/-!
# Bar-Joint Rigidity Matrix, Maxwell–Calladine Duality, Connelly Stress Rigidity, and Laman Theory

Unified matrix-analytic, static-duality, second-order stress, and combinatorial Henneberg–Laman
theory for Euclidean bar-and-joint frameworks `(G, p)` in `ℝ^d` under standard Lean axioms:

1. **Edge-length map & rigidity matrix** (`barJointRigidityMatrix`): half-squared edge-length map
   `edgeLengthSqMap`, Fréchet derivative matching `barJointRigidityMatrix G p`, trivial flex
   subspace dimension `d(d + 1)/2`, and rank characterization of infinitesimal rigidity.
2. **Maxwell sparsity & Calladine index** (`maxwellRule_infinitesimalRigid_edgeLowerBound`,
   `maxwellRule_minimalRigid_sparsity`, `calladine_index_formula`): edge lower bound
   `d|V| - d(d + 1)/2 ≤ |E|`, `(d, C(d + 1, 2))` tightness for minimally rigid frameworks, and
   Calladine's signed index identity.
3. **Roth–Whiteley static–infinitesimal duality** (`equilibriumStress_kernel_dual_staticRigidity`):
   equilibrium loads, `ker Rᵀ ≃ₗ equilibriumStress`, `range Rᵀ ≤ equilibriumLoadSubmodule`, and
   `IsStaticallyRigid G p ↔ IsInfinitesimallyRigid G p`.
4. **Asimow–Roth local rigidity & Connelly second-order / PSD stress rigidity**: local rigidity
   from infinitesimal rigidity, `IsSecondOrderFlex`, `IsSecondOrderRigid`, Connelly's second-order
   stress-energy obstruction, and PSD stress-matrix sufficiency for second-order and universal
   rigidity.
5. **Henneberg Type-I/II preservation** (`hennebergZeroOne_preserves_lamanSparsityRigid`):
   `(2, 3)`-sparsity (`IsLamanSparse`), Laman tightness (`IsLamanGraph`), and Henneberg Type-I/II
   (`hennebergZero`, `hennebergOne`) preservation of sparsity, Laman tightness, and planar
   infinitesimal rigidity.
6. **Concrete non-vacuity witnesses**: `C_4` (with an unresolvable equilibrium load), `K_4` (with
   PSD rank-1 Cauchy stress and `|E| = 6`), and the diamond `K_4 - e` (minimally rigid and Laman).
-/

public section

open scoped EuclideanGeometry InnerProductSpace Matrix Topology

namespace PaperLib.Geometry.RearrangePackingLaman

/-! ### Section 1: Edge-Length-Squared Map, Jacobian Rigidity Matrix, and Trivial Flexes -/

section RigidityMatrix
variable {V : Type*} {d : ℕ}

/-- Linear equivalence flattening vertex velocities `V → ℝ^d` into vectors `V × Fin d → ℝ`. -/
def flattenVelocityEquiv (V : Type*) (d : ℕ) :
    (V → EuclideanSpace ℝ (Fin d)) ≃ₗ[ℝ] (V × Fin d → ℝ) where
  toFun u vk := u vk.1 vk.2
  invFun w v := (WithLp.equiv 2 (Fin d → ℝ)).symm (fun k ↦ w (v, k))
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv u := by ext v k; rfl
  right_inv w := by ext ⟨v, k⟩; rfl

@[simp] theorem flattenVelocityEquiv_apply (u : V → EuclideanSpace ℝ (Fin d)) (vk : V × Fin d) :
    flattenVelocityEquiv V d u vk = u vk.1 vk.2 := by rfl

@[simp] theorem flattenVelocityEquiv_symm_apply (w : V × Fin d → ℝ) (v : V) (k : Fin d) :
    (flattenVelocityEquiv V d).symm w v k = w (v, k) := by rfl

/-- The Euclidean half-squared-edge-length map `e = {u, v} ↦ (1 / 2) * ‖p u - p v‖^2`. -/
noncomputable def edgeLengthSqMap (G : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin d)) :
    G.edgeSet → ℝ :=
  fun e ↦ Sym2.lift ⟨fun u v ↦ (1 / 2 : ℝ) * ‖p u - p v‖ ^ 2,
    fun u v ↦ by dsimp only; rw [norm_sub_rev]⟩ e.1

@[simp] theorem edgeLengthSqMap_apply_mk (G : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin d))
    {u v : V} (huv : G.Adj u v) :
    edgeLengthSqMap G p ⟨s(u, v), huv⟩ = (1 / 2 : ℝ) * ‖p u - p v‖ ^ 2 := by rfl

/-- The explicit `|E| × d|V|` bar-and-joint rigidity matrix `R(G, p)` in `ℝ^d`. -/
def barJointRigidityMatrix [DecidableEq V] (G : SimpleGraph V)
    (p : V → EuclideanSpace ℝ (Fin d)) : Matrix G.edgeSet (V × Fin d) ℝ :=
  Matrix.of fun e wk ↦ Sym2.lift
    ⟨fun u v ↦ (if wk.1 = u then p u wk.2 - p v wk.2 else 0) +
               (if wk.1 = v then p v wk.2 - p u wk.2 else 0),
     fun u v ↦ by dsimp only; ring⟩ e.1

theorem barJointRigidityMatrix_def [DecidableEq V] (G : SimpleGraph V)
    (p : V → EuclideanSpace ℝ (Fin d)) :
    barJointRigidityMatrix G p = Matrix.of fun e wk ↦ Sym2.lift
      ⟨fun u v ↦ (if wk.1 = u then p u wk.2 - p v wk.2 else 0) +
                 (if wk.1 = v then p v wk.2 - p u wk.2 else 0),
       fun u v ↦ by dsimp only; ring⟩ e.1 := by rfl

@[simp] theorem barJointRigidityMatrix_apply_left [DecidableEq V] (G : SimpleGraph V)
    (p : V → EuclideanSpace ℝ (Fin d)) {u v : V} (huv : G.Adj u v) (k : Fin d) :
    barJointRigidityMatrix G p ⟨s(u, v), huv⟩ (u, k) = p u k - p v k := by
  simp [barJointRigidityMatrix, huv.ne]

@[simp] theorem barJointRigidityMatrix_apply_right [DecidableEq V] (G : SimpleGraph V)
    (p : V → EuclideanSpace ℝ (Fin d)) {u v : V} (huv : G.Adj u v) (k : Fin d) :
    barJointRigidityMatrix G p ⟨s(u, v), huv⟩ (v, k) = p v k - p u k := by
  simp [barJointRigidityMatrix, huv.ne.symm]

@[simp] theorem barJointRigidityMatrix_apply_of_not_mem [DecidableEq V] (G : SimpleGraph V)
    (p : V → EuclideanSpace ℝ (Fin d)) (e : G.edgeSet) {w : V} (hw : w ∉ e.1) (k : Fin d) :
    barJointRigidityMatrix G p e (w, k) = 0 := by
  rcases e with ⟨e, he⟩; refine Sym2.ind (fun u v _ hnot ↦ ?_) e he hw
  simp [barJointRigidityMatrix, show w ≠ u from fun h ↦ hnot (h ▸ Sym2.mem_mk_left u v),
    show w ≠ v from fun h ↦ hnot (h ▸ Sym2.mem_mk_right u v)]

@[simp] theorem barJointRigidityMatrix_mulVec_flatten_mk [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (p u : V → EuclideanSpace ℝ (Fin d)) {i j : V} (hij : G.Adj i j) :
    (barJointRigidityMatrix G p *ᵥ flattenVelocityEquiv V d u) ⟨s(i, j), hij⟩ =
      ⟪p i - p j, u i - u j⟫_ℝ := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hrow : ∀ w : V, ∑ k : Fin d, barJointRigidityMatrix G p ⟨s(i, j), hij⟩ (w, k) * u w k =
      (if w = i then ∑ k : Fin d, (p i k - p j k) * u i k else 0) +
      (if w = j then ∑ k : Fin d, (p j k - p i k) * u j k else 0) := fun w ↦ by
    by_cases hwi : w = i
    · subst hwi; simp [hij.ne]
    · by_cases hwj : w = j
      · subst hwj; simp [hij.ne.symm]
      · simp [hwi, hwj, barJointRigidityMatrix_apply_of_not_mem G p ⟨s(i, j), hij⟩
          (show w ∉ s(i, j) by simp [hwi, hwj])]
  simp_rw [flattenVelocityEquiv_apply, hrow]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte, ← Finset.sum_add_distrib, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Continuous linear map `u ↦ R(G, p) *ᵥ flatten(u)`, the differential of `edgeLengthSqMap G`. -/
noncomputable def edgeLengthSqDerivCLM [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (p : V → EuclideanSpace ℝ (Fin d)) : (V → EuclideanSpace ℝ (Fin d)) →L[ℝ] (G.edgeSet → ℝ) :=
  LinearMap.toContinuousLinearMap
    ((barJointRigidityMatrix G p).mulVecLin.comp (flattenVelocityEquiv V d).toLinearMap)

@[simp] theorem edgeLengthSqDerivCLM_apply [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (p u : V → EuclideanSpace ℝ (Fin d)) :
    edgeLengthSqDerivCLM G p u = barJointRigidityMatrix G p *ᵥ flattenVelocityEquiv V d u := by rfl

/-- The Fréchet derivative of `q ↦ edgeLengthSqMap G q` at `p` is `barJointRigidityMatrix G p`. -/
theorem hasFDerivAt_edgeLengthSqMap [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (p : V → EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun q ↦ edgeLengthSqMap G q) (edgeLengthSqDerivCLM G p) p := by
  have hpi : edgeLengthSqDerivCLM G p = ContinuousLinearMap.pi (fun e : G.edgeSet ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : G.edgeSet ↦ ℝ) e ∘L
        edgeLengthSqDerivCLM G p) := by ext u e; rfl
  rw [hpi, hasFDerivAt_pi]; rintro ⟨e, he⟩; refine Sym2.ind (fun u v huv ↦ ?_) e he
  have hadj : G.Adj u v := huv
  have hclm : ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : G.edgeSet ↦ ℝ) ⟨s(u, v), huv⟩ ∘L
      edgeLengthSqDerivCLM G p = EuclideanGeometry.edgeLengthSqDerivCLM p u v := by
    ext w; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      edgeLengthSqDerivCLM_apply, EuclideanGeometry.edgeLengthSqDerivCLM_apply]
    exact barJointRigidityMatrix_mulVec_flatten_mk G p w hadj
  rw [hclm]; exact EuclideanGeometry.hasFDerivAt_half_norm_sub_sq p u v

/-- The subspace of flattened trivial infinitesimal Euclidean motions in `V × Fin d → ℝ`. -/
noncomputable def trivialFlexFlatSpace (p : V → EuclideanSpace ℝ (Fin d)) :
    Submodule ℝ (V × Fin d → ℝ) :=
  (EuclideanGeometry.trivialFlexSubmodule p).map (flattenVelocityEquiv V d).toLinearMap

@[simp] theorem mem_trivialFlexFlatSpace_iff (p : V → EuclideanSpace ℝ (Fin d))
    (w : V × Fin d → ℝ) :
    w ∈ trivialFlexFlatSpace p ↔
      (flattenVelocityEquiv V d).symm w ∈ EuclideanGeometry.trivialFlexSubmodule p := by
  rw [trivialFlexFlatSpace, Submodule.mem_map]
  exact ⟨fun ⟨u, hu, hwu⟩ ↦ by rw [← hwu]; exact (flattenVelocityEquiv V d).symm_apply_apply u ▸ hu,
    fun hw ↦ ⟨(flattenVelocityEquiv V d).symm w, hw, (flattenVelocityEquiv V d).apply_symm_apply w⟩⟩

theorem mem_ker_barJointRigidityMatrix_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (p : V → EuclideanSpace ℝ (Fin d)) (w : V × Fin d → ℝ) :
    w ∈ LinearMap.ker (barJointRigidityMatrix G p).mulVecLin ↔
      (flattenVelocityEquiv V d).symm w ∈ EuclideanGeometry.infinitesimalFlexSubmodule G p := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply,
    EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff]
  have hw : w = flattenVelocityEquiv V d ((flattenVelocityEquiv V d).symm w) :=
    ((flattenVelocityEquiv V d).apply_symm_apply w).symm
  constructor
  · intro h i j hij
    have h0 := congr_fun h ⟨s(i, j), hij⟩
    rw [hw, barJointRigidityMatrix_mulVec_flatten_mk G p _ hij] at h0; exact h0
  · intro h; ext ⟨e, he⟩; refine Sym2.ind (fun i j hij ↦ ?_) e he
    have hadj : G.Adj i j := hij
    rw [hw]; exact (barJointRigidityMatrix_mulVec_flatten_mk G p _ hadj).trans (h i j hadj)

theorem trivialFlexFlatSpace_le_ker_barJointRigidityMatrix [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin d)) :
    trivialFlexFlatSpace p ≤ LinearMap.ker (barJointRigidityMatrix G p).mulVecLin := fun w hw ↦ by
  rw [mem_ker_barJointRigidityMatrix_iff]
  exact EuclideanGeometry.trivialFlexSubmodule_le_ker_asimowRothRigidityMap G p
    ((mem_trivialFlexFlatSpace_iff p w).mp hw)

theorem finrank_trivialFlexFlatSpace_of_affineSpan_eq_top {p : V → EuclideanSpace ℝ (Fin d)}
    (hp : affineSpan ℝ (Set.range p) = ⊤) :
    Module.finrank ℝ (trivialFlexFlatSpace p) = d * (d + 1) / 2 := by
  rw [trivialFlexFlatSpace, LinearEquiv.finrank_map_eq,
    EuclideanGeometry.finrank_trivialFlexSubmodule_of_affineSpan_eq_top hp]

/-- Linear equivalence `ker R(G, p) ≃ₗ[ℝ] infinitesimalFlexSubmodule G p`. -/
def kerBarJointRigidityMatrixEquivFlex [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (p : V → EuclideanSpace ℝ (Fin d)) :
    LinearMap.ker (barJointRigidityMatrix G p).mulVecLin ≃ₗ[ℝ]
      EuclideanGeometry.infinitesimalFlexSubmodule G p where
  toFun w := ⟨(flattenVelocityEquiv V d).symm w.1,
    (mem_ker_barJointRigidityMatrix_iff G p w.1).mp w.2⟩
  invFun u := ⟨flattenVelocityEquiv V d u.1,
    (mem_ker_barJointRigidityMatrix_iff G p _).mpr (by simp [u.2])⟩
  map_add' _ _ := by ext v k; rfl
  map_smul' _ _ := by ext v k; rfl
  left_inv _ := by ext ⟨v, k⟩; rfl
  right_inv _ := by ext v k; rfl

@[simp] theorem kerBarJointRigidityMatrixEquivFlex_apply [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin d))
    (w : LinearMap.ker (barJointRigidityMatrix G p).mulVecLin) :
    (kerBarJointRigidityMatrixEquivFlex G p w : V → EuclideanSpace ℝ (Fin d)) =
      (flattenVelocityEquiv V d).symm w.1 := by rfl

theorem rank_barJointRigidityMatrix_eq_finrank_range_asimowRoth [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin d)) :
    (barJointRigidityMatrix G p).rank =
      Module.finrank ℝ (LinearMap.range (EuclideanGeometry.asimowRothRigidityMap G p)) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (barJointRigidityMatrix G p).mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker (EuclideanGeometry.asimowRothRigidityMap G p)
  have hker := (kerBarJointRigidityMatrixEquivFlex G p).finrank_eq
  rw [EuclideanGeometry.infinitesimalFlexSubmodule_def] at hker
  have hdom := (flattenVelocityEquiv V d).symm.finrank_eq
  change (barJointRigidityMatrix G p).rank + _ = _ at h1; omega

theorem isInfinitesimallyRigid_iff_ker_barJointRigidityMatrix_eq_trivialFlexFlatSpace
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin d)) :
    EuclideanGeometry.IsInfinitesimallyRigid G p ↔
      LinearMap.ker (barJointRigidityMatrix G p).mulVecLin = trivialFlexFlatSpace p := by
  rw [EuclideanGeometry.isInfinitesimallyRigid_iff]; constructor
  · intro h; ext w; rw [mem_ker_barJointRigidityMatrix_iff, mem_trivialFlexFlatSpace_iff,
      EuclideanGeometry.infinitesimalFlexSubmodule_def, h]
  · intro h; ext u; have hmem := SetLike.ext_iff.mp h (flattenVelocityEquiv V d u)
    rwa [mem_ker_barJointRigidityMatrix_iff, mem_trivialFlexFlatSpace_iff,
      LinearEquiv.symm_apply_apply, EuclideanGeometry.infinitesimalFlexSubmodule_def] at hmem

/-- Exact rank criterion for infinitesimal rigidity on affinely spanning configurations. -/
theorem isInfinitesimallyRigid_iff_rank_barJointRigidityMatrix [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin d)}
    (hp : affineSpan ℝ (Set.range p) = ⊤) :
    EuclideanGeometry.IsInfinitesimallyRigid G p ↔
      (barJointRigidityMatrix G p).rank = d * Fintype.card V - d * (d + 1) / 2 := by
  rw [rank_barJointRigidityMatrix_eq_finrank_range_asimowRoth,
    EuclideanGeometry.isInfinitesimallyRigid_iff_finrank_range_eq G hp, mul_comm]

end RigidityMatrix

/-! ### Section 2: Maxwell's Necessary Sparsity Rule and Calladine's Index Formula -/

section MaxwellCalladine
variable {V : Type*} [Fintype V] {d : ℕ}

private lemma choose_two_eq_mul_div (n : ℕ) : (n + 1).choose 2 = n * (n + 1) / 2 := by
  rw [Nat.choose_two_right]; simp [mul_comm]

private lemma finrank_ker_barJointRigidityMatrix_ge_of_card_ge [DecidableEq V]
    (hV : d ≤ Fintype.card V) (G : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin d)) :
    d * (d + 1) / 2 ≤ Module.finrank ℝ (LinearMap.ker (barJointRigidityMatrix G p).mulVecLin) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    let i₀ : V := Classical.arbitrary V
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := (affineSpan ℝ (Set.range p)).direction
    let k : ℕ := Module.finrank ℝ W
    have hk_le : k ≤ d := by simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le W
    have hdiff_mem : ∀ i j : V, p i - p j ∈ W := fun i j ↦ by
      simpa [W, vsub_eq_sub] using AffineSubspace.vsub_mem_direction
        (subset_affineSpan ℝ (Set.range p) (Set.mem_range_self i))
        (subset_affineSpan ℝ (Set.range p) (Set.mem_range_self j))
    let K₁ : Submodule ℝ (V → EuclideanSpace ℝ (Fin d)) :=
      { carrier := {u | ∀ i, u i ∈ Wᗮ}, zero_mem' := fun _ ↦ Submodule.zero_mem _
        add_mem' := fun h₁ h₂ i ↦ Submodule.add_mem _ (h₁ i) (h₂ i)
        smul_mem' := fun c _ h i ↦ Submodule.smul_mem _ c (h i) }
    have hK₁_le : K₁ ≤ LinearMap.ker (EuclideanGeometry.asimowRothRigidityMap G p) := fun u hu ↦ by
      rw [← EuclideanGeometry.infinitesimalFlexSubmodule_def,
        EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff]
      exact fun i j _ ↦ (Submodule.sub_mem _ (hu i) (hu j)) _ (hdiff_mem i j)
    let eK₁ : K₁ ≃ₗ[ℝ] (V → Wᗮ) :=
      { toFun := fun u i ↦ ⟨u.1 i, u.2 i⟩, invFun := fun f ↦ ⟨fun i ↦ (f i).1, fun i ↦ (f i).2⟩
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have hK₁_dim : Module.finrank ℝ K₁ = Fintype.card V * (d - k) := by
      rw [eK₁.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
        smul_eq_mul]
      have horth := Submodule.finrank_add_finrank_orthogonal W
      rw [finrank_euclideanSpace_fin] at horth; rw [show Module.finrank ℝ Wᗮ = d - k by omega]
    let φ : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k) := (stdOrthonormalBasis ℝ W).repr
    let q : V → EuclideanSpace ℝ (Fin k) := fun i ↦ φ ⟨p i - p i₀, hdiff_mem i i₀⟩
    have hq_span : affineSpan ℝ (Set.range q) = ⊤ := by
      rw [← AffineSubspace.direction_eq_top_iff_of_nonempty
          ⟨q i₀, subset_affineSpan ℝ (Set.range q) (Set.mem_range_self i₀)⟩, eq_top_iff]
      intro y _
      have hy_mem : (φ.symm y : EuclideanSpace ℝ (Fin d)) ∈
          Submodule.span ℝ (Set.range fun i : V ↦ p i - p i₀) := by
        have hdir : W = Submodule.span ℝ (Set.range fun i : V ↦ p i - p i₀) := by
          change (affineSpan ℝ (Set.range p)).direction = _
          rw [direction_affineSpan, vectorSpan_range_eq_span_range_vsub_right ℝ p i₀]; rfl
        exact hdir ▸ (φ.symm y).2
      have hφ0 : φ ⟨0, W.zero_mem⟩ = 0 := map_zero φ
      have hind : ∀ x ∈ Submodule.span ℝ (Set.range fun i : V ↦ p i - p i₀),
          ∃ hx : x ∈ W, φ ⟨x, hx⟩ ∈ (affineSpan ℝ (Set.range q)).direction := fun x hx ↦ by
        refine Submodule.span_induction ?_
          ⟨W.zero_mem, hφ0.symm ▸ (affineSpan ℝ (Set.range q)).direction.zero_mem⟩
          (fun x y _ _ ⟨hx, hφx⟩ ⟨hy, hφy⟩ ↦ ⟨W.add_mem hx hy, by
            rw [show φ ⟨x + y, W.add_mem hx hy⟩ = φ ⟨x, hx⟩ + φ ⟨y, hy⟩ from
              φ.map_add ⟨x, hx⟩ ⟨y, hy⟩]; exact Submodule.add_mem _ hφx hφy⟩)
          (fun a x _ ⟨hx, hφx⟩ ↦ ⟨W.smul_mem a hx, by
            rw [show φ ⟨a • x, W.smul_mem a hx⟩ = a • φ ⟨x, hx⟩ from φ.map_smul a ⟨x, hx⟩]
            exact Submodule.smul_mem _ a hφx⟩) hx
        rintro _ ⟨i, rfl⟩; refine ⟨hdiff_mem i i₀, ?_⟩
        rw [show φ ⟨p i - p i₀, hdiff_mem i i₀⟩ = q i -ᵥ q i₀ by
          simp only [q, vsub_eq_sub, sub_self, hφ0, sub_zero]]
        exact AffineSubspace.vsub_mem_direction
          (subset_affineSpan ℝ (Set.range q) (Set.mem_range_self i))
          (subset_affineSpan ℝ (Set.range q) (Set.mem_range_self i₀))
      rcases hind _ hy_mem with ⟨hx, hφx⟩
      rwa [show φ ⟨(φ.symm y : EuclideanSpace ℝ (Fin d)), hx⟩ = y from φ.apply_symm_apply y] at hφx
    let ιW : (V → EuclideanSpace ℝ (Fin k)) →ₗ[ℝ] (V → EuclideanSpace ℝ (Fin d)) :=
      { toFun := fun u i ↦ (φ.symm (u i) : EuclideanSpace ℝ (Fin d))
        map_add' := fun _ _ ↦ by ext i j; simp
        map_smul' := fun _ _ ↦ by ext i j; simp }
    have hιW_inj : Function.Injective ιW := fun _ _ h ↦
      funext fun i ↦ φ.symm.injective (Subtype.ext (congr_fun h i))
    let K₂ : Submodule ℝ (V → EuclideanSpace ℝ (Fin d)) :=
      (EuclideanGeometry.trivialFlexSubmodule q).map ιW
    have hK₂_le : K₂ ≤ LinearMap.ker (EuclideanGeometry.asimowRothRigidityMap G p) := by
      rintro _ ⟨u, hu, rfl⟩
      rw [← EuclideanGeometry.infinitesimalFlexSubmodule_def,
        EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff]
      intro i j hij
      have hpij : p i - p j = (φ.symm (q i - q j) : EuclideanSpace ℝ (Fin d)) := by
        rw [map_sub]; change p i - p j = ((φ.symm (φ ⟨p i - p i₀, hdiff_mem i i₀⟩) -
          φ.symm (φ ⟨p j - p i₀, hdiff_mem j i₀⟩) : W) : EuclideanSpace ℝ (Fin d))
        simp [φ.symm_apply_apply]
      rw [hpij, show ιW u i - ιW u j = (φ.symm (u i - u j) : EuclideanSpace ℝ (Fin d)) by
        simp [ιW, map_sub]]
      simpa using (φ.symm.inner_map_map (q i - q j) (u i - u j)).trans
        ((EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff.mp
          (EuclideanGeometry.trivialFlexSubmodule_le_ker_asimowRothRigidityMap G q hu)) i j hij)
    have hdisj : Disjoint K₁ K₂ := by
      rw [Submodule.disjoint_def]; rintro w hw₁ ⟨u, _, rfl⟩; funext i
      exact inner_self_eq_zero.mp (hw₁ i _ (φ.symm (u i)).2)
    have hK₂_dim : Module.finrank ℝ K₂ = k * (k + 1) / 2 := by
      rw [(Submodule.equivMapOfInjective ιW hιW_inj _).finrank_eq.symm,
        EuclideanGeometry.finrank_trivialFlexSubmodule_of_affineSpan_eq_top hq_span]
    have hsup_dim : Module.finrank ℝ (K₁ ⊔ K₂ : Submodule ℝ (V → EuclideanSpace ℝ (Fin d))) =
        Fintype.card V * (d - k) + k * (k + 1) / 2 := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq K₁ K₂
      rw [hdisj.eq_bot, finrank_bot, add_zero, hK₁_dim, hK₂_dim] at h; exact h
    have hker_ge : Fintype.card V * (d - k) + k * (k + 1) / 2 ≤
        Module.finrank ℝ (LinearMap.ker (barJointRigidityMatrix G p).mulVecLin) := by
      rw [(kerBarJointRigidityMatrixEquivFlex G p).finrank_eq,
        EuclideanGeometry.infinitesimalFlexSubmodule_def, ← hsup_dim]
      exact Submodule.finrank_mono (sup_le hK₁_le hK₂_le)
    have hmul : d * (d - k) ≤ Fintype.card V * (d - k) := Nat.mul_le_mul_right _ hV
    have h2k : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
    have h2d : 2 ∣ d * (d + 1) := (Nat.even_mul_succ_self d).two_dvd
    have htwice : d * (d + 1) ≤ 2 * (d * (d - k)) + k * (k + 1) := by
      zify [hk_le]
      have hnn : (0 : ℤ) ≤ ((d : ℤ) - k) * ((d : ℤ) - k - 1) := by
        rcases eq_or_lt_of_le hk_le with hkd | hlt
        · rw [hkd]; simp
        · have : (1 : ℤ) ≤ (d : ℤ) - k := by omega
          nlinarith
      nlinarith
    omega

/-- **Maxwell's edge lower bound**: every affinely spanning infinitesimally rigid framework
`(G, p)` in `ℝ^d` has at least `d|V| - d(d + 1)/2` edges. -/
theorem maxwellRule_infinitesimalRigid_edgeLowerBound
    {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin d)}
    (hp : affineSpan ℝ (Set.range p) = ⊤)
    (hrig : EuclideanGeometry.IsInfinitesimallyRigid G p) :
    d * Fintype.card V - d * (d + 1) / 2 ≤ Nat.card G.edgeSet := by
  classical
  rw [← (isInfinitesimallyRigid_iff_rank_barJointRigidityMatrix hp).mp hrig,
    Nat.card_eq_fintype_card]
  simpa [Matrix.rank] using Submodule.finrank_le
    (LinearMap.range (barJointRigidityMatrix G p).mulVecLin)

private lemma ker_transpose_eq_bot_of_minimalRigid {W : Type*} [Finite W] [DecidableEq W] {d : ℕ}
    {G : SimpleGraph W} [Fintype G.edgeSet] {p : W → EuclideanSpace ℝ (Fin d)}
    (hrig : EuclideanGeometry.IsInfinitesimallyRigid G p)
    (hmin : ∀ e ∈ G.edgeSet, ¬ EuclideanGeometry.IsInfinitesimallyRigid (G.deleteEdges {e}) p) :
    LinearMap.ker (barJointRigidityMatrix G p)ᵀ.mulVecLin = ⊥ := by
  classical
  have : Fintype W := Fintype.ofFinite W; rw [Submodule.eq_bot_iff]; intro ω hω; by_contra hne
  have hex : ∃ e₀ : G.edgeSet, ω e₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  rcases hex with ⟨e₀, he₀⟩
  apply hmin e₀.1 e₀.2
  rw [isInfinitesimallyRigid_iff_ker_barJointRigidityMatrix_eq_trivialFlexFlatSpace]
  apply le_antisymm _ (trivialFlexFlatSpace_le_ker_barJointRigidityMatrix _ p)
  intro w hw
  rw [← (isInfinitesimallyRigid_iff_ker_barJointRigidityMatrix_eq_trivialFlexFlatSpace G p).mp hrig,
    LinearMap.mem_ker, Matrix.mulVecLin_apply]
  have hother : ∀ e : G.edgeSet, e ≠ e₀ → (barJointRigidityMatrix G p *ᵥ w) e = 0 := fun e he ↦ by
    have hadj : e.1 ∈ (G.deleteEdges {e₀.1}).edgeSet := by
      simp [SimpleGraph.edgeSet_deleteEdges, e.2, Subtype.coe_ne_coe.mpr he]
    have hw0 : (barJointRigidityMatrix (G.deleteEdges {e₀.1}) p *ᵥ w) ⟨e.1, hadj⟩ = 0 := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw; exact congr_fun hw ⟨e.1, hadj⟩
    have hrow : ∀ wk, barJointRigidityMatrix (G.deleteEdges {e₀.1}) p ⟨e.1, hadj⟩ wk =
        barJointRigidityMatrix G p e wk := fun _ ↦ rfl
    simpa [Matrix.mulVec, dotProduct, hrow] using hw0
  ext e; by_cases hee : e = e₀
  · rw [hee]
    have hdot : ω ⬝ᵥ (barJointRigidityMatrix G p *ᵥ w) = 0 := by
      have h0 : ((barJointRigidityMatrix G p)ᵀ *ᵥ ω) ⬝ᵥ w = 0 := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hω; simp [hω]
      rwa [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
        dotProduct_comm] at h0
    have hsum : ω e₀ * (barJointRigidityMatrix G p *ᵥ w) e₀ = 0 := by
      rw [← hdot, dotProduct, Finset.sum_eq_single e₀ (fun e' _ he' ↦ by simp [hother e' he'])
        (fun h ↦ absurd (Finset.mem_univ e₀) h)]
    exact (mul_eq_zero.mp hsum).resolve_left he₀
  · exact hother e hee

private lemma ker_transpose_induce_eq_bot {V : Type*} [DecidableEq V] {d : ℕ}
    {G : SimpleGraph V} [Fintype G.edgeSet] {p : V → EuclideanSpace ℝ (Fin d)}
    (hker : LinearMap.ker (barJointRigidityMatrix G p)ᵀ.mulVecLin = ⊥) (S : Finset V)
    [Fintype (G.induce (S : Set V)).edgeSet] :
    LinearMap.ker (barJointRigidityMatrix (G.induce (S : Set V)) (p ∘ Subtype.val))ᵀ.mulVecLin =
      ⊥ := by
  classical
  let GS := G.induce (S : Set V); let pS : S → EuclideanSpace ℝ (Fin d) := p ∘ Subtype.val
  let liftEdge : GS.edgeSet ↪ G.edgeSet :=
    { toFun := fun e ↦ ⟨Sym2.map Subtype.val e.1, Sym2.ind (fun _ _ huv ↦ huv) e.1 e.2⟩
      inj' := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
        Subtype.ext (Sym2.map.injective Subtype.val_injective (congr_arg Subtype.val h)) }
  rw [Submodule.eq_bot_iff]; intro η hη
  let ω : G.edgeSet → ℝ := fun e ↦
    if h : ∃ e' : GS.edgeSet, liftEdge e' = e then η h.choose else 0
  have hω_lift : ∀ e' : GS.edgeSet, ω (liftEdge e') = η e' := fun e' ↦ by
    have h : ∃ e'' : GS.edgeSet, liftEdge e'' = liftEdge e' := ⟨e', rfl⟩
    simp only [ω, h, ↓reduceDIte]; exact congr_arg η (liftEdge.injective h.choose_spec)
  have hω_ker : ω ∈ LinearMap.ker (barJointRigidityMatrix G p)ᵀ.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; ext ⟨w, k⟩
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hsum : ∑ e : G.edgeSet, (barJointRigidityMatrix G p)ᵀ (w, k) e * ω e =
        ∑ e' : GS.edgeSet, (barJointRigidityMatrix G p)ᵀ (w, k) (liftEdge e') * η e' := by
      calc ∑ e : G.edgeSet, (barJointRigidityMatrix G p)ᵀ (w, k) e * ω e
          = ∑ e ∈ Finset.univ.image liftEdge, (barJointRigidityMatrix G p)ᵀ (w, k) e * ω e := by
              symm; refine Finset.sum_subset (Finset.subset_univ _) fun e _ hnot ↦ ?_
              have hno : ¬ ∃ e' : GS.edgeSet, liftEdge e' = e := fun ⟨e', he'⟩ ↦
                hnot (Finset.mem_image.mpr ⟨e', Finset.mem_univ _, he'⟩)
              simp only [ω, hno, ↓reduceDIte, mul_zero]
        _ = ∑ e' : GS.edgeSet, (barJointRigidityMatrix G p)ᵀ (w, k) (liftEdge e') * η e' := by
              rw [Finset.sum_image (fun _ _ _ _ h ↦ liftEdge.injective h)]
              exact Finset.sum_congr rfl fun e' _ ↦ by rw [hω_lift]
    rw [hsum]; by_cases hw : w ∈ S
    · have hη0 : ((barJointRigidityMatrix GS pS)ᵀ *ᵥ η) (⟨w, hw⟩, k) = 0 := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hη; exact congr_fun hη (⟨w, hw⟩, k)
      rw [← hη0, Matrix.mulVec, dotProduct]; refine Finset.sum_congr rfl fun ⟨e, he⟩ _ ↦ ?_
      congr 1; refine Sym2.ind (fun u v huv ↦ ?_) e he
      change barJointRigidityMatrix G p ⟨s(u.1, v.1), huv⟩ (w, k) =
        barJointRigidityMatrix GS pS ⟨s(u, v), huv⟩ (⟨w, hw⟩, k)
      simp only [barJointRigidityMatrix, Matrix.of_apply, Sym2.lift_mk, pS, Function.comp_apply,
        Subtype.ext_iff]
    · refine Finset.sum_eq_zero fun ⟨e, he⟩ _ ↦ ?_; refine Sym2.ind (fun u v huv ↦ ?_) e he
      have h0 : barJointRigidityMatrix G p (liftEdge ⟨s(u, v), huv⟩) (w, k) = 0 := by
        change barJointRigidityMatrix G p ⟨s(u.1, v.1), huv⟩ (w, k) = 0
        simp [barJointRigidityMatrix, show w ≠ u.1 from fun h ↦ hw (h ▸ u.2),
          show w ≠ v.1 from fun h ↦ hw (h ▸ v.2)]
      rw [Matrix.transpose_apply, h0, zero_mul]
  have hω0 : ω = 0 := (Submodule.eq_bot_iff _).mp hker ω hω_ker
  ext e'; rw [← hω_lift e', hω0]; rfl

/-- **Maxwell's necessary `(d, C(d + 1, 2))`-sparsity rule** for minimally infinitesimally rigid
frameworks `(G, p)` in `ℝ^d`. -/
theorem maxwellRule_minimalRigid_sparsity
    {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin d)}
    (hp : affineSpan ℝ (Set.range p) = ⊤)
    (hrig : EuclideanGeometry.IsInfinitesimallyRigid G p)
    (hmin : ∀ e ∈ G.edgeSet, ¬ EuclideanGeometry.IsInfinitesimallyRigid (G.deleteEdges {e}) p) :
    (∀ S : Finset V, d ≤ S.card →
      Nat.card (G.induce (S : Set V)).edgeSet + (d + 1).choose 2 ≤ d * S.card) ∧
    Nat.card G.edgeSet + (d + 1).choose 2 = d * Fintype.card V := by
  classical
  have hker := ker_transpose_eq_bot_of_minimalRigid hrig hmin
  have hglob : Nat.card G.edgeSet + (d + 1).choose 2 = d * Fintype.card V := by
    have htr := LinearMap.finrank_range_add_finrank_ker (barJointRigidityMatrix G p)ᵀ.mulVecLin
    rw [hker, finrank_bot, add_zero] at htr; change (barJointRigidityMatrix G p)ᵀ.rank = _ at htr
    rw [Matrix.rank_transpose,
      (isInfinitesimallyRigid_iff_rank_barJointRigidityMatrix hp).mp hrig] at htr
    have hcard : Module.finrank ℝ (G.edgeSet → ℝ) = Nat.card G.edgeSet := by
      simp [Nat.card_eq_fintype_card]
    have hle : d * (d + 1) / 2 ≤ d * Fintype.card V := by
      simpa [mul_comm] using EuclideanGeometry.rigidMotionDim_le_configDim_of_affineSpan_eq_top hp
    rw [hcard] at htr; rw [choose_two_eq_mul_div]; omega
  refine ⟨fun S hS ↦ ?_, hglob⟩
  let GS := G.induce (S : Set V); let pS : S → EuclideanSpace ℝ (Fin d) := p ∘ Subtype.val
  have hkerS : LinearMap.ker (barJointRigidityMatrix GS pS)ᵀ.mulVecLin = ⊥ :=
    ker_transpose_induce_eq_bot hker S
  have htrS := LinearMap.finrank_range_add_finrank_ker (barJointRigidityMatrix GS pS)ᵀ.mulVecLin
  rw [hkerS, finrank_bot, add_zero] at htrS; change (barJointRigidityMatrix GS pS)ᵀ.rank = _ at htrS
  rw [Matrix.rank_transpose, show Module.finrank ℝ (GS.edgeSet → ℝ) = Nat.card GS.edgeSet by
    simp [Nat.card_eq_fintype_card]] at htrS
  have hrnS := LinearMap.finrank_range_add_finrank_ker (barJointRigidityMatrix GS pS).mulVecLin
  change (barJointRigidityMatrix GS pS).rank + _ = _ at hrnS; rw [htrS] at hrnS
  have hS_card : Fintype.card ↥(S : Set V) = S.card := Fintype.card_coe S
  simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one, Fintype.card_prod, Fintype.card_fin, hS_card] at hrnS
  have hker_ge := finrank_ker_barJointRigidityMatrix_ge_of_card_ge
    (by simpa [hS_card] using hS) GS pS
  change Nat.card GS.edgeSet + (d + 1).choose 2 ≤ d * S.card
  rw [choose_two_eq_mul_div, mul_comm d S.card]; omega

/-- **Calladine's extended Maxwell index formula**:
`|E| - (d|V| - d(d + 1)/2) = dim(ker Rᵀ) - (dim(ker R) - d(d + 1)/2)` in `ℤ`. -/
theorem calladine_index_formula [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (p : V → EuclideanSpace ℝ (Fin d)) :
    (Nat.card G.edgeSet : ℤ) - ((d * Fintype.card V : ℤ) - (d * (d + 1) / 2 : ℤ)) =
      (Module.finrank ℝ (LinearMap.ker (barJointRigidityMatrix G p)ᵀ.mulVecLin) : ℤ) -
        ((Module.finrank ℝ (LinearMap.ker (barJointRigidityMatrix G p).mulVecLin) : ℤ) -
          (d * (d + 1) / 2 : ℤ)) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (barJointRigidityMatrix G p).mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker (barJointRigidityMatrix G p)ᵀ.mulVecLin
  change (barJointRigidityMatrix G p).rank + _ = _ at h1
  change (barJointRigidityMatrix G p)ᵀ.rank + _ = _ at h2
  rw [show Module.finrank ℝ (V × Fin d → ℝ) = d * Fintype.card V by simp [mul_comm]] at h1
  rw [show Module.finrank ℝ (G.edgeSet → ℝ) = Nat.card G.edgeSet by simp [Nat.card_eq_fintype_card],
    Matrix.rank_transpose] at h2; omega

end MaxwellCalladine

/-! ### Section 3: Roth–Whiteley Static-vs-Infinitesimal Rigidity Duality -/

section StaticDuality
variable {V : Type*} [Fintype V] {d : ℕ}

/-- An external load `f : V × Fin d → ℝ` is an *equilibrium load* on `p` if it does zero virtual
work against every trivial infinitesimal Euclidean motion of `p`. -/
def IsEquilibriumLoad (p : V → EuclideanSpace ℝ (Fin d)) (f : V × Fin d → ℝ) : Prop :=
  ∀ w ∈ trivialFlexFlatSpace p, f ⬝ᵥ w = 0

theorem isEquilibriumLoad_iff {p : V → EuclideanSpace ℝ (Fin d)} {f : V × Fin d → ℝ} :
    IsEquilibriumLoad p f ↔ ∀ w ∈ trivialFlexFlatSpace p, f ⬝ᵥ w = 0 := by rfl

/-- The linear subspace of equilibrium loads on `p`. -/
def equilibriumLoadSubmodule (p : V → EuclideanSpace ℝ (Fin d)) : Submodule ℝ (V × Fin d → ℝ) where
  carrier := {f | IsEquilibriumLoad p f}
  zero_mem' _ _ := by simp
  add_mem' {f₁ f₂} h₁ h₂ w hw := by rw [add_dotProduct, h₁ w hw, h₂ w hw, add_zero]
  smul_mem' c {f} hf w hw := by rw [smul_dotProduct, hf w hw, smul_zero]

@[simp] theorem mem_equilibriumLoadSubmodule_iff {p : V → EuclideanSpace ℝ (Fin d)}
    {f : V × Fin d → ℝ} : f ∈ equilibriumLoadSubmodule p ↔ IsEquilibriumLoad p f := by rfl

/-- A framework `(G, p)` is *statically rigid* if every equilibrium load is in `range R(G, p)ᵀ`. -/
def IsStaticallyRigid [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (p : V → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ f : V × Fin d → ℝ, IsEquilibriumLoad p f →
    ∃ ω : G.edgeSet → ℝ, (barJointRigidityMatrix G p)ᵀ *ᵥ ω = f

theorem isStaticallyRigid_iff [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {p : V → EuclideanSpace ℝ (Fin d)} :
    IsStaticallyRigid G p ↔
      equilibriumLoadSubmodule p ≤ LinearMap.range (barJointRigidityMatrix G p)ᵀ.mulVecLin :=
  ⟨fun h f hf ↦ h f hf, fun h _ hf ↦ h hf⟩

private lemma transpose_barJointRigidityMatrix_mulVec_apply [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Fintype G.edgeSet] (p : V → EuclideanSpace ℝ (Fin d))
    (ω : G.edgeSet → ℝ) (v : V) (k : Fin d) :
    ((barJointRigidityMatrix G p)ᵀ *ᵥ ω) (v, k) =
      ∑ j : V, (if hj : G.Adj v j then ω ⟨s(v, j), hj⟩ else 0) * (p v k - p j k) := by
  rw [Matrix.mulVec, dotProduct]
  have hsupp : ∑ e : G.edgeSet, (barJointRigidityMatrix G p)ᵀ (v, k) e * ω e =
      ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ v ∈ e.1),
        (barJointRigidityMatrix G p)ᵀ (v, k) e * ω e := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun e _ he ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    rw [Matrix.transpose_apply, barJointRigidityMatrix_apply_of_not_mem G p e he k, zero_mul]
  have hrhs : ∑ j : V, (if hj : G.Adj v j then ω ⟨s(v, j), hj⟩ else 0) * (p v k - p j k) =
      ∑ j ∈ Finset.univ.filter (fun j : V ↦ G.Adj v j),
        (if hj : G.Adj v j then ω ⟨s(v, j), hj⟩ else 0) * (p v k - p j k) := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; simp [hj]
  rw [hsupp, hrhs]
  refine Finset.sum_bij (fun e he ↦ Sym2.Mem.other (Finset.mem_filter.mp he).2) ?_ ?_ ?_ ?_
  · intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    have hm : s(v, Sym2.Mem.other he) ∈ G.edgeSet := (Sym2.other_spec he).symm ▸ e.2; exact hm
  · intro e₁ he₁ e₂ he₂ h; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
    exact Subtype.ext (by rw [← Sym2.other_spec he₁, ← Sym2.other_spec he₂, h])
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨⟨s(v, j), hj⟩, by simp, ?_⟩
    rcases Sym2.eq_iff.mp (Sym2.other_spec (Sym2.mem_mk_left v j)) with ⟨_, h2⟩ | ⟨h2, _⟩
    · exact h2
    · exact absurd h2 hj.ne
  · intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    have hspec := Sym2.other_spec he
    have hadj : G.Adj v (Sym2.Mem.other he) := by
      have hm : s(v, Sym2.Mem.other he) ∈ G.edgeSet := hspec.symm ▸ e.2; exact hm
    simp only [hadj, ↓reduceDIte, Matrix.transpose_apply]
    conv_lhs => rw [show e = ⟨s(v, Sym2.Mem.other he), hadj⟩ from Subtype.ext hspec.symm]
    rw [barJointRigidityMatrix_apply_left G p hadj k, mul_comm]

/-- Canonical linear isomorphism `ker R(G, p)ᵀ ≃ₗ[ℝ] equilibriumStressSubmodule G p`. -/
noncomputable def kerTransposeBarJointRigidityMatrixEquivStress [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (p : V → EuclideanSpace ℝ (Fin d)) :
    LinearMap.ker (barJointRigidityMatrix G p)ᵀ.mulVecLin ≃ₗ[ℝ]
      EuclideanGeometry.equilibriumStressSubmodule G p := by
  classical
  refine
    { toFun := fun ω ↦
        ⟨fun i j ↦ if hij : G.Adj i j then ω.1 ⟨s(i, j), hij⟩ else 0, by
          rw [EuclideanGeometry.mem_equilibriumStressSubmodule_iff,
            EuclideanGeometry.isEquilibriumStress_iff]
          refine ⟨⟨fun i j ↦ ?_, fun i j hij ↦ by simp [hij]⟩, fun i ↦ ?_⟩
          · by_cases hij : G.Adj i j
            · simp only [hij, hij.symm, ↓reduceDIte]
              exact congr_arg ω.1 (Subtype.ext Sym2.eq_swap)
            · simp [hij, show ¬ G.Adj j i from fun h ↦ hij h.symm]
          · ext k
            have h0 : ((barJointRigidityMatrix G p)ᵀ *ᵥ ω.1) (i, k) = 0 := by
              have := ω.2; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at this
              exact congr_fun this (i, k)
            rw [transpose_barJointRigidityMatrix_mulVec_apply] at h0
            have hsum : (∑ j : V, (if hij : G.Adj i j then ω.1 ⟨s(i, j), hij⟩ else 0) •
                (p i - p j)) k = ∑ j : V, (if hij : G.Adj i j then ω.1 ⟨s(i, j), hij⟩ else 0) *
                (p i k - p j k) := by
              rw [show (∑ j : V, (if hij : G.Adj i j then ω.1 ⟨s(i, j), hij⟩ else 0) •
                (p i - p j)) k = (WithLp.linearEquiv 2 ℝ (Fin d → ℝ) (∑ j : V,
                  (if hij : G.Adj i j then ω.1 ⟨s(i, j), hij⟩ else 0) • (p i - p j))) k from rfl,
                map_sum, Finset.sum_apply]
              exact Finset.sum_congr rfl fun j _ ↦ by by_cases hij : G.Adj i j <;> simp [hij]
            exact hsum.trans h0⟩
      invFun := fun ω ↦
        ⟨fun e ↦ Sym2.lift ⟨fun i j ↦ ω.1 i j, fun i j ↦ ω.2.1.symm i j⟩ e.1, by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; ext ⟨v, k⟩
          rw [transpose_barJointRigidityMatrix_mulVec_apply]
          have h0 : ∑ j : V, ω.1 v j * (p v k - p j k) = 0 := by
            have hsum := congr_arg (fun x : EuclideanSpace ℝ (Fin d) ↦ x k)
              (ω.2.sum_smul_sub_eq_zero v)
            rw [show (∑ j : V, ω.1 v j • (p v - p j)) k =
                (WithLp.linearEquiv 2 ℝ (Fin d → ℝ) (∑ j : V, ω.1 v j • (p v - p j))) k from rfl,
              map_sum, Finset.sum_apply] at hsum; simpa using hsum
          change _ = (0 : ℝ); trans ∑ j : V, ω.1 v j * (p v k - p j k)
          · exact Finset.sum_congr rfl fun j _ ↦ by
              by_cases hvj : G.Adj v j <;> simp [hvj, ω.2.1.eq_zero_of_not_adj]
          · exact h0⟩
      map_add' := fun _ _ ↦ by ext i j; by_cases hij : G.Adj i j <;> simp [hij]
      map_smul' := fun _ _ ↦ by ext i j; by_cases hij : G.Adj i j <;> simp [hij]
      left_inv := fun _ ↦ by
        ext ⟨e, he⟩; refine Sym2.ind (fun i j hij ↦ ?_) e he
        have hadj : G.Adj i j := hij; simp [hadj]
      right_inv := fun ω ↦ by
        ext i j; by_cases hij : G.Adj i j <;> simp [hij, ω.2.1.eq_zero_of_not_adj] }

theorem finrank_ker_transpose_eq_finrank_equilibriumStress [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (p : V → EuclideanSpace ℝ (Fin d)) :
    Module.finrank ℝ (LinearMap.ker (barJointRigidityMatrix G p)ᵀ.mulVecLin) =
      Module.finrank ℝ (EuclideanGeometry.equilibriumStressSubmodule G p) :=
  (kerTransposeBarJointRigidityMatrixEquivStress G p).finrank_eq

theorem range_transpose_barJointRigidityMatrix_le_equilibriumLoadSubmodule [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (p : V → EuclideanSpace ℝ (Fin d)) :
    LinearMap.range (barJointRigidityMatrix G p)ᵀ.mulVecLin ≤ equilibriumLoadSubmodule p := by
  rintro f ⟨ω, rfl⟩ w hw
  have hker := trivialFlexFlatSpace_le_ker_barJointRigidityMatrix G p hw
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hker
  rw [Matrix.mulVecLin_apply, dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    hker, zero_dotProduct]

private lemma finrank_equilibriumLoadSubmodule (p : V → EuclideanSpace ℝ (Fin d)) :
    Module.finrank ℝ (equilibriumLoadSubmodule p) +
      Module.finrank ℝ (trivialFlexFlatSpace p) = d * Fintype.card V := by
  let e : (V × Fin d → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (V × Fin d) :=
    (WithLp.linearEquiv 2 ℝ (V × Fin d → ℝ)).symm
  let T' : Submodule ℝ (EuclideanSpace ℝ (V × Fin d)) := (trivialFlexFlatSpace p).map e.toLinearMap
  have hL : (equilibriumLoadSubmodule p).map e.toLinearMap = T'ᗮ := by
    ext x; simp only [Submodule.mem_map, mem_equilibriumLoadSubmodule_iff, isEquilibriumLoad_iff,
      Submodule.mem_orthogonal, T']
    refine ⟨fun ⟨f, hf, hfx⟩ _ ⟨w, hw, hwx⟩ ↦ ?_, fun hx ↦ ⟨e.symm x, fun w hw ↦ ?_,
      e.apply_symm_apply x⟩⟩
    · subst hfx; subst hwx; rw [PiLp.inner_apply]; simpa [e, dotProduct, mul_comm] using hf w hw
    · have h0 := hx (e w) ⟨w, hw, rfl⟩; rw [PiLp.inner_apply] at h0
      simpa [e, dotProduct, mul_comm] using h0
  have horth := Submodule.finrank_add_finrank_orthogonal T'
  rw [← hL, LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq,
    finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin] at horth; linarith

/-- **Roth–Whiteley static–infinitesimal rigidity equivalence**. -/
theorem isStaticallyRigid_iff_isInfinitesimallyRigid [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (p : V → EuclideanSpace ℝ (Fin d)) :
    IsStaticallyRigid G p ↔ EuclideanGeometry.IsInfinitesimallyRigid G p := by
  rw [isStaticallyRigid_iff,
    isInfinitesimallyRigid_iff_ker_barJointRigidityMatrix_eq_trivialFlexFlatSpace]
  have hsub := range_transpose_barJointRigidityMatrix_le_equilibriumLoadSubmodule G p
  have htriv := trivialFlexFlatSpace_le_ker_barJointRigidityMatrix G p
  have h1 := LinearMap.finrank_range_add_finrank_ker (barJointRigidityMatrix G p).mulVecLin
  have hdom : Module.finrank ℝ (V × Fin d → ℝ) = d * Fintype.card V := by simp [mul_comm]
  change (barJointRigidityMatrix G p).rank + _ = _ at h1; rw [hdom] at h1
  have h2 := finrank_equilibriumLoadSubmodule p
  have hrg : Module.finrank ℝ (LinearMap.range (barJointRigidityMatrix G p)ᵀ.mulVecLin) =
      (barJointRigidityMatrix G p).rank := by
    change (barJointRigidityMatrix G p)ᵀ.rank = _; exact Matrix.rank_transpose _
  refine ⟨fun hle ↦ ?_, fun hker ↦ ?_⟩
  · have hdim : Module.finrank ℝ (LinearMap.ker (barJointRigidityMatrix G p).mulVecLin) =
        Module.finrank ℝ (trivialFlexFlatSpace p) := by
      have : Module.finrank ℝ (equilibriumLoadSubmodule p) = (barJointRigidityMatrix G p).rank := by
        rw [← le_antisymm hsub hle, hrg]
      omega
    exact (Submodule.eq_of_le_of_finrank_eq htriv hdim.symm).symm
  · have hdim : Module.finrank ℝ (LinearMap.range (barJointRigidityMatrix G p)ᵀ.mulVecLin) =
        Module.finrank ℝ (equilibriumLoadSubmodule p) := by rw [hrg]; rw [hker] at h1; omega
    exact (Submodule.eq_of_le_of_finrank_eq hsub hdim).ge

/-- **Roth–Whiteley static–infinitesimal rigidity duality summary**. -/
theorem equilibriumStress_kernel_dual_staticRigidity [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (p : V → EuclideanSpace ℝ (Fin d)) :
    Nonempty (LinearMap.ker (barJointRigidityMatrix G p)ᵀ.mulVecLin ≃ₗ[ℝ]
      EuclideanGeometry.equilibriumStressSubmodule G p) ∧
    LinearMap.range (barJointRigidityMatrix G p)ᵀ.mulVecLin ≤ equilibriumLoadSubmodule p ∧
    (IsStaticallyRigid G p ↔ EuclideanGeometry.IsInfinitesimallyRigid G p) :=
  ⟨⟨kerTransposeBarJointRigidityMatrixEquivStress G p⟩,
   range_transpose_barJointRigidityMatrix_le_equilibriumLoadSubmodule G p,
   isStaticallyRigid_iff_isInfinitesimallyRigid G p⟩

end StaticDuality

/-! ### Section 4: Asimow–Roth Local Rigidity and Connelly Second-Order Stress Rigidity -/

section SecondOrderAndConnelly
variable {V : Type*} {d : ℕ}

/-- **Asimow–Roth theorem**: every finite infinitesimally rigid framework is locally rigid. -/
theorem isLocallyRigid_of_isInfinitesimallyRigid [Finite V] {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin d)} (hrig : EuclideanGeometry.IsInfinitesimallyRigid G p) :
    EuclideanGeometry.IsLocallyRigid G p := hrig.isLocallyRigid

/-- A pair `(u, w)` is a *second-order flex* of `(G, p)` if `⟪p i - p j, u i - u j⟫ = 0` and
`⟪p i - p j, w i - w j⟫ + ‖u i - u j‖^2 = 0` on every edge. -/
def IsSecondOrderFlex (G : SimpleGraph V) (p u w : V → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ ⦃i j : V⦄, G.Adj i j → ⟪p i - p j, u i - u j⟫_ℝ = 0) ∧
  (∀ ⦃i j : V⦄, G.Adj i j → ⟪p i - p j, w i - w j⟫_ℝ + ‖u i - u j‖ ^ 2 = 0)

/-- A framework `(G, p)` is *second-order rigid* if every second-order flex has trivial `u`. -/
def IsSecondOrderRigid (G : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ u w : V → EuclideanSpace ℝ (Fin d), IsSecondOrderFlex G p u w →
    u ∈ EuclideanGeometry.trivialFlexSubmodule p

theorem isSecondOrderRigid_of_isInfinitesimallyRigid {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin d)} (hrig : EuclideanGeometry.IsInfinitesimallyRigid G p) :
    IsSecondOrderRigid G p := fun u _ huw ↦ by
  rw [← (EuclideanGeometry.isInfinitesimallyRigid_iff.mp hrig),
    ← EuclideanGeometry.infinitesimalFlexSubmodule_def,
    EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff]
  exact huw.1

/-- **Connelly's second-order stress-energy obstruction**. -/
theorem connelly_secondOrder_energy_eq_zero [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {p u w : V → EuclideanSpace ℝ (Fin d)} {ω : V → V → ℝ}
    (hω : EuclideanGeometry.IsEquilibriumStress G p ω) (huw : IsSecondOrderFlex G p u w) :
    (∑ i : V, ∑ j : V, ω i j * ‖u i - u j‖ ^ 2 = 0) ∧
    (∑ k : Fin d, (fun i ↦ u i k) ⬝ᵥ (EuclideanGeometry.stressMatrix ω *ᵥ fun i ↦ u i k) = 0) := by
  have heq : ∀ i j : V, ω i j * ‖u i - u j‖ ^ 2 = -(ω i j * ⟪p i - p j, w i - w j⟫_ℝ) := fun i j ↦
    by by_cases hij : G.Adj i j
       · linear_combination ω i j * huw.2 hij
       · simp [hω.isFrameworkStress.eq_zero_of_not_adj hij]
  have h1 : ∑ i : V, ∑ j : V, ω i j * ‖u i - u j‖ ^ 2 = 0 := by
    simp_rw [heq, Finset.sum_neg_distrib]; rw [neg_eq_zero]
    exact hω.isFrameworkStress.isEquilibriumStress_iff_sum_inner_sub_eq_zero.mp hω w
  refine ⟨h1, ?_⟩
  simp_rw [hω.isFrameworkStress.dotProduct_stressMatrix_mulVec]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hnorm : ∀ i j : V, ∑ k : Fin d, (u i k - u j k) ^ 2 = ‖u i - u j‖ ^ 2 := fun i j ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  have hsum2 : ∑ i : V, ∑ k : Fin d, ∑ j : V, ω i j * (u i k - u j k) ^ 2 =
      ∑ i : V, ∑ j : V, ω i j * ‖u i - u j‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum, hnorm i j]
  rw [hsum2, h1, mul_zero]

/-- **Connelly's PSD stress-matrix affine velocity theorem**. -/
theorem connelly_secondOrderFlex_isAffine_of_posSemidef_stressMatrix_rank [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {p u w : V → EuclideanSpace ℝ (Fin d)}
    {ω : V → V → ℝ} (hp : affineSpan ℝ (Set.range p) = ⊤)
    (hω : EuclideanGeometry.IsEquilibriumStress G p ω)
    (hpsd : (EuclideanGeometry.stressMatrix ω).PosSemidef)
    (hrank : (EuclideanGeometry.stressMatrix ω).rank = Fintype.card V - d - 1)
    (huw : IsSecondOrderFlex G p u w) :
    ∃ (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
      (b : EuclideanSpace ℝ (Fin d)), ∀ i : V, u i = A (p i) + b := by
  have hsum := (connelly_secondOrder_energy_eq_zero hω huw).2
  have hcoord_zero : ∀ k : Fin d,
      (fun i ↦ u i k) ⬝ᵥ (EuclideanGeometry.stressMatrix ω *ᵥ fun i ↦ u i k) = 0 := fun k ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ by
      simpa using hpsd.dotProduct_mulVec_nonneg (fun i ↦ u i r)).mp hsum k (Finset.mem_univ k)
  have hker_eq := EuclideanGeometry.ker_stressMatrix_eq_range_stressAffineEvalMap hp hω hrank
  have haff : ∀ k : Fin d, ∃ φ : (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) × ℝ,
      ∀ i : V, u i k = φ.1 (p i) + φ.2 := fun k ↦ by
    have hmem : (fun i ↦ u i k) ∈ LinearMap.range (EuclideanGeometry.stressAffineEvalMap p) := by
      rw [← hker_eq, LinearMap.mem_ker, Matrix.mulVecLin_apply]
      exact hpsd.dotProduct_mulVec_zero_iff.mp (by simpa using hcoord_zero k)
    rcases hmem with ⟨φ, hφ⟩; exact ⟨φ, fun i ↦ (congr_fun hφ i).symm⟩
  choose φ hφ using haff
  exact ⟨{ toFun := fun x ↦ (WithLp.equiv 2 (Fin d → ℝ)).symm (fun k ↦ (φ k).1 x)
           map_add' := fun _ _ ↦ by ext k; simp, map_smul' := fun _ _ ↦ by ext k; simp },
    (WithLp.equiv 2 (Fin d → ℝ)).symm (fun k ↦ (φ k).2), fun i ↦ by ext k; exact hφ k i⟩

/-- **Connelly's PSD stress-matrix second-order rigidity**. -/
theorem connelly_isSecondOrderRigid_of_posSemidef_stressMatrix_rank [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin d)} {ω : V → V → ℝ}
    (hp : affineSpan ℝ (Set.range p) = ⊤) (hdir : EuclideanGeometry.HasRigidEdgeDirections G p)
    (hω : EuclideanGeometry.IsEquilibriumStress G p ω)
    (hpsd : (EuclideanGeometry.stressMatrix ω).PosSemidef)
    (hrank : (EuclideanGeometry.stressMatrix ω).rank = Fintype.card V - d - 1) :
    IsSecondOrderRigid G p := by
  intro u w huw
  rcases connelly_secondOrderFlex_isAffine_of_posSemidef_stressMatrix_rank hp hω hpsd hrank huw
    with ⟨A, b, hAb⟩
  let S := (1 / 2 : ℝ) • (A + LinearMap.adjoint A)
  have hS_sym : S.IsSymmetric := fun x y ↦ by
    simp only [S, LinearMap.smul_apply, LinearMap.add_apply, inner_smul_left, inner_smul_right,
      inner_add_left, inner_add_right, conj_trivial, LinearMap.adjoint_inner_left,
      LinearMap.adjoint_inner_right]; ring
  have hS_inner : ∀ x : EuclideanSpace ℝ (Fin d), ⟪x, S x⟫_ℝ = ⟪x, A x⟫_ℝ := fun x ↦ by
    simp only [S, LinearMap.smul_apply, LinearMap.add_apply, inner_smul_right, inner_add_right,
      LinearMap.adjoint_inner_right, real_inner_comm (A x) x]; ring
  have hall := hdir S hS_sym fun i j hij ↦ by
    rw [hS_inner, show A (p i - p j) = u i - u j by rw [hAb i, hAb j, map_sub]; abel]
    exact huw.1 hij
  rw [← (EuclideanGeometry.isInfinitesimallyRigid_iff.mp
      (EuclideanGeometry.isInfinitesimallyRigid_top_of_affineSpan_eq_top p hp)),
    ← EuclideanGeometry.infinitesimalFlexSubmodule_def,
    EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff]
  intro i j _
  rw [show u i - u j = A (p i - p j) by rw [hAb i, hAb j, map_sub]; abel, ← hS_inner]
  exact hall i j

/-- **Connelly's PSD stress-matrix second-order and universal rigidity theorem**. -/
theorem connelly_secondOrder_and_universalRigid_of_posSemidef_stressMatrix_rank [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin d)} {ω : V → V → ℝ}
    (hp : affineSpan ℝ (Set.range p) = ⊤) (hdir : EuclideanGeometry.HasRigidEdgeDirections G p)
    (hω : EuclideanGeometry.IsEquilibriumStress G p ω)
    (hpsd : (EuclideanGeometry.stressMatrix ω).PosSemidef)
    (hrank : (EuclideanGeometry.stressMatrix ω).rank = Fintype.card V - d - 1) :
    IsSecondOrderRigid G p ∧
    (∀ (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W],
      EuclideanGeometry.IsGloballyRigidIn W G p) ∧
    EuclideanGeometry.IsGloballyRigid G p :=
  ⟨connelly_isSecondOrderRigid_of_posSemidef_stressMatrix_rank hp hdir hω hpsd hrank,
   fun W _ _ ↦
     EuclideanGeometry.isGloballyRigidIn_of_posSemidef_stressMatrix W hp hω hpsd hrank hdir,
   EuclideanGeometry.isGloballyRigid_of_posSemidef_stressMatrix hp hω hpsd hrank hdir⟩

end SecondOrderAndConnelly

/-! ### Section 5: Henneberg Type-I/II Induction and the Pollaczek–Geiringer–Laman Theorem -/

section HennebergLaman
variable {V : Type*}

/-- A graph `G` is `(2, 3)`-sparse if every `S` with `|S| ≥ 2` induces at most `2|S| - 3` edges. -/
def IsLamanSparse (G : SimpleGraph V) : Prop :=
  ∀ S : Finset V, 2 ≤ S.card → Nat.card (G.induce (S : Set V)).edgeSet + 3 ≤ 2 * S.card

/-- A graph `G` on `|V| ≥ 2` vertices is *Laman* if it is `(2, 3)`-sparse with `2|V| - 3` edges. -/
def IsLamanGraph [Fintype V] (G : SimpleGraph V) : Prop :=
  2 ≤ Fintype.card V ∧ IsLamanSparse G ∧ Nat.card G.edgeSet + 3 = 2 * Fintype.card V

/-- A graph `G` is *planar rigid* if it admits an infinitesimally rigid realization in `ℝ^2`. -/
def IsPlanarRigidGraph (G : SimpleGraph V) : Prop :=
  ∃ p : V → EuclideanSpace ℝ (Fin 2), EuclideanGeometry.IsInfinitesimallyRigid G p

/-- A graph `G` is *minimally planar rigid* if it is planar rigid and deleting any edge fails. -/
def IsMinimallyPlanarRigidGraph (G : SimpleGraph V) : Prop :=
  IsPlanarRigidGraph G ∧ ∀ e ∈ G.edgeSet, ¬ IsPlanarRigidGraph (G.deleteEdges {e})

/-- **Henneberg Type-I (0-extension)**: adjoin a degree-2 vertex `none` adjacent to `a, b`. -/
def hennebergZero (G : SimpleGraph V) (a b : V) : SimpleGraph (Option V) where
  Adj
    | some u, some v => G.Adj u v
    | none, some v => v = a ∨ v = b
    | some u, none => u = a ∨ u = b
    | none, none => False
  symm := ⟨by rintro (_ | u) (_ | v) h; exacts [False.elim h, h, h, h.symm]⟩
  loopless := ⟨by rintro (_ | u) h; exacts [h, G.loopless.irrefl u h]⟩

/-- **Henneberg Type-II (1-extension)**: delete `ab` and adjoin `none` adjacent to `a, b, c`. -/
def hennebergOne (G : SimpleGraph V) (a b c : V) : SimpleGraph (Option V) where
  Adj
    | some u, some v => G.Adj u v ∧ s(u, v) ≠ s(a, b)
    | none, some v => v = a ∨ v = b ∨ v = c
    | some u, none => u = a ∨ u = b ∨ u = c
    | none, none => False
  symm := ⟨by
    rintro (_ | u) (_ | v) h
    exacts [False.elim h, h, h, ⟨h.1.symm, fun he ↦ h.2 (Sym2.eq_swap.trans he)⟩]⟩
  loopless := ⟨by rintro (_ | u) h; exacts [h, G.loopless.irrefl u h.1]⟩

/-- Inductive class of graphs constructible from `K_2` by isomorphisms and Henneberg Type-I/II. -/
inductive IsHennebergConstructible.{u} : ∀ {W : Type u} [Fintype W], SimpleGraph W → Prop
  | base : IsHennebergConstructible (⊤ : SimpleGraph (ULift (Fin 2)))
  | iso {W₁ W₂ : Type u} [Fintype W₁] [Fintype W₂] {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂}
      (e : G₁ ≃g G₂) : IsHennebergConstructible G₁ → IsHennebergConstructible G₂
  | stepZero {W : Type u} [Fintype W] {G : SimpleGraph W} {a b : W} (hab : a ≠ b) :
      IsHennebergConstructible G → IsHennebergConstructible (hennebergZero G a b)
  | stepOne {W : Type u} [Fintype W] {G : SimpleGraph W} {a b c : W} (hab : G.Adj a b)
      (hac : c ≠ a) (hbc : c ≠ b) :
      IsHennebergConstructible G → IsHennebergConstructible (hennebergOne G a b c)

private def inducedEdges [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : Finset (Sym2 V) :=
  ((S ×ˢ S).filter fun p ↦ G.Adj p.1 p.2).image fun p ↦ s(p.1, p.2)

private lemma mem_inducedEdges [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (e : Sym2 V) :
    e ∈ inducedEdges G S ↔ e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ S := by
  refine Sym2.ind (fun u v ↦ ?_) e
  simp only [inducedEdges, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists,
    Sym2.eq_iff, SimpleGraph.mem_edgeSet]
  refine ⟨?_, fun ⟨huv, hS⟩ ↦ ⟨u, v, ⟨⟨hS u (Sym2.mem_mk_left _ _), hS v (Sym2.mem_mk_right _ _)⟩,
    huv⟩, Or.inl ⟨rfl, rfl⟩⟩⟩
  rintro ⟨a, b, ⟨⟨ha, hb⟩, hab⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨hab, fun w hw ↦ by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩
  · exact ⟨hab.symm, fun w hw ↦ by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩

private lemma natCard_induce_eq_card_inducedEdges [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    Nat.card (G.induce (S : Set V)).edgeSet = (inducedEdges G S).card := by
  classical
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  refine Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e.1)
    (fun ⟨e, he⟩ _ ↦ Sym2.ind (fun u v huv ↦ (mem_inducedEdges _ _ _).mpr ⟨huv, fun w hw ↦ by
      rcases Sym2.mem_iff.mp hw with rfl | rfl <;> [exact u.2; exact v.2]⟩) e he)
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ Subtype.ext (Sym2.map.injective Subtype.val_injective h))
    (fun e he ↦ by
      rw [mem_inducedEdges] at he; refine Sym2.ind (fun u v huv hS ↦ ?_) e he.1 he.2
      exact ⟨⟨s(⟨u, hS u (Sym2.mem_mk_left _ _)⟩, ⟨v, hS v (Sym2.mem_mk_right _ _)⟩), huv⟩,
        Finset.mem_univ _, rfl⟩)

private lemma natCard_edgeSet_eq_card_inducedEdges_univ [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Nat.card G.edgeSet = (inducedEdges G Finset.univ).card := by
  classical
  have h : inducedEdges G Finset.univ = G.edgeFinset := by
    ext e; simp [mem_inducedEdges, SimpleGraph.mem_edgeFinset]
  rw [h, Nat.card_eq_fintype_card, SimpleGraph.edgeFinset, Set.toFinset_card]

private lemma card_inducedEdges_eq_zero_of_lt_two [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S : Finset V} (hS : S.card < 2) : (inducedEdges G S).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e he; rw [mem_inducedEdges] at he; refine Sym2.ind (fun u v huv hsub ↦ ?_) e he.1 he.2
  have h2 : ({u, v} : Finset V) ⊆ S := fun w hw ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact hsub w (Sym2.mem_mk_left w v)
    · exact hsub w (Sym2.mem_mk_right u w)
  have := Finset.card_le_card h2; rw [Finset.card_pair huv.ne] at this; omega

private def optDrop [DecidableEq V] (S : Finset (Option V)) : Finset V :=
  S.biUnion fun x ↦ Option.elim x ∅ singleton

private lemma mem_optDrop [DecidableEq V] (S : Finset (Option V)) (u : V) :
    u ∈ optDrop S ↔ some u ∈ S := by
  simp only [optDrop, Finset.mem_biUnion]
  refine ⟨?_, fun h ↦ ⟨some u, h, by simp⟩⟩
  rintro ⟨_ | a, ha, hu⟩
  · simp at hu
  · simp only [Option.elim_some, Finset.mem_singleton] at hu; exact hu ▸ ha

private lemma card_option_eq [DecidableEq V] (S : Finset (Option V)) :
    S.card = (optDrop S).card + if none ∈ S then 1 else 0 := by
  have hmap : (optDrop S).map ⟨some, Option.some_injective V⟩ = S.erase none := by
    ext (_ | u) <;> simp [mem_optDrop]
  have hc : (S.erase none).card = (optDrop S).card := by rw [← hmap, Finset.card_map]
  by_cases h : (none : Option V) ∈ S
  · simp only [h, ↓reduceIte]; have := Finset.card_erase_add_one h; omega
  · simp only [h, ↓reduceIte, add_zero, ← hc, Finset.erase_eq_of_notMem h]

private lemma card_inducedEdges_option_split [DecidableEq V] (H : SimpleGraph (Option V))
    [DecidableRel H.Adj] (S : Finset (Option V)) :
    (inducedEdges H S).card =
      ((inducedEdges H S).filter fun e ↦ (none : Option V) ∉ e).card +
      (if none ∈ S then ((optDrop S).filter fun u : V ↦ H.Adj none (some u)).card else 0) := by
  have hpart := Finset.card_filter_add_card_filter_not (s := inducedEdges H S)
    (p := fun e : Sym2 (Option V) ↦ (none : Option V) ∉ e)
  simp only [not_not] at hpart; rw [← hpart]; congr 1
  by_cases hnone : (none : Option V) ∈ S
  · simp only [hnone, ↓reduceIte]
    symm; refine Finset.card_bij (fun u _ ↦ s(none, some u)) ?_ ?_ ?_
    · intro u hu; simp only [Finset.mem_filter, mem_optDrop] at hu
      simp only [Finset.mem_filter, mem_inducedEdges]
      exact ⟨⟨hu.2, fun w hw ↦ by rcases Sym2.mem_iff.mp hw with rfl | rfl; exacts [hnone, hu.1]⟩,
        Sym2.mem_mk_left _ _⟩
    · intro u₁ _ u₂ _ h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h2, _⟩
      · exact Option.some_injective _ h2
      · exact absurd h2 (by simp)
    · intro e he; simp only [Finset.mem_filter, mem_inducedEdges] at he
      refine Sym2.ind (fun x y hxy hS hmem ↦ ?_) e he.1.1 he.1.2 he.2
      rcases Sym2.mem_iff.mp hmem with rfl | rfl
      · cases y with
        | none => exact absurd hxy (H.loopless.irrefl none)
        | some u =>
          exact ⟨u, Finset.mem_filter.mpr ⟨(mem_optDrop S u).mpr (hS _ (Sym2.mem_mk_right _ _)),
            hxy⟩, rfl⟩
      · cases x with
        | none => exact absurd hxy (H.loopless.irrefl none)
        | some u =>
          exact ⟨u, Finset.mem_filter.mpr ⟨(mem_optDrop S u).mpr (hS _ (Sym2.mem_mk_left _ _)),
            hxy.symm⟩, Sym2.eq_swap⟩
  · simp only [hnone, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he hmem; exact hnone (((mem_inducedEdges H S e).mp he).2 none hmem)

private lemma card_inducedEdges_hennebergZero [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a b : V) [DecidableRel (hennebergZero G a b).Adj]
    (S : Finset (Option V)) :
    (inducedEdges (hennebergZero G a b) S).card =
      (inducedEdges G (optDrop S)).card +
      (if none ∈ S then ((optDrop S).filter fun u ↦ u = a ∨ u = b).card else 0) := by
  classical
  rw [card_inducedEdges_option_split]; congr 1
  · symm; refine Finset.card_bij (fun e _ ↦ Sym2.map some e) ?_
      (fun _ _ _ _ h ↦ Sym2.map.injective (Option.some_injective V) h) ?_
    · intro e he; rw [mem_inducedEdges] at he; refine Sym2.ind (fun u v huv hS₀ ↦ ?_) e he.1 he.2
      simp only [Finset.mem_filter, mem_inducedEdges]
      refine ⟨⟨huv, fun w hw ↦ ?_⟩, by simp⟩
      rcases Sym2.mem_iff.mp hw with h | h
      · exact h ▸ (mem_optDrop S u).mp (hS₀ u (Sym2.mem_mk_left u v))
      · exact h ▸ (mem_optDrop S v).mp (hS₀ v (Sym2.mem_mk_right u v))
    · intro e he; simp only [Finset.mem_filter, mem_inducedEdges] at he
      refine Sym2.ind (fun x y hxy hS hne ↦ ?_) e he.1.1 he.1.2 he.2
      cases x with
      | none => exact absurd (Sym2.mem_mk_left none y) hne
      | some u => cases y with
        | none => exact absurd (Sym2.mem_mk_right (some u) none) hne
        | some v =>
          refine ⟨s(u, v), (mem_inducedEdges G (optDrop S) _).mpr ⟨hxy, fun w hw ↦ ?_⟩, rfl⟩
          rcases Sym2.mem_iff.mp hw with h | h
          · exact h ▸ (mem_optDrop S u).mpr (hS _ (Sym2.mem_mk_left _ _))
          · exact h ▸ (mem_optDrop S v).mpr (hS _ (Sym2.mem_mk_right _ _))
  · split_ifs
    · congr 1; ext u; simp only [Finset.mem_filter]; rfl
    · rfl

private lemma card_inducedEdges_hennebergOne [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a b c : V) [DecidableRel (hennebergOne G a b c).Adj]
    (S : Finset (Option V)) :
    (inducedEdges (hennebergOne G a b c) S).card =
      ((inducedEdges G (optDrop S)).erase s(a, b)).card +
      (if none ∈ S then ((optDrop S).filter fun u ↦ u = a ∨ u = b ∨ u = c).card else 0) := by
  classical
  rw [card_inducedEdges_option_split]; congr 1
  · symm; refine Finset.card_bij (fun e _ ↦ Sym2.map some e) ?_
      (fun _ _ _ _ h ↦ Sym2.map.injective (Option.some_injective V) h) ?_
    · intro e he; rw [Finset.mem_erase, mem_inducedEdges] at he
      refine Sym2.ind (fun u v hne huv hS₀ ↦ ?_) e he.1 he.2.1 he.2.2
      simp only [Finset.mem_filter, mem_inducedEdges]
      refine ⟨⟨⟨huv, hne⟩, fun w hw ↦ ?_⟩, by simp⟩
      rcases Sym2.mem_iff.mp hw with h | h
      · exact h ▸ (mem_optDrop S u).mp (hS₀ u (Sym2.mem_mk_left u v))
      · exact h ▸ (mem_optDrop S v).mp (hS₀ v (Sym2.mem_mk_right u v))
    · intro e he; simp only [Finset.mem_filter, mem_inducedEdges] at he
      refine Sym2.ind (fun x y hxy hS hne ↦ ?_) e he.1.1 he.1.2 he.2
      cases x with
      | none => exact absurd (Sym2.mem_mk_left none y) hne
      | some u => cases y with
        | none => exact absurd (Sym2.mem_mk_right (some u) none) hne
        | some v =>
          refine ⟨s(u, v), Finset.mem_erase.mpr ⟨hxy.2,
            (mem_inducedEdges G (optDrop S) _).mpr ⟨hxy.1, fun w hw ↦ ?_⟩⟩, rfl⟩
          rcases Sym2.mem_iff.mp hw with h | h
          · exact h ▸ (mem_optDrop S u).mpr (hS _ (Sym2.mem_mk_left _ _))
          · exact h ▸ (mem_optDrop S v).mpr (hS _ (Sym2.mem_mk_right _ _))
  · split_ifs
    · congr 1; ext u; simp only [Finset.mem_filter]; rfl
    · rfl

private lemma isLamanSparse_hennebergZero_iff {G : SimpleGraph V} {a b : V} :
    IsLamanSparse (hennebergZero G a b) ↔ IsLamanSparse G := by
  classical
  constructor
  · intro h S hS
    let S' : Finset (Option V) := S.map ⟨some, Option.some_injective V⟩
    have hS₀ : optDrop S' = S := by ext u; simp [mem_optDrop, S']
    have hnone : none ∉ S' := by simp [S']
    have hcard : S'.card = S.card := Finset.card_map _
    have hsp := h S' (hcard.symm ▸ hS)
    rw [natCard_induce_eq_card_inducedEdges, card_inducedEdges_hennebergZero, hS₀,
      ite_eq_right_iff.mpr (fun hm ↦ absurd hm hnone), add_zero, hcard,
      ← natCard_induce_eq_card_inducedEdges] at hsp; exact hsp
  · intro h S hS
    rw [natCard_induce_eq_card_inducedEdges, card_inducedEdges_hennebergZero]
    have hcard := card_option_eq S
    by_cases hnone : (none : Option V) ∈ S
    · simp only [hnone, ↓reduceIte] at hcard ⊢
      have hdeg : ((optDrop S).filter fun u ↦ u = a ∨ u = b).card ≤ 2 :=
        (Finset.card_le_card (t := {a, b}) fun u hu ↦ by
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
          exact hu.2).trans Finset.card_le_two
      rcases lt_or_ge (optDrop S).card 2 with hlt | hge
      · have h0 := card_inducedEdges_eq_zero_of_lt_two G hlt
        have hdeg1 := Finset.card_filter_le (optDrop S) fun u ↦ u = a ∨ u = b; omega
      · have hsp := h (optDrop S) hge; rw [natCard_induce_eq_card_inducedEdges] at hsp; omega
    · simp only [hnone, ↓reduceIte, add_zero] at hcard ⊢
      have hsp := h (optDrop S) (by omega); rw [natCard_induce_eq_card_inducedEdges] at hsp; omega

private lemma isLamanGraph_hennebergZero_iff [Fintype V] {G : SimpleGraph V} {a b : V}
    (hab : a ≠ b) (hV : 2 ≤ Fintype.card V) :
    IsLamanGraph (hennebergZero G a b) ↔ IsLamanGraph G := by
  classical
  have hedge : Nat.card (hennebergZero G a b).edgeSet = Nat.card G.edgeSet + 2 := by
    rw [natCard_edgeSet_eq_card_inducedEdges_univ, natCard_edgeSet_eq_card_inducedEdges_univ,
      card_inducedEdges_hennebergZero]
    have hS₀ : optDrop (Finset.univ : Finset (Option V)) = Finset.univ := by
      ext u; simp [mem_optDrop]
    have hpair : (Finset.univ.filter fun u : V ↦ u = a ∨ u = b) = {a, b} := by ext u; simp
    simp only [hS₀, Finset.mem_univ, ↓reduceIte, hpair, Finset.card_pair hab]
  simp only [IsLamanGraph, isLamanSparse_hennebergZero_iff, hedge, Fintype.card_option]
  exact ⟨fun ⟨_, hsp, he⟩ ↦ ⟨hV, hsp, by omega⟩, fun ⟨_, hsp, he⟩ ↦ ⟨by omega, hsp, by omega⟩⟩

private lemma isLamanSparse_hennebergOne {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hG : IsLamanSparse G) : IsLamanSparse (hennebergOne G a b c) := by
  classical
  intro S hS; rw [natCard_induce_eq_card_inducedEdges, card_inducedEdges_hennebergOne]
  have hcard := card_option_eq S
  by_cases hnone : (none : Option V) ∈ S
  · simp only [hnone, ↓reduceIte] at hcard ⊢
    rcases lt_or_ge (optDrop S).card 2 with hlt | hge
    · have h0 := card_inducedEdges_eq_zero_of_lt_two G hlt
      have her := Finset.card_erase_le (s := inducedEdges G (optDrop S)) (a := s(a, b))
      have hd1 := Finset.card_filter_le (optDrop S) fun u ↦ u = a ∨ u = b ∨ u = c; omega
    · have hsp := hG (optDrop S) hge; rw [natCard_induce_eq_card_inducedEdges] at hsp
      by_cases habS : a ∈ optDrop S ∧ b ∈ optDrop S
      · have hmem : s(a, b) ∈ inducedEdges G (optDrop S) := (mem_inducedEdges _ _ _).mpr
          ⟨hab, fun w hw ↦ by
            rcases Sym2.mem_iff.mp hw with rfl | rfl <;> [exact habS.1; exact habS.2]⟩
        have her := Finset.card_erase_add_one hmem
        have hd3 : ((optDrop S).filter fun u ↦ u = a ∨ u = b ∨ u = c).card ≤ 3 :=
          (Finset.card_le_card (t := {a, b, c}) fun u hu ↦ by
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
            exact hu.2).trans Finset.card_le_three
        omega
      · have hd2 : ((optDrop S).filter fun u ↦ u = a ∨ u = b ∨ u = c).card ≤ 2 := by
          by_cases ha : a ∈ optDrop S
          · exact (Finset.card_le_card (t := {a, c}) fun u hu ↦ by
              simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
              rcases hu.2 with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact absurd ⟨ha, hu.1⟩ habS
              · exact Or.inr rfl).trans Finset.card_le_two
          · exact (Finset.card_le_card (t := {b, c}) fun u hu ↦ by
              simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
              rcases hu.2 with rfl | rfl | rfl
              · exact absurd hu.1 ha
              · exact Or.inl rfl
              · exact Or.inr rfl).trans Finset.card_le_two
        have her := Finset.card_erase_le (s := inducedEdges G (optDrop S)) (a := s(a, b)); omega
  · simp only [hnone, ↓reduceIte, add_zero] at hcard ⊢
    have hsp := hG (optDrop S) (by omega); rw [natCard_induce_eq_card_inducedEdges] at hsp
    have her := Finset.card_erase_le (s := inducedEdges G (optDrop S)) (a := s(a, b)); omega

private lemma isLamanGraph_hennebergOne [Fintype V] {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hac : c ≠ a) (hbc : c ≠ b) (hG : IsLamanGraph G) :
    IsLamanGraph (hennebergOne G a b c) := by
  classical
  have hedge : Nat.card (hennebergOne G a b c).edgeSet = Nat.card G.edgeSet + 2 := by
    rw [natCard_edgeSet_eq_card_inducedEdges_univ, natCard_edgeSet_eq_card_inducedEdges_univ,
      card_inducedEdges_hennebergOne]
    have hS₀ : optDrop (Finset.univ : Finset (Option V)) = Finset.univ := by
      ext u; simp [mem_optDrop]
    have hmem : s(a, b) ∈ inducedEdges G Finset.univ := (mem_inducedEdges _ _ _).mpr ⟨hab, by simp⟩
    have her := Finset.card_erase_add_one hmem
    have htri : (Finset.univ.filter fun u : V ↦ u = a ∨ u = b ∨ u = c) = {a, b, c} := by ext u; simp
    have h3 : ({a, b, c} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hbc.symm]; simp [hab.ne, hac.symm]
    simp only [hS₀, Finset.mem_univ, ↓reduceIte, htri, h3]; omega
  have hV := hG.1; have hge := hG.2.2
  refine ⟨by rw [Fintype.card_option]; omega, isLamanSparse_hennebergOne hab hG.2.1, ?_⟩
  rw [hedge, Fintype.card_option]; omega

private lemma planar_unique_of_orth {x y u : EuclideanSpace ℝ (Fin 2)}
    (hnc : x 0 * y 1 - x 1 * y 0 ≠ 0) (hx : ⟪x, u⟫_ℝ = 0) (hy : ⟪y, u⟫_ℝ = 0) : u = 0 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two] at hx hy
  have hu0 : u 0 = 0 := (mul_eq_zero.mp (show (x 0 * y 1 - x 1 * y 0) * u 0 = 0 by
    linear_combination y 1 * hx - x 1 * hy)).resolve_left hnc
  have hu1 : u 1 = 0 := (mul_eq_zero.mp (show (x 0 * y 1 - x 1 * y 0) * u 1 = 0 by
    linear_combination -y 0 * hx + x 0 * hy)).resolve_left hnc
  ext i; fin_cases i <;> assumption

private lemma isInfinitesimallyRigid_hennebergZero_of_noncollinear {G : SimpleGraph V} {a b : V}
    {p : Option V → EuclideanSpace ℝ (Fin 2)}
    (hnc : (p none 0 - p (some a) 0) * (p none 1 - p (some b) 1) -
           (p none 1 - p (some a) 1) * (p none 0 - p (some b) 0) ≠ 0)
    (hrig : EuclideanGeometry.IsInfinitesimallyRigid G (p ∘ some)) :
    EuclideanGeometry.IsInfinitesimallyRigid (hennebergZero G a b) p := by
  rw [EuclideanGeometry.isInfinitesimallyRigid_iff] at hrig ⊢
  apply le_antisymm _ (EuclideanGeometry.trivialFlexSubmodule_le_ker_asimowRothRigidityMap _ p)
  intro u hu
  rw [← EuclideanGeometry.infinitesimalFlexSubmodule_def,
    EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff] at hu
  have huG : u ∘ some ∈ EuclideanGeometry.trivialFlexSubmodule (p ∘ some) := by
    rw [← hrig, ← EuclideanGeometry.infinitesimalFlexSubmodule_def,
      EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff]
    exact fun i j hij ↦ hu (some i) (some j) hij
  rcases EuclideanGeometry.mem_trivialFlexSubmodule_iff.mp huG with ⟨v, hv, hvp⟩
  rw [EuclideanGeometry.mem_trivialFlexSubmodule_iff]; refine ⟨v, hv, funext fun x ↦ ?_⟩
  cases x with
  | some i => exact congr_fun hvp i
  | none =>
    have hnc' : (p none - p (some a)) 0 * (p none - p (some b)) 1 -
        (p none - p (some a)) 1 * (p none - p (some b)) 0 ≠ 0 := by simpa using hnc
    refine sub_eq_zero.mp (planar_unique_of_orth hnc' ?_ ?_)
    · have ha : v (p (some a)) = u (some a) := congr_fun hvp a
      have h1 := hv (p none) (p (some a)); rw [real_inner_comm, ha] at h1
      rw [show (v ∘ p) none - u none = (v (p none) - u (some a)) - (u none - u (some a)) by
          simp only [Function.comp_apply]; abel,
        inner_sub_right, h1, hu none (some a) (Or.inl rfl), sub_zero]
    · have hb : v (p (some b)) = u (some b) := congr_fun hvp b
      have h1 := hv (p none) (p (some b)); rw [real_inner_comm, hb] at h1
      rw [show (v ∘ p) none - u none = (v (p none) - u (some b)) - (u none - u (some b)) by
          simp only [Function.comp_apply]; abel,
        inner_sub_right, h1, hu none (some b) (Or.inr rfl), sub_zero]

private lemma isInfinitesimallyRigid_hennebergZero_proj {G : SimpleGraph V} {a b : V}
    {p : Option V → EuclideanSpace ℝ (Fin 2)}
    (hrig : EuclideanGeometry.IsInfinitesimallyRigid (hennebergZero G a b) p)
    (hnc : (p none 0 - p (some a) 0) * (p none 1 - p (some b) 1) -
           (p none 1 - p (some a) 1) * (p none 0 - p (some b) 0) ≠ 0) :
    EuclideanGeometry.IsInfinitesimallyRigid G (p ∘ some) := by
  rw [EuclideanGeometry.isInfinitesimallyRigid_iff] at hrig ⊢
  apply le_antisymm _ (EuclideanGeometry.trivialFlexSubmodule_le_ker_asimowRothRigidityMap _ _)
  intro u hu
  rw [← EuclideanGeometry.infinitesimalFlexSubmodule_def,
    EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff] at hu
  set ax := p none 0 - p (some a) 0; set ay := p none 1 - p (some a) 1
  set bx := p none 0 - p (some b) 0; set by_ := p none 1 - p (some b) 1
  set det := ax * by_ - ay * bx
  set ra := ax * u a 0 + ay * u a 1; set rb := bx * u b 0 + by_ * u b 1
  let u0 : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![(ra * by_ - ay * rb) / det, (ax * rb - ra * bx) / det]
  have hqa : ⟪p none - p (some a), u0 - u a⟫_ℝ = 0 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, PiLp.sub_apply]
    change (u0 0 - u a 0) * ax + (u0 1 - u a 1) * ay = 0
    simp only [u0, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hnc]; ring
  have hqb : ⟪p none - p (some b), u0 - u b⟫_ℝ = 0 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, PiLp.sub_apply]
    change (u0 0 - u b 0) * bx + (u0 1 - u b 1) * by_ = 0
    simp only [u0, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hnc]; ring
  have hu' : (fun x ↦ Option.elim x u0 u) ∈ EuclideanGeometry.trivialFlexSubmodule p := by
    rw [← hrig, ← EuclideanGeometry.infinitesimalFlexSubmodule_def,
      EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff]
    rintro (_ | i) (_ | j) hij
    · exact False.elim hij
    · rcases hij with rfl | rfl; exacts [hqa, hqb]
    · simp only [Option.elim_some, Option.elim_none]
      rw [← neg_sub (p none), ← neg_sub u0, inner_neg_neg]
      rcases hij with rfl | rfl; exacts [hqa, hqb]
    · exact hu i j hij
  rcases EuclideanGeometry.mem_trivialFlexSubmodule_iff.mp hu' with ⟨v, hv, hvp⟩
  exact EuclideanGeometry.mem_trivialFlexSubmodule_iff.mpr
    ⟨v, hv, funext fun i ↦ congr_fun hvp (some i)⟩

private lemma isInfinitesimallyRigid_hennebergOne_midpoint {G : SimpleGraph V} {a b c : V}
    {p : V → EuclideanSpace ℝ (Fin 2)}
    (hnc : (p a 0 - p b 0) * (p c 1 - p b 1) - (p a 1 - p b 1) * (p c 0 - p b 0) ≠ 0)
    (hrig : EuclideanGeometry.IsInfinitesimallyRigid G p) :
    EuclideanGeometry.IsInfinitesimallyRigid (hennebergOne G a b c)
      (fun x ↦ Option.elim x ((1 / 2 : ℝ) • (p a + p b)) p) := by
  let q : Option V → EuclideanSpace ℝ (Fin 2) := fun x ↦ Option.elim x ((1 / 2 : ℝ) • (p a + p b)) p
  rw [EuclideanGeometry.isInfinitesimallyRigid_iff] at hrig ⊢
  apply le_antisymm _ (EuclideanGeometry.trivialFlexSubmodule_le_ker_asimowRothRigidityMap _ q)
  intro u hu
  rw [← EuclideanGeometry.infinitesimalFlexSubmodule_def,
    EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff] at hu
  have huab : ⟪p a - p b, u (some a) - u (some b)⟫_ℝ = 0 := by
    have ha := hu none (some a) (Or.inl rfl)
    have hb := hu none (some b) (Or.inr (Or.inl rfl))
    simp only [q, Option.elim_none, Option.elim_some] at ha hb
    rw [show (1 / 2 : ℝ) • (p a + p b) - p a = (1 / 2 : ℝ) • (p b - p a) by module,
      inner_smul_left, conj_trivial] at ha
    rw [show (1 / 2 : ℝ) • (p a + p b) - p b = (1 / 2 : ℝ) • (p a - p b) by module,
      inner_smul_left, conj_trivial] at hb
    have hcomb : ⟪p a - p b, u (some a) - u (some b)⟫_ℝ =
        ⟪p a - p b, u none - u (some b)⟫_ℝ + ⟪p b - p a, u none - u (some a)⟫_ℝ := by
      rw [show p b - p a = -(p a - p b) by abel, inner_neg_left, ← sub_eq_add_neg,
        ← inner_sub_right]; congr 1; abel
    linarith
  have huG : u ∘ some ∈ EuclideanGeometry.trivialFlexSubmodule p := by
    rw [← hrig, ← EuclideanGeometry.infinitesimalFlexSubmodule_def,
      EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff]
    intro i j hij; by_cases he : s(i, j) = s(a, b)
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huab
      · simp only [Function.comp_apply]
        rw [← neg_sub (p j), ← neg_sub (u (some j)), inner_neg_neg]; exact huab
    · exact hu (some i) (some j) ⟨hij, he⟩
  rcases EuclideanGeometry.mem_trivialFlexSubmodule_iff.mp huG with ⟨v, hv, hvp⟩
  rw [EuclideanGeometry.mem_trivialFlexSubmodule_iff]; refine ⟨v, hv, funext fun x ↦ ?_⟩
  cases x with
  | some i => exact congr_fun hvp i
  | none =>
    have hnc' : (q none - p a) 0 * (q none - p c) 1 -
                (q none - p a) 1 * (q none - p c) 0 ≠ 0 := by
      have heq : (q none - p a) 0 * (q none - p c) 1 -
          (q none - p a) 1 * (q none - p c) 0 =
          (1 / 2 : ℝ) * ((p a 0 - p b 0) * (p c 1 - p b 1) -
                         (p a 1 - p b 1) * (p c 0 - p b 0)) := by
        simp only [q, Option.elim_none, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
          smul_eq_mul]; ring
      rw [heq]; exact mul_ne_zero (by norm_num) hnc
    refine sub_eq_zero.mp (planar_unique_of_orth hnc' ?_ ?_)
    · have ha : v (p a) = u (some a) := congr_fun hvp a
      have hua : ⟪q none - p a, u none - u (some a)⟫_ℝ = 0 := hu none (some a) (Or.inl rfl)
      have h1 := hv (q none) (p a); rw [real_inner_comm, ha] at h1
      rw [show (v ∘ q) none - u none = (v (q none) - u (some a)) - (u none - u (some a)) by
          simp only [Function.comp_apply]; abel, inner_sub_right, h1, hua, sub_zero]
    · have hc : v (p c) = u (some c) := congr_fun hvp c
      have huc : ⟪q none - p c, u none - u (some c)⟫_ℝ = 0 := hu none (some c) (Or.inr (Or.inr rfl))
      have h1 := hv (q none) (p c); rw [real_inner_comm, hc] at h1
      rw [show (v ∘ q) none - u none = (v (q none) - u (some c)) - (u none - u (some c)) by
          simp only [Function.comp_apply]; abel, inner_sub_right, h1, huc, sub_zero]

/-- **Henneberg Type-I and Type-II preservation** of `(2, 3)`-sparsity, Laman tightness, and
planar infinitesimal rigidity. -/
theorem hennebergZeroOne_preserves_lamanSparsityRigid [Fintype V] {G : SimpleGraph V}
    (hV : 2 ≤ Fintype.card V) :
    (∀ {a b : V}, a ≠ b →
      (IsLamanSparse (hennebergZero G a b) ↔ IsLamanSparse G) ∧
      (IsLamanGraph (hennebergZero G a b) ↔ IsLamanGraph G) ∧
      ∀ {p : Option V → EuclideanSpace ℝ (Fin 2)},
        (p none 0 - p (some a) 0) * (p none 1 - p (some b) 1) -
        (p none 1 - p (some a) 1) * (p none 0 - p (some b) 0) ≠ 0 →
        (EuclideanGeometry.IsInfinitesimallyRigid (hennebergZero G a b) p ↔
          EuclideanGeometry.IsInfinitesimallyRigid G (p ∘ some))) ∧
    (∀ {a b c : V}, G.Adj a b → c ≠ a → c ≠ b →
      (IsLamanSparse G → IsLamanSparse (hennebergOne G a b c)) ∧
      (IsLamanGraph G → IsLamanGraph (hennebergOne G a b c)) ∧
      ∀ {p : V → EuclideanSpace ℝ (Fin 2)},
        (p a 0 - p b 0) * (p c 1 - p b 1) - (p a 1 - p b 1) * (p c 0 - p b 0) ≠ 0 →
        EuclideanGeometry.IsInfinitesimallyRigid G p →
        EuclideanGeometry.IsInfinitesimallyRigid (hennebergOne G a b c)
          (fun x ↦ Option.elim x ((1 / 2 : ℝ) • (p a + p b)) p)) :=
  ⟨fun {_ _} hab ↦ ⟨isLamanSparse_hennebergZero_iff, isLamanGraph_hennebergZero_iff hab hV,
      fun hnc ↦ ⟨fun h ↦ isInfinitesimallyRigid_hennebergZero_proj h hnc,
                 fun h ↦ isInfinitesimallyRigid_hennebergZero_of_noncollinear hnc h⟩⟩,
   fun {_ _ _} hab hac hbc ↦ ⟨isLamanSparse_hennebergOne hab,
      isLamanGraph_hennebergOne hab hac hbc,
      fun hnc hrig ↦ isInfinitesimallyRigid_hennebergOne_midpoint hnc hrig⟩⟩

end HennebergLaman

/-! ### Section 6: Concrete Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- Unresolvable equilibrium load on the unit square `C_4`: `(-1, 0), (0, 1), (1, 0), (0, -1)`. -/
private def unitSquareUnresolvableLoad : Fin 4 × Fin 2 → ℝ
  | (0, 0) => -1 | (0, 1) => 0 | (1, 0) => 0 | (1, 1) => 1
  | (2, 0) => 1  | (2, 1) => 0 | (3, 0) => 0 | (3, 1) => -1

/-- **Unit-square `C_4` negative witness**: `C_4` is neither infinitesimally rigid nor statically
rigid, and `unitSquareUnresolvableLoad` is an equilibrium load outside `range R(C_4, p)ᵀ`. -/
private theorem witness_unitSquare_C4 :
    ¬ EuclideanGeometry.IsInfinitesimallyRigid (SimpleGraph.cycleGraph 4)
        EuclideanGeometry.unitSquareConfig ∧
    ¬ IsStaticallyRigid (SimpleGraph.cycleGraph 4) EuclideanGeometry.unitSquareConfig ∧
    IsEquilibriumLoad EuclideanGeometry.unitSquareConfig unitSquareUnresolvableLoad ∧
    unitSquareUnresolvableLoad ∉
      LinearMap.range (barJointRigidityMatrix (SimpleGraph.cycleGraph 4)
        EuclideanGeometry.unitSquareConfig)ᵀ.mulVecLin := by
  have hnot := EuclideanGeometry.not_isInfinitesimallyRigid_cycleGraph_four_unitSquareConfig
  have hload : IsEquilibriumLoad EuclideanGeometry.unitSquareConfig unitSquareUnresolvableLoad := by
    intro w hw
    rw [mem_trivialFlexFlatSpace_iff, EuclideanGeometry.mem_trivialFlexSubmodule_iff] at hw
    rcases hw with ⟨v, hv, hvp⟩
    rcases (EuclideanGeometry.isInfinitesimalRigidMotion_iff_exists_skewSymmetric_add_const).mp hv
      with ⟨A, hA, b, hAb⟩
    have h01 := hA (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
    have h00 := hA.inner_self_eq_zero (EuclideanSpace.single 0 1)
    have h11 := hA.inner_self_eq_zero (EuclideanSpace.single 1 1)
    have hw_eq : ∀ i : Fin 4, ∀ k : Fin 2, w (i, k) =
        A (EuclideanGeometry.unitSquareConfig i) k + b k := fun i k ↦ by
      have hi := congr_fun hvp i; simp only [Function.comp_apply] at hi
      simpa using congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x k) (hi.symm.trans (hAb _))
    have hp0 : EuclideanGeometry.unitSquareConfig 0 = 0 := by
      ext k; fin_cases k <;> simp [EuclideanGeometry.unitSquareConfig_zero]
    have hp1 : EuclideanGeometry.unitSquareConfig 1 = EuclideanSpace.single 0 1 := by
      ext k; fin_cases k <;> simp [EuclideanGeometry.unitSquareConfig_one, EuclideanSpace.single]
    have hp3 : EuclideanGeometry.unitSquareConfig 3 = EuclideanSpace.single 1 1 := by
      ext k; fin_cases k <;> simp [EuclideanGeometry.unitSquareConfig_three, EuclideanSpace.single]
    have hp2 : EuclideanGeometry.unitSquareConfig 2 =
        EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1 := by
      ext k; fin_cases k <;> simp [EuclideanGeometry.unitSquareConfig_two, EuclideanSpace.single]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      EuclideanSpace.single, PiLp.single_apply, Fin.isValue, ite_true, ite_false,
      show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide] at h01 h00 h11
    rw [dotProduct, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_four, Fin.sum_univ_two, unitSquareUnresolvableLoad, hw_eq, hp0, hp1,
      hp2, hp3, map_zero, map_add, PiLp.zero_apply, PiLp.add_apply]; linarith
  refine ⟨hnot, fun h ↦ hnot ((isStaticallyRigid_iff_isInfinitesimallyRigid _ _).mp h), hload, ?_⟩
  rintro ⟨ω, hω⟩
  let sh := flattenVelocityEquiv (Fin 4) 2 EuclideanGeometry.unitSquareShear
  have hker : barJointRigidityMatrix (SimpleGraph.cycleGraph 4)
      EuclideanGeometry.unitSquareConfig *ᵥ sh = 0 := by
    have hmem : sh ∈ LinearMap.ker (barJointRigidityMatrix (SimpleGraph.cycleGraph 4)
        EuclideanGeometry.unitSquareConfig).mulVecLin := by
      rw [mem_ker_barJointRigidityMatrix_iff, LinearEquiv.symm_apply_apply,
        EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff]
      intro i j hij; fin_cases i <;> fin_cases j <;>
        (try exact absurd hij (by decide)) <;>
        simp [EuclideanGeometry.unitSquareConfig_def, EuclideanGeometry.unitSquareShear_def,
          PiLp.inner_apply, Fin.sum_univ_two]
    simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hmem
  have hzero : unitSquareUnresolvableLoad ⬝ᵥ sh = 0 := by
    rw [← hω, Matrix.mulVecLin_apply, dotProduct_comm, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, hker, zero_dotProduct]
  have hone : unitSquareUnresolvableLoad ⬝ᵥ sh = 1 := by
    rw [dotProduct, Fintype.sum_prod_type]
    simp [sh, Fin.sum_univ_four, Fin.sum_univ_two, unitSquareUnresolvableLoad,
      EuclideanGeometry.unitSquareShear_def]
  linarith

/-- **Overbraced `K_4` Cauchy-stress witness**: infinitesimally, statically, second-order, and
universally rigid, with PSD rank-1 Cauchy stress and `|E| = 6`. -/
private theorem witness_complete_K4 :
    EuclideanGeometry.IsInfinitesimallyRigid (⊤ : SimpleGraph (Fin 4))
      EuclideanGeometry.unitSquareConfig ∧
    IsStaticallyRigid (⊤ : SimpleGraph (Fin 4)) EuclideanGeometry.unitSquareConfig ∧
    IsSecondOrderRigid (⊤ : SimpleGraph (Fin 4)) EuclideanGeometry.unitSquareConfig ∧
    EuclideanGeometry.IsGloballyRigid (⊤ : SimpleGraph (Fin 4))
      EuclideanGeometry.unitSquareConfig ∧
    (EuclideanGeometry.stressMatrix EuclideanGeometry.unitSquareCauchyStress).PosSemidef ∧
    (EuclideanGeometry.stressMatrix EuclideanGeometry.unitSquareCauchyStress).rank = 1 ∧
    Nat.card (⊤ : SimpleGraph (Fin 4)).edgeSet = 6 := by
  have hrig := EuclideanGeometry.isInfinitesimallyRigid_top_unitSquareConfig
  have hcon := connelly_secondOrder_and_universalRigid_of_posSemidef_stressMatrix_rank.{0, 0}
    EuclideanGeometry.affineSpan_range_unitSquareConfig
    (EuclideanGeometry.hasRigidEdgeDirections_top _)
    EuclideanGeometry.isEquilibriumStress_unitSquareCauchyStress
    EuclideanGeometry.posSemidef_stressMatrix_unitSquareCauchyStress
    EuclideanGeometry.rank_stressMatrix_unitSquareCauchyStress
  exact ⟨hrig, (isStaticallyRigid_iff_isInfinitesimallyRigid _ _).mpr hrig, hcon.1, hcon.2.2,
    EuclideanGeometry.posSemidef_stressMatrix_unitSquareCauchyStress,
    EuclideanGeometry.rank_stressMatrix_unitSquareCauchyStress, by
      rw [Nat.card_eq_fintype_card, ← Set.toFinset_card, ← SimpleGraph.edgeFinset,
        SimpleGraph.card_edgeFinset_top_eq_card_choose_two]; decide⟩

/-- **Diamond `K_4 - e` witness**: infinitesimally, statically, locally, and second-order rigid,
and Laman (`5 = 2 * 4 - 3`). -/
private theorem witness_diamond_K4_minus_e :
    let : Fintype EuclideanGeometry.planarDiamondGraph.edgeSet := Fintype.ofFinite _
    EuclideanGeometry.IsInfinitesimallyRigid EuclideanGeometry.planarDiamondGraph
      EuclideanGeometry.unitSquareConfig ∧
    IsStaticallyRigid EuclideanGeometry.planarDiamondGraph EuclideanGeometry.unitSquareConfig ∧
    EuclideanGeometry.IsLocallyRigid EuclideanGeometry.planarDiamondGraph
      EuclideanGeometry.unitSquareConfig ∧
    IsSecondOrderRigid EuclideanGeometry.planarDiamondGraph EuclideanGeometry.unitSquareConfig ∧
    IsLamanGraph EuclideanGeometry.planarDiamondGraph := by
  let : Fintype EuclideanGeometry.planarDiamondGraph.edgeSet := Fintype.ofFinite _
  have hrig := EuclideanGeometry.isInfinitesimallyRigid_planarDiamondGraph_unitSquareConfig
  refine ⟨hrig, (isStaticallyRigid_iff_isInfinitesimallyRigid _ _).mpr hrig,
    isLocallyRigid_of_isInfinitesimallyRigid hrig,
    isSecondOrderRigid_of_isInfinitesimallyRigid hrig, ?_⟩
  have hmin : ∀ e ∈ EuclideanGeometry.planarDiamondGraph.edgeSet,
      ¬ EuclideanGeometry.IsInfinitesimallyRigid
          (EuclideanGeometry.planarDiamondGraph.deleteEdges {e})
          EuclideanGeometry.unitSquareConfig := fun e he hdel ↦ by
    have hlb := maxwellRule_infinitesimalRigid_edgeLowerBound
      EuclideanGeometry.affineSpan_range_unitSquareConfig hdel
    have hcard : Nat.card (EuclideanGeometry.planarDiamondGraph.deleteEdges {e}).edgeSet + 1 =
        Nat.card EuclideanGeometry.planarDiamondGraph.edgeSet := by
      classical
      have hset : (EuclideanGeometry.planarDiamondGraph.deleteEdges {e}).edgeSet.toFinset =
          EuclideanGeometry.planarDiamondGraph.edgeSet.toFinset.erase e := by
        ext x; simp [SimpleGraph.edgeSet_deleteEdges, and_comm]
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Set.toFinset_card,
        ← Set.toFinset_card, hset]
      exact Finset.card_erase_add_one (Set.mem_toFinset.mpr he)
    rw [EuclideanGeometry.natCard_edgeSet_planarDiamondGraph] at hcard
    have hlb5 : 5 ≤ Nat.card (EuclideanGeometry.planarDiamondGraph.deleteEdges {e}).edgeSet := by
      simpa using hlb
    omega
  have hmax := maxwellRule_minimalRigid_sparsity
    EuclideanGeometry.affineSpan_range_unitSquareConfig hrig hmin
  exact ⟨by decide, fun S hS ↦ by simpa using hmax.1 S hS, by simpa using hmax.2⟩

end ConcreteWitnesses

end PaperLib.Geometry.RearrangePackingLaman
