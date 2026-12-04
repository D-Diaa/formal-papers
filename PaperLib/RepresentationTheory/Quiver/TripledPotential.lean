module

public import PaperLib.AlgebraicGeometry.DonaldsonThomas.WallCrossing
public import PaperLib.RepresentationTheory.Quiver.RepresentationSpace
public import TauCeti.Algebra.Homology.Ginzburg.ThreeDimensional
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Map
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Rescale
public import TauCeti.RepresentationTheory.Quiver.Preprojective.MomentMap

/-!
# Linear Potential Traces, Block Extensions, Torus Scaling, and Tripled Quiver Potentials

Let `k` be a commutative ring, `Q` a quiver, and `V : Q → Type*` a family of $k$-modules.
Building on `PaperLib.RepresentationTheory.Quiver.RepresentationSpace`,
`TauCeti.Algebra.Homology.Ginzburg.ThreeDimensional`,
`TauCeti.RepresentationTheory.Quiver.PathAlgebra.Rescale`, and
`TauCeti.RepresentationTheory.Quiver.Preprojective.MomentMap`, this module develops:

1. **Linear potential trace functionals (`TauCeti.RepSpace.totalPathTrace`,
   `TauCeti.RepSpace.potentialTrace`)**: the $k$-linear trace map
   $\mathrm{Tr}_W(x) = x.\mathrm{potentialTrace}(W) : kQ \to_k k$ extending closed-cycle traces
   by $0$ on non-closed paths, together with $\mathrm{GL}_k(V)$-gauge invariance, isomorphism
   invariance, cyclic commutator invariance $\mathrm{Tr}_{uv}(x) = \mathrm{Tr}_{vu}(x)$, and
   direct-sum additivity.
2. **Block-upper-triangular extension representations (`TauCeti.RepSpace.blockExt`)**: upper
   triangular extensions of representations by off-diagonal arrow maps
   `ext : ∀ i j : Q, (i ⟶ j) → (V₂ i →ₗ[k] V₁ j)`, diagonal block path evaluation, and
   additivity of both `cycleTrace` and `potentialTrace`.
3. **Arrow-scaling torus action and fixed-locus vanishing (`TauCeti.RepSpace.scaleArrows`,
   `TauCeti.PathAlgebra.scaleArrowsAlgHom`)**: the multiplicative arrow-rescaling action on
   `RepSpace k Q V` and `pathAlgebra k Q`, gauge commutativity, trace intertwining, homogeneous
   scaling, and fixed-point vanishing when every `t a - 1` is a unit.
4. **Ginzburg's canonical tripled potential (`TauCeti.tripledPotential`)**: the potential
   $\widetilde{W} = \sum_{i \in Q_0} t_i \rho_i \in k\widetilde{Q}$ on the Ginzburg quiver, its
   explicit arrow expansion, its cyclic derivatives along loops, original arrows, and reverse
   arrows, the moment-map trace pairing
   $\mathrm{Tr}_{\widetilde{W}}(x) = \sum_v \mathrm{tr}(x_{t_v} \circ \mu_v(x))$, deformed torus
   invariance, the canonical `k`-algebra isomorphism between `k(GinzburgQuiver OneLoop)` and
   `k(ThreeLoopQuiver)` carrying `tripledPotential` to `calabiYauCubicPotential`, and
   `[Nontrivial]` witnesses over `ℚ`.

## Main declarations

* `TauCeti.RepSpace.totalPathTrace`, `TauCeti.RepSpace.potentialTrace`,
  `TauCeti.RepSpace.potentialTrace_smul`, `TauCeti.RepSpace.potentialTrace_mul_comm`,
  `TauCeti.RepSpace.potentialTrace_commutator_eq_zero`, `TauCeti.RepSpace.potentialTrace_prod`:
  linear potential trace functional and its invariance and additivity laws.
* `TauCeti.RepSpace.blockExt`, `TauCeti.RepSpace.evalPath_blockExt`,
  `TauCeti.RepSpace.cycleTrace_blockExt`, `TauCeti.RepSpace.potentialTrace_blockExt`:
  block-upper-triangular extension representations and potential trace additivity.
* `TauCeti.RepSpace.scaleArrows`, `TauCeti.PathAlgebra.scaleArrowsAlgHom`,
  `TauCeti.RepSpace.smul_scaleArrows`, `TauCeti.RepSpace.potentialTrace_scaleArrows`,
  `TauCeti.RepSpace.scaleArrows_eq_self_iff`: arrow-scaling torus action, trace intertwining,
  and fixed-point vanishing.
* `TauCeti.tripledPotential`, `TauCeti.tripledPotential_eq_sum_arrows`,
  `TauCeti.cyclicDerivative_loop_tripledPotential`,
  `TauCeti.cyclicDerivative_double_inl_tripledPotential`,
  `TauCeti.cyclicDerivative_double_inr_tripledPotential`,
  `TauCeti.RepSpace.ginzburgMomentMap`, `TauCeti.RepSpace.ginzburgMomentMap_eq_momentMap`,
  `TauCeti.RepSpace.potentialTrace_tripledPotential`, `TauCeti.ginzburgDeformedWeight`,
  `TauCeti.scaleArrowsAlgHom_ginzburgDeformedWeight_tripledPotential`,
  `TauCeti.ginzburgOneLoopAlgEquivThreeLoop`,
  `TauCeti.ginzburgOneLoopAlgEquivThreeLoop_tripledPotential`:
  Ginzburg's tripled potential, cyclic derivatives, moment-map trace pairing, deformed torus
  invariance, Jordan-to-three-loop equivalence, and `[Nontrivial]` witnesses.
-/

public section

namespace TauCeti

open _root_.Quiver PathAlgebra
open scoped BigOperators

universe u v w t t'

/-! ### Linear potential trace functionals -/

section PotentialTrace

variable {k : Type u} {Q : Type v} [CommRing k] [Quiver.{w} Q]
variable {V : Q → Type t} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
variable [∀ i, Module.Free k (V i)] [∀ i, Module.Finite k (V i)]

namespace RepSpace

/-- Trace of a representation `x : RepSpace k Q V` along an indexed path `p : Quiver.TotalPath Q`,
evaluating `x.cycleTrace` when `p` is closed (`p.1 = p.2.1`) and `0` otherwise. -/
@[expose] noncomputable def totalPathTrace (x : RepSpace k Q V) : Quiver.TotalPath Q → k
  | ⟨u, v, p⟩ => by
    classical
    exact if h : u = v then x.cycleTrace (h ▸ p) else 0

/-- Evaluation of `totalPathTrace` on a closed path `⟨v, v, c⟩` equals `x.cycleTrace c`. -/
@[simp, grind =]
theorem totalPathTrace_closed (x : RepSpace k Q V) {v : Q} (c : _root_.Quiver.Path v v) :
    x.totalPathTrace ⟨v, v, c⟩ = x.cycleTrace c := by
  classical
  exact dite_eq_left (rfl : v = v)

/-- Evaluation of `totalPathTrace` on a non-closed path vanishes. -/
theorem totalPathTrace_of_ne (x : RepSpace k Q V) {p : Quiver.TotalPath Q} (h : p.1 ≠ p.2.1) :
    x.totalPathTrace p = 0 := by
  classical
  rcases p with ⟨u, v, q⟩
  exact dite_eq_right h

/-- The $k$-linear **potential trace functional** `x.potentialTrace : pathAlgebra k Q →ₗ[k] k`
extending `x.totalPathTrace` linearly across the path basis of `pathAlgebra k Q`. -/
@[expose] noncomputable def potentialTrace (x : RepSpace k Q V) : pathAlgebra k Q →ₗ[k] k :=
  PathAlgebra.liftLinear k x.totalPathTrace

/-- Definitional characterization of `TauCeti.RepSpace.potentialTrace` via
`PathAlgebra.liftLinear`. -/
theorem potentialTrace_def (x : RepSpace k Q V) :
    x.potentialTrace = PathAlgebra.liftLinear k x.totalPathTrace := rfl

/-- Value of `x.potentialTrace` on a basis path `ofPath p`. -/
theorem potentialTrace_ofPath (x : RepSpace k Q V) (p : Quiver.TotalPath Q) :
    x.potentialTrace (ofPath p) = x.totalPathTrace p :=
  PathAlgebra.liftLinear_ofPath k x.totalPathTrace p

/-- Value of `x.potentialTrace` on a closed basis path `ofPath ⟨v, v, c⟩`. -/
@[simp, grind =]
theorem potentialTrace_ofPath_closed (x : RepSpace k Q V) {v : Q} (c : _root_.Quiver.Path v v) :
    x.potentialTrace (ofPath ⟨v, v, c⟩) = x.cycleTrace c :=
  (x.potentialTrace_ofPath ⟨v, v, c⟩).trans (x.totalPathTrace_closed c)

/-- Value of `x.potentialTrace` on a non-closed basis path vanishes. -/
theorem potentialTrace_ofPath_of_ne (x : RepSpace k Q V) {u v : Q} (h : u ≠ v)
    (p : _root_.Quiver.Path u v) :
    x.potentialTrace (ofPath ⟨u, v, p⟩) = 0 :=
  (x.potentialTrace_ofPath ⟨u, v, p⟩).trans (x.totalPathTrace_of_ne h)

/-- Value of `x.potentialTrace` on a vertex idempotent `vertexIdempotent k v` equals the rank of
`V v` in `k`. -/
@[simp, grind =]
theorem potentialTrace_vertexIdempotent (x : RepSpace k Q V) (v : Q) :
    x.potentialTrace (vertexIdempotent k v) = (Module.finrank k (V v) : k) := by
  rw [vertexIdempotent_eq_ofPath, potentialTrace_ofPath_closed, cycleTrace_nil]

/-- Value of `x.potentialTrace` on a loop arrow `ofArrow a` (`a : v ⟶ v`). -/
theorem potentialTrace_ofArrow_loop (x : RepSpace k Q V) {v : Q} (a : v ⟶ v) :
    x.potentialTrace (ofArrow a) = x.cycleTrace a.toPath := by
  rw [ofArrow_eq_ofPath, potentialTrace_ofPath_closed]

/-- Value of `x.potentialTrace` on a non-loop arrow `ofArrow a` (`a : u ⟶ v`, `u ≠ v`) vanishes. -/
theorem potentialTrace_ofArrow_of_ne (x : RepSpace k Q V) {u v : Q} (h : u ≠ v) (a : u ⟶ v) :
    x.potentialTrace (ofArrow a) = 0 := by
  rw [ofArrow_eq_ofPath, potentialTrace_ofPath_of_ne x h]

/-- **Gauge invariance of potential traces**: `(g • x).potentialTrace W = x.potentialTrace W`
for every `g : GaugeGroup k V` and `W : pathAlgebra k Q`. -/
@[simp, grind =]
theorem potentialTrace_smul (g : GaugeGroup k V) (x : RepSpace k Q V) (W : pathAlgebra k Q) :
    (g • x).potentialTrace W = x.potentialTrace W := by
  induction W using PathAlgebra.induction_linear with
  | zero => simp
  | add u v hu hv => simp [map_add, hu, hv]
  | single p c =>
      obtain ⟨u, v, q⟩ := p
      rw [single_eq_smul_ofPath, map_smul, map_smul]
      rcases eq_or_ne u v with rfl | huv
      · simp
      · simp [potentialTrace_ofPath_of_ne _ huv]

/-- Isomorphic representations in `RepSpace k Q V` induce identical potential trace functionals. -/
theorem potentialTrace_eq_of_iso {x y : RepSpace k Q V} (e : x.toQuiverRep ≅ y.toQuiverRep)
    (W : pathAlgebra k Q) : x.potentialTrace W = y.potentialTrace W := by
  rw [← gaugeOfIso_smul e, potentialTrace_smul]

/-- **Cyclic invariance of potential traces**: `x.potentialTrace (u * v) = x.potentialTrace (v * u)`
for all `u, v : pathAlgebra k Q`. -/
@[grind =]
theorem potentialTrace_mul_comm (x : RepSpace k Q V) (u v : pathAlgebra k Q) :
    x.potentialTrace (u * v) = x.potentialTrace (v * u) := by
  induction u using PathAlgebra.induction_linear with
  | zero => simp
  | add u₁ u₂ h₁ h₂ => simp only [add_mul, mul_add, map_add, h₁, h₂]
  | single p c =>
      induction v using PathAlgebra.induction_linear with
      | zero => simp
      | add v₁ v₂ h₁ h₂ => simp only [mul_add, add_mul, map_add, h₁, h₂]
      | single q d =>
          obtain ⟨a, b, p'⟩ := p
          obtain ⟨e, f, q'⟩ := q
          rw [single_eq_smul_ofPath, single_eq_smul_ofPath, smul_mul_smul_comm,
            smul_mul_smul_comm, map_smul, map_smul, mul_comm c d]
          congr 1
          rcases eq_or_ne f a with rfl | hfa
          · rcases eq_or_ne b e with rfl | hbe
            · rw [ofPath_mul_ofPath_of_comp, ofPath_mul_ofPath_of_comp,
                potentialTrace_ofPath_closed, potentialTrace_ofPath_closed, cycleTrace_comp_comm]
            · rw [ofPath_mul_ofPath_of_comp, potentialTrace_ofPath_of_ne x hbe.symm,
                ofPath_mul_ofPath_of_not_composable hbe, map_zero]
          · rw [ofPath_mul_ofPath_of_not_composable hfa, map_zero]
            rcases eq_or_ne b e with rfl | hbe
            · rw [ofPath_mul_ofPath_of_comp, potentialTrace_ofPath_of_ne x hfa.symm]
            · rw [ofPath_mul_ofPath_of_not_composable hbe, map_zero]

/-- **Commutator vanishing of potential traces**: `x.potentialTrace (u * v - v * u) = 0`. -/
@[simp, grind =]
theorem potentialTrace_commutator_eq_zero (x : RepSpace k Q V) (u v : pathAlgebra k Q) :
    x.potentialTrace (u * v - v * u) = 0 := by
  rw [map_sub, potentialTrace_mul_comm, sub_self]

/-- **Direct-sum additivity of potential traces**:
`(x.prod x').potentialTrace W = x.potentialTrace W + x'.potentialTrace W`. -/
@[simp, grind =]
theorem potentialTrace_prod {V' : Q → Type t'} [∀ i, AddCommGroup (V' i)] [∀ i, Module k (V' i)]
    [∀ i, Module.Free k (V' i)] [∀ i, Module.Finite k (V' i)]
    (x : RepSpace k Q V) (x' : RepSpace k Q V') (W : pathAlgebra k Q) :
    (x.prod x').potentialTrace W = x.potentialTrace W + x'.potentialTrace W := by
  induction W using PathAlgebra.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]; ring
  | single p c =>
      obtain ⟨u, v, q⟩ := p
      rw [single_eq_smul_ofPath, map_smul, map_smul, map_smul]
      rcases eq_or_ne u v with rfl | huv
      · simp [mul_add]
      · simp [potentialTrace_ofPath_of_ne _ huv]

end RepSpace
end PotentialTrace

/-! ### Block-upper-triangular extension representations and trace additivity -/

section BlockExt

variable {k : Type u} {Q : Type v} [CommRing k] [Quiver.{w} Q]
variable {V₁ : Q → Type t} [∀ i, AddCommGroup (V₁ i)] [∀ i, Module k (V₁ i)]
variable {V₂ : Q → Type t'} [∀ i, AddCommGroup (V₂ i)] [∀ i, Module k (V₂ i)]

namespace RepSpace

/-- The **block-upper-triangular extension representation** `blockExt x₁ x₂ ext` on
`fun i ↦ V₁ i × V₂ i`, acting along `a : i ⟶ j` by `(v₁, v₂) ↦ (x₁ i j a v₁ + ext i j a v₂,
x₂ i j a v₂)`. -/
@[expose] def blockExt (x₁ : RepSpace k Q V₁) (x₂ : RepSpace k Q V₂)
    (ext : ∀ i j : Q, (i ⟶ j) → (V₂ i →ₗ[k] V₁ j)) :
    RepSpace k Q (fun i ↦ V₁ i × V₂ i) :=
  fun i j a ↦
    (x₁ i j a ∘ₗ LinearMap.fst k (V₁ i) (V₂ i) +
      ext i j a ∘ₗ LinearMap.snd k (V₁ i) (V₂ i)).prod
      (x₂ i j a ∘ₗ LinearMap.snd k (V₁ i) (V₂ i))

/-- Definitional formula for `TauCeti.RepSpace.blockExt`. -/
theorem blockExt_def (x₁ : RepSpace k Q V₁) (x₂ : RepSpace k Q V₂)
    (ext : ∀ i j : Q, (i ⟶ j) → (V₂ i →ₗ[k] V₁ j)) :
    blockExt x₁ x₂ ext = fun i j a ↦
      (x₁ i j a ∘ₗ LinearMap.fst k (V₁ i) (V₂ i) +
        ext i j a ∘ₗ LinearMap.snd k (V₁ i) (V₂ i)).prod
        (x₂ i j a ∘ₗ LinearMap.snd k (V₁ i) (V₂ i)) := rfl

/-- Evaluation of `blockExt x₁ x₂ ext` on an arrow `a : i ⟶ j` and vector `(v₁, v₂)`. -/
@[simp, grind =]
theorem blockExt_apply (x₁ : RepSpace k Q V₁) (x₂ : RepSpace k Q V₂)
    (ext : ∀ i j : Q, (i ⟶ j) → (V₂ i →ₗ[k] V₁ j))
    (i j : Q) (a : i ⟶ j) (v : V₁ i × V₂ i) :
    blockExt x₁ x₂ ext i j a v = (x₁ i j a v.1 + ext i j a v.2, x₂ i j a v.2) := rfl

/-- Setting the extension maps `ext` to `0` recovers the Cartesian direct sum `x₁.prod x₂`. -/
@[simp, grind =]
theorem blockExt_zero (x₁ : RepSpace k Q V₁) (x₂ : RepSpace k Q V₂) :
    blockExt x₁ x₂ 0 = x₁.prod x₂ := by
  ext i j a v <;> simp

/-- **Block-upper-triangular path evaluation**: along any path `p : Quiver.Path i j`,
`(blockExt x₁ x₂ ext).evalPath p` has diagonal blocks `x₁.evalPath p` and `x₂.evalPath p` and
an upper-right off-diagonal linear map `V₂ i →ₗ[k] V₁ j`. -/
theorem evalPath_blockExt (x₁ : RepSpace k Q V₁) (x₂ : RepSpace k Q V₂)
    (ext : ∀ i j : Q, (i ⟶ j) → (V₂ i →ₗ[k] V₁ j))
    {i j : Q} (p : _root_.Quiver.Path i j) :
    ∃ f : V₂ i →ₗ[k] V₁ j, ∀ v : V₁ i × V₂ i,
      (blockExt x₁ x₂ ext).evalPath p v = (x₁.evalPath p v.1 + f v.2, x₂.evalPath p v.2) := by
  induction p with
  | nil => exact ⟨0, fun v ↦ by simp⟩
  | @cons j l p a ih =>
      obtain ⟨f, hf⟩ := ih
      refine ⟨x₁ j l a ∘ₗ f + ext j l a ∘ₗ x₂.evalPath p, fun v ↦ ?_⟩
      simp only [evalPath_cons, LinearMap.comp_apply, hf, blockExt_apply, map_add,
        LinearMap.add_apply]
      ext <;> simp [add_assoc]

/-- **Cycle-trace additivity for block extensions**:
`(blockExt x₁ x₂ ext).cycleTrace c = x₁.cycleTrace c + x₂.cycleTrace c`. -/
@[simp, grind =]
theorem cycleTrace_blockExt [∀ i, Module.Free k (V₁ i)] [∀ i, Module.Finite k (V₁ i)]
    [∀ i, Module.Free k (V₂ i)] [∀ i, Module.Finite k (V₂ i)]
    (x₁ : RepSpace k Q V₁) (x₂ : RepSpace k Q V₂)
    (ext : ∀ i j : Q, (i ⟶ j) → (V₂ i →ₗ[k] V₁ j))
    {v : Q} (c : _root_.Quiver.Path v v) :
    (blockExt x₁ x₂ ext).cycleTrace c = x₁.cycleTrace c + x₂.cycleTrace c := by
  obtain ⟨f, hf⟩ := evalPath_blockExt x₁ x₂ ext c
  let b₁ := Module.Free.chooseBasis k (V₁ v)
  let b₂ := Module.Free.chooseBasis k (V₂ v)
  rw [cycleTrace_def, cycleTrace_def, cycleTrace_def,
    LinearMap.trace_eq_matrix_trace k (b₁.prod b₂),
    LinearMap.trace_eq_matrix_trace k b₁,
    LinearMap.trace_eq_matrix_trace k b₂,
    Matrix.trace, Matrix.trace, Matrix.trace, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.diag_apply, LinearMap.toMatrix_apply, Module.Basis.prod_apply,
      Module.Basis.prod_repr_inl, hf]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Matrix.diag_apply, LinearMap.toMatrix_apply, Module.Basis.prod_apply,
      Module.Basis.prod_repr_inr, hf]

/-- **Potential-trace additivity for block extensions**:
`(blockExt x₁ x₂ ext).potentialTrace W = x₁.potentialTrace W + x₂.potentialTrace W`. -/
@[simp, grind =]
theorem potentialTrace_blockExt [∀ i, Module.Free k (V₁ i)] [∀ i, Module.Finite k (V₁ i)]
    [∀ i, Module.Free k (V₂ i)] [∀ i, Module.Finite k (V₂ i)]
    (x₁ : RepSpace k Q V₁) (x₂ : RepSpace k Q V₂)
    (ext : ∀ i j : Q, (i ⟶ j) → (V₂ i →ₗ[k] V₁ j)) (W : pathAlgebra k Q) :
    (blockExt x₁ x₂ ext).potentialTrace W = x₁.potentialTrace W + x₂.potentialTrace W := by
  induction W using PathAlgebra.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]; ring
  | single p c =>
      obtain ⟨u, v, q⟩ := p
      rw [single_eq_smul_ofPath, map_smul, map_smul, map_smul]
      rcases eq_or_ne u v with rfl | huv
      · simp [mul_add]
      · simp [potentialTrace_ofPath_of_ne _ huv]

end RepSpace
end BlockExt

/-! ### Arrow-scaling torus action and fixed-locus vanishing -/

section ScaleArrows

variable {k : Type u} {Q : Type v} [CommRing k] [Quiver.{w} Q]
variable {V : Q → Type t} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

namespace RepSpace

/-- Arrow-scaling torus action on `RepSpace k Q V`: multiplies each arrow linear map `x i j a`
by the scalar weight `t a : k`. -/
@[expose] def scaleArrows (t : ∀ {i j : Q}, (i ⟶ j) → k) (x : RepSpace k Q V) : RepSpace k Q V :=
  fun i j a ↦ t a • x i j a

/-- Definitional formula for `TauCeti.RepSpace.scaleArrows`. -/
theorem scaleArrows_def (t : ∀ {i j : Q}, (i ⟶ j) → k) (x : RepSpace k Q V) :
    scaleArrows t x = fun i j a ↦ t a • x i j a := rfl

/-- Evaluation of `scaleArrows t x` on an arrow `a : i ⟶ j`. -/
@[simp, grind =]
theorem scaleArrows_apply (t : ∀ {i j : Q}, (i ⟶ j) → k) (x : RepSpace k Q V)
    (i j : Q) (a : i ⟶ j) :
    scaleArrows t x i j a = t a • x i j a := rfl

/-- Scaling the zero representation yields the zero representation. -/
@[simp, grind =]
theorem scaleArrows_zero (t : ∀ {i j : Q}, (i ⟶ j) → k) :
    scaleArrows t (0 : RepSpace k Q V) = 0 := by
  ext i j a; simp

/-- Scaling every arrow by `1` acts as the identity on `RepSpace k Q V`. -/
@[simp, grind =]
theorem scaleArrows_one (x : RepSpace k Q V) :
    scaleArrows (fun {i j : Q} (_ : i ⟶ j) ↦ (1 : k)) x = x := by
  ext i j a; simp

/-- Composition of arrow scalings multiplies weights pointwise. -/
@[simp, grind =]
theorem scaleArrows_mul (s t : ∀ {i j : Q}, (i ⟶ j) → k) (x : RepSpace k Q V) :
    scaleArrows s (scaleArrows t x) = scaleArrows (fun {i j : Q} (a : i ⟶ j) ↦ s a * t a) x := by
  ext i j a v; simp [mul_smul]

/-- Arrow scaling commutes with the vertex gauge group action `GaugeGroup k V`. -/
theorem smul_scaleArrows (g : GaugeGroup k V) (t : ∀ {i j : Q}, (i ⟶ j) → k)
    (x : RepSpace k Q V) :
    g • scaleArrows t x = scaleArrows t (g • x) := by
  ext i j a v
  simp only [gaugeSmul_apply, scaleArrows_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearEquiv.coe_coe, map_smul]

/-- Path evaluation under `scaleArrows t x` scales `x.evalPath p` by the multiplicative path weight
`Quiver.Path.weight t p`. -/
@[simp, grind =]
theorem evalPath_scaleArrows (t : ∀ {i j : Q}, (i ⟶ j) → k) (x : RepSpace k Q V)
    {i j : Q} (p : _root_.Quiver.Path i j) :
    (scaleArrows t x).evalPath p = _root_.Quiver.Path.weight t p • x.evalPath p := by
  induction p with
  | nil => simp
  | cons p a ih =>
      rw [evalPath_cons, evalPath_cons, scaleArrows_apply, ih, LinearMap.smul_comp,
        LinearMap.comp_smul, smul_smul, _root_.Quiver.Path.weight_cons, mul_comm]

/-- Closed-path trace under `scaleArrows t x` scales `x.cycleTrace c` by
`Quiver.Path.weight t c`. -/
@[simp, grind =]
theorem cycleTrace_scaleArrows [∀ i, Module.Free k (V i)] [∀ i, Module.Finite k (V i)]
    (t : ∀ {i j : Q}, (i ⟶ j) → k) (x : RepSpace k Q V)
    {v : Q} (c : _root_.Quiver.Path v v) :
    (scaleArrows t x).cycleTrace c = _root_.Quiver.Path.weight t c * x.cycleTrace c := by
  rw [cycleTrace_def, cycleTrace_def, evalPath_scaleArrows, map_smul, smul_eq_mul]

/-- **Arrowwise fixed-point vanishing**: if `t a - 1` is a unit in `k` for every arrow `a`, then
`scaleArrows t x = x` holds iff `x = 0`. -/
theorem scaleArrows_eq_self_iff {t : ∀ {i j : Q}, (i ⟶ j) → k}
    (ht : ∀ {i j : Q} (a : i ⟶ j), IsUnit (t a - 1)) {x : RepSpace k Q V} :
    scaleArrows t x = x ↔ x = 0 := by
  refine ⟨fun h ↦ RepSpace.ext fun i j a ↦ ?_, fun h ↦ by rw [h, scaleArrows_zero]⟩
  have ha : t a • x i j a = x i j a := by
    have hpt := congrArg (fun z : RepSpace k Q V ↦ z i j a) h
    simpa [scaleArrows_apply] using hpt
  have hsub : (t a - 1) • x i j a = 0 := by
    rw [sub_smul, one_smul, ha, sub_self]
  obtain ⟨u, hu⟩ := ht a
  calc
    x i j a = ((u⁻¹ : kˣ) : k) • (((u : kˣ) : k) • x i j a) := by
      rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
    _ = ((u⁻¹ : kˣ) : k) • ((t a - 1) • x i j a) := by rw [hu]
    _ = 0 := by rw [hsub, smul_zero]

end RepSpace

end ScaleArrows

namespace PathAlgebra

section ScaleArrowsAlgHom

variable (k : Type*) [CommSemiring k] {Q : Type*} [Quiver Q] [Finite Q]

/-- The $k$-algebra endomorphism of `pathAlgebra k Q` scaling each arrow `ofArrow a` by `t a` and
fixing every vertex idempotent `vertexIdempotent k v`. -/
@[expose] noncomputable def scaleArrowsAlgHom (t : ∀ {i j : Q}, (i ⟶ j) → k) :
    pathAlgebra k Q →ₐ[k] pathAlgebra k Q :=
  rescale (fun ⦃_ _ : Q⦄ e ↦ t e)

/-- Definitional identification of `PathAlgebra.scaleArrowsAlgHom` with `PathAlgebra.rescale`. -/
theorem scaleArrowsAlgHom_def (t : ∀ {i j : Q}, (i ⟶ j) → k) :
    scaleArrowsAlgHom k t = rescale (fun ⦃_ _ : Q⦄ e ↦ t e) := rfl

/-- `scaleArrowsAlgHom k t` multiplies each basis path `ofPath p` by
`_root_.Quiver.Path.weight t p.2.2`. -/
@[simp, grind =]
theorem scaleArrowsAlgHom_ofPath (t : ∀ {i j : Q}, (i ⟶ j) → k) (p : Quiver.TotalPath Q) :
    scaleArrowsAlgHom k t (ofPath p) = _root_.Quiver.Path.weight t p.2.2 • ofPath p :=
  rescale_ofPath (fun ⦃_ _ : Q⦄ e ↦ t e) p

/-- `scaleArrowsAlgHom k t` fixes every vertex idempotent. -/
@[simp, grind =]
theorem scaleArrowsAlgHom_vertexIdempotent (t : ∀ {i j : Q}, (i ⟶ j) → k) (v : Q) :
    scaleArrowsAlgHom k t (vertexIdempotent k v) = vertexIdempotent k v :=
  rescale_vertexIdempotent (fun ⦃_ _ : Q⦄ e ↦ t e) v

/-- `scaleArrowsAlgHom k t` sends `ofArrow a` to `t a • ofArrow a`. -/
theorem scaleArrowsAlgHom_ofArrow (t : ∀ {i j : Q}, (i ⟶ j) → k) {i j : Q} (a : i ⟶ j) :
    scaleArrowsAlgHom k t (ofArrow a) = t a • ofArrow a :=
  rescale_ofArrow (fun ⦃_ _ : Q⦄ e ↦ t e) a

/-- `scaleArrowsAlgHom` at constant weight `1` is the identity algebra homomorphism. -/
@[simp, grind =]
theorem scaleArrowsAlgHom_one :
    scaleArrowsAlgHom k (fun {i j : Q} (_ : i ⟶ j) ↦ (1 : k)) = AlgHom.id k (pathAlgebra k Q) :=
  rescale_one

/-- Composition of `scaleArrowsAlgHom` multiplies weights pointwise. -/
theorem scaleArrowsAlgHom_comp (s t : ∀ {i j : Q}, (i ⟶ j) → k) :
    (scaleArrowsAlgHom k s).comp (scaleArrowsAlgHom k t) =
      scaleArrowsAlgHom k (fun {i j : Q} (a : i ⟶ j) ↦ s a * t a) :=
  rescale_comp_rescale (fun ⦃_ _ : Q⦄ e ↦ s e) (fun ⦃_ _ : Q⦄ e ↦ t e)

end ScaleArrowsAlgHom

end PathAlgebra

section ScaleArrowsTrace

variable {k : Type u} {Q : Type v} [CommRing k] [Quiver.{w} Q] [Finite Q]
variable {V : Q → Type t} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
variable [∀ i, Module.Free k (V i)] [∀ i, Module.Finite k (V i)]

namespace RepSpace

/-- **Trace intertwining for arrow scaling**:
`(scaleArrows t x).potentialTrace W = x.potentialTrace (scaleArrowsAlgHom k t W)`. -/
@[simp, grind =]
theorem potentialTrace_scaleArrows (t : ∀ {i j : Q}, (i ⟶ j) → k) (x : RepSpace k Q V)
    (W : pathAlgebra k Q) :
    (scaleArrows t x).potentialTrace W = x.potentialTrace (scaleArrowsAlgHom k t W) := by
  induction W using PathAlgebra.induction_linear with
  | zero => simp
  | add u v hu hv => simp [map_add, hu, hv]
  | single p r =>
      obtain ⟨u, v, q⟩ := p
      rw [single_eq_smul_ofPath, map_smul, map_smul, map_smul, scaleArrowsAlgHom_ofPath, map_smul]
      rcases eq_or_ne u v with rfl | huv
      · simp [smul_eq_mul]
      · simp [potentialTrace_ofPath_of_ne _ huv]

/-- Weight-homogeneous trace scaling: if `scaleArrowsAlgHom k t W = c • W`, then
`(scaleArrows t x).potentialTrace W = c * x.potentialTrace W`. -/
theorem potentialTrace_scaleArrows_of_scaleArrowsAlgHom_eq
    (t : ∀ {i j : Q}, (i ⟶ j) → k) (x : RepSpace k Q V) {c : k} {W : pathAlgebra k Q}
    (hW : scaleArrowsAlgHom k t W = c • W) :
    (scaleArrows t x).potentialTrace W = c * x.potentialTrace W := by
  rw [potentialTrace_scaleArrows, hW, map_smul, smul_eq_mul]

/-- Torus invariance of potential trace when `scaleArrowsAlgHom k t W = W`. -/
theorem potentialTrace_scaleArrows_of_scaleArrowsAlgHom_eq_self
    (t : ∀ {i j : Q}, (i ⟶ j) → k) (x : RepSpace k Q V) {W : pathAlgebra k Q}
    (hW : scaleArrowsAlgHom k t W = W) :
    (scaleArrows t x).potentialTrace W = x.potentialTrace W := by
  rw [potentialTrace_scaleArrows, hW]

end RepSpace
end ScaleArrowsTrace

/-! ### Ginzburg's canonical tripled potential, moment-map pairing, and three-loop equivalence -/

private theorem ginzburgMap_headBacktrackElem_eq {k : Type*} [CommRing k] {Q : Type*}
    [Quiver Q] [Finite Q] {i j : Q} (a : i ⟶ j) :
    ginzburgMap k (headBacktrackElem k a) =
      ofArrow (GinzburgHom.double (Sum.inl a) : GinzburgHom Q i j) *
        ofArrow (GinzburgHom.double (Sum.inr a) : GinzburgHom Q j i) := by
  rw [← ofArrow_mul_ofArrow_reverse_eq_headBacktrackElem, map_mul, ginzburgMap_ofArrow,
    ginzburgMap_ofArrow]
  rfl

private theorem ginzburgMap_tailBacktrackElem_eq {k : Type*} [CommRing k] {Q : Type*}
    [Quiver Q] [Finite Q] {i j : Q} (a : i ⟶ j) :
    ginzburgMap k (tailBacktrackElem k a) =
      ofArrow (GinzburgHom.double (Sum.inr a) : GinzburgHom Q j i) *
        ofArrow (GinzburgHom.double (Sum.inl a) : GinzburgHom Q i j) := by
  rw [← ofArrow_reverse_mul_ofArrow_eq_tailBacktrackElem, map_mul, ginzburgMap_ofArrow,
    ginzburgMap_ofArrow]
  rfl

section TripledPotential

variable (k : Type*) [CommRing k] (Q : Type*) [Quiver Q] [Fintype Q]
  [∀ i j : Q, Fintype (i ⟶ j)]

/-- **Ginzburg's canonical tripled potential** $\widetilde{W} = \sum_{i \in Q_0} t_i \rho_i$ in
`pathAlgebra k (GinzburgQuiver Q)`, pairing each adjoined loop $t_i$ with the local preprojective
relator $\rho_i$. -/
@[expose] noncomputable def tripledPotential : pathAlgebra k (GinzburgQuiver Q) :=
  ∑ i : Q, ofArrow (GinzburgHom.loop i) * ginzburgMap k (localPreprojectiveRelator k i)

/-- Definitional formula for `TauCeti.tripledPotential`. -/
theorem tripledPotential_def :
    tripledPotential k Q =
      ∑ i : Q, ofArrow (GinzburgHom.loop i) * ginzburgMap k (localPreprojectiveRelator k i) := rfl

/-- Explicit arrow expansion of `TauCeti.tripledPotential k Q` over arrows `a : i ⟶ j`:
$\widetilde{W} = \sum_{a : i \to j}
(t_j \, \iota(a) \, \iota^*(a) - t_i \, \iota^*(a) \, \iota(a))$. -/
theorem tripledPotential_eq_sum_arrows :
    tripledPotential k Q =
      ∑ i : Q, ∑ j : Q, ∑ a : (i ⟶ j),
        (ofArrow (GinzburgHom.loop j) *
            ofArrow (GinzburgHom.double (Sum.inl a) : GinzburgHom Q i j) *
            ofArrow (GinzburgHom.double (Sum.inr a) : GinzburgHom Q j i) -
          ofArrow (GinzburgHom.loop i) *
            ofArrow (GinzburgHom.double (Sum.inr a) : GinzburgHom Q j i) *
            ofArrow (GinzburgHom.double (Sum.inl a) : GinzburgHom Q i j)) := by
  simp only [tripledPotential_def, localPreprojectiveRelator_def, map_sub, map_sum, mul_sub,
    Finset.mul_sum, Finset.sum_sub_distrib, ginzburgMap_headBacktrackElem_eq,
    ginzburgMap_tailBacktrackElem_eq, mul_assoc]
  rw [Finset.sum_comm]

end TripledPotential

section TripledPotentialCyclicDerivatives

private theorem ofArrow_mul_ofArrow_mul_ofArrow {k : Type*} [Semiring k] {Q : Type*} [Quiver Q]
    {r t : Q} (c : t ⟶ t) (a : r ⟶ t) (b : t ⟶ r) :
    (ofArrow c : pathAlgebra k Q) * ofArrow a * ofArrow b =
      ofPath ⟨t, t, (b.toPath.cons a).cons c⟩ := by
  rw [mul_assoc, ofArrow_eq_ofPath b, ofArrow_mul_ofPath, ofArrow_mul_ofPath]

private theorem cyclicDerivative_cubic_path {k : Type u} [CommRing k] {Q : Type v} [Quiver.{w} Q]
    {u v r t : Q} (e : u ⟶ v) (c : t ⟶ t) (a : r ⟶ t) (b : t ⟶ r)
    [Decidable ((⟨t, t, c⟩ : Σ x y : Q, x ⟶ y) = ⟨u, v, e⟩)]
    [Decidable ((⟨r, t, a⟩ : Σ x y : Q, x ⟶ y) = ⟨u, v, e⟩)]
    [Decidable ((⟨t, r, b⟩ : Σ x y : Q, x ⟶ y) = ⟨u, v, e⟩)] :
    cyclicDerivative k e
        ((ofArrow c : pathAlgebra k Q) * ofArrow a * ofArrow b) =
      (if (⟨t, t, c⟩ : Σ x y : Q, x ⟶ y) = ⟨u, v, e⟩ then ofArrow a * ofArrow b else 0) +
        (if (⟨r, t, a⟩ : Σ x y : Q, x ⟶ y) = ⟨u, v, e⟩ then ofArrow b * ofArrow c else 0) +
        (if (⟨t, r, b⟩ : Σ x y : Q, x ⟶ y) = ⟨u, v, e⟩ then ofArrow c * ofArrow a else 0) := by
  classical
  rw [ofArrow_mul_ofArrow_mul_ofArrow, cyclicDerivative_ofPath]
  let S : Set (_root_.Quiver.Path t u × _root_.Quiver.Path v t) :=
    {d | d.1.comp (e.toPath.comp d.2) = (b.toPath.cons a).cons c}
  have hS_fin : S.Finite := by
    refine Set.Finite.of_finite_image (f := fun d ↦ d.1.length) ((Set.finite_Iic 3).subset ?_) ?_
    · rintro _ ⟨⟨p₁, p₂⟩, hp, rfl⟩
      change p₁.comp (e.toPath.comp p₂) = (b.toPath.cons a).cons c at hp
      have hlen := congrArg _root_.Quiver.Path.length hp
      simp only [_root_.Quiver.Hom.toPath, _root_.Quiver.Path.length_comp,
        _root_.Quiver.Path.length_cons, _root_.Quiver.Path.length_nil, Set.mem_Iic] at hlen ⊢
      omega
    · rintro ⟨p₁, p₂⟩ hp ⟨p₁', p₂'⟩ hp' hl
      change p₁.comp (e.toPath.comp p₂) = (b.toPath.cons a).cons c at hp
      change p₁'.comp (e.toPath.comp p₂') = (b.toPath.cons a).cons c at hp'
      obtain ⟨rfl, h⟩ := (_root_.Quiver.Path.comp_inj' hl).1 (hp.trans hp'.symm)
      rw [_root_.Quiver.Path.comp_inj_right.1 h]
  rw [finsum_mem_eq_finite_toFinset_sum _ hS_fin]
  have hmem : ∀ p₁ p₂,
      (⟨p₁, p₂⟩ : _root_.Quiver.Path t u × _root_.Quiver.Path v t) ∈ hS_fin.toFinset ↔
        p₁.comp (e.toPath.comp p₂) = (b.toPath.cons a).cons c := fun p₁ p₂ ↦ by
    rw [Set.Finite.mem_toFinset]; rfl
  let F : _root_.Quiver.Path t u × _root_.Quiver.Path v t → pathAlgebra k Q :=
    fun d ↦ ofPath ⟨v, u, d.2.comp d.1⟩
  have hlen_set : ∀ d ∈ hS_fin.toFinset, d.2.length ∈ ({0, 1, 2} : Finset ℕ) := by
    rintro ⟨p₁, p₂⟩ hd; rw [hmem] at hd
    have hlen := congrArg _root_.Quiver.Path.length hd
    simp only [_root_.Quiver.Hom.toPath, _root_.Quiver.Path.length_comp,
      _root_.Quiver.Path.length_cons, _root_.Quiver.Path.length_nil] at hlen
    have hp2 : p₂.length ≤ 2 := by omega
    rcases Nat.le_iff_lt_or_eq.mp hp2 with hlt | heq
    · rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp hlt) with h0 | h1
      · simp [(by omega : p₂.length = 0)]
      · simp [h1]
    · simp [heq]
  rw [← Finset.sum_fiberwise_of_maps_to hlen_set, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have hterm0 : (∑ d ∈ hS_fin.toFinset with d.2.length = 0, F d) =
      if (⟨t, t, c⟩ : Σ x y : Q, x ⟶ y) = ⟨u, v, e⟩ then ofArrow a * ofArrow b else 0 := by
    split_ifs with hc
    · cases hc
      have hfilt : (hS_fin.toFinset.filter fun d ↦ d.2.length = 0) =
          {(b.toPath.cons a, _root_.Quiver.Path.nil)} := by
        ext ⟨p₁, p₂⟩; simp only [Finset.mem_filter, Finset.mem_singleton, Prod.mk.injEq, hmem]
        refine ⟨fun ⟨hp, h0⟩ ↦ ?_, by rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩⟩
        cases p₂ with
        | nil =>
          have h' : p₁.cons c = (b.toPath.cons a).cons c := by
            simpa only [_root_.Quiver.Path.comp_nil,
              _root_.Quiver.Path.comp_toPath_eq_cons] using hp
          exact ⟨eq_of_heq (_root_.Quiver.Path.heq_of_cons_eq_cons h'), rfl⟩
        | cons _ _ => simp at h0
      rw [hfilt, Finset.sum_singleton]; dsimp only [F]
      rw [_root_.Quiver.Path.nil_comp, ← ofArrow_mul_ofPath, ← ofArrow_eq_ofPath b]
    · rw [Finset.sum_eq_zero]; rintro ⟨p₁, p₂⟩ hd; simp only [Finset.mem_filter, hmem] at hd
      cases p₂ with
      | nil =>
        have h' : p₁.cons e = (b.toPath.cons a).cons c := by
          simpa only [_root_.Quiver.Path.comp_nil,
            _root_.Quiver.Path.comp_toPath_eq_cons] using hd.1
        obtain rfl := _root_.Quiver.Path.obj_eq_of_cons_eq_cons h'
        obtain rfl := eq_of_heq (_root_.Quiver.Path.heq_of_cons_eq_cons h')
        obtain rfl := eq_of_heq (_root_.Quiver.Path.hom_heq_of_cons_eq_cons h')
        exact absurd rfl hc
      | cons _ _ => simp at hd
  have hterm1 : (∑ d ∈ hS_fin.toFinset with d.2.length = 1, F d) =
      if (⟨r, t, a⟩ : Σ x y : Q, x ⟶ y) = ⟨u, v, e⟩ then ofArrow b * ofArrow c else 0 := by
    split_ifs with ha
    · cases ha
      have hfilt : (hS_fin.toFinset.filter fun d ↦ d.2.length = 1) =
          {(b.toPath, c.toPath)} := by
        ext ⟨p₁, p₂⟩; simp only [Finset.mem_filter, Finset.mem_singleton, Prod.mk.injEq, hmem]
        refine ⟨fun ⟨hp, h1⟩ ↦ ?_, by rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩⟩
        cases p₂ with
        | nil => simp at h1
        | @cons w₁ _ p₂' e₁ =>
          cases p₂' with
          | nil =>
            have h' : (p₁.cons e).cons e₁ = (b.toPath.cons e).cons c := by
              simpa only [_root_.Quiver.Path.comp_cons, _root_.Quiver.Path.comp_nil,
                _root_.Quiver.Path.comp_toPath_eq_cons] using hp
            have he1 := eq_of_heq (_root_.Quiver.Path.hom_heq_of_cons_eq_cons h')
            have hp' := eq_of_heq (_root_.Quiver.Path.heq_of_cons_eq_cons h')
            exact ⟨eq_of_heq (_root_.Quiver.Path.heq_of_cons_eq_cons hp'), by subst he1; rfl⟩
          | cons _ _ => simp at h1
      rw [hfilt, Finset.sum_singleton]; dsimp only [F]
      rw [← ofPath_mul_ofPath_of_comp, ← ofArrow_eq_ofPath, ← ofArrow_eq_ofPath]
    · rw [Finset.sum_eq_zero]; rintro ⟨p₁, p₂⟩ hd; simp only [Finset.mem_filter, hmem] at hd
      cases p₂ with
      | nil => simp at hd
      | @cons w₁ _ p₂' e₁ =>
        cases p₂' with
        | nil =>
          have h' : (p₁.cons e).cons e₁ = (b.toPath.cons a).cons c := by
            simpa only [_root_.Quiver.Path.comp_cons, _root_.Quiver.Path.comp_nil,
              _root_.Quiver.Path.comp_toPath_eq_cons] using hd.1
          obtain rfl := _root_.Quiver.Path.obj_eq_of_cons_eq_cons h'
          have hp' := eq_of_heq (_root_.Quiver.Path.heq_of_cons_eq_cons h')
          obtain rfl := _root_.Quiver.Path.obj_eq_of_cons_eq_cons hp'
          obtain rfl := eq_of_heq (_root_.Quiver.Path.heq_of_cons_eq_cons hp')
          obtain rfl := eq_of_heq (_root_.Quiver.Path.hom_heq_of_cons_eq_cons hp')
          exact absurd rfl ha
        | cons _ _ => simp at hd
  have hterm2 : (∑ d ∈ hS_fin.toFinset with d.2.length = 2, F d) =
      if (⟨t, r, b⟩ : Σ x y : Q, x ⟶ y) = ⟨u, v, e⟩ then ofArrow c * ofArrow a else 0 := by
    split_ifs with hb
    · cases hb
      have hfilt : (hS_fin.toFinset.filter fun d ↦ d.2.length = 2) =
          {(_root_.Quiver.Path.nil, a.toPath.cons c)} := by
        ext ⟨p₁, p₂⟩; simp only [Finset.mem_filter, Finset.mem_singleton, Prod.mk.injEq, hmem]
        refine ⟨fun ⟨hp, h2⟩ ↦ ?_, by rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩⟩
        cases p₂ with
        | nil => simp at h2
        | @cons w₁ _ p₂' e₁ =>
          cases p₂' with
          | nil => simp at h2
          | @cons w₂ _ p₂'' e₂ =>
            cases p₂'' with
            | nil =>
              have h' : ((p₁.cons e).cons e₂).cons e₁ = (e.toPath.cons a).cons c := by
                simpa only [_root_.Quiver.Path.comp_cons, _root_.Quiver.Path.comp_nil,
                  _root_.Quiver.Path.comp_toPath_eq_cons] using hp
              obtain rfl := _root_.Quiver.Path.obj_eq_of_cons_eq_cons h'
              obtain rfl := eq_of_heq (_root_.Quiver.Path.hom_heq_of_cons_eq_cons h')
              have hp' := eq_of_heq (_root_.Quiver.Path.heq_of_cons_eq_cons h')
              have he2 := eq_of_heq (_root_.Quiver.Path.hom_heq_of_cons_eq_cons hp')
              have hp'' := eq_of_heq (_root_.Quiver.Path.heq_of_cons_eq_cons hp')
              obtain rfl := eq_of_heq (_root_.Quiver.Path.heq_of_cons_eq_cons hp'')
              subst he2; exact ⟨rfl, rfl⟩
            | cons _ _ => simp at h2
      rw [hfilt, Finset.sum_singleton]; dsimp only [F]
      rw [_root_.Quiver.Path.comp_nil, ← ofArrow_mul_ofPath, ← ofArrow_eq_ofPath a]
    · rw [Finset.sum_eq_zero]; rintro ⟨p₁, p₂⟩ hd; simp only [Finset.mem_filter, hmem] at hd
      cases p₂ with
      | nil => simp at hd
      | @cons w₁ _ p₂' e₁ =>
        cases p₂' with
        | nil => simp at hd
        | @cons w₂ _ p₂'' e₂ =>
          cases p₂'' with
          | nil =>
            have h' : ((p₁.cons e).cons e₂).cons e₁ = (b.toPath.cons a).cons c := by
              simpa only [_root_.Quiver.Path.comp_cons, _root_.Quiver.Path.comp_nil,
                _root_.Quiver.Path.comp_toPath_eq_cons] using hd.1
            obtain rfl := _root_.Quiver.Path.obj_eq_of_cons_eq_cons h'
            have hp' := eq_of_heq (_root_.Quiver.Path.heq_of_cons_eq_cons h')
            obtain rfl := _root_.Quiver.Path.obj_eq_of_cons_eq_cons hp'
            have hp'' := eq_of_heq (_root_.Quiver.Path.heq_of_cons_eq_cons hp')
            obtain rfl := _root_.Quiver.Path.obj_eq_of_cons_eq_cons hp''
            obtain rfl := eq_of_heq (_root_.Quiver.Path.heq_of_cons_eq_cons hp'')
            obtain rfl := eq_of_heq (_root_.Quiver.Path.hom_heq_of_cons_eq_cons hp'')
            exact absurd rfl hb
          | cons _ _ => simp at hd
  rw [hterm0, hterm1, hterm2, add_assoc]

private theorem cyclicDerivative_tripledArrow_head {k : Type*} [CommRing k] {Q : Type*}
    [Quiver Q] {x y : GinzburgQuiver Q} (e : x ⟶ y) {u v : Q} (a : u ⟶ v)
    [Decidable ((⟨v, v, GinzburgHom.loop v⟩ : Σ z w : GinzburgQuiver Q, z ⟶ w) = ⟨x, y, e⟩)]
    [Decidable ((⟨u, v, GinzburgHom.double (Sum.inl a)⟩ :
      Σ z w : GinzburgQuiver Q, z ⟶ w) = ⟨x, y, e⟩)]
    [Decidable ((⟨v, u, GinzburgHom.double (Sum.inr a)⟩ :
      Σ z w : GinzburgQuiver Q, z ⟶ w) = ⟨x, y, e⟩)] :
    cyclicDerivative k e
        ((ofArrow (GinzburgHom.loop v) : pathAlgebra k (GinzburgQuiver Q)) *
          ofArrow (GinzburgHom.double (Sum.inl a) : GinzburgHom Q u v) *
          ofArrow (GinzburgHom.double (Sum.inr a) : GinzburgHom Q v u)) =
      (if (⟨v, v, GinzburgHom.loop v⟩ : Σ z w : GinzburgQuiver Q, z ⟶ w) = ⟨x, y, e⟩ then
          ofArrow (GinzburgHom.double (Sum.inl a) : GinzburgHom Q u v) *
            ofArrow (GinzburgHom.double (Sum.inr a) : GinzburgHom Q v u) else 0) +
        (if (⟨u, v, GinzburgHom.double (Sum.inl a)⟩ :
            Σ z w : GinzburgQuiver Q, z ⟶ w) = ⟨x, y, e⟩ then
          ofArrow (GinzburgHom.double (Sum.inr a) : GinzburgHom Q v u) *
            ofArrow (GinzburgHom.loop v) else 0) +
        (if (⟨v, u, GinzburgHom.double (Sum.inr a)⟩ :
            Σ z w : GinzburgQuiver Q, z ⟶ w) = ⟨x, y, e⟩ then
          ofArrow (GinzburgHom.loop v) *
            ofArrow (GinzburgHom.double (Sum.inl a) : GinzburgHom Q u v) else 0) :=
  cyclicDerivative_cubic_path (Q := GinzburgQuiver Q) e (GinzburgHom.loop v)
    (GinzburgHom.double (Sum.inl a)) (GinzburgHom.double (Sum.inr a))

private theorem cyclicDerivative_tripledArrow_tail {k : Type*} [CommRing k] {Q : Type*}
    [Quiver Q] {x y : GinzburgQuiver Q} (e : x ⟶ y) {u v : Q} (a : u ⟶ v)
    [Decidable ((⟨u, u, GinzburgHom.loop u⟩ : Σ z w : GinzburgQuiver Q, z ⟶ w) = ⟨x, y, e⟩)]
    [Decidable ((⟨v, u, GinzburgHom.double (Sum.inr a)⟩ :
      Σ z w : GinzburgQuiver Q, z ⟶ w) = ⟨x, y, e⟩)]
    [Decidable ((⟨u, v, GinzburgHom.double (Sum.inl a)⟩ :
      Σ z w : GinzburgQuiver Q, z ⟶ w) = ⟨x, y, e⟩)] :
    cyclicDerivative k e
        ((ofArrow (GinzburgHom.loop u) : pathAlgebra k (GinzburgQuiver Q)) *
          ofArrow (GinzburgHom.double (Sum.inr a) : GinzburgHom Q v u) *
          ofArrow (GinzburgHom.double (Sum.inl a) : GinzburgHom Q u v)) =
      (if (⟨u, u, GinzburgHom.loop u⟩ : Σ z w : GinzburgQuiver Q, z ⟶ w) = ⟨x, y, e⟩ then
          ofArrow (GinzburgHom.double (Sum.inr a) : GinzburgHom Q v u) *
            ofArrow (GinzburgHom.double (Sum.inl a) : GinzburgHom Q u v) else 0) +
        (if (⟨v, u, GinzburgHom.double (Sum.inr a)⟩ :
            Σ z w : GinzburgQuiver Q, z ⟶ w) = ⟨x, y, e⟩ then
          ofArrow (GinzburgHom.double (Sum.inl a) : GinzburgHom Q u v) *
            ofArrow (GinzburgHom.loop u) else 0) +
        (if (⟨u, v, GinzburgHom.double (Sum.inl a)⟩ :
            Σ z w : GinzburgQuiver Q, z ⟶ w) = ⟨x, y, e⟩ then
          ofArrow (GinzburgHom.loop u) *
            ofArrow (GinzburgHom.double (Sum.inr a) : GinzburgHom Q v u) else 0) :=
  cyclicDerivative_cubic_path (Q := GinzburgQuiver Q) e (GinzburgHom.loop u)
    (GinzburgHom.double (Sum.inr a)) (GinzburgHom.double (Sum.inl a))

private theorem sum_sum_sum_ite_sigma {α : Type*} [AddCommMonoid α] {Q : Type*} [Quiver Q]
    [Fintype Q] [∀ x y : Q, Fintype (x ⟶ y)]
    [∀ u v b (i j : Q) (a : i ⟶ j), Decidable ((⟨u, v, b⟩ : Σ x y : Q, x ⟶ y) = ⟨i, j, a⟩)]
    {i j : Q} (a : i ⟶ j) (z : α) :
    ∑ u : Q, ∑ v : Q, ∑ b : (u ⟶ v),
        (if (⟨u, v, b⟩ : Σ x y : Q, x ⟶ y) = ⟨i, j, a⟩ then z else 0) = z := by
  rw [Fintype.sum_eq_single i, Fintype.sum_eq_single j, Fintype.sum_eq_single a]
  · simp
  · intro b hb; exact ite_eq_right fun h ↦ hb (by cases h; rfl)
  · intro v hv; exact Finset.sum_eq_zero fun b _ ↦ ite_eq_right fun h ↦ hv (congrArg (·.2.1) h)
  · intro u hu; exact Finset.sum_eq_zero fun v _ ↦
      Finset.sum_eq_zero fun b _ ↦ ite_eq_right fun h ↦ hu (congrArg Sigma.fst h)

variable (k : Type*) [CommRing k] {Q : Type*} [Quiver Q] [Fintype Q]
  [∀ i j : Q, Fintype (i ⟶ j)]

/-- **Loop cyclic derivative of `tripledPotential`**: differentiating `tripledPotential k Q`
with respect to the adjoined vertex loop `GinzburgHom.loop i` recovers the local preprojective
relator `ginzburgMap k (localPreprojectiveRelator k i)`. -/
@[simp, grind =]
theorem cyclicDerivative_loop_tripledPotential (i : Q) :
    cyclicDerivative k (GinzburgHom.loop i) (tripledPotential k Q) =
      ginzburgMap k (localPreprojectiveRelator k i) := by
  classical
  rw [tripledPotential_eq_sum_arrows, map_sum]
  have h1 : ∀ {u v : Q} (a : u ⟶ v),
      cyclicDerivative k (GinzburgHom.loop i)
          ((ofArrow (GinzburgHom.loop v) : pathAlgebra k (GinzburgQuiver Q)) *
            ofArrow (GinzburgHom.double (Sum.inl a) : GinzburgHom Q u v) *
            ofArrow (GinzburgHom.double (Sum.inr a) : GinzburgHom Q v u)) =
        if v = i then ginzburgMap k (headBacktrackElem k a) else 0 := by
    intro u v a
    refine Eq.trans (cyclicDerivative_tripledArrow_head (GinzburgHom.loop i) a) ?_
    have hne1 : (⟨u, v, GinzburgHom.double (Sum.inl a)⟩ :
          Σ x y : GinzburgQuiver Q, x ⟶ y) ≠ ⟨i, i, GinzburgHom.loop i⟩ := by
      intro h; cases h
    have hne2 : (⟨v, u, GinzburgHom.double (Sum.inr a)⟩ :
          Σ x y : GinzburgQuiver Q, x ⟶ y) ≠ ⟨i, i, GinzburgHom.loop i⟩ := by
      intro h; cases h
    rw [ite_eq_right hne1, ite_eq_right hne2, add_zero, add_zero]
    by_cases hv : v = i
    · subst hv; simp [ginzburgMap_headBacktrackElem_eq]
    · rw [ite_eq_right (fun h ↦ hv (congrArg Sigma.fst h)), ite_eq_right hv]
  have h2 : ∀ {u v : Q} (a : u ⟶ v),
      cyclicDerivative k (GinzburgHom.loop i)
          ((ofArrow (GinzburgHom.loop u) : pathAlgebra k (GinzburgQuiver Q)) *
            ofArrow (GinzburgHom.double (Sum.inr a) : GinzburgHom Q v u) *
            ofArrow (GinzburgHom.double (Sum.inl a) : GinzburgHom Q u v)) =
        if u = i then ginzburgMap k (tailBacktrackElem k a) else 0 := by
    intro u v a
    refine Eq.trans (cyclicDerivative_tripledArrow_tail (GinzburgHom.loop i) a) ?_
    have hne1 : (⟨v, u, GinzburgHom.double (Sum.inr a)⟩ :
          Σ x y : GinzburgQuiver Q, x ⟶ y) ≠ ⟨i, i, GinzburgHom.loop i⟩ := by
      intro h; cases h
    have hne2 : (⟨u, v, GinzburgHom.double (Sum.inl a)⟩ :
          Σ x y : GinzburgQuiver Q, x ⟶ y) ≠ ⟨i, i, GinzburgHom.loop i⟩ := by
      intro h; cases h
    rw [ite_eq_right hne1, ite_eq_right hne2, add_zero, add_zero]
    by_cases hu : u = i
    · subst hu; simp [ginzburgMap_tailBacktrackElem_eq]
    · rw [ite_eq_right (fun h ↦ hu (congrArg Sigma.fst h)), ite_eq_right hu]
  simp only [map_sum, map_sub, h1, h2, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  simp [localPreprojectiveRelator_def, map_sub, map_sum]

/-- **Original-arrow cyclic derivative of `tripledPotential`**:
$\partial_{\iota(a)} \widetilde{W} = \iota^*(a)\, t_j - t_i\, \iota^*(a)$ for $a : i \to j$. -/
@[simp, grind =]
theorem cyclicDerivative_double_inl_tripledPotential {i j : Q} (a : i ⟶ j) :
    cyclicDerivative k (GinzburgHom.double (Sum.inl a) : GinzburgHom Q i j)
        (tripledPotential k Q) =
      ofArrow (GinzburgHom.double (Sum.inr a) : GinzburgHom Q j i) *
          ofArrow (GinzburgHom.loop j) -
        ofArrow (GinzburgHom.loop i) *
          ofArrow (GinzburgHom.double (Sum.inr a) : GinzburgHom Q j i) := by
  classical
  rw [tripledPotential_eq_sum_arrows, map_sum]
  have h1 : ∀ (u v : Q) (b : u ⟶ v),
      cyclicDerivative k (GinzburgHom.double (Sum.inl a) : GinzburgHom Q i j)
          ((ofArrow (GinzburgHom.loop v) : pathAlgebra k (GinzburgQuiver Q)) *
            ofArrow (GinzburgHom.double (Sum.inl b) : GinzburgHom Q u v) *
            ofArrow (GinzburgHom.double (Sum.inr b) : GinzburgHom Q v u)) =
        if (⟨u, v, b⟩ : Σ x y : Q, x ⟶ y) = ⟨i, j, a⟩ then
          (ofArrow (GinzburgHom.double (Sum.inr a) : GinzburgHom Q j i) :
              pathAlgebra k (GinzburgQuiver Q)) *
            ofArrow (GinzburgHom.loop j)
        else 0 := by
    intro u v b
    refine Eq.trans
      (cyclicDerivative_tripledArrow_head (GinzburgHom.double (Sum.inl a) : GinzburgHom Q i j) b)
      ?_
    have hne1 : (⟨v, v, GinzburgHom.loop v⟩ : Σ x y : GinzburgQuiver Q, x ⟶ y) ≠
        ⟨i, j, GinzburgHom.double (Sum.inl a)⟩ := by
      intro h; cases h
    have hne2 : (⟨v, u, GinzburgHom.double (Sum.inr b)⟩ : Σ x y : GinzburgQuiver Q, x ⟶ y) ≠
        ⟨i, j, GinzburgHom.double (Sum.inl a)⟩ := by
      intro h; cases h
    rw [ite_eq_right hne1, ite_eq_right hne2, zero_add, add_zero]
    by_cases h : (⟨u, v, b⟩ : Σ x y : Q, x ⟶ y) = ⟨i, j, a⟩
    · cases h; simp
    · have hne' : (⟨u, v, GinzburgHom.double (Sum.inl b)⟩ :
          Σ x y : GinzburgQuiver Q, x ⟶ y) ≠ ⟨i, j, GinzburgHom.double (Sum.inl a)⟩ := by
        intro he; apply h; cases he; rfl
      rw [ite_eq_right hne', ite_eq_right h]
  have h2 : ∀ (u v : Q) (b : u ⟶ v),
      cyclicDerivative k (GinzburgHom.double (Sum.inl a) : GinzburgHom Q i j)
          ((ofArrow (GinzburgHom.loop u) : pathAlgebra k (GinzburgQuiver Q)) *
            ofArrow (GinzburgHom.double (Sum.inr b) : GinzburgHom Q v u) *
            ofArrow (GinzburgHom.double (Sum.inl b) : GinzburgHom Q u v)) =
        if (⟨u, v, b⟩ : Σ x y : Q, x ⟶ y) = ⟨i, j, a⟩ then
          (ofArrow (GinzburgHom.loop i) : pathAlgebra k (GinzburgQuiver Q)) *
            ofArrow (GinzburgHom.double (Sum.inr a) : GinzburgHom Q j i)
        else 0 := by
    intro u v b
    refine Eq.trans
      (cyclicDerivative_tripledArrow_tail (GinzburgHom.double (Sum.inl a) : GinzburgHom Q i j) b)
      ?_
    have hne1 : (⟨u, u, GinzburgHom.loop u⟩ : Σ x y : GinzburgQuiver Q, x ⟶ y) ≠
        ⟨i, j, GinzburgHom.double (Sum.inl a)⟩ := by
      intro h; cases h
    have hne2 : (⟨v, u, GinzburgHom.double (Sum.inr b)⟩ : Σ x y : GinzburgQuiver Q, x ⟶ y) ≠
        ⟨i, j, GinzburgHom.double (Sum.inl a)⟩ := by
      intro h; cases h
    rw [ite_eq_right hne1, ite_eq_right hne2, zero_add, zero_add]
    by_cases h : (⟨u, v, b⟩ : Σ x y : Q, x ⟶ y) = ⟨i, j, a⟩
    · cases h; simp
    · have hne' : (⟨u, v, GinzburgHom.double (Sum.inl b)⟩ :
          Σ x y : GinzburgQuiver Q, x ⟶ y) ≠ ⟨i, j, GinzburgHom.double (Sum.inl a)⟩ := by
        intro he; apply h; cases he; rfl
      rw [ite_eq_right hne', ite_eq_right h]
  simp only [map_sum, map_sub, h1, h2, Finset.sum_sub_distrib, sum_sum_sum_ite_sigma]

/-- **Reverse-arrow cyclic derivative of `tripledPotential`**:
$\partial_{\iota^*(a)} \widetilde{W} = t_j\, \iota(a) - \iota(a)\, t_i$ for $a : i \to j$. -/
@[simp, grind =]
theorem cyclicDerivative_double_inr_tripledPotential {i j : Q} (a : i ⟶ j) :
    cyclicDerivative k (GinzburgHom.double (Sum.inr a) : GinzburgHom Q j i)
        (tripledPotential k Q) =
      ofArrow (GinzburgHom.loop j) *
          ofArrow (GinzburgHom.double (Sum.inl a) : GinzburgHom Q i j) -
        ofArrow (GinzburgHom.double (Sum.inl a) : GinzburgHom Q i j) *
          ofArrow (GinzburgHom.loop i) := by
  classical
  rw [tripledPotential_eq_sum_arrows, map_sum]
  have h1 : ∀ (u v : Q) (b : u ⟶ v),
      cyclicDerivative k (GinzburgHom.double (Sum.inr a) : GinzburgHom Q j i)
          ((ofArrow (GinzburgHom.loop v) : pathAlgebra k (GinzburgQuiver Q)) *
            ofArrow (GinzburgHom.double (Sum.inl b) : GinzburgHom Q u v) *
            ofArrow (GinzburgHom.double (Sum.inr b) : GinzburgHom Q v u)) =
        if (⟨u, v, b⟩ : Σ x y : Q, x ⟶ y) = ⟨i, j, a⟩ then
          (ofArrow (GinzburgHom.loop j) : pathAlgebra k (GinzburgQuiver Q)) *
            ofArrow (GinzburgHom.double (Sum.inl a) : GinzburgHom Q i j)
        else 0 := by
    intro u v b
    refine Eq.trans
      (cyclicDerivative_tripledArrow_head (GinzburgHom.double (Sum.inr a) : GinzburgHom Q j i) b) ?_
    have hne1 : (⟨v, v, GinzburgHom.loop v⟩ : Σ x y : GinzburgQuiver Q, x ⟶ y) ≠
        ⟨j, i, GinzburgHom.double (Sum.inr a)⟩ := fun h ↦ by cases h
    have hne2 : (⟨u, v, GinzburgHom.double (Sum.inl b)⟩ : Σ x y : GinzburgQuiver Q, x ⟶ y) ≠
        ⟨j, i, GinzburgHom.double (Sum.inr a)⟩ := fun h ↦ by cases h
    rw [ite_eq_right hne1, ite_eq_right hne2, zero_add, zero_add]
    by_cases h : (⟨u, v, b⟩ : Σ x y : Q, x ⟶ y) = ⟨i, j, a⟩
    · cases h; simp
    · have hne' : (⟨v, u, GinzburgHom.double (Sum.inr b)⟩ :
          Σ x y : GinzburgQuiver Q, x ⟶ y) ≠ ⟨j, i, GinzburgHom.double (Sum.inr a)⟩ :=
        fun he ↦ h (by cases he; rfl)
      rw [ite_eq_right hne', ite_eq_right h]
  have h2 : ∀ (u v : Q) (b : u ⟶ v),
      cyclicDerivative k (GinzburgHom.double (Sum.inr a) : GinzburgHom Q j i)
          ((ofArrow (GinzburgHom.loop u) : pathAlgebra k (GinzburgQuiver Q)) *
            ofArrow (GinzburgHom.double (Sum.inr b) : GinzburgHom Q v u) *
            ofArrow (GinzburgHom.double (Sum.inl b) : GinzburgHom Q u v)) =
        if (⟨u, v, b⟩ : Σ x y : Q, x ⟶ y) = ⟨i, j, a⟩ then
          (ofArrow (GinzburgHom.double (Sum.inl a) : GinzburgHom Q i j) :
              pathAlgebra k (GinzburgQuiver Q)) *
            ofArrow (GinzburgHom.loop i)
        else 0 := by
    intro u v b
    refine Eq.trans
      (cyclicDerivative_tripledArrow_tail (GinzburgHom.double (Sum.inr a) : GinzburgHom Q j i) b) ?_
    have hne1 : (⟨u, u, GinzburgHom.loop u⟩ : Σ x y : GinzburgQuiver Q, x ⟶ y) ≠
        ⟨j, i, GinzburgHom.double (Sum.inr a)⟩ := fun h ↦ by cases h
    have hne2 : (⟨u, v, GinzburgHom.double (Sum.inl b)⟩ : Σ x y : GinzburgQuiver Q, x ⟶ y) ≠
        ⟨j, i, GinzburgHom.double (Sum.inr a)⟩ := fun h ↦ by cases h
    rw [ite_eq_right hne1, ite_eq_right hne2, zero_add, add_zero]
    by_cases h : (⟨u, v, b⟩ : Σ x y : Q, x ⟶ y) = ⟨i, j, a⟩
    · cases h; simp
    · have hne' : (⟨v, u, GinzburgHom.double (Sum.inr b)⟩ :
          Σ x y : GinzburgQuiver Q, x ⟶ y) ≠ ⟨j, i, GinzburgHom.double (Sum.inr a)⟩ :=
        fun he ↦ h (by cases he; rfl)
      rw [ite_eq_right hne', ite_eq_right h]
  simp only [map_sum, map_sub, h1, h2, Finset.sum_sub_distrib, sum_sum_sum_ite_sigma]

end TripledPotentialCyclicDerivatives

/-! ### Moment-map trace pairing and deformed torus invariance -/

section MomentMapPairing

instance instFintypeGinzburgQuiver {Q : Type*} [Fintype Q] : Fintype (GinzburgQuiver Q) :=
  inferInstanceAs (Fintype Q)

namespace RepSpace

variable {k : Type*} {Q : Type*} [CommRing k] [Quiver Q] [Fintype Q]
  [instHomFin : ∀ i j : Q, Fintype (i ⟶ j)]
variable {V : GinzburgQuiver Q → Type*} [instAdd : ∀ i, AddCommGroup (V i)]
  [instMod : ∀ i, Module k (V i)]

/-- The **Ginzburg moment map** $\mu_v(x) : V_v \to_k V_v$ at vertex $v$ of a representation
$x \in \mathrm{Rep}_k(\widetilde{Q}, V)$, defined over any commutative ring `k` by
$\mu_v(x) = \sum_{a : i \to v} x_{\iota(a)} \circ x_{\iota^*(a)} -
\sum_{a : v \to j} x_{\iota^*(a)} \circ x_{\iota(a)}$. -/
@[expose] noncomputable def ginzburgMomentMap (x : RepSpace k (GinzburgQuiver Q) V)
    (v : GinzburgQuiver Q) : V v →ₗ[k] V v :=
  (∑ i : GinzburgQuiver Q, ∑ a ∈ @Finset.univ (@Quiver.Hom Q _ i v) (instHomFin i v),
      x i v (GinzburgHom.double (Q := Q) (Sum.inl a)) ∘ₗ
        x v i (GinzburgHom.double (Q := Q) (Sum.inr a))) -
    ∑ j : GinzburgQuiver Q, ∑ a ∈ @Finset.univ (@Quiver.Hom Q _ v j) (instHomFin v j),
      x j v (GinzburgHom.double (Q := Q) (Sum.inr a)) ∘ₗ
        x v j (GinzburgHom.double (Q := Q) (Sum.inl a))

/-- Definitional formula for `TauCeti.RepSpace.ginzburgMomentMap`. -/
theorem ginzburgMomentMap_def (x : RepSpace k (GinzburgQuiver Q) V) (v : GinzburgQuiver Q) :
    x.ginzburgMomentMap v =
      (∑ i : GinzburgQuiver Q, ∑ a ∈ @Finset.univ (@Quiver.Hom Q _ i v) (instHomFin i v),
          x i v (GinzburgHom.double (Q := Q) (Sum.inl a)) ∘ₗ
            x v i (GinzburgHom.double (Q := Q) (Sum.inr a))) -
        ∑ j : GinzburgQuiver Q, ∑ a ∈ @Finset.univ (@Quiver.Hom Q _ v j) (instHomFin v j),
          x j v (GinzburgHom.double (Q := Q) (Sum.inr a)) ∘ₗ
            x v j (GinzburgHom.double (Q := Q) (Sum.inl a)) := rfl

end RepSpace

/-- Over a field `k`, `x.ginzburgMomentMap v` agrees with `TauCeti.QuiverRep.momentMap` of the
restricted doubled-quiver representation `x|_{Q̄}`. -/
theorem RepSpace.ginzburgMomentMap_eq_momentMap {k : Type u} {Q : Type v} [Field k]
    [Quiver.{w + 1} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
    {V : GinzburgQuiver Q → Type t} [instAdd : ∀ i, AddCommGroup (V i)]
    [instMod : ∀ i, Module k (V i)]
    (x : RepSpace k (GinzburgQuiver Q) V) (v : GinzburgQuiver Q) :
    x.ginzburgMomentMap v =
      QuiverRep.momentMap k
        (@RepSpace.toQuiverRep k (Symmetrify Q) _ _ V instAdd instMod
          fun i j a ↦ x i j (GinzburgHom.double a)) v := by
  let xD : @RepSpace k (Symmetrify Q) _ _ V instAdd instMod :=
    fun i j a ↦ x i j (GinzburgHom.double a)
  exact Eq.trans (RepSpace.ginzburgMomentMap_def x v)
    (QuiverRep.momentMap_def k (@RepSpace.toQuiverRep k (Symmetrify Q) _ _ V instAdd instMod xD)
      (v : Q)).symm

namespace RepSpace

variable {k : Type*} {Q : Type*} [CommRing k] [Quiver Q] [Fintype Q]
  [instHomFin : ∀ i j : Q, Fintype (i ⟶ j)]
variable {V : GinzburgQuiver Q → Type*} [instAdd : ∀ i, AddCommGroup (V i)]
  [instMod : ∀ i, Module k (V i)]

private theorem linearMap_comp_sum {M : Type*} [AddCommGroup M] [Module k M]
    (f : M →ₗ[k] M) {ι : Type*} (s : Finset ι) (g : ι → (M →ₗ[k] M)) :
    f ∘ₗ (∑ i ∈ s, g i) = ∑ i ∈ s, f ∘ₗ g i :=
  LinearMap.ext fun z ↦ by simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]

/-- **Moment-Map Trace Pairing Theorem**: for every representation
$x \in \mathrm{Rep}_k(\widetilde{Q}, V)$ with finite free vertex modules,
$\mathrm{Tr}_{\widetilde{W}}(x) =
\sum_{v \in Q_0} \mathrm{tr}_k\bigl(x_{t_v} \circ \mu_v(x)\bigr)$. -/
theorem potentialTrace_tripledPotential [∀ i, Module.Free k (V i)] [∀ i, Module.Finite k (V i)]
    (x : RepSpace k (GinzburgQuiver Q) V) :
    x.potentialTrace (tripledPotential k Q) =
      ∑ v : GinzburgQuiver Q,
        LinearMap.trace k (V v)
          (x v v (GinzburgHom.loop (Q := Q) v) ∘ₗ x.ginzburgMomentMap v) := by
  have hl : ∀ {u v : GinzburgQuiver Q} (a : @Quiver.Hom Q _ u v),
      x.potentialTrace
          (ofArrow (GinzburgHom.loop (Q := Q) v) *
            ofArrow (GinzburgHom.double (Q := Q) (Sum.inl a)) *
            ofArrow (GinzburgHom.double (Q := Q) (Sum.inr a))) =
        LinearMap.trace k (V v)
          (x v v (GinzburgHom.loop (Q := Q) v) ∘ₗ
            (x u v (GinzburgHom.double (Q := Q) (Sum.inl a)) ∘ₗ
              x v u (GinzburgHom.double (Q := Q) (Sum.inr a)))) := by
    intro u v a
    rw [ofArrow_mul_ofArrow_mul_ofArrow (Q := GinzburgQuiver Q), potentialTrace_ofPath_closed,
      cycleTrace_def, evalPath_cons, evalPath_cons, evalPath_toPath]
  have hr : ∀ {u v : GinzburgQuiver Q} (a : @Quiver.Hom Q _ u v),
      x.potentialTrace
          (ofArrow (GinzburgHom.loop (Q := Q) u) *
            ofArrow (GinzburgHom.double (Q := Q) (Sum.inr a)) *
            ofArrow (GinzburgHom.double (Q := Q) (Sum.inl a))) =
        LinearMap.trace k (V u)
          (x u u (GinzburgHom.loop (Q := Q) u) ∘ₗ
            (x v u (GinzburgHom.double (Q := Q) (Sum.inr a)) ∘ₗ
              x u v (GinzburgHom.double (Q := Q) (Sum.inl a)))) := by
    intro u v a
    rw [ofArrow_mul_ofArrow_mul_ofArrow (Q := GinzburgQuiver Q), potentialTrace_ofPath_closed,
      cycleTrace_def, evalPath_cons, evalPath_cons, evalPath_toPath]
  refine Eq.trans (congrArg x.potentialTrace (tripledPotential_eq_sum_arrows k Q)) ?_
  simp only [map_sum, map_sub]
  have hsum :
      (∑ i : GinzburgQuiver Q, ∑ j : GinzburgQuiver Q,
          ∑ a ∈ @Finset.univ (@Quiver.Hom Q _ i j) (instHomFin i j),
          (x.potentialTrace
              (ofArrow (GinzburgHom.loop (Q := Q) j) *
                ofArrow (GinzburgHom.double (Q := Q) (Sum.inl a)) *
                ofArrow (GinzburgHom.double (Q := Q) (Sum.inr a))) -
            x.potentialTrace
              (ofArrow (GinzburgHom.loop (Q := Q) i) *
                ofArrow (GinzburgHom.double (Q := Q) (Sum.inr a)) *
                ofArrow (GinzburgHom.double (Q := Q) (Sum.inl a))))) =
        (∑ j : GinzburgQuiver Q,
            LinearMap.trace k (V j)
              (x j j (GinzburgHom.loop (Q := Q) j) ∘ₗ
                ∑ i : GinzburgQuiver Q, ∑ a ∈ @Finset.univ (@Quiver.Hom Q _ i j) (instHomFin i j),
                  x i j (GinzburgHom.double (Q := Q) (Sum.inl a)) ∘ₗ
                    x j i (GinzburgHom.double (Q := Q) (Sum.inr a)))) -
          ∑ i : GinzburgQuiver Q,
            LinearMap.trace k (V i)
              (x i i (GinzburgHom.loop (Q := Q) i) ∘ₗ
                ∑ j : GinzburgQuiver Q, ∑ a ∈ @Finset.univ (@Quiver.Hom Q _ i j) (instHomFin i j),
                  x j i (GinzburgHom.double (Q := Q) (Sum.inr a)) ∘ₗ
                    x i j (GinzburgHom.double (Q := Q) (Sum.inl a))) := by
    simp only [Finset.sum_sub_distrib, linearMap_comp_sum, map_sum]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun a _ ↦ hl a
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun a _ ↦ hr a
  refine hsum.trans ?_
  simp only [ginzburgMomentMap_def, LinearMap.comp_sub, map_sub, Finset.sum_sub_distrib]

end RepSpace

section DeformedTorusInvariance

variable {k : Type*} [CommRing k] {Q : Type*} [Quiver Q]

/-- Deformed torus arrow weights on `GinzburgQuiver Q` associated to invertible edge weights
`t : ∀ {i j : Q}, (i ⟶ j) → kˣ` and loop weight `q : kˣ`, sending `ι(a) ↦ t a`,
`ι*(a) ↦ q⁻¹ * (t a)⁻¹`, and `t_i ↦ q`. -/
@[expose] def ginzburgDeformedWeight (t : ∀ {i j : Q}, (i ⟶ j) → kˣ) (q : kˣ) :
    ∀ {i j : GinzburgQuiver Q}, (i ⟶ j) → k
  | _, _, .double (.inl a) => (t a : k)
  | _, _, .double (.inr a) => ((q⁻¹ * (t a)⁻¹ : kˣ) : k)
  | _, _, .loop _ => (q : k)

/-- Definitional case formula for `TauCeti.ginzburgDeformedWeight`. -/
theorem ginzburgDeformedWeight_def (t : ∀ {i j : Q}, (i ⟶ j) → kˣ) (q : kˣ)
    {i j : Q} (e : GinzburgHom Q i j) :
    ginzburgDeformedWeight t q e = match e with
      | .double (.inl a) => (t a : k)
      | .double (.inr a) => ((q⁻¹ * (t a)⁻¹ : kˣ) : k)
      | .loop _ => (q : k) := by
  rcases e with (a | a) | i <;> rfl

/-- Evaluation of `ginzburgDeformedWeight t q` on an original arrow `ι(a)`. -/
@[simp, grind =]
theorem ginzburgDeformedWeight_double_inl (t : ∀ {i j : Q}, (i ⟶ j) → kˣ) (q : kˣ)
    {i j : Q} (a : i ⟶ j) :
    ginzburgDeformedWeight t q (GinzburgHom.double (Sum.inl a) : GinzburgHom Q i j) = (t a : k) :=
  rfl

/-- Evaluation of `ginzburgDeformedWeight t q` on a formal reverse arrow `ι*(a)`. -/
@[simp, grind =]
theorem ginzburgDeformedWeight_double_inr (t : ∀ {i j : Q}, (i ⟶ j) → kˣ) (q : kˣ)
    {i j : Q} (a : j ⟶ i) :
    ginzburgDeformedWeight t q (GinzburgHom.double (Sum.inr a) : GinzburgHom Q i j) =
      ((q⁻¹ * (t a)⁻¹ : kˣ) : k) := rfl

/-- Evaluation of `ginzburgDeformedWeight t q` on an adjoined loop `t_i`. -/
@[simp, grind =]
theorem ginzburgDeformedWeight_loop (t : ∀ {i j : Q}, (i ⟶ j) → kˣ) (q : kˣ) (i : Q) :
    ginzburgDeformedWeight t q (GinzburgHom.loop i) = (q : k) := rfl

variable [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]

/-- **Deformed torus invariance of the tripled potential**:
`scaleArrowsAlgHom k (ginzburgDeformedWeight t q) (tripledPotential k Q) = tripledPotential k Q`. -/
@[simp, grind =]
theorem scaleArrowsAlgHom_ginzburgDeformedWeight_tripledPotential
    (t : ∀ {i j : Q}, (i ⟶ j) → kˣ) (q : kˣ) :
    scaleArrowsAlgHom k (ginzburgDeformedWeight t q) (tripledPotential k Q) =
      tripledPotential k Q := by
  have hl : ∀ v : Q,
      scaleArrowsAlgHom k (ginzburgDeformedWeight t q)
          (ofArrow (GinzburgHom.loop v)) =
        (q : k) • ofArrow (GinzburgHom.loop v) := fun v ↦
    (scaleArrowsAlgHom_ofArrow (Q := GinzburgQuiver Q) k (ginzburgDeformedWeight t q)
      (GinzburgHom.loop v)).trans (by rw [ginzburgDeformedWeight_loop])
  have hd_inl : ∀ {u v : Q} (a : u ⟶ v),
      scaleArrowsAlgHom k (ginzburgDeformedWeight t q)
          (ofArrow (GinzburgHom.double (Sum.inl a) : GinzburgHom Q u v)) =
        (t a : k) • ofArrow (GinzburgHom.double (Sum.inl a) : GinzburgHom Q u v) := fun a ↦
    (scaleArrowsAlgHom_ofArrow (Q := GinzburgQuiver Q) k (ginzburgDeformedWeight t q)
      (GinzburgHom.double (Sum.inl a) : GinzburgHom Q _ _)).trans
      (by rw [ginzburgDeformedWeight_double_inl])
  have hd_inr : ∀ {u v : Q} (a : u ⟶ v),
      scaleArrowsAlgHom k (ginzburgDeformedWeight t q)
          (ofArrow (GinzburgHom.double (Sum.inr a) : GinzburgHom Q v u)) =
        ((q⁻¹ * (t a)⁻¹ : kˣ) : k) •
          ofArrow (GinzburgHom.double (Sum.inr a) : GinzburgHom Q v u) := fun a ↦
    (scaleArrowsAlgHom_ofArrow (Q := GinzburgQuiver Q) k (ginzburgDeformedWeight t q)
      (GinzburgHom.double (Sum.inr a) : GinzburgHom Q _ _)).trans
      (by rw [ginzburgDeformedWeight_double_inr])
  rw [tripledPotential_eq_sum_arrows, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_sub, map_mul, map_mul, map_mul, map_mul, hl j, hl i, hd_inl a, hd_inr a,
    smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm]
  have h1 : (q : k) * (t a : k) * ((q⁻¹ * (t a)⁻¹ : kˣ) : k) = 1 := by
    rw [← Units.val_mul, ← Units.val_mul, mul_assoc, mul_left_comm (t a), mul_inv_cancel,
      mul_one, mul_inv_cancel, Units.val_one]
  have h2 : (q : k) * ((q⁻¹ * (t a)⁻¹ : kˣ) : k) * (t a : k) = 1 := by
    simp only [← Units.val_mul, mul_assoc, inv_mul_cancel, mul_one, mul_inv_cancel, Units.val_one]
  rw [h1, h2, one_smul, one_smul]

/-- **Deformed torus invariance of the tripled potential trace**:
`(RepSpace.scaleArrows (ginzburgDeformedWeight t q) x).potentialTrace (tripledPotential k Q) =
x.potentialTrace (tripledPotential k Q)`. -/
@[grind =]
theorem RepSpace.potentialTrace_scaleArrows_ginzburgDeformedWeight_tripledPotential
    {V : GinzburgQuiver Q → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [∀ i, Module.Free k (V i)] [∀ i, Module.Finite k (V i)]
    (t : ∀ {i j : Q}, (i ⟶ j) → kˣ) (q : kˣ) (x : RepSpace k (GinzburgQuiver Q) V) :
    (RepSpace.scaleArrows (ginzburgDeformedWeight t q) x).potentialTrace (tripledPotential k Q) =
      x.potentialTrace (tripledPotential k Q) :=
  RepSpace.potentialTrace_scaleArrows_of_scaleArrowsAlgHom_eq_self _ x
    (scaleArrowsAlgHom_ginzburgDeformedWeight_tripledPotential t q)

end DeformedTorusInvariance

end MomentMapPairing

/-! ### Jordan quiver Ginzburg-to-three-loop equivalence and `[Nontrivial]` witnesses -/

section JordanThreeLoop

instance instFintypeOneLoopHom (a b : Quiver.OneLoop) : Fintype (a ⟶ b) :=
  inferInstanceAs (Fintype PUnit)

instance instUniqueOneLoopHom (a b : Quiver.OneLoop) : Unique (a ⟶ b) :=
  inferInstanceAs (Unique PUnit)

instance instUniqueGinzburgOneLoop : Unique (GinzburgQuiver Quiver.OneLoop) :=
  inferInstanceAs (Unique Quiver.OneLoop)

/-- Prefunctor identifying `GinzburgQuiver Quiver.OneLoop` with `PathAlgebra.ThreeLoopQuiver`,
sending `loop .vertex ↦ arrow 0`, `double (inl .loop) ↦ arrow 1`, and
`double (inr .loop) ↦ arrow 2`. -/
@[expose] def ginzburgOneLoopToThreeLoop :
    GinzburgQuiver Quiver.OneLoop ⥤q PathAlgebra.ThreeLoopQuiver where
  obj _ := ThreeLoopQuiver.vertex
  map {_ _} e := match e with
    | .loop _ => ThreeLoopQuiver.arrow 0
    | .double (.inl _) => ThreeLoopQuiver.arrow 1
    | .double (.inr _) => ThreeLoopQuiver.arrow 2

/-- Inverse prefunctor from `PathAlgebra.ThreeLoopQuiver` to `GinzburgQuiver Quiver.OneLoop`. -/
@[expose] def threeLoopToGinzburgOneLoop :
    PathAlgebra.ThreeLoopQuiver ⥤q GinzburgQuiver Quiver.OneLoop where
  obj _ := Quiver.OneLoop.vertex
  map {i j} a := match i, j, a with
    | .vertex, .vertex, ⟨0, _⟩ => GinzburgHom.loop Quiver.OneLoop.vertex
    | .vertex, .vertex, ⟨1, _⟩ => GinzburgHom.double (Sum.inl Quiver.OneLoop.loop)
    | .vertex, .vertex, ⟨2, _⟩ => GinzburgHom.double (Sum.inr Quiver.OneLoop.loop)

theorem ginzburgOneLoopToThreeLoop_comp :
    ginzburgOneLoopToThreeLoop.comp threeLoopToGinzburgOneLoop =
      Prefunctor.id (GinzburgQuiver Quiver.OneLoop) := by
  refine Prefunctor.ext' (fun v ↦ Subsingleton.elim _ _) fun {i j} e ↦ ?_
  cases i; cases j
  refine Eq.trans ?_ (Quiver.homOfEq_rfl _).symm
  rcases e with (a | a) | _ <;>
    [obtain rfl := Subsingleton.elim a Quiver.OneLoop.loop;
     obtain rfl := Subsingleton.elim a Quiver.OneLoop.loop; skip] <;>
    (dsimp [Prefunctor.comp, Prefunctor.id, ginzburgOneLoopToThreeLoop, threeLoopToGinzburgOneLoop]
     rw [ThreeLoopQuiver.arrow_def])

theorem threeLoopToGinzburgOneLoop_comp :
    threeLoopToGinzburgOneLoop.comp ginzburgOneLoopToThreeLoop =
      Prefunctor.id PathAlgebra.ThreeLoopQuiver := by
  refine Prefunctor.ext' (fun v ↦ Subsingleton.elim _ _) fun {i j} a ↦ ?_
  cases i; cases j
  refine Eq.trans ?_ (Quiver.homOfEq_rfl _).symm
  fin_cases a <;>
    dsimp [Prefunctor.comp, Prefunctor.id, threeLoopToGinzburgOneLoop,
      ginzburgOneLoopToThreeLoop] <;>
    rw [ThreeLoopQuiver.arrow_def]

/-- Canonical $k$-algebra isomorphism
`pathAlgebra k (GinzburgQuiver Quiver.OneLoop) ≃ₐ[k] pathAlgebra k ThreeLoopQuiver` sending
`loop .vertex ↦ arrow 0`, `double (inl .loop) ↦ arrow 1`, and `double (inr .loop) ↦ arrow 2`. -/
@[expose] noncomputable def ginzburgOneLoopAlgEquivThreeLoop (k : Type*) [CommSemiring k] :
    pathAlgebra k (GinzburgQuiver Quiver.OneLoop) ≃ₐ[k] pathAlgebra k ThreeLoopQuiver :=
  mapAlgEquiv k ginzburgOneLoopToThreeLoop threeLoopToGinzburgOneLoop
    ginzburgOneLoopToThreeLoop_comp threeLoopToGinzburgOneLoop_comp

/-- Definitional characterization of `ginzburgOneLoopAlgEquivThreeLoop` via
`PathAlgebra.mapAlgEquiv`. -/
theorem ginzburgOneLoopAlgEquivThreeLoop_def (k : Type*) [CommSemiring k] :
    ginzburgOneLoopAlgEquivThreeLoop k =
      mapAlgEquiv k ginzburgOneLoopToThreeLoop threeLoopToGinzburgOneLoop
        ginzburgOneLoopToThreeLoop_comp threeLoopToGinzburgOneLoop_comp := rfl

/-- Image of `ofArrow (GinzburgHom.loop .vertex)` under `ginzburgOneLoopAlgEquivThreeLoop`. -/
theorem ginzburgOneLoopAlgEquivThreeLoop_ofArrow_loop (k : Type*) [CommSemiring k] :
    ginzburgOneLoopAlgEquivThreeLoop k (ofArrow (GinzburgHom.loop Quiver.OneLoop.vertex)) =
      ofArrow (ThreeLoopQuiver.arrow 0) :=
  (mapAlgEquiv_apply k ginzburgOneLoopToThreeLoop threeLoopToGinzburgOneLoop _ _ _).trans
    ((mapAlgHom_ofArrow k ginzburgOneLoopToThreeLoop _
      (GinzburgHom.loop Quiver.OneLoop.vertex)).trans rfl)

/-- Image of `ofArrow (GinzburgHom.double (Sum.inl .loop))` under
`ginzburgOneLoopAlgEquivThreeLoop`. -/
theorem ginzburgOneLoopAlgEquivThreeLoop_ofArrow_double_inl (k : Type*) [CommSemiring k] :
    ginzburgOneLoopAlgEquivThreeLoop k
        (ofArrow (GinzburgHom.double (Sum.inl Quiver.OneLoop.loop) :
          GinzburgHom Quiver.OneLoop .vertex .vertex)) =
      ofArrow (ThreeLoopQuiver.arrow 1) :=
  (mapAlgEquiv_apply k ginzburgOneLoopToThreeLoop threeLoopToGinzburgOneLoop _ _ _).trans
    ((mapAlgHom_ofArrow k ginzburgOneLoopToThreeLoop _
      (GinzburgHom.double (Sum.inl Quiver.OneLoop.loop) :
        GinzburgHom Quiver.OneLoop .vertex .vertex)).trans rfl)

/-- Image of `ofArrow (GinzburgHom.double (Sum.inr .loop))` under
`ginzburgOneLoopAlgEquivThreeLoop`. -/
theorem ginzburgOneLoopAlgEquivThreeLoop_ofArrow_double_inr (k : Type*) [CommSemiring k] :
    ginzburgOneLoopAlgEquivThreeLoop k
        (ofArrow (GinzburgHom.double (Sum.inr Quiver.OneLoop.loop) :
          GinzburgHom Quiver.OneLoop .vertex .vertex)) =
      ofArrow (ThreeLoopQuiver.arrow 2) :=
  (mapAlgEquiv_apply k ginzburgOneLoopToThreeLoop threeLoopToGinzburgOneLoop _ _ _).trans
    ((mapAlgHom_ofArrow k ginzburgOneLoopToThreeLoop _
      (GinzburgHom.double (Sum.inr Quiver.OneLoop.loop) :
        GinzburgHom Quiver.OneLoop .vertex .vertex)).trans rfl)

/-- Simp-normal form of `ginzburgOneLoopAlgEquivThreeLoop` on the loop path. -/
@[simp, grind =]
theorem ginzburgOneLoopAlgEquivThreeLoop_ofPath_loop (k : Type*) [CommSemiring k] :
    ginzburgOneLoopAlgEquivThreeLoop k
        (ofPath ⟨(Quiver.OneLoop.vertex : GinzburgQuiver Quiver.OneLoop),
          (Quiver.OneLoop.vertex : GinzburgQuiver Quiver.OneLoop),
          _root_.Quiver.Hom.toPath (GinzburgHom.loop Quiver.OneLoop.vertex)⟩) =
      ofPath ⟨ThreeLoopQuiver.vertex, ThreeLoopQuiver.vertex, (ThreeLoopQuiver.arrow 0).toPath⟩ :=
  (congrArg (ginzburgOneLoopAlgEquivThreeLoop k) (ofArrow_eq_ofPath _).symm).trans
    ((ginzburgOneLoopAlgEquivThreeLoop_ofArrow_loop k).trans (ofArrow_eq_ofPath _))

/-- Simp-normal form of `ginzburgOneLoopAlgEquivThreeLoop` on the original-arrow path. -/
@[simp, grind =]
theorem ginzburgOneLoopAlgEquivThreeLoop_ofPath_double_inl (k : Type*) [CommSemiring k] :
    ginzburgOneLoopAlgEquivThreeLoop k
        (ofPath ⟨(Quiver.OneLoop.vertex : GinzburgQuiver Quiver.OneLoop),
          (Quiver.OneLoop.vertex : GinzburgQuiver Quiver.OneLoop),
          _root_.Quiver.Hom.toPath (GinzburgHom.double (Sum.inl Quiver.OneLoop.loop) :
            GinzburgHom Quiver.OneLoop .vertex .vertex)⟩) =
      ofPath ⟨ThreeLoopQuiver.vertex, ThreeLoopQuiver.vertex, (ThreeLoopQuiver.arrow 1).toPath⟩ :=
  (congrArg (ginzburgOneLoopAlgEquivThreeLoop k) (ofArrow_eq_ofPath _).symm).trans
    ((ginzburgOneLoopAlgEquivThreeLoop_ofArrow_double_inl k).trans (ofArrow_eq_ofPath _))

/-- Simp-normal form of `ginzburgOneLoopAlgEquivThreeLoop` on the reverse-arrow path. -/
@[simp, grind =]
theorem ginzburgOneLoopAlgEquivThreeLoop_ofPath_double_inr (k : Type*) [CommSemiring k] :
    ginzburgOneLoopAlgEquivThreeLoop k
        (ofPath ⟨(Quiver.OneLoop.vertex : GinzburgQuiver Quiver.OneLoop),
          (Quiver.OneLoop.vertex : GinzburgQuiver Quiver.OneLoop),
          _root_.Quiver.Hom.toPath (GinzburgHom.double (Sum.inr Quiver.OneLoop.loop) :
            GinzburgHom Quiver.OneLoop .vertex .vertex)⟩) =
      ofPath ⟨ThreeLoopQuiver.vertex, ThreeLoopQuiver.vertex, (ThreeLoopQuiver.arrow 2).toPath⟩ :=
  (congrArg (ginzburgOneLoopAlgEquivThreeLoop k) (ofArrow_eq_ofPath _).symm).trans
    ((ginzburgOneLoopAlgEquivThreeLoop_ofArrow_double_inr k).trans (ofArrow_eq_ofPath _))

/-- **Tripled Jordan potential equals the Calabi--Yau cubic potential**: under
`ginzburgOneLoopAlgEquivThreeLoop`, `tripledPotential k Quiver.OneLoop` maps on the nose to
`PathAlgebra.calabiYauCubicPotential k`. -/
@[simp, grind =]
theorem ginzburgOneLoopAlgEquivThreeLoop_tripledPotential (k : Type*) [CommRing k] :
    ginzburgOneLoopAlgEquivThreeLoop k (tripledPotential k Quiver.OneLoop) =
      calabiYauCubicPotential k := by
  rw [tripledPotential_eq_sum_arrows, Fintype.sum_unique, Fintype.sum_unique, Fintype.sum_unique]
  change ginzburgOneLoopAlgEquivThreeLoop k
      (ofArrow (GinzburgHom.loop Quiver.OneLoop.vertex) *
          ofArrow (GinzburgHom.double (Sum.inl Quiver.OneLoop.loop) :
            GinzburgHom Quiver.OneLoop .vertex .vertex) *
          ofArrow (GinzburgHom.double (Sum.inr Quiver.OneLoop.loop) :
            GinzburgHom Quiver.OneLoop .vertex .vertex) -
        ofArrow (GinzburgHom.loop Quiver.OneLoop.vertex) *
          ofArrow (GinzburgHom.double (Sum.inr Quiver.OneLoop.loop) :
            GinzburgHom Quiver.OneLoop .vertex .vertex) *
          ofArrow (GinzburgHom.double (Sum.inl Quiver.OneLoop.loop) :
            GinzburgHom Quiver.OneLoop .vertex .vertex)) =
    calabiYauCubicPotential k
  rw [map_sub, map_mul, map_mul, map_mul, map_mul,
    ginzburgOneLoopAlgEquivThreeLoop_ofArrow_loop,
    ginzburgOneLoopAlgEquivThreeLoop_ofArrow_double_inl,
    ginzburgOneLoopAlgEquivThreeLoop_ofArrow_double_inr, calabiYauCubicPotential_def]

namespace RepSpace

/-- Explicit 2-dimensional witness point in `dimensionRepSpace ℚ (GinzburgQuiver Quiver.OneLoop)
(fun _ ↦ 2)` with `x_{inl} = E₀₁`, `x_{inr} = E₁₀`, and `x_{loop} = E₀₀`. -/
@[expose] def oneLoopTripledWitness :
    dimensionRepSpace ℚ (GinzburgQuiver Quiver.OneLoop) (fun _ ↦ 2) :=
  fun _ _ e ↦ match e with
    | .double (.inl _) =>
      { toFun := fun v i ↦ if i = 0 then v 1 else 0
        map_add' := fun u v ↦ funext fun i ↦ by by_cases h : i = 0 <;> simp [h]
        map_smul' := fun c v ↦ funext fun i ↦ by by_cases h : i = 0 <;> simp [h] }
    | .double (.inr _) =>
      { toFun := fun v i ↦ if i = 1 then v 0 else 0
        map_add' := fun u v ↦ funext fun i ↦ by by_cases h : i = 1 <;> simp [h]
        map_smul' := fun c v ↦ funext fun i ↦ by by_cases h : i = 1 <;> simp [h] }
    | .loop _ =>
      { toFun := fun v i ↦ if i = 0 then v 0 else 0
        map_add' := fun u v ↦ funext fun i ↦ by by_cases h : i = 0 <;> simp [h]
        map_smul' := fun c v ↦ funext fun i ↦ by by_cases h : i = 0 <;> simp [h] }

/-- The potential trace of `tripledPotential ℚ Quiver.OneLoop` at `oneLoopTripledWitness`
equals `1`. -/
@[simp, grind =]
theorem potentialTrace_tripledPotential_oneLoopTripledWitness :
    oneLoopTripledWitness.potentialTrace (tripledPotential ℚ Quiver.OneLoop) = 1 := by
  refine Eq.trans (potentialTrace_tripledPotential oneLoopTripledWitness) ?_
  refine (Fintype.sum_eq_single (Quiver.OneLoop.vertex : GinzburgQuiver Quiver.OneLoop)
    fun w hw ↦ absurd (Subsingleton.elim w _) hw).trans ?_
  let v0 : GinzburgQuiver Quiver.OneLoop := Quiver.OneLoop.vertex
  let eLoop := oneLoopTripledWitness v0 v0 (GinzburgHom.loop Quiver.OneLoop.vertex)
  have hmom_eq := ginzburgMomentMap_def oneLoopTripledWitness v0
  have hmom : eLoop ∘ₗ oneLoopTripledWitness.ginzburgMomentMap v0 = eLoop := by
    rw [hmom_eq,
      Finset.sum_eq_single (a := v0) (fun w _ hw ↦ absurd (Subsingleton.elim w _) hw)
        (fun h ↦ absurd (Finset.mem_univ v0) h),
      Finset.sum_eq_single (a := v0) (fun w _ hw ↦ absurd (Subsingleton.elim w _) hw)
        (fun h ↦ absurd (Finset.mem_univ v0) h),
      Finset.sum_eq_single (a := Quiver.OneLoop.loop)
        (fun a _ ha ↦ absurd (Subsingleton.elim a _) ha)
        (fun h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single (a := Quiver.OneLoop.loop)
        (fun a _ ha ↦ absurd (Subsingleton.elim a _) ha)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
    ext v i; dsimp [eLoop, oneLoopTripledWitness]; fin_cases i <;> simp
  change LinearMap.trace ℚ (Fin 2 → ℚ) (eLoop ∘ₗ oneLoopTripledWitness.ginzburgMomentMap v0) = 1
  rw [hmom, LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ (Fin 2)), Matrix.trace,
    Fin.sum_univ_two]
  dsimp [eLoop, oneLoopTripledWitness]; simp

/-- **Non-vacuity witness (nonzero potential trace)**: `oneLoopTripledWitness.potentialTrace
(tripledPotential ℚ Quiver.OneLoop) ≠ 0`. -/
theorem potentialTrace_tripledPotential_oneLoopTripledWitness_ne_zero :
    oneLoopTripledWitness.potentialTrace (tripledPotential ℚ Quiver.OneLoop) ≠ 0 := by
  rw [potentialTrace_tripledPotential_oneLoopTripledWitness]; exact one_ne_zero

end RepSpace

/-- **Non-vacuity witness (nonzero tripled potential)**: `tripledPotential ℚ Quiver.OneLoop ≠ 0`. -/
theorem tripledPotential_oneLoop_ne_zero : tripledPotential ℚ Quiver.OneLoop ≠ 0 := by
  intro h
  have htr := congrArg RepSpace.oneLoopTripledWitness.potentialTrace h
  rw [map_zero, RepSpace.potentialTrace_tripledPotential_oneLoopTripledWitness] at htr
  exact one_ne_zero htr

end JordanThreeLoop

end TauCeti
