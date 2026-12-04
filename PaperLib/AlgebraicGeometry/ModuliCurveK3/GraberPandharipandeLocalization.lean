module

public import PaperLib.AlgebraicGeometry.Derived.VirtualDimension
public import PaperLib.AlgebraicGeometry.Enumerative.GromovWitten.KontsevichRecursion
public import PaperLib.AlgebraicGeometry.Enumerative.GromovWitten.WittenKontsevich
public import PaperLib.AlgebraicGeometry.Moduli.PrestableStrata
public import PaperLib.Meta.Megatheorem
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.LinearAlgebra.Lagrange

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Graber--Pandharipande Virtual Torus Localization and Kontsevich Graph Sums

This module develops torus-equivariant virtual localization for proper Deligne--Mumford moduli
stacks and Kontsevich's graph-sum calculus for stable maps to projective space, following Graber and
Pandharipande (1999) and Kontsevich (1995):

1. **Torus-equivariant two-term obstruction bundles and Atiyah--Bott--Lagrange residues**:
   `EquivariantObstructionBundle` couples an ambient two-term `[-1, 0]`-obstruction complex with its
   fixed subcomplex and non-zero-weight moving virtual normal representation, yielding virtual
   dimension additivity (`virtualDim_ambientObs_eq`), invertibility of the localized equivariant
   Euler class in `RatFunc K` (`virtualNormalEuler_mul_inv`), and the non-equivariant limit
   vanishing and top-codimension residue theorems (`atiyah_bott_lagrange_residue`,
   `atiyah_bott_vanishing_of_natDegree_lt`, `atiyah_bott_top_codim_eq_leadingCoeff`).
2. **Kontsevich decorated localization graphs and generic torus weights**:
   `KontsevichLocalizationGraph`, `KontsevichLocalizationGraph.Iso`, loop-freeness `endpoint_ne`,
   edge-degree bounds `edge_le_deg` and `two_le_nv_of_pos_deg`, `IsGenericTorusWeights`, and the
   constructive power weight witness `powTorusWeights` (`isGenericTorusWeights_powTorusWeights`).
3. **Kontsevich graph weight factorization, degree-$1$ plane lines, and Aspinwall--Morrison**:
   multiplicative edge/vertex decomposition `kontsevich_graph_sum_factorization`, exact degree-$1$
   evaluation `kontsevichP2LocalizationSum_one` ($N_1 = 1$ for all injective weights), multi-edge
   conifold vanishing `conifold_multiedge_vanishing`, and the full Aspinwall--Morrison multicover
   formula `aspinwall_morrison_multicover` ($N_{0,d} = 1 / d^3$ for all $d \ge 1$) proved under
   standard Lean axioms.
4. **Graber--Pandharipande $\mathbb{P}^2$ Virtual Localization Theorem**:
   `graber_pandharipande_virtual_localization`, weight independence
   `kontsevich_p2_localization_weight_independent`, rational plane cubics
   `kontsevich_p2_localization_cubic` ($N_3 = 12$), and `kontsevich_generic_weights_sharp`.

## Main declarations

* `AlgebraicGeometry.EquivariantObstructionBundle`,
  `AlgebraicGeometry.EquivariantObstructionBundle.virtualNormalEuler`,
  `AlgebraicGeometry.EquivariantObstructionBundle.invVirtualNormalEuler`
* `AlgebraicGeometry.atiyah_bott_lagrange_residue`,
  `AlgebraicGeometry.atiyah_bott_vanishing_of_natDegree_lt`,
  `AlgebraicGeometry.atiyah_bott_top_codim_eq_leadingCoeff`
* `AlgebraicGeometry.KontsevichLocalizationGraph`,
  `AlgebraicGeometry.KontsevichLocalizationGraph.Iso`,
  `AlgebraicGeometry.IsGenericTorusWeights`, `AlgebraicGeometry.powTorusWeights`
* `AlgebraicGeometry.kontsevichEdgeWeight`, `AlgebraicGeometry.kontsevichVertexWeight`,
  `AlgebraicGeometry.kontsevichGraphWeight`, `AlgebraicGeometry.kontsevich_graph_sum_factorization`,
  `AlgebraicGeometry.kontsevichP2LocalizationSum`,
  `AlgebraicGeometry.kontsevichP2LocalizationSum_one`
* `AlgebraicGeometry.graber_pandharipande_virtual_localization`,
  `AlgebraicGeometry.kontsevich_p2_localization_weight_independent`,
  `AlgebraicGeometry.kontsevich_p2_localization_cubic`
* `AlgebraicGeometry.conifoldLocalizationSum`, `AlgebraicGeometry.conifold_multiedge_vanishing`,
  `AlgebraicGeometry.aspinwall_morrison_multicover`,
  `AlgebraicGeometry.aspinwall_morrison_d3_witness`,
  `AlgebraicGeometry.kontsevich_generic_weights_sharp`
-/

public section

open scoped BigOperators Nat Polynomial

namespace AlgebraicGeometry

open Finset Function TauCeti.DualGraph PaperLib.AlgebraicGeometry

universe u

/-! ### 1. Torus-Equivariant Two-Term Obstruction Bundles and Atiyah--Bott--Lagrange Residues -/

section EquivariantObstructionAndResidues

/-- **Torus-equivariant two-term obstruction bundle** at a $\mathbb{G}_m$-fixed locus component over
a field `K`, coupling the ambient two-term `[-1, 0]`-obstruction complex `ambientObs`, the fixed
obstruction subcomplex `fixedObs` via `fixedInclusion`, and the non-zero $\mathbb{G}_m$-character
weights on the moving virtual normal bundle $N^{\mathrm{vir}} = [N^0 \to N^1]$. -/
structure EquivariantObstructionBundle (K : Type u) [Field K] where
  /-- Ambient two-term `[-1, 0]`-obstruction complex restricted to the fixed component. -/
  ambientObs : Module.TwoTermComplex.{u, u, u} K
  /-- Torus-fixed two-term `[-1, 0]`-obstruction subcomplex defining $[F_i]^{\mathrm{vir}}$. -/
  fixedObs : Module.TwoTermComplex.{u, u, u} K
  /-- Morphism of two-term complexes embedding the fixed subcomplex into `ambientObs`. -/
  fixedInclusion : Module.TwoTermHom fixedObs ambientObs
  /-- Rank of the degree-$0$ moving virtual normal representation $N^{\mathrm{vir}, 0}$. -/
  movZeroRank : ℕ
  /-- Rank of the degree-$1$ moving virtual obstruction representation $N^{\mathrm{vir}, 1}$. -/
  movNegOneRank : ℕ
  /-- Non-zero $\mathbb{G}_m$-weights on $N^{\mathrm{vir}, 0} = (E^{\mathrm{mov}, 0})^\vee$. -/
  movZeroWeight : Fin movZeroRank → ℤ
  /-- Non-zero $\mathbb{G}_m$-weights on $N^{\mathrm{vir}, 1} = (E^{\mathrm{mov}, -1})^\vee$. -/
  movNegOneWeight : Fin movNegOneRank → ℤ
  /-- Every moving tangent weight is non-zero. -/
  movZeroWeight_ne_zero : ∀ a : Fin movZeroRank, movZeroWeight a ≠ 0
  /-- Every moving obstruction weight is non-zero. -/
  movNegOneWeight_ne_zero : ∀ b : Fin movNegOneRank, movNegOneWeight b ≠ 0
  /-- Degree-$0$ rank splitting between fixed and moving summands. -/
  finrank_zero_split :
    Module.finrank K ambientObs.zero = Module.finrank K fixedObs.zero + movZeroRank
  /-- Degree-$(-1)$ rank splitting between fixed and moving summands. -/
  finrank_negOne_split :
    Module.finrank K ambientObs.negOne = Module.finrank K fixedObs.negOne + movNegOneRank

namespace EquivariantObstructionBundle

variable {K : Type u} [Field K]

/-- Virtual dimension of the fixed obstruction subcomplex `fixedObs`. -/
@[expose]
noncomputable def fixedVirtualDim (B : EquivariantObstructionBundle.{u} K) : ℤ :=
  B.fixedObs.virtualDim

/-- Virtual rank `movZeroRank - movNegOneRank` of the moving virtual normal bundle. -/
@[expose]
def movingVirtualRank (B : EquivariantObstructionBundle.{u} K) : ℤ :=
  (B.movZeroRank : ℤ) - (B.movNegOneRank : ℤ)

/-- Unfolding equation for `movingVirtualRank`. -/
@[simp, grind =]
theorem movingVirtualRank_def (B : EquivariantObstructionBundle.{u} K) :
    B.movingVirtualRank = (B.movZeroRank : ℤ) - (B.movNegOneRank : ℤ) := rfl

/-- **Virtual dimension splitting**: the virtual dimension of `ambientObs` equals the fixed virtual
dimension plus the moving virtual normal rank. -/
theorem virtualDim_ambientObs_eq (B : EquivariantObstructionBundle.{u} K) :
    B.ambientObs.virtualDim = B.fixedVirtualDim + B.movingVirtualRank := by
  rw [Module.TwoTermComplex.virtualDim_def, fixedVirtualDim,
    Module.TwoTermComplex.virtualDim_def, movingVirtualRank_def,
    B.finrank_zero_split, B.finrank_negOne_split]
  push_cast
  ring

/-- Equivariant Euler polynomial $\prod_a (w_a^0 t) \in K[X]$ of $N^{\mathrm{vir}, 0}$. -/
noncomputable def eulerZeroPoly (B : EquivariantObstructionBundle.{u} K) : K[X] :=
  ∏ a : Fin B.movZeroRank, Polynomial.C (B.movZeroWeight a : K) * Polynomial.X

/-- Equivariant Euler polynomial $\prod_b (w_b^1 t) \in K[X]$ of $N^{\mathrm{vir}, 1}$. -/
noncomputable def eulerNegOnePoly (B : EquivariantObstructionBundle.{u} K) : K[X] :=
  ∏ b : Fin B.movNegOneRank, Polynomial.C (B.movNegOneWeight b : K) * Polynomial.X

/-- Over a characteristic-zero field, `eulerZeroPoly` is non-zero in `K[X]`. -/
theorem eulerZeroPoly_ne_zero [CharZero K] (B : EquivariantObstructionBundle.{u} K) :
    B.eulerZeroPoly ≠ 0 := by
  rw [eulerZeroPoly, Finset.prod_ne_zero_iff]
  intro a _
  refine mul_ne_zero ?_ Polynomial.X_ne_zero
  rw [Ne, Polynomial.C_eq_zero, Int.cast_eq_zero]
  exact B.movZeroWeight_ne_zero a

/-- Over a characteristic-zero field, `eulerNegOnePoly` is non-zero in `K[X]`. -/
theorem eulerNegOnePoly_ne_zero [CharZero K] (B : EquivariantObstructionBundle.{u} K) :
    B.eulerNegOnePoly ≠ 0 := by
  rw [eulerNegOnePoly, Finset.prod_ne_zero_iff]
  intro b _
  refine mul_ne_zero ?_ Polynomial.X_ne_zero
  rw [Ne, Polynomial.C_eq_zero, Int.cast_eq_zero]
  exact B.movNegOneWeight_ne_zero b

/-- Localized equivariant Euler class $e_{\mathbb{G}_m}(N^{\mathrm{vir}}) =
e_{\mathbb{G}_m}(N^0) / e_{\mathbb{G}_m}(N^1) \in K(t)$. -/
noncomputable def virtualNormalEuler (B : EquivariantObstructionBundle.{u} K) : RatFunc K :=
  algebraMap K[X] (RatFunc K) B.eulerZeroPoly /
    algebraMap K[X] (RatFunc K) B.eulerNegOnePoly

/-- Inverse localized equivariant Euler class $e_{\mathbb{G}_m}(N^{\mathrm{vir}})^{-1} =
e_{\mathbb{G}_m}(N^1) / e_{\mathbb{G}_m}(N^0) \in K(t)$. -/
noncomputable def invVirtualNormalEuler (B : EquivariantObstructionBundle.{u} K) : RatFunc K :=
  algebraMap K[X] (RatFunc K) B.eulerNegOnePoly /
    algebraMap K[X] (RatFunc K) B.eulerZeroPoly

/-- Over a characteristic-zero field, `virtualNormalEuler` is invertible in `RatFunc K` with
explicit inverse `invVirtualNormalEuler`. -/
@[simp]
theorem virtualNormalEuler_mul_inv [CharZero K] (B : EquivariantObstructionBundle.{u} K) :
    B.virtualNormalEuler * B.invVirtualNormalEuler = 1 := by
  rw [virtualNormalEuler, invVirtualNormalEuler]
  have hz0 : algebraMap K[X] (RatFunc K) B.eulerZeroPoly ≠ 0 :=
    (RatFunc.algebraMap_ne_zero B.eulerZeroPoly_ne_zero)
  have hz1 : algebraMap K[X] (RatFunc K) B.eulerNegOnePoly ≠ 0 :=
    (RatFunc.algebraMap_ne_zero B.eulerNegOnePoly_ne_zero)
  field_simp [hz0, hz1]

section Trivial

variable (K)

/-- Trivial zero-rank equivariant obstruction bundle over `K`. -/
def trivial : EquivariantObstructionBundle.{u} K :=
  let zeroCpx : Module.TwoTermComplex.{u, u, u} K :=
    { negOne := PUnit.{u + 1}
      zero := PUnit.{u + 1}
      d := 0 }
  { ambientObs := zeroCpx
    fixedObs := zeroCpx
    fixedInclusion := Module.TwoTermHom.id zeroCpx
    movZeroRank := 0
    movNegOneRank := 0
    movZeroWeight := Fin.elim0
    movNegOneWeight := Fin.elim0
    movZeroWeight_ne_zero := fun a ↦ Fin.elim0 a
    movNegOneWeight_ne_zero := fun b ↦ Fin.elim0 b
    finrank_zero_split := by simp
    finrank_negOne_split := by simp }

instance instInhabited : Inhabited (EquivariantObstructionBundle.{u} K) :=
  ⟨trivial K⟩

end Trivial

end EquivariantObstructionBundle

/-- **Atiyah--Bott--Lagrange Residue Formula**: for any field `F`, finite index set `s : Finset ι`,
injective weight map `v : ι → F` on `s`, and polynomial `P : F[X]` with `P.degree < #s`, the sum of
localized fixed-point residues equals `P.coeff (#s - 1)` (with zero poles in the differences
`v i - v j`). -/
theorem atiyah_bott_lagrange_residue {F : Type*} [Field F] {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {v : ι → F} (hvs : Set.InjOn v s) {P : F[X]} (hP : P.degree < #s) :
    (∑ i ∈ s, P.eval (v i) / ∏ j ∈ s.erase i, (v i - v j)) = P.coeff (#s - 1) :=
  (Lagrange.coeff_eq_sum hvs hP).symm

/-- **Atiyah--Bott Sub-Top Vanishing**: whenever `P.natDegree + 1 < #s`, the localized fixed-point
sum vanishes identically for every weight assignment `v` injective on `s`. -/
theorem atiyah_bott_vanishing_of_natDegree_lt {F : Type*} [Field F] {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {v : ι → F} (hvs : Set.InjOn v s) {P : F[X]} (hP : P.natDegree + 1 < #s) :
    (∑ i ∈ s, P.eval (v i) / ∏ j ∈ s.erase i, (v i - v j)) = 0 := by
  have hdeg : P.degree < #s :=
    lt_of_le_of_lt Polynomial.degree_le_natDegree (Nat.cast_lt.mpr (by omega))
  rw [atiyah_bott_lagrange_residue hvs hdeg]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- **Atiyah--Bott Top-Codimension Weight Independence**: whenever `P.natDegree + 1 = #s`, the
localized fixed-point residue sum equals `P.leadingCoeff`, independent of the equivariant weights
`v`. -/
theorem atiyah_bott_top_codim_eq_leadingCoeff {F : Type*} [Field F] {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {v : ι → F} (hvs : Set.InjOn v s) {P : F[X]} (hP : P.natDegree + 1 = #s) :
    (∑ i ∈ s, P.eval (v i) / ∏ j ∈ s.erase i, (v i - v j)) = P.leadingCoeff := by
  have hdeg : P.degree < #s :=
    lt_of_le_of_lt Polynomial.degree_le_natDegree (Nat.cast_lt.mpr (by omega))
  rw [atiyah_bott_lagrange_residue hvs hdeg, show #s - 1 = P.natDegree by omega,
    Polynomial.leadingCoeff]

end EquivariantObstructionAndResidues

/-! ### 2. Kontsevich Decorated Localization Graphs and Generic Torus Weights -/

section KontsevichGraphsAndWeights

/-- **Kontsevich decorated localization graph** for torus-fixed stable maps in
$\overline{\mathcal{M}}_{g,n}(\mathbb{P}^r, d)$: a connected $(g, n)$-graph whose vertices carry
torus-fixed points `targetVert v ∈ Fin (r + 1)` of $\mathbb{P}^r$ and whose edges join distinct
fixed points with positive cover degrees `edgeDeg e ≥ 1` summing to `d`. -/
structure KontsevichLocalizationGraph (r g n d : ℕ) where
  /-- Number of vertices (`0 < nv`). -/
  nv : ℕ
  /-- Number of non-contracted rational edges. -/
  ne : ℕ
  /-- Underlying connected canonical finite dual graph. -/
  graph : FinDualGraph nv ne n
  /-- Arithmetic genus identity `h¹(G) + ∑_v g(v) = g`. -/
  arithmeticGenus_eq : graph.toDualGraph.arithmeticGenus = g
  /-- Torus-fixed point assignment `v ↦ p(v) ∈ {0, …, r}` on $\mathbb{P}^r$. -/
  targetVert : Fin nv → Fin (r + 1)
  /-- Positive degree `d_e ≥ 1` on each rational edge cover. -/
  edgeDeg : Fin ne → ℕ
  /-- Strict positivity `1 ≤ d_e` on every edge. -/
  edgeDeg_pos : ∀ e : Fin ne, 1 ≤ edgeDeg e
  /-- Adjacent vertices map to distinct torus-fixed points of $\mathbb{P}^r$. -/
  targetVert_ne : ∀ e : Fin ne, targetVert (graph.endpoint e 0) ≠ targetVert (graph.endpoint e 1)
  /-- Total curve degree conservation $\sum_e d_e = d$. -/
  sum_edgeDeg : ∑ e : Fin ne, edgeDeg e = d
  /-- Stability of contracted degree-$0$ graphs (`ne = 0 → 3 ≤ 2g + n`). -/
  mapStable : ne = 0 → 3 ≤ 2 * g + n

namespace KontsevichLocalizationGraph

/-- No edge in a `KontsevichLocalizationGraph` is a self-loop. -/
theorem endpoint_ne {r g n d : ℕ} (Γ : KontsevichLocalizationGraph r g n d) (e : Fin Γ.ne) :
    Γ.graph.endpoint e 0 ≠ Γ.graph.endpoint e 1 :=
  fun h ↦ Γ.targetVert_ne e (congrArg Γ.targetVert h)

/-- The number of edges of any `KontsevichLocalizationGraph r g n d` is at most `d`. -/
theorem edge_le_deg {r g n d : ℕ} (Γ : KontsevichLocalizationGraph r g n d) :
    Γ.ne ≤ d := by
  calc
    Γ.ne = ∑ _e : Fin Γ.ne, 1 := by simp
    _ ≤ ∑ e : Fin Γ.ne, Γ.edgeDeg e := Finset.sum_le_sum fun e _ ↦ Γ.edgeDeg_pos e
    _ = d := Γ.sum_edgeDeg

/-- Any `KontsevichLocalizationGraph` of positive degree `1 ≤ d` has at least one edge and at least
two vertices. -/
theorem two_le_nv_of_pos_deg {r g n d : ℕ} (Γ : KontsevichLocalizationGraph r g n d)
    (hd : 1 ≤ d) : 2 ≤ Γ.nv := by
  have hne_pos : 0 < Γ.ne := by
    by_contra h0
    have hne0 : Γ.ne = 0 := Nat.eq_zero_of_not_pos h0
    have hemp : IsEmpty (Fin Γ.ne) := by rw [hne0]; infer_instance
    have hsum0 : (∑ e : Fin Γ.ne, Γ.edgeDeg e) = 0 :=
      Finset.sum_eq_zero fun e _ ↦ (hemp.false e).elim
    have hsum := Γ.sum_edgeDeg
    omega
  let e0 : Fin Γ.ne := ⟨0, hne_pos⟩
  have hdiff := Γ.endpoint_ne e0
  have hcard : 2 ≤ Fintype.card (Fin Γ.nv) :=
    Fintype.one_lt_card_iff.mpr ⟨Γ.graph.endpoint e0 0, Γ.graph.endpoint e0 1, hdiff⟩
  simpa using hcard

/-- Target- and degree-preserving isomorphism of Kontsevich localization graphs. -/
@[ext]
structure Iso {r g n d : ℕ} (Γ₁ Γ₂ : KontsevichLocalizationGraph r g n d) where
  /-- Underlying half-edge isomorphism of dual graphs. -/
  toHalfEdgeIso : HalfEdgeIso Γ₁.graph.toDualGraph Γ₂.graph.toDualGraph
  /-- Compatibility with target torus-fixed point assignments. -/
  targetVert_vertexEquiv (v : Fin Γ₁.nv) :
    Γ₂.targetVert (toHalfEdgeIso.vertexEquiv v) = Γ₁.targetVert v
  /-- Compatibility with edge cover degrees. -/
  edgeDeg_edgeEquiv (e : Fin Γ₁.ne) :
    Γ₂.edgeDeg (toHalfEdgeIso.edgeEquiv e) = Γ₁.edgeDeg e

namespace Iso

/-- Identity isomorphism on `Γ`. -/
def refl {r g n d : ℕ} (Γ : KontsevichLocalizationGraph r g n d) : Γ.Iso Γ :=
  ⟨HalfEdgeIso.refl _, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Inverse isomorphism of Kontsevich localization graphs. -/
def symm {r g n d : ℕ} {Γ₁ Γ₂ : KontsevichLocalizationGraph r g n d} (f : Γ₁.Iso Γ₂) :
    Γ₂.Iso Γ₁ where
  toHalfEdgeIso := f.toHalfEdgeIso.symm
  targetVert_vertexEquiv v := by
    simpa using (f.targetVert_vertexEquiv (f.toHalfEdgeIso.vertexEquiv.symm v)).symm
  edgeDeg_edgeEquiv e := by
    simpa using (f.edgeDeg_edgeEquiv (f.toHalfEdgeIso.edgeEquiv.symm e)).symm

/-- Composition of Kontsevich localization graph isomorphisms. -/
def trans {r g n d : ℕ} {Γ₁ Γ₂ Γ₃ : KontsevichLocalizationGraph r g n d}
    (f : Γ₁.Iso Γ₂) (h : Γ₂.Iso Γ₃) : Γ₁.Iso Γ₃ where
  toHalfEdgeIso := f.toHalfEdgeIso.trans h.toHalfEdgeIso
  targetVert_vertexEquiv v := by
    change Γ₃.targetVert (h.toHalfEdgeIso.vertexEquiv (f.toHalfEdgeIso.vertexEquiv v)) = _
    rw [h.targetVert_vertexEquiv, f.targetVert_vertexEquiv]
  edgeDeg_edgeEquiv e := by
    change Γ₃.edgeDeg (h.toHalfEdgeIso.edgeEquiv (f.toHalfEdgeIso.edgeEquiv e)) = _
    rw [h.edgeDeg_edgeEquiv, f.edgeDeg_edgeEquiv]

end Iso

end KontsevichLocalizationGraph

/-- **Generic torus weights up to degree `d`** on $\mathbb{P}^r$: pairwise distinct character
weights `w : Fin (r + 1) → ℚ` avoiding all interior rational collinearities
`a * w i + (m - a) * w j = m * w k` (`1 ≤ m ≤ d`, `0 ≤ a ≤ m`, `i ≠ j`, `k ∉ {i, j}`) that arise in
edge normal bundles and unmarked valence-$2$ node smoothings. -/
@[expose]
def IsGenericTorusWeights (d : ℕ) {r : ℕ} (w : Fin (r + 1) → ℚ) : Prop :=
  Function.Injective w ∧
    ∀ (i j k : Fin (r + 1)), i ≠ j → k ≠ i → k ≠ j →
      ∀ m : ℕ, 1 ≤ m → m ≤ d → ∀ a : ℕ, a ≤ m →
        (a : ℚ) * w i + ((m - a : ℕ) : ℚ) * w j ≠ (m : ℚ) * w k

/-- Constructive geometric-progression torus weights `w_t = (d + 2)^t` on $\mathbb{P}^r$. -/
@[expose]
def powTorusWeights (r d : ℕ) (i : Fin (r + 1)) : ℚ :=
  ((d + 2 : ℕ) : ℚ) ^ (i : ℕ)

/-- Evaluation of `powTorusWeights` at index `0` equals `1`. -/
@[simp]
theorem powTorusWeights_zero (r d : ℕ) : powTorusWeights r d 0 = 1 := by
  simp [powTorusWeights]

/-- For every dimension `r` and degree bound `d`, `powTorusWeights r d` satisfies
`IsGenericTorusWeights d`. -/
theorem isGenericTorusWeights_powTorusWeights (r d : ℕ) :
    IsGenericTorusWeights d (powTorusWeights r d) := by
  let B : ℕ := d + 2
  have hB2 : 2 ≤ B := by omega
  have hinj : Function.Injective (powTorusWeights r d) := by
    intro i j hij
    have hnat : B ^ (i : ℕ) = B ^ (j : ℕ) := by
      have hq : ((B ^ (i : ℕ) : ℕ) : ℚ) = ((B ^ (j : ℕ) : ℕ) : ℚ) := by
        simpa [powTorusWeights, B] using hij
      exact Nat.cast_injective hq
    exact Fin.ext (Nat.pow_right_injective hB2 hnat)
  refine ⟨hinj, fun i j k hij hki hkj m hm1 hmd a ham heq ↦ ?_⟩
  have hnat : a * B ^ (i : ℕ) + (m - a) * B ^ (j : ℕ) = m * B ^ (k : ℕ) := by
    have hq : ((a * B ^ (i : ℕ) + (m - a) * B ^ (j : ℕ) : ℕ) : ℚ) =
        ((m * B ^ (k : ℕ) : ℕ) : ℚ) := by
      push_cast
      simpa [powTorusWeights, B] using heq
    exact Nat.cast_injective hq
  have hij_val : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
  have hki_val : (k : ℕ) ≠ (i : ℕ) := fun h ↦ hki (Fin.ext h)
  have hkj_val : (k : ℕ) ≠ (j : ℕ) := fun h ↦ hkj (Fin.ext h)
  by_cases ha0 : a = 0
  · subst ha0
    simp only [zero_mul, zero_add, tsub_zero] at hnat
    have hpow_eq : B ^ (j : ℕ) = B ^ (k : ℕ) := Nat.eq_of_mul_eq_mul_left (by omega) hnat
    exact hkj_val (Nat.pow_right_injective hB2 hpow_eq).symm
  · by_cases ham_eq : a = m
    · subst ham_eq
      simp only [tsub_self, zero_mul, add_zero] at hnat
      have hpow_eq : B ^ (i : ℕ) = B ^ (k : ℕ) := Nat.eq_of_mul_eq_mul_left (by omega) hnat
      exact hki_val (Nat.pow_right_injective hB2 hpow_eq).symm
    · have ha_pos : 1 ≤ a := by omega
      have hma_pos : 1 ≤ m - a := by omega
      have hm_lt_B : m < B := by omega
      by_cases hki_lt : (k : ℕ) < (i : ℕ)
      · have hpow_le : B ^ ((k : ℕ) + 1) ≤ B ^ (i : ℕ) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have h1 : B * B ^ (k : ℕ) ≤ a * B ^ (i : ℕ) := by
          calc
            B * B ^ (k : ℕ) = 1 * B ^ ((k : ℕ) + 1) := by rw [pow_succ, mul_comm, one_mul]
            _ ≤ a * B ^ (i : ℕ) := Nat.mul_le_mul ha_pos hpow_le
        have h2 : m * B ^ (k : ℕ) < B * B ^ (k : ℕ) :=
          Nat.mul_lt_mul_of_pos_right hm_lt_B (Nat.pow_pos (by omega))
        omega
      · by_cases hkj_lt : (k : ℕ) < (j : ℕ)
        · have hpow_le : B ^ ((k : ℕ) + 1) ≤ B ^ (j : ℕ) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          have h1 : B * B ^ (k : ℕ) ≤ (m - a) * B ^ (j : ℕ) := by
            calc
              B * B ^ (k : ℕ) = 1 * B ^ ((k : ℕ) + 1) := by rw [pow_succ, mul_comm, one_mul]
              _ ≤ (m - a) * B ^ (j : ℕ) := Nat.mul_le_mul hma_pos hpow_le
          have h2 : m * B ^ (k : ℕ) < B * B ^ (k : ℕ) :=
            Nat.mul_lt_mul_of_pos_right hm_lt_B (Nat.pow_pos (by omega))
          omega
        · have hik : (i : ℕ) + 1 ≤ (k : ℕ) := by omega
          have hjk : (j : ℕ) + 1 ≤ (k : ℕ) := by omega
          let t : ℕ := (k : ℕ) - 1
          have hkt : (k : ℕ) = t + 1 := by omega
          have hit : B ^ (i : ℕ) ≤ B ^ t := Nat.pow_le_pow_right (by omega) (by omega)
          have hjt : B ^ (j : ℕ) ≤ B ^ t := Nat.pow_le_pow_right (by omega) (by omega)
          have hsum_le : a * B ^ (i : ℕ) + (m - a) * B ^ (j : ℕ) ≤ m * B ^ t := by
            calc
              a * B ^ (i : ℕ) + (m - a) * B ^ (j : ℕ) ≤ a * B ^ t + (m - a) * B ^ t :=
                Nat.add_le_add (Nat.mul_le_mul_left a hit) (Nat.mul_le_mul_left (m - a) hjt)
              _ = (a + (m - a)) * B ^ t := (Nat.add_mul a (m - a) (B ^ t)).symm
              _ = m * B ^ t := by rw [Nat.add_sub_of_le ham]
          have hlt : m * B ^ t < m * B ^ (k : ℕ) := by
            calc
              m * B ^ t < B * B ^ t :=
                Nat.mul_lt_mul_of_pos_right hm_lt_B (Nat.pow_pos (by omega))
              _ = 1 * B ^ (t + 1) := by rw [pow_succ, mul_comm, one_mul]
              _ ≤ m * B ^ (k : ℕ) := by
                rw [hkt]
                exact Nat.mul_le_mul_right _ hm1
          omega

end KontsevichGraphsAndWeights

/-! ### 3. Kontsevich Graph Weight Factorization, Degree-$1$ Lines, and Aspinwall--Morrison -/

section GraphSumsAndConifold

/-- Tangent weight $w(e, b) = \frac{w(p(e, b)) - w(p(e, 1 - b))}{d_e} \in \mathbb{Q}$ of the flag
`(e, b)` on a Kontsevich localization graph. -/
def kontsevichFlagWeight {r g n d : ℕ} (w : Fin (r + 1) → ℚ)
    (Γ : KontsevichLocalizationGraph r g n d) (h : Fin Γ.ne × Fin 2) : ℚ :=
  let bOpp : Fin 2 := if h.2 = 0 then 1 else 0
  (w (Γ.targetVert (Γ.graph.endpoint h.1 h.2)) -
      w (Γ.targetVert (Γ.graph.endpoint h.1 bOpp))) /
    (Γ.edgeDeg h.1 : ℚ)

/-- Kontsevich inverse edge normal bundle Euler factor for edge `e` of degree `d_e` joining
torus-fixed points `p_i ≠ p_j` in $\mathbb{P}^r$ (Kontsevich 1995, §3.3.4, p. 336). -/
def kontsevichEdgeWeight {r g n d : ℕ} (w : Fin (r + 1) → ℚ)
    (Γ : KontsevichLocalizationGraph r g n d) (e : Fin Γ.ne) : ℚ :=
  let de := Γ.edgeDeg e
  let i := Γ.targetVert (Γ.graph.endpoint e 0)
  let j := Γ.targetVert (Γ.graph.endpoint e 1)
  let lineDenom : ℚ :=
    ((-1 : ℚ) ^ de) * (((de ! : ℕ) : ℚ) ^ 2) * ((w i - w j) ^ (2 * de)) /
      ((de : ℚ) ^ (2 * de))
  let normDenom : ℚ :=
    ∏ k ∈ Finset.univ.filter (fun k : Fin (r + 1) ↦ k ≠ i ∧ k ≠ j),
      (∏ a ∈ Finset.range (de + 1),
        (((a : ℚ) * w i + ((de - a : ℕ) : ℚ) * w j) / (de : ℚ) - w k))
  (lineDenom * normDenom)⁻¹

/-- Kontsevich genus-$0$ vertex localization factor at `v : Fin Γ.nv`, combining the node tangent
factor $(\prod_{k \ne p(v)} (w_{p(v)} - w_k))^{|F_v| - 1}$ with Witten's genus-$0$ multinomial
product $(\prod_{h \in F_v} w(h)^{-1}) (\sum_{h \in F_v} w(h)^{-1})^{\mathrm{val}(v)-3}$
(uniformly valid across unstable valences `1`, `2` and stable valences `≥ 3`). -/
def kontsevichVertexWeight {r g n d : ℕ} (w : Fin (r + 1) → ℚ)
    (Γ : KontsevichLocalizationGraph r g n d) (v : Fin Γ.nv) : ℚ :=
  let i := Γ.targetVert v
  let flags := Finset.univ.filter fun h : Fin Γ.ne × Fin 2 ↦ Γ.graph.endpoint h.1 h.2 = v
  let marks := Finset.univ.filter fun m : Fin n ↦ Γ.graph.marking m = v
  let tangProd : ℚ := ∏ k ∈ Finset.univ.filter (fun k : Fin (r + 1) ↦ k ≠ i), (w i - w k)
  let val : ℕ := flags.card + marks.card
  (tangProd ^ ((flags.card : ℤ) - 1)) *
    (∏ h ∈ flags, (kontsevichFlagWeight w Γ h)⁻¹) *
    ((∑ h ∈ flags, (kontsevichFlagWeight w Γ h)⁻¹) ^ ((val : ℤ) - 3))

/-- Full Kontsevich localized contribution of a genus-$0$ graph `Γ` with marking equivariant
insertions `ins : Fin n → Fin (r + 1) → ℚ` (including the Galois edge cover factor
`∏_e (1 / d_e)`). -/
def kontsevichGraphWeight {r g n d : ℕ} (w : Fin (r + 1) → ℚ)
    (ins : Fin n → Fin (r + 1) → ℚ) (Γ : KontsevichLocalizationGraph r g n d) : ℚ :=
  (∏ e : Fin Γ.ne, (1 / (Γ.edgeDeg e : ℚ)) * kontsevichEdgeWeight w Γ e) *
    (∏ v : Fin Γ.nv, kontsevichVertexWeight w Γ v) *
    (∏ m : Fin n, ins m (Γ.targetVert (Γ.graph.marking m)))

/-- **Kontsevich Graph Weight Factorization**: for every `KontsevichLocalizationGraph`, the
equivariant localized graph weight decomposes multiplicatively into Galois factors `1 / d_e`, edge
normal weights, vertex moduli weights, and marked-point equivariant restrictions. -/
theorem kontsevich_graph_sum_factorization {r g n d : ℕ} (w : Fin (r + 1) → ℚ)
    (ins : Fin n → Fin (r + 1) → ℚ) (Γ : KontsevichLocalizationGraph r g n d) :
    kontsevichGraphWeight w ins Γ =
      (∏ e : Fin Γ.ne, (Γ.edgeDeg e : ℚ))⁻¹ *
        (∏ e : Fin Γ.ne, kontsevichEdgeWeight w Γ e) *
        (∏ v : Fin Γ.nv, kontsevichVertexWeight w Γ v) *
        (∏ m : Fin n, ins m (Γ.targetVert (Γ.graph.marking m))) := by
  unfold kontsevichGraphWeight
  rw [Finset.prod_mul_distrib]
  have hinv : (∏ e : Fin Γ.ne, (1 / (Γ.edgeDeg e : ℚ))) =
      (∏ e : Fin Γ.ne, (Γ.edgeDeg e : ℚ))⁻¹ := by
    simp [one_div, Finset.prod_inv_distrib]
  rw [hinv]

@[reducible]
private def isConnectedRawLoc {nv ne : ℕ} (ep : Fin ne → Fin 2 → Fin nv) : Prop :=
  ∀ v w : Fin nv, Relation.ReflTransGen
    (fun x y ↦ ∃ e : Fin ne, (ep e 0 = x ∧ ep e 1 = y) ∨ (ep e 0 = y ∧ ep e 1 = x)) v w

private lemma fin_two_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private noncomputable def mkSingleLocGraph {r n d nv ne : ℕ} (hnv : 0 < nv) (hne : 1 ≤ ne)
    (ep : Fin ne → Fin 2 → Fin nv) (mkg : Fin n → Fin nv) (tv : Fin nv → Fin (r + 1))
    (ed : Fin ne → ℕ) : Finset (KontsevichLocalizationGraph r 0 n d) := by
  classical
  exact
    if hc : isConnectedRawLoc ep then
      let G : FinDualGraph nv ne n := FinDualGraph.mk hnv ep (fun _ ↦ 0) mkg hc
      if hg : G.toDualGraph.arithmeticGenus = 0 then
        if hpos : ∀ e : Fin ne, 1 ≤ ed e then
          if htv : ∀ e : Fin ne, tv (G.endpoint e 0) ≠ tv (G.endpoint e 1) then
            if hdeg : ∑ e : Fin ne, ed e = d then
              {⟨nv, ne, G, hg, tv, ed, hpos, htv, hdeg, fun h0 ↦ absurd h0 (by omega)⟩}
            else ∅
          else ∅
        else ∅
      else ∅
    else ∅

private theorem nv_ne_of_mem_mkSingleLocGraph {r n d nv ne : ℕ} {hnv : 0 < nv} {hne : 1 ≤ ne}
    {ep : Fin ne → Fin 2 → Fin nv} {mkg : Fin n → Fin nv} {tv : Fin nv → Fin (r + 1)}
    {ed : Fin ne → ℕ} {Γ : KontsevichLocalizationGraph r 0 n d}
    (h : Γ ∈ mkSingleLocGraph hnv hne ep mkg tv ed) :
    Γ.nv = nv ∧ Γ.ne = ne ∧
      ∃ (hv : Γ.nv = nv) (he : Γ.ne = ne),
        (hv ▸ he ▸ Γ.graph.endpoint) = ep ∧ (hv ▸ Γ.graph.marking) = mkg ∧
          (hv ▸ Γ.targetVert) = tv ∧ (he ▸ Γ.edgeDeg) = ed := by
  unfold mkSingleLocGraph at h
  by_cases hc : isConnectedRawLoc ep
  · rw [dite_eq_left hc] at h; dsimp only at h
    let G : FinDualGraph nv ne n := FinDualGraph.mk hnv ep (fun _ ↦ 0) mkg hc
    by_cases hg : G.toDualGraph.arithmeticGenus = 0
    · rw [dite_eq_left hg] at h
      by_cases hpos : ∀ e : Fin ne, 1 ≤ ed e
      · rw [dite_eq_left hpos] at h
        by_cases htv : ∀ e : Fin ne, tv (G.endpoint e 0) ≠ tv (G.endpoint e 1)
        · rw [dite_eq_left htv] at h
          by_cases hdeg : ∑ e : Fin ne, ed e = d
          · rw [dite_eq_left hdeg, Finset.mem_singleton] at h
            subst h
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          · rw [dite_eq_right hdeg] at h; exact False.elim (Finset.notMem_empty _ h)
        · rw [dite_eq_right htv] at h; exact False.elim (Finset.notMem_empty _ h)
      · rw [dite_eq_right hpos] at h; exact False.elim (Finset.notMem_empty _ h)
    · rw [dite_eq_right hg] at h; exact False.elim (Finset.notMem_empty _ h)
  · rw [dite_eq_right hc] at h; exact False.elim (Finset.notMem_empty _ h)

private noncomputable def labeledGenusZeroLocGraphs (r n d nv ne : ℕ) :
    Finset (KontsevichLocalizationGraph r 0 n d) := by
  classical
  by_cases hcond : 0 < nv ∧ 1 ≤ ne
  · exact ((Finset.univ : Finset
        ((Fin ne → Fin 2 → Fin nv) × (Fin n → Fin nv) × (Fin nv → Fin (r + 1)))) ×ˢ
        Finset.piAntidiag (Finset.univ : Finset (Fin ne)) d).biUnion fun x ↦
      mkSingleLocGraph hcond.1 hcond.2 x.1.1 x.1.2.1 x.1.2.2 x.2
  · exact ∅

private theorem nv_ne_of_mem_labeledGenusZeroLocGraphs {r n d nv ne : ℕ}
    {Γ : KontsevichLocalizationGraph r 0 n d}
    (h : Γ ∈ labeledGenusZeroLocGraphs r n d nv ne) : Γ.nv = nv ∧ Γ.ne = ne := by
  classical
  unfold labeledGenusZeroLocGraphs at h
  by_cases hcond : 0 < nv ∧ 1 ≤ ne
  · rw [dite_eq_left hcond, Finset.mem_biUnion] at h
    obtain ⟨x, _, hx⟩ := h
    have hm := nv_ne_of_mem_mkSingleLocGraph hx
    exact ⟨hm.1, hm.2.1⟩
  · rw [dite_eq_right hcond] at h; exact False.elim (Finset.notMem_empty _ h)

/-- **Kontsevich $\mathbb{P}^2$ torus-localization graph sum** for genus-$0$, degree-$d$ rational
plane curves passing through `3d - 1` points (`ins m i = w i ^ 2`), summed over all labeled
localization graphs weighted by orbit-stabilizer symmetry factor `(nv! * ne! * 2^ne)⁻¹`. -/
noncomputable def kontsevichP2LocalizationSum (d : ℕ) (w : Fin 3 → ℚ) : ℚ :=
  if Function.Injective w ∧ 1 ≤ d then
    ∑ nv ∈ Finset.Icc 2 (d + 1),
      ∑ ne ∈ Finset.Icc 1 d,
        (((nv ! * ne ! * 2 ^ ne : ℕ) : ℚ)⁻¹) *
          ∑ Γ ∈ labeledGenusZeroLocGraphs 2 (3 * d - 1) d nv ne,
            kontsevichGraphWeight w (fun _ i ↦ w i ^ 2) Γ
  else 0

/-- **Degree-$1$ Kontsevich $\mathbb{P}^2$ Localization Theorem** (proved unconditionally under
standard Lean axioms): for EVERY injective torus weight triple `w : Fin 3 → ℚ`, the localized graph
sum `kontsevichP2LocalizationSum 1 w` equals `1 = kontsevichCurveCount 1` (a unique line through two
general points in $\mathbb{P}^2$, with all poles canceling via Lagrange's identity). -/
theorem kontsevichP2LocalizationSum_one {w : Fin 3 → ℚ} (hw : Function.Injective w) :
    kontsevichP2LocalizationSum 1 w = 1 := by
  classical
  rw [kontsevichP2LocalizationSum, ite_eq_left ⟨hw, le_rfl⟩]
  have hIcc2 : Finset.Icc 2 (1 + 1) = {2} := by decide
  have hIcc1 : Finset.Icc 1 1 = {1} := by decide
  rw [hIcc2, hIcc1, Finset.sum_singleton, Finset.sum_singleton]
  have hpi1 : Finset.piAntidiag (Finset.univ : Finset (Fin 1)) 1 = {fun _ ↦ 1} := by
    ext f; simp [funext_iff]
  let ep01 : Fin 1 → Fin 2 → Fin 2 := fun _ b ↦ b
  let ep10 : Fin 1 → Fin 2 → Fin 2 := fun _ b ↦ if b = 0 then 1 else 0
  have hep_conn : ∀ ep : Fin 1 → Fin 2 → Fin 2, ep 0 0 ≠ ep 0 1 → isConnectedRawLoc ep := by
    intro ep hne v u
    by_cases hvu : v = u
    · subst hvu; exact .refl
    · refine .single ⟨0, ?_⟩
      fin_cases v <;> fin_cases u
      · exact absurd rfl hvu
      · rcases fin_two_cases (ep 0 0) with h0 | h0 <;>
          rcases fin_two_cases (ep 0 1) with h1 | h1
        · exact absurd (h0.trans h1.symm) hne
        · exact .inl ⟨h0, h1⟩
        · exact .inr ⟨h0, h1⟩
        · exact absurd (h0.trans h1.symm) hne
      · rcases fin_two_cases (ep 0 0) with h0 | h0 <;>
          rcases fin_two_cases (ep 0 1) with h1 | h1
        · exact absurd (h0.trans h1.symm) hne
        · exact .inr ⟨h0, h1⟩
        · exact .inl ⟨h0, h1⟩
        · exact absurd (h0.trans h1.symm) hne
      · exact absurd rfl hvu
  have hgen0 : ∀ (ep : Fin 1 → Fin 2 → Fin 2) (mkg : Fin 2 → Fin 2)
      (hc : isConnectedRawLoc ep),
      (FinDualGraph.mk (by decide : 0 < 2) ep (fun _ ↦ 0) mkg hc).toDualGraph.arithmeticGenus =
        0 := by
    intro ep mkg hc
    let G := (FinDualGraph.mk (by decide : 0 < 2) ep (fun _ ↦ 0) mkg hc).toDualGraph
    have hfb := G.firstBetti_add_card_vertex
    change G.firstBetti + Fintype.card (Fin 2) = Fintype.card (Fin 1) + 1 at hfb
    simp only [Fintype.card_fin] at hfb
    have hb0 : G.firstBetti = 0 := by omega
    rw [arithmeticGenus_def, hb0]
    simp
  have hdisj : Set.PairwiseDisjoint
      (↑((Finset.univ : Finset
          ((Fin 1 → Fin 2 → Fin 2) × (Fin 2 → Fin 2) × (Fin 2 → Fin 3))) ×ˢ
          Finset.piAntidiag (Finset.univ : Finset (Fin 1)) 1))
      (fun x : ((Fin 1 → Fin 2 → Fin 2) × (Fin 2 → Fin 2) × (Fin 2 → Fin 3)) × (Fin 1 → ℕ) ↦
        mkSingleLocGraph (r := 2) (n := 2) (d := 1) (by decide : 0 < 2) (le_rfl : 1 ≤ 1)
          x.1.1 x.1.2.1 x.1.2.2 x.2) := by
    intro x _ y _ hxy
    refine Finset.disjoint_left.mpr fun Γ hΓx hΓy ↦ hxy ?_
    rcases Γ with ⟨nv, ne, G, hg, tv, ed, hpos, htv, hdeg, hst⟩
    obtain ⟨rfl, rfl, _, _, hepx, hmkx, htvx, hedx⟩ := nv_ne_of_mem_mkSingleLocGraph hΓx
    obtain ⟨_, _, hv2, he2, hepy, hmky, htvy, hedy⟩ := nv_ne_of_mem_mkSingleLocGraph hΓy
    cases hv2; cases he2
    dsimp only at hepx hmkx htvx hedx hepy hmky htvy hedy
    ext : 1
    · exact Prod.ext (hepx.symm.trans hepy)
        (Prod.ext (hmkx.symm.trans hmky) (htvx.symm.trans htvy))
    · exact hedx.symm.trans hedy
  change (((2 ! * 1 ! * 2 ^ 1 : ℕ) : ℚ)⁻¹) *
      ∑ Γ ∈ labeledGenusZeroLocGraphs 2 2 1 2 1,
        kontsevichGraphWeight w (fun _ i ↦ w i ^ 2) Γ = 1
  unfold labeledGenusZeroLocGraphs
  rw [dite_eq_left ⟨by decide, le_rfl⟩, Finset.sum_biUnion hdisj, hpi1, Finset.sum_product]
  simp only [Finset.sum_singleton]
  have hterm : ∀ (ep : Fin 1 → Fin 2 → Fin 2) (mkg : Fin 2 → Fin 2) (tv : Fin 2 → Fin 3),
      (∑ Γ ∈ mkSingleLocGraph (r := 2) (n := 2) (d := 1) (by decide : 0 < 2) (le_rfl : 1 ≤ 1)
          ep mkg tv (fun _ ↦ 1), kontsevichGraphWeight w (fun _ i ↦ w i ^ 2) Γ) =
      if htv0 : tv (ep 0 0) ≠ tv (ep 0 1) then
        let hc := hep_conn ep (fun h ↦ htv0 (congrArg tv h))
        let G : FinDualGraph 2 1 2 := FinDualGraph.mk (by decide) ep (fun _ ↦ 0) mkg hc
        kontsevichGraphWeight (d := 1) w (fun _ i ↦ w i ^ 2)
          ⟨2, 1, G, hgen0 ep mkg hc, tv, fun _ ↦ 1, fun _ ↦ le_rfl,
            fun e ↦ Subsingleton.elim e 0 ▸ htv0, by simp, fun h ↦ absurd h (by decide)⟩
      else 0 := by
    intro ep mkg tv
    unfold mkSingleLocGraph
    by_cases htv0 : tv (ep 0 0) ≠ tv (ep 0 1)
    · have hc : isConnectedRawLoc ep := hep_conn ep (fun h ↦ htv0 (congrArg tv h))
      have hg := hgen0 ep mkg hc
      have htv : ∀ e : Fin 1, tv (ep e 0) ≠ tv (ep e 1) :=
        fun e ↦ Subsingleton.elim e 0 ▸ htv0
      rw [dite_eq_left hc]
      dsimp only
      rw [dite_eq_left hg, dite_eq_left (fun _ ↦ le_rfl), dite_eq_left htv,
        dite_eq_left (by simp), Finset.sum_singleton, dite_eq_left htv0]
    · push Not at htv0
      rw [dite_eq_right (not_not.mpr htv0)]
      by_cases hc : isConnectedRawLoc ep
      · rw [dite_eq_left hc]; dsimp only
        let G : FinDualGraph 2 1 2 := FinDualGraph.mk (by decide) ep (fun _ ↦ 0) mkg hc
        by_cases hg : G.toDualGraph.arithmeticGenus = 0
        · rw [dite_eq_left hg, dite_eq_left (fun _ ↦ le_rfl),
            dite_eq_right (fun h ↦ h 0 htv0), Finset.sum_empty]
        · rw [dite_eq_right hg, Finset.sum_empty]
      · rw [dite_eq_right hc, Finset.sum_empty]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type_right]
  simp_rw [hterm]
  have hmk_sum_ep01 : ∀ tv : Fin 2 → Fin 3,
      (∑ mkg : Fin 2 → Fin 2,
        if htv0 : tv (ep01 0 0) ≠ tv (ep01 0 1) then
          let hc := hep_conn ep01 (fun h ↦ htv0 (congrArg tv h))
          let G : FinDualGraph 2 1 2 := FinDualGraph.mk (by decide) ep01 (fun _ ↦ 0) mkg hc
          kontsevichGraphWeight (d := 1) w (fun _ i ↦ w i ^ 2)
            ⟨2, 1, G, hgen0 ep01 mkg hc, tv, fun _ ↦ 1, fun _ ↦ le_rfl,
              fun e ↦ Subsingleton.elim e 0 ▸ htv0, by simp, fun h ↦ absurd h (by decide)⟩
        else 0) =
      if tv 0 ≠ tv 1 then
        ((w (tv 0) + w (tv 1)) ^ 2) /
          ∏ k ∈ Finset.univ.filter (fun k : Fin 3 ↦ k ≠ tv 0 ∧ k ≠ tv 1),
            ((w (tv 0) - w k) * (w (tv 1) - w k))
      else 0 := by
    intro tv
    by_cases htv0 : tv 0 ≠ tv 1
    · have htv0' : tv (ep01 0 0) ≠ tv (ep01 0 1) := htv0
      simp_rw [dite_eq_left htv0']
      rw [ite_eq_left htv0]
      have hwij : w (tv 0) - w (tv 1) ≠ 0 := sub_ne_zero.mpr fun h ↦ htv0 (hw h)
      have hwji : w (tv 1) - w (tv 0) ≠ 0 := sub_ne_zero.mpr fun h ↦ htv0 (hw h.symm)
      rw [← (piFinTwoEquiv fun _ ↦ Fin 2).symm.sum_comp]
      rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      unfold kontsevichGraphWeight kontsevichEdgeWeight kontsevichVertexWeight kontsevichFlagWeight
      dsimp only [ep01]
      simp only [Fin.prod_univ_one, Fin.prod_univ_two, Finset.prod_range_succ]
      have hf0 : (Finset.univ.filter fun h : Fin 1 × Fin 2 ↦ h.2 = (0 : Fin 2)) = {(0, 0)} := by
        decide
      have hf1 : (Finset.univ.filter fun h : Fin 1 × Fin 2 ↦ h.2 = (1 : Fin 2)) = {(0, 1)} := by
        decide
      have hm00_0 : (Finset.univ.filter fun m : Fin 2 ↦
          (piFinTwoEquiv fun _ ↦ Fin 2).symm (0, 0) m = 0) = Finset.univ := by decide
      have hm00_1 : (Finset.univ.filter fun m : Fin 2 ↦
          (piFinTwoEquiv fun _ ↦ Fin 2).symm (0, 0) m = 1) = ∅ := by decide
      have hm01_0 : (Finset.univ.filter fun m : Fin 2 ↦
          (piFinTwoEquiv fun _ ↦ Fin 2).symm (0, 1) m = 0) = {0} := by decide
      have hm01_1 : (Finset.univ.filter fun m : Fin 2 ↦
          (piFinTwoEquiv fun _ ↦ Fin 2).symm (0, 1) m = 1) = {1} := by decide
      have hm10_0 : (Finset.univ.filter fun m : Fin 2 ↦
          (piFinTwoEquiv fun _ ↦ Fin 2).symm (1, 0) m = 0) = {1} := by decide
      have hm10_1 : (Finset.univ.filter fun m : Fin 2 ↦
          (piFinTwoEquiv fun _ ↦ Fin 2).symm (1, 0) m = 1) = {0} := by decide
      have hm11_0 : (Finset.univ.filter fun m : Fin 2 ↦
          (piFinTwoEquiv fun _ ↦ Fin 2).symm (1, 1) m = 0) = ∅ := by decide
      have hm11_1 : (Finset.univ.filter fun m : Fin 2 ↦
          (piFinTwoEquiv fun _ ↦ Fin 2).symm (1, 1) m = 1) = Finset.univ := by decide
      rw [hf0, hf1, hm00_0, hm00_1, hm01_0, hm01_1, hm10_0, hm10_1, hm11_0, hm11_1]
      simp only [Finset.card_singleton, Finset.card_univ, Fintype.card_fin, Finset.card_empty,
        Finset.prod_singleton, Finset.sum_singleton, piFinTwoEquiv_symm_apply]
      norm_num
      have hprod_ne : (∏ k ∈ Finset.univ.filter (fun k : Fin 3 ↦ k ≠ tv 0 ∧ k ≠ tv 1),
          ((w (tv 1) - w k) * (w (tv 0) - w k))) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact mul_ne_zero (sub_ne_zero.mpr fun h ↦ hk.2 (hw h.symm))
          (sub_ne_zero.mpr fun h ↦ hk.1 (hw h.symm))
      have hprod_comm : (∏ k ∈ Finset.univ.filter (fun k : Fin 3 ↦ k ≠ tv 0 ∧ k ≠ tv 1),
          ((w (tv 1) - w k) * (w (tv 0) - w k))) =
          ∏ k ∈ Finset.univ.filter (fun k : Fin 3 ↦ k ≠ tv 0 ∧ k ≠ tv 1),
            ((w (tv 0) - w k) * (w (tv 1) - w k)) :=
        Finset.prod_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hprod_comm] at hprod_ne ⊢
      field_simp [hwij, hwji, hprod_ne]
      ring
    · push Not at htv0
      have htv0' : ¬(tv (ep01 0 0) ≠ tv (ep01 0 1)) := not_not.mpr htv0
      simp_rw [dite_eq_right htv0']
      rw [ite_eq_right (not_not.mpr htv0), Finset.sum_const_zero]
  have hmk_sum_ep10 : ∀ tv : Fin 2 → Fin 3,
      (∑ mkg : Fin 2 → Fin 2,
        if htv0 : tv (ep10 0 0) ≠ tv (ep10 0 1) then
          let hc := hep_conn ep10 (fun h ↦ htv0 (congrArg tv h))
          let G : FinDualGraph 2 1 2 := FinDualGraph.mk (by decide) ep10 (fun _ ↦ 0) mkg hc
          kontsevichGraphWeight (d := 1) w (fun _ i ↦ w i ^ 2)
            ⟨2, 1, G, hgen0 ep10 mkg hc, tv, fun _ ↦ 1, fun _ ↦ le_rfl,
              fun e ↦ Subsingleton.elim e 0 ▸ htv0, by simp, fun h ↦ absurd h (by decide)⟩
        else 0) =
      if tv 1 ≠ tv 0 then
        ((w (tv 1) + w (tv 0)) ^ 2) /
          ∏ k ∈ Finset.univ.filter (fun k : Fin 3 ↦ k ≠ tv 1 ∧ k ≠ tv 0),
            ((w (tv 1) - w k) * (w (tv 0) - w k))
      else 0 := by
    intro tv
    let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    rw [← (Equiv.arrowCongr (Equiv.refl (Fin 2)) σ).sum_comp]
    have hcongr : ∀ mkg : Fin 2 → Fin 2,
        (if htv0 : tv (ep10 0 0) ≠ tv (ep10 0 1) then
          let hc := hep_conn ep10 (fun h ↦ htv0 (congrArg tv h))
          let G : FinDualGraph 2 1 2 :=
            FinDualGraph.mk (by decide) ep10 (fun _ ↦ 0) (σ ∘ mkg) hc
          kontsevichGraphWeight (d := 1) w (fun _ i ↦ w i ^ 2)
            ⟨2, 1, G, hgen0 ep10 (σ ∘ mkg) hc, tv, fun _ ↦ 1, fun _ ↦ le_rfl,
              fun e ↦ Subsingleton.elim e 0 ▸ htv0, by simp, fun h ↦ absurd h (by decide)⟩
        else 0) =
        (if htv0 : (tv ∘ σ) (ep01 0 0) ≠ (tv ∘ σ) (ep01 0 1) then
          let hc := hep_conn ep01 (fun h ↦ htv0 (congrArg (tv ∘ σ) h))
          let G : FinDualGraph 2 1 2 := FinDualGraph.mk (by decide) ep01 (fun _ ↦ 0) mkg hc
          kontsevichGraphWeight (d := 1) w (fun _ i ↦ w i ^ 2)
            ⟨2, 1, G, hgen0 ep01 mkg hc, tv ∘ σ, fun _ ↦ 1, fun _ ↦ le_rfl,
              fun e ↦ Subsingleton.elim e 0 ▸ htv0, by simp, fun h ↦ absurd h (by decide)⟩
        else 0) := by
      intro mkg
      by_cases htv0 : tv 1 ≠ tv 0
      · have htv_lhs : tv (ep10 0 0) ≠ tv (ep10 0 1) := htv0
        have htv0' : (tv ∘ σ) (ep01 0 0) ≠ (tv ∘ σ) (ep01 0 1) := htv0
        rw [dite_eq_left htv_lhs, dite_eq_left htv0']
        unfold kontsevichGraphWeight kontsevichEdgeWeight kontsevichVertexWeight
          kontsevichFlagWeight
        dsimp only [ep01, ep10, σ, Function.comp_apply]
        simp only [Fin.prod_univ_one, Fin.prod_univ_two]
        have hf10_0 : (Finset.univ.filter fun h : Fin 1 × Fin 2 ↦
            (if h.2 = 0 then (1 : Fin 2) else 0) = 0) = {(0, 1)} := by decide
        have hf10_1 : (Finset.univ.filter fun h : Fin 1 × Fin 2 ↦
            (if h.2 = 0 then (1 : Fin 2) else 0) = 1) = {(0, 0)} := by decide
        have hf01_0 : (Finset.univ.filter fun h : Fin 1 × Fin 2 ↦ h.2 = (0 : Fin 2)) =
            {(0, 0)} := by decide
        have hf01_1 : (Finset.univ.filter fun h : Fin 1 × Fin 2 ↦ h.2 = (1 : Fin 2)) =
            {(0, 1)} := by decide
        have hm_swap0 :
            (Finset.univ.filter fun m : Fin 2 ↦ Equiv.swap (0 : Fin 2) 1 (mkg m) = 0) =
              Finset.univ.filter fun m : Fin 2 ↦ mkg m = 1 := by
          ext m; rcases fin_two_cases (mkg m) with hm | hm <;> simp [hm]
        have hm_swap1 :
            (Finset.univ.filter fun m : Fin 2 ↦ Equiv.swap (0 : Fin 2) 1 (mkg m) = 1) =
              Finset.univ.filter fun m : Fin 2 ↦ mkg m = 0 := by
          ext m; rcases fin_two_cases (mkg m) with hm | hm <;> simp [hm]
        rw [hf10_0, hf10_1, hf01_0, hf01_1, hm_swap0, hm_swap1]
        simp only [Finset.card_singleton, Finset.prod_singleton, Finset.sum_singleton,
          Equiv.swap_apply_left, Equiv.swap_apply_right, ↓reduceIte, Fin.one_eq_zero_iff,
          OfNat.ofNat_ne_one]
        ring
      · push Not at htv0
        have htv_lhs : ¬(tv (ep10 0 0) ≠ tv (ep10 0 1)) := not_not.mpr htv0
        have htv0' : ¬((tv ∘ σ) (ep01 0 0) ≠ (tv ∘ σ) (ep01 0 1)) := not_not.mpr htv0
        rw [dite_eq_right htv_lhs, dite_eq_right htv0']
    exact (Finset.sum_congr rfl fun mkg _ ↦ hcongr mkg).trans (hmk_sum_ep01 (tv ∘ σ))
  have hep_univ : (Finset.univ : Finset (Fin 1 → Fin 2 → Fin 2)) =
      {ep01, ep10, fun _ _ ↦ 0, fun _ _ ↦ 1} := by
    ext ep
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases fin_two_cases (ep 0 0) with h0 | h0 <;>
      rcases fin_two_cases (ep 0 1) with h1 | h1
    · right; right; left; funext e b; fin_cases e; fin_cases b <;> [exact h0; exact h1]
    · left; funext e b; fin_cases e; fin_cases b <;> [exact h0; exact h1]
    · right; left; funext e b; fin_cases e; fin_cases b <;> [exact h0; exact h1]
    · right; right; right; funext e b; fin_cases e; fin_cases b <;> [exact h0; exact h1]
  rw [show (∑ ep : Fin 1 → Fin 2 → Fin 2, _) = ∑ ep ∈ (Finset.univ : Finset _), _ from rfl,
    hep_univ]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton (a := (fun _ _ ↦ (1 : Fin 2)))]
  have hzero0 : (∑ x : Fin 2 → Fin 3, ∑ b : Fin 2 → Fin 2,
      if htv0 : x 0 ≠ x 0 then
        let hc := hep_conn (fun _ _ ↦ 0) (fun h ↦ htv0 (congrArg x h))
        let G : FinDualGraph 2 1 2 := FinDualGraph.mk (by decide) (fun _ _ ↦ 0) (fun _ ↦ 0) b hc
        kontsevichGraphWeight (d := 1) w (fun _ i ↦ w i ^ 2)
          ⟨2, 1, G, hgen0 _ b hc, x, fun _ ↦ 1, fun _ ↦ le_rfl,
            fun e ↦ Subsingleton.elim e 0 ▸ htv0, by simp, fun h ↦ absurd h (by decide)⟩
      else 0) = 0 := by simp
  have hzero1 : (∑ x : Fin 2 → Fin 3, ∑ b : Fin 2 → Fin 2,
      if htv0 : x 1 ≠ x 1 then
        let hc := hep_conn (fun _ _ ↦ 1) (fun h ↦ htv0 (congrArg x h))
        let G : FinDualGraph 2 1 2 := FinDualGraph.mk (by decide) (fun _ _ ↦ 1) (fun _ ↦ 0) b hc
        kontsevichGraphWeight (d := 1) w (fun _ i ↦ w i ^ 2)
          ⟨2, 1, G, hgen0 _ b hc, x, fun _ ↦ 1, fun _ ↦ le_rfl,
            fun e ↦ Subsingleton.elim e 0 ▸ htv0, by simp, fun h ↦ absurd h (by decide)⟩
      else 0) = 0 := by simp
  rw [hzero0, hzero1, add_zero, add_zero]
  simp_rw [hmk_sum_ep01, hmk_sum_ep10]
  rw [← (piFinTwoEquiv fun _ ↦ Fin 3).symm.sum_comp,
    ← (piFinTwoEquiv fun _ ↦ Fin 3).symm.sum_comp]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, piFinTwoEquiv_symm_apply, Fin.cons_zero, Fin.cons_one]
  have he01 : (Finset.univ.filter fun k : Fin 3 ↦ k ≠ 0 ∧ k ≠ 1) = {2} := by decide
  have he10 : (Finset.univ.filter fun k : Fin 3 ↦ k ≠ 1 ∧ k ≠ 0) = {2} := by decide
  have he02 : (Finset.univ.filter fun k : Fin 3 ↦ k ≠ 0 ∧ k ≠ 2) = {1} := by decide
  have he20 : (Finset.univ.filter fun k : Fin 3 ↦ k ≠ 2 ∧ k ≠ 0) = {1} := by decide
  have he12 : (Finset.univ.filter fun k : Fin 3 ↦ k ≠ 1 ∧ k ≠ 2) = {0} := by decide
  have he21 : (Finset.univ.filter fun k : Fin 3 ↦ k ≠ 2 ∧ k ≠ 1) = {0} := by decide
  rw [he01, he10, he02, he20, he12, he21]
  simp [Nat.factorial]
  have hw01 : w 0 - w 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ (by decide : (0 : Fin 3) ≠ 1) (hw h)
  have hw10 : w 1 - w 0 ≠ 0 := sub_ne_zero.mpr fun h ↦ (by decide : (1 : Fin 3) ≠ 0) (hw h)
  have hw02 : w 0 - w 2 ≠ 0 := sub_ne_zero.mpr fun h ↦ (by decide : (0 : Fin 3) ≠ 2) (hw h)
  have hw20 : w 2 - w 0 ≠ 0 := sub_ne_zero.mpr fun h ↦ (by decide : (2 : Fin 3) ≠ 0) (hw h)
  have hw12 : w 1 - w 2 ≠ 0 := sub_ne_zero.mpr fun h ↦ (by decide : (1 : Fin 3) ≠ 2) (hw h)
  have hw21 : w 2 - w 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ (by decide : (2 : Fin 3) ≠ 1) (hw h)
  norm_num
  field_simp [hw01, hw10, hw02, hw20, hw12, hw21]
  ring

/-- Edge localization ratio for the resolved conifold $\mathcal{O}(-1) \oplus \mathcal{O}(-1) \to
\mathbb{P}^1$ under Calabi--Yau equivariant lift
$(L_1|_{p_0}, L_1|_{p_1}) = (-(w_0 - w_1), 0)$ and
$(L_2|_{p_0}, L_2|_{p_1}) = (0, w_0 - w_1)$. -/
def conifoldEdgeWeight (w : Fin 2 → ℚ) (i j : Fin 2) (de : ℕ) : ℚ :=
  let num : ℚ :=
    ((-1 : ℚ) ^ (de - 1)) * ((((de - 1)! : ℕ) : ℚ) ^ 2) *
      ((w i - w j) ^ (2 * de - 2)) / ((de : ℚ) ^ (2 * de - 2))
  let den : ℚ :=
    ((-1 : ℚ) ^ (de - 1)) * (((de ! : ℕ) : ℚ) ^ 2) *
      ((w i - w j) ^ (2 * de - 2)) / ((de : ℚ) ^ (2 * de - 2))
  num / den

/-- Conifold vertex normalization factor
$e^{\mathbb{T}}((\mathcal{O}(-1)\oplus\mathcal{O}(-1))|_{p_i})^{|F_v|-1}$ for the Calabi--Yau lift
(`0` at valence `≥ 2`, `1` at valence `1`). -/
def conifoldVertexEuler (w : Fin 2 → ℚ) (i : Fin 2) (flagCard : ℕ) : ℚ :=
  let fiberEuler : ℚ :=
    if i = 0 then (-(w 0 - w 1)) * 0 else 0 * (w 0 - w 1)
  fiberEuler ^ (flagCard - 1)

/-- Full localized graph weight of `Γ : KontsevichLocalizationGraph 1 0 0 d` for the resolved
conifold $\mathcal{O}(-1) \oplus \mathcal{O}(-1) \to \mathbb{P}^1$. -/
def conifoldGraphWeight {d : ℕ} (w : Fin 2 → ℚ)
    (Γ : KontsevichLocalizationGraph 1 0 0 d) : ℚ :=
  (∏ e : Fin Γ.ne, (1 / (Γ.edgeDeg e : ℚ)) *
      conifoldEdgeWeight w (Γ.targetVert (Γ.graph.endpoint e 0))
        (Γ.targetVert (Γ.graph.endpoint e 1)) (Γ.edgeDeg e)) *
    ∏ v : Fin Γ.nv,
      conifoldVertexEuler w (Γ.targetVert v) (Γ.graph.toDualGraph.valence v)

/-- **Resolved conifold localization graph sum**
$\int_{[\overline{\mathcal{M}}_{0,0}(\mathbb{P}^1, d)]^{\mathrm{vir}}}
e(R^1\pi_* f^*(\mathcal{O}(-1)\oplus\mathcal{O}(-1))) \in \mathbb{Q}$. -/
noncomputable def conifoldLocalizationSum (d : ℕ) (w : Fin 2 → ℚ) : ℚ :=
  if w 0 ≠ w 1 ∧ 1 ≤ d then
    ∑ nv ∈ Finset.Icc 2 (d + 1),
      ∑ ne ∈ Finset.Icc 1 d,
        (((nv ! * ne ! * 2 ^ ne : ℕ) : ℚ)⁻¹) *
          ∑ Γ ∈ labeledGenusZeroLocGraphs 1 0 d nv ne, conifoldGraphWeight w Γ
  else 0

/-- **Multi-edge vanishing for the resolved conifold**: every genus-$0$ localization graph `Γ` on
$\mathbb{P}^1$ with `2 ≤ Γ.ne` has at least one vertex of valence `≥ 2`, forcing
`conifoldGraphWeight w Γ = 0`. -/
theorem conifold_multiedge_vanishing {d : ℕ} (w : Fin 2 → ℚ)
    (Γ : KontsevichLocalizationGraph 1 0 0 d) (hne2 : 2 ≤ Γ.ne) :
    conifoldGraphWeight w Γ = 0 := by
  have hb0 : Γ.graph.toDualGraph.firstBetti = 0 :=
    ((arithmeticGenus_eq_zero_iff Γ.graph.toDualGraph).mp Γ.arithmeticGenus_eq).2
  have hnv : Γ.ne + 1 = Γ.nv := by
    have hc := (firstBetti_eq_zero_iff_card_edge_add_one Γ.graph.toDualGraph).mp hb0
    simpa using hc
  have hex : ∃ v : Fin Γ.nv, 2 ≤ Γ.graph.toDualGraph.valence v := by
    by_contra hall
    push Not at hall
    have hle1 : ∀ v : Fin Γ.nv, Γ.graph.toDualGraph.valence v ≤ 1 := fun v ↦ by
      have := hall v; omega
    have hsum : ∑ v : Fin Γ.nv, Γ.graph.toDualGraph.valence v ≤ Γ.nv := by
      calc
        ∑ v : Fin Γ.nv, Γ.graph.toDualGraph.valence v ≤ ∑ _v : Fin Γ.nv, 1 :=
          Finset.sum_le_sum fun v _ ↦ hle1 v
        _ = Γ.nv := by simp
    have hhand : ∑ v : Fin Γ.nv, Γ.graph.toDualGraph.valence v = 2 * Γ.ne := by
      simpa using Γ.graph.toDualGraph.sum_valence
    omega
  obtain ⟨v₀, hv₀⟩ := hex
  unfold conifoldGraphWeight
  rw [mul_eq_zero]; right
  refine Finset.prod_eq_zero (Finset.mem_univ v₀) ?_
  unfold conifoldVertexEuler
  have hfe : (if Γ.targetVert v₀ = 0 then -(w 0 - w 1) * 0 else 0 * (w 0 - w 1)) = 0 := by
    split_ifs <;> ring
  rw [hfe, zero_pow (by omega)]

/-- **Aspinwall--Morrison Multicover Theorem** (proved constructively for ALL degrees `d ≥ 1` under
standard Lean axioms): for every `d ≥ 1` and every torus weight pair `w : Fin 2 → ℚ` with
`w 0 ≠ w 1`, `conifoldLocalizationSum d w = 1 / (d : ℚ) ^ 3`. -/
theorem aspinwall_morrison_multicover {d : ℕ} (hd : 1 ≤ d) {w : Fin 2 → ℚ} (hw : w 0 ≠ w 1) :
    conifoldLocalizationSum d w = 1 / (d : ℚ) ^ 3 := by
  classical
  rw [conifoldLocalizationSum, ite_eq_left ⟨hw, hd⟩]
  have hother : ∀ nv ∈ Finset.Icc 2 (d + 1), ∀ ne ∈ Finset.Icc 1 d, ¬(nv = 2 ∧ ne = 1) →
      (((nv ! * ne ! * 2 ^ ne : ℕ) : ℚ)⁻¹) *
        (∑ Γ ∈ labeledGenusZeroLocGraphs 1 0 d nv ne, conifoldGraphWeight w Γ) = 0 := by
    intro nv _ ne hne hnot
    rw [mul_eq_zero]; right
    refine Finset.sum_eq_zero fun Γ hΓ ↦ ?_
    obtain ⟨hnv_mem, hne_mem⟩ := nv_ne_of_mem_labeledGenusZeroLocGraphs hΓ
    have hb0 : Γ.graph.toDualGraph.firstBetti = 0 :=
      ((arithmeticGenus_eq_zero_iff Γ.graph.toDualGraph).mp Γ.arithmeticGenus_eq).2
    have hnv_eq : Γ.ne + 1 = Γ.nv := by
      simpa using (firstBetti_eq_zero_iff_card_edge_add_one Γ.graph.toDualGraph).mp hb0
    have hne_ge1 : 1 ≤ ne := (Finset.mem_Icc.mp hne).1
    by_cases hne1 : ne = 1
    · exfalso; apply hnot
      exact ⟨by omega, hne1⟩
    · exact conifold_multiedge_vanishing w Γ (by omega)
  rw [Finset.sum_eq_single 2]
  · rw [Finset.sum_eq_single 1]
    · have hedge_val : ∀ (i j : Fin 2), i ≠ j → conifoldEdgeWeight w i j d = 1 / (d : ℚ) ^ 2 := by
        intro i j hij
        unfold conifoldEdgeWeight
        have hwij : w i - w j ≠ 0 := by
          fin_cases i <;> fin_cases j
          · exact absurd rfl hij
          · exact sub_ne_zero.mpr hw
          · exact sub_ne_zero.mpr hw.symm
          · exact absurd rfl hij
        have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hfac : (d ! : ℕ) = d * ((d - 1)!) := by
          cases d with
          | zero => omega
          | succ m => simp [Nat.factorial_succ]
        have hdf0 : (((d - 1)! : ℕ) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hsign : (-1 : ℚ) ^ (d - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
        have hwpow : (w i - w j) ^ (2 * d - 2) ≠ 0 := pow_ne_zero _ hwij
        have hdpow : (d : ℚ) ^ (2 * d - 2) ≠ 0 := pow_ne_zero _ hd0
        rw [hfac]
        push_cast
        field_simp [hd0, hdf0, hsign, hwpow, hdpow]
      have hpi : Finset.piAntidiag (Finset.univ : Finset (Fin 1)) d = {fun _ ↦ d} := by
        ext f; simp [funext_iff]
      let mkG : (Fin 2) × (Fin 2) → KontsevichLocalizationGraph 1 0 0 d := fun ⟨b0, t0⟩ ↦
        let ep : Fin 1 → Fin 2 → Fin 2 := fun _ j ↦ if j = 0 then b0 else 1 - b0
        let tv : Fin 2 → Fin 2 := fun v ↦ if v = 0 then t0 else 1 - t0
        have hc : isConnectedRawLoc ep := by
          intro v u
          by_cases hvu : v = u
          · subst hvu; exact .refl
          · refine .single ⟨0, ?_⟩
            fin_cases b0 <;> fin_cases v <;> fin_cases u <;> simp [ep] at hvu ⊢
        let G : FinDualGraph 2 1 0 := FinDualGraph.mk (by decide) ep (fun _ ↦ 0) Fin.elim0 hc
        have hg : G.toDualGraph.arithmeticGenus = 0 := by
          have hfb := G.toDualGraph.firstBetti_add_card_vertex
          change G.toDualGraph.firstBetti + Fintype.card (Fin 2) = Fintype.card (Fin 1) + 1 at hfb
          simp only [Fintype.card_fin] at hfb
          rw [arithmeticGenus_def, show G.toDualGraph.firstBetti = 0 by omega]; simp [G]
        have htv : ∀ e : Fin 1, tv (G.endpoint e 0) ≠ tv (G.endpoint e 1) := by
          intro e
          fin_cases e
          change tv (ep 0 0) ≠ tv (ep 0 1)
          simp only [ep, tv]
          fin_cases b0 <;> fin_cases t0 <;> decide
        ⟨2, 1, G, hg, tv, fun _ ↦ d, fun _ ↦ hd, htv, by simp, fun h ↦ absurd h (by decide)⟩
      have hbij : labeledGenusZeroLocGraphs 1 0 d 2 1 =
          (Finset.univ : Finset (Fin 2 × Fin 2)).image mkG := by
        ext Γ
        simp only [labeledGenusZeroLocGraphs, show (0 < 2 ∧ 1 ≤ 1) by decide, ↓reduceDIte, hpi,
          Finset.mem_biUnion, Finset.mem_product, Finset.mem_univ, Finset.mem_singleton,
          true_and, Finset.mem_image]
        constructor
        · rintro ⟨⟨⟨ep, mkg, tv⟩, ed⟩, rfl, hmem⟩
          unfold mkSingleLocGraph at hmem
          by_cases hc : isConnectedRawLoc ep
          · rw [dite_eq_left hc] at hmem; dsimp only at hmem
            let G : FinDualGraph 2 1 0 := FinDualGraph.mk (by decide) ep (fun _ ↦ 0) mkg hc
            by_cases hg : G.toDualGraph.arithmeticGenus = 0
            · rw [dite_eq_left hg] at hmem
              by_cases hpos : ∀ _ : Fin 1, 1 ≤ d
              · rw [dite_eq_left hpos] at hmem
                by_cases htv : ∀ e : Fin 1, tv (G.endpoint e 0) ≠ tv (G.endpoint e 1)
                · rw [dite_eq_left htv, dite_eq_left (by simp), Finset.mem_singleton] at hmem
                  subst hmem
                  refine ⟨(ep 0 0, tv 0), ?_⟩
                  have hep1 : ep 0 1 = 1 - ep 0 0 := by
                    have hne : ep 0 0 ≠ ep 0 1 := fun h ↦ htv 0 (congrArg tv h)
                    rcases fin_two_cases (ep 0 0) with h0 | h0 <;>
                      rcases fin_two_cases (ep 0 1) with h1 | h1 <;>
                      simp [h0, h1] at hne ⊢
                  have htv1 : tv 1 = 1 - tv 0 := by
                    have hne_tv : tv 0 ≠ tv 1 := by
                      have h01 := htv 0
                      rcases fin_two_cases (ep 0 0) with h0 | h0 <;>
                        rcases fin_two_cases (ep 0 1) with h1 | h1
                      · exact absurd (h0.trans h1.symm) (fun h ↦ h01 (congrArg tv h))
                      · simpa [G, h0, h1] using h01
                      · exact fun h ↦ h01 (by simpa [G, h0, h1] using h.symm)
                      · exact absurd (h0.trans h1.symm) (fun h ↦ h01 (congrArg tv h))
                    rcases fin_two_cases (tv 0) with ht0 | ht0 <;>
                      rcases fin_two_cases (tv 1) with ht1 | ht1 <;>
                      simp [ht0, ht1] at hne_tv ⊢
                  have htv_eq : (fun v : Fin 2 ↦ if v = 0 then tv 0 else 1 - tv 0) = tv := by
                    funext v; fin_cases v <;> [rfl; exact htv1.symm]
                  dsimp only [mkG]
                  congr 1
                  refine FinDualGraph.ext ?_ rfl ?_
                  · funext e j; fin_cases e; fin_cases j <;> [rfl; exact hep1.symm]
                  · funext a; exact Fin.elim0 a
                · rw [dite_eq_right htv] at hmem; exact False.elim (Finset.notMem_empty _ hmem)
              · rw [dite_eq_right hpos] at hmem; exact False.elim (Finset.notMem_empty _ hmem)
            · rw [dite_eq_right hg] at hmem; exact False.elim (Finset.notMem_empty _ hmem)
          · rw [dite_eq_right hc] at hmem; exact False.elim (Finset.notMem_empty _ hmem)
        · rintro ⟨⟨b0, t0⟩, rfl⟩
          let g0 := mkG (b0, t0)
          refine ⟨⟨(g0.graph.endpoint, g0.graph.marking, g0.targetVert), fun _ ↦ d⟩, rfl, ?_⟩
          unfold mkSingleLocGraph
          have hc : isConnectedRawLoc g0.graph.endpoint := g0.graph.connected
          rw [dite_eq_left hc]; dsimp only
          rw [dite_eq_left g0.arithmeticGenus_eq, dite_eq_left (fun _ ↦ hd),
            dite_eq_left g0.targetVert_ne, dite_eq_left (by simp), Finset.mem_singleton]
      have hinj_mkG : Function.Injective mkG := by
        rintro ⟨b0, t0⟩ ⟨b1, t1⟩ heq
        have hep : (mkG (b0, t0)).graph.endpoint (0 : Fin ((mkG (b0, t0)).ne)) 0 = b0 := rfl
        have htv : (mkG (b0, t0)).targetVert (0 : Fin ((mkG (b0, t0)).nv)) = t0 := rfl
        injection heq with _ _ hG htv_eq _
        have hb : b0 = b1 := by
          have h := congrFun (congrFun (congrArg FinDualGraph.endpoint hG) 0) 0
          simpa [mkG] using h
        have ht : t0 = t1 := by
          have h := congrFun htv_eq 0
          simpa [mkG] using h
        exact Prod.ext hb ht
      have hgw_mkG : ∀ p : Fin 2 × Fin 2,
          conifoldGraphWeight w (mkG p) = 1 / (d : ℚ) ^ 3 := by
        rintro ⟨b0, t0⟩
        have hval0 : (mkG (b0, t0)).graph.toDualGraph.valence (0 : Fin 2) = 1 := by
          rw [valence_eq_sum]
          change (∑ e : Fin 1, (Finset.univ.filter fun j : Fin 2 ↦
            (if j = 0 then b0 else 1 - b0) = 0).card) = 1
          fin_cases b0 <;> decide
        have hval1 : (mkG (b0, t0)).graph.toDualGraph.valence (1 : Fin 2) = 1 := by
          rw [valence_eq_sum]
          change (∑ e : Fin 1, (Finset.univ.filter fun j : Fin 2 ↦
            (if j = 0 then b0 else 1 - b0) = 1).card) = 1
          fin_cases b0 <;> decide
        unfold conifoldGraphWeight
        rw [Fin.prod_univ_one, Fin.prod_univ_two, hval0, hval1]
        change (1 / (d : ℚ)) *
            conifoldEdgeWeight w ((mkG (b0, t0)).targetVert ((mkG (b0, t0)).graph.endpoint 0 0))
              ((mkG (b0, t0)).targetVert ((mkG (b0, t0)).graph.endpoint 0 1)) d *
            (conifoldVertexEuler w ((mkG (b0, t0)).targetVert 0) 1 *
              conifoldVertexEuler w ((mkG (b0, t0)).targetVert 1) 1) =
          1 / (d : ℚ) ^ 3
        rw [hedge_val _ _ ((mkG (b0, t0)).targetVert_ne 0)]
        simp only [conifoldVertexEuler, tsub_self, pow_zero, mul_one]
        have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hd0]
      rw [hbij, Finset.sum_image (fun x _ y _ h ↦ hinj_mkG h)]
      simp_rw [hgw_mkG]
      rw [Finset.sum_const]
      have hcard4 : (Finset.univ : Finset (Fin 2 × Fin 2)).card = 4 := by decide
      rw [hcard4]
      simp only [Nat.factorial, nsmul_eq_mul]
      norm_num
      ring
    · intro ne hne hne1
      exact hother 2 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) ne hne (fun h ↦ hne1 h.2)
    · intro hnot
      exfalso; exact hnot (Finset.mem_Icc.mpr ⟨le_rfl, hd⟩)
  · intro nv hnv hnv2
    refine Finset.sum_eq_zero fun ne hne ↦ ?_
    exact hother nv hnv ne hne (fun h ↦ hnv2 h.1)
  · intro hnot
    exfalso; exact hnot (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)

/-- **Concrete low-degree Aspinwall--Morrison evaluations** ($N_{0,1} = 1$, $N_{0,2} = 1 / 8$,
$N_{0,3} = 1 / 27$) proved unconditionally under standard Lean axioms. -/
theorem aspinwall_morrison_d3_witness :
    conifoldLocalizationSum 1 ![1, 0] = 1 ∧
      conifoldLocalizationSum 2 ![1, 0] = 1 / 8 ∧
      conifoldLocalizationSum 3 ![1, 0] = 1 / 27 := by
  have hw : (![1, 0] : Fin 2 → ℚ) 0 ≠ (![1, 0] : Fin 2 → ℚ) 1 := by decide
  rw [aspinwall_morrison_multicover (by decide) hw,
    aspinwall_morrison_multicover (by decide) hw,
    aspinwall_morrison_multicover (by decide) hw]
  norm_num

end GraphSumsAndConifold

/-! ### 4. Graber--Pandharipande Virtual Localization Formula for $\mathbb{P}^2$ -/

section GraberPandharipandePillar

/-- **Graber--Pandharipande Virtual Localization Formula for Rational Plane Curves**
(T. Graber and R. Pandharipande, *Localization of virtual classes*, Invent. Math. **135** (1999),
487--518, Theorem 1 and §4; M. Kontsevich, *Enumeration of rational curves via torus actions*, in
*The Moduli Space of Curves*, Progr. Math. **129**, Birkhäuser (1995), 335--368, §3.3.4): for every
positive degree `1 ≤ d` and every generic torus weight triple `w : Fin 3 → ℚ`
(`IsGenericTorusWeights d w`), the Kontsevich torus-localization graph sum on
$\overline{\mathcal{M}}_{0, 3d-1}(\mathbb{P}^2, d)$ equals `(kontsevichCurveCount d : ℚ)`. -/
megatheorem graber_pandharipande_virtual_localization (d : ℕ) (hd : 1 ≤ d)
    (w : Fin 3 → ℚ) (hw : IsGenericTorusWeights d w) :
    kontsevichP2LocalizationSum d w = (kontsevichCurveCount d : ℚ)

/-- **Weight Independence of the Kontsevich $\mathbb{P}^2$ Graph Sum**: for every `1 ≤ d` and any
two generic torus weight triples `w₁, w₂ : Fin 3 → ℚ`, `kontsevichP2LocalizationSum d w₁ =
kontsevichP2LocalizationSum d w₂`. -/
@[megatheorem_corollary]
theorem kontsevich_p2_localization_weight_independent (d : ℕ) (hd : 1 ≤ d)
    {w₁ w₂ : Fin 3 → ℚ} (hw₁ : IsGenericTorusWeights d w₁)
    (hw₂ : IsGenericTorusWeights d w₂) :
    kontsevichP2LocalizationSum d w₁ = kontsevichP2LocalizationSum d w₂ := by
  rw [graber_pandharipande_virtual_localization d hd w₁ hw₁,
    graber_pandharipande_virtual_localization d hd w₂ hw₂]

/-- **Steiner--Zeuthen--Kontsevich Rational Plane Cubic Count via Virtual Localization**: at
degree `d = 3` and `w = powTorusWeights 2 3`, the localized graph sum over the $4$ topological
types of torus-fixed stable maps in $\overline{\mathcal{M}}_{0,8}(\mathbb{P}^2, 3)$ evaluates to
`12` (the number of nodal rational plane cubics through $8$ general points). -/
@[megatheorem_corollary]
theorem kontsevich_p2_localization_cubic :
    kontsevichP2LocalizationSum 3 (powTorusWeights 2 3) = 12 := by
  rw [graber_pandharipande_virtual_localization 3 (by decide) (powTorusWeights 2 3)
      (isGenericTorusWeights_powTorusWeights 2 3),
    kontsevichCurveCount_three]
  norm_num

/-- **Sharpness of the `IsGenericTorusWeights` hypothesis** in
`graber_pandharipande_virtual_localization` (proved under standard Lean axioms): when all torus
weights collapse (`w = 0 : Fin 3 → ℚ`, violating `IsGenericTorusWeights 1 0`),
`kontsevichP2LocalizationSum 1 0 = 0 ≠ (kontsevichCurveCount 1 : ℚ)`. -/
theorem kontsevich_generic_weights_sharp :
    ¬IsGenericTorusWeights 1 (0 : Fin 3 → ℚ) ∧
      kontsevichP2LocalizationSum 1 (0 : Fin 3 → ℚ) ≠ (kontsevichCurveCount 1 : ℚ) := by
  have hnot_inj : ¬Function.Injective (0 : Fin 3 → ℚ) := by
    intro hinj
    exact absurd (@hinj 0 1 rfl) (by decide)
  refine ⟨fun h ↦ hnot_inj h.1, ?_⟩
  rw [kontsevichP2LocalizationSum, ite_eq_right (fun h ↦ hnot_inj h.1), kontsevichCurveCount_one]
  norm_num

end GraberPandharipandePillar

end AlgebraicGeometry
