module

public import PaperLib.AlgebraicTopology.DiscreteMorse.Collapse
public import Mathlib.Topology.CWComplex.Classical.Basic
public import Mathlib.Topology.Category.TopCat.Sphere
public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Deformation
public import TauCeti.Topology.WedgeSum
import TauCeti.AlgebraicTopology.Disk
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Compact
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Subcomplex
import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Ball
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.NDRPair
import TauCeti.AlgebraicTopology.Sphere.CubeQuotient
import TauCeti.Topology.CWComplex.Abstract.AttachCells
import TauCeti.Topology.CWComplex.Abstract.CellAttachment
import TauCeti.Topology.CWComplex.Classical.Image
import TauCeti.Topology.CWComplex.Classical.Sphere.CellularApproximation
import TauCeti.Topology.CWComplex.Classical.Trans
import TauCeti.Topology.Homotopy.DeformationRetract
import TauCeti.Topology.Homotopy.Extension.Ball
import TauCeti.Topology.Homotopy.Extension.CWComplex
import TauCeti.Topology.Homotopy.Extension.Collapse
import TauCeti.Topology.Homotopy.Extension.Pushout

/-!
# Forman's Fundamental Theorem of Discrete Morse Theory and Sphere-Wedge Criteria

Topological consequences of acyclic discrete Morse matchings on finite abstract simplicial
complexes: canonical pointed sphere-wedge models (`wedgeOfCriticalSpheres`,
`wedgeOfPositiveSpheres`), Forman's Fundamental Theorem identifying `K.Realization` up to homotopy
equivalence with a compact Hausdorff CW complex whose `d`-cells are counted by
`K.criticalCount M d`, Kozlov's generalised `M`-path wedge-of-spheres criterion, Forman's
single-dimension sphere-wedge corollary, and the maximal-critical simplex wedge-of-spheres
recognition theorem.

## Main declarations

- `AbstractSimplicialComplex.CriticalSphereIndex`, `AbstractSimplicialComplex.criticalSphereDim`,
  `AbstractSimplicialComplex.wedgeOfCriticalSpheres`,
  `AbstractSimplicialComplex.PositiveSphereIndex`,
  `AbstractSimplicialComplex.wedgeOfPositiveSpheres`,
  `AbstractSimplicialComplex.wedgeOfCriticalSpheresHomeomorphPositiveSpheres`,
  `AbstractSimplicialComplex.wedgeOfPositiveSpheresHomeomorphSingleDim`.
- `AbstractSimplicialComplex.IsAcyclicMatching.exists_homotopyEquiv_cwComplex`.
- `AbstractSimplicialComplex.IsAcyclicMatching.exists_homotopyEquiv_wedgeOfPositiveSpheres`.
- `AbstractSimplicialComplex.IsAcyclicMatching.exists_homotopyEquiv_wedge_sphere_of_single_dim`.
- `AbstractSimplicialComplex.IsAcyclicMatching.`
  `collapsible_or_exists_homotopyEquiv_wedgeOfCriticalSpheres`.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Metric Set TauCeti Topology Topology.RelCWComplex
open scoped ContinuousMap

namespace AbstractSimplicialComplex

open PreAbstractSimplicialComplex (MorseSupernode simplex simplexBoundary simplex_univ map_simplex
  mem_simplex mem_simplexBoundary mem_sup isMorseMatching_iff isAcyclicMatching_iff
  isMorsePath_iff isGenMorsePath_iff genMorseReachable_iff isSupernodeLowerSet_iff
  supernodeLt_def supernodeLtOne_def mem_supernodeSet_critical_iff)
private abbrev SubcomplexSet {ι : Type*} (K : AbstractSimplicialComplex ι)
    (P : PreAbstractSimplicialComplex ι) : Set K.Realization :=
  {x : Realization K | x.1.support ∈ P}

/-! ### 1. Pointed Sphere-Wedge Carriers -/

section SphereWedgeCarriers

/-- Index type for the pointed sphere summands in the wedge model of `(K, M)` up to dimension `d`:
`K.criticalCount M 0 - 1` zero-spheres and `K.criticalCount M k` `k`-spheres (`1 ≤ k ≤ d`).
The truncated subtraction `K.criticalCount M 0 - 1` yields the homotopy-type wedge model only for
nonempty complexes (`K.criticalCount M 0 ≥ 1`), where one critical `0`-cell is the basepoint. -/
abbrev CriticalSphereIndex {ι : Type*} (K : AbstractSimplicialComplex ι)
    (M : Set (Finset ι × Finset ι)) (d : ℕ) : Type :=
  Fin (K.criticalCount M 0 - 1) ⊕ Σ k : Fin d, Fin (K.criticalCount M (k.val + 1))

/-- Dimension of the sphere summand indexed by `idx : CriticalSphereIndex K M d`. -/
@[expose, reducible] def criticalSphereDim {ι : Type*} {K : AbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} {d : ℕ} : CriticalSphereIndex K M d → ℕ
  | .inl _ => 0
  | .inr ⟨k, _⟩ => k.val + 1

/-- Definitional equation for `criticalSphereDim` on the `0`-sphere summands. -/
theorem criticalSphereDim_inl {ι : Type*} {K : AbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} {d : ℕ} (i : Fin (K.criticalCount M 0 - 1)) :
    criticalSphereDim (K := K) (M := M) (d := d) (.inl i) = 0 := rfl

/-- Definitional equation for `criticalSphereDim` on the positive-dimensional sphere summands. -/
theorem criticalSphereDim_inr {ι : Type*} {K : AbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} {d : ℕ} (p : Σ k : Fin d, Fin (K.criticalCount M (k.val + 1))) :
    criticalSphereDim (K := K) (M := M) (d := d) (.inr p) = p.1.val + 1 := rfl

/-- Basepoint of `TopCat.sphere.{0} n` given by the north pole. -/
@[expose] def sphereBasePt (n : ℕ) : TopCat.sphere.{0} n := ⟨TauCeti.sphereNorthPole n⟩

/-- Underlying point in `Metric.sphere` of `sphereBasePt n`. -/
@[simp] theorem sphereBasePt_down (n : ℕ) :
    (sphereBasePt n).down = TauCeti.sphereNorthPole n := rfl

/-- Canonical pointed sphere-wedge carrier for `(K, M)` up to dimension `d`, formed via
`TauCeti.WedgeSum` from `K.criticalCount M 0 - 1` copies of `TopCat.sphere 0` and
`K.criticalCount M k` copies of `TopCat.sphere k` (`1 ≤ k ≤ d`). Because `K.criticalCount M 0 - 1`
uses truncated subtraction, this wedge models the homotopy type only for nonempty complexes
(`K.criticalCount M 0 ≥ 1`), where one critical `0`-cell is absorbed as the wedge basepoint. -/
abbrev wedgeOfCriticalSpheres {ι : Type*} (K : AbstractSimplicialComplex ι)
    (M : Set (Finset ι × Finset ι)) (d : ℕ) : Type :=
  TauCeti.WedgeSum (fun idx : CriticalSphereIndex K M d ↦ sphereBasePt (criticalSphereDim idx))

/-- Index type for the positive-dimensional critical sphere summands up to dimension `d`. -/
abbrev PositiveSphereIndex {ι : Type*} (K : AbstractSimplicialComplex ι)
    (M : Set (Finset ι × Finset ι)) (d : ℕ) : Type :=
  Σ k : Fin d, Fin (K.criticalCount M (k.val + 1))

/-- Canonical pointed wedge of positive-dimensional critical spheres up to dimension `d`. -/
abbrev wedgeOfPositiveSpheres {ι : Type*} (K : AbstractSimplicialComplex ι)
    (M : Set (Finset ι × Finset ι)) (d : ℕ) : Type :=
  TauCeti.WedgeSum (fun p : PositiveSphereIndex K M d ↦ sphereBasePt (p.1.val + 1))
private def sphereHomeomorphOfEq {n m : ℕ} (h : n = m) :
    TopCat.sphere.{0} n ≃ₜ TopCat.sphere.{0} m :=
  ⟨⟨fun y ↦ h ▸ y, fun y ↦ h.symm ▸ y, fun _ ↦ by subst h; rfl, fun _ ↦ by subst h; rfl⟩,
    by subst h; exact continuous_id, by subst h; exact continuous_id⟩
private lemma sphereHomeomorphOfEq_apply_basePt {n m : ℕ} (h : n = m) :
    sphereHomeomorphOfEq h (sphereBasePt n) = sphereBasePt m := by subst h; rfl
private lemma sphereHomeomorphOfEq_trans_apply {n m k : ℕ} (h₁ : n = m) (h₂ : m = k)
    (y : TopCat.sphere.{0} n) : sphereHomeomorphOfEq h₂ (sphereHomeomorphOfEq h₁ y) =
      sphereHomeomorphOfEq (h₁.trans h₂) y := by subst h₁; subst h₂; rfl
private def wedgeSphereLiftOfEquiv {κ₁ κ₂ : Type*} {d₁ : κ₁ → ℕ} {d₂ : κ₂ → ℕ}
    (e : κ₁ → κ₂) (hdim : ∀ i, d₁ i = d₂ (e i)) : C(TauCeti.WedgeSum (fun i ↦ sphereBasePt (d₁ i)),
      TauCeti.WedgeSum (fun j ↦ sphereBasePt (d₂ j))) := WedgeSum.lift
    (fun i ↦ (WedgeSum.incl (fun j ↦ sphereBasePt (d₂ j)) (e i)).comp
      ⟨sphereHomeomorphOfEq (hdim i), (sphereHomeomorphOfEq (hdim i)).continuous⟩)
    (WedgeSum.base _) fun i ↦ by
      dsimp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      rw [sphereHomeomorphOfEq_apply_basePt, WedgeSum.incl_apply_self]
private lemma wedgeSphereLiftOfEquiv_comp {α β : Type*} {da : α → ℕ} {db : β → ℕ}
    (f : α → β) (g : β → α) (hfg : ∀ i, g (f i) = i)
    (hf : ∀ i, da i = db (f i)) (hg : ∀ j, db j = da (g j)) (w) :
    wedgeSphereLiftOfEquiv g hg (wedgeSphereLiftOfEquiv f hf w) = w := by
  induction w using WedgeSum.ind with
  | base => simp [wedgeSphereLiftOfEquiv]
  | incl i y =>
      dsimp only [wedgeSphereLiftOfEquiv]; rw [WedgeSum.lift_incl]
      change WedgeSum.lift _ _ _ (WedgeSum.incl _ (f i) _) = _; rw [WedgeSum.lift_incl]
      dsimp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      rw [sphereHomeomorphOfEq_trans_apply]
      have h1 : ∀ (j : α) (hj : j = i) (hpf : da i = da j),
          WedgeSum.incl (fun k ↦ sphereBasePt (da k)) j (sphereHomeomorphOfEq hpf y) =
            WedgeSum.incl (fun k ↦ sphereBasePt (da k)) i y := by
        rintro j rfl hpf; cases hpf; rfl
      exact h1 (g (f i)) (hfg i) _
private def wedgeSphereHomeomorphOfEquiv {κ₁ κ₂ : Type*} {d₁ : κ₁ → ℕ} {d₂ : κ₂ → ℕ}
    (e : κ₁ ≃ κ₂) (hdim : ∀ i, d₁ i = d₂ (e i)) : TauCeti.WedgeSum (fun i ↦ sphereBasePt (d₁ i)) ≃ₜ
      TauCeti.WedgeSum (fun j ↦ sphereBasePt (d₂ j)) :=
  have hinv (j : κ₂) : d₂ j = d₁ (e.symm j) :=
    (congrArg d₂ (e.apply_symm_apply j).symm).trans (hdim (e.symm j)).symm
  ⟨⟨wedgeSphereLiftOfEquiv e hdim, wedgeSphereLiftOfEquiv e.symm hinv,
      wedgeSphereLiftOfEquiv_comp e e.symm e.symm_apply_apply hdim hinv,
      wedgeSphereLiftOfEquiv_comp e.symm e e.apply_symm_apply hinv hdim⟩,
    (wedgeSphereLiftOfEquiv e hdim).continuous, (wedgeSphereLiftOfEquiv e.symm hinv).continuous⟩

/-- When `K.criticalCount M 0 ≤ 1`, `wedgeOfCriticalSpheres K M d` is homeomorphic to
`wedgeOfPositiveSpheres K M d`. -/
def wedgeOfCriticalSpheresHomeomorphPositiveSpheres {ι : Type*}
    (K : AbstractSimplicialComplex ι) (M : Set (Finset ι × Finset ι)) (d : ℕ)
    (h0 : K.criticalCount M 0 ≤ 1) : wedgeOfCriticalSpheres K M d ≃ₜ wedgeOfPositiveSpheres K M d :=
  have : IsEmpty (Fin (K.criticalCount M 0 - 1)) := by
    rw [show K.criticalCount M 0 - 1 = 0 by omega]; infer_instance
  wedgeSphereHomeomorphOfEquiv (Equiv.emptySum _ _) fun
    | .inl i => (IsEmpty.false i).elim | .inr _ => rfl

/-- When `1 ≤ d` and `K.criticalCount M` is concentrated in dimensions `0` and `d` with
`K.criticalCount M d = t`, `wedgeOfPositiveSpheres K M d` is homeomorphic to the `t`-fold wedge
of `d`-spheres. -/
def wedgeOfPositiveSpheresHomeomorphSingleDim {ι : Type*}
    (K : AbstractSimplicialComplex ι) (M : Set (Finset ι × Finset ι)) {d t : ℕ}
    (hd : 1 ≤ d) (hdt : K.criticalCount M d = t)
    (hother : ∀ i : ℕ, i ≠ 0 → i ≠ d → K.criticalCount M i = 0) :
    wedgeOfPositiveSpheres K M d ≃ₜ TauCeti.WedgeSum (fun _ : Fin t ↦ sphereBasePt d) := by
  let kd : Fin d := ⟨d - 1, by omega⟩; have hkd : kd.val + 1 = d := by dsimp [kd]; omega
  have habsurd : ∀ (k : Fin d) (i : Fin (K.criticalCount M (k.val + 1))), k ≠ kd → False :=
    fun k i hk ↦ Fin.elim0
      (Fin.cast (hother (k.val + 1) (by omega) fun h ↦ hk (Fin.ext (by omega))) i)
  refine wedgeSphereHomeomorphOfEquiv
    ⟨fun ⟨k, i⟩ ↦ if hk : k = kd then Fin.cast (by rw [hk, hkd, hdt]) i else (habsurd k i hk).elim,
      fun i ↦ ⟨kd, Fin.cast (by rw [hkd, hdt]) i⟩,
      fun ⟨k, i⟩ ↦ if hk : k = kd then by subst hk; simp else (habsurd k i hk).elim,
      fun _ ↦ by simp⟩ fun p ↦
    if hk : p.1 = kd then (congrArg (fun x : Fin d ↦ x.val + 1) hk).trans hkd
    else (habsurd p.1 p.2 hk).elim
private def zeroSphereSouthPole : TopCat.sphere.{0} 0 :=
  ⟨⟨-(TauCeti.sphereNorthPole 0 : EuclideanSpace ℝ (Fin 1)), by simp⟩⟩
private lemma zeroSphereBasePt_ne_southPole : sphereBasePt 0 ≠ zeroSphereSouthPole := fun h ↦ by
  have h1 := congrArg (fun s : TopCat.sphere.{0} 0 ↦ (s.down : EuclideanSpace ℝ (Fin 1)) 0) h
  dsimp only [sphereBasePt, zeroSphereSouthPole] at h1
  rw [PiLp.neg_apply, TauCeti.coe_sphereNorthPole] at h1
  change (PiLp.single 2 (Fin.last 0) (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) 0 =
    -(PiLp.single 2 (Fin.last 0) (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) 0 at h1
  simp only [PiLp.single_apply, Fin.last_zero, ↓reduceIte] at h1; linarith
private lemma zeroSphere_eq_base_or_south (s : TopCat.sphere.{0} 0) :
    s = sphereBasePt 0 ∨ s = zeroSphereSouthPole :=
  (eq_or_eq_neg_of_norm_eq_of_finrank_eq_one finrank_euclideanSpace_fin
    (x := (s.down : EuclideanSpace ℝ (Fin 1)))
    (y := (TauCeti.sphereNorthPole 0 : EuclideanSpace ℝ (Fin 1)))
    (by rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere])).imp
    (fun h ↦ ULift.ext (Subtype.ext h)) (fun h ↦ ULift.ext (Subtype.ext h))
private instance instDiscreteTopologyZeroSphere : DiscreteTopology (TopCat.sphere.{0} 0) :=
  have : Finite (TopCat.sphere.{0} 0) := Finite.of_surjective
    (fun b : Bool ↦ cond b (sphereBasePt 0) zeroSphereSouthPole)
    fun s ↦ (zeroSphere_eq_base_or_south s).elim (fun h ↦ ⟨true, h.symm⟩) (fun h ↦ ⟨false, h.symm⟩)
  have : T1Space (TopCat.sphere.{0} 0) :=
    inferInstanceAs (T1Space (ULift.{0} (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)))
  Finite.instDiscreteTopology
private def wedgeOfCriticalSpheresHomeomorphPositiveSpheresSum {ι : Type*}
    (K : AbstractSimplicialComplex ι) (M : Set (Finset ι × Finset ι)) (d : ℕ) :
    wedgeOfCriticalSpheres K M d ≃ₜ
      wedgeOfPositiveSpheres K M d ⊕ Fin (K.criticalCount M 0 - 1) := by
  classical
  let m := K.criticalCount M 0 - 1
  let baseCrit := fun idx : CriticalSphereIndex K M d ↦ sphereBasePt (criticalSphereDim idx)
  let basePos := fun idx : PositiveSphereIndex K M d ↦ sphereBasePt (idx.1.val + 1)
  let toF : C(TauCeti.WedgeSum baseCrit, TauCeti.WedgeSum basePos ⊕ Fin m) :=
    WedgeSum.lift (x := baseCrit)
      (fun | .inl j => ⟨fun s ↦ if s = sphereBasePt 0 then .inl (WedgeSum.base basePos) else .inr j,
              continuous_of_discreteTopology⟩
           | .inr p => ⟨fun s ↦ .inl (WedgeSum.incl basePos p s),
              continuous_inl.comp (WedgeSum.incl basePos p).continuous⟩)
      (.inl (WedgeSum.base basePos))
      (fun | .inl _ => ite_eq_left_iff.mpr fun h ↦ absurd rfl h
           | .inr p => congrArg Sum.inl (WedgeSum.incl_apply_self p))
  let invPos : C(TauCeti.WedgeSum basePos, TauCeti.WedgeSum baseCrit) :=
    WedgeSum.lift (x := basePos) (fun p ↦ ⟨_, (WedgeSum.incl baseCrit (.inr p)).continuous⟩)
      (WedgeSum.base baseCrit) (fun p ↦ WedgeSum.incl_apply_self (x := baseCrit) (.inr p))
  let invF : C(TauCeti.WedgeSum basePos ⊕ Fin m, TauCeti.WedgeSum baseCrit) :=
    ⟨Sum.elim invPos (fun j ↦ WedgeSum.incl baseCrit (.inl j) zeroSphereSouthPole),
      continuous_sum_dom.mpr ⟨invPos.continuous, continuous_of_discreteTopology⟩⟩
  exact ⟨⟨toF, invF, fun w ↦ by
      induction w using WedgeSum.ind with
      | base => dsimp only [toF, invF]; rw [WedgeSum.lift_base]; exact WedgeSum.lift_base _ _ _
      | incl idx y =>
          dsimp only [toF, invF]; rw [WedgeSum.lift_incl]; cases idx with
          | inr p => exact WedgeSum.lift_incl _ _ _ _ _
          | inl j =>
              change invF (if y = sphereBasePt 0 then .inl (WedgeSum.base basePos) else .inr j) = _
              rcases zeroSphere_eq_base_or_south y with rfl | rfl
              · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
                dsimp only [invF, ContinuousMap.coe_mk, Sum.elim_inl, invPos]
                rw [WedgeSum.lift_base, WedgeSum.incl_apply_self]
              · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm zeroSphereBasePt_ne_southPole]; rfl,
    by rintro (z | j)
       · dsimp only [invF, ContinuousMap.coe_mk, Sum.elim_inl]; induction z using WedgeSum.ind with
         | base => dsimp only [invPos]; rw [WedgeSum.lift_base]; exact WedgeSum.lift_base _ _ _
         | incl p s =>
             dsimp only [invPos, toF]; rw [WedgeSum.lift_incl]
             exact WedgeSum.lift_incl (x := baseCrit) _ _ _ (Sum.inr p) s
       · dsimp only [invF, ContinuousMap.coe_mk, Sum.elim_inr, toF]; rw [WedgeSum.lift_incl]
         exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm zeroSphereBasePt_ne_southPole⟩,
    toF.continuous, invF.continuous⟩

end SphereWedgeCarriers

/-! ### 2. Simplex, Disk, and Sphere Topological Bridges -/

section SimplexDiskBridges
private def subcomplexRestrictionHomeomorph {ι : Type u} {K : AbstractSimplicialComplex ι}
    {P Q : PreAbstractSimplicialComplex ι} (hPQ : P ≤ Q) :
    {y : K.SubcomplexSet Q | y.1.1.support ∈ P} ≃ₜ K.SubcomplexSet P :=
  ⟨⟨fun x ↦ ⟨x.1.1, x.2⟩, fun x ↦ ⟨⟨x.1, hPQ x.2⟩, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    continuous_induced_rng.mpr ((continuous_subtype_val (p := fun x : Realization K ↦
      x.1.support ∈ Q)).comp continuous_subtype_val),
    continuous_induced_rng.mpr (continuous_induced_rng.mpr continuous_subtype_val)⟩
private lemma simplexBoundary_le_simplex {ι : Type*} (α : Finset ι) :
    simplexBoundary α ≤ simplex α :=
  fun _ h ↦ mem_simplex.mpr ⟨(mem_simplexBoundary.mp h).1, (mem_simplexBoundary.mp h).2.subset⟩
private lemma simplex_le_of_mem {ι : Type*} {K : AbstractSimplicialComplex ι}
    {α : Finset ι} (hαK : α ∈ K) : simplex α ≤ K.toPreAbstractSimplicialComplex :=
  fun _ h ↦ (K.isRelLowerSet_faces hαK).2 (mem_simplex.mp h).2 (mem_simplex.mp h).1

variable {ι : Type u} {K : AbstractSimplicialComplex ι} {α : Finset ι} {d : ℕ}
private def simplexEmbedding (hα : α.card = d + 1) :
    {f : Fin (d + 1) ↪ ι // Finset.univ.map f = α} :=
  have hex := Function.Embedding.exists_of_card_eq_finset (α := Fin (d + 1)) (s := α)
    (by simpa using hα.symm)
  ⟨hex.choose, hex.choose_spec⟩
private lemma simplexUniv_eq_top (d : ℕ) : simplex (Finset.univ : Finset (Fin (d + 1))) =
    (⊤ : AbstractSimplicialComplex (Fin (d + 1))).toPreAbstractSimplicialComplex := simplex_univ
private lemma simplexUniv_map_eq [DecidableEq ι] (hα : α.card = d + 1) :
    (simplex (Finset.univ : Finset (Fin (d + 1)))).map (simplexEmbedding hα).1 = simplex α := by
  rw [map_simplex, ← Finset.map_eq_image, (simplexEmbedding hα).2]
private def simplexHomeomorphDisk [DecidableEq ι] (hα : α.card = d + 1) (hαK : α ∈ K) :
    ↥(K.SubcomplexSet (simplex α)) ≃ₜ TopCat.disk.{u} d :=
  ((simplex (Finset.univ : Finset (Fin (d + 1)))).realizationRelabelingHomeomorph
    (simplexEmbedding hα).1 (simplexUniv_map_eq hα) (simplexUniv_eq_top d)
    (simplex_le_of_mem hαK)).symm.trans
    ((realizationTopHomeomorphClosedBall d).trans Homeomorph.ulift.{u}.symm)
private lemma simplexHomeomorphDisk_mem_range_boundary_iff {hdec : DecidableEq ι}
    (hα : α.card = d + 1) (hαK : α ∈ K) (x : ↥(K.SubcomplexSet (simplex α))) :
    @simplexHomeomorphDisk ι K α d hdec hα hαK x ∈
      Set.range (TopCat.diskBoundaryInclusion.{u} d) ↔ x.1.1.support ⊂ α := by
  classical
  let f := (simplexEmbedding hα).1
  let r := ((simplex (Finset.univ : Finset (Fin (d + 1)))).realizationRelabelingHomeomorph
    f (simplexUniv_map_eq hα) (simplexUniv_eq_top d) (simplex_le_of_mem hαK)).symm
  rw [TauCeti.mem_range_diskBoundaryInclusion_iff (@simplexHomeomorphDisk ι K α d hdec hα hαK x)]
  change ‖(realizationTopHomeomorphClosedBall d (r x)).1‖ = 1 ↔ x.1.1.support ⊂ α
  rw [realizationTopHomeomorphClosedBall_norm_eq_one_iff]
  have hsub_α : x.1.1.support ⊆ α := (mem_simplex.mp x.2).2
  have hsupp_eq : (r x).1.support = Finset.univ ↔ x.1.1.support = α := by
    have hval : (r x).1 = Finsupp.comapDomain f x.1.1 f.injective.injOn :=
      (simplex _).realizationRelabelingHomeomorph_symm_val
        f (simplexUniv_map_eq hα) (simplexUniv_eq_top d) (simplex_le_of_mem hαK) x
    rw [Finset.eq_univ_iff_forall]
    refine ⟨fun hall ↦ Finset.Subset.antisymm hsub_α fun v hv ↦ ?_, fun heq i ↦ ?_⟩
    · rw [← (simplexEmbedding hα).2, Finset.mem_map] at hv; obtain ⟨i, _, rfl⟩ := hv
      have hi := hall i; rw [hval, Finsupp.mem_support_iff, Finsupp.comapDomain_apply] at hi
      exact Finsupp.mem_support_iff.mpr hi
    · have hmem : f i ∈ x.1.1.support := by
        rw [heq, ← (simplexEmbedding hα).2]; exact Finset.mem_map_of_mem f (Finset.mem_univ i)
      rw [hval, Finsupp.mem_support_iff, Finsupp.comapDomain_apply] at *; exact hmem
  rw [ne_eq, hsupp_eq, Finset.ssubset_iff_subset_ne, and_iff_right hsub_α]
private def simplexBoundaryHomeomorphDiskBoundary [DecidableEq ι]
    (hα : α.card = d + 1) (hαK : α ∈ K) :
    ↥(K.SubcomplexSet (simplexBoundary α)) ≃ₜ TopCat.diskBoundary.{u} d := by
  let h := simplexHomeomorphDisk hα hαK
  have hset : ({y : K.SubcomplexSet (simplex α) | y.1.1.support ∈ simplexBoundary α} : Set _) =
      {y : K.SubcomplexSet (simplex α) | y.1.1.support ⊂ α} :=
    Set.ext fun y ↦ ⟨fun hy ↦ (mem_simplexBoundary.mp hy).2,
      fun hy ↦ mem_simplexBoundary.mpr ⟨(mem_simplex.mp y.2).1, hy⟩⟩
  have himg : h '' {y : K.SubcomplexSet (simplex α) | y.1.1.support ⊂ α} =
      Set.range (TopCat.diskBoundaryInclusion.{u} d) := by
    ext z; simp only [Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨y, hy, hyz⟩ ↦ hyz ▸ (simplexHomeomorphDisk_mem_range_boundary_iff hα hαK y).mpr hy,
      fun hz ↦ ⟨h.symm z, (simplexHomeomorphDisk_mem_range_boundary_iff hα hαK (h.symm z)).mp
        (by rw [h.apply_symm_apply]; exact hz), h.apply_symm_apply z⟩⟩
  exact (subcomplexRestrictionHomeomorph (simplexBoundary_le_simplex α)).symm.trans
    ((Homeomorph.setCongr hset).trans ((h.image _).trans ((Homeomorph.setCongr himg).trans
      (TopCat.isClosedEmbedding_diskBoundaryInclusion.{u} d).isEmbedding.toHomeomorph.symm)))
private lemma diskBoundaryInclusion_simplexBoundaryHomeomorphDiskBoundary {hdec : DecidableEq ι}
    (hα : α.card = d + 1) (hαK : α ∈ K) (x : ↥(K.SubcomplexSet (simplexBoundary α))) :
    TopCat.diskBoundaryInclusion.{u} d
      (@simplexBoundaryHomeomorphDiskBoundary ι K α d hdec hα hαK x) =
      @simplexHomeomorphDisk ι K α d hdec hα hαK ⟨x.1, simplexBoundary_le_simplex α x.2⟩ :=
  congrArg Subtype.val ((TopCat.isClosedEmbedding_diskBoundaryInclusion.{u} d
    ).isEmbedding.toHomeomorph.apply_symm_apply
    ⟨@simplexHomeomorphDisk ι K α d hdec hα hαK ⟨x.1, simplexBoundary_le_simplex α x.2⟩,
      (simplexHomeomorphDisk_mem_range_boundary_iff hα hαK _).mpr (mem_simplexBoundary.mp x.2).2⟩)
private def simplexQuotientSphereMap [DecidableEq ι] (hd : 1 ≤ d) (hα : α.card = d + 1)
    (hαK : α ∈ K) : C(↥(K.SubcomplexSet (simplex α)), TopCat.sphere.{0} d) :=
  have : NeZero d := ⟨by omega⟩
  ⟨fun x ↦ ULift.up (TauCeti.closedBallToSphere d (simplexHomeomorphDisk hα hαK x).down),
    continuous_uliftUp.comp ((TauCeti.closedBallToSphere d).continuous.comp
      (continuous_uliftDown.comp (simplexHomeomorphDisk hα hαK).continuous))⟩
private lemma simplexQuotientSphereMap_eq_northPole_iff {hdec : DecidableEq ι} (hd : 1 ≤ d)
    (hα : α.card = d + 1) (hαK : α ∈ K) (x : ↥(K.SubcomplexSet (simplex α))) :
    @simplexQuotientSphereMap ι K α d hdec hd hα hαK x = sphereBasePt d ↔ x.1.1.support ⊂ α := by
  have : NeZero d := ⟨by omega⟩
  rw [← simplexHomeomorphDisk_mem_range_boundary_iff (hdec := hdec) hα hαK x,
    TauCeti.mem_range_diskBoundaryInclusion_iff]
  exact ULift.ext_iff.trans TauCeti.closedBallToSphere_eq_sphereNorthPole_iff
private lemma simplexQuotientSphereMap_eq_iff {hdec : DecidableEq ι} (hd : 1 ≤ d)
    (hα : α.card = d + 1) (hαK : α ∈ K) (x y : ↥(K.SubcomplexSet (simplex α))) :
    @simplexQuotientSphereMap ι K α d hdec hd hα hαK x =
      @simplexQuotientSphereMap ι K α d hdec hd hα hαK y ↔
      x = y ∨ (x.1.1.support ⊂ α ∧ y.1.1.support ⊂ α) := by
  rw [← simplexHomeomorphDisk_mem_range_boundary_iff (hdec := hdec) hα hαK x,
    ← simplexHomeomorphDisk_mem_range_boundary_iff (hdec := hdec) hα hαK y,
    TauCeti.mem_range_diskBoundaryInclusion_iff, TauCeti.mem_range_diskBoundaryInclusion_iff]
  exact ULift.ext_iff.trans (TauCeti.closedBallToSphere_eq_closedBallToSphere_iff.trans
    (or_congr_left ⟨fun h ↦
      (@simplexHomeomorphDisk ι K α d hdec hα hαK).injective (ULift.ext h), (· ▸ rfl)⟩))
private lemma simplexQuotientSphereMap_surjective {hdec : DecidableEq ι} (hd : 1 ≤ d)
    (hα : α.card = d + 1) (hαK : α ∈ K) :
    Function.Surjective (@simplexQuotientSphereMap ι K α d hdec hd hα hαK) := fun s ↦ by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨b, hb⟩ := TauCeti.closedBallToSphere_surjective (n := d) s.down
  obtain ⟨x, hx⟩ := (@simplexHomeomorphDisk ι K α d hdec hα hαK).surjective (ULift.up b)
  refine ⟨x, ULift.ext ?_⟩
  change (TauCeti.closedBallToSphere d) (@simplexHomeomorphDisk ι K α d hdec hα hαK x).down = s.down
  rw [congrArg ULift.down hx, hb]

end SimplexDiskBridges

/-! ### 3. Collapse Homotopy Equivalences -/

section CollapseHomotopy

variable {ι : Type*} {K : AbstractSimplicialComplex ι}
private lemma elementaryCollapsesTo_homotopyEquiv {P₁ P₂ : PreAbstractSimplicialComplex ι}
    (h : PreAbstractSimplicialComplex.ElementaryCollapsesTo P₁ P₂)
    (hP₁ : P₁ ≤ K.toPreAbstractSimplicialComplex) :
    Nonempty (K.SubcomplexSet P₂ ≃ₕ K.SubcomplexSet P₁) := by
  obtain ⟨r, hr, ⟨H⟩⟩ := h.exists_strong_deformation_retraction hP₁
  let r' : C(K.SubcomplexSet P₁, K.SubcomplexSet P₂) :=
    (subcomplexRestrictionHomeomorph (K := K) h.le : C(_, _)).comp r
  let incl : C(K.SubcomplexSet P₂, K.SubcomplexSet P₁) :=
    ContinuousMap.inclusion (s := K.SubcomplexSet P₂) (t := K.SubcomplexSet P₁) (fun _ hx ↦ h.le hx)
  exact ⟨⟨incl, r', ⟨⟨fun p ↦ r' ⟨p.2.1, h.le p.2.2⟩, (r'.comp (incl.comp
        (ContinuousMap.snd : C(unitInterval × K.SubcomplexSet P₂, K.SubcomplexSet P₂)))
      ).continuous⟩,
      fun _ ↦ rfl, fun a ↦ Subtype.ext (congrArg
        (fun z : Subtype (fun x : K.SubcomplexSet P₁ ↦ x.1.1.support ∈ P₂) ↦ z.1.1)
        (hr ⟨⟨a.1, h.le a.2⟩, a.2⟩))⟩, ⟨H.toHomotopy.symm⟩⟩⟩
private lemma collapsesTo_homotopyEquiv {P₁ P₂ : PreAbstractSimplicialComplex ι}
    (h : PreAbstractSimplicialComplex.CollapsesTo P₁ P₂)
    (hP₁ : P₁ ≤ K.toPreAbstractSimplicialComplex) :
    Nonempty (K.SubcomplexSet P₂ ≃ₕ K.SubcomplexSet P₁) := by
  induction h using PreAbstractSimplicialComplex.CollapsesTo.trans_induction_on with
  | refl _ => exact ⟨ContinuousMap.HomotopyEquiv.refl _⟩
  | single h1 => exact elementaryCollapsesTo_homotopyEquiv h1 hP₁
  | trans h12 h23 ih12 ih23 =>
      obtain ⟨e12⟩ := ih12 hP₁; obtain ⟨e23⟩ := ih23 (h12.le.trans hP₁); exact ⟨e23.trans e12⟩
private lemma eq_vertex_of_support_singleton {v : ι}
    (hvK : ({v} : Finset ι) ∈ K) (x : K.Realization) (hx : x.1.support = {v}) : x = vertex K v := by
  apply Subtype.ext; ext u; by_cases hu : u = v
  · subst hu; have hsum := Realization.sum_eq_one K x
    rw [Finsupp.sum_of_support_subset x.1 (Finset.subset_of_eq hx) _ (fun _ _ ↦ rfl),
      Finset.sum_singleton] at hsum; simp [vertex_val, hsum]
  · simp [vertex_val, hu,
      Finsupp.notMem_support_iff.mp (by rw [hx, Finset.mem_singleton]; exact hu)]
private lemma collapsesTo_point_contractibleSpace {P : PreAbstractSimplicialComplex ι} {v : ι}
    (h : PreAbstractSimplicialComplex.CollapsesTo P (PreAbstractSimplicialComplex.point v))
    (hP : P ≤ K.toPreAbstractSimplicialComplex) : ContractibleSpace ↥(K.SubcomplexSet P) := by
  have hvK : ({v} : Finset ι) ∈ K := hP (h.le (PreAbstractSimplicialComplex.mem_point.mpr rfl))
  have huniq : Unique ↥(K.SubcomplexSet (PreAbstractSimplicialComplex.point v)) :=
    ⟨⟨vertex K v, by simp [PreAbstractSimplicialComplex.mem_point]⟩, fun x ↦ Subtype.ext
      (eq_vertex_of_support_singleton hvK x.1 (PreAbstractSimplicialComplex.mem_point.mp x.2))⟩
  obtain ⟨e⟩ := collapsesTo_homotopyEquiv h hP
  refine (contractible_iff_id_nullhomotopic _).mpr ⟨e default, ⟨?_⟩⟩; let H := e.symm.left_inv.some
  exact show (ContinuousMap.id _).Homotopy (ContinuousMap.const _ (e.toFun default)) from
    { toFun := fun p ↦ H.symm p, continuous_toFun := H.symm.continuous,
      map_zero_left := fun _ ↦ by
        rw [ContinuousMap.Homotopy.symm_apply, unitInterval.symm_zero, H.apply_one],
      map_one_left := fun x ↦ by
        rw [ContinuousMap.Homotopy.symm_apply, unitInterval.symm_one, H.apply_zero,
          ContinuousMap.comp_apply, Subsingleton.elim (e.symm.toFun x) default]; rfl }

end CollapseHomotopy

/-! ### 4. Forman's Fundamental Theorem and Sphere-Wedge Criteria -/
private def realizationSubcomplexTopHomeomorph {ι : Type*} (K : AbstractSimplicialComplex ι) :
    ↥(K.SubcomplexSet (K.toPreAbstractSimplicialComplex)) ≃ₜ K.Realization :=
  ⟨⟨fun x ↦ x.1, fun x ↦ ⟨x, K.support_mem x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    continuous_subtype_val, continuous_induced_rng.mpr continuous_id⟩
private lemma isClosedEmbedding_subcomplexMono {ι : Type*} {K : AbstractSimplicialComplex ι}
    {P Q : PreAbstractSimplicialComplex ι} (hPQ : P ≤ Q)
    (hQ : Q ≤ K.toPreAbstractSimplicialComplex) : Topology.IsClosedEmbedding
      (fun x : ↥(K.SubcomplexSet P) ↦ (⟨x.1, hPQ x.2⟩ : ↥(K.SubcomplexSet Q))) := by
  refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (continuous_induced_rng.mpr continuous_subtype_val)
    (fun _ _ hxy ↦ Subtype.ext (Subtype.mk.inj hxy)) fun s hs ↦ ?_
  have himg : (Subtype.val : ↥(K.SubcomplexSet Q) → Realization K) ⁻¹'
      ((Subtype.val : ↥(K.SubcomplexSet P) → Realization K) '' s) =
      (fun x : ↥(K.SubcomplexSet P) ↦ (⟨x.1, hPQ x.2⟩ : ↥(K.SubcomplexSet Q))) '' s := by
    ext y; simp only [Set.mem_preimage, Set.mem_image]
    exact ⟨fun ⟨x, hxs, hxy⟩ ↦ ⟨x, hxs, Subtype.ext hxy⟩,
      fun ⟨x, hxs, hxy⟩ ↦ ⟨x, hxs, congrArg Subtype.val hxy⟩⟩
  rw [← himg]; exact ((K.isClosed_setOf_support_mem (hPQ.trans hQ)
    ).isClosedEmbedding_subtypeVal.isClosedMap _ hs).preimage continuous_subtype_val
private lemma hasHomotopyExtensionProperty_diskBoundary (n : ℕ) :
    TauCeti.HasHomotopyExtensionProperty (Set.range (TopCat.diskBoundaryInclusion.{u} n)) := by
  let E := ULift.{u} (EuclideanSpace ℝ (Fin n))
  let e : Metric.closedBall (0 : E) 1 ≃ₜ TopCat.disk.{u} n :=
    { toFun := fun x ↦ ⟨⟨x.1.down, x.2⟩⟩, invFun := fun z ↦ ⟨⟨z.down⟩, z.down.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      continuous_toFun := continuous_uliftUp.comp
        ((continuous_uliftDown.comp continuous_subtype_val).subtype_mk _),
      continuous_invFun := (continuous_uliftUp.comp
        (continuous_subtype_val.comp continuous_uliftDown)).subtype_mk _ }
  have himg : e '' {x : Metric.closedBall (0 : E) 1 | (x : E) ∈ Metric.sphere 0 1} =
      Set.range (TopCat.diskBoundaryInclusion.{u} n) := by
    ext z; simp only [Set.mem_image, Set.mem_ofPred_eq, Metric.mem_sphere, dist_zero_right]
    exact ⟨fun ⟨x, hx, hxz⟩ ↦ (TauCeti.mem_range_diskBoundaryInclusion_iff z).mpr (hxz ▸ hx),
      fun hz ↦ ⟨e.symm z, (TauCeti.mem_range_diskBoundaryInclusion_iff z).mp hz,
        e.apply_symm_apply z⟩⟩
  rw [← himg]; exact (TauCeti.hasHomotopyExtensionProperty_sphere_closedBall (E := E)).image e
@[instance_reducible]
private def emptyCWComplex : Topology.CWComplex (Set.univ : Set PEmpty.{u + 1}) where
  cell _ := PEmpty.{u + 1}; map _ i := i.elim; source_eq _ i := i.elim
  continuousOn _ i := i.elim; continuousOn_symm _ i := i.elim
  pairwiseDisjoint' := fun ⟨_, i⟩ _ ↦ i.elim; mapsTo' {_} {i} := i.elim
  closed' _ _ _ := by convert isClosed_empty (X := PEmpty.{u + 1}); ext x; exact x.elim
  union' := by ext x; exact x.elim
private def attachBoundaryMap {ι : Type u} [DecidableEq ι] {K : AbstractSimplicialComplex ι}
    {P : PreAbstractSimplicialComplex ι} {α : Finset ι} {d : ℕ}
    (hαK : α ∈ K) (hα : α.card = d + 1) (hbd : simplexBoundary α ≤ P) :
    TopCat.diskBoundary.{u} d ⟶ TopCat.of.{u} (↥(K.SubcomplexSet P)) :=
  TopCat.ofHom ⟨fun z ↦ ⟨((simplexBoundaryHomeomorphDiskBoundary hα hαK).symm z).1,
    hbd ((simplexBoundaryHomeomorphDiskBoundary hα hαK).symm z).2⟩, continuous_induced_rng.mpr
    ((continuous_subtype_val (p := fun x : Realization K ↦ x.1.support ∈ simplexBoundary α)).comp
      (simplexBoundaryHomeomorphDiskBoundary hα hαK).symm.continuous)⟩
private lemma isPushout_attachSimplex {ι : Type u} [DecidableEq ι]
    {K : AbstractSimplicialComplex ι} {P : PreAbstractSimplicialComplex ι}
    {α : Finset ι} {d : ℕ} (hP : P ≤ K.toPreAbstractSimplicialComplex)
    (hαK : α ∈ K) (hα : α.card = d + 1) (hα_not : α ∉ P) (hbd : simplexBoundary α ≤ P) :
    let hPQ : P ≤ P ⊔ simplex α := le_sup_left
    let i : TopCat.of.{u} (↥(K.SubcomplexSet P)) ⟶
        TopCat.of.{u} (↥(K.SubcomplexSet (P ⊔ simplex α))) :=
      TopCat.ofHom ⟨fun x ↦ ⟨x.1, hPQ x.2⟩, continuous_induced_rng.mpr continuous_subtype_val⟩
    let j : TopCat.disk.{u} d ⟶ TopCat.of.{u} (↥(K.SubcomplexSet (P ⊔ simplex α))) :=
      TopCat.ofHom ⟨fun z ↦ ⟨((simplexHomeomorphDisk hα hαK).symm z).1,
        (le_sup_right : simplex α ≤ P ⊔ simplex α) ((simplexHomeomorphDisk hα hαK).symm z).2⟩,
        continuous_induced_rng.mpr ((continuous_subtype_val (p := fun x : Realization K ↦
          x.1.support ∈ simplex α)).comp (simplexHomeomorphDisk hα hαK).symm.continuous)⟩
    IsPushout (TopCat.diskBoundaryInclusion.{u} d) (attachBoundaryMap hαK hα hbd) j i := by
  intro hPQ i j; let a := attachBoundaryMap hαK hα hbd; let hD := simplexHomeomorphDisk hα hαK
  let hB := simplexBoundaryHomeomorphDiskBoundary hα hαK
  let bd := TopCat.diskBoundaryInclusion.{u} d; let Uα := ↥(K.SubcomplexSet (simplex α))
  have hQ : P ⊔ simplex α ≤ K.toPreAbstractSimplicialComplex := sup_le hP (simplex_le_of_mem hαK)
  have hi_emb := isClosedEmbedding_subcomplexMono hPQ hQ
  have hj_emb := (isClosedEmbedding_subcomplexMono (le_sup_right : simplex α ≤ P ⊔ simplex α) hQ
    ).comp hD.symm.isClosedEmbedding
  have hw : bd ≫ j = a ≫ i := by
    refine TopCat.hom_ext (ContinuousMap.ext fun z ↦ Subtype.ext ?_)
    have h1 := diskBoundaryInclusion_simplexBoundaryHomeomorphDiskBoundary
      (hdec := ‹_›) hα hαK (hB.symm z)
    rw [Homeomorph.apply_symm_apply] at h1; change (hD.symm (bd z)).1 = (hB.symm z).1
    exact congrArg (fun u : Uα ↦ u.1) (hD.injective ((hD.apply_symm_apply (bd z)).trans h1))
  have hcover : Set.range j ∪ Set.range i = Set.univ := by
    ext y; simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
    exact (mem_sup.mp (show y.1.1.support ∈ P ⊔ simplex α from y.2)).symm.imp
      (fun hyA ↦ ⟨hD ⟨y.1, hyA⟩,
        Subtype.ext (congrArg (fun u : Uα ↦ u.1) (hD.symm_apply_apply ⟨y.1, hyA⟩))⟩)
      fun hyP ↦ ⟨⟨y.1, hyP⟩, rfl⟩
  have hij : ∀ (z : TopCat.disk.{u} d) (x : ↥(K.SubcomplexSet P)),
      j z = i x → ∃ s : TopCat.diskBoundary.{u} d, bd s = z ∧ a s = x := fun z x hzx ↦ by
    have hval : (hD.symm z).1 = x.1 :=
      congrArg (fun u : ↥(K.SubcomplexSet (P ⊔ simplex α)) ↦ u.1) hzx
    have hsupp_bd : (hD.symm z).1.1.support ∈ simplexBoundary α :=
      mem_simplexBoundary.mpr ⟨(mem_simplex.mp (hD.symm z).2).1, Finset.ssubset_iff_subset_ne.mpr
        ⟨(mem_simplex.mp (hD.symm z).2).2, fun heq ↦ hα_not (heq ▸ (hval ▸ x.2))⟩⟩
    refine ⟨hB ⟨(hD.symm z).1, hsupp_bd⟩, ?_, ?_⟩
    · dsimp only [bd]; rw [diskBoundaryInclusion_simplexBoundaryHomeomorphDiskBoundary]
      exact hD.apply_symm_apply z
    · apply Subtype.ext; change (hB.symm (hB _)).1 = x.1; rw [hB.symm_apply_apply]; exact hval
  have hglue (s : PushoutCocone bd a) :
      ∃ g : TopCat.of.{u} ↥(K.SubcomplexSet (P ⊔ simplex α)) ⟶ s.pt,
        j ≫ g = s.inl ∧ ∀ k : Unit, i ≫ g = s.inr :=
    TopCat.exists_glue_of_isClosedEmbedding (ι := Unit)
      (B := fun _ : Unit ↦ TopCat.of.{u} ↥(K.SubcomplexSet P)) hj_emb (fun _ ↦ hi_emb)
      (by simpa [Set.iUnion_const] using hcover) (fun k l hne ↦ absurd (Subsingleton.elim k l) hne)
      s.inl (fun _ ↦ s.inr) fun _ z x hzx ↦ by
        obtain ⟨t, rfl, rfl⟩ := hij z x hzx; exact ConcreteCategory.congr_hom s.condition t
  exact IsPushout.of_isColimit' ⟨hw⟩ (PushoutCocone.IsColimit.mk hw (fun s ↦ (hglue s).choose)
    (fun s ↦ (hglue s).choose_spec.1) (fun s ↦ (hglue s).choose_spec.2 ()) fun s m hm1 hm2 ↦ by
      ext y; rcases hcover.symm ▸ Set.mem_univ y with ⟨z, rfl⟩ | ⟨x, rfl⟩
      · rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, hm1,
          (hglue s).choose_spec.1]
      · rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, hm2,
          (hglue s).choose_spec.2 ()])
private lemma cellAttachment_single_cwComplex {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [Topology.CWComplex (Set.univ : Set Y)]
    (hfinY : ∀ r : ℕ, Finite (Topology.RelCWComplex.cell (Set.univ : Set Y) r))
    {d : ℕ} (a : C(TopCat.diskBoundary.{u} d, Y))
    (ha : ∀ z, a z ∈ (Topology.RelCWComplex.skeletonLT (Set.univ : Set Y) d : Set Y)) :
    let φ : PUnit.{u + 1} → (TopCat.diskBoundary.{u} d ⟶ TopCat.of.{u} Y) := fun _ ↦ TopCat.ofHom a
    let Y' : Type u := TauCeti.cellAttachment.{u} φ
    ∃ (_ : T2Space Y') (_ : CompactSpace Y') (_ : Topology.CWComplex (Set.univ : Set Y')),
      (∀ r : ℕ, Finite (Topology.RelCWComplex.cell (Set.univ : Set Y') r)) ∧
      ∀ r : ℕ, Nat.card (Topology.RelCWComplex.cell (Set.univ : Set Y') r) =
        Nat.card (Topology.RelCWComplex.cell (Set.univ : Set Y) r) + (if r = d then 1 else 0) := by
  intro φ Y'; let ht2 : T2Space Y' := TauCeti.instT2SpaceCellAttachment.{u} φ
  let f := TauCeti.cellAttachmentIncl.{u} φ
  let sBd := Limits.Sigma.map fun _ : PUnit.{u + 1} ↦ TopCat.diskBoundaryInclusion.{u} d
  let cell0 : TopCat.disk.{u} d ⟶ TopCat.of.{u} Y' :=
    Sigma.ι (fun _ : PUnit.{u + 1} ↦ TopCat.disk.{u} d) PUnit.unit ≫ pushout.inr (Sigma.desc φ) sBd
  have hcov : Set.range f ∪ Set.range cell0 = Set.univ := by
    have h := TauCeti.TopCat.range_union_iUnion_range_of_isPushout_sigma
      (IsPushout.of_hasPushout (Sigma.desc φ) sBd)
    ext y; simp only [Set.mem_union, Set.mem_univ, iff_true]
    have hy : y ∈ Set.univ := trivial; rw [← h, Set.mem_union, Set.mem_iUnion] at hy
    exact hy.imp id fun ⟨⟨⟩, hy2⟩ ↦ hy2
  have hcomp : CompactSpace Y' := by
    let : CompactSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
    let : CompactSpace (TopCat.disk.{u} d) := Homeomorph.ulift.{u, 0}.symm.compactSpace
    rw [← isCompact_univ_iff, ← hcov]
    exact (isCompact_range f.hom.continuous).union (isCompact_range cell0.hom.continuous)
  let c := TauCeti.cellAttachmentAttachCells.{u} φ
  let rCW_rel := c.toRelativeCWComplex.toRelCWComplex
  have hf_emb := TauCeti.isClosedEmbedding_cellAttachmentIncl.{u} φ
  let rCW_base := hf_emb.relCWComplex Set.image_univ (Set.image_empty _)
  let eCell := hf_emb.relCWComplexCellEquiv Set.image_univ (Set.image_empty _)
  have htrans_cond : ∀ (n : ℕ) (j : @Topology.RelCWComplex.cell Y' _ (Set.univ : Set Y')
        (Set.range f) rCW_rel n),
      @Topology.RelCWComplex.cellFrontier Y' _ (Set.univ : Set Y') (Set.range f) rCW_rel n j ∩
        Set.range f ⊆ @Topology.RelCWComplex.skeletonLT Y' _ ht2 (Set.range f) ∅ rCW_base n := by
    intro n j; by_cases hnd : n = d
    · subst hnd; rintro y ⟨⟨u, hu_sp, rfl⟩, _⟩
      let u_cb : Metric.closedBall (0 : Fin n → ℝ) 1 := ⟨u, Metric.sphere_subset_closedBall hu_sp⟩
      obtain ⟨z, hz⟩ := (TauCeti.norm_diskHomeomorphClosedBall_eq_one_iff
        ((TauCeti.diskHomeomorphClosedBall n).symm u_cb)).mp
        (by simpa [u_cb, Metric.mem_sphere, dist_zero_right] using hu_sp)
      have hmap_cell : @Topology.RelCWComplex.map Y' _ (Set.univ : Set Y')
          (Set.range f) rCW_rel n j u = f (a z) := by
        have h1 := c.map_cellToRelCWComplexEquiv_symm (c.cellToRelCWComplexEquiv j) u_cb
        rw [Equiv.symm_apply_apply, ← hz] at h1
        have hj_eq : c.cellToRelCWComplexEquiv j = PUnit.unit := rfl
        rw [h1, hj_eq, TauCeti.cellAttachmentAttachCells_cell]
        exact ConcreteCategory.congr_hom (TauCeti.cellAttachment_boundary.{u} φ PUnit.unit).symm z
      rw [hmap_cell]; rcases ((Topology.RelCWComplex.mem_skeletonLT_iff (C := (Set.univ : Set Y))
        (D := ∅) (n := (n : ℕ∞)) (x := a z)).mp (ha z)) with hx0 | ⟨m, hmn, idx, hx_cl⟩
      · exact hx0.elim
      · refine (@Topology.RelCWComplex.mem_skeletonLT_iff Y' _ (Set.range f) ∅ ht2 rCW_base n
            (f (a z))).mpr (Or.inr ⟨m, hmn, (eCell m).symm idx, ?_⟩)
        rw [hf_emb.openCell_relCWComplex Set.image_univ (Set.image_empty _) m,
          Equiv.apply_symm_apply]; exact Set.mem_image_of_mem f hx_cl
    · exact (c.isEmpty_cell_toRelCWComplex hnd).elim j
  let rCW := @TauCeti.relCWComplexTrans Y' _ ht2 (Set.univ : Set Y') (Set.range f) ∅
    rCW_rel rCW_base htrans_cond
  let eTrans := @TauCeti.relCWComplexTransCellEquiv Y' _ ht2 (Set.univ : Set Y')
    (Set.range f) ∅ rCW_rel rCW_base htrans_cond
  have hfin_rel (r : ℕ) : Finite
      (@Topology.RelCWComplex.cell Y' _ (Set.univ : Set Y') (Set.range f) rCW_rel r) := by
    by_cases hrd : r = d
    · subst hrd; exact Finite.of_equiv PUnit.{u + 1} c.cellToRelCWComplexEquiv.symm
    exact @Fintype.finite _ (@Fintype.ofIsEmpty _ (c.isEmpty_cell_toRelCWComplex hrd))
  have hfin_base (r : ℕ) : Finite (@Topology.RelCWComplex.cell Y' _ (Set.range f) ∅ rCW_base r) :=
    @Finite.of_equiv _ _ (hfinY r) (eCell r).symm
  have hfinY' (r : ℕ) : Finite (Topology.RelCWComplex.cell (Set.univ : Set Y') r) := by
    change Finite (rCW.toCWComplex.instRelCWComplex.cell r)
    rw [Topology.RelCWComplex.toCWComplex_eq]
    have := hfin_rel r; have := hfin_base r; exact Finite.of_equiv _ (eTrans r).symm
  refine ⟨ht2, hcomp, rCW.toCWComplex, hfinY', fun r ↦ ?_⟩
  rw [Topology.RelCWComplex.toCWComplex_eq]; have := hfin_rel r; have := hfin_base r
  rw [Nat.card_congr (eTrans r), Nat.card_sum, Nat.card_congr (eCell r)]; congr 1
  by_cases hrd : r = d
  · subst hrd; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      Nat.card_congr c.cellToRelCWComplexEquiv]; change Nat.card.{u} PUnit.{u + 1} = 1; simp
  · let : IsEmpty (@Topology.RelCWComplex.cell Y' _ (Set.univ : Set Y') (Set.range f) rCW_rel r) :=
      c.isEmpty_cell_toRelCWComplex hrd
    rw [Nat.card_of_isEmpty, ite_eq_right_iff.mpr fun h ↦ absurd h hrd]

/-- **Forman's Fundamental Theorem of Discrete Morse Theory**: for any finite abstract simplicial
complex `K` and acyclic discrete Morse matching `M`, `K.Realization` is homotopy equivalent to a
compact Hausdorff CW complex `Y` whose `d`-cells are counted by `K.criticalCount M d`. -/
theorem IsAcyclicMatching.exists_homotopyEquiv_cwComplex {ι : Type u} [Finite ι]
    {K : AbstractSimplicialComplex ι} {M : Set (Finset ι × Finset ι)}
    (hM : K.IsAcyclicMatching M) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : CompactSpace Y)
      (_ : Topology.CWComplex (Set.univ : Set Y)) (_ : K.Realization ≃ₕ Y),
      ∀ d : ℕ, Nat.card (Topology.RelCWComplex.cell (Set.univ : Set Y) d) =
        K.criticalCount M d := by
  open PreAbstractSimplicialComplex CategoryTheory.IsPushout in
  classical
  let K₀ := K.toPreAbstractSimplicialComplex; have hKfin : K₀.faces.Finite := Set.toFinite _
  have hMac := (K.isAcyclicMatching_def M).mp hM; let hMM := hMac.isMorseMatching
  obtain ⟨N, U, _, ⟨hrange, hinj, hmono⟩, _, _⟩ := hMac.exists_morseFiltration hKfin
  let sub := K₀.supernodeSubcomplex M
  let I (k : Fin (N + 1)) : Set (MorseSupernode ι) := {W | ∃ i : Fin N, i.val < k.val ∧ U i = W}
  let F (k : Fin (N + 1)) := sub (I k)
  let hSub {J} (hJ : K₀.IsSupernodeLowerSet M J) {x} := hMM.mem_supernodeSubcomplex_iff hJ (x := x)
  have hI (k : Fin (N + 1)) : K₀.IsSupernodeLowerSet M (I k) :=
    isSupernodeLowerSet_iff.mpr ⟨by rintro _ ⟨i, _, rfl⟩; exact hrange ▸ Set.mem_range_self i,
      fun W₀ W ⟨i, hilt, hW⟩ hlt ↦ by
        subst hW; obtain ⟨j, rfl⟩ := hrange ▸ hlt.left_mem_supernodeSet
        exact ⟨j, lt_trans (hmono j i hlt) hilt, rfl⟩⟩
  have hFle (k : Fin (N + 1)) : F k ≤ K₀ := K₀.supernodeSubcomplex_le M (I k)
  have hF0 : F 0 = ⊥ := SetLike.ext fun x ↦ by
    rw [hSub (hI 0)]; simp only [I, Fin.val_zero, Nat.not_lt_zero, false_and, exists_false]
    exact ⟨by rintro ⟨_, h, _⟩; exact h, False.elim⟩
  have hFN : F (Fin.last N) = K₀ := by
    have hI_last : I (Fin.last N) = K₀.supernodeSet M := by rw [← hrange]; ext W; simp [I]
    dsimp [F]; rw [hI_last]; exact hMM.supernodeSubcomplex_supernodeSet
  have hI_succ (m : Fin N) : I m.succ = insert (U m) (I m.castSucc) := by
    ext W; simp only [I, Fin.val_succ, Fin.val_castSucc, Set.mem_ofPred_eq, Set.mem_insert_iff]
    exact ⟨fun ⟨i, hilt, hW⟩ ↦ (lt_or_eq_of_le (Nat.le_of_lt_succ hilt)).elim
      (fun hlt ↦ Or.inr ⟨i, hlt, hW⟩) (fun heq ↦ Or.inl (hW ▸ congrArg U (Fin.ext heq))),
      fun h ↦ h.elim (fun h ↦ h ▸ ⟨m, Nat.lt_succ_self _, rfl⟩)
        fun ⟨i, hilt, hW⟩ ↦ ⟨i, Nat.lt_succ_of_lt hilt, hW⟩⟩
  have hU_not_mem (m : Fin N) : U m ∉ I m.castSucc := fun ⟨i, hilt, heq⟩ ↦
    Nat.lt_irrefl _ (hinj heq ▸ hilt)
  have hcrit_not_mem (k : ℕ) (hk : k < N) (α : Finset ι) (hUm : U ⟨k, hk⟩ = .critical α) :
      α ∉ F ⟨k, Nat.lt_succ_of_le (by omega)⟩ := fun hmem ↦ by
    obtain ⟨W, ⟨i, hilt, rfl⟩, hαi⟩ := (hSub (hI ⟨k, Nat.lt_succ_of_le (by omega)⟩)).mp hmem
    have him := hinj (hMM.eq_of_mem_supernodeSet_of_mem_faces (hrange ▸ Set.mem_range_self i)
      (hrange ▸ Set.mem_range_self (⟨k, hk⟩ : Fin N)) hαi
      (show α ∈ (U ⟨k, hk⟩).faces by rw [hUm]; rfl))
    subst him; exact Nat.lt_irrefl k hilt
  let critIdx (k r : ℕ) : Set (Fin N) := {i | i.val < k ∧ ∃ α, U i = .critical α ∧ α.card = r + 1}
  have hind : ∀ (k : ℕ) (hk : k ≤ N),
      ∃ (Yk : Type u) (_ : TopologicalSpace Yk) (_ : T2Space Yk) (_ : CompactSpace Yk)
        (_ : Topology.CWComplex (Set.univ : Set Yk))
        (_ : ↥(K.SubcomplexSet (F ⟨k, Nat.lt_succ_of_le hk⟩)) ≃ₕ Yk),
        (∀ r : ℕ, Finite (Topology.RelCWComplex.cell (Set.univ : Set Yk) r)) ∧
        ∀ r : ℕ, Nat.card (Topology.RelCWComplex.cell (Set.univ : Set Yk) r) =
          (critIdx k r).ncard := by
    intro k; induction k with
    | zero =>
        intro hk; have hempF : IsEmpty ↥(K.SubcomplexSet (F ⟨0, Nat.lt_succ_of_le hk⟩)) :=
          ⟨fun x ↦ by have hx0 : x.1.1.support ∈ F 0 := x.2; rw [hF0] at hx0; exact hx0⟩
        have : DiscreteTopology ↥(K.SubcomplexSet (F ⟨0, Nat.lt_succ_of_le hk⟩)) :=
          Subsingleton.discreteTopology
        refine ⟨PEmpty.{u + 1}, inferInstance, inferInstance, inferInstance, emptyCWComplex,
          (⟨Equiv.equivOfIsEmpty _ _, continuous_of_discreteTopology,
            continuous_of_discreteTopology⟩ :
            ↥(K.SubcomplexSet (F ⟨0, Nat.lt_succ_of_le hk⟩)) ≃ₜ PEmpty.{u + 1}).toHomotopyEquiv,
          fun _ ↦ @Fintype.finite _ (@Fintype.ofIsEmpty _ (inferInstance : IsEmpty PEmpty.{u + 1})),
          fun r ↦ ?_⟩
        rw [show critIdx 0 r = ∅ by ext i; simp [critIdx], Set.ncard_empty]
        change Nat.card.{u} PEmpty.{u + 1} = 0; simp
    | succ k ih =>
        intro hk1; obtain ⟨Yk, tYk, ht2k, hcompk, cwk, ek, hfink, hcellk⟩ := ih (by omega)
        let m : Fin N := ⟨k, hk1⟩; have hI'_eq := hI_succ m; have hI'_low := hI'_eq ▸ hI m.succ
        cases hUm : U m with
        | matched s t =>
            have hp : (s, t) ∈ unpairEmpty M := by
              have hS : U m ∈ K₀.supernodeSet M := hrange ▸ Set.mem_range_self m
              rwa [hUm, mem_supernodeSet_matched_iff] at hS
            have hI'_st : K₀.IsSupernodeLowerSet M (insert (.matched s t) (I m.castSucc)) :=
              hUm ▸ hI'_low
            have hpair_not : ∀ ω ∈ ({s, t} : Finset (Finset ι)), ω ∉ F m.castSucc := fun ω hω ↦ by
              rw [hSub (hI m.castSucc)]; rintro ⟨W, ⟨i, _, rfl⟩, hωW⟩
              exact (hUm ▸ hU_not_mem m) ((hMM.eq_of_mem_supernodeSet_of_mem_faces
                (hrange ▸ Set.mem_range_self i) (mem_supernodeSet_matched_iff.mpr hp) hωW
                (by simpa [MorseSupernode.mem_faces_matched] using hω)) ▸ ⟨i, ‹_›, rfl⟩)
            have hσ_not := hpair_not s (by simp); have hτ_not := hpair_not t (by simp)
            have hp_mem := mem_unpairEmpty_iff.mp hp
            have hfree : IsFreePair (F m.succ) s t :=
              ⟨by change s ∈ sub (I m.succ); rw [hI'_eq, hUm, hSub hI'_st]
                  exact ⟨.matched s t, Set.mem_insert _ _, Or.inl rfl⟩,
                by change t ∈ sub (I m.succ); rw [hI'_eq, hUm, hSub hI'_st]
                   exact ⟨.matched s t, Set.mem_insert _ _, Or.inr rfl⟩,
                hMM.fst_ssubset_snd hp_mem.1,
                fun ω hω hsω ↦ by
                  by_contra hne; push Not at hne; change ω ∈ sub (I m.succ) at hω
                  rw [hI'_eq, hUm, hSub hI'_st] at hω; obtain ⟨W, hWI', hωW⟩ := hω
                  rcases Set.mem_insert_iff.mp hWI' with rfl | hWI
                  · exact (MorseSupernode.mem_faces_matched.mp hωW).elim hne.1 hne.2
                  · exact hσ_not (((F m.castSucc).isRelLowerSet_faces
                      ((hSub (hI m.castSucc)).mpr ⟨W, hWI, hωW⟩)).2 hsω
                      (Finset.nonempty_iff_ne_empty.mpr hp_mem.2))⟩
            have hcoll : (F m.succ).ElementaryCollapsesTo (F m.castSucc) :=
              ElementaryCollapsesTo.of_isFreePair hfree (SetLike.ext fun ω ↦ by
                change ω ∈ sub (I m.castSucc) ↔ ω ∈ deletion (F m.succ) s
                rw [mem_deletion, mem_deletion_of_isFreePair _ hfree]
                change ω ∈ sub (I m.castSucc) ↔ ω ∈ sub (I m.succ) ∧ ω ≠ s ∧ ω ≠ t
                rw [hI'_eq, hUm, hSub hI'_st, hSub (hI m.castSucc)]
                refine ⟨fun h ↦ ⟨⟨h.choose, Set.mem_insert_of_mem _ h.choose_spec.1,
                  h.choose_spec.2⟩, fun hωs ↦ hσ_not ((hSub (hI m.castSucc)).mpr (hωs ▸ h)),
                  fun hωt ↦ hτ_not ((hSub (hI m.castSucc)).mpr (hωt ▸ h))⟩, ?_⟩
                rintro ⟨⟨W, hWI', hωW⟩, hωs, hωt⟩; rcases Set.mem_insert_iff.mp hWI' with rfl | hWI
                · exact (MorseSupernode.mem_faces_matched.mp hωW).elim
                    (fun h ↦ absurd h hωs) (fun h ↦ absurd h hωt)
                · exact ⟨W, hWI, hωW⟩)
            obtain ⟨ec⟩ := elementaryCollapsesTo_homotopyEquiv hcoll (hFle m.succ)
            refine ⟨Yk, tYk, ht2k, hcompk, cwk,
              ec.symm.trans ((rfl : m.castSucc = ⟨k, Nat.lt_succ_of_le (by omega)⟩) ▸ ek),
              hfink, fun r ↦ ?_⟩
            rw [hcellk r]; congr 1; ext i; simp only [critIdx, Set.mem_ofPred_eq]
            refine ⟨fun ⟨hilt, h⟩ ↦ ⟨Nat.lt_succ_of_lt hilt, h⟩, fun ⟨hilt, α, hUi, hc⟩ ↦ ?_⟩
            rcases lt_or_eq_of_le (Nat.le_of_lt_succ hilt) with hilt' | heq
            · exact ⟨hilt', α, hUi, hc⟩
            · have him : i = m := Fin.ext heq; rw [him, hUm] at hUi; cases hUi
        | critical α =>
            have hcrit : K₀.IsCritical M α := by
              have hS : U m ∈ K₀.supernodeSet M := hrange ▸ Set.mem_range_self m
              rwa [hUm, mem_supernodeSet_critical_iff] at hS
            have hαK := (isCritical_iff.mp hcrit).1
            have hI'_α : K₀.IsSupernodeLowerSet M (insert (.critical α) (I m.castSucc)) :=
              hUm ▸ hI'_low
            have hbd : ∀ ρ : Finset ι, ρ.Nonempty → ρ ⊂ α → ρ ∈ F m.castSucc := fun ρ hρne hρα ↦ by
              obtain ⟨W, hWS, hρW⟩ := hMM.exists_mem_supernodeSet_of_mem
                ((K₀.isRelLowerSet_faces hαK).2 hρα.subset hρne)
              have hW_ne : W ≠ .critical α := by
                rintro rfl; rw [MorseSupernode.mem_faces_critical] at hρW; exact hρα.ne hρW
              rcases Set.mem_insert_iff.mp ((isSupernodeLowerSet_iff.mp hI'_α).2
                (Set.mem_insert _ _) ((supernodeLt_def _ _ _ _).mpr (Relation.TransGen.single
                  (supernodeLtOne_iff.mpr ⟨hWS, mem_supernodeSet_critical_iff.mpr hcrit,
                    hW_ne, ρ, hρW, α, rfl, hρα⟩)))) with heq | hWI
              exacts [absurd heq hW_ne, (hSub (hI m.castSucc)).mpr ⟨W, hWI, hρW⟩]
            have hF_eq : F m.succ = F m.castSucc ⊔ simplex α := SetLike.ext fun ω ↦ by
              change ω ∈ sub (I m.succ) ↔ ω ∈ F m.castSucc ⊔ simplex α
              rw [hI'_eq, hUm, hSub hI'_α, mem_sup, hSub (hI m.castSucc), mem_simplex]
              refine ⟨?_, ?_⟩
              · rintro ⟨W, hWI', hωW⟩; rcases Set.mem_insert_iff.mp hWI' with rfl | hWI
                · rw [MorseSupernode.mem_faces_critical] at hωW; subst hωW
                  exact Or.inr ⟨(K₀.isRelLowerSet_faces hαK).1, Finset.Subset.rfl⟩
                · exact Or.inl ⟨W, hWI, hωW⟩
              · rintro (⟨W, hWI, hωW⟩ | ⟨hωne, hωα⟩)
                · exact ⟨W, Set.mem_insert_of_mem _ hWI, hωW⟩
                · rcases eq_or_ne ω α with rfl | hne
                  · exact ⟨.critical ω, Set.mem_insert _ _, rfl⟩
                  · obtain ⟨W, hWI, hωW⟩ := (hSub (hI m.castSucc)).mp
                      (hbd ω hωne (Finset.ssubset_iff_subset_ne.mpr ⟨hωα, hne⟩))
                    exact ⟨W, Set.mem_insert_of_mem _ hWI, hωW⟩
            let d := α.card - 1; have hα_card : α.card = d + 1 :=
              (Nat.sub_add_cancel (K.isRelLowerSet_faces hαK).1.card_pos).symm
            have hbd_le : simplexBoundary α ≤ F m.castSucc :=
              fun ρ hρ ↦ hbd ρ (mem_simplexBoundary.mp hρ).1 (mem_simplexBoundary.mp hρ).2
            let hpo := isPushout_attachSimplex
              (hFle m.castSucc) hαK hα_card (hcrit_not_mem k hk1 α hUm) hbd_le
            let ek' : ↥(K.SubcomplexSet (F m.castSucc)) ≃ₕ Yk :=
              (rfl : m.castSucc = ⟨k, Nat.lt_succ_of_le (by omega)⟩) ▸ ek
            let a₁ : TopCat.diskBoundary.{u} d ⟶ TopCat.of.{u} Yk :=
              attachBoundaryMap hαK hα_card hbd_le ≫ TopCat.ofHom ek'.toFun
            let hpo₁ := IsPushout.of_hasPushout (TopCat.diskBoundaryInclusion.{u} d) a₁
            let F₁ := desc hpo (pushout.inl _ _) (TopCat.ofHom ek'.toFun ≫ pushout.inr _ _)
              (by simpa [a₁, Category.assoc] using hpo₁.w)
            obtain ⟨G, _, hF₁G1, hF₁G2⟩ := exists_homotopic_id_of_homotopic_id hpo hpo₁
              (TopCat.isClosedEmbedding_diskBoundaryInclusion.{u} d).isEmbedding
              (hasHomotopyExtensionProperty_diskBoundary d) (f := TopCat.ofHom ek'.toFun)
              (g := TopCat.ofHom ek'.invFun) rfl ek'.left_inv ek'.right_inv (F := F₁)
              (inl_desc hpo _ _ _) (inr_desc hpo _ _ _)
            obtain ⟨a₂, ⟨K₁₂⟩, ha₂_skel⟩ :=
              ContinuousMap.exists_homotopic_mapsTo_skeletonLT_diskBoundary a₁.hom
            let φ : PUnit.{u + 1} → (TopCat.diskBoundary.{u} d ⟶ TopCat.of.{u} Yk) :=
              fun _ ↦ TopCat.ofHom a₂
            let punitIso (Z : TopCat.{u}) : (∐ fun _ : PUnit.{u + 1} ↦ Z) ≅ Z :=
              ⟨Sigma.desc (fun _ ↦ 𝟙 Z), Sigma.ι (fun _ ↦ Z) PUnit.unit,
                by apply Sigma.hom_ext; intro ⟨⟩; simp, by simp⟩
            let uDisk := punitIso (TopCat.disk.{u} d)
            let uBd := punitIso (TopCat.diskBoundary.{u} d)
            let sBd := Limits.Sigma.map fun _ : PUnit.{u + 1} ↦ TopCat.diskBoundaryInclusion.{u} d
            let hpo₂ : IsPushout (TopCat.diskBoundaryInclusion.{u} d) (TopCat.ofHom a₂)
                (uDisk.inv ≫ pushout.inr (Sigma.desc φ) sBd) (pushout.inl (Sigma.desc φ) sBd) :=
              (IsPushout.of_hasPushout (Sigma.desc φ) sBd).flip.of_iso uBd uDisk (Iso.refl _)
                (Iso.refl _) (by apply Sigma.hom_ext; intro ⟨⟩; simp [sBd, uDisk, uBd, punitIso])
                (by apply Sigma.hom_ext; intro ⟨⟩
                    simp only [Iso.refl_hom, ← Category.assoc]
                    exact (Sigma.ι_comp_desc φ PUnit.unit).trans (congrArg (· ≫ TopCat.ofHom a₂)
                      (Sigma.ι_comp_desc (fun _ : PUnit.{u + 1} ↦ 𝟙 (TopCat.diskBoundary.{u} d))
                        PUnit.unit)).symm)
                (by simp) (by simp)
            obtain ⟨φ₂, ψ₂, _, _, hφψ, hψφ⟩ := exists_homotopicRel_id_of_homotopy hpo₁ hpo₂
              (TopCat.isClosedEmbedding_diskBoundaryInclusion.{u} d).isEmbedding
              (hasHomotopyExtensionProperty_diskBoundary d) K₁₂
            obtain ⟨ht2k1, hcompk1, cwk1, hfink1, hcellk1⟩ :=
              cellAttachment_single_cwComplex hfink a₂ ha₂_skel
            refine ⟨TauCeti.cellAttachment.{u} φ, inferInstance, ht2k1, hcompk1, cwk1,
              (Homeomorph.setCongr (by change K.SubcomplexSet (F m.succ) = _; rw [hF_eq])
                ).toHomotopyEquiv.trans ((⟨F₁.hom, G.hom, hF₁G1, hF₁G2⟩ :
                  _ ≃ₕ ↥(pushout (TopCat.diskBoundaryInclusion.{u} d) a₁)).trans
                  ⟨φ₂.hom, ψ₂.hom, hφψ.homotopic, hψφ.homotopic⟩), hfink1, fun r ↦ ?_⟩
            rw [hcellk1 r, hcellk r]
            by_cases hrd : r = d
            · rw [hrd, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
              have heq_set : critIdx (k + 1) d = insert m (critIdx k d) := by
                ext i; simp only [critIdx, Set.mem_ofPred_eq, Set.mem_insert_iff]
                refine ⟨fun ⟨hilt, β, hUi, hc⟩ ↦ (lt_or_eq_of_le (Nat.le_of_lt_succ hilt)).symm.imp
                  Fin.ext (fun h ↦ ⟨h, β, hUi, hc⟩), ?_⟩
                rintro (rfl | ⟨hilt, β, hUi, hc⟩)
                · exact ⟨Nat.lt_succ_self k, α, hUm, by omega⟩
                · exact ⟨Nat.lt_succ_of_lt hilt, β, hUi, hc⟩
              rw [heq_set, Set.ncard_insert_of_notMem
                (fun (hm : m ∈ critIdx k d) ↦ Nat.lt_irrefl k hm.1)
                ((Set.toFinite _).subset fun _ _ ↦ Set.mem_univ _), add_comm]
            · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrd), add_zero]; congr 1
              ext i; simp only [critIdx, Set.mem_ofPred_eq]
              refine ⟨fun ⟨hilt, h⟩ ↦ ⟨Nat.lt_succ_of_lt hilt, h⟩, fun ⟨hilt, β, hUi, hc⟩ ↦ ?_⟩
              rcases lt_or_eq_of_le (Nat.le_of_lt_succ hilt) with hilt' | heq
              · exact ⟨hilt', β, hUi, hc⟩
              · have him : i = m := Fin.ext heq; subst him; rw [hUm] at hUi; cases hUi; omega
  obtain ⟨Y, tY, ht2, hcomp, cw, eN, _, hcellN⟩ := hind N (le_refl N)
  refine ⟨Y, tY, ht2, hcomp, cw, ((realizationSubcomplexTopHomeomorph K).symm.trans
      (Homeomorph.setCongr (by rw [show F ⟨N, Nat.lt_succ_of_le (le_refl N)⟩ = K₀ from hFN]))
    ).toHomotopyEquiv.trans eN, fun r ↦ ?_⟩
  rw [hcellN r, K.criticalCount_def, PreAbstractSimplicialComplex.criticalCount_def]
  refine Set.ncard_congr (fun i _ ↦ (U i).maxFace)
    (fun i ⟨_, α, hUi, hc⟩ ↦ by
      have hiS := hrange ▸ Set.mem_range_self i; rw [hUi, mem_supernodeSet_critical_iff] at hiS
      rw [hUi]; exact ⟨hiS, hc⟩)
    (fun i j ⟨_, α, hUi, _⟩ ⟨_, β, hUj, _⟩ heq ↦ by
      rw [hUi, hUj] at heq
      exact hinj (by rw [hUi, hUj]; exact congrArg MorseSupernode.critical heq))
    (fun α ⟨hcrit, hc⟩ ↦ by
      obtain ⟨i, hUi⟩ := hrange ▸ mem_supernodeSet_critical_iff.mpr hcrit
      exact ⟨i, ⟨i.isLt, α, hUi, hc⟩, by rw [hUi]; rfl⟩)
private def precomplexPreimage {α β : Type*} (f : α ↪ β) (P : PreAbstractSimplicialComplex β) :
    PreAbstractSimplicialComplex α :=
  ⟨{σ | σ.map f ∈ P}, fun _ hσ ↦ ⟨Finset.map_nonempty.mp (P.isRelLowerSet_faces hσ).1,
    fun _ hτσ hτ ↦ (P.isRelLowerSet_faces hσ).2 (Finset.map_subset_map.mpr hτσ) hτ.map⟩⟩
private def precomplexAsAbstractComplex {ι : Type*} (Q : PreAbstractSimplicialComplex ι) :
    AbstractSimplicialComplex {v : ι // ({v} : Finset ι) ∈ Q} :=
  ⟨precomplexPreimage (Function.Embedding.subtype _) Q,
    fun v ↦ by change ({v} : Finset _).map _ ∈ Q; simpa using v.2⟩
private lemma precomplexAsAbstractComplex_map {ι : Type*} [DecidableEq ι]
    (Q : PreAbstractSimplicialComplex ι) :
    (precomplexAsAbstractComplex Q).toPreAbstractSimplicialComplex.map
      (Function.Embedding.subtype _) = Q := by
  let f : {v : ι // ({v} : Finset ι) ∈ Q} ↪ ι := Function.Embedding.subtype _
  refine PreAbstractSimplicialComplex.ext (Set.ext fun s ↦ ?_)
  change (∃ t : Finset {v : ι // ({v} : Finset ι) ∈ Q}, t.map f ∈ Q ∧ t.image f = s) ↔ s ∈ Q
  refine ⟨fun ⟨_, hτ, heq⟩ ↦ by rw [Finset.map_eq_image] at hτ; exact heq ▸ hτ, fun hs ↦ ?_⟩
  let g : {x // x ∈ s} ↪ {v : ι // ({v} : Finset ι) ∈ Q} :=
    ⟨fun x ↦ ⟨x.1, Q.singleton_mem_of_mem hs x.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have heq : (s.attach.map g).image f = s := by
    ext x; simp only [Finset.mem_image, Finset.mem_map, Finset.mem_attach, true_and, f, g]
    exact ⟨by rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact a.2, fun hx ↦ ⟨_, ⟨⟨x, hx⟩, rfl⟩, rfl⟩⟩
  refine ⟨s.attach.map g, ?_, heq⟩; rw [Finset.map_eq_image, heq]; exact hs
private def precomplexRestrictMatching {ι : Type*} (Q : PreAbstractSimplicialComplex ι)
    (M : Set (Finset ι × Finset ι)) :
    Set (Finset {v : ι // ({v} : Finset ι) ∈ Q} × Finset {v : ι // ({v} : Finset ι) ∈ Q}) :=
  {p | (p.1.map (Function.Embedding.subtype _), p.2.map (Function.Embedding.subtype _)) ∈
    Q.restrictMatching M}
private lemma precomplexAsAbstractComplex_isCritical_iff {ι : Type*}
    {K₀ Q : PreAbstractSimplicialComplex ι} {M : Set (Finset ι × Finset ι)}
    (hMac : K₀.IsAcyclicMatching M) (τ : Finset {v : ι // ({v} : Finset ι) ∈ Q}) :
    (precomplexAsAbstractComplex Q).IsCritical (precomplexRestrictMatching Q M) τ ↔
      Q.IsCritical (Q.restrictMatching M) (τ.map (Function.Embedding.subtype _)) := by
  classical
  let f : {v : ι // ({v} : Finset ι) ∈ Q} ↪ ι := Function.Embedding.subtype _
  have hlift : ∀ α ∈ Q, ∃ σ : Finset {v : ι // ({v} : Finset ι) ∈ Q}, σ.map f = α := fun α hα ↦ by
    obtain ⟨σ, _, hσ⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp
      ((precomplexAsAbstractComplex_map Q).symm ▸ hα)
    exact ⟨σ, by rw [Finset.map_eq_image]; exact hσ⟩
  rw [(precomplexAsAbstractComplex Q).isCritical_def, PreAbstractSimplicialComplex.isCritical_iff,
    PreAbstractSimplicialComplex.isCritical_iff]
  have hresM := (hMac.restrictMatching Q).isMorseMatching
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.imp id fun h3 q hq ↦ ?_⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, h2.imp id fun h3 p hp ↦ ?_⟩⟩
  · obtain ⟨σ₂, hσ₂⟩ := hlift q.2 (hresM.snd_mem hq)
    rcases hresM.fst_eq_empty_or_mem hq with hq1 | hq1
    · have hp := h3 (∅, σ₂) (show ((∅ : Finset _).map f, σ₂.map f) ∈ Q.restrictMatching M by
        have hq' : (q.1, q.2) ∈ Q.restrictMatching M := hq
        rwa [hq1, ← hσ₂, ← Finset.map_empty (f := f)] at hq')
      exact ⟨by simpa [hq1] using hp.1.symm, fun h ↦ hp.2 (Finset.map_injective f (hσ₂.trans h))⟩
    · obtain ⟨σ₁, hσ₁⟩ := hlift q.1 hq1
      have hp := h3 (σ₁, σ₂) (show (σ₁.map f, σ₂.map f) ∈ Q.restrictMatching M by
        have hq' : (q.1, q.2) ∈ Q.restrictMatching M := hq; rwa [hσ₁, hσ₂])
      exact ⟨fun h ↦ hp.1 (Finset.map_injective f (hσ₁.trans h)),
        fun h ↦ hp.2 (Finset.map_injective f (hσ₂.trans h))⟩
  · have h := h3 (p.1.map f, p.2.map f) hp
    exact ⟨fun h1' ↦ h.1 (congrArg (Finset.map f) h1'), fun h2' ↦ h.2 (congrArg (Finset.map f) h2')⟩
private lemma precomplexAsAbstractComplex_isCritical_restrict_compl_iff {ι : Type*}
    {K₀ : PreAbstractSimplicialComplex ι} {M : Set (Finset ι × Finset ι)}
    (hMac : K₀.IsAcyclicMatching M) {S : Set ι} (hS_max : ∀ w ∈ S, K₀.IsMaximalFace {w})
    (τ : Finset {v : ι // ({v} : Finset ι) ∈ K₀.induceOn Sᶜ}) :
    (precomplexAsAbstractComplex (K₀.induceOn Sᶜ)).toPreAbstractSimplicialComplex.IsCritical
        (precomplexRestrictMatching (K₀.induceOn Sᶜ) M) τ ↔
      τ.map (Function.Embedding.subtype _) ∈ K₀.induceOn Sᶜ ∧
        K₀.IsCritical M (τ.map (Function.Embedding.subtype _)) :=
  ((precomplexAsAbstractComplex (K₀.induceOn Sᶜ)).isCritical_def _ τ).symm.trans
    ((precomplexAsAbstractComplex_isCritical_iff hMac τ).trans
      (hMac.isMorseMatching.isCritical_restrictMatching_iff (K₀.induceOn_le Sᶜ) fun p hp hne_p ↦ by
        have hb := hMac.isMorseMatching.mem_restrict_compl_of_isMaximalFace_singleton
          hS_max hp hne_p; exact ⟨fun _ ↦ hb.2, fun _ ↦ hb.1⟩))
private lemma support_mapDomain_emb {α β : Type*} (f : α ↪ β) (g : α →₀ ℝ) :
    (Finsupp.mapDomain f g).support = g.support.map f := by
  have hmap_at (a : α) : (Finsupp.mapDomain (⇑f) g) (f a) = g a := by
    rw [Finsupp.mapDomain_apply]; dsimp [Finsupp.sum]
    rw [Finset.sum_eq_single a
      (fun b _ hba ↦ Finsupp.single_eq_of_ne (fun h ↦ hba (f.injective h.symm)))
      (fun ha ↦ by rw [Finsupp.notMem_support_iff.mp ha, Finsupp.single_eq_same]),
      Finsupp.single_eq_same]
  ext x; simp only [Finsupp.mem_support_iff, Finset.mem_map]
  refine ⟨fun hx ↦ ?_, by rintro ⟨a, ha, rfl⟩; rwa [hmap_at]⟩
  by_cases hmem : x ∈ Set.range f
  · obtain ⟨a, rfl⟩ := hmem; rw [hmap_at] at hx; exact ⟨a, hx, rfl⟩
  · exact absurd (Finsupp.mapDomain_of_notMem_range g x hmem) hx
private def sumHomotopy {X Y Z W : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace W] {f₁ g₁ : C(X, Y)} {f₂ g₂ : C(Z, W)}
    (H₁ : f₁.Homotopy g₁) (H₂ : f₂.Homotopy g₂) :
    (⟨Sum.map f₁ f₂, f₁.continuous.sumMap f₂.continuous⟩ : C(X ⊕ Z, Y ⊕ W)).Homotopy
      ⟨Sum.map g₁ g₂, g₁.continuous.sumMap g₂.continuous⟩ :=
  ⟨⟨fun p ↦ Sum.elim (fun a ↦ Sum.inl (H₁ (p.1, a))) (fun c ↦ Sum.inr (H₂ (p.1, c))) p.2,
    (((continuous_inl.comp H₁.continuous).sumElim
      (continuous_inr.comp H₂.continuous)).comp Homeomorph.prodSumDistrib.continuous).congr
      fun ⟨_, x⟩ ↦ by cases x <;> rfl⟩,
    fun x ↦ by cases x <;> simp [H₁.apply_zero, H₂.apply_zero],
    fun x ↦ by cases x <;> simp [H₁.apply_one, H₂.apply_one]⟩
private def homotopyEquivSumCongr {A B C D : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace D] (e₁ : A ≃ₕ B) (e₂ : C ≃ₕ D) : (A ⊕ C) ≃ₕ (B ⊕ D) :=
  let toF : C(A ⊕ C, B ⊕ D) :=
    ⟨Sum.map e₁.toFun e₂.toFun, e₁.toFun.continuous.sumMap e₂.toFun.continuous⟩
  let invF : C(B ⊕ D, A ⊕ C) :=
    ⟨Sum.map e₁.invFun e₂.invFun, e₁.invFun.continuous.sumMap e₂.invFun.continuous⟩
  ⟨toF, invF, by
    obtain ⟨H₁⟩ := e₁.left_inv; obtain ⟨H₂⟩ := e₂.left_inv
    exact ⟨⟨(sumHomotopy H₁ H₂).toContinuousMap,
      fun x ↦ by cases x <;> simp [sumHomotopy, toF, invF, H₁.apply_zero, H₂.apply_zero],
      fun x ↦ by cases x <;> simp [sumHomotopy, H₁.apply_one, H₂.apply_one]⟩⟩, by
    obtain ⟨K₁⟩ := e₁.right_inv; obtain ⟨K₂⟩ := e₂.right_inv
    exact ⟨⟨(sumHomotopy K₁ K₂).toContinuousMap,
      fun x ↦ by cases x <;> simp [sumHomotopy, toF, invF, K₁.apply_zero, K₂.apply_zero],
      fun x ↦ by cases x <;> simp [sumHomotopy, K₁.apply_one, K₂.apply_one]⟩⟩⟩
private lemma hasHomotopyExtensionProperty_subcomplex_in_subcomplex {ι : Type*}
    {K : AbstractSimplicialComplex ι} {P Q : PreAbstractSimplicialComplex ι}
    (hQK : Q ≤ K.toPreAbstractSimplicialComplex) :
    TauCeti.HasHomotopyExtensionProperty {y : K.SubcomplexSet Q | y.1.1.support ∈ P} := by
  classical
  let Q' := precomplexAsAbstractComplex Q
  let f : {v : ι // ({v} : Finset ι) ∈ Q} ↪ ι := Function.Embedding.subtype _
  let eQ := Q'.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph
    f (precomplexAsAbstractComplex_map Q) rfl hQK
  have hval := Q'.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph_val
    f (precomplexAsAbstractComplex_map Q) rfl hQK
  have himg : eQ '' {z : Realization Q' | z.1.support ∈ precomplexPreimage f P} =
      {y : K.SubcomplexSet Q | y.1.1.support ∈ P} := by
    ext y; simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨?_, fun hy ↦ ⟨eQ.symm y, ?_, eQ.apply_symm_apply y⟩⟩
    · rintro ⟨z, hz, rfl⟩; change (eQ z).1.1.support ∈ P; rw [hval, support_mapDomain_emb]; exact hz
    · change (eQ.symm y).1.support.map f ∈ P
      rw [← support_mapDomain_emb, ← hval, congrArg (fun u ↦ u.1.1) (eQ.apply_symm_apply y)]
      exact hy
  rw [← himg]
  exact (Q'.hasHomotopyExtensionProperty_setOf_support_mem (precomplexPreimage f P)).image eQ
private def liftClosedCover {α β ι : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [Finite ι] (C : ι → Set α) (g : ∀ i, C(C i, β))
    (hg : ∀ i j (x : α) (hi : x ∈ C i) (hj : x ∈ C j), g i ⟨x, hi⟩ = g j ⟨x, hj⟩)
    (hcov : ⋃ i, C i = Set.univ) (hclosed : ∀ i, IsClosed (C i)) : C(α, β) :=
  ⟨Set.liftCover C (fun i ↦ g i) hg hcov, continuous_iff_isClosed.mpr fun s hs ↦ by
    rw [Set.preimage_liftCover]; exact isClosed_iUnion_of_finite fun i ↦
      (hclosed i).isClosedEmbedding_subtypeVal.isClosedMap _ (hs.preimage (g i).continuous)⟩

/-- **Kozlov's generalised `M`-path wedge-of-spheres criterion**: if `K` is a finite abstract
simplicial complex of dimension at most `d`, `M` is an acyclic discrete Morse matching on `K`
with `K.criticalCount M 0 = 1`, and every `M`-critical simplex `β` reachable via a generalised
`M`-path from a positive-dimensional `M`-critical simplex `α` satisfies `β = α` or `β.card = 1`,
then `K.Realization` is homotopy equivalent to `wedgeOfPositiveSpheres K M d`. -/
theorem IsAcyclicMatching.exists_homotopyEquiv_wedgeOfPositiveSpheres
    {ι : Type u} {K : AbstractSimplicialComplex ι} {M : Set (Finset ι × Finset ι)}
    {d : ℕ} (hKfin : K.faces.Finite) (hdim : K.dimension ≤ (d : WithBot ℕ∞))
    (hM : K.IsAcyclicMatching M) (h0 : K.criticalCount M 0 = 1)
    (hpath : ∀ α β : Finset ι, K.IsCritical M α → K.IsCritical M β → 2 ≤ α.card →
      PreAbstractSimplicialComplex.GenMorseReachable M α β → β = α ∨ β.card = 1) :
    Nonempty (K.Realization ≃ₕ wedgeOfPositiveSpheres K M d) := by
  open PreAbstractSimplicialComplex in
  classical
  let K₀ := K.toPreAbstractSimplicialComplex; have hMac := (K.isAcyclicMatching_def M).mp hM
  let hMM := hMac.isMorseMatching
  rw [K.criticalCount_def, PreAbstractSimplicialComplex.criticalCount_def] at h0
  obtain ⟨α₀, hα₀_eq⟩ := Set.ncard_eq_one.mp h0
  have hα₀_mem : α₀ ∈ {α : Finset ι | K₀.IsCritical M α ∧ α.card = 1} :=
    (Set.ext_iff.mp hα₀_eq α₀).mpr rfl
  obtain ⟨v₀, rfl⟩ := Finset.card_eq_one.mp hα₀_mem.2; have hv₀ : K₀.IsCritical M {v₀} := hα₀_mem.1
  have hcrit0_eq (α : Finset ι) (hα : K₀.IsCritical M α) (hc : α.card = 1) : α = {v₀} :=
    Set.mem_singleton_iff.mp (hα₀_eq ▸ ⟨hα, hc⟩)
  let I_bot : Set (MorseSupernode ι) := {U ∈ K₀.supernodeSet M | U = .critical {v₀} ∨
    ∃ α : Finset ι, K₀.IsCritical M α ∧ 2 ≤ α.card ∧ K₀.SupernodeLt M U (.critical α)}
  let I_top : Set (MorseSupernode ι) := I_bot ∪
    {MorseSupernode.critical α | (α : Finset ι) (_ : K₀.IsCritical M α ∧ 2 ≤ α.card)}
  let hSub {J} (hJ : K₀.IsSupernodeLowerSet M J) {x} := hMM.mem_supernodeSubcomplex_iff hJ (x := x)
  have hI_bot : K₀.IsSupernodeLowerSet M I_bot := by
    rw [isSupernodeLowerSet_iff]
    refine ⟨fun _ h ↦ h.1, fun W V hVI hWV ↦ ⟨hWV.left_mem_supernodeSet, ?_⟩⟩
    rcases hVI.2 with rfl | ⟨α, hα, hc, hVα⟩
    · rw [supernodeLt_def] at hWV
      have hlast : ∃ Z, K₀.SupernodeLtOne M Z (.critical {v₀}) := by
        cases hWV with | single h1 => exact ⟨W, h1⟩ | tail _ h1 => exact ⟨_, h1⟩
      obtain ⟨Z, hlast⟩ := hlast; rw [supernodeLtOne_def] at hlast
      obtain ⟨hZS, _, _, x, hxZ, y, hyV, hxy⟩ := hlast
      rw [MorseSupernode.mem_faces_critical] at hyV; subst hyV
      exact absurd (Finset.ssubset_singleton_iff.mp hxy)
        (K₀.isRelLowerSet_faces (hMM.mem_of_mem_supernodeSet hZS hxZ)).1.ne_empty
    · rw [supernodeLt_def] at hWV hVα; exact Or.inr ⟨α, hα, hc,
        (supernodeLt_def K₀ M W (.critical α)).mpr (Relation.TransGen.trans hWV hVα)⟩
  have hI_top : K₀.IsSupernodeLowerSet M I_top := by
    rw [isSupernodeLowerSet_iff]; refine ⟨fun U hU ↦ hU.elim (fun h ↦ h.1)
      (fun ⟨_, ⟨hα, _⟩, heq⟩ ↦ heq ▸ mem_supernodeSet_critical_iff.mpr hα),
      fun W V hVI hWV ↦ Or.inl ⟨hWV.left_mem_supernodeSet, ?_⟩⟩
    rcases hVI with hV | ⟨α, ⟨hα, hc⟩, rfl⟩
    exacts [((isSupernodeLowerSet_iff.mp hI_bot).2 hV hWV).2, Or.inr ⟨α, hα, hc, hWV⟩]
  have hcrit_bot (β : Finset ι) (hβ : K₀.IsCritical M β)
      (hmem : MorseSupernode.critical β ∈ I_bot) : β = {v₀} := by
    rcases hmem.2 with heq | ⟨α, hα, hc, hlt⟩
    · exact MorseSupernode.critical.inj heq
    · obtain ⟨k, s₀, t₀, hp, hlast⟩ := hMM.exists_isGenMorsePath_of_supernodeLt_critical hβ hlt
      rcases hpath α β ((K.isCritical_def M α).mpr hα) ((K.isCritical_def M β).mpr hβ) hc
          (genMorseReachable_iff.mpr (Or.inr ⟨k, s₀, t₀, hp, hlast⟩)) with rfl | hc1
      exacts [absurd hlt (hMac.irrefl_supernodeLt.irrefl _), hcrit0_eq β hβ hc1]
  let P_bot := K₀.supernodeSubcomplex M I_bot; let P_top := K₀.supernodeSubcomplex M I_top
  have hbot_col : P_bot.Collapsible :=
    (hMac.restrictMatching P_bot).collapsible_of_unique_isCritical
      (hKfin.subset (K₀.supernodeSubcomplex_le M I_bot)) ⟨{v₀},
        (hMM.isCritical_restrictMatching_supernodeSubcomplex_iff hI_bot).mpr
          ⟨(hSub hI_bot).mpr ⟨.critical {v₀},
            ⟨mem_supernodeSet_critical_iff.mpr hv₀, Or.inl rfl⟩, rfl⟩, hv₀⟩,
        fun β hβ ↦ by
          obtain ⟨hβ_bot, hβK⟩ :=
            (hMM.isCritical_restrictMatching_supernodeSubcomplex_iff hI_bot).mp hβ
          obtain ⟨U, hUI, hβU⟩ := (hSub hI_bot).mp hβ_bot
          exact hcrit_bot β hβK ((hMM.eq_of_mem_supernodeSet_of_mem_faces
            ((isSupernodeLowerSet_iff.mp hI_bot).1 hUI)
            (mem_supernodeSet_critical_iff.mpr hβK) hβU rfl) ▸ hUI)⟩
  have htop_col : CollapsesTo K₀ P_top :=
    hMac.collapsesTo_supernodeSubcomplex hKfin hI_top fun β hβ ↦ by
      rcases Nat.lt_or_eq_of_le (K₀.isRelLowerSet_faces (isCritical_iff.mp hβ).1).1.card_pos with
        h2 | h1
      · exact Or.inr ⟨β, ⟨hβ, h2⟩, rfl⟩
      · have hβ0 := hcrit0_eq β hβ h1.symm; subst hβ0
        exact Or.inl ⟨mem_supernodeSet_critical_iff.mpr hv₀, Or.inl rfl⟩
  let S_pos := {α : Finset ι | K₀.IsCritical M α ∧ 2 ≤ α.card}
  let S_dim (k : Fin d) := {α : Finset ι | K₀.IsCritical M α ∧ α.card = (k.val + 1) + 1}
  have hS_dim_fin (k : Fin d) : (S_dim k).Finite := hKfin.subset fun _ h ↦ (isCritical_iff.mp h.1).1
  have hS_dim_card (k : Fin d) : (S_dim k).ncard = K.criticalCount M (k.val + 1) := by
    rw [K.criticalCount_def, PreAbstractSimplicialComplex.criticalCount_def]
  let eCrit : PositiveSphereIndex K M d ≃ S_pos := (Equiv.sigmaCongrRight fun k : Fin d ↦
      ((hS_dim_fin k).equivFinOfCardEq (hS_dim_card k)).symm).trans
    ⟨fun ⟨_, ⟨α, hα, hc⟩⟩ ↦ ⟨α, hα, by omega⟩, fun ⟨α, hα, hc⟩ ↦
        have : α.card - 1 ≤ d := ENat.natCast_le_natCast.mp
          (WithBot.coe_le_coe.mp ((K.le_dimension (isCritical_iff.mp hα).1).trans hdim))
        ⟨⟨α.card - 2, by omega⟩, ⟨α, hα, by dsimp; omega⟩⟩,
      fun ⟨_, ⟨_, _, hc⟩⟩ ↦ by ext <;> simp [hc], fun ⟨_, _, _⟩ ↦ rfl⟩
  have hcard_idx (idx : PositiveSphereIndex K M d) : (eCrit idx).1.card = (idx.1.val + 1) + 1 :=
    (((hS_dim_fin idx.1).equivFinOfCardEq (hS_dim_card idx.1)).symm idx.2).2.2
  let X_top := K.SubcomplexSet P_top; let A_bot : Set X_top := {x | x.1.1.support ∈ P_bot}
  have hα_not_bot : ∀ α ∈ S_pos, α ∉ P_bot := fun α hα hmem ↦ by
    obtain ⟨U, hUI, hαU⟩ := (hSub hI_bot).mp hmem
    have h1 := hcrit_bot α hα.1 ((hMM.eq_of_mem_supernodeSet_of_mem_faces
      ((isSupernodeLowerSet_iff.mp hI_bot).1 hUI)
      (mem_supernodeSet_critical_iff.mpr hα.1) hαU rfl) ▸ hUI)
    have h2 := hα.2; rw [h1, Finset.card_singleton] at h2; omega
  have hα_top : ∀ α ∈ S_pos, α ∈ P_top := fun α hα ↦
    (hSub hI_top).mpr ⟨.critical α, Or.inr ⟨α, hα, rfl⟩, rfl⟩
  let C : Option (PositiveSphereIndex K M d) → Set X_top
    | none => A_bot | some idx => {x | x.1.1.support ∈ simplex (eCrit idx).1}
  have hC_closed : ∀ o, IsClosed (C o) := fun
    | none => (K.isClosed_setOf_support_mem (K₀.supernodeSubcomplex_le M I_bot)).preimage
        continuous_subtype_val
    | some idx => (K.isClosed_setOf_support_mem
        (simplex_le_of_mem (isCritical_iff.mp (eCrit idx).2.1).1)).preimage continuous_subtype_val
  have hC_cover : ⋃ o, C o = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨U, hUI, hxU⟩ := (hSub hI_top).mp x.2; rcases hUI with hUb | ⟨α, hα, rfl⟩
    · exact ⟨none, (hSub hI_bot).mpr ⟨U, hUb, hxU⟩⟩
    · rw [MorseSupernode.mem_faces_critical] at hxU; refine ⟨some (eCrit.symm ⟨α, hα⟩), ?_⟩
      change x.1.1.support ∈ simplex (eCrit (eCrit.symm ⟨α, hα⟩)).1
      rw [eCrit.apply_symm_apply, hxU]; exact mem_simplex.mpr
        ⟨(K₀.isRelLowerSet_faces (isCritical_iff.mp hα.1).1).1, Finset.Subset.rfl⟩
  let basePt := fun p : PositiveSphereIndex K M d ↦ sphereBasePt (p.1.val + 1)
  let toSph (idx : PositiveSphereIndex K M d) := simplexQuotientSphereMap
    (by omega) (hcard_idx idx) (isCritical_iff.mp (eCrit idx).2.1).1
  let fIdx (idx : PositiveSphereIndex K M d) : C(C (some idx), TauCeti.WedgeSum basePt) :=
    (WedgeSum.incl basePt idx).comp ((toSph idx).comp ⟨fun x ↦ ⟨x.1.1, x.2⟩,
      continuous_induced_rng.mpr ((continuous_subtype_val (p := fun z : Realization K ↦
        z.1.support ∈ P_top)).comp continuous_subtype_val)⟩)
  let g : ∀ o, C(C o, TauCeti.WedgeSum basePt)
    | none => ContinuousMap.const _ (WedgeSum.base basePt) | some idx => fIdx idx
  have hg_agree : ∀ o₁ o₂ (x : X_top) (h₁ : x ∈ C o₁) (h₂ : x ∈ C o₂),
      g o₁ ⟨x, h₁⟩ = g o₂ ⟨x, h₂⟩ := by
    have hbd_base (idx : PositiveSphereIndex K M d) (x : X_top) (hx : x ∈ C (some idx))
        (hsub : x.1.1.support ⊂ (eCrit idx).1) : fIdx idx ⟨x, hx⟩ = WedgeSum.base basePt := by
      dsimp only [fIdx, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      rw [WedgeSum.incl_eq_base_iff]
      exact (simplexQuotientSphereMap_eq_northPole_iff (by omega) _ _ _).mpr hsub
    have hnot_eq (x : X_top) (i j : PositiveSphereIndex K M d) (hj : x ∈ C (some j))
        (hne : (eCrit i).1 ≠ (eCrit j).1) : x.1.1.support ≠ (eCrit i).1 := fun heq ↦ by
      rcases hpath (eCrit j).1 (eCrit i).1 ((K.isCritical_def M _).mpr (eCrit j).2.1)
        ((K.isCritical_def M _).mpr (eCrit i).2.1) (eCrit j).2.2
        (genMorseReachable_iff.mpr (Or.inr ⟨0, fun _ ↦ (eCrit i).1, Fin.elim0,
          isGenMorsePath_iff.mpr ⟨Finset.ssubset_iff_subset_ne.mpr
            ⟨heq ▸ (mem_simplex.mp hj).2, hne⟩, fun z ↦ z.elim0, fun z ↦ z.elim0⟩, rfl⟩)) with
        h1 | h2
      exacts [hne h1, by have := (eCrit i).2.2; omega]
    have hss {s t : Finset ι} (hst : s ⊆ t) (hne : s ≠ t) : s ⊂ t :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hst, hne⟩
    rintro (none | idx₁) (none | idx₂) x h₁ h₂; · rfl
    · exact (hbd_base idx₂ x h₂ (hss (mem_simplex.mp h₂).2
        fun heq ↦ hα_not_bot _ (eCrit idx₂).2 (heq ▸ h₁))).symm
    · exact hbd_base idx₁ x h₁ (hss (mem_simplex.mp h₁).2
        fun heq ↦ hα_not_bot _ (eCrit idx₁).2 (heq ▸ h₂))
    · by_cases heq_idx : idx₁ = idx₂; · subst heq_idx; rfl
      · have hne_α : (eCrit idx₁).1 ≠ (eCrit idx₂).1 :=
          fun h ↦ heq_idx (eCrit.injective (Subtype.ext h))
        exact (hbd_base idx₁ x h₁ (hss (mem_simplex.mp h₁).2 (hnot_eq x idx₁ idx₂ h₂ hne_α))).trans
          (hbd_base idx₂ x h₂ (hss (mem_simplex.mp h₂).2 (hnot_eq x idx₂ idx₁ h₁ hne_α.symm))).symm
  let q := liftClosedCover C g hg_agree hC_cover hC_closed
  have lcc {o} (x : C o) : q x.1 = g o x :=
    Set.liftCover_coe (S := C) (f := fun i ↦ g i) (hf := hg_agree) (hS := hC_cover) x
  have hq_quot : Topology.IsQuotientMap q := by
    have : ∀ idx : PositiveSphereIndex K M d, T2Space (TopCat.sphere.{0} (idx.1.val + 1)) :=
      fun idx ↦ inferInstanceAs (T2Space (ULift.{0}
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (idx.1.val + 1 + 1))) 1)))
    refine Topology.isQuotientMap_iff_isClosed.mpr
      ⟨fun w ↦ ?_, fun S ↦ ⟨fun hS ↦ hS.preimage q.continuous, fun hS ↦ ?_⟩⟩
    · induction w using WedgeSum.ind with
      | base =>
          have hx₀_bot : (vertex K v₀).1.support ∈ P_bot := (support_vertex K v₀) ▸
            (hSub hI_bot).mpr ⟨.critical {v₀},
              ⟨mem_supernodeSet_critical_iff.mpr hv₀, Or.inl rfl⟩, rfl⟩
          exact ⟨⟨vertex K v₀, supernodeSubcomplex_mono Set.subset_union_left hx₀_bot⟩,
            (lcc (o := none) ⟨_, hx₀_bot⟩).trans (by simp [g])⟩
      | incl idx s =>
          let α := (eCrit idx).1; have hα := (eCrit idx).2
          obtain ⟨y, hy⟩ := simplexQuotientSphereMap_surjective
            (by omega) (hcard_idx idx) (isCritical_iff.mp hα.1).1 s
          exact ⟨⟨y.1, P_top.isRelLowerSet_faces.mem_of_le (hα_top α hα)
            (mem_simplex.mp y.2).2 (mem_simplex.mp y.2).1⟩,
            (lcc (o := some idx) ⟨_, y.2⟩).trans (congrArg (WedgeSum.incl basePt idx) hy)⟩
    · rw [WedgeSum.isClosed_iff (x := basePt)]; intro idx
      let α := (eCrit idx).1; have hα := (eCrit idx).2
      have hαK : α ∈ K := (isCritical_iff.mp hα.1).1
      let : CompactSpace ↥(K.SubcomplexSet (simplex α)) :=
        (simplexHomeomorphDisk (hcard_idx idx) hαK).symm.compactSpace
      rw [← Set.image_preimage_eq (WedgeSum.incl basePt idx ⁻¹' S)
        (simplexQuotientSphereMap_surjective (by omega) (hcard_idx idx) hαK)]
      refine (toSph idx).continuous.isClosedMap _ ?_
      let ι_α : K.SubcomplexSet (simplex α) → X_top := fun y ↦
        ⟨y.1, P_top.isRelLowerSet_faces.mem_of_le (hα_top α hα)
          (mem_simplex.mp y.2).2 (mem_simplex.mp y.2).1⟩
      have hpre : (toSph idx) ⁻¹' (WedgeSum.incl basePt idx ⁻¹' S) = ι_α ⁻¹' (q ⁻¹' S) := by
        ext y; simp only [Set.mem_preimage]; have hqy := lcc (o := some idx) ⟨ι_α y, y.2⟩
        dsimp only [g, fIdx, ContinuousMap.comp_apply, ContinuousMap.coe_mk] at hqy; rw [hqy]
      rw [hpre]; exact hS.preimage (Continuous.subtype_mk continuous_subtype_val _)
  have hq_fib : ∀ x y : X_top, q x = q y ↔ x = y ∨ x ∈ A_bot ∧ y ∈ A_bot := by
    have hnot_bot_ex (x : X_top) (hx : x ∉ A_bot) :
        ∃ idx : PositiveSphereIndex K M d, x.1.1.support = (eCrit idx).1 := by
      obtain ⟨U, hUI, hxU⟩ := (hSub hI_top).mp x.2; rcases hUI with hUb | ⟨α, hα, rfl⟩
      · exact absurd ((hSub hI_bot).mpr ⟨U, hUb, hxU⟩) hx
      · rw [MorseSupernode.mem_faces_critical] at hxU; exact ⟨eCrit.symm ⟨α, hα⟩, by simp [hxU]⟩
    have hmem_some {idx : PositiveSphereIndex K M d} {x : X_top}
        (hsupp : x.1.1.support = (eCrit idx).1) : x ∈ C (some idx) :=
      mem_simplex.mpr ⟨(K.isRelLowerSet_faces (K.support_mem x.1)).1, hsupp.subset⟩
    have hbot_ne (u v : X_top) (hu : u ∈ A_bot) (hv : v ∉ A_bot) : q u ≠ q v := fun heq ↦ by
      obtain ⟨idx, hsupp⟩ := hnot_bot_ex v hv
      rw [lcc (o := none) ⟨u, hu⟩, lcc (o := some idx) ⟨v, hmem_some hsupp⟩] at heq
      exact lt_irrefl _ (hsupp ▸ (simplexQuotientSphereMap_eq_northPole_iff (by omega) _ _ _).mp
        ((WedgeSum.incl_eq_base_iff).mp heq.symm))
    intro x y; refine ⟨fun hxy ↦ ?_, fun h ↦ h.elim (· ▸ rfl)
      (fun ⟨hx, hy⟩ ↦ (lcc (o := none) ⟨x, hx⟩).trans (lcc (o := none) ⟨y, hy⟩).symm)⟩
    by_cases hx : x ∈ A_bot <;> by_cases hy : y ∈ A_bot; · exact Or.inr ⟨hx, hy⟩
    · exact absurd hxy (hbot_ne x y hx hy)
    · exact absurd hxy.symm (hbot_ne y x hy hx)
    · obtain ⟨idx₁, hsupp₁⟩ := hnot_bot_ex x hx; obtain ⟨idx₂, hsupp₂⟩ := hnot_bot_ex y hy
      rw [lcc (o := some idx₁) ⟨x, hmem_some hsupp₁⟩,
        lcc (o := some idx₂) ⟨y, hmem_some hsupp₂⟩] at hxy
      rcases WedgeSum.incl_eq_incl_iff.mp hxy with ⟨hb, _⟩ | hsig
      · exact absurd ((simplexQuotientSphereMap_eq_northPole_iff (by omega) _ _ _).mp hb)
          (fun hss ↦ lt_irrefl _ (hsupp₁ ▸ hss))
      · obtain ⟨rfl, hheq⟩ := Sigma.mk.inj hsig
        rcases (simplexQuotientSphereMap_eq_iff (by omega) _ _ _ _).mp (eq_of_heq hheq) with
          heq | ⟨hss, _⟩
        · exact Or.inl (Subtype.ext (congrArg
            (fun z : K.SubcomplexSet (simplex (eCrit idx₁).1) ↦ z.1) heq))
        · exact absurd hss (fun hss' ↦ lt_irrefl _ (hsupp₁ ▸ hss'))
  have hA_contract : ContractibleSpace A_bot := by
    obtain ⟨v_bot, hv_bot⟩ := collapsible_iff.mp hbot_col
    exact (subcomplexRestrictionHomeomorph (supernodeSubcomplex_mono Set.subset_union_left)
      ).contractibleSpace_iff.mpr
      (collapsesTo_point_contractibleSpace hv_bot (K₀.supernodeSubcomplex_le M I_bot))
  have hA_hep : TauCeti.HasHomotopyExtensionProperty A_bot :=
    hasHomotopyExtensionProperty_subcomplex_in_subcomplex
      (Q := P_top) (K₀.supernodeSubcomplex_le M I_top)
  obtain ⟨e_col⟩ := collapsesTo_homotopyEquiv htop_col le_rfl
  exact ⟨(realizationSubcomplexTopHomeomorph K).symm.toHomotopyEquiv.trans
    (e_col.symm.trans (hA_hep.collapseHomotopyEquiv hq_quot hq_fib))⟩

/-- **Forman's single-dimension sphere-wedge corollary**: if `K` is a finite abstract simplicial
complex of dimension at most `d` (`1 ≤ d`) with an acyclic discrete Morse matching `M` having
`K.criticalCount M 0 = 1`, `K.criticalCount M d = t`, and `K.criticalCount M i = 0` for all
`i ≠ 0, d`, then `K.Realization` is homotopy equivalent to a `t`-fold wedge sum of `d`-spheres. -/
theorem IsAcyclicMatching.exists_homotopyEquiv_wedge_sphere_of_single_dim
    {ι : Type u} {K : AbstractSimplicialComplex ι} {M : Set (Finset ι × Finset ι)}
    {d t : ℕ} (hKfin : K.faces.Finite) (hdim : K.dimension ≤ (d : WithBot ℕ∞))
    (hM : K.IsAcyclicMatching M) (hd : 1 ≤ d) (h0 : K.criticalCount M 0 = 1)
    (hdt : K.criticalCount M d = t)
    (hother : ∀ i : ℕ, i ≠ 0 → i ≠ d → K.criticalCount M i = 0) :
    Nonempty (K.Realization ≃ₕ TauCeti.WedgeSum (fun _ : Fin t ↦ sphereBasePt d)) := by
  open PreAbstractSimplicialComplex in
  have hMac := (K.isAcyclicMatching_def M).mp hM
  obtain ⟨e⟩ := hM.exists_homotopyEquiv_wedgeOfPositiveSpheres hKfin hdim h0
    fun α β hα hβ _ hreach ↦ by
      by_cases hba : β = α; · exact Or.inl hba
      right; rw [genMorseReachable_iff] at hreach
      rcases hreach with rfl | ⟨k, s₀, t₀, hp, hlast⟩; · exact absurd rfl hba
      rw [isGenMorsePath_iff] at hp
      have hlt_all : ∀ j : Fin (k + 1), (s₀ j).card < α.card := fun j ↦
        j.induction (Finset.card_lt_card hp.1) fun i ih ↦ by
          have h1 := Finset.card_lt_card (hp.2.2 i).1
          have h2 := hMac.isMorseMatching.card_snd_eq (hp.2.1 i); dsimp only at h2; omega
      have hcard_lt : β.card < α.card := hlast ▸ hlt_all (Fin.last k)
      have hβ_pos : 1 ≤ β.card :=
        (K.isRelLowerSet_faces (isCritical_iff.mp ((K.isCritical_def M β).mp hβ)).1).1.card_pos
      have hdim_β : β.card - 1 = 0 ∨ β.card - 1 = d := by
        by_contra hnot; push Not at hnot; have hzero := hother (β.card - 1) hnot.1 hnot.2
        rw [K.criticalCount_def, PreAbstractSimplicialComplex.criticalCount_def,
          Set.ncard_eq_zero (hKfin.subset fun _ h ↦
            (isCritical_iff.mp (Set.mem_ofPred_eq.mp h).1).1)] at hzero
        have hmem : β ∈ {γ : Finset ι | K.toPreAbstractSimplicialComplex.IsCritical M γ ∧
            γ.card = (β.card - 1) + 1} := ⟨(K.isCritical_def M β).mp hβ, by omega⟩
        rw [hzero] at hmem; exact hmem
      have hα_le : α.card - 1 ≤ d := ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp
        ((K.le_dimension (isCritical_iff.mp ((K.isCritical_def M α).mp hα)).1).trans hdim))
      omega
  exact ⟨e.trans (wedgeOfPositiveSpheresHomeomorphSingleDim K M hd hdt hother).toHomotopyEquiv⟩

/-- **Maximal-critical wedge-of-spheres recognition theorem**: if `K` is a finite nonempty
abstract simplicial complex of dimension at most `d` equipped with an acyclic discrete Morse
matching `M` whose `M`-critical simplices are all maximal faces of `K` except possibly at most
one critical `0`-simplex, then `K` is either collapsible or `K.Realization` is homotopy equivalent
to `wedgeOfCriticalSpheres K M d`. -/
theorem IsAcyclicMatching.collapsible_or_exists_homotopyEquiv_wedgeOfCriticalSpheres
    {ι : Type u} {K : AbstractSimplicialComplex ι} {M : Set (Finset ι × Finset ι)}
    {d : ℕ} (hKfin : K.faces.Finite) (hne : K.faces.Nonempty)
    (hdim : K.dimension ≤ (d : WithBot ℕ∞)) (hM : K.IsAcyclicMatching M)
    (hmax_uniq : ∀ α β : Finset ι, K.IsCritical M α → K.IsCritical M β →
      ¬ K.IsMaximalFace α → ¬ K.IsMaximalFace β → α = β)
    (hmax_zero : ∀ α : Finset ι, K.IsCritical M α → ¬ K.IsMaximalFace α → α.card = 1) :
    K.toPreAbstractSimplicialComplex.Collapsible ∨
      Nonempty (K.Realization ≃ₕ wedgeOfCriticalSpheres K M d) := by
  open PreAbstractSimplicialComplex in
  classical
  let K₀ := K.toPreAbstractSimplicialComplex; have hMac := (K.isAcyclicMatching_def M).mp hM
  let hMM := hMac.isMorseMatching
  have h0_pos : 1 ≤ K.criticalCount M 0 := K.criticalCount_def M 0 ▸
    hMac.one_le_criticalCount_zero hKfin fun hbot ↦
      let ⟨f₀, hf₀⟩ := hne; (hbot ▸ hf₀ : f₀ ∈ (⊥ : PreAbstractSimplicialComplex ι))
  by_cases h0_eq : K.criticalCount M 0 = 1
  · right; obtain ⟨e⟩ := hM.exists_homotopyEquiv_wedgeOfPositiveSpheres hKfin hdim h0_eq
      fun α β hα hβ _ hreach ↦ by
        by_cases hc1 : β.card = 1; · exact Or.inr hc1
        have hmaxβ := (K.isMaximalFace_def _).mp (by_contra fun hm ↦ hc1 (hmax_zero β hβ hm))
        exact Or.inl (hMM.eq_of_genMorseReachable_of_isMaximalFace
          (isCritical_iff.mp ((K.isCritical_def M α).mp hα)).1 hmaxβ hreach).symm
    exact ⟨e.trans
      (wedgeOfCriticalSpheresHomeomorphPositiveSpheres K M d (by omega)).symm.toHomotopyEquiv⟩
  · right; let S₀ : Set (Finset ι) := {α : Finset ι | K₀.IsCritical M α ∧ α.card = 1}
    have hS₀_card_eq : S₀.ncard = K.criticalCount M 0 := by
      rw [K.criticalCount_def, PreAbstractSimplicialComplex.criticalCount_def]
    have hS₀_fin : S₀.Finite := hKfin.subset fun _ h ↦ (isCritical_iff.mp h.1).1
    have hex_base : ∃ α₀ ∈ S₀, ∀ β ∈ S₀, β ≠ α₀ → K.IsMaximalFace β := by
      by_cases hex : ∃ α₀ ∈ S₀, ¬ K.IsMaximalFace α₀
      · obtain ⟨α₀, hα₀, hnm⟩ := hex; exact ⟨α₀, hα₀, fun β hβ hne_β ↦ by_contra fun hb ↦
          hne_β (hmax_uniq β α₀ ((K.isCritical_def M β).mpr hβ.1)
            ((K.isCritical_def M α₀).mpr hα₀.1) hb hnm)⟩
      · push Not at hex; obtain ⟨α₀, hα₀⟩ := (Set.ncard_pos hS₀_fin).mp (by omega)
        exact ⟨α₀, hα₀, fun β hβ _ ↦ hex β hβ⟩
    obtain ⟨α₀, hα₀, hmax_other⟩ := hex_base; obtain ⟨v₀, rfl⟩ := Finset.card_eq_one.mp hα₀.2
    let S₀' := S₀ \ {{v₀}}; have hS₀'_fin : S₀'.Finite := hS₀_fin.sdiff
    have hS₀'_card : S₀'.ncard = K.criticalCount M 0 - 1 := by
      rw [Set.ncard_sdiff_singleton_of_mem hα₀, hS₀_card_eq]
    let S : Set ι := {w : ι | ({w} : Finset ι) ∈ S₀'}
    have hS_max : ∀ w ∈ S, K₀.IsMaximalFace {w} :=
      fun w hw ↦ (K.isMaximalFace_def {w}).mp (hmax_other {w} hw.1 hw.2)
    let hMax (w : ι) (hw : w ∈ S) := PreAbstractSimplicialComplex.isMaximalFace_iff.mp (hS_max w hw)
    let eS : ↥S ≃ ↥S₀' := Equiv.ofBijective (fun w : ↥S ↦ (⟨{w.1}, w.2⟩ : ↥S₀'))
      ⟨fun _ _ h ↦ Subtype.ext (Finset.singleton_inj.mp (Subtype.mk.inj h)),
       fun α ↦ let ⟨w, hw⟩ := Finset.card_eq_one.mp α.2.1.2
         ⟨⟨w, by change {w} ∈ S₀'; rw [← hw]; exact α.2⟩, Subtype.ext hw.symm⟩⟩
    let : Finite ↥S₀' := hS₀'_fin.to_subtype; let : Finite ↥S := Finite.of_equiv ↥S₀' eS.symm
    let : TopologicalSpace ↥S := ⊥; have : DiscreteTopology ↥S := ⟨rfl⟩
    let L₀ := K₀.induceOn Sᶜ; have hLK : L₀ ≤ K₀ := K₀.induceOn_le Sᶜ
    let L := precomplexAsAbstractComplex L₀; let M_L := precomplexRestrictMatching L₀ M
    let f_L : {v : ι // ({v} : Finset ι) ∈ L₀} ↪ ι := Function.Embedding.subtype _
    have hmap_L := precomplexAsAbstractComplex_map L₀; have fL_inj := Finset.map_injective f_L
    have hM_L : L.IsAcyclicMatching M_L := by
      rw [L.isAcyclicMatching_def, isAcyclicMatching_iff, isMorseMatching_iff]
      have hres := isAcyclicMatching_iff.mp (hMac.restrictMatching L₀)
      have hres1 := isMorseMatching_iff.mp hres.1
      refine ⟨⟨fun p hp ↦ ⟨(hres1.1 _ hp).1, Finset.map_subset_map.mp (hres1.1 _ hp).2.1,
          by simpa using (hres1.1 _ hp).2.2⟩, fun p₁ hp₁ p₂ hp₂ hdisj ↦ ?_⟩, fun r α β hp heq ↦ ?_⟩
      · have hp_eq := hres1.2 _ hp₁ _ hp₂ (by rcases hdisj with h | h | h | h <;> simp [h])
        exact Prod.ext (fL_inj (congrArg Prod.fst hp_eq)) (fL_inj (congrArg Prod.snd hp_eq))
      · rw [isMorsePath_iff] at hp; refine hres.2 r (fun j ↦ (α j).map f_L)
          (fun i ↦ (β i).map f_L) (isMorsePath_iff.mpr fun i ↦
            ⟨(hp i).1, Finset.map_ssubset_map.mpr (hp i).2.1,
              fun h ↦ (hp i).2.2.1 (fL_inj h), by simpa using (hp i).2.2.2⟩)
          (congrArg (Finset.map f_L) heq)
    have hv₀_L : ({v₀} : Finset ι) ∈ L₀ := ⟨(isCritical_iff.mp hα₀.1).1, by simp [S, S₀']⟩
    have hL_crit (τ) :
        (precomplexAsAbstractComplex L₀).IsCritical (precomplexRestrictMatching L₀ M) τ ↔
          τ.map f_L ∈ L₀ ∧ K₀.IsCritical M (τ.map f_L) :=
      ((precomplexAsAbstractComplex L₀).isCritical_def (precomplexRestrictMatching L₀ M) τ).trans
        (precomplexAsAbstractComplex_isCritical_restrict_compl_iff (K₀ := K₀) hMac hS_max τ)
    have h0_L : L.criticalCount M_L 0 = 1 := by
      rw [L.criticalCount_def, PreAbstractSimplicialComplex.criticalCount_def, Set.ncard_eq_one]
      refine ⟨{⟨v₀, hv₀_L⟩}, Set.ext fun τ ↦ ?_⟩
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun ⟨hτc, hc1⟩ ↦ ?_, fun h ↦ h ▸ ⟨?_, rfl⟩⟩
      · have hτc' := (hL_crit τ).mp ((L.isCritical_def M_L τ).mpr hτc)
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (by simpa using hc1 : (τ.map f_L).card = 1)
        by_cases hwv : w = v₀; · exact fL_inj (hw.trans (by subst hwv; simp [f_L]))
        exact absurd ⟨⟨hw ▸ hτc'.2, by rw [← hw]; simpa using hc1⟩,
          by simpa [Finset.singleton_inj] using hwv⟩ (hτc'.1.2 (hw ▸ Finset.mem_singleton_self w))
      · rw [← L.isCritical_def]; dsimp only [L, M_L]
        rw [hL_crit, Finset.map_singleton]; exact ⟨hv₀_L, hα₀.1⟩
    have hcrit_pos_L (r : ℕ) : L.criticalCount M_L (r + 1) = K.criticalCount M (r + 1) := by
      rw [L.criticalCount_def, K.criticalCount_def, PreAbstractSimplicialComplex.criticalCount_def,
        PreAbstractSimplicialComplex.criticalCount_def, ← Set.ncard_image_of_injective _ fL_inj]
      congr 1; ext α; simp only [Set.mem_image, Set.mem_ofPred_eq]; refine ⟨?_, ?_⟩
      · rintro ⟨τ, ⟨h1c, hcd⟩, hτ⟩
        have h1c' := (L.isCritical_def M_L τ).mpr h1c
        exact ⟨hτ ▸ ((hL_crit τ).mp h1c').2, by rw [← hτ, Finset.card_map]; exact hcd⟩
      · rintro ⟨hc, hcd⟩
        have hαL : α ∈ L₀ := ⟨(isCritical_iff.mp hc).1, fun w hw hwS ↦ by
          have heq := (hMax w hwS).2 α (isCritical_iff.mp hc).1 (Finset.singleton_subset_iff.mpr hw)
          rw [← heq, Finset.card_singleton] at hcd; omega⟩
        obtain ⟨τ, _, hτ⟩ := mem_map_iff.mp (hmap_L.symm ▸ hαL); rw [← Finset.map_eq_image] at hτ
        have hτc := (hL_crit τ).mpr ⟨hτ ▸ hαL, hτ ▸ hc⟩
        exact ⟨τ, ⟨(L.isCritical_def M_L τ).mp hτc,
          by rw [← Finset.card_map f_L, hτ]; exact hcd⟩, hτ⟩
    have hL_fin : L.faces.Finite := ((hKfin.subset hLK).subset (by rintro _ ⟨τ, hτ, rfl⟩; exact hτ)
      ).of_finite_image fL_inj.injOn
    have hL_dim : L.dimension ≤ (d : WithBot ℕ∞) := by
      rw [← L.dimension_toPreAbstractSimplicialComplex,
        ← dimension_map_of_injective f_L f_L.injective, hmap_L]
      exact (PreAbstractSimplicialComplex.dimension_mono hLK).trans
        (K.dimension_toPreAbstractSimplicialComplex.symm ▸ hdim)
    obtain ⟨eL⟩ := hM_L.exists_homotopyEquiv_wedgeOfPositiveSpheres hL_fin hL_dim h0_L
      fun α β hα hβ _ hreach ↦ by
        by_cases hc1 : β.card = 1; · exact Or.inr hc1
        have hβc := (hL_crit β).mp (show (precomplexAsAbstractComplex L₀).IsCritical
          (precomplexRestrictMatching L₀ M) β from hβ)
        have hαc := (hL_crit α).mp (show (precomplexAsAbstractComplex L₀).IsCritical
          (precomplexRestrictMatching L₀ M) α from hα)
        have hmaxβ := (K.isMaximalFace_def _).mp (by_contra fun hm ↦
          hc1 (by simpa using hmax_zero _ ((K.isCritical_def M _).mpr hβc.2) hm))
        have hreach' : GenMorseReachable M (α.map f_L) (β.map f_L) := by
          rw [genMorseReachable_iff] at hreach ⊢; rcases hreach with rfl | ⟨k, s₀, t₀, hp, hlast⟩
          · exact Or.inl rfl
          · rw [isGenMorsePath_iff] at hp; exact Or.inr ⟨k, fun j ↦ (s₀ j).map f_L,
              fun i ↦ (t₀ i).map f_L, isGenMorsePath_iff.mpr ⟨Finset.map_ssubset_map.mpr hp.1,
                fun i ↦ (mem_restrictMatching_iff.mp (hp.2.1 i)).1,
                fun i ↦ ⟨Finset.map_ssubset_map.mpr (hp.2.2 i).1,
                  fun h ↦ (hp.2.2 i).2 (fL_inj h)⟩⟩, congrArg (Finset.map f_L) hlast⟩
        exact Or.inl (fL_inj (hMM.eq_of_genMorseReachable_of_isMaximalFace
          (isCritical_iff.mp hαc.2).1 hmaxβ hreach').symm)
    let eLSub := L.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph f_L hmap_L rfl hLK
    let C : Option ↥S → Set K.Realization
      | none => K.SubcomplexSet L₀ | some w => K.SubcomplexSet (simplex {w.1})
    have hC_closed : ∀ o, IsClosed (C o) := fun
      | none => K.isClosed_setOf_support_mem hLK
      | some w => K.isClosed_setOf_support_mem (simplex_le_of_mem (hMax w.1 w.2).1)
    have hC_cover : ⋃ o, C o = Set.univ := by
      ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases hsub : (x.1.support : Set ι) ⊆ Sᶜ; · exact ⟨none, K.support_mem x, hsub⟩
      obtain ⟨w, hw_supp, hw_not⟩ := Set.not_subset.mp hsub
      have hwS := Classical.not_not.mp hw_not; have hsupp_eq : x.1.support = {w} :=
        ((hMax w hwS).2 x.1.support (K.support_mem x)
          (Finset.singleton_subset_iff.mpr hw_supp)).symm
      exact ⟨some ⟨w, hwS⟩, mem_simplex.mpr ⟨by rw [hsupp_eq]; simp, hsupp_eq.subset⟩⟩
    let g : ∀ o, C(C o, L.Realization ⊕ ↥S)
      | none => ⟨fun x ↦ Sum.inl (eLSub.symm x), continuous_inl.comp eLSub.symm.continuous⟩
      | some w => ContinuousMap.const _ (Sum.inr w)
    have hg_agree : ∀ o₁ o₂ (x : K.Realization) (h₁ : x ∈ C o₁) (h₂ : x ∈ C o₂),
        g o₁ ⟨x, h₁⟩ = g o₂ ⟨x, h₂⟩ := by
      have hdisj : ∀ (w : ↥S) (x : K.Realization), x ∈ C none → x ∈ C (some w) → False :=
        fun w x h1 h2 ↦ (Finset.subset_singleton_iff.mp (mem_simplex.mp h2).2).elim
          (mem_simplex.mp h2).1.ne_empty fun heq ↦ h1.2 (heq ▸ Finset.mem_singleton_self w.1) w.2
      rintro (none | w₁) (none | w₂) x h₁ h₂; · rfl
      · exact (hdisj w₂ x h₁ h₂).elim
      · exact (hdisj w₁ x h₂ h₁).elim
      · obtain ⟨u, hu⟩ := (mem_simplex.mp h₁).1; exact congrArg Sum.inr (Subtype.ext
          ((Finset.mem_singleton.mp ((mem_simplex.mp h₁).2 hu)).symm.trans
            (Finset.mem_singleton.mp ((mem_simplex.mp h₂).2 hu))))
    let toF := liftClosedCover C g hg_agree hC_cover hC_closed
    have lcc {o} (x : C o) : toF x.1 = g o x :=
      Set.liftCover_coe (S := C) (f := fun i ↦ g i) (hf := hg_agree) (hS := hC_cover) x
    let invF : C(L.Realization ⊕ ↥S, K.Realization) :=
      ⟨Sum.elim (fun y ↦ (eLSub y).1) (fun w : ↥S ↦ vertex K w.1), continuous_sum_dom.mpr
        ⟨continuous_subtype_val.comp eLSub.continuous, continuous_of_discreteTopology⟩⟩
    let eKL : K.Realization ≃ₜ L.Realization ⊕ ↥S :=
      ⟨⟨toF, invF, fun x ↦ by
          rcases Set.mem_iUnion.mp (hC_cover.symm ▸ Set.mem_univ x) with ⟨none | w, hx⟩
          · dsimp only [toF, invF]; rw [lcc (o := none) ⟨x, hx⟩]
            exact congrArg Subtype.val (eLSub.apply_symm_apply ⟨x, hx⟩)
          · dsimp only [toF, invF]; rw [lcc (o := some w) ⟨x, hx⟩]
            exact (eq_vertex_of_support_singleton (hMax w.1 w.2).1 x
              ((Finset.subset_singleton_iff.mp (mem_simplex.mp hx).2).resolve_left
                (mem_simplex.mp hx).1.ne_empty)).symm, by
          rintro (y | w)
          · dsimp only [invF, ContinuousMap.coe_mk, Sum.elim_inl, toF]
            rw [lcc (o := none) ⟨(eLSub y).1, (eLSub y).2⟩]
            dsimp only [g, ContinuousMap.coe_mk]; congr 1; exact eLSub.symm_apply_apply y
          · have hwC : vertex K w.1 ∈ C (some w) := by
              change (vertex K w.1).1.support ∈ simplex {w.1}; rw [support_vertex]
              exact mem_simplex.mpr ⟨Finset.singleton_nonempty _, Finset.Subset.rfl⟩
            dsimp only [invF, ContinuousMap.coe_mk, Sum.elim_inr, toF]
            exact (lcc (o := some w) ⟨_, hwC⟩).trans rfl⟩,
        toF.continuous, invF.continuous⟩
    let eSFin : ↥S ≃ₜ Fin (K.criticalCount M 0 - 1) :=
      ⟨eS.trans (hS₀'_fin.equivFinOfCardEq hS₀'_card),
        continuous_of_discreteTopology, continuous_of_discreteTopology⟩
    let eW : L.wedgeOfPositiveSpheres M_L d ≃ₜ K.wedgeOfPositiveSpheres M d :=
      wedgeSphereHomeomorphOfEquiv
        (d₁ := fun p : L.PositiveSphereIndex M_L d ↦ p.1.val + 1)
        (d₂ := fun p : K.PositiveSphereIndex M d ↦ p.1.val + 1)
        (Equiv.sigmaCongrRight fun k : Fin d ↦ finCongr (hcrit_pos_L k.val)) fun _ ↦ rfl
    exact ⟨eKL.toHomotopyEquiv.trans ((homotopyEquivSumCongr (eL.trans eW.toHomotopyEquiv)
      eSFin.toHomotopyEquiv).trans
      (wedgeOfCriticalSpheresHomeomorphPositiveSpheresSum K M d).symm.toHomotopyEquiv)⟩

end AbstractSimplicialComplex
