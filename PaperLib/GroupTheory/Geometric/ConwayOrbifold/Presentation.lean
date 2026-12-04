module

public import PaperLib.GroupTheory.Geometric.ConwayOrbifold.Symbol
public import PaperLib.GroupTheory.Presentation.FuchsianGroup
public import PaperLib.Topology.Surface.SurfaceGroup
public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.GroupTheory.Index

import Mathlib.Tactic.Group

/-!
# Standard Presentations of Extended Conway 2-Orbifold Groups

This module constructs the canonical finitely presented orbifold fundamental group
`PaperLib.ConwayOrbifoldSymbol.OrbifoldGroup σ` associated to an extended Conway $2$-orbifold / NEC
signature $\sigma = (g, k, b, p; [A_1, \dots, A_r]; [C_1, \dots, C_s])$, following the standard
Conway / NEC presentation:

- Generators `PaperLib.ConwayOrbifoldSymbol.Gen σ`: handle translation pairs $X_i, Y_i$ ($i < g$),
  crosscap generators $Z_i$ ($i < k$), non-mirror boundary generators $H_i$ ($i < b$), puncture
  generators $P_j$ ($j < p$), interior cone generators $\gamma_i$ ($i < r$), kaleidoscope
  connecting generators $\lambda_i$ ($i < s$), and mirror reflections $R_{i,j}$ ($i < s$,
  $j \le |C_i|$).
- Defining relators `PaperLib.ConwayOrbifoldSymbol.relatorSet σ`: cone power relators
  $\gamma_i^{A_i}$, mirror involution relators $R_{i,j}^2$, adjacent Coxeter corner relators
  $(R_{i,j} R_{i,j+1})^{c_{i,j}}$, connecting-conjugation relators
  $\lambda_i^{-1} R_{i,0} \lambda_i R_{i,|C_i|}$, and the global surface relation
  $$\left(\prod_i \gamma_i\right) \left(\prod_i H_i\right) \left(\prod_j P_j\right)
    \left(\prod_i \lambda_i\right) \left(\prod_i Z_i^2\right)
    \left(\prod_i [X_i, Y_i]\right) = 1.$$

## Main definitions

- `PaperLib.ConwayOrbifoldSymbol.Gen`, `PaperLib.ConwayOrbifoldSymbol.relatorSet`,
  `PaperLib.ConwayOrbifoldSymbol.OrbifoldGroup`,
  `PaperLib.ConwayOrbifoldSymbol.OrbifoldGroup.instIsFinitelyPresented`.
- `PaperLib.ConwayOrbifoldSymbol.genHandleX`, `PaperLib.ConwayOrbifoldSymbol.genHandleY`,
  `PaperLib.ConwayOrbifoldSymbol.genCrosscapZ`, `PaperLib.ConwayOrbifoldSymbol.genBoundaryH`,
  `PaperLib.ConwayOrbifoldSymbol.genPunctureP`, `PaperLib.ConwayOrbifoldSymbol.genCone`,
  `PaperLib.ConwayOrbifoldSymbol.genKalConn`, `PaperLib.ConwayOrbifoldSymbol.genKalMirror`.
- `PaperLib.ConwayOrbifoldSymbol.SatisfiesRel`, `PaperLib.ConwayOrbifoldSymbol.OrbifoldGroup.lift`,
  `PaperLib.ConwayOrbifoldSymbol.OrbifoldGroup.homEquiv`.
- `PaperLib.ConwayOrbifoldSymbol.orientationHom`,
  `PaperLib.ConwayOrbifoldSymbol.orientationPreservingSubgroup`.
- `PaperLib.FuchsianSignature.orbifoldGroupEquivCocompactGroup`,
  `PaperLib.ConwayOrbifoldSymbol.dyckOrbifoldGroupEquiv`,
  `PaperLib.ConwayOrbifoldSymbol.regularConePowerSet`,
  `PaperLib.ConwayOrbifoldSymbol.mirrorFreeRegularQuotientEquiv`.

## Main results

- `PaperLib.ConwayOrbifoldSymbol.finite_relatorSet`,
  `PaperLib.ConwayOrbifoldSymbol.OrbifoldGroup.hom_ext`.
- `PaperLib.ConwayOrbifoldSymbol.orientationHom_eq_one_iff_isOrientable`,
  `PaperLib.ConwayOrbifoldSymbol.orientationHom_surjective_of_not_isOrientable`,
  `PaperLib.ConwayOrbifoldSymbol.index_orientationPreservingSubgroup`.
- Explicit generator formulas for the cocompact Fuchsian bridge, Dyck's equivalence
  $\circ\times \simeq \times\times\times$ via `TauCeti.SurfaceGroup.dyckSurfaceGroupEquiv`,
  and the regular-locus cone-power quotient isomorphism for mirror-free orbifolds.

## References

- J. H. Conway, H. Burgiel, C. Goodman-Strauss, *The Symmetries of Things*, CRC Press, 2008/2016,
  DOI `10.1201/b21368`.
- A. M. Macbeath, *The Classification of Non-Euclidean Plane Crystallographic Groups*, Canad. J.
  Math. 19 (1967), 1192–1205, DOI `10.4153/cjm-1967-108-5`.
- H. S. M. Coxeter, W. O. J. Moser, *Generators and Relations for Discrete Groups*, 4th ed.,
  Springer, 1980, DOI `10.1007/978-3-662-21943-0`.
-/

public section

namespace PaperLib

open scoped commutatorElement

section OrbifoldGroupPresentation

namespace ConwayOrbifoldSymbol

/-- Indexed generator alphabet for the standard Conway / NEC presentation of `σ.OrbifoldGroup`:
handle pairs `handleX i, handleY i`, crosscaps `crosscapZ i`, boundaries `boundaryH i`, punctures
`punctureP j`, interior cones `cone i`, kaleidoscope connecting loops `kalConn i`, and
kaleidoscope mirror reflections `kalMirror i j` (with `j : Fin (σ.kaleidoscopes[i].length + 1)`,
providing at least one mirror generator even when a mirror boundary is cornerless `[]`). -/
inductive Gen (σ : ConwayOrbifoldSymbol) : Type
  /-- First handle translation generator $X_i$. -/
  | handleX (i : Fin σ.handles) : Gen σ
  /-- Second handle translation generator $Y_i$. -/
  | handleY (i : Fin σ.handles) : Gen σ
  /-- Crosscap glide-reflection generator $Z_i$. -/
  | crosscapZ (i : Fin σ.crosscaps) : Gen σ
  /-- Non-mirror geodesic boundary generator $H_i$. -/
  | boundaryH (i : Fin σ.boundaries) : Gen σ
  /-- Puncture parabolic generator $P_j$. -/
  | punctureP (j : Fin σ.punctures) : Gen σ
  /-- Interior cone (gyration) generator $\gamma_i$. -/
  | cone (i : Fin σ.coneOrders.length) : Gen σ
  /-- Kaleidoscope connecting generator $\lambda_i$ around the $i$-th mirror boundary component. -/
  | kalConn (i : Fin σ.kaleidoscopes.length) : Gen σ
  /-- Mirror reflection generator $R_{i,j}$ along the $i$-th mirror boundary component. -/
  | kalMirror (i : Fin σ.kaleidoscopes.length) (j : Fin (σ.kaleidoscopes[i].length + 1)) : Gen σ

/-- The generator alphabet `Gen σ` of any extended Conway $2$-orbifold symbol is finite. -/
instance instFiniteGen (σ : ConwayOrbifoldSymbol) : Finite (Gen σ) := by
  let e : Gen σ ↪
      Fin σ.handles ⊕ Fin σ.handles ⊕ Fin σ.crosscaps ⊕ Fin σ.boundaries ⊕
        Fin σ.punctures ⊕ Fin σ.coneOrders.length ⊕ Fin σ.kaleidoscopes.length ⊕
        Sigma (fun i : Fin σ.kaleidoscopes.length ↦ Fin (σ.kaleidoscopes[i].length + 1)) :=
    ⟨fun
      | .handleX i => .inl i
      | .handleY i => .inr (.inl i)
      | .crosscapZ i => .inr (.inr (.inl i))
      | .boundaryH i => .inr (.inr (.inr (.inl i)))
      | .punctureP j => .inr (.inr (.inr (.inr (.inl j))))
      | .cone i => .inr (.inr (.inr (.inr (.inr (.inl i)))))
      | .kalConn i => .inr (.inr (.inr (.inr (.inr (.inr (.inl i))))))
      | .kalMirror i j => .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨i, j⟩)))))),
      by
        intro x y h
        cases x <;> cases y <;> simp_all⟩
  exact Finite.of_injective e e.injective

/-- Ordered global product evaluated on an assignment `f : Gen σ → G` in an arbitrary group $G$:
$$\left(\prod_i \gamma_i\right) \left(\prod_i H_i\right) \left(\prod_j P_j\right)
  \left(\prod_i \lambda_i\right) \left(\prod_i Z_i^2\right)
  \left(\prod_i [X_i, Y_i]\right),$$
where $[X_i, Y_i] = X_i Y_i X_i^{-1} Y_i^{-1}$ (`commutatorElement`). -/
def globalProd {G : Type*} [Group G] (σ : ConwayOrbifoldSymbol) (f : Gen σ → G) : G :=
  (List.ofFn fun i : Fin σ.coneOrders.length ↦ f (.cone i)).prod *
    (List.ofFn fun i : Fin σ.boundaries ↦ f (.boundaryH i)).prod *
    (List.ofFn fun j : Fin σ.punctures ↦ f (.punctureP j)).prod *
    (List.ofFn fun i : Fin σ.kaleidoscopes.length ↦ f (.kalConn i)).prod *
    (List.ofFn fun i : Fin σ.crosscaps ↦ (f (.crosscapZ i)) ^ 2).prod *
    (List.ofFn fun i : Fin σ.handles ↦ ⁅f (.handleX i), f (.handleY i)⁆).prod

/-- Definitional unfolding of `ConwayOrbifoldSymbol.globalProd`. -/
lemma globalProd_def {G : Type*} [Group G] (σ : ConwayOrbifoldSymbol) (f : Gen σ → G) :
    globalProd σ f =
      (List.ofFn fun i : Fin σ.coneOrders.length ↦ f (.cone i)).prod *
        (List.ofFn fun i : Fin σ.boundaries ↦ f (.boundaryH i)).prod *
        (List.ofFn fun j : Fin σ.punctures ↦ f (.punctureP j)).prod *
        (List.ofFn fun i : Fin σ.kaleidoscopes.length ↦ f (.kalConn i)).prod *
        (List.ofFn fun i : Fin σ.crosscaps ↦ (f (.crosscapZ i)) ^ 2).prod *
        (List.ofFn fun i : Fin σ.handles ↦ ⁅f (.handleX i), f (.handleY i)⁆).prod := by
  rw [globalProd]

/-- Any group homomorphism preserves `globalProd`. -/
@[simp]
theorem map_globalProd {G H : Type*} [Group G] [Group H] (σ : ConwayOrbifoldSymbol)
    (φ : G →* H) (f : Gen σ → G) :
    φ (globalProd σ f) = globalProd σ (φ ∘ f) := by
  simp only [globalProd_def, map_mul, map_list_prod, List.map_ofFn, Function.comp_def, map_pow,
    map_commutatorElement]

/-- Standard Conway / NEC orbifold group relations on a generator assignment `f : Gen σ → G`:
1. cone order relations $\gamma_i^{A_i} = 1$,
2. mirror involutions $R_{i,j}^2 = 1$,
3. adjacent dihedral Coxeter relations $(R_{i,j} R_{i,j+1})^{c_{i,j}} = 1$,
4. mirror-half connecting conjugation $\lambda_i^{-1} R_{i,0} \lambda_i R_{i,\mathrm{last}} = 1$,
5. global surface relation `globalProd σ f = 1`. -/
def SatisfiesRel {G : Type*} [Group G] (σ : ConwayOrbifoldSymbol) (f : Gen σ → G) : Prop :=
  (∀ i : Fin σ.coneOrders.length, f (.cone i) ^ σ.coneOrders[i] = 1) ∧
  (∀ (i : Fin σ.kaleidoscopes.length) (j : Fin (σ.kaleidoscopes[i].length + 1)),
    f (.kalMirror i j) ^ 2 = 1) ∧
  (∀ (i : Fin σ.kaleidoscopes.length) (j : Fin σ.kaleidoscopes[i].length),
    (f (.kalMirror i j.castSucc) * f (.kalMirror i j.succ)) ^ (σ.kaleidoscopes[i][j]) = 1) ∧
  (∀ i : Fin σ.kaleidoscopes.length,
    (f (.kalConn i))⁻¹ * f (.kalMirror i ⟨0, Nat.succ_pos _⟩) * f (.kalConn i) *
      f (.kalMirror i (Fin.last σ.kaleidoscopes[i].length)) = 1) ∧
  globalProd σ f = 1

/-- Unfolding characterization of `ConwayOrbifoldSymbol.SatisfiesRel`. -/
@[grind =]
lemma satisfiesRel_iff {G : Type*} [Group G] (σ : ConwayOrbifoldSymbol) (f : Gen σ → G) :
    σ.SatisfiesRel f ↔
      (∀ i : Fin σ.coneOrders.length, f (.cone i) ^ σ.coneOrders[i] = 1) ∧
      (∀ (i : Fin σ.kaleidoscopes.length) (j : Fin (σ.kaleidoscopes[i].length + 1)),
        f (.kalMirror i j) ^ 2 = 1) ∧
      (∀ (i : Fin σ.kaleidoscopes.length) (j : Fin σ.kaleidoscopes[i].length),
        (f (.kalMirror i j.castSucc) * f (.kalMirror i j.succ)) ^ (σ.kaleidoscopes[i][j]) = 1) ∧
      (∀ i : Fin σ.kaleidoscopes.length,
        (f (.kalConn i))⁻¹ * f (.kalMirror i ⟨0, Nat.succ_pos _⟩) * f (.kalConn i) *
          f (.kalMirror i (Fin.last σ.kaleidoscopes[i].length)) = 1) ∧
      globalProd σ f = 1 := Iff.rfl

/-- Pushing a relation-satisfying generator assignment forward along a group homomorphism preserves
`SatisfiesRel`. -/
theorem SatisfiesRel.comp {G H : Type*} [Group G] [Group H] {σ : ConwayOrbifoldSymbol}
    {f : Gen σ → G} (hf : σ.SatisfiesRel f) (φ : G →* H) : σ.SatisfiesRel (φ ∘ f) := by
  rcases hf with ⟨hcone, hinv, hcox, hconn, hglob⟩
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_, ?_⟩
  · simp only [Function.comp_apply, ← map_pow, hcone i, map_one]
  · simp only [Function.comp_apply, ← map_pow, hinv i j, map_one]
  · simp only [Function.comp_apply, ← map_mul, ← map_pow, hcox i j, map_one]
  · simp only [Function.comp_apply, ← map_inv, ← map_mul, hconn i, map_one]
  · rw [← map_globalProd, hglob, map_one]

/-- The global surface relator word in `FreeGroup (Gen σ)`. -/
def globalRelWord (σ : ConwayOrbifoldSymbol) : FreeGroup (Gen σ) :=
  globalProd σ FreeGroup.of

/-- Definitional unfolding of `ConwayOrbifoldSymbol.globalRelWord`. -/
lemma globalRelWord_def (σ : ConwayOrbifoldSymbol) :
    σ.globalRelWord = globalProd σ FreeGroup.of := by
  rw [globalRelWord]

/-- Finite defining relator set of the standard Conway / NEC orbifold group presentation in
`FreeGroup (Gen σ)`. -/
def relatorSet (σ : ConwayOrbifoldSymbol) : Set (FreeGroup (Gen σ)) :=
  Set.range (fun i : Fin σ.coneOrders.length ↦ FreeGroup.of (.cone i) ^ σ.coneOrders[i]) ∪
  Set.range (fun p : Sigma (fun i : Fin σ.kaleidoscopes.length ↦
      Fin (σ.kaleidoscopes[i].length + 1)) ↦ FreeGroup.of (.kalMirror p.1 p.2) ^ 2) ∪
  Set.range (fun p : Sigma (fun i : Fin σ.kaleidoscopes.length ↦
      Fin σ.kaleidoscopes[i].length) ↦
      (FreeGroup.of (.kalMirror p.1 p.2.castSucc) * FreeGroup.of (.kalMirror p.1 p.2.succ)) ^
        (σ.kaleidoscopes[p.1][p.2])) ∪
  Set.range (fun i : Fin σ.kaleidoscopes.length ↦
      (FreeGroup.of (.kalConn i))⁻¹ * FreeGroup.of (.kalMirror i ⟨0, Nat.succ_pos _⟩) *
        FreeGroup.of (.kalConn i) *
        FreeGroup.of (.kalMirror i (Fin.last σ.kaleidoscopes[i].length))) ∪
  {σ.globalRelWord}

/-- Definitional unfolding of `ConwayOrbifoldSymbol.relatorSet`. -/
lemma relatorSet_def (σ : ConwayOrbifoldSymbol) :
    σ.relatorSet =
      Set.range (fun i : Fin σ.coneOrders.length ↦ FreeGroup.of (.cone i) ^ σ.coneOrders[i]) ∪
      Set.range (fun p : Sigma (fun i : Fin σ.kaleidoscopes.length ↦
          Fin (σ.kaleidoscopes[i].length + 1)) ↦ FreeGroup.of (.kalMirror p.1 p.2) ^ 2) ∪
      Set.range (fun p : Sigma (fun i : Fin σ.kaleidoscopes.length ↦
          Fin σ.kaleidoscopes[i].length) ↦
          (FreeGroup.of (.kalMirror p.1 p.2.castSucc) * FreeGroup.of (.kalMirror p.1 p.2.succ)) ^
            (σ.kaleidoscopes[p.1][p.2])) ∪
      Set.range (fun i : Fin σ.kaleidoscopes.length ↦
          (FreeGroup.of (.kalConn i))⁻¹ * FreeGroup.of (.kalMirror i ⟨0, Nat.succ_pos _⟩) *
            FreeGroup.of (.kalConn i) *
            FreeGroup.of (.kalMirror i (Fin.last σ.kaleidoscopes[i].length))) ∪
      {σ.globalRelWord} := by
  rw [relatorSet]

/-- The defining relator set `σ.relatorSet` of any extended Conway $2$-orbifold symbol is
finite. -/
theorem finite_relatorSet (σ : ConwayOrbifoldSymbol) : σ.relatorSet.Finite :=
  ((((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)).union
    (Set.finite_range _)).union (Set.finite_singleton _)

/-- The canonical finitely presented orbifold fundamental group $\pi_1^{\mathrm{orb}}(\sigma)$
of an extended Conway $2$-orbifold symbol $\sigma$. -/
abbrev OrbifoldGroup (σ : ConwayOrbifoldSymbol) : Type := PresentedGroup σ.relatorSet

namespace OrbifoldGroup

/-- Every extended Conway orbifold group `σ.OrbifoldGroup` is finitely presented. -/
instance instIsFinitelyPresented (σ : ConwayOrbifoldSymbol) :
    Group.IsFinitelyPresented σ.OrbifoldGroup := by
  have : Finite σ.relatorSet := σ.finite_relatorSet.to_subtype
  infer_instance

end OrbifoldGroup

/-- Canonical generator assignment `σ.canonicalGen : Gen σ → σ.OrbifoldGroup`. -/
def canonicalGen (σ : ConwayOrbifoldSymbol) (g : Gen σ) : σ.OrbifoldGroup :=
  PresentedGroup.of g

/-- Definitional unfolding of `ConwayOrbifoldSymbol.canonicalGen`. -/
lemma canonicalGen_def (σ : ConwayOrbifoldSymbol) (g : Gen σ) :
    σ.canonicalGen g = PresentedGroup.of g := by
  rw [canonicalGen]

/-- First handle translation generator $X_i$ in `σ.OrbifoldGroup`. -/
def genHandleX (σ : ConwayOrbifoldSymbol) (i : Fin σ.handles) : σ.OrbifoldGroup :=
  PresentedGroup.of (.handleX i)

/-- Second handle translation generator $Y_i$ in `σ.OrbifoldGroup`. -/
def genHandleY (σ : ConwayOrbifoldSymbol) (i : Fin σ.handles) : σ.OrbifoldGroup :=
  PresentedGroup.of (.handleY i)

/-- Crosscap generator $Z_i$ in `σ.OrbifoldGroup`. -/
def genCrosscapZ (σ : ConwayOrbifoldSymbol) (i : Fin σ.crosscaps) : σ.OrbifoldGroup :=
  PresentedGroup.of (.crosscapZ i)

/-- Non-mirror boundary generator $H_i$ in `σ.OrbifoldGroup`. -/
def genBoundaryH (σ : ConwayOrbifoldSymbol) (i : Fin σ.boundaries) : σ.OrbifoldGroup :=
  PresentedGroup.of (.boundaryH i)

/-- Puncture generator $P_j$ in `σ.OrbifoldGroup`. -/
def genPunctureP (σ : ConwayOrbifoldSymbol) (j : Fin σ.punctures) : σ.OrbifoldGroup :=
  PresentedGroup.of (.punctureP j)

/-- Interior cone (gyration) generator $\gamma_i$ in `σ.OrbifoldGroup`. -/
def genCone (σ : ConwayOrbifoldSymbol) (i : Fin σ.coneOrders.length) : σ.OrbifoldGroup :=
  PresentedGroup.of (.cone i)

/-- Kaleidoscope connecting generator $\lambda_i$ in `σ.OrbifoldGroup`. -/
def genKalConn (σ : ConwayOrbifoldSymbol) (i : Fin σ.kaleidoscopes.length) : σ.OrbifoldGroup :=
  PresentedGroup.of (.kalConn i)

/-- Mirror reflection generator $R_{i,j}$ in `σ.OrbifoldGroup`. -/
def genKalMirror (σ : ConwayOrbifoldSymbol) (i : Fin σ.kaleidoscopes.length)
    (j : Fin (σ.kaleidoscopes[i].length + 1)) : σ.OrbifoldGroup :=
  PresentedGroup.of (.kalMirror i j)

@[simp] lemma canonicalGen_handleX (σ : ConwayOrbifoldSymbol) (i : Fin σ.handles) :
    σ.canonicalGen (.handleX i) = σ.genHandleX i := by rw [canonicalGen, genHandleX]

@[simp] lemma canonicalGen_handleY (σ : ConwayOrbifoldSymbol) (i : Fin σ.handles) :
    σ.canonicalGen (.handleY i) = σ.genHandleY i := by rw [canonicalGen, genHandleY]

@[simp] lemma canonicalGen_crosscapZ (σ : ConwayOrbifoldSymbol) (i : Fin σ.crosscaps) :
    σ.canonicalGen (.crosscapZ i) = σ.genCrosscapZ i := by rw [canonicalGen, genCrosscapZ]

@[simp] lemma canonicalGen_boundaryH (σ : ConwayOrbifoldSymbol) (i : Fin σ.boundaries) :
    σ.canonicalGen (.boundaryH i) = σ.genBoundaryH i := by rw [canonicalGen, genBoundaryH]

@[simp] lemma canonicalGen_punctureP (σ : ConwayOrbifoldSymbol) (j : Fin σ.punctures) :
    σ.canonicalGen (.punctureP j) = σ.genPunctureP j := by rw [canonicalGen, genPunctureP]

@[simp] lemma canonicalGen_cone (σ : ConwayOrbifoldSymbol) (i : Fin σ.coneOrders.length) :
    σ.canonicalGen (.cone i) = σ.genCone i := by rw [canonicalGen, genCone]

@[simp] lemma canonicalGen_kalConn (σ : ConwayOrbifoldSymbol) (i : Fin σ.kaleidoscopes.length) :
    σ.canonicalGen (.kalConn i) = σ.genKalConn i := by rw [canonicalGen, genKalConn]

@[simp] lemma canonicalGen_kalMirror (σ : ConwayOrbifoldSymbol) (i : Fin σ.kaleidoscopes.length)
    (j : Fin (σ.kaleidoscopes[i].length + 1)) :
    σ.canonicalGen (.kalMirror i j) = σ.genKalMirror i j := by rw [canonicalGen, genKalMirror]

/-- The canonical generators satisfy all defining Conway / NEC relations in `σ.OrbifoldGroup`. -/
theorem satisfiesRel_canonicalGen (σ : ConwayOrbifoldSymbol) :
    σ.SatisfiesRel σ.canonicalGen := by
  rw [satisfiesRel_iff]
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_, ?_⟩
  · change PresentedGroup.mk σ.relatorSet (FreeGroup.of (.cone i) ^ σ.coneOrders[i]) = 1
    exact PresentedGroup.one_of_mem (Or.inl (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))))
  · change PresentedGroup.mk σ.relatorSet (FreeGroup.of (.kalMirror i j) ^ 2) = 1
    exact PresentedGroup.one_of_mem (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨i, j⟩, rfl⟩))))
  · change PresentedGroup.mk σ.relatorSet
      ((FreeGroup.of (.kalMirror i j.castSucc) * FreeGroup.of (.kalMirror i j.succ)) ^
        (σ.kaleidoscopes[i][j])) = 1
    exact PresentedGroup.one_of_mem (Or.inl (Or.inl (Or.inr ⟨⟨i, j⟩, rfl⟩)))
  · change PresentedGroup.mk σ.relatorSet
      ((FreeGroup.of (.kalConn i))⁻¹ * FreeGroup.of (.kalMirror i ⟨0, Nat.succ_pos _⟩) *
        FreeGroup.of (.kalConn i) *
        FreeGroup.of (.kalMirror i (Fin.last σ.kaleidoscopes[i].length))) = 1
    exact PresentedGroup.one_of_mem (Or.inl (Or.inr ⟨i, rfl⟩))
  · have h := PresentedGroup.one_of_mem (rels := σ.relatorSet) (Or.inr (Set.mem_singleton _))
    rw [globalRelWord_def, map_globalProd] at h
    exact h

/-- Cone order relation $\gamma_i^{A_i} = 1$ in `σ.OrbifoldGroup`. -/
@[simp, grind =]
theorem genCone_pow (σ : ConwayOrbifoldSymbol) (i : Fin σ.coneOrders.length) :
    (σ.genCone i) ^ σ.coneOrders[i.val] = 1 :=
  σ.satisfiesRel_canonicalGen.1 i

/-- Mirror involution relation $R_{i,j}^2 = 1$ in `σ.OrbifoldGroup`. -/
@[simp, grind =]
theorem genKalMirror_sq (σ : ConwayOrbifoldSymbol) (i : Fin σ.kaleidoscopes.length)
    (j : Fin (σ.kaleidoscopes[i].length + 1)) :
    (σ.genKalMirror i j) ^ 2 = 1 :=
  σ.satisfiesRel_canonicalGen.2.1 i j

/-- Adjacent dihedral Coxeter relation $(R_{i,j} R_{i,j+1})^{c_{i,j}} = 1$ in `σ.OrbifoldGroup`. -/
@[simp, grind =]
theorem genKalMirror_coxeter (σ : ConwayOrbifoldSymbol) (i : Fin σ.kaleidoscopes.length)
    (j : Fin σ.kaleidoscopes[i].length) :
    (σ.genKalMirror i j.castSucc * σ.genKalMirror i j.succ) ^ (σ.kaleidoscopes[i.val][j.val]) =
      1 :=
  σ.satisfiesRel_canonicalGen.2.2.1 i j

/-- Mirror-half connecting conjugation relation
$\lambda_i^{-1} R_{i,0} \lambda_i R_{i,\mathrm{last}} = 1$ in `σ.OrbifoldGroup`. -/
@[simp, grind =]
theorem genKalMirror_conn_rel (σ : ConwayOrbifoldSymbol) (i : Fin σ.kaleidoscopes.length) :
    (σ.genKalConn i)⁻¹ * σ.genKalMirror i 0 * σ.genKalConn i *
      σ.genKalMirror i (Fin.last σ.kaleidoscopes[i.val].length) = 1 :=
  σ.satisfiesRel_canonicalGen.2.2.2.1 i

/-- Connecting conjugation in explicit form:
$R_{i,\mathrm{last}} = \lambda_i^{-1} R_{i,0} \lambda_i$ in `σ.OrbifoldGroup`. -/
theorem genKalMirror_last_eq_conj_zero (σ : ConwayOrbifoldSymbol)
    (i : Fin σ.kaleidoscopes.length) :
    σ.genKalMirror i (Fin.last σ.kaleidoscopes[i].length) =
      (σ.genKalConn i)⁻¹ * σ.genKalMirror i ⟨0, Nat.succ_pos _⟩ * σ.genKalConn i := by
  have hrel := σ.genKalMirror_conn_rel i
  have hsq : σ.genKalMirror i (Fin.last σ.kaleidoscopes[i].length) *
      σ.genKalMirror i (Fin.last σ.kaleidoscopes[i].length) = 1 := by
    simpa [sq] using σ.genKalMirror_sq i (Fin.last σ.kaleidoscopes[i].length)
  have hinv : (σ.genKalMirror i (Fin.last σ.kaleidoscopes[i].length))⁻¹ =
      σ.genKalMirror i (Fin.last σ.kaleidoscopes[i].length) :=
    mul_eq_one_iff_inv_eq.mp hsq
  calc
    σ.genKalMirror i (Fin.last σ.kaleidoscopes[i].length)
        = (σ.genKalMirror i (Fin.last σ.kaleidoscopes[i].length))⁻¹ := hinv.symm
    _ = (σ.genKalConn i)⁻¹ * σ.genKalMirror i ⟨0, Nat.succ_pos _⟩ * σ.genKalConn i :=
      (mul_eq_one_iff_eq_inv.mp hrel).symm

/-- Closing dihedral corner relation in conjugated form: for every nonempty mirror component
$C_i$ with last index $j_{\mathrm{last}} = |C_i| - 1$,
$(\lambda_i^{-1} R_{i,0} \lambda_i \cdot R_{i, |C_i|-1})^{c_{i, |C_i|-1}} = 1$. -/
theorem genKalMirror_closing_coxeter (σ : ConwayOrbifoldSymbol) (i : Fin σ.kaleidoscopes.length)
    (hlen : 0 < σ.kaleidoscopes[i].length) :
    ((σ.genKalConn i)⁻¹ * σ.genKalMirror i ⟨0, Nat.succ_pos _⟩ * σ.genKalConn i *
        σ.genKalMirror i ⟨σ.kaleidoscopes[i].length - 1, by omega⟩) ^
      (σ.kaleidoscopes[i][σ.kaleidoscopes[i].length - 1]) = 1 := by
  let j : Fin σ.kaleidoscopes[i].length := ⟨σ.kaleidoscopes[i].length - 1, by omega⟩
  have hcox := σ.genKalMirror_coxeter i j
  have hsucc : j.succ = Fin.last σ.kaleidoscopes[i].length := by
    ext
    change j.val + 1 = σ.kaleidoscopes[i].length
    change (σ.kaleidoscopes[i].length - 1) + 1 = σ.kaleidoscopes[i].length
    omega
  have hcast : j.castSucc = ⟨σ.kaleidoscopes[i].length - 1, by omega⟩ := rfl
  have hlen_eq : σ.kaleidoscopes[i.val][j.val] =
      σ.kaleidoscopes[i][σ.kaleidoscopes[i].length - 1] := rfl
  rw [hsucc, hcast, hlen_eq, σ.genKalMirror_last_eq_conj_zero i] at hcox
  have hsq1 : (σ.genKalMirror i ⟨σ.kaleidoscopes[i].length - 1, by omega⟩)⁻¹ =
      σ.genKalMirror i ⟨σ.kaleidoscopes[i].length - 1, by omega⟩ :=
    mul_eq_one_iff_inv_eq.mp
      (by simpa [sq] using σ.genKalMirror_sq i ⟨σ.kaleidoscopes[i].length - 1, by omega⟩)
  have hsq2 :
      ((σ.genKalConn i)⁻¹ * σ.genKalMirror i ⟨0, Nat.succ_pos _⟩ * σ.genKalConn i)⁻¹ =
        (σ.genKalConn i)⁻¹ * σ.genKalMirror i ⟨0, Nat.succ_pos _⟩ * σ.genKalConn i := by
    rw [← σ.genKalMirror_last_eq_conj_zero i]
    exact mul_eq_one_iff_inv_eq.mp (by simpa [sq] using σ.genKalMirror_sq i (Fin.last _))
  have hinv_eq :
      (σ.genKalConn i)⁻¹ * σ.genKalMirror i ⟨0, Nat.succ_pos _⟩ * σ.genKalConn i *
        σ.genKalMirror i ⟨σ.kaleidoscopes[i].length - 1, by omega⟩ =
      (σ.genKalMirror i ⟨σ.kaleidoscopes[i].length - 1, by omega⟩ *
        ((σ.genKalConn i)⁻¹ * σ.genKalMirror i ⟨0, Nat.succ_pos _⟩ *
          σ.genKalConn i))⁻¹ := by
    rw [mul_inv_rev, hsq1, hsq2]
  rw [hinv_eq, inv_pow, hcox, inv_one]

/-- **Global surface relation** in `σ.OrbifoldGroup`:
$$\left(\prod_i \gamma_i\right) \left(\prod_i H_i\right) \left(\prod_j P_j\right)
  \left(\prod_i \lambda_i\right) \left(\prod_i Z_i^2\right)
  \left(\prod_i [X_i, Y_i]\right) = 1.$$ -/
@[simp, grind =]
theorem globalProd_canonicalGen (σ : ConwayOrbifoldSymbol) :
    globalProd σ σ.canonicalGen = 1 :=
  σ.satisfiesRel_canonicalGen.2.2.2.2

/-- Any relation-satisfying assignment `f : Gen σ → G` annihilates every relator in
`σ.relatorSet` under `FreeGroup.lift f`. -/
lemma freeGroupLift_relatorSet_eq_one {G : Type*} [Group G] {σ : ConwayOrbifoldSymbol}
    {f : Gen σ → G} (hf : σ.SatisfiesRel f) :
    ∀ r ∈ σ.relatorSet, FreeGroup.lift f r = 1 := by
  rintro r ((((⟨i, rfl⟩ | ⟨⟨i, j⟩, rfl⟩) | ⟨⟨i, j⟩, rfl⟩) | ⟨i, rfl⟩) | rfl)
  · simpa using hf.1 i
  · simpa using hf.2.1 i j
  · simpa using hf.2.2.1 i j
  · simpa using hf.2.2.2.1 i
  · rw [globalRelWord_def, map_globalProd]
    simpa [Function.comp_def] using hf.2.2.2.2

/-- Universal property of `σ.OrbifoldGroup`: a relation-satisfying assignment `f : Gen σ → G`
induces a unique group homomorphism `σ.OrbifoldGroup →* G`. -/
def OrbifoldGroup.lift {G : Type*} [Group G] {σ : ConwayOrbifoldSymbol}
    (f : Gen σ → G) (hf : σ.SatisfiesRel f) : σ.OrbifoldGroup →* G :=
  PresentedGroup.toGroup (freeGroupLift_relatorSet_eq_one hf)

/-- Definitional unfolding of `ConwayOrbifoldSymbol.OrbifoldGroup.lift`. -/
lemma OrbifoldGroup.lift_def {G : Type*} [Group G] {σ : ConwayOrbifoldSymbol}
    (f : Gen σ → G) (hf : σ.SatisfiesRel f) :
    OrbifoldGroup.lift f hf = PresentedGroup.toGroup (freeGroupLift_relatorSet_eq_one hf) := by
  rw [OrbifoldGroup.lift]

/-- Evaluation of `OrbifoldGroup.lift` on any canonical generator `σ.canonicalGen g`. -/
@[simp, grind =]
theorem OrbifoldGroup.lift_canonicalGen {G : Type*} [Group G] {σ : ConwayOrbifoldSymbol}
    (f : Gen σ → G) (hf : σ.SatisfiesRel f) (g : Gen σ) :
    OrbifoldGroup.lift f hf (σ.canonicalGen g) = f g :=
  PresentedGroup.toGroup.of (freeGroupLift_relatorSet_eq_one hf)

/-- Evaluation of `OrbifoldGroup.lift` on `PresentedGroup.of g`. -/
@[simp, grind =]
theorem OrbifoldGroup.lift_of {G : Type*} [Group G] {σ : ConwayOrbifoldSymbol}
    (f : Gen σ → G) (hf : σ.SatisfiesRel f) (g : Gen σ) :
    OrbifoldGroup.lift f hf (PresentedGroup.of g) = f g :=
  PresentedGroup.toGroup.of (freeGroupLift_relatorSet_eq_one hf)

/-- Two homomorphisms out of `σ.OrbifoldGroup` are equal if they agree on every canonical
generator. -/
@[ext]
theorem OrbifoldGroup.hom_ext {G : Type*} [Group G] {σ : ConwayOrbifoldSymbol}
    {φ ψ : σ.OrbifoldGroup →* G}
    (h : ∀ g : Gen σ, φ (σ.canonicalGen g) = ψ (σ.canonicalGen g)) :
    φ = ψ :=
  PresentedGroup.ext h

/-- Universal homomorphism equivalence
`(σ.OrbifoldGroup →* G) ≃ {f : Gen σ → G // σ.SatisfiesRel f}`. -/
def OrbifoldGroup.homEquiv (G : Type*) [Group G] (σ : ConwayOrbifoldSymbol) :
    (σ.OrbifoldGroup →* G) ≃ {f : Gen σ → G // σ.SatisfiesRel f} where
  toFun φ := ⟨φ ∘ σ.canonicalGen, σ.satisfiesRel_canonicalGen.comp φ⟩
  invFun f := OrbifoldGroup.lift f.1 f.2
  left_inv _ := OrbifoldGroup.hom_ext fun g ↦ OrbifoldGroup.lift_canonicalGen _ _ g
  right_inv _ := Subtype.ext (funext fun g ↦ OrbifoldGroup.lift_canonicalGen _ _ g)

@[simp, grind =]
lemma OrbifoldGroup.homEquiv_apply_coe {G : Type*} [Group G] {σ : ConwayOrbifoldSymbol}
    (φ : σ.OrbifoldGroup →* G) :
    ((OrbifoldGroup.homEquiv G σ φ : {f : Gen σ → G // σ.SatisfiesRel f}) : Gen σ → G) =
      φ ∘ σ.canonicalGen := by
  rw [OrbifoldGroup.homEquiv]; rfl

@[simp, grind =]
lemma OrbifoldGroup.homEquiv_symm_apply {G : Type*} [Group G] {σ : ConwayOrbifoldSymbol}
    (f : {f : Gen σ → G // σ.SatisfiesRel f}) :
    (OrbifoldGroup.homEquiv G σ).symm f = OrbifoldGroup.lift f.1 f.2 := by
  rw [OrbifoldGroup.homEquiv]; rfl

end ConwayOrbifoldSymbol

end OrbifoldGroupPresentation

section OrientationCharacter

namespace ConwayOrbifoldSymbol

/-- Orientation sign on `Gen σ`: `-1` on crosscap generators `crosscapZ` and mirror reflections
`kalMirror`, and `+1` on all orientation-preserving generators. -/
def orientationGenSign (σ : ConwayOrbifoldSymbol) : Gen σ → ℤˣ
  | .handleX _ => 1
  | .handleY _ => 1
  | .crosscapZ _ => -1
  | .boundaryH _ => 1
  | .punctureP _ => 1
  | .cone _ => 1
  | .kalConn _ => 1
  | .kalMirror _ _ => -1

lemma satisfiesRel_orientationGenSign (σ : ConwayOrbifoldSymbol) :
    σ.SatisfiesRel σ.orientationGenSign := by
  rw [satisfiesRel_iff]
  refine ⟨fun i ↦ by simp [orientationGenSign], fun i j ↦ by simp [orientationGenSign],
    fun i j ↦ by simp [orientationGenSign], fun i ↦ by simp [orientationGenSign], ?_⟩
  rw [globalProd_def]
  simp [orientationGenSign]

/-- Canonical **orientation character homomorphism**
`orientationHom σ : σ.OrbifoldGroup →* ℤˣ`, sending crosscap generators $Z_i$ and mirror
reflections $R_{i,j}$ to $-1$ and all orientation-preserving generators to $+1$. -/
def orientationHom (σ : ConwayOrbifoldSymbol) : σ.OrbifoldGroup →* ℤˣ :=
  OrbifoldGroup.lift σ.orientationGenSign (satisfiesRel_orientationGenSign σ)

/-- Definitional unfolding of `ConwayOrbifoldSymbol.orientationHom`. -/
lemma orientationHom_def (σ : ConwayOrbifoldSymbol) :
    σ.orientationHom =
      OrbifoldGroup.lift σ.orientationGenSign (satisfiesRel_orientationGenSign σ) := by
  rw [orientationHom]

@[simp, grind =]
lemma orientationHom_genHandleX (σ : ConwayOrbifoldSymbol) (i : Fin σ.handles) :
    σ.orientationHom (σ.genHandleX i) = 1 :=
  OrbifoldGroup.lift_of _ _ _

@[simp, grind =]
lemma orientationHom_genHandleY (σ : ConwayOrbifoldSymbol) (i : Fin σ.handles) :
    σ.orientationHom (σ.genHandleY i) = 1 :=
  OrbifoldGroup.lift_of _ _ _

@[simp, grind =]
lemma orientationHom_genCrosscapZ (σ : ConwayOrbifoldSymbol) (i : Fin σ.crosscaps) :
    σ.orientationHom (σ.genCrosscapZ i) = -1 :=
  OrbifoldGroup.lift_of _ _ _

@[simp, grind =]
lemma orientationHom_genBoundaryH (σ : ConwayOrbifoldSymbol) (i : Fin σ.boundaries) :
    σ.orientationHom (σ.genBoundaryH i) = 1 :=
  OrbifoldGroup.lift_of _ _ _

@[simp, grind =]
lemma orientationHom_genPunctureP (σ : ConwayOrbifoldSymbol) (j : Fin σ.punctures) :
    σ.orientationHom (σ.genPunctureP j) = 1 :=
  OrbifoldGroup.lift_of _ _ _

@[simp, grind =]
lemma orientationHom_genCone (σ : ConwayOrbifoldSymbol) (i : Fin σ.coneOrders.length) :
    σ.orientationHom (σ.genCone i) = 1 :=
  OrbifoldGroup.lift_of _ _ _

@[simp, grind =]
lemma orientationHom_genKalConn (σ : ConwayOrbifoldSymbol) (i : Fin σ.kaleidoscopes.length) :
    σ.orientationHom (σ.genKalConn i) = 1 :=
  OrbifoldGroup.lift_of _ _ _

@[simp, grind =]
lemma orientationHom_genKalMirror (σ : ConwayOrbifoldSymbol) (i : Fin σ.kaleidoscopes.length)
    (j : Fin (σ.kaleidoscopes[i].length + 1)) :
    σ.orientationHom (σ.genKalMirror i j) = -1 :=
  OrbifoldGroup.lift_of _ _ _

/-- The orientation character homomorphism is trivial (`orientationHom σ = 1`) if and only if
$\sigma$ is orientable (`σ.IsOrientable`). -/
theorem orientationHom_eq_one_iff_isOrientable (σ : ConwayOrbifoldSymbol) :
    σ.orientationHom = 1 ↔ σ.IsOrientable := by
  rw [isOrientable_iff]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra hk
      have h1 : σ.orientationHom (σ.genCrosscapZ ⟨0, Nat.pos_of_ne_zero hk⟩) = 1 := by
        rw [h]; rfl
      rw [orientationHom_genCrosscapZ] at h1
      exact absurd h1 (by decide)
    · by_contra hkal
      have hpos : 0 < σ.kaleidoscopes.length := List.length_pos_iff.mpr hkal
      have h1 : σ.orientationHom (σ.genKalMirror ⟨0, hpos⟩ ⟨0, Nat.succ_pos _⟩) = 1 := by
        rw [h]; rfl
      rw [orientationHom_genKalMirror] at h1
      exact absurd h1 (by decide)
  · rintro ⟨hk, hkal⟩
    refine OrbifoldGroup.hom_ext fun g ↦ ?_
    rw [MonoidHom.one_apply]
    cases g with
    | handleX i => exact σ.orientationHom_genHandleX i
    | handleY i => exact σ.orientationHom_genHandleY i
    | crosscapZ i => exact Fin.elim0 (Fin.cast hk i)
    | boundaryH i => exact σ.orientationHom_genBoundaryH i
    | punctureP j => exact σ.orientationHom_genPunctureP j
    | cone i => exact σ.orientationHom_genCone i
    | kalConn i => exact Fin.elim0 (Fin.cast (by simp [hkal]) i)
    | kalMirror i _ => exact Fin.elim0 (Fin.cast (by simp [hkal]) i)

/-- Every non-orientable symbol has a surjective orientation character `σ.orientationHom`. -/
theorem orientationHom_surjective_of_not_isOrientable {σ : ConwayOrbifoldSymbol}
    (h : ¬ σ.IsOrientable) : Function.Surjective σ.orientationHom := by
  intro u
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨1, map_one _⟩
  · rw [isOrientable_iff, not_and_or] at h
    rcases h with hk | hkal
    · exact ⟨σ.genCrosscapZ ⟨0, Nat.pos_of_ne_zero hk⟩, σ.orientationHom_genCrosscapZ _⟩
    · have hpos : 0 < σ.kaleidoscopes.length := List.length_pos_iff.mpr hkal
      exact ⟨σ.genKalMirror ⟨0, hpos⟩ ⟨0, Nat.succ_pos _⟩,
        σ.orientationHom_genKalMirror _ _⟩

/-- The canonical orientation-preserving subgroup $\pi_1^+(\sigma) := \ker(\epsilon_\sigma)$ of
`σ.OrbifoldGroup`. -/
def orientationPreservingSubgroup (σ : ConwayOrbifoldSymbol) : Subgroup σ.OrbifoldGroup :=
  σ.orientationHom.ker

/-- Definitional unfolding of `ConwayOrbifoldSymbol.orientationPreservingSubgroup`. -/
lemma orientationPreservingSubgroup_def (σ : ConwayOrbifoldSymbol) :
    σ.orientationPreservingSubgroup = σ.orientationHom.ker := by
  rw [orientationPreservingSubgroup]

/-- Membership characterization for `ConwayOrbifoldSymbol.orientationPreservingSubgroup`. -/
@[simp, grind =]
lemma mem_orientationPreservingSubgroup_iff (σ : ConwayOrbifoldSymbol) (x : σ.OrbifoldGroup) :
    x ∈ σ.orientationPreservingSubgroup ↔ σ.orientationHom x = 1 := Iff.rfl

/-- For every non-orientable extended Conway symbol $\sigma$, the orientation-preserving subgroup
has index $2$ in `σ.OrbifoldGroup`. -/
theorem index_orientationPreservingSubgroup {σ : ConwayOrbifoldSymbol} (h : ¬ σ.IsOrientable) :
    σ.orientationPreservingSubgroup.index = 2 := by
  rw [orientationPreservingSubgroup_def]
  have hsurj := orientationHom_surjective_of_not_isOrientable h
  have e : σ.OrbifoldGroup ⧸ σ.orientationHom.ker ≃* ℤˣ :=
    QuotientGroup.quotientKerEquivOfSurjective σ.orientationHom hsurj
  rw [Subgroup.index_eq_card, Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]
  decide

/-- Every non-orientable extended Conway orbifold group is nontrivial (witnessed by a generator of
orientation sign $-1$). -/
theorem nontrivial_orbifoldGroup_of_not_isOrientable {σ : ConwayOrbifoldSymbol}
    (h : ¬ σ.IsOrientable) : Nontrivial σ.OrbifoldGroup := by
  obtain ⟨g, hg⟩ := orientationHom_surjective_of_not_isOrientable h (-1)
  refine ⟨⟨g, 1, fun h1 ↦ ?_⟩⟩
  rw [h1, map_one] at hg
  exact absurd hg (by decide)

end ConwayOrbifoldSymbol

end OrientationCharacter

section CanonicalGroupBridges

/-! ### 1. Bridge to `PaperLib.FuchsianSignature.CocompactGroup` -/

namespace FuchsianSignature

private lemma swap_mul_eq_one {G : Type*} [Group G] {x y : G} (h : x * y = 1) : y * x = 1 := by
  calc y * x = x⁻¹ * (x * y) * x := by group
    _ = 1 := by rw [h]; group

/-- Generator assignment sending the extended Conway generators of `σ.toConwayOrbifoldSymbol` to
the canonical generating vector of `σ.CocompactGroup`. -/
def conwayToCocompactGen (σ : PaperLib.FuchsianSignature) :
    σ.toConwayOrbifoldSymbol.Gen → σ.CocompactGroup
  | .handleX i => σ.canonicalVector.a i
  | .handleY i => σ.canonicalVector.b i
  | .crosscapZ i => Fin.elim0 i
  | .boundaryH i => Fin.elim0 i
  | .punctureP j => Fin.elim0 j
  | .cone i => σ.canonicalVector.c i
  | .kalConn i => Fin.elim0 i
  | .kalMirror i _ => Fin.elim0 i

lemma satisfiesRel_conwayToCocompactGen (σ : PaperLib.FuchsianSignature) :
    σ.toConwayOrbifoldSymbol.SatisfiesRel (conwayToCocompactGen σ) := by
  rw [ConwayOrbifoldSymbol.satisfiesRel_iff]
  refine ⟨fun i ↦ σ.canonicalVector_c_pow i, fun i _ ↦ Fin.elim0 i, fun i _ ↦ Fin.elim0 i,
    fun i ↦ Fin.elim0 i, ?_⟩
  rw [ConwayOrbifoldSymbol.globalProd_def]
  simp only [toConwayOrbifoldSymbol_def, List.ofFn_zero, List.prod_nil, mul_one,
    conwayToCocompactGen]
  have hlong := σ.canonicalVector_longProd
  rw [FuchsianGeneratingVector.longProd_def, FuchsianGeneratingVector.hyperbolicProd_def,
    FuchsianGeneratingVector.branchProd_def] at hlong
  exact swap_mul_eq_one hlong

/-- Canonical `PaperLib.FuchsianGeneratingVector` in `σ.toConwayOrbifoldSymbol.OrbifoldGroup`
formed by the handle and cone generators. -/
def cocompactToConwayVector (σ : PaperLib.FuchsianSignature) :
    FuchsianGeneratingVector σ.toConwayOrbifoldSymbol.OrbifoldGroup σ where
  a i := σ.toConwayOrbifoldSymbol.genHandleX i
  b i := σ.toConwayOrbifoldSymbol.genHandleY i
  c i := σ.toConwayOrbifoldSymbol.genCone i

lemma satisfiesRel_cocompactToConwayVector (σ : PaperLib.FuchsianSignature) :
    (cocompactToConwayVector σ).SatisfiesRel := by
  rw [FuchsianGeneratingVector.satisfiesRel_iff]
  refine ⟨fun j ↦ σ.toConwayOrbifoldSymbol.genCone_pow j, ?_⟩
  rw [FuchsianGeneratingVector.longProd_def, FuchsianGeneratingVector.hyperbolicProd_def,
    FuchsianGeneratingVector.branchProd_def]
  have hglob := σ.toConwayOrbifoldSymbol.globalProd_canonicalGen
  rw [ConwayOrbifoldSymbol.globalProd_def] at hglob
  have hc0 : (List.ofFn fun i : Fin σ.toConwayOrbifoldSymbol.crosscaps ↦
      σ.toConwayOrbifoldSymbol.canonicalGen (.crosscapZ i) ^ 2).prod = 1 := by
    rw [List.ofFn_eq_nil_iff.mpr (show σ.toConwayOrbifoldSymbol.crosscaps = 0 from rfl),
      List.prod_nil]
  have hb0 : (List.ofFn fun i : Fin σ.toConwayOrbifoldSymbol.boundaries ↦
      σ.toConwayOrbifoldSymbol.canonicalGen (.boundaryH i)).prod = 1 := by
    rw [List.ofFn_eq_nil_iff.mpr (show σ.toConwayOrbifoldSymbol.boundaries = 0 from rfl),
      List.prod_nil]
  have hp0 : (List.ofFn fun j : Fin σ.toConwayOrbifoldSymbol.punctures ↦
      σ.toConwayOrbifoldSymbol.canonicalGen (.punctureP j)).prod = 1 := by
    rw [List.ofFn_eq_nil_iff.mpr (show σ.toConwayOrbifoldSymbol.punctures = 0 from rfl),
      List.prod_nil]
  have hk0 : (List.ofFn fun i : Fin σ.toConwayOrbifoldSymbol.kaleidoscopes.length ↦
      σ.toConwayOrbifoldSymbol.canonicalGen (.kalConn i)).prod = 1 := by
    rw [List.ofFn_eq_nil_iff.mpr
        (show σ.toConwayOrbifoldSymbol.kaleidoscopes.length = 0 from rfl), List.prod_nil]
  rw [hb0, hp0, hk0, hc0, mul_one, mul_one, mul_one, mul_one] at hglob
  exact swap_mul_eq_one hglob

/-- **Canonical Fuchsian bridge**: for every cocompact Fuchsian signature $\sigma$, the standard
Conway orbifold group of `σ.toConwayOrbifoldSymbol` is canonically isomorphic to
`σ.CocompactGroup`, identifying handle generators $(X_i, Y_i)$ with $(a_i, b_i)$ and cone
generators $\gamma_j$ with $c_j$. -/
def orbifoldGroupEquivCocompactGroup (σ : PaperLib.FuchsianSignature) :
    σ.toConwayOrbifoldSymbol.OrbifoldGroup ≃* σ.CocompactGroup :=
  MonoidHom.toMulEquiv
    (ConwayOrbifoldSymbol.OrbifoldGroup.lift (conwayToCocompactGen σ)
      (satisfiesRel_conwayToCocompactGen σ))
    (CocompactGroup.lift (cocompactToConwayVector σ)
      (satisfiesRel_cocompactToConwayVector σ))
    (ConwayOrbifoldSymbol.OrbifoldGroup.hom_ext fun g ↦ by
      cases g with
      | handleX i =>
        rw [MonoidHom.comp_apply, ConwayOrbifoldSymbol.OrbifoldGroup.lift_canonicalGen]
        exact CocompactGroup.lift_canonicalVector_a _ _ i
      | handleY i =>
        rw [MonoidHom.comp_apply, ConwayOrbifoldSymbol.OrbifoldGroup.lift_canonicalGen]
        exact CocompactGroup.lift_canonicalVector_b _ _ i
      | crosscapZ i => exact Fin.elim0 i
      | boundaryH i => exact Fin.elim0 i
      | punctureP j => exact Fin.elim0 j
      | cone i =>
        rw [MonoidHom.comp_apply, ConwayOrbifoldSymbol.OrbifoldGroup.lift_canonicalGen]
        exact CocompactGroup.lift_canonicalVector_c _ _ i
      | kalConn i => exact Fin.elim0 i
      | kalMirror i _ => exact Fin.elim0 i)
    (CocompactGroup.hom_ext
      (fun i ↦ by
        simp [ConwayOrbifoldSymbol.genHandleX, conwayToCocompactGen, cocompactToConwayVector])
      (fun i ↦ by
        simp [ConwayOrbifoldSymbol.genHandleY, conwayToCocompactGen, cocompactToConwayVector])
      (fun j ↦ by
        simp [ConwayOrbifoldSymbol.genCone, conwayToCocompactGen, cocompactToConwayVector]))

@[simp, grind =]
theorem orbifoldGroupEquivCocompactGroup_handleX (σ : PaperLib.FuchsianSignature)
    (i : Fin σ.orbitGenus) :
    σ.orbifoldGroupEquivCocompactGroup (σ.toConwayOrbifoldSymbol.genHandleX i) =
      σ.canonicalVector.a i :=
  ConwayOrbifoldSymbol.OrbifoldGroup.lift_of (conwayToCocompactGen σ)
    (satisfiesRel_conwayToCocompactGen σ) (.handleX i)

@[simp, grind =]
theorem orbifoldGroupEquivCocompactGroup_handleY (σ : PaperLib.FuchsianSignature)
    (i : Fin σ.orbitGenus) :
    σ.orbifoldGroupEquivCocompactGroup (σ.toConwayOrbifoldSymbol.genHandleY i) =
      σ.canonicalVector.b i :=
  ConwayOrbifoldSymbol.OrbifoldGroup.lift_of (conwayToCocompactGen σ)
    (satisfiesRel_conwayToCocompactGen σ) (.handleY i)

@[simp, grind =]
theorem orbifoldGroupEquivCocompactGroup_cone (σ : PaperLib.FuchsianSignature)
    (j : Fin σ.branchPeriods.length) :
    σ.orbifoldGroupEquivCocompactGroup (σ.toConwayOrbifoldSymbol.genCone j) =
      σ.canonicalVector.c j :=
  ConwayOrbifoldSymbol.OrbifoldGroup.lift_of (conwayToCocompactGen σ)
    (satisfiesRel_conwayToCocompactGen σ) (.cone j)

@[simp, grind =]
theorem orbifoldGroupEquivCocompactGroup_symm_a (σ : PaperLib.FuchsianSignature)
    (i : Fin σ.orbitGenus) :
    σ.orbifoldGroupEquivCocompactGroup.symm (σ.canonicalVector.a i) =
      σ.toConwayOrbifoldSymbol.genHandleX i :=
  CocompactGroup.lift_canonicalVector_a (cocompactToConwayVector σ)
    (satisfiesRel_cocompactToConwayVector σ) i

@[simp, grind =]
theorem orbifoldGroupEquivCocompactGroup_symm_b (σ : PaperLib.FuchsianSignature)
    (i : Fin σ.orbitGenus) :
    σ.orbifoldGroupEquivCocompactGroup.symm (σ.canonicalVector.b i) =
      σ.toConwayOrbifoldSymbol.genHandleY i :=
  CocompactGroup.lift_canonicalVector_b (cocompactToConwayVector σ)
    (satisfiesRel_cocompactToConwayVector σ) i

@[simp, grind =]
theorem orbifoldGroupEquivCocompactGroup_symm_c (σ : PaperLib.FuchsianSignature)
    (j : Fin σ.branchPeriods.length) :
    σ.orbifoldGroupEquivCocompactGroup.symm (σ.canonicalVector.c j) =
      σ.toConwayOrbifoldSymbol.genCone j :=
  CocompactGroup.lift_canonicalVector_c (cocompactToConwayVector σ)
    (satisfiesRel_cocompactToConwayVector σ) j

end FuchsianSignature

/-! ### 2. Dyck isomorphism bridged to `TauCeti.SurfaceGroup.dyckSurfaceGroupEquiv` -/

namespace ConwayOrbifoldSymbol

/-- The one-handle, one-crosscap extended Conway symbol $\circ\times$. -/
abbrev handleCrosscap : ConwayOrbifoldSymbol := ⟨1, 1, 0, 0, [], []⟩

/-- The three-crosscap extended Conway symbol $\times\times\times$. -/
abbrev threeCrosscaps : ConwayOrbifoldSymbol := ⟨0, 3, 0, 0, [], []⟩

/-- Generator assignment sending `handleCrosscap.Gen` to `TauCeti.SurfaceGroup.DyckSurfaceGroup`. -/
def handleCrosscapToDyckGen :
    handleCrosscap.Gen → TauCeti.SurfaceGroup.DyckSurfaceGroup
  | .handleX _ => TauCeti.SurfaceGroup.DyckSurfaceGroup.a⁻¹
  | .handleY _ => TauCeti.SurfaceGroup.DyckSurfaceGroup.b⁻¹
  | .crosscapZ _ => TauCeti.SurfaceGroup.DyckSurfaceGroup.c
  | .boundaryH i => Fin.elim0 i
  | .punctureP j => Fin.elim0 j
  | .cone i => Fin.elim0 i
  | .kalConn i => Fin.elim0 i
  | .kalMirror i _ => Fin.elim0 i

lemma satisfiesRel_handleCrosscapToDyckGen :
    handleCrosscap.SatisfiesRel handleCrosscapToDyckGen := by
  rw [satisfiesRel_iff]
  refine ⟨fun i ↦ Fin.elim0 i, fun i _ ↦ Fin.elim0 i, fun i _ ↦ Fin.elim0 i,
    fun i ↦ Fin.elim0 i, ?_⟩
  rw [globalProd_def]
  simp only [List.ofFn_zero, List.ofFn_succ, List.prod_nil, List.prod_cons, one_mul, mul_one,
    handleCrosscapToDyckGen, commutatorElement_def, inv_inv]
  have hrel := TauCeti.SurfaceGroup.DyckSurfaceGroup.rel
  calc
    TauCeti.SurfaceGroup.DyckSurfaceGroup.c ^ 2 *
        (TauCeti.SurfaceGroup.DyckSurfaceGroup.a⁻¹ *
          TauCeti.SurfaceGroup.DyckSurfaceGroup.b⁻¹ *
          TauCeti.SurfaceGroup.DyckSurfaceGroup.a *
          TauCeti.SurfaceGroup.DyckSurfaceGroup.b)
        = (TauCeti.SurfaceGroup.DyckSurfaceGroup.c ^ 2) *
            (TauCeti.SurfaceGroup.DyckSurfaceGroup.a⁻¹ *
              TauCeti.SurfaceGroup.DyckSurfaceGroup.b⁻¹ *
              TauCeti.SurfaceGroup.DyckSurfaceGroup.a *
              TauCeti.SurfaceGroup.DyckSurfaceGroup.b *
              TauCeti.SurfaceGroup.DyckSurfaceGroup.c ^ 2) *
            (TauCeti.SurfaceGroup.DyckSurfaceGroup.c ^ 2)⁻¹ := by group
    _ = 1 := by rw [hrel]; group

lemma handleCrosscap_dyck_rel :
    (handleCrosscap.genHandleX 0)⁻¹⁻¹ * (handleCrosscap.genHandleY 0)⁻¹⁻¹ *
        (handleCrosscap.genHandleX 0)⁻¹ * (handleCrosscap.genHandleY 0)⁻¹ *
        handleCrosscap.genCrosscapZ 0 ^ 2 = 1 := by
  have hglob := handleCrosscap.globalProd_canonicalGen
  rw [globalProd_def] at hglob
  simp only [List.ofFn_zero, List.ofFn_succ, List.prod_nil, List.prod_cons, one_mul, mul_one,
    canonicalGen_crosscapZ, canonicalGen_handleX, canonicalGen_handleY,
    commutatorElement_def] at hglob
  rw [inv_inv, inv_inv]
  calc
    handleCrosscap.genHandleX 0 * handleCrosscap.genHandleY 0 *
        (handleCrosscap.genHandleX 0)⁻¹ * (handleCrosscap.genHandleY 0)⁻¹ *
        handleCrosscap.genCrosscapZ 0 ^ 2
        = (handleCrosscap.genCrosscapZ 0 ^ 2)⁻¹ *
            (handleCrosscap.genCrosscapZ 0 ^ 2 *
              (handleCrosscap.genHandleX 0 * handleCrosscap.genHandleY 0 *
                (handleCrosscap.genHandleX 0)⁻¹ * (handleCrosscap.genHandleY 0)⁻¹)) *
            (handleCrosscap.genCrosscapZ 0 ^ 2) := by group
    _ = 1 := by rw [hglob]; group

/-- Canonical group isomorphism between the one-handle, one-crosscap orbifold group
`handleCrosscap.OrbifoldGroup` and `TauCeti.SurfaceGroup.DyckSurfaceGroup`. -/
def handleCrosscapEquivDyck :
    handleCrosscap.OrbifoldGroup ≃* TauCeti.SurfaceGroup.DyckSurfaceGroup :=
  MonoidHom.toMulEquiv
    (OrbifoldGroup.lift handleCrosscapToDyckGen satisfiesRel_handleCrosscapToDyckGen)
    (TauCeti.SurfaceGroup.DyckSurfaceGroup.lift
      (handleCrosscap.genHandleX 0)⁻¹ (handleCrosscap.genHandleY 0)⁻¹
      (handleCrosscap.genCrosscapZ 0) handleCrosscap_dyck_rel)
    (OrbifoldGroup.hom_ext fun g ↦ by
      cases g with
      | handleX i => fin_cases i; simp [handleCrosscapToDyckGen, genHandleX]
      | handleY i => fin_cases i; simp [handleCrosscapToDyckGen, genHandleY]
      | crosscapZ i => fin_cases i; simp [handleCrosscapToDyckGen, genCrosscapZ]
      | boundaryH i => exact Fin.elim0 i
      | punctureP j => exact Fin.elim0 j
      | cone i => exact Fin.elim0 i
      | kalConn i => exact Fin.elim0 i
      | kalMirror i _ => exact Fin.elim0 i)
    (TauCeti.SurfaceGroup.DyckSurfaceGroup.hom_ext
      (by simp [handleCrosscapToDyckGen, genHandleX])
      (by simp [handleCrosscapToDyckGen, genHandleY])
      (by simp [handleCrosscapToDyckGen, genCrosscapZ]))

/-- Generator assignment sending `threeCrosscaps.Gen` to `TauCeti.SurfaceGroup.Nonorientable 3 0`.
-/
def threeCrosscapsToNonorientableGen :
    threeCrosscaps.Gen → TauCeti.SurfaceGroup.Nonorientable 3 0
  | .handleX i => Fin.elim0 i
  | .handleY i => Fin.elim0 i
  | .crosscapZ i => TauCeti.SurfaceGroup.Nonorientable.c 3 0 i
  | .boundaryH i => Fin.elim0 i
  | .punctureP j => Fin.elim0 j
  | .cone i => Fin.elim0 i
  | .kalConn i => Fin.elim0 i
  | .kalMirror i _ => Fin.elim0 i

lemma satisfiesRel_threeCrosscapsToNonorientableGen :
    threeCrosscaps.SatisfiesRel threeCrosscapsToNonorientableGen := by
  rw [satisfiesRel_iff]
  refine ⟨fun i ↦ Fin.elim0 i, fun i _ ↦ Fin.elim0 i, fun i _ ↦ Fin.elim0 i,
    fun i ↦ Fin.elim0 i, ?_⟩
  rw [globalProd_def]
  simp only [List.ofFn_zero, List.prod_nil, one_mul, mul_one, threeCrosscapsToNonorientableGen]
  have hrel := TauCeti.SurfaceGroup.Nonorientable.nonorientableWord_c_peripheral 3 0
  rw [TauCeti.SurfaceGroup.nonorientableWord_def, List.ofFn_zero, List.prod_nil, mul_one] at hrel
  exact hrel

lemma threeCrosscaps_nonorientable_rel :
    TauCeti.SurfaceGroup.nonorientableWord (fun i ↦ threeCrosscaps.genCrosscapZ i) Fin.elim0 =
      1 := by
  rw [TauCeti.SurfaceGroup.nonorientableWord_def, List.ofFn_zero, List.prod_nil, mul_one]
  have hglob := threeCrosscaps.globalProd_canonicalGen
  rw [globalProd_def] at hglob
  simp only [List.ofFn_zero, List.prod_nil, one_mul, mul_one, canonicalGen_crosscapZ] at hglob
  exact hglob

/-- Canonical group isomorphism between the three-crosscap orbifold group
`threeCrosscaps.OrbifoldGroup` and `TauCeti.SurfaceGroup.Nonorientable 3 0`. -/
def threeCrosscapsEquivNonorientable :
    threeCrosscaps.OrbifoldGroup ≃* TauCeti.SurfaceGroup.Nonorientable 3 0 :=
  MonoidHom.toMulEquiv
    (OrbifoldGroup.lift threeCrosscapsToNonorientableGen
      satisfiesRel_threeCrosscapsToNonorientableGen)
    (TauCeti.SurfaceGroup.Nonorientable.lift (fun i ↦ threeCrosscaps.genCrosscapZ i) Fin.elim0
      threeCrosscaps_nonorientable_rel)
    (OrbifoldGroup.hom_ext fun g ↦ by
      cases g with
      | handleX i => exact Fin.elim0 i
      | handleY i => exact Fin.elim0 i
      | crosscapZ i => simp [threeCrosscapsToNonorientableGen, genCrosscapZ]
      | boundaryH i => exact Fin.elim0 i
      | punctureP j => exact Fin.elim0 j
      | cone i => exact Fin.elim0 i
      | kalConn i => exact Fin.elim0 i
      | kalMirror i _ => exact Fin.elim0 i)
    (TauCeti.SurfaceGroup.Nonorientable.hom_ext
      (fun i ↦ by simp [threeCrosscapsToNonorientableGen, genCrosscapZ])
      (fun j ↦ Fin.elim0 j))

/-- **Dyck equivalence for extended Conway orbifold groups**:
$\pi_1^{\mathrm{orb}}(\circ\times) \simeq^* \pi_1^{\mathrm{orb}}(\times\times\times)$,
obtained by bridging to `TauCeti.SurfaceGroup.dyckSurfaceGroupEquiv`. -/
def dyckOrbifoldGroupEquiv :
    (⟨1, 1, 0, 0, [], []⟩ : ConwayOrbifoldSymbol).OrbifoldGroup ≃*
      (⟨0, 3, 0, 0, [], []⟩ : ConwayOrbifoldSymbol).OrbifoldGroup :=
  handleCrosscapEquivDyck.trans
    (TauCeti.SurfaceGroup.dyckSurfaceGroupEquiv.trans threeCrosscapsEquivNonorientable.symm)

@[simp]
theorem dyckOrbifoldGroupEquiv_genHandleX :
    dyckOrbifoldGroupEquiv (handleCrosscap.genHandleX 0) =
      (threeCrosscaps.genCrosscapZ 1)⁻¹ * (threeCrosscaps.genCrosscapZ 0)⁻¹ := by
  simp [dyckOrbifoldGroupEquiv, handleCrosscapEquivDyck, threeCrosscapsEquivNonorientable,
    handleCrosscapToDyckGen, genHandleX, TauCeti.SurfaceGroup.dyckSurfaceGroupEquiv_a]

@[simp]
theorem dyckOrbifoldGroupEquiv_genHandleY :
    dyckOrbifoldGroupEquiv (handleCrosscap.genHandleY 0) =
      threeCrosscaps.genCrosscapZ 0 *
        (threeCrosscaps.genCrosscapZ 1 *
          (threeCrosscaps.genCrosscapZ 2 * threeCrosscaps.genCrosscapZ 0)) := by
  simp [dyckOrbifoldGroupEquiv, handleCrosscapEquivDyck, threeCrosscapsEquivNonorientable,
    handleCrosscapToDyckGen, genHandleY, TauCeti.SurfaceGroup.dyckSurfaceGroupEquiv_b]

@[simp]
theorem dyckOrbifoldGroupEquiv_genCrosscapZ :
    dyckOrbifoldGroupEquiv (handleCrosscap.genCrosscapZ 0) =
      threeCrosscaps.genCrosscapZ 0 * threeCrosscaps.genCrosscapZ 1 *
        threeCrosscaps.genCrosscapZ 2 := by
  simp [dyckOrbifoldGroupEquiv, handleCrosscapEquivDyck, threeCrosscapsEquivNonorientable,
    handleCrosscapToDyckGen, genCrosscapZ, TauCeti.SurfaceGroup.dyckSurfaceGroupEquiv_c]

/-! ### 3. Regular-locus quotient presentation for mirror-free symbols -/

/-- Set of cone-power elements $\{P_{p + i}^{A_i} \mid i < r\}$ inside
`σ.conesToPunctures.OrbifoldGroup`, whose normal closure yields `σ.OrbifoldGroup` when $\sigma$ is
mirror-free. -/
def regularConePowerSet (σ : ConwayOrbifoldSymbol) : Set σ.conesToPunctures.OrbifoldGroup :=
  Set.range fun i : Fin σ.coneOrders.length ↦
    (σ.conesToPunctures.genPunctureP (Fin.natAdd σ.punctures i)) ^ σ.coneOrders[i]

/-- Definitional unfolding of `ConwayOrbifoldSymbol.regularConePowerSet`. -/
lemma regularConePowerSet_def (σ : ConwayOrbifoldSymbol) :
    σ.regularConePowerSet =
      Set.range fun i : Fin σ.coneOrders.length ↦
        (σ.conesToPunctures.genPunctureP (Fin.natAdd σ.punctures i)) ^ σ.coneOrders[i] := by
  rw [regularConePowerSet]

private lemma list_ofFn_addCases {α : Type*} [Monoid α] {m n : ℕ}
    (f : Fin m → α) (g : Fin n → α) :
    (List.ofFn (Fin.addCases f g)).prod = (List.ofFn f).prod * (List.ofFn g).prod := by
  rw [List.ofFn_add, List.prod_append]
  congr 1
  · congr 1; rw [List.ofFn_inj]; funext i; exact Fin.addCases_left i
  · congr 1; rw [List.ofFn_inj]; funext j; exact Fin.addCases_right j

private lemma list_ofFn_conj_prod {G : Type*} [Group G] {n : ℕ} (u : G) (f : Fin n → G) :
    (List.ofFn fun i : Fin n ↦ u⁻¹ * f i * u).prod = u⁻¹ * (List.ofFn f).prod * u := by
  have h := (map_list_prod (MulAut.conj u⁻¹) (List.ofFn f)).symm
  simpa only [MulAut.conj_apply, inv_inv, List.map_ofFn, Function.comp_def, mul_assoc] using h

private lemma kalConn_prod_eq_one_of_nil {G : Type*} [Group G] (σ : ConwayOrbifoldSymbol)
    (hkal : σ.kaleidoscopes = []) (f : Fin σ.kaleidoscopes.length → G) :
    (List.ofFn f).prod = 1 := by
  have hnil : List.ofFn f = [] := by
    rw [List.ofFn_eq_nil_iff]; simp [hkal]
  rw [hnil, List.prod_nil]

/-- Ordered product $(\prod_i H_i)(\prod_j P_j)$ of boundary and puncture generators in
`σ.OrbifoldGroup`, conjugating extra punctures of `σ.conesToPunctures` to the cone generators. -/
def regularBoundaryPunctureProd (σ : ConwayOrbifoldSymbol) : σ.OrbifoldGroup :=
  (List.ofFn fun i : Fin σ.boundaries ↦ σ.genBoundaryH i).prod *
    (List.ofFn fun j : Fin σ.punctures ↦ σ.genPunctureP j).prod

/-- Generator assignment sending `σ.conesToPunctures.Gen` to `σ.OrbifoldGroup` by mapping the extra
puncture generators to conjugates of the cone generators by `regularBoundaryPunctureProd σ`. -/
def regularToOrbifoldGen (σ : ConwayOrbifoldSymbol) :
    σ.conesToPunctures.Gen → σ.OrbifoldGroup
  | .handleX i => σ.genHandleX i
  | .handleY i => σ.genHandleY i
  | .crosscapZ i => σ.genCrosscapZ i
  | .boundaryH i => σ.genBoundaryH i
  | .punctureP j =>
      Fin.addCases (m := σ.punctures) (n := σ.coneOrders.length)
        (fun j₁ ↦ σ.genPunctureP j₁)
        (fun j₂ ↦ (regularBoundaryPunctureProd σ)⁻¹ * σ.genCone j₂ *
          regularBoundaryPunctureProd σ)
        j
  | .cone i => Fin.elim0 i
  | .kalConn i => σ.genKalConn i
  | .kalMirror i j => σ.genKalMirror i j

private lemma regularToOrbifoldGen_punctureP_castAdd (σ : ConwayOrbifoldSymbol)
    (j : Fin σ.punctures) :
    regularToOrbifoldGen σ (.punctureP (Fin.castAdd σ.coneOrders.length j)) =
      σ.genPunctureP j := by
  dsimp only [regularToOrbifoldGen]
  exact Fin.addCases_left (m := σ.punctures) (n := σ.coneOrders.length)
    (motive := fun _ ↦ σ.OrbifoldGroup) j

private lemma regularToOrbifoldGen_punctureP_natAdd (σ : ConwayOrbifoldSymbol)
    (i : Fin σ.coneOrders.length) :
    regularToOrbifoldGen σ (.punctureP (Fin.natAdd σ.punctures i)) =
      (regularBoundaryPunctureProd σ)⁻¹ * σ.genCone i * regularBoundaryPunctureProd σ := by
  dsimp only [regularToOrbifoldGen]
  exact Fin.addCases_right (m := σ.punctures) (n := σ.coneOrders.length)
    (motive := fun _ ↦ σ.OrbifoldGroup) i

lemma satisfiesRel_regularToOrbifoldGen (σ : ConwayOrbifoldSymbol)
    (hkal : σ.kaleidoscopes = []) :
    σ.conesToPunctures.SatisfiesRel (regularToOrbifoldGen σ) := by
  rw [satisfiesRel_iff]
  refine ⟨fun i ↦ Fin.elim0 i, fun i _ ↦ Fin.elim0 (Fin.cast (by simp [hkal]) i),
    fun i _ ↦ Fin.elim0 (Fin.cast (by simp [hkal]) i),
    fun i ↦ Fin.elim0 (Fin.cast (by simp [hkal]) i), ?_⟩
  rw [globalProd_def]
  simp only [conesToPunctures_def, List.length_nil, List.ofFn_zero, List.prod_nil, one_mul,
    regularToOrbifoldGen, list_ofFn_addCases, list_ofFn_conj_prod]
  rw [kalConn_prod_eq_one_of_nil σ hkal, mul_one]
  have hglob := σ.globalProd_canonicalGen
  rw [globalProd_def] at hglob
  simp only [canonicalGen_cone, canonicalGen_boundaryH, canonicalGen_punctureP,
    canonicalGen_kalConn, canonicalGen_crosscapZ, canonicalGen_handleX,
    canonicalGen_handleY] at hglob
  rw [kalConn_prod_eq_one_of_nil σ hkal, mul_one] at hglob
  have hconj :
      (List.ofFn fun i : Fin σ.boundaries ↦ σ.genBoundaryH i).prod *
          ((List.ofFn fun j : Fin σ.punctures ↦ σ.genPunctureP j).prod *
            ((regularBoundaryPunctureProd σ)⁻¹ * (List.ofFn σ.genCone).prod *
              regularBoundaryPunctureProd σ)) =
        (List.ofFn σ.genCone).prod *
          (List.ofFn fun i : Fin σ.boundaries ↦ σ.genBoundaryH i).prod *
          (List.ofFn fun j : Fin σ.punctures ↦ σ.genPunctureP j).prod := by
    simp only [regularBoundaryPunctureProd]; group
  have hconj' :
      (List.ofFn fun i : Fin σ.boundaries ↦ σ.genBoundaryH i).prod *
          ((List.ofFn fun j : Fin σ.punctures ↦ σ.genPunctureP j).prod *
            ((regularBoundaryPunctureProd σ)⁻¹ * (List.ofFn σ.genCone).prod *
              regularBoundaryPunctureProd σ)) *
          (List.ofFn fun i : Fin σ.crosscaps ↦ σ.genCrosscapZ i ^ 2).prod *
          (List.ofFn fun i : Fin σ.handles ↦ ⁅σ.genHandleX i, σ.genHandleY i⁆).prod =
        (List.ofFn σ.genCone).prod *
          (List.ofFn fun i : Fin σ.boundaries ↦ σ.genBoundaryH i).prod *
          (List.ofFn fun j : Fin σ.punctures ↦ σ.genPunctureP j).prod *
          (List.ofFn fun i : Fin σ.crosscaps ↦ σ.genCrosscapZ i ^ 2).prod *
          (List.ofFn fun i : Fin σ.handles ↦ ⁅σ.genHandleX i, σ.genHandleY i⁆).prod := by
    rw [hconj]
  simpa [mul_assoc] using hconj'.trans hglob

/-- Canonical quotient homomorphism `σ.conesToPunctures.OrbifoldGroup →* σ.OrbifoldGroup` sending
the punctured-cone peripheral generators to conjugates of the cone generators of `σ` when `σ` has
no mirror boundaries. -/
def regularToOrbifoldHom (σ : ConwayOrbifoldSymbol) (hkal : σ.kaleidoscopes = []) :
    σ.conesToPunctures.OrbifoldGroup →* σ.OrbifoldGroup :=
  OrbifoldGroup.lift (regularToOrbifoldGen σ) (satisfiesRel_regularToOrbifoldGen σ hkal)

lemma regularToOrbifoldHom_ker_le (σ : ConwayOrbifoldSymbol)
    (hkal : σ.kaleidoscopes = []) :
    Subgroup.normalClosure σ.regularConePowerSet ≤ (regularToOrbifoldHom σ hkal).ker := by
  refine Subgroup.normalClosure_le_normal ?_
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow]
  change (regularToOrbifoldHom σ hkal
    (σ.conesToPunctures.genPunctureP (Fin.natAdd σ.punctures i))) ^ σ.coneOrders[i] = 1
  simp only [regularToOrbifoldHom, genPunctureP, OrbifoldGroup.lift_of,
    regularToOrbifoldGen_punctureP_natAdd]
  have hpow : ((regularBoundaryPunctureProd σ)⁻¹ * σ.genCone i *
      regularBoundaryPunctureProd σ) ^ σ.coneOrders[i] =
      (regularBoundaryPunctureProd σ)⁻¹ * (σ.genCone i ^ σ.coneOrders[i]) *
        regularBoundaryPunctureProd σ := by
    simpa [MulAut.conj_apply] using
      (map_pow (MulAut.conj (regularBoundaryPunctureProd σ)⁻¹)
        (σ.genCone i) σ.coneOrders[i]).symm
  rw [hpow, Fin.getElem_fin, σ.genCone_pow i]
  group

/-- Image in `σ.conesToPunctures.OrbifoldGroup ⧸ Subgroup.normalClosure σ.regularConePowerSet` of
the ordered product of original boundary and puncture generators of `σ`. -/
def regularQuotientProd (σ : ConwayOrbifoldSymbol) :
    σ.conesToPunctures.OrbifoldGroup ⧸ Subgroup.normalClosure σ.regularConePowerSet :=
  QuotientGroup.mk' (Subgroup.normalClosure σ.regularConePowerSet)
    ((List.ofFn fun i : Fin σ.boundaries ↦ σ.conesToPunctures.genBoundaryH i).prod *
      (List.ofFn fun j : Fin σ.punctures ↦
        σ.conesToPunctures.genPunctureP (Fin.castAdd σ.coneOrders.length j)).prod)

/-- Generator assignment sending `σ.Gen` to the cone-power quotient of
`σ.conesToPunctures.OrbifoldGroup`. -/
def orbifoldToRegularQuotientGen (σ : ConwayOrbifoldSymbol) :
    Gen σ →
      σ.conesToPunctures.OrbifoldGroup ⧸ Subgroup.normalClosure σ.regularConePowerSet
  | .handleX i => QuotientGroup.mk (σ.conesToPunctures.genHandleX i)
  | .handleY i => QuotientGroup.mk (σ.conesToPunctures.genHandleY i)
  | .crosscapZ i => QuotientGroup.mk (σ.conesToPunctures.genCrosscapZ i)
  | .boundaryH i => QuotientGroup.mk (σ.conesToPunctures.genBoundaryH i)
  | .punctureP j =>
      QuotientGroup.mk (σ.conesToPunctures.genPunctureP (Fin.castAdd σ.coneOrders.length j))
  | .cone i =>
      regularQuotientProd σ *
        QuotientGroup.mk (σ.conesToPunctures.genPunctureP (Fin.natAdd σ.punctures i)) *
        (regularQuotientProd σ)⁻¹
  | .kalConn i => QuotientGroup.mk (σ.conesToPunctures.genKalConn i)
  | .kalMirror i j => QuotientGroup.mk (σ.conesToPunctures.genKalMirror i j)

lemma satisfiesRel_orbifoldToRegularQuotientGen (σ : ConwayOrbifoldSymbol)
    (hkal : σ.kaleidoscopes = []) :
    σ.SatisfiesRel (orbifoldToRegularQuotientGen σ) := by
  let N := Subgroup.normalClosure σ.regularConePowerSet
  rw [satisfiesRel_iff]
  refine ⟨fun i ↦ ?_, fun i _ ↦ Fin.elim0 (Fin.cast (by simp [hkal]) i),
    fun i _ ↦ Fin.elim0 (Fin.cast (by simp [hkal]) i),
    fun i ↦ Fin.elim0 (Fin.cast (by simp [hkal]) i), ?_⟩
  · dsimp only [orbifoldToRegularQuotientGen]
    have hpow :
        (regularQuotientProd σ *
          (QuotientGroup.mk (σ.conesToPunctures.genPunctureP (Fin.natAdd σ.punctures i)) :
            σ.conesToPunctures.OrbifoldGroup ⧸ N) * (regularQuotientProd σ)⁻¹) ^
            σ.coneOrders[i] =
        regularQuotientProd σ *
          ((QuotientGroup.mk (σ.conesToPunctures.genPunctureP (Fin.natAdd σ.punctures i)) :
            σ.conesToPunctures.OrbifoldGroup ⧸ N) ^ σ.coneOrders[i]) *
          (regularQuotientProd σ)⁻¹ := by
      simpa only [MulAut.conj_apply, mul_assoc] using
        (map_pow (MulAut.conj (regularQuotientProd σ))
          (QuotientGroup.mk (σ.conesToPunctures.genPunctureP (Fin.natAdd σ.punctures i)) :
            σ.conesToPunctures.OrbifoldGroup ⧸ N) σ.coneOrders[i]).symm
    have hone :
        ((QuotientGroup.mk (σ.conesToPunctures.genPunctureP (Fin.natAdd σ.punctures i)) :
            σ.conesToPunctures.OrbifoldGroup ⧸ N) ^ σ.coneOrders[i]) = 1 := by
      rw [← QuotientGroup.mk_pow]
      exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨i, rfl⟩)
    rw [hpow, hone]; group
  · rw [globalProd_def]
    dsimp only [orbifoldToRegularQuotientGen]
    rw [kalConn_prod_eq_one_of_nil σ hkal, mul_one]
    have hconj_list :
        (List.ofFn fun i : Fin σ.coneOrders.length ↦
            regularQuotientProd σ *
              (QuotientGroup.mk (σ.conesToPunctures.genPunctureP (Fin.natAdd σ.punctures i)) :
                σ.conesToPunctures.OrbifoldGroup ⧸ N) *
              (regularQuotientProd σ)⁻¹).prod =
          regularQuotientProd σ *
            (List.ofFn fun i : Fin σ.coneOrders.length ↦
              (QuotientGroup.mk (σ.conesToPunctures.genPunctureP (Fin.natAdd σ.punctures i)) :
                σ.conesToPunctures.OrbifoldGroup ⧸ N)).prod *
            (regularQuotientProd σ)⁻¹ := by
      simpa only [MulAut.conj_apply, List.map_ofFn, Function.comp_def, mul_assoc] using
        (map_list_prod (MulAut.conj (regularQuotientProd σ))
          (List.ofFn fun i : Fin σ.coneOrders.length ↦
            (QuotientGroup.mk (σ.conesToPunctures.genPunctureP (Fin.natAdd σ.punctures i)) :
              σ.conesToPunctures.OrbifoldGroup ⧸ N))).symm
    rw [hconj_list]
    have hmk := congrArg (QuotientGroup.mk' N) σ.conesToPunctures.globalProd_canonicalGen
    rw [map_one, globalProd_def, map_mul, map_mul, map_mul, map_mul, map_mul] at hmk
    have hc_nil :
        (List.ofFn fun i : Fin σ.conesToPunctures.coneOrders.length ↦
          σ.conesToPunctures.canonicalGen (.cone i)).prod = 1 := by
      rw [List.ofFn_eq_nil_iff.mpr (by simp [conesToPunctures_def]), List.prod_nil]
    have hk_nil :
        (List.ofFn fun i : Fin σ.conesToPunctures.kaleidoscopes.length ↦
          σ.conesToPunctures.canonicalGen (.kalConn i)).prod = 1 := by
      rw [List.ofFn_eq_nil_iff.mpr (by simp [conesToPunctures_def, hkal]), List.prod_nil]
    rw [hc_nil, hk_nil, map_one, one_mul, mul_one] at hmk
    simp only [canonicalGen_boundaryH, canonicalGen_punctureP, canonicalGen_crosscapZ,
      canonicalGen_handleX, canonicalGen_handleY] at hmk
    have hsplit :
        (List.ofFn fun j : Fin (σ.punctures + σ.coneOrders.length) ↦
            σ.conesToPunctures.genPunctureP j).prod =
          (List.ofFn fun j : Fin σ.punctures ↦
              σ.conesToPunctures.genPunctureP (Fin.castAdd σ.coneOrders.length j)).prod *
            (List.ofFn fun i : Fin σ.coneOrders.length ↦
              σ.conesToPunctures.genPunctureP (Fin.natAdd σ.punctures i)).prod := by
      rw [← list_ofFn_addCases]
      congr 1; rw [List.ofFn_inj]; funext j
      refine Fin.addCases (m := σ.punctures) (n := σ.coneOrders.length)
        (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
      · rw [Fin.addCases_left]
      · rw [Fin.addCases_right]
    change (QuotientGroup.mk' N) (List.ofFn fun i ↦ σ.conesToPunctures.genBoundaryH i).prod *
        (QuotientGroup.mk' N)
          (List.ofFn fun j : Fin (σ.punctures + σ.coneOrders.length) ↦
            σ.conesToPunctures.genPunctureP j).prod *
        (QuotientGroup.mk' N) (List.ofFn fun i ↦ σ.conesToPunctures.genCrosscapZ i ^ 2).prod *
        (QuotientGroup.mk' N)
          (List.ofFn fun i ↦
            ⁅σ.conesToPunctures.genHandleX i, σ.conesToPunctures.genHandleY i⁆).prod =
      1 at hmk
    rw [hsplit, map_mul] at hmk
    simp only [map_list_prod, List.map_ofFn, Function.comp_def, map_pow, map_commutatorElement,
      QuotientGroup.mk'_apply] at hmk
    have hbp :
        regularQuotientProd σ =
          (List.ofFn fun i : Fin σ.boundaries ↦
            (QuotientGroup.mk (σ.conesToPunctures.genBoundaryH i) :
              σ.conesToPunctures.OrbifoldGroup ⧸ N)).prod *
            (List.ofFn fun j : Fin σ.punctures ↦
              (QuotientGroup.mk (σ.conesToPunctures.genPunctureP
                  (Fin.castAdd σ.coneOrders.length j)) :
                σ.conesToPunctures.OrbifoldGroup ⧸ N)).prod := by
      simp only [regularQuotientProd, map_mul, map_list_prod, List.map_ofFn, Function.comp_def,
        QuotientGroup.mk'_apply]
      rfl
    have hcancel :
        regularQuotientProd σ *
          (List.ofFn fun i : Fin σ.coneOrders.length ↦
            (QuotientGroup.mk (σ.conesToPunctures.genPunctureP (Fin.natAdd σ.punctures i)) :
              σ.conesToPunctures.OrbifoldGroup ⧸ N)).prod *
          (regularQuotientProd σ)⁻¹ *
          (List.ofFn fun i : Fin σ.boundaries ↦
            (QuotientGroup.mk (σ.conesToPunctures.genBoundaryH i) :
              σ.conesToPunctures.OrbifoldGroup ⧸ N)).prod *
          (List.ofFn fun j : Fin σ.punctures ↦
            (QuotientGroup.mk (σ.conesToPunctures.genPunctureP
                (Fin.castAdd σ.coneOrders.length j)) :
              σ.conesToPunctures.OrbifoldGroup ⧸ N)).prod =
        regularQuotientProd σ *
          (List.ofFn fun i : Fin σ.coneOrders.length ↦
            (QuotientGroup.mk (σ.conesToPunctures.genPunctureP (Fin.natAdd σ.punctures i)) :
              σ.conesToPunctures.OrbifoldGroup ⧸ N)).prod := by
      rw [mul_assoc (regularQuotientProd σ * _ * _), ← hbp]; group
    rw [hcancel, hbp]
    simpa [mul_assoc] using hmk

/-- **Regular-locus quotient presentation**: for any mirror-free extended Conway $2$-orbifold
symbol (`σ.kaleidoscopes = []`), `σ.OrbifoldGroup` is canonically isomorphic to the quotient of
`σ.conesToPunctures.OrbifoldGroup` ($\pi_1(O_0)$) by the normal closure of the cone-power elements
$P_{p + i}^{A_i}$. -/
def mirrorFreeRegularQuotientEquiv (σ : ConwayOrbifoldSymbol) (hkal : σ.kaleidoscopes = []) :
    σ.OrbifoldGroup ≃*
      (σ.conesToPunctures.OrbifoldGroup ⧸ Subgroup.normalClosure σ.regularConePowerSet) :=
  MonoidHom.toMulEquiv
    (OrbifoldGroup.lift (orbifoldToRegularQuotientGen σ)
      (satisfiesRel_orbifoldToRegularQuotientGen σ hkal))
    (QuotientGroup.lift (Subgroup.normalClosure σ.regularConePowerSet)
      (regularToOrbifoldHom σ hkal) (regularToOrbifoldHom_ker_le σ hkal))
    (OrbifoldGroup.hom_ext fun g ↦ by
      have hbp_map :
          QuotientGroup.lift (Subgroup.normalClosure σ.regularConePowerSet)
            (regularToOrbifoldHom σ hkal) (regularToOrbifoldHom_ker_le σ hkal)
            (regularQuotientProd σ) = regularBoundaryPunctureProd σ := by
        simp only [regularQuotientProd, QuotientGroup.mk'_apply, QuotientGroup.lift_mk,
          map_mul, map_list_prod, List.map_ofFn, Function.comp_def, regularToOrbifoldHom,
          genBoundaryH, genPunctureP, OrbifoldGroup.lift_of, regularToOrbifoldGen,
          regularBoundaryPunctureProd]
        congr 2; ext j; simp [Fin.addCases_left]
      cases g with
      | handleX i =>
        simp [canonicalGen_handleX, genHandleX, regularToOrbifoldHom, orbifoldToRegularQuotientGen,
          regularToOrbifoldGen]
      | handleY i =>
        simp [canonicalGen_handleY, genHandleY, regularToOrbifoldHom, orbifoldToRegularQuotientGen,
          regularToOrbifoldGen]
      | crosscapZ i =>
        simp [canonicalGen_crosscapZ, genCrosscapZ, regularToOrbifoldHom,
          orbifoldToRegularQuotientGen, regularToOrbifoldGen]
      | boundaryH i =>
        simp [canonicalGen_boundaryH, genBoundaryH, regularToOrbifoldHom,
          orbifoldToRegularQuotientGen, regularToOrbifoldGen]
      | punctureP j =>
        simp [canonicalGen_punctureP, genPunctureP, regularToOrbifoldHom,
          orbifoldToRegularQuotientGen, regularToOrbifoldGen, Fin.addCases_left]
      | cone i =>
        rw [MonoidHom.comp_apply, MonoidHom.id_apply, OrbifoldGroup.lift_canonicalGen]
        dsimp only [orbifoldToRegularQuotientGen]
        rw [map_mul, map_mul, map_inv, hbp_map, QuotientGroup.lift_mk]
        dsimp only [regularToOrbifoldHom, genPunctureP]
        rw [OrbifoldGroup.lift_of, regularToOrbifoldGen_punctureP_natAdd, canonicalGen_cone]
        group
      | kalConn i => exact Fin.elim0 (Fin.cast (by simp [hkal]) i)
      | kalMirror i _ => exact Fin.elim0 (Fin.cast (by simp [hkal]) i))
    (QuotientGroup.monoidHom_ext _ (OrbifoldGroup.hom_ext fun g ↦ by
      have hbp_map :
          OrbifoldGroup.lift (orbifoldToRegularQuotientGen σ)
            (satisfiesRel_orbifoldToRegularQuotientGen σ hkal)
            (regularBoundaryPunctureProd σ) = regularQuotientProd σ := by
        simp only [regularBoundaryPunctureProd, map_mul, map_list_prod, List.map_ofFn,
          Function.comp_def, genBoundaryH, genPunctureP, OrbifoldGroup.lift_of,
          orbifoldToRegularQuotientGen, regularQuotientProd, QuotientGroup.mk'_apply]
      cases g with
      | handleX i =>
        simp [canonicalGen_handleX, genHandleX, regularToOrbifoldHom, regularToOrbifoldGen,
          orbifoldToRegularQuotientGen]
      | handleY i =>
        simp [canonicalGen_handleY, genHandleY, regularToOrbifoldHom, regularToOrbifoldGen,
          orbifoldToRegularQuotientGen]
      | crosscapZ i =>
        simp [canonicalGen_crosscapZ, genCrosscapZ, regularToOrbifoldHom, regularToOrbifoldGen,
          orbifoldToRegularQuotientGen]
      | boundaryH i =>
        simp [canonicalGen_boundaryH, genBoundaryH, regularToOrbifoldHom, regularToOrbifoldGen,
          orbifoldToRegularQuotientGen]
      | punctureP j =>
        change Fin (σ.punctures + σ.coneOrders.length) at j
        refine Fin.addCases (m := σ.punctures) (n := σ.coneOrders.length)
          (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
        · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply,
            MonoidHom.id_apply, QuotientGroup.mk'_apply, QuotientGroup.lift_mk]
          dsimp only [regularToOrbifoldHom]
          rw [OrbifoldGroup.lift_canonicalGen, regularToOrbifoldGen_punctureP_castAdd,
            ← canonicalGen_punctureP, OrbifoldGroup.lift_canonicalGen]
          rfl
        · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply,
            MonoidHom.id_apply, QuotientGroup.mk'_apply, QuotientGroup.lift_mk]
          dsimp only [regularToOrbifoldHom]
          rw [OrbifoldGroup.lift_canonicalGen, regularToOrbifoldGen_punctureP_natAdd, map_mul,
            map_mul, map_inv, hbp_map, ← canonicalGen_cone, OrbifoldGroup.lift_canonicalGen]
          dsimp only [orbifoldToRegularQuotientGen]
          change (regularQuotientProd σ)⁻¹ *
              (regularQuotientProd σ *
                QuotientGroup.mk (σ.conesToPunctures.genPunctureP (Fin.natAdd σ.punctures j₂)) *
                (regularQuotientProd σ)⁻¹) * regularQuotientProd σ =
            QuotientGroup.mk (σ.conesToPunctures.genPunctureP (Fin.natAdd σ.punctures j₂))
          group
      | cone i => exact Fin.elim0 i
      | kalConn i => exact Fin.elim0 (Fin.cast (by simp [hkal]) i)
      | kalMirror i _ => exact Fin.elim0 (Fin.cast (by simp [hkal]) i)))

@[simp]
theorem mirrorFreeRegularQuotientEquiv_genHandleX (σ : ConwayOrbifoldSymbol)
    (hkal : σ.kaleidoscopes = []) (i : Fin σ.handles) :
    σ.mirrorFreeRegularQuotientEquiv hkal (σ.genHandleX i) =
      QuotientGroup.mk (σ.conesToPunctures.genHandleX i) :=
  OrbifoldGroup.lift_of (orbifoldToRegularQuotientGen σ)
    (satisfiesRel_orbifoldToRegularQuotientGen σ hkal) (.handleX i)

@[simp]
theorem mirrorFreeRegularQuotientEquiv_genHandleY (σ : ConwayOrbifoldSymbol)
    (hkal : σ.kaleidoscopes = []) (i : Fin σ.handles) :
    σ.mirrorFreeRegularQuotientEquiv hkal (σ.genHandleY i) =
      QuotientGroup.mk (σ.conesToPunctures.genHandleY i) :=
  OrbifoldGroup.lift_of (orbifoldToRegularQuotientGen σ)
    (satisfiesRel_orbifoldToRegularQuotientGen σ hkal) (.handleY i)

@[simp]
theorem mirrorFreeRegularQuotientEquiv_genCrosscapZ (σ : ConwayOrbifoldSymbol)
    (hkal : σ.kaleidoscopes = []) (i : Fin σ.crosscaps) :
    σ.mirrorFreeRegularQuotientEquiv hkal (σ.genCrosscapZ i) =
      QuotientGroup.mk (σ.conesToPunctures.genCrosscapZ i) :=
  OrbifoldGroup.lift_of (orbifoldToRegularQuotientGen σ)
    (satisfiesRel_orbifoldToRegularQuotientGen σ hkal) (.crosscapZ i)

@[simp]
theorem mirrorFreeRegularQuotientEquiv_genBoundaryH (σ : ConwayOrbifoldSymbol)
    (hkal : σ.kaleidoscopes = []) (i : Fin σ.boundaries) :
    σ.mirrorFreeRegularQuotientEquiv hkal (σ.genBoundaryH i) =
      QuotientGroup.mk (σ.conesToPunctures.genBoundaryH i) :=
  OrbifoldGroup.lift_of (orbifoldToRegularQuotientGen σ)
    (satisfiesRel_orbifoldToRegularQuotientGen σ hkal) (.boundaryH i)

@[simp]
theorem mirrorFreeRegularQuotientEquiv_genPunctureP (σ : ConwayOrbifoldSymbol)
    (hkal : σ.kaleidoscopes = []) (j : Fin σ.punctures) :
    σ.mirrorFreeRegularQuotientEquiv hkal (σ.genPunctureP j) =
      QuotientGroup.mk (σ.conesToPunctures.genPunctureP (Fin.castAdd σ.coneOrders.length j)) :=
  OrbifoldGroup.lift_of (orbifoldToRegularQuotientGen σ)
    (satisfiesRel_orbifoldToRegularQuotientGen σ hkal) (.punctureP j)

@[simp]
theorem mirrorFreeRegularQuotientEquiv_symm_punctureP_natAdd (σ : ConwayOrbifoldSymbol)
    (hkal : σ.kaleidoscopes = []) (i : Fin σ.coneOrders.length) :
    (σ.mirrorFreeRegularQuotientEquiv hkal).symm
        (QuotientGroup.mk (σ.conesToPunctures.genPunctureP (Fin.natAdd σ.punctures i))) =
      (regularBoundaryPunctureProd σ)⁻¹ * σ.genCone i * regularBoundaryPunctureProd σ := by
  simp [mirrorFreeRegularQuotientEquiv, regularToOrbifoldHom, genPunctureP, regularToOrbifoldGen,
    Fin.addCases_right]

end ConwayOrbifoldSymbol

end CanonicalGroupBridges

end PaperLib
