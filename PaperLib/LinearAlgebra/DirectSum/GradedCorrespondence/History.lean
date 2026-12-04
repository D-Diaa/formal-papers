/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Graded.History
public import TauCeti.LinearAlgebra.GradedCorrespondence.Path
import TauCeti.LinearAlgebra.GradedCorrespondence.History

/-!
# Path Functoriality, Admissible Degree Histories, Path Transfers, and Regrading Support

This module develops the multi-step quiver calculus of graded correspondences, bridging vertexwise
selected path functors (`TauCeti.GradedCorrespondence.transferFunctor`), zero-extended total
transfer histories (`Quiver.Path.homogeneousHistory`), general piece-to-piece path transfers along
arbitrary arrowwise admissible degree trajectories, and history-support invariance under regrading:

1. **Step recursion, concatenation, and coherence of `transferFunctor` and `transferNatTrans`**:
   explicit linear-map recursion on `Quiver.Path.nil`, `Quiver.Path.cons`, and `Quiver.Path.comp`,
   pointwise path naturality of `transferNatTrans`, and identity/composition coherence laws.
2. **Arrowwise admissible degree histories
   (`PaperLib.GradedCorrespondence.IsAdmissibleDegreeHistory`) and general piece-to-piece path
   transfers (`PaperLib.GradedCorrespondence.pathTransfer`)**: unlike `transferFunctor` (which fixes
   a single degree `s q` at every vertex `q` and therefore cannot assign distinct degrees at
   repeated visits to `q`), `pathTransfer` propagates homogeneous elements along any trajectory
   `d : p.Degrees ι` whose intermediate degree before each arrow `e` belongs to `I e`.
3. **Exact comparison with `homogeneousHistory`, concatenation factorization, and vanishing outside
   admissible trajectories**: `pathTransfer` embeds into `M b` as `p.homogeneousHistory T ℳ d`
   restricted to `ℳ a i₀`, composes along `Quiver.Path.degreesComp`, recovers `transferFunctor` on
   `p.degreesOfVertices s`, and forces `p.homogeneousHistory T ℳ d x = 0` whenever `d` violates
   arrowwise admissibility, so every `d ∈ p.historySupport T ℳ x` is arrowwise admissible.
4. **General regrading of arbitrary admissible histories and mixed-input support bijection**:
   correspondence morphisms with injective target degree maps intertwine `pathTransfer` and
   `homogeneousHistory` along all arrowwise admissible trajectories without requiring reflection of
   admissibility; when admissibility is also reflected, `historySupport` on mixed inputs maps into
   (and, under terminal injectivity, onto) the `Degrees.map` image, complemented by an explicit
   two-step branching and truncation witness on `⨁ _ : Bool, ℤ` over `Fin 3`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.GradedCorrespondence.IsAdmissibleDegreeHistory`,
  `PaperLib.GradedCorrespondence.pathTransfer`: arrowwise admissibility of path degree trajectories
  and general piece-to-piece path transfers.

## Main results

* `PaperLib.GradedCorrespondence.transferFunctor_map_nil_hom`,
  `PaperLib.GradedCorrespondence.transferFunctor_map_cons_hom`,
  `PaperLib.GradedCorrespondence.transferFunctor_map_comp_hom`,
  `PaperLib.GradedCorrespondence.transferNatTrans_naturality_hom`,
  `PaperLib.GradedCorrespondence.transferNatTrans_id`,
  `PaperLib.GradedCorrespondence.transferNatTrans_comp`: step, concatenation, and functoriality laws
  for `transferFunctor` and `transferNatTrans`.
* `PaperLib.GradedCorrespondence.isAdmissibleDegreeHistory_comp_iff`,
  `PaperLib.GradedCorrespondence.pathTransfer_comp`,
  `PaperLib.GradedCorrespondence.subtype_comp_pathTransfer`,
  `PaperLib.GradedCorrespondence.pathTransfer_degreesOfVertices`,
  `PaperLib.GradedCorrespondence.homogeneousHistory_totalTransfer_eq_zero_of_not_admissible`,
  `PaperLib.GradedCorrespondence.isAdmissibleDegreeHistory_of_mem_historySupport`,
  `PaperLib.GradedCorrespondence.composeLinear_totalTransfer_eq_sum_pathTransfer`: concatenation
  equivalences, comparison with `homogeneousHistory`, vanishing outside admissible histories, and
  admissible path expansion.
* `PaperLib.GradedCorrespondence.IsAdmissibleDegreeHistory.map`,
  `PaperLib.GradedCorrespondence.restrict_comp_pathTransfer`,
  `PaperLib.GradedCorrespondence.map_homogeneousHistory_totalTransfer_of_isAdmissibleDegreeHistory`,
  `PaperLib.GradedCorrespondence.homogeneousHistory_totalTransfer_eq_zero_iff_of_isAdmissible`,
  `PaperLib.GradedCorrespondence.homogeneousHistory_totalTransfer_intertwine_of_reflects`,
  `PaperLib.GradedCorrespondence.historySupport_totalTransfer_reindex_subset`,
  `PaperLib.GradedCorrespondence.historySupport_totalTransfer_reindex_of_injective`,
  `PaperLib.GradedCorrespondence.exists_branching_truncation_historySupport_fin_three`: general
  regrading intertwining, mixed-input support invariance, and multi-step branching/truncation
  witnesses.

## References

* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Softcover edition of the 2nd
  printing 1989, Springer-Verlag, Berlin, Ch. II–III, ISBN 3-540-64243-9, Zbl 0904.00001.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Graduate Texts in Mathematics,
  Springer New York, NY, Ch. II–III, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* [E. Riehl, *Category Theory in Context*][riehl2017] (2017), Dover Publications, Ch. 1,
  ISBN 048680903X.

## Tags

graded correspondence, quiver path, admissible history, path transfer, regrading
-/

public noncomputable section

open CategoryTheory TauCeti TauCeti.GradedCorrespondence
open scoped BigOperators DirectSum

namespace PaperLib.GradedCorrespondence

section PathFunctor

universe v

variable {R Q : Type*} [Semiring R] [Quiver Q]
  {M : Q → Type v} [∀ q, AddCommMonoid (M q)] [∀ q, Module R (M q)]
  {ι : Q → Type*} [∀ q, DecidableEq (ι q)]
  (𝒜 : ∀ q, ι q → Submodule R (M q)) [∀ q, DirectSum.Decomposition (𝒜 q)]
  {I : ∀ {u v : Q}, (u ⟶ v) → Set (ι u)}
  {J : ∀ {u v : Q}, (u ⟶ v) → Set (ι v)}
  {B : ∀ {u v : Q}, (u ⟶ v) → Type*}
  [∀ (u v : Q) (e : u ⟶ v), AddCommMonoid (B e)]
  [∀ (u v : Q) (e : u ⟶ v), Module R (B e)]
  (C : ∀ {u v : Q} (e : u ⟶ v), GradedCorrespondence (B := B e) (𝒜 u) (𝒜 v) (I e) (J e))
  (s : ∀ q, ι q)
  (hs : ∀ {u v : Q} (e : u ⟶ v), s u ∈ I e)

/-- Along the empty path at `q`, `transferFunctor` acts as the identity linear map on `𝒜 q (s q)`.
-/
theorem transferFunctor_map_nil_hom (q : Q) :
    ((transferFunctor 𝒜 C s hs).map (Quiver.Path.nil : Quiver.Path q q)).hom = LinearMap.id := by
  refine LinearMap.ext fun (x : 𝒜 q (s q)) ↦ Subtype.ext ?_
  have h : (((transferFunctor 𝒜 C s hs).map (Quiver.Path.nil : Quiver.Path q q)).hom x :
      𝒜 q (s q)).val =
    (Quiver.Path.nil : Quiver.Path q q).homogeneousHistory (fun f ↦ (C f).totalTransfer) 𝒜
      ((Quiver.Path.nil : Quiver.Path q q).degreesOfVertices s) (x : M q) :=
    LinearMap.congr_fun
      (transferFunctor_map_hom_eq_homogeneousHistory 𝒜 C s hs (Quiver.Path.nil : Quiver.Path q q)) x
  rw [Quiver.Path.homogeneousHistory_nil, LinearMap.id_apply] at h
  exact h

/-- Extending a path `p` by a single arrow `e` postcomposes `transferFunctor` with the selected
homogeneous transfer `(C e).transfer ⟨s b, hs e⟩ (s c)`. -/
theorem transferFunctor_map_cons_hom {a b c : Q} (p : Quiver.Path a b) (e : b ⟶ c) :
    ((transferFunctor 𝒜 C s hs).map (p.cons e)).hom =
      ((C e).transfer ⟨s b, hs e⟩ (s c)).comp ((transferFunctor 𝒜 C s hs).map p).hom := by
  classical
  refine LinearMap.ext fun (x : 𝒜 a (s a)) ↦ Subtype.ext ?_
  have hp : (((transferFunctor 𝒜 C s hs).map p).hom x : 𝒜 b (s b)).val =
    p.homogeneousHistory (fun f ↦ (C f).totalTransfer) 𝒜 (p.degreesOfVertices s) (x : M a) :=
    LinearMap.congr_fun (transferFunctor_map_hom_eq_homogeneousHistory 𝒜 C s hs p) x
  have hpe : (((transferFunctor 𝒜 C s hs).map (p.cons e)).hom x : 𝒜 c (s c)).val =
    (p.cons e).homogeneousHistory (fun f ↦ (C f).totalTransfer) 𝒜
      ((p.cons e).degreesOfVertices s) (x : M a) :=
    LinearMap.congr_fun
      (transferFunctor_map_hom_eq_homogeneousHistory 𝒜 C s hs (p.cons e)) x
  have hmem : p.homogeneousHistory (fun f ↦ (C f).totalTransfer) 𝒜 (p.degreesOfVertices s)
      (x : M a) ∈ 𝒜 b (s b) :=
    hp ▸ (((transferFunctor 𝒜 C s hs).map p).hom x).property
  rw [Quiver.Path.degreesOfVertices_cons,
    homogeneousHistory_totalTransfer_cons_apply 𝒜 C p e (p.degreesOfVertices s) (s c)
      (x : M a) hmem,
    dite_eq_left (hs e)] at hpe
  refine hpe.trans ?_
  exact congrArg (fun y : 𝒜 b (s b) ↦ ((C e).transfer ⟨s b, hs e⟩ (s c) y : M c))
    (Subtype.ext hp.symm)

/-- Along a concatenated path `p.comp q`, `transferFunctor` acts as the composite of the path linear
maps in traversal order. -/
theorem transferFunctor_map_comp_hom {a b c : Q} (p : Quiver.Path a b) (q : Quiver.Path b c) :
    ((transferFunctor 𝒜 C s hs).map (p.comp q)).hom =
      ((transferFunctor 𝒜 C s hs).map q).hom.comp ((transferFunctor 𝒜 C s hs).map p).hom := by
  induction q with
  | nil =>
    rw [Quiver.Path.comp_nil, transferFunctor_map_nil_hom]
    exact LinearMap.ext fun (x : 𝒜 a (s a)) ↦ rfl
  | cons q e ih =>
    rw [Quiver.Path.comp_cons, transferFunctor_map_cons_hom, transferFunctor_map_cons_hom, ih]
    exact LinearMap.ext fun (x : 𝒜 a (s a)) ↦ rfl

section NatTrans

variable {M' : Q → Type v} [∀ q, AddCommMonoid (M' q)] [∀ q, Module R (M' q)]
  {κ : Q → Type*} [∀ q, DecidableEq (κ q)]
  (𝒜' : ∀ q, κ q → Submodule R (M' q)) [∀ q, DirectSum.Decomposition (𝒜' q)]
  {B' : ∀ {u v : Q}, (u ⟶ v) → Type*}
  [∀ (u v : Q) (e : u ⟶ v), AddCommMonoid (B' e)]
  [∀ (u v : Q) (e : u ⟶ v), Module R (B' e)]
  {I' : ∀ {u v : Q}, (u ⟶ v) → Set (κ u)}
  {J' : ∀ {u v : Q}, (u ⟶ v) → Set (κ v)}
  (D : ∀ {u v : Q} (e : u ⟶ v), GradedCorrespondence (B := B' e) (𝒜' u) (𝒜' v) (I' e) (J' e))
  (r : ∀ q, M q →ₗ[R] M' q) (σ : ∀ q, ι q → κ q)
  (hr : ∀ q i a, a ∈ 𝒜 q i → r q a ∈ 𝒜' q (σ q i))
  (hσ : ∀ {u v : Q} (_ : u ⟶ v), Function.Injective (σ v))
  (F : ∀ {u v : Q} (e : u ⟶ v), Hom (C e) (D e) (σ u) (σ v))
  (hl : ∀ {u v : Q} (e : u ⟶ v), (F e).left = r u)
  (hv : ∀ {u v : Q} (e : u ⟶ v), (F e).right = r v)

section NaturalityLaw

include hσ F hl hv

/-- Linear-map naturality of `transferNatTrans` along an arbitrary path `p : Quiver.Path a b`. -/
theorem transferNatTrans_naturality_hom {a b : Q} (p : Quiver.Path a b) :
    ((r b).restrict (hr b (s b))).comp (((transferFunctor 𝒜 C s hs).map p).hom) =
      (((transferFunctor 𝒜' D (fun q ↦ σ q (s q))
        (fun {_ _} e ↦ (F e).admissible_left (hs e))).map p).hom).comp
          ((r a).restrict (hr a (s a))) := by
  induction p with
  | nil =>
    rw [transferFunctor_map_nil_hom, transferFunctor_map_nil_hom]
    exact LinearMap.ext fun (x : 𝒜 a (s a)) ↦ rfl
  | @cons u v p e ih =>
    rw [transferFunctor_map_cons_hom, transferFunctor_map_cons_hom]
    refine LinearMap.ext fun (x : 𝒜 a (s a)) ↦ Subtype.ext ?_
    have ihx := congrArg Subtype.val (LinearMap.congr_fun ih x)
    let y : 𝒜 u (s u) := ((transferFunctor 𝒜 C s hs).map p).hom x
    have he := (F e).transfer_map_of_injective (hσ e) ⟨s u, hs e⟩ y (s v)
    rw [hv e] at he
    change r v ((C e).transfer ⟨s u, hs e⟩ (s v) y : M v) = _
    rw [← he]
    exact congrArg (fun z : 𝒜' u (σ u (s u)) ↦
      ((D e).transfer ⟨σ u (s u), (F e).admissible_left (hs e)⟩ (σ v (s v)) z : M' v))
      (Subtype.ext ((LinearMap.congr_fun (hl e) (y : M u)).trans ihx))

end NaturalityLaw

/-- The `transferNatTrans` associated to identity correspondence morphisms is the identity natural
transformation on `transferFunctor 𝒜 C s hs`. -/
theorem transferNatTrans_id :
    transferNatTrans 𝒜 C s hs 𝒜 C (fun _ ↦ LinearMap.id) (fun _ ↦ _root_.id)
        (fun _ _ _ ha ↦ ha) (fun {_ _} _ ↦ Function.injective_id)
        (fun {_ _} e ↦ Hom.id (C e)) (fun {_ _} e ↦ Hom.id_left (C := C e))
        (fun {_ _} e ↦ Hom.id_right (C := C e)) =
      𝟙 (transferFunctor 𝒜 C s hs) := by
  ext q : 2
  apply SemimoduleCat.hom_ext
  simp only [NatTrans.id_app, SemimoduleCat.hom_id]
  have happ := transferNatTrans_app_hom 𝒜 C s hs 𝒜 C (fun _ ↦ LinearMap.id) (fun _ ↦ _root_.id)
    (fun _ _ _ ha ↦ ha) (fun {_ _} _ ↦ Function.injective_id)
    (fun {_ _} e ↦ Hom.id (C e)) (fun {_ _} e ↦ Hom.id_left (C := C e))
    (fun {_ _} e ↦ Hom.id_right (C := C e)) q
  rw [happ]
  ext x
  rfl

/-- Vertical composition of `transferNatTrans` along composable families of correspondence morphisms
agrees with the `transferNatTrans` of their composite family. -/
theorem transferNatTrans_comp
    {M'' : Q → Type v} [∀ q, AddCommMonoid (M'' q)] [∀ q, Module R (M'' q)]
    {μ : Q → Type*} [∀ q, DecidableEq (μ q)]
    (𝒜'' : ∀ q, μ q → Submodule R (M'' q)) [∀ q, DirectSum.Decomposition (𝒜'' q)]
    {B'' : ∀ {u v : Q}, (u ⟶ v) → Type*}
    [∀ (u v : Q) (e : u ⟶ v), AddCommMonoid (B'' e)]
    [∀ (u v : Q) (e : u ⟶ v), Module R (B'' e)]
    {I'' : ∀ {u v : Q}, (u ⟶ v) → Set (μ u)}
    {J'' : ∀ {u v : Q}, (u ⟶ v) → Set (μ v)}
    (E : ∀ {u v : Q} (e : u ⟶ v),
      GradedCorrespondence (B := B'' e) (𝒜'' u) (𝒜'' v) (I'' e) (J'' e))
    (r' : ∀ q, M' q →ₗ[R] M'' q) (τ : ∀ q, κ q → μ q)
    (hr' : ∀ q k a, a ∈ 𝒜' q k → r' q a ∈ 𝒜'' q (τ q k))
    (hτ : ∀ {u v : Q} (_ : u ⟶ v), Function.Injective (τ v))
    (G : ∀ {u v : Q} (e : u ⟶ v), Hom (D e) (E e) (τ u) (τ v))
    (hl' : ∀ {u v : Q} (e : u ⟶ v), (G e).left = r' u)
    (hv' : ∀ {u v : Q} (e : u ⟶ v), (G e).right = r' v) :
    transferNatTrans 𝒜 C s hs 𝒜' D r σ hr hσ F hl hv ≫
      transferNatTrans 𝒜' D (fun q ↦ σ q (s q)) (fun {_ _} e ↦ (F e).admissible_left (hs e))
        𝒜'' E r' τ hr' hτ G hl' hv' =
      transferNatTrans 𝒜 C s hs 𝒜'' E (fun q ↦ (r' q).comp (r q)) (fun q ↦ τ q ∘ σ q)
        (fun q i a ha ↦ hr' q (σ q i) (r q a) (hr q i a ha))
        (fun {_ _} e ↦ (hτ e).comp (hσ e))
        (fun {_ _} e ↦ (G e).comp (F e))
        (fun {_ _} e ↦ by simp [hl e, hl' e])
        (fun {_ _} e ↦ by simp [hv e, hv' e]) := by
  ext q : 2
  apply SemimoduleCat.hom_ext
  simp only [NatTrans.comp_app, SemimoduleCat.hom_comp]
  have h1 := transferNatTrans_app_hom 𝒜 C s hs 𝒜' D r σ hr hσ F hl hv q
  have h2 := transferNatTrans_app_hom 𝒜' D (fun q ↦ σ q (s q))
    (fun {_ _} e ↦ (F e).admissible_left (hs e)) 𝒜'' E r' τ hr' hτ G hl' hv' q
  have h3 := transferNatTrans_app_hom 𝒜 C s hs 𝒜'' E (fun q ↦ (r' q).comp (r q))
    (fun q ↦ τ q ∘ σ q) (fun q i a ha ↦ hr' q (σ q i) (r q a) (hr q i a ha))
    (fun {_ _} e ↦ (hτ e).comp (hσ e)) (fun {_ _} e ↦ (G e).comp (F e))
    (fun {_ _} e ↦ by simp [hl e, hl' e]) (fun {_ _} e ↦ by simp [hv e, hv' e]) q
  rw [h2, h1, h3]
  ext x
  rfl

end NatTrans

end PathFunctor

section AdmissibleHistory

variable {Q : Type*} [Quiver Q] {ι : Q → Type*}

/-- A degree history `d : p.Degrees ι` along `p : Quiver.Path a b` is *arrowwise admissible* from an
incoming degree `i₀ : ι a` with respect to arrow admissibility sets `I e : Set (ι u)` if, before
every arrow `e : u ⟶ v` traversed by `p`, the intermediate degree reached at `u` belongs to `I e`.
-/
@[expose]
def IsAdmissibleDegreeHistory (I : ∀ {u v : Q}, (u ⟶ v) → Set (ι u)) {a : Q} (i₀ : ι a) :
    ∀ {b : Q} (p : Quiver.Path a b), p.Degrees ι → Prop
  | _, Quiver.Path.nil, _ => True
  | _, Quiver.Path.cons p e, d =>
    IsAdmissibleDegreeHistory I i₀ p d.1 ∧ Quiver.Path.Degrees.terminalDegree i₀ p d.1 ∈ I e

/-- Structural recursion equation for `IsAdmissibleDegreeHistory`. -/
theorem isAdmissibleDegreeHistory_def (I : ∀ {u v : Q}, (u ⟶ v) → Set (ι u)) {a b : Q}
    (i₀ : ι a) (p : Quiver.Path a b) (d : p.Degrees ι) :
    IsAdmissibleDegreeHistory I i₀ p d =
      match p, d with
      | Quiver.Path.nil, _ => True
      | Quiver.Path.cons q e, d =>
        IsAdmissibleDegreeHistory I i₀ q d.1 ∧ Quiver.Path.Degrees.terminalDegree i₀ q d.1 ∈ I e :=
  by cases p <;> rfl

/-- Along the empty path `nil`, every degree history is arrowwise admissible. -/
@[simp, grind =]
theorem isAdmissibleDegreeHistory_nil (I : ∀ {u v : Q}, (u ⟶ v) → Set (ι u)) {a : Q}
    (i₀ : ι a) (d : (Quiver.Path.nil : Quiver.Path a a).Degrees ι) :
    IsAdmissibleDegreeHistory I i₀ Quiver.Path.nil d ↔ True :=
  Iff.rfl

/-- Extending a degree history `(d, j)` along `p.cons e` is arrowwise admissible iff `d` is
arrowwise admissible along `p` and `Degrees.terminalDegree i₀ p d ∈ I e`. -/
@[simp, grind =]
theorem isAdmissibleDegreeHistory_cons (I : ∀ {u v : Q}, (u ⟶ v) → Set (ι u)) {a b c : Q}
    (i₀ : ι a) (p : Quiver.Path a b) (e : b ⟶ c) (d : p.Degrees ι) (j : ι c) :
    IsAdmissibleDegreeHistory I i₀ (p.cons e) ((d, j) : (p.cons e).Degrees ι) ↔
      IsAdmissibleDegreeHistory I i₀ p d ∧ Quiver.Path.Degrees.terminalDegree i₀ p d ∈ I e :=
  Iff.rfl

/-- The terminal degree of `p.degreesOfVertices s` starting from `s a` is `s b`. -/
theorem terminalDegree_degreesOfVertices (s : ∀ q, ι q) {a b : Q} (p : Quiver.Path a b) :
    Quiver.Path.Degrees.terminalDegree (s a) p (p.degreesOfVertices s) = s b := by
  cases p with
  | nil => rfl
  | cons p e =>
    rw [Quiver.Path.degreesOfVertices_cons, Quiver.Path.Degrees.terminalDegree_cons]

/-- When `s u ∈ I e` holds at every arrow `e : u ⟶ v`, the vertex-selected trajectory
`p.degreesOfVertices s` is arrowwise admissible from `s a` along every path `p`. -/
theorem isAdmissibleDegreeHistory_degreesOfVertices
    {I : ∀ {u v : Q}, (u ⟶ v) → Set (ι u)} (s : ∀ q, ι q)
    (hs : ∀ {u v : Q} (e : u ⟶ v), s u ∈ I e) {a b : Q} (p : Quiver.Path a b) :
    IsAdmissibleDegreeHistory I (s a) p (p.degreesOfVertices s) := by
  induction p with
  | nil => trivial
  | cons p e ih =>
    rw [Quiver.Path.degreesOfVertices_cons, isAdmissibleDegreeHistory_cons,
      terminalDegree_degreesOfVertices]
    exact ⟨ih, hs e⟩

/-- Arrowwise admissibility of a concatenated degree history `(p.degreesComp q).symm (d₁, d₂)`
splits into admissibility of `d₁` from `i₀` along `p` and admissibility of `d₂` from
`Degrees.terminalDegree i₀ p d₁` along `q`. -/
theorem isAdmissibleDegreeHistory_comp_iff (I : ∀ {u v : Q}, (u ⟶ v) → Set (ι u))
    {a b c : Q} (i₀ : ι a) (p : Quiver.Path a b) (q : Quiver.Path b c)
    (d₁ : p.Degrees ι) (d₂ : q.Degrees ι) :
    IsAdmissibleDegreeHistory I i₀ (p.comp q) ((p.degreesComp (ι := ι) q).symm (d₁, d₂)) ↔
      IsAdmissibleDegreeHistory I i₀ p d₁ ∧
        IsAdmissibleDegreeHistory I (Quiver.Path.Degrees.terminalDegree i₀ p d₁) q d₂ := by
  induction q with
  | nil =>
    have hd₂ : d₂ = PUnit.unit := Subsingleton.elim _ _
    subst hd₂
    rw [Quiver.Path.degreesComp_symm_nil, isAdmissibleDegreeHistory_nil, and_true]
    exact Iff.rfl
  | cons q e ih =>
    obtain ⟨d₂, j⟩ := d₂
    rw [Quiver.Path.degreesComp_symm_cons]
    change (IsAdmissibleDegreeHistory I i₀ (p.comp q)
        ((p.degreesComp (ι := ι) q).symm (d₁, d₂)) ∧
      Quiver.Path.Degrees.terminalDegree i₀ (p.comp q)
        ((p.degreesComp (ι := ι) q).symm (d₁, d₂)) ∈ I e) ↔ _
    rw [ih, Quiver.Path.Degrees.terminalDegree_comp, isAdmissibleDegreeHistory_cons, and_assoc]

/-- Pushing a degree history forward along vertex degree maps `σ` maps its terminal degree by
`σ b`. -/
theorem terminalDegree_map {κ : Q → Type*} (σ : ∀ q, ι q → κ q)
    {a b : Q} (i₀ : ι a) (p : Quiver.Path a b) (d : p.Degrees ι) :
    Quiver.Path.Degrees.terminalDegree (σ a i₀) p (Quiver.Path.Degrees.map σ p d) =
      σ b (Quiver.Path.Degrees.terminalDegree i₀ p d) := by
  cases p with
  | nil => rfl
  | cons p e =>
    obtain ⟨d, j⟩ := d
    rw [Quiver.Path.Degrees.map_cons, Quiver.Path.Degrees.terminalDegree_cons,
      Quiver.Path.Degrees.terminalDegree_cons]

end AdmissibleHistory

section PathTransfer

variable {R Q : Type*} [Semiring R] [Quiver Q]
  {M : Q → Type*} [∀ q, AddCommMonoid (M q)] [∀ q, Module R (M q)]
  {ι : Q → Type*} [∀ q, DecidableEq (ι q)]
  (ℳ : ∀ q, ι q → Submodule R (M q)) [∀ q, DirectSum.Decomposition (ℳ q)]
  {B : ∀ {b c : Q}, (b ⟶ c) → Type*}
  [∀ (b c : Q) (e : b ⟶ c), AddCommMonoid (B e)]
  [∀ (b c : Q) (e : b ⟶ c), Module R (B e)]
  {I : ∀ {b c : Q}, (b ⟶ c) → Set (ι b)}
  {J : ∀ {b c : Q}, (b ⟶ c) → Set (ι c)}
  (C : ∀ {b c : Q} (e : b ⟶ c), GradedCorrespondence (B := B e) (ℳ b) (ℳ c) (I e) (J e))

/-- Piece-to-piece homogeneous transfer along an arbitrary arrowwise admissible path trajectory
`d : p.Degrees ι`, allowing repeated visits to the same vertex to carry distinct degrees. -/
def pathTransfer {a : Q} (i₀ : ι a) :
    ∀ {b : Q} (p : Quiver.Path a b) (d : p.Degrees ι),
      IsAdmissibleDegreeHistory I i₀ p d →
        ℳ a i₀ →ₗ[R] ℳ b (Quiver.Path.Degrees.terminalDegree i₀ p d)
  | _, Quiver.Path.nil, _, _ => LinearMap.id
  | _, Quiver.Path.cons p e, d, hd =>
    ((C e).transfer ⟨Quiver.Path.Degrees.terminalDegree i₀ p d.1, hd.2⟩ d.2).comp
      (pathTransfer i₀ p d.1 hd.1)

/-- Structural recursion equation for `pathTransfer`. -/
theorem pathTransfer_def {a b : Q} (i₀ : ι a) (p : Quiver.Path a b) (d : p.Degrees ι)
    (hd : IsAdmissibleDegreeHistory I i₀ p d) :
    pathTransfer ℳ C i₀ p d hd =
      match p, d, hd with
      | Quiver.Path.nil, _, _ => LinearMap.id
      | Quiver.Path.cons q e, d, hd =>
        ((C e).transfer ⟨Quiver.Path.Degrees.terminalDegree i₀ q d.1, hd.2⟩ d.2).comp
          (pathTransfer ℳ C i₀ q d.1 hd.1) := by
  cases p <;> rfl

/-- Along the empty path `nil`, `pathTransfer` is the identity map on `ℳ a i₀`. -/
@[simp]
theorem pathTransfer_nil {a : Q} (i₀ : ι a)
    (d : (Quiver.Path.nil : Quiver.Path a a).Degrees ι)
    (hd : IsAdmissibleDegreeHistory I i₀ Quiver.Path.nil d) :
    pathTransfer ℳ C i₀ Quiver.Path.nil d hd = LinearMap.id :=
  (rfl)

/-- Along `p.cons e`, `pathTransfer` postcomposes with the single-arrow transfer
`(C e).transfer ⟨Degrees.terminalDegree i₀ p d, hd.2⟩ j`. -/
@[simp]
theorem pathTransfer_cons {a b c : Q} (i₀ : ι a) (p : Quiver.Path a b) (e : b ⟶ c)
    (d : p.Degrees ι) (j : ι c)
    (hd : IsAdmissibleDegreeHistory I i₀ (p.cons e) ((d, j) : (p.cons e).Degrees ι)) :
    pathTransfer ℳ C i₀ (p.cons e) ((d, j) : (p.cons e).Degrees ι) hd =
      ((C e).transfer ⟨Quiver.Path.Degrees.terminalDegree i₀ p d, hd.2⟩ j).comp
        (pathTransfer ℳ C i₀ p d hd.1) :=
  (rfl)

local notation "T" => fun e ↦ totalTransfer (C e)

/-- Embedding `pathTransfer ℳ C i₀ p d hd` into the ambient endpoint module `M b` coincides with
the zero-extended transfer history `p.homogeneousHistory T ℳ d` restricted to `ℳ a i₀`. -/
theorem subtype_comp_pathTransfer {a b : Q} (i₀ : ι a) (p : Quiver.Path a b) (d : p.Degrees ι)
    (hd : IsAdmissibleDegreeHistory I i₀ p d) :
    (ℳ b (Quiver.Path.Degrees.terminalDegree i₀ p d)).subtype.comp
        (pathTransfer ℳ C i₀ p d hd) =
      (p.homogeneousHistory T ℳ d).comp (ℳ a i₀).subtype := by
  classical
  induction p with
  | nil =>
    rw [pathTransfer_nil, LinearMap.comp_id, Quiver.Path.homogeneousHistory_nil, LinearMap.id_comp]
  | @cons u v p e ih =>
    obtain ⟨d, j⟩ := d
    ext x
    have hx := LinearMap.congr_fun (ih d hd.1) x
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at hx ⊢
    have hmem : p.homogeneousHistory T ℳ d x ∈ ℳ u (Quiver.Path.Degrees.terminalDegree i₀ p d) :=
      hx ▸ (pathTransfer ℳ C i₀ p d hd.1 x).property
    rw [pathTransfer_cons, LinearMap.comp_apply,
      homogeneousHistory_totalTransfer_cons_apply ℳ C p e d j x hmem, dite_eq_left hd.2]
    exact congrArg (fun y : ℳ u (Quiver.Path.Degrees.terminalDegree i₀ p d) ↦
      ((C e).transfer ⟨Quiver.Path.Degrees.terminalDegree i₀ p d, hd.2⟩ j y : M v))
      (Subtype.ext hx)

/-- Pointwise ambient value of `pathTransfer` in terms of `Quiver.Path.homogeneousHistory`. -/
@[simp]
theorem coe_pathTransfer_apply {a b : Q} (i₀ : ι a) (p : Quiver.Path a b) (d : p.Degrees ι)
    (hd : IsAdmissibleDegreeHistory I i₀ p d) (x : ℳ a i₀) :
    (pathTransfer ℳ C i₀ p d hd x : M b) = p.homogeneousHistory T ℳ d x :=
  LinearMap.congr_fun (subtype_comp_pathTransfer ℳ C i₀ p d hd) x

/-- On a vertex-selected trajectory `p.degreesOfVertices s`, `pathTransfer` coincides with
`((transferFunctor ℳ C s hs).map p).hom` on ambient values. -/
theorem pathTransfer_degreesOfVertices (s : ∀ q, ι q)
    (hs : ∀ {u v : Q} (e : u ⟶ v), s u ∈ I e) {a b : Q} (p : Quiver.Path a b) (x : ℳ a (s a)) :
    (pathTransfer ℳ C (s a) p (p.degreesOfVertices s)
        (isAdmissibleDegreeHistory_degreesOfVertices s hs p) x : M b) =
      (ℳ b (s b)).subtype (((transferFunctor ℳ C s hs).map p).hom x) := by
  rw [coe_pathTransfer_apply]
  exact (LinearMap.congr_fun (transferFunctor_map_hom_eq_homogeneousHistory ℳ C s hs p) x).symm

/-- Concatenation formula for `pathTransfer` along `Quiver.Path.degreesComp`. -/
theorem pathTransfer_comp {a b c : Q} (i₀ : ι a) (p : Quiver.Path a b) (q : Quiver.Path b c)
    (d₁ : p.Degrees ι) (d₂ : q.Degrees ι)
    (hd₁ : IsAdmissibleDegreeHistory I i₀ p d₁)
    (hd₂ : IsAdmissibleDegreeHistory I (Quiver.Path.Degrees.terminalDegree i₀ p d₁) q d₂)
    (x : ℳ a i₀) :
    (pathTransfer ℳ C i₀ (p.comp q) ((p.degreesComp (ι := ι) q).symm (d₁, d₂))
        ((isAdmissibleDegreeHistory_comp_iff I i₀ p q d₁ d₂).mpr ⟨hd₁, hd₂⟩) x : M c) =
      (pathTransfer ℳ C (Quiver.Path.Degrees.terminalDegree i₀ p d₁) q d₂ hd₂
        (pathTransfer ℳ C i₀ p d₁ hd₁ x) : M c) := by
  rw [coe_pathTransfer_apply, Quiver.Path.homogeneousHistory_comp, LinearMap.comp_apply,
    coe_pathTransfer_apply, coe_pathTransfer_apply]

/-- On any homogeneous input `x ∈ ℳ a i₀`, a transfer history along `p` that violates arrowwise
admissibility from `i₀` vanishes identically. -/
theorem homogeneousHistory_totalTransfer_eq_zero_of_not_admissible
    {a b : Q} {i₀ : ι a} {x : M a} (hx : x ∈ ℳ a i₀) (p : Quiver.Path a b) (d : p.Degrees ι)
    (hd : ¬ IsAdmissibleDegreeHistory I i₀ p d) :
    p.homogeneousHistory T ℳ d x = 0 := by
  induction p with
  | nil => exact absurd trivial hd
  | @cons u v p e ih =>
    obtain ⟨d, j⟩ := d
    rw [isAdmissibleDegreeHistory_cons] at hd
    by_cases hd₁ : IsAdmissibleDegreeHistory I i₀ p d
    · have hnotMem : Quiver.Path.Degrees.terminalDegree i₀ p d ∉ I e := fun hm ↦ hd ⟨hd₁, hm⟩
      have hmem : p.homogeneousHistory T ℳ d x ∈
          ℳ u (Quiver.Path.Degrees.terminalDegree i₀ p d) :=
        Quiver.Path.homogeneousHistory_mem_vertex p d i₀ x hx
      exact homogeneousHistory_totalTransfer_cons_eq_zero_of_notMem ℳ C p e d j x hnotMem hmem
    · rw [Quiver.Path.homogeneousHistory_cons_apply, ih d hd₁, map_zero,
        DirectSum.decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero]

/-- Every contributing history `d ∈ p.historySupport T ℳ x` of a homogeneous input `x ∈ ℳ a i₀` is
arrowwise admissible from `i₀`. -/
theorem isAdmissibleDegreeHistory_of_mem_historySupport
    {a b : Q} {i₀ : ι a} {x : M a} (hx : x ∈ ℳ a i₀) (p : Quiver.Path a b)
    {d : p.Degrees ι} (hd : d ∈ p.historySupport T ℳ x) :
    IsAdmissibleDegreeHistory I i₀ p d := by
  by_contra hna
  exact (Quiver.Path.mem_historySupport T ℳ p x d).mp hd
    (homogeneousHistory_totalTransfer_eq_zero_of_not_admissible ℳ C hx p d hna)

/-- For any homogeneous input `x : ℳ a i₀`, the path composite `p.composeLinear T x` is the finite
sum of `pathTransfer` outputs over all contributing arrowwise admissible histories in
`p.historySupport T ℳ x`. -/
theorem composeLinear_totalTransfer_eq_sum_pathTransfer
    {a b : Q} (i₀ : ι a) (p : Quiver.Path a b) (x : ℳ a i₀) :
    p.composeLinear T x =
      ∑ d ∈ (p.historySupport T ℳ (x : M a)).attach,
        (pathTransfer ℳ C i₀ p d.1
          (isAdmissibleDegreeHistory_of_mem_historySupport ℳ C x.property p d.2) x : M b) := by
  rw [← Quiver.Path.sum_homogeneousHistory T ℳ p (x : M a), ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  exact (coe_pathTransfer_apply ℳ C i₀ p d.1 _ x).symm

end PathTransfer

section MapAdmissible

variable {R Q : Type*} [Semiring R] [Quiver Q]
  {M N : Q → Type*} [∀ q, AddCommMonoid (M q)] [∀ q, Module R (M q)]
  [∀ q, AddCommMonoid (N q)] [∀ q, Module R (N q)]
  {ι κ : Q → Type*}
  (ℳ : ∀ q, ι q → Submodule R (M q))
  (𝓝 : ∀ q, κ q → Submodule R (N q))
  {B B' : ∀ {b c : Q}, (b ⟶ c) → Type*}
  [∀ (b c : Q) (e : b ⟶ c), AddCommMonoid (B e)]
  [∀ (b c : Q) (e : b ⟶ c), Module R (B e)]
  [∀ (b c : Q) (e : b ⟶ c), AddCommMonoid (B' e)]
  [∀ (b c : Q) (e : b ⟶ c), Module R (B' e)]
  {I : ∀ {b c : Q}, (b ⟶ c) → Set (ι b)}
  {J : ∀ {b c : Q}, (b ⟶ c) → Set (ι c)}
  {I' : ∀ {b c : Q}, (b ⟶ c) → Set (κ b)}
  {J' : ∀ {b c : Q}, (b ⟶ c) → Set (κ c)}
  (C : ∀ {b c : Q} (e : b ⟶ c), GradedCorrespondence (B := B e) (ℳ b) (ℳ c) (I e) (J e))
  (D : ∀ {b c : Q} (e : b ⟶ c), GradedCorrespondence (B := B' e) (𝓝 b) (𝓝 c) (I' e) (J' e))
  (σ : ∀ q, ι q → κ q)

/-- Correspondence morphisms over vertexwise degree maps `σ` push arrowwise admissible degree
histories forward to arrowwise admissible degree histories without requiring reflection of
admissibility. -/
theorem IsAdmissibleDegreeHistory.map
    (F : ∀ {b c : Q} (e : b ⟶ c), Hom (C e) (D e) (σ b) (σ c))
    {a b : Q} {i₀ : ι a} {p : Quiver.Path a b} {d : p.Degrees ι}
    (hd : IsAdmissibleDegreeHistory I i₀ p d) :
    IsAdmissibleDegreeHistory I' (σ a i₀) p (Quiver.Path.Degrees.map σ p d) := by
  induction p with
  | nil => trivial
  | cons p e ih =>
    obtain ⟨d, j⟩ := d
    rw [Quiver.Path.Degrees.map_cons, isAdmissibleDegreeHistory_cons, terminalDegree_map σ i₀ p d]
    exact ⟨ih hd.1, (F e).admissible_left hd.2⟩

end MapAdmissible

section GeneralRegrading

variable {R Q : Type*} [Semiring R] [Quiver Q]
  {M N : Q → Type*} [∀ q, AddCommMonoid (M q)] [∀ q, Module R (M q)]
  [∀ q, AddCommMonoid (N q)] [∀ q, Module R (N q)]
  {ι κ : Q → Type*} [∀ q, DecidableEq (ι q)] [∀ q, DecidableEq (κ q)]
  (ℳ : ∀ q, ι q → Submodule R (M q)) [∀ q, DirectSum.Decomposition (ℳ q)]
  (𝓝 : ∀ q, κ q → Submodule R (N q)) [∀ q, DirectSum.Decomposition (𝓝 q)]
  {B B' : ∀ {b c : Q}, (b ⟶ c) → Type*}
  [∀ (b c : Q) (e : b ⟶ c), AddCommMonoid (B e)]
  [∀ (b c : Q) (e : b ⟶ c), Module R (B e)]
  [∀ (b c : Q) (e : b ⟶ c), AddCommMonoid (B' e)]
  [∀ (b c : Q) (e : b ⟶ c), Module R (B' e)]
  {I : ∀ {b c : Q}, (b ⟶ c) → Set (ι b)}
  {J : ∀ {b c : Q}, (b ⟶ c) → Set (ι c)}
  {I' : ∀ {b c : Q}, (b ⟶ c) → Set (κ b)}
  {J' : ∀ {b c : Q}, (b ⟶ c) → Set (κ c)}
  (C : ∀ {b c : Q} (e : b ⟶ c), GradedCorrespondence (B := B e) (ℳ b) (ℳ c) (I e) (J e))
  (D : ∀ {b c : Q} (e : b ⟶ c), GradedCorrespondence (B := B' e) (𝓝 b) (𝓝 c) (I' e) (J' e))
  (r : ∀ q, M q →ₗ[R] N q) (σ : ∀ q, ι q → κ q)
  (hr : ∀ q i x, x ∈ ℳ q i → r q x ∈ 𝓝 q (σ q i))

section AdmissibleIntertwine

variable (hσ : ∀ {b c : Q} (_ : b ⟶ c), Function.Injective (σ c))
  (F : ∀ {b c : Q} (e : b ⟶ c), Hom (C e) (D e) (σ b) (σ c))
  (hleft : ∀ {b c : Q} (e : b ⟶ c), (F e).left = r b)
  (hright : ∀ {b c : Q} (e : b ⟶ c), (F e).right = r c)

local notation "T" => fun e ↦ totalTransfer (C e)
local notation "U" => fun e ↦ totalTransfer (D e)

include hr hσ F hleft hright

/-- Under injective target degree maps `σ c`, any arrowwise admissible trajectory `d` intertwines
`p.homogeneousHistory T ℳ d` with `p.homogeneousHistory U 𝓝 (Degrees.map σ p d)` on `ℳ a i₀`,
without imposing any condition on inadmissible pieces. -/
theorem map_homogeneousHistory_totalTransfer_of_isAdmissibleDegreeHistory
    {a b : Q} (i₀ : ι a) (p : Quiver.Path a b) (d : p.Degrees ι)
    (hd : IsAdmissibleDegreeHistory I i₀ p d) :
    (r b).comp ((p.homogeneousHistory T ℳ d).comp (ℳ a i₀).subtype) =
      (p.homogeneousHistory U 𝓝 (Quiver.Path.Degrees.map σ p d)).comp
        ((𝓝 a (σ a i₀)).subtype.comp ((r a).restrict (hr a i₀))) := by
  classical
  induction p with
  | nil =>
    ext x
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.restrict_apply,
      Quiver.Path.Degrees.map_nil, Quiver.Path.homogeneousHistory_nil, LinearMap.id_apply]
  | @cons u v p e ih =>
    obtain ⟨d, j⟩ := d
    ext x
    have ihx := LinearMap.congr_fun (ih d hd.1) x
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.restrict_apply] at ihx ⊢
    let y : ℳ u (Quiver.Path.Degrees.terminalDegree i₀ p d) := pathTransfer ℳ C i₀ p d hd.1 x
    have hy : p.homogeneousHistory T ℳ d x = (y : M u) :=
      (coe_pathTransfer_apply ℳ C i₀ p d hd.1 x).symm
    have hmem₁ : p.homogeneousHistory T ℳ d x ∈
        ℳ u (Quiver.Path.Degrees.terminalDegree i₀ p d) :=
      hy ▸ y.property
    have hmem₂ : p.homogeneousHistory U 𝓝 (Quiver.Path.Degrees.map σ p d) (r a x) ∈
        𝓝 u (σ u (Quiver.Path.Degrees.terminalDegree i₀ p d)) :=
      ihx ▸ hr u _ (p.homogeneousHistory T ℳ d x) hmem₁
    have hadm₂ : σ u (Quiver.Path.Degrees.terminalDegree i₀ p d) ∈ I' e :=
      (F e).admissible_left hd.2
    rw [Quiver.Path.Degrees.map_cons,
      homogeneousHistory_totalTransfer_cons_apply ℳ C p e d j (x : M a) hmem₁,
      dite_eq_left hd.2,
      homogeneousHistory_totalTransfer_cons_apply 𝓝 D p e (Quiver.Path.Degrees.map σ p d)
        (σ v j) (r a x) hmem₂,
      dite_eq_left hadm₂]
    have hstep := (F e).transfer_map_of_injective (hσ e)
      ⟨Quiver.Path.Degrees.terminalDegree i₀ p d, hd.2⟩ y j
    rw [hright e] at hstep
    have hy_eq : (⟨p.homogeneousHistory T ℳ d x, hmem₁⟩ :
        ℳ u (Quiver.Path.Degrees.terminalDegree i₀ p d)) = y := Subtype.ext hy
    rw [hy_eq, ← hstep]
    exact congrArg (fun z : 𝓝 u (σ u (Quiver.Path.Degrees.terminalDegree i₀ p d)) ↦
      ((D e).transfer ⟨_, hadm₂⟩ (σ v j) z : N v))
      (Subtype.ext ((LinearMap.congr_fun (hleft e) (y : M u)).trans (hy.symm ▸ ihx)))

/-- Under injective target degree maps `σ c`, correspondence morphisms intertwine `pathTransfer`
along any arrowwise admissible trajectory `d : p.Degrees ι` (including trajectories that visit the
same vertex multiple times with different degrees). -/
theorem restrict_comp_pathTransfer {a b : Q} (i₀ : ι a) (p : Quiver.Path a b) (d : p.Degrees ι)
    (hd : IsAdmissibleDegreeHistory I i₀ p d) :
    ((r b).restrict (hr b (Quiver.Path.Degrees.terminalDegree i₀ p d))).comp
        (pathTransfer ℳ C i₀ p d hd) =
      ((LinearEquiv.ofEq _ _ (congrArg (𝓝 b) (terminalDegree_map σ i₀ p d))).toLinearMap.comp
        (pathTransfer 𝓝 D (σ a i₀) p (Quiver.Path.Degrees.map σ p d) (hd.map ℳ 𝓝 C D σ F))).comp
          ((r a).restrict (hr a i₀)) := by
  ext x
  have hm := LinearMap.congr_fun
    (map_homogeneousHistory_totalTransfer_of_isAdmissibleDegreeHistory
      ℳ 𝓝 C D r σ hr hσ F hleft hright i₀ p d hd) x
  simp only [LinearMap.comp_apply, LinearMap.restrict_apply, Submodule.subtype_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_ofEq_apply, coe_pathTransfer_apply] at hm ⊢
  exact hm

/-- An injective restriction of `r b` on the terminal homogeneous piece reflects vanishing of any
arrowwise admissible transfer history on `ℳ a i₀`. -/
theorem homogeneousHistory_totalTransfer_eq_zero_iff_of_isAdmissible
    {a b : Q} (i₀ : ι a) (p : Quiver.Path a b) (d : p.Degrees ι)
    (hd : IsAdmissibleDegreeHistory I i₀ p d)
    (hinj : Function.Injective ((r b).restrict (hr b (Quiver.Path.Degrees.terminalDegree i₀ p d))))
    (x : ℳ a i₀) :
    p.homogeneousHistory U 𝓝 (Quiver.Path.Degrees.map σ p d) (r a x) = 0 ↔
      p.homogeneousHistory T ℳ d x = 0 := by
  have he := LinearMap.congr_fun
    (map_homogeneousHistory_totalTransfer_of_isAdmissibleDegreeHistory
      ℳ 𝓝 C D r σ hr hσ F hleft hright i₀ p d hd) x
  simp only [LinearMap.comp_apply, LinearMap.restrict_apply, Submodule.subtype_apply] at he
  rw [← he, ← coe_pathTransfer_apply ℳ C i₀ p d hd x]
  constructor
  · intro hz
    have hsub : (r b).restrict (hr b (Quiver.Path.Degrees.terminalDegree i₀ p d))
        (pathTransfer ℳ C i₀ p d hd x) = 0 := Subtype.ext hz
    exact congrArg Subtype.val (hinj (hsub.trans (map_zero _).symm))
  · intro hz
    rw [hz, map_zero]

end AdmissibleIntertwine

section GlobalSupport

variable (hσ_all : ∀ q, Function.Injective (σ q))
  (F : ∀ {b c : Q} (e : b ⟶ c), Hom (C e) (D e) (σ b) (σ c))
  (hleft : ∀ {b c : Q} (e : b ⟶ c), (F e).left = r b)
  (hright : ∀ {b c : Q} (e : b ⟶ c), (F e).right = r c)
  (hrefl : ∀ {b c : Q} (e : b ⟶ c) (i : ι b), σ b i ∈ I' e → i ∈ I e)

local notation "T" => fun e ↦ totalTransfer (C e)
local notation "U" => fun e ↦ totalTransfer (D e)

include hr hσ_all F hleft hright hrefl

/-- When correspondence morphisms reflect admissible degrees and all vertex degree maps `σ q` are
injective, `r` intertwines `homogeneousHistory` at every (admissible or inadmissible) trajectory `d`
on arbitrary mixed inputs. -/
theorem homogeneousHistory_totalTransfer_intertwine_of_reflects
    {a b : Q} (p : Quiver.Path a b) (d : p.Degrees ι) :
    (r b).comp (p.homogeneousHistory T ℳ d) =
      (p.homogeneousHistory U 𝓝 (Quiver.Path.Degrees.map σ p d)).comp (r a) := by
  refine Quiver.Path.homogeneousHistory_intertwine_reindex hσ_all ?_
    (fun q i {y} hy ↦ hr q i y hy) p d
  intro u v e
  have hcomm := (F e).right_comp_totalTransfer_of_reflects_admissible (hrefl e)
  rwa [hleft e, hright e] at hcomm

private lemma homogeneousHistory_eq_zero_of_notMem_range_map
    {a b : Q} (p : Quiver.Path a b) (x : M a) {d' : p.Degrees κ}
    (hd' : d' ∉ Set.range (Quiver.Path.Degrees.map σ p)) :
    p.homogeneousHistory U 𝓝 d' (r a x) = 0 := by
  classical
  induction p with
  | nil =>
    exact (hd' ⟨PUnit.unit, Subsingleton.elim _ d'⟩).elim
  | @cons u v p e ih =>
    obtain ⟨d₁', k⟩ := d'
    by_cases h₁ : d₁' ∈ Set.range (Quiver.Path.Degrees.map σ p)
    · obtain ⟨d₁, rfl⟩ := h₁
      have hk : k ∉ Set.range (σ v) := by
        rintro ⟨j, rfl⟩
        exact hd' ⟨(d₁, j), Quiver.Path.Degrees.map_cons σ p e d₁ j⟩
      have hinter := LinearMap.congr_fun
        (homogeneousHistory_totalTransfer_intertwine_of_reflects
          ℳ 𝓝 C D r σ hr hσ_all F hleft hright hrefl p d₁) x
      have hcomm := (F e).right_comp_totalTransfer_of_reflects_admissible (hrefl e)
      rw [hleft e, hright e] at hcomm
      have hstep := LinearMap.congr_fun hcomm (p.homogeneousHistory T ℳ d₁ x)
      simp only [LinearMap.comp_apply] at hinter hstep
      rw [Quiver.Path.homogeneousHistory_cons_apply, ← hinter, ← hstep]
      let z : M v := T e (p.homogeneousHistory T ℳ d₁ x)
      rw [← TauCeti.homogeneousComponent_apply (𝓝 v) k (r v z),
        ← DirectSum.sum_support_decompose (ℳ v) z, map_sum, map_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hmem : r v (DirectSum.decompose (ℳ v) z j : M v) ∈ 𝓝 v (σ v j) :=
        hr v j _ (DirectSum.decompose (ℳ v) z j).property
      have hne : σ v j ≠ k := fun heq ↦ hk ⟨j, heq⟩
      exact TauCeti.homogeneousComponent_apply_of_mem_ne (𝓝 v) hmem hne
    · rw [Quiver.Path.homogeneousHistory_cons_apply, ih h₁, map_zero,
        DirectSum.decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero]

/-- When correspondence morphisms reflect admissible degrees and all `σ q` are injective, the
target `historySupport` of `r a x` is contained in the `Degrees.map σ p` image of the source
`historySupport` of `x`. -/
theorem historySupport_totalTransfer_reindex_subset
    {a b : Q} (p : Quiver.Path a b) (x : M a) :
    p.historySupport U 𝓝 (r a x) ⊆
      (p.historySupport T ℳ x).image (Quiver.Path.Degrees.map σ p) := by
  intro d' hd'
  rw [Quiver.Path.mem_historySupport] at hd'
  have hrange : d' ∈ Set.range (Quiver.Path.Degrees.map σ p) := by
    by_contra hnr
    exact hd' (homogeneousHistory_eq_zero_of_notMem_range_map
      ℳ 𝓝 C D r σ hr hσ_all F hleft hright hrefl p x hnr)
  obtain ⟨d, rfl⟩ := hrange
  refine Finset.mem_image.mpr ⟨d, ?_, rfl⟩
  rw [Quiver.Path.mem_historySupport]
  have hinter := LinearMap.congr_fun
    (homogeneousHistory_totalTransfer_intertwine_of_reflects
      ℳ 𝓝 C D r σ hr hσ_all F hleft hright hrefl p d) x
  simp only [LinearMap.comp_apply] at hinter
  exact fun hz ↦ hd' (by rw [← hinter, hz, map_zero])

/-- When in addition `r b` is injective at the endpoint vertex `b`, `historySupport` of `r a x`
equals the `Degrees.map σ p` image of `p.historySupport T ℳ x`. -/
theorem historySupport_totalTransfer_reindex_of_injective
    {a b : Q} (p : Quiver.Path a b) (hinj : Function.Injective (r b)) (x : M a) :
    p.historySupport U 𝓝 (r a x) =
      (p.historySupport T ℳ x).image (Quiver.Path.Degrees.map σ p) := by
  apply Finset.Subset.antisymm
    (historySupport_totalTransfer_reindex_subset ℳ 𝓝 C D r σ hr hσ_all F hleft hright hrefl p x)
  intro d' hd'
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hd'
  rw [Quiver.Path.mem_historySupport] at hd ⊢
  have hinter := LinearMap.congr_fun
    (homogeneousHistory_totalTransfer_intertwine_of_reflects
      ℳ 𝓝 C D r σ hr hσ_all F hleft hright hrefl p d) x
  simp only [LinearMap.comp_apply] at hinter
  rw [← hinter]
  exact fun hz ↦ hd (hinj (hz.trans (map_zero (r b)).symm))

end GlobalSupport

end GeneralRegrading

section Witness

private def shearForwardSummandInt : (⨁ _ : Bool, ℤ) →ₗ[ℤ] (⨁ _ : Bool, ℤ) :=
  DirectSum.toModule ℤ Bool (⨁ _ : Bool, ℤ) fun b ↦
    match b with
    | false => DirectSum.lof ℤ Bool (fun _ ↦ ℤ) false + DirectSum.lof ℤ Bool (fun _ ↦ ℤ) true
    | true => DirectSum.lof ℤ Bool (fun _ ↦ ℤ) true

private def shearInverseSummandInt : (⨁ _ : Bool, ℤ) →ₗ[ℤ] (⨁ _ : Bool, ℤ) :=
  DirectSum.toModule ℤ Bool (⨁ _ : Bool, ℤ) fun b ↦
    match b with
    | false => DirectSum.lof ℤ Bool (fun _ ↦ ℤ) false - DirectSum.lof ℤ Bool (fun _ ↦ ℤ) true
    | true => DirectSum.lof ℤ Bool (fun _ ↦ ℤ) true

private lemma shearInverse_comp_shearForward :
    shearInverseSummandInt.comp shearForwardSummandInt = LinearMap.id := by
  apply DirectSum.linearMap_ext ℤ
  intro b
  ext : 1
  cases b <;> simp [shearForwardSummandInt, shearInverseSummandInt]

private lemma shearForward_comp_shearInverse :
    shearForwardSummandInt.comp shearInverseSummandInt = LinearMap.id := by
  apply DirectSum.linearMap_ext ℤ
  intro b
  ext : 1
  cases b <;> simp [shearForwardSummandInt, shearInverseSummandInt]

private def shearEquivSummandInt : (⨁ _ : Bool, ℤ) ≃ₗ[ℤ] (⨁ _ : Bool, ℤ) :=
  LinearEquiv.ofLinearMap shearForwardSummandInt shearInverseSummandInt
    shearForward_comp_shearInverse shearInverse_comp_shearForward

private def truncateFalseCorr :
    GradedCorrespondence (B := ⨁ _ : Bool, ℤ)
      (DirectSum.summand ℤ (fun _ : Bool ↦ ℤ))
      (DirectSum.summand ℤ (fun _ : Bool ↦ ℤ))
      ({false} : Set Bool) ({false} : Set Bool) where
  left := LinearMap.id
  right := LinearMap.id
  liftLeft i := (DirectSum.summand ℤ (fun _ : Bool ↦ ℤ) i).subtype
  liftRight j := (DirectSum.summand ℤ (fun _ : Bool ↦ ℤ) j).subtype
  left_liftLeft _ := LinearMap.id_comp _
  right_liftRight _ := LinearMap.id_comp _

private def finThreeAdmissible : Fin 3 → Set Bool
  | 0 => Set.univ
  | 1 => {false}
  | 2 => {false}

private def finThreeArrowCorr : ∀ {b c : Fin 3}, (b ⟶ c) →
    GradedCorrespondence (B := ⨁ _ : Bool, ℤ)
      (DirectSum.summand ℤ (fun _ : Bool ↦ ℤ))
      (DirectSum.summand ℤ (fun _ : Bool ↦ ℤ))
      (finThreeAdmissible b) (finThreeAdmissible b)
  | 0, _, _ => graph (DirectSum.summand ℤ (fun _ : Bool ↦ ℤ))
      (DirectSum.summand ℤ (fun _ : Bool ↦ ℤ)) shearEquivSummandInt
  | 1, _, _ => truncateFalseCorr
  | 2, _, _ => truncateFalseCorr

/-- On the 3-vertex quiver `Fin 3` (`0 ⟶ 1 ⟶ 2`) with vertex modules `⨁ _ : Bool, ℤ`, there exist
arrow correspondences `C` (with `I e₁ = Set.univ` and `I e₂ = {false}`) and a degree-`false`
homogeneous generator `x₀` that splits into `2` nonzero histories across the first step (`card = 2`)
and truncates to `1` surviving admissible history across the second step (`card = 1`). -/
theorem exists_branching_truncation_historySupport_fin_three :
    ∃ (I J : ∀ {b c : Fin 3}, (b ⟶ c) → Set Bool)
      (C : ∀ {b c : Fin 3} (e : b ⟶ c),
        GradedCorrespondence (B := ⨁ _ : Bool, ℤ)
          (DirectSum.summand ℤ (fun _ : Bool ↦ ℤ))
          (DirectSum.summand ℤ (fun _ : Bool ↦ ℤ)) (I e) (J e))
      (e₁ : (0 : Fin 3) ⟶ 1) (e₂ : (1 : Fin 3) ⟶ 2) (x₀ : ⨁ _ : Bool, ℤ),
      I e₁ = Set.univ ∧ I e₂ = {false} ∧
      x₀ ∈ DirectSum.summand ℤ (fun _ : Bool ↦ ℤ) false ∧
      ((Quiver.Path.nil.cons e₁).historySupport (fun e ↦ (C e).totalTransfer)
        (fun _ ↦ DirectSum.summand ℤ (fun _ : Bool ↦ ℤ)) x₀).card = 2 ∧
      (((Quiver.Path.nil.cons e₁).cons e₂).historySupport (fun e ↦ (C e).totalTransfer)
        (fun _ ↦ DirectSum.summand ℤ (fun _ : Bool ↦ ℤ)) x₀).card = 1 := by
  let ℳ : Fin 3 → Bool → Submodule ℤ (⨁ _ : Bool, ℤ) :=
    fun _ ↦ DirectSum.summand ℤ (fun _ : Bool ↦ ℤ)
  let e₁ : (0 : Fin 3) ⟶ 1 := CategoryTheory.homOfLE (by decide)
  let e₂ : (1 : Fin 3) ⟶ 2 := CategoryTheory.homOfLE (by decide)
  let p₁ : Quiver.Path (0 : Fin 3) 1 := Quiver.Path.nil.cons e₁
  let p₂ : Quiver.Path (0 : Fin 3) 2 := p₁.cons e₂
  let x₀ : ⨁ _ : Bool, ℤ := DirectSum.lof ℤ Bool (fun _ : Bool ↦ ℤ) false 1
  have hT₁ : (finThreeArrowCorr e₁).totalTransfer = shearForwardSummandInt := by
    change (graph _ _ shearEquivSummandInt).totalTransfer = shearForwardSummandInt
    rw [graph_totalTransfer]
    rfl
  refine ⟨fun {b _} _ ↦ finThreeAdmissible b, fun {b _} _ ↦ finThreeAdmissible b,
    fun {b c} e ↦ finThreeArrowCorr e, e₁, e₂, x₀, rfl, rfl,
    DirectSum.lof_mem_summand (M := fun _ : Bool ↦ ℤ) false 1, ?_, ?_⟩
  · -- Step 1: After the first arrow `e₁`, `x₀` splits into two nonzero histories (`card = 2`).
    have hmem₁ : ∀ i : Bool, ((PUnit.unit, i) : p₁.Degrees (fun _ ↦ Bool)) ∈
        p₁.historySupport (fun e ↦ (finThreeArrowCorr e).totalTransfer) ℳ x₀ := by
      intro i
      rw [Quiver.Path.mem_historySupport]
      intro hz
      have hval := congrArg (fun z : ⨁ _ : Bool, ℤ ↦ z i) hz
      rw [Quiver.Path.homogeneousHistory_cons_apply, Quiver.Path.homogeneousHistory_nil,
        LinearMap.id_apply, hT₁, DirectSum.coe_decompose_summand, DirectSum.of_eq_same] at hval
      dsimp only [x₀, shearForwardSummandInt] at hval
      rw [DirectSum.toModule_lof, LinearMap.add_apply, DirectSum.add_apply,
        DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.zero_apply] at hval
      cases i
      · rw [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ (by decide), add_zero] at hval
        exact one_ne_zero hval
      · rw [DirectSum.of_eq_of_ne _ _ _ (by decide), DirectSum.of_eq_same, zero_add] at hval
        exact one_ne_zero hval
    have hset₁ : p₁.historySupport (fun e ↦ (finThreeArrowCorr e).totalTransfer) ℳ x₀ =
        ({(PUnit.unit, false), (PUnit.unit, true)} : Finset (p₁.Degrees (fun _ ↦ Bool))) := by
      ext ⟨u, i⟩
      have hu : u = PUnit.unit := Subsingleton.elim u PUnit.unit
      subst hu
      cases i
      · exact ⟨fun _ ↦ by simp, fun _ ↦ hmem₁ false⟩
      · exact ⟨fun _ ↦ by simp, fun _ ↦ hmem₁ true⟩
    rw [hset₁, Finset.card_pair (by decide)]
  · -- Step 2: Across `e₂`, the degree-`true` branch is inadmissible and truncates (`card = 1`).
    have hstep₁ : p₁.homogeneousHistory (fun e ↦ (finThreeArrowCorr e).totalTransfer) ℳ
        ((PUnit.unit, false) : p₁.Degrees (fun _ ↦ Bool)) x₀ = x₀ := by
      rw [Quiver.Path.homogeneousHistory_cons_apply, Quiver.Path.homogeneousHistory_nil,
        LinearMap.id_apply, hT₁, DirectSum.coe_decompose_summand]
      dsimp only [x₀, shearForwardSummandInt]
      rw [DirectSum.toModule_lof, LinearMap.add_apply, DirectSum.add_apply,
        DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.of_eq_same,
        DirectSum.of_eq_of_ne true false 1 (by decide), add_zero]
    have hT₂_x₀ : (finThreeArrowCorr e₂).totalTransfer x₀ = x₀ := by
      change truncateFalseCorr.totalTransfer x₀ = x₀
      rw [totalTransfer_apply,
        truncateFalseCorr.liftLeftTotal_of_mem
          (DirectSum.lof_mem_summand (M := fun _ : Bool ↦ ℤ) false 1),
        dite_eq_left (Set.mem_singleton false)]
      rfl
    have hset₂ : p₂.historySupport (fun e ↦ (finThreeArrowCorr e).totalTransfer) ℳ x₀ =
        ({((PUnit.unit, false), false)} : Finset (p₂.Degrees (fun _ ↦ Bool))) := by
      ext ⟨⟨u, i⟩, j⟩
      have hu : u = PUnit.unit := Subsingleton.elim u PUnit.unit
      subst hu
      rw [Quiver.Path.mem_historySupport, Finset.mem_singleton]
      cases i
      · cases j
        · refine ⟨fun _ ↦ rfl, fun _ hz ↦ ?_⟩
          have hval := congrArg (fun z : ⨁ _ : Bool, ℤ ↦ z false) hz
          rw [Quiver.Path.homogeneousHistory_cons_apply, hstep₁, hT₂_x₀,
            DirectSum.coe_decompose_summand, DirectSum.of_eq_same] at hval
          dsimp only [x₀] at hval
          rw [DirectSum.lof_eq_of, DirectSum.of_eq_same, DirectSum.zero_apply] at hval
          exact one_ne_zero hval
        · refine ⟨fun hne ↦ absurd ?_ hne, fun heq ↦
            Bool.noConfusion (congrArg Prod.snd heq)⟩
          rw [Quiver.Path.homogeneousHistory_cons_apply, hstep₁, hT₂_x₀,
            DirectSum.decompose_of_mem_ne _
              (DirectSum.lof_mem_summand (M := fun _ : Bool ↦ ℤ) false 1) (by decide)]
      · refine ⟨fun hne ↦ absurd ?_ hne, fun heq ↦
          Bool.noConfusion (congrArg (fun p ↦ p.1.2) heq)⟩
        refine homogeneousHistory_totalTransfer_eq_zero_of_not_admissible ℳ
          (fun {b c} e ↦ finThreeArrowCorr e)
          (DirectSum.lof_mem_summand (M := fun _ : Bool ↦ ℤ) false 1) p₂
          ((PUnit.unit, true), j) ?_
        rw [isAdmissibleDegreeHistory_cons]
        intro hbad
        exact Bool.noConfusion (Set.mem_singleton_iff.mp hbad.2)
    rw [hset₂, Finset.card_singleton]

end Witness

end PaperLib.GradedCorrespondence
