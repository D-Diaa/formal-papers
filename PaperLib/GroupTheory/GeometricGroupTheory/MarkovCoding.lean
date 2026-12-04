module

public import PaperLib.GroupTheory.GeometricGroupTheory.WordMetric
public import Mathlib.Combinatorics.Quiver.Path.Vertices
public import Mathlib.Combinatorics.Quiver.Path.Weight

import TauCeti.Combinatorics.Quiver.PathWeight
import TauCeti.Combinatorics.Quiver.Prefunctor

/-!
# Quiver Path Evaluation and Cannon--Gromov Markov Semigroup Codings

This module develops multiplicative path evaluation on quivers, finite rooted-path spheres, induced
subquivers, bundled quiver isomorphisms, and Cannon--Gromov Markov codings for finitely generated
monoids:

1. **Rooted quiver paths, finite path `Finset`s, and induced subquivers (`namespace Quiver`)**:
   rooted paths `Quiver.RootedPath` and `Quiver.RootedPath.weight` (built on Mathlib's
   `Quiver.Path.weight`), finite fixed-length path sets `Quiver.pathsOfLength` and
   `Quiver.rootedPathsOfLength` with `Quiver.card_rootedPathsOfLength`, and induced subquivers on
   `U : Set V` with canonical inclusion `Quiver.inducedIncl` and unique path lifting
   `Quiver.existsUnique_mapPath_inducedIncl`.
2. **Functoriality and quiver isomorphisms (`Quiver.Iso`)**: monoid-homomorphism compatibility
   `MonoidHom.map_quiverPath_weight` (building on `TauCeti`'s `Prefunctor.length_mapPath`,
   `Prefunctor.weight_mapPath`, and `Quiver.Path.weight_toPath`), bundled quiver isomorphisms
   `Quiver.Iso` with `Quiver.Iso.pathEquiv`, `Quiver.Iso.rootedPathEquiv`,
   `Quiver.Iso.rootedPathsOfLengthEquiv`, weight transport along `Quiver.Iso.pullbackLabelling`,
   and canonical finite index reindexing `Quiver.FinReindex` and `Quiver.finReindexIso`.
3. **Markov codings, spherical growth, and `[Nontrivial]` witnesses (`namespace Monoid`)**:
   arrow-label words `Quiver.Path.labelList`, `Monoid.IsMarkovCoding`, `Monoid.IsMarkovSemigroup`,
   submonoid generation `Monoid.IsMarkovCoding.closure_eq_top`, word-sphere equivalence
   `Monoid.IsMarkovCoding.wordSphereEquiv` and spherical growth identities
   `Monoid.IsMarkovCoding.card_wordSphere`, `Quiver.Iso` and canonical `Fin`-reindexing invariance,
   and the explicit 2-vertex Markov coding of `(Multiplicative ℕ, {Multiplicative.ofAdd 1})` paired
   with negative witnesses on `(Multiplicative ℕ, ∅)`.

## Main declarations

* `Quiver.RootedPath`, `Quiver.RootedPath.weight`, `Quiver.pathsOfLength`,
  `Quiver.mem_pathsOfLength`, `Quiver.rootedPathsOfLength`, `Quiver.mem_rootedPathsOfLength`,
  `Quiver.card_rootedPathsOfLength`.
* `Quiver.instQuiverSetElem`, `Quiver.inducedIncl`, `MonoidHom.map_quiverPath_weight`,
  `Prefunctor.mapPath_injective`, `Quiver.weight_mapPath_inducedIncl`,
  `Quiver.existsUnique_mapPath_inducedIncl`.
* `Quiver.Iso`, `Quiver.Iso.toPrefunctor`, `Quiver.Iso.refl`, `Quiver.Iso.symm`,
  `Quiver.Iso.trans`, `Quiver.Iso.pullbackLabelling`, `Quiver.Iso.pathEquiv`,
  `Quiver.Iso.rootedPathEquiv`, `Quiver.Iso.rootedPathsOfLengthEquiv`,
  `Quiver.Iso.card_rootedPathsOfLength`, `Quiver.FinReindex`, `Quiver.finReindexIso`.
* `Quiver.Path.labelList`, `Quiver.Path.isWordOver_labelList`, `Quiver.Path.weight_mem_closure`,
  `Monoid.IsMarkovCoding`, `Monoid.IsMarkovSemigroup`, `Monoid.IsMarkovCoding.closure_eq_top`,
  `Monoid.IsMarkovCoding.wordSphereEquiv`, `Monoid.IsMarkovCoding.card_wordSphere`,
  `Monoid.IsMarkovCoding.map_iso`, `Monoid.IsMarkovCoding.finReindex`,
  `Monoid.IsMarkovCoding.isMarkovSemigroup`.
* `Monoid.NatMarkovQuiver`, `Monoid.natMarkovRoot`, `Monoid.natMarkovLabel`,
  `Monoid.isMarkovCoding_natMarkov`, `Monoid.isMarkovSemigroup_singleton_ofAdd_one`,
  `Monoid.not_isMarkovCoding_empty`, `Monoid.not_isMarkovSemigroup_empty`,
  `Monoid.exists_nontrivial_isMarkovCoding`, `Monoid.exists_nontrivial_not_isMarkovCoding`,
  `Monoid.exists_nontrivial_isMarkovSemigroup`, `Monoid.exists_nontrivial_not_isMarkovSemigroup`.
-/

public section

open scoped BigOperators

universe v v₁ v₂ v₃ u u₁ u₂ u₃

namespace MonoidHom

/-- Monoid homomorphisms commute with multiplicative quiver path evaluation:
$f(\Pi_\xi(p)) = \Pi_{f \circ \xi}(p)$. -/
theorem map_quiverPath_weight {V : Type*} [Quiver V] {M N : Type*}
    [Monoid M] [Monoid N] (f : M →* N) (ξ : ∀ {i j : V}, (i ⟶ j) → M)
    {u v : V} (p : Quiver.Path u v) : f (p.weight ξ) = p.weight (fun e ↦ f (ξ e)) := by
  induction p with | nil => simp | cons p' e ih => simp [ih]

end MonoidHom

namespace Prefunctor

/-- If a prefunctor $F : V \to W$ is injective on vertices and on each arrow type, then
`F.mapPath` is injective between fixed endpoints. -/
theorem mapPath_injective {V : Type u₁} [Quiver.{v₁} V]
    {W : Type u₂} [Quiver.{v₂} W] {F : V ⥤q W} (hobj : Function.Injective F.obj)
    (hmap : ∀ {x y : V}, Function.Injective (@F.map x y)) {u v : V} :
    Function.Injective (F.mapPath : Quiver.Path u v → Quiver.Path (F.obj u) (F.obj v)) := by
  intro p₁ p₂ h
  induction p₁ with
  | nil => cases p₂ with | nil => rfl | cons p₂' e₂ => simp at h
  | @cons w₁ z p₁' e₁ ih =>
    cases p₂ with
    | nil => simp at h
    | @cons w₂ _ p₂' e₂ =>
      simp only [Prefunctor.mapPath_cons] at h
      obtain rfl : w₁ = w₂ := hobj (Quiver.Path.obj_eq_of_cons_eq_cons h)
      obtain rfl : p₁' = p₂' := ih (eq_of_heq (Quiver.Path.heq_of_cons_eq_cons h))
      obtain rfl : e₁ = e₂ := hmap (eq_of_heq (Quiver.Path.hom_heq_of_cons_eq_cons h))
      rfl

end Prefunctor

namespace Quiver

@[expose] section RootedPathsAndSubquivers

/-- The type $\mathcal{P}(\mathcal{Q}; u) = \Sigma v : V,\, \mathrm{Path}\, u\, v$ of all directed
paths in a quiver starting at $u \in V$. -/
abbrev RootedPath {V : Type u} [Quiver.{v} V] (u : V) : Type max u v :=
  Σ v : V, Path u v

/-- Equational unfolding of `Quiver.RootedPath`. -/
theorem rootedPath_def {V : Type u} [Quiver.{v} V] (u : V) :
    RootedPath u = (Σ v : V, Path u v) := rfl

/-- Multiplicative evaluation $\Pi_\xi(x) = \Pi_\xi(x.2)$ of a rooted path
$x \in \mathcal{P}(\mathcal{Q}; u)$ under an $M$-valued arrow labelling $\xi$. -/
def RootedPath.weight {V : Type*} [Quiver V] {M : Type*} [Monoid M] {u : V}
    (ξ : ∀ {i j : V}, (i ⟶ j) → M) (x : RootedPath u) : M :=
  x.2.weight ξ

/-- Equational unfolding of `Quiver.RootedPath.weight`. -/
theorem RootedPath.weight_def {V : Type*} [Quiver V] {M : Type*} [Monoid M] {u : V}
    (ξ : ∀ {i j : V}, (i ⟶ j) → M) (x : RootedPath u) :
    RootedPath.weight ξ x = x.2.weight ξ := rfl

/-- Evaluation of `Quiver.RootedPath.weight` on a sigma pair `⟨v, p⟩`. -/
@[simp, grind =] theorem RootedPath.weight_mk {V : Type*} [Quiver V] {M : Type*} [Monoid M]
    {u : V} (ξ : ∀ {i j : V}, (i ⟶ j) → M) (v : V) (p : Path u v) :
    RootedPath.weight ξ ⟨v, p⟩ = p.weight ξ := rfl

section FinitePaths

variable {V : Type*} [Quiver V] [Fintype V] [DecidableEq V]
  [∀ x y : V, Fintype (x ⟶ y)] [∀ x y : V, DecidableEq (x ⟶ y)]

/-- The finite set $\mathcal{P}_n(\mathcal{Q}; u, v)$ of directed paths of length $n$ from $u$ to
$v$ in a finite quiver. -/
def pathsOfLength (u v : V) : ℕ → Finset (Path u v)
  | 0 => if h : u = v then {h ▸ Path.nil} else ∅
  | n + 1 =>
    Finset.univ.biUnion fun w : V ↦
      (pathsOfLength u w n ×ˢ (Finset.univ : Finset (w ⟶ v))).image fun pe ↦ pe.1.cons pe.2

/-- Base-case unfolding of `Quiver.pathsOfLength` at length $0$. -/
theorem pathsOfLength_zero (u v : V) :
    pathsOfLength u v 0 = if h : u = v then {h ▸ Path.nil} else ∅ := rfl

/-- Step-case unfolding of `Quiver.pathsOfLength` at length $n + 1$. -/
theorem pathsOfLength_succ (u v : V) (n : ℕ) :
    pathsOfLength u v (n + 1) =
      Finset.univ.biUnion fun w : V ↦
        (pathsOfLength u w n ×ˢ (Finset.univ : Finset (w ⟶ v))).image fun pe ↦ pe.1.cons pe.2 :=
  rfl

/-- A path $p : \mathrm{Path}\, u\, v$ belongs to `Quiver.pathsOfLength u v n` if and only if
$p.\mathrm{length} = n$. -/
@[simp, grind =] theorem mem_pathsOfLength {u v : V} {n : ℕ} {p : Path u v} :
    p ∈ pathsOfLength u v n ↔ p.length = n := by
  induction n generalizing v with
  | zero =>
    rw [pathsOfLength_zero]; split_ifs with h
    · subst h; simp only [Finset.mem_singleton, Path.length_eq_zero_iff]
    · simp only [Finset.notMem_empty, false_iff]; exact fun hlen ↦ h (p.eq_of_length_zero hlen)
  | succ n ih =>
    rw [pathsOfLength_succ, Finset.mem_biUnion]; refine ⟨?_, ?_⟩
    · rintro ⟨w, _, hw⟩; rcases Finset.mem_image.mp hw with ⟨⟨p', e⟩, hpe, rfl⟩
      rw [Finset.mem_product, ih] at hpe; simp [hpe.1]
    · intro hp; cases p with
      | nil => simp at hp
      | @cons w _ p' e =>
        refine ⟨w, Finset.mem_univ w, Finset.mem_image.mpr ⟨(p', e), ?_, rfl⟩⟩
        exact Finset.mem_product.mpr ⟨ih.mpr (Nat.succ.inj hp), Finset.mem_univ e⟩

/-- The finite set $\mathcal{P}_n(\mathcal{Q}; u) = \bigsqcup_{v \in V} \mathcal{P}_n(\mathcal{Q};
u, v)$ of rooted paths of length $n$ starting at $u$ in a finite quiver. -/
def rootedPathsOfLength (u : V) (n : ℕ) : Finset (RootedPath u) :=
  Finset.univ.sigma fun v : V ↦ pathsOfLength u v n

/-- Equational unfolding of `Quiver.rootedPathsOfLength`. -/
theorem rootedPathsOfLength_def (u : V) (n : ℕ) :
    rootedPathsOfLength u n = Finset.univ.sigma fun v : V ↦ pathsOfLength u v n := rfl

/-- Membership in `Quiver.rootedPathsOfLength u n` holds iff the path has length $n$. -/
@[simp, grind =] theorem mem_rootedPathsOfLength {u : V} {n : ℕ} {x : RootedPath u} :
    x ∈ rootedPathsOfLength u n ↔ x.2.length = n := by simp [rootedPathsOfLength_def]

/-- Partitioning rooted paths of length $n$ from $u$ by their terminal vertex $v \in V$. -/
theorem card_rootedPathsOfLength (u : V) (n : ℕ) :
    (rootedPathsOfLength u n).card = ∑ v : V, (pathsOfLength u v n).card :=
  Finset.card_sigma Finset.univ fun v ↦ pathsOfLength u v n

end FinitePaths

/-- The induced subquiver structure $\mathcal{Q}|_U$ on a vertex subset $U \subseteq V$, whose
arrows between $x, y \in U$ are the ambient arrows $x.1 \longrightarrow y.1$ in $V$. -/
instance instQuiverSetElem {V : Type u} [Quiver.{v} V] (U : Set V) : Quiver.{v} U where
  Hom x y := (x : V) ⟶ (y : V)

/-- The canonical inclusion prefunctor $\iota_U : \mathcal{Q}|_U \to \mathcal{Q}$ from the induced
subquiver on $U \subseteq V$ into the ambient quiver on $V$. -/
@[simps] def inducedIncl {V : Type u} [Quiver.{v} V] (U : Set V) : U ⥤q V where
  obj x := x.1
  map e := e

/-- Path weight invariance along the induced-subquiver inclusion $\iota_U : \mathcal{Q}|_U \to
\mathcal{Q}$: $\Pi_\xi(\iota_U(p)) = \Pi_{\xi|_U}(p)$. -/
theorem weight_mapPath_inducedIncl {V : Type*} [Quiver V] {M : Type*} [Monoid M]
    (U : Set V) (ξ : ∀ {i j : V}, (i ⟶ j) → M) {x y : U} (p : Path x y) :
    ((inducedIncl U).mapPath p).weight ξ = p.weight (fun {i j : U} (e : i ⟶ j) ↦ ξ e) :=
  Prefunctor.weight_mapPath (inducedIncl U) ξ p

/-- Every path $p$ in $V$ whose visited vertices all belong to $U \subseteq V$ lifts uniquely to a
path in the induced subquiver $\mathcal{Q}|_U$. -/
theorem existsUnique_mapPath_inducedIncl {V : Type u} [Quiver.{v} V] {U : Set V}
    {u v : V} (p : Path u v) (hu : u ∈ U) (hv : v ∈ U) (hp : ∀ x ∈ p.vertices, x ∈ U) :
    ∃! q : Path (⟨u, hu⟩ : U) ⟨v, hv⟩, (inducedIncl U).mapPath q = p := by
  have hexists : ∃ q : Path (⟨u, hu⟩ : U) ⟨v, hv⟩, (inducedIncl U).mapPath q = p := by
    induction p with
    | nil => exact ⟨Path.nil, rfl⟩
    | @cons w z p' e ih =>
      have hp' : ∀ x ∈ p'.vertices, x ∈ U :=
        fun x hx ↦ hp x ((Path.mem_vertices_cons p' e).mpr (Or.inl hx))
      have hw : w ∈ U := hp' w p'.end_mem_vertices
      obtain ⟨q', hq'⟩ := ih hw hp'
      refine ⟨q'.cons (e : (⟨w, hw⟩ : U) ⟶ ⟨z, hv⟩), ?_⟩
      rw [Prefunctor.mapPath_cons, hq']; rfl
  obtain ⟨q, hq⟩ := hexists
  exact ⟨q, hq, fun _ hq' ↦
    (inducedIncl U).mapPath_injective Subtype.val_injective (fun {_ _} _ _ h ↦ h)
      (hq'.trans hq.symm)⟩

end RootedPathsAndSubquivers

section QuiverIso

private lemma cons_eq_cons_of_eq {V : Type u} [Quiver.{v} V] {a b b' c : V}
    (hb : b' = b) {p' : Path a b'} {p : Path a b} (hp : p' = hb ▸ p)
    {e' : b' ⟶ c} {e : b ⟶ c} (he : e' = homOfEq e hb.symm rfl) :
    p'.cons e' = p.cons e := by subst hb; subst hp; subst he; rfl

/-- Transport of arrow types across endpoint equalities as an equivalence. -/
@[expose, simps]
def homEquivOfEq {V : Type u} [Quiver.{v} V] {X X' Y Y' : V} (hX : X = X') (hY : Y = Y') :
    (X ⟶ Y) ≃ (X' ⟶ Y') where
  toFun f := homOfEq f hX hY
  invFun g := homOfEq g hX.symm hY.symm
  left_inv f := by simp
  right_inv g := by simp

/-- A bundled isomorphism of quivers $\Phi : \mathcal{Q} \xrightarrow{\sim} \mathcal{Q}'$,
consisting of a vertex equivalence `objEquiv : V ≃ W` and arrow equivalences
`homEquiv : (u ⟶ v) ≃ (objEquiv u ⟶ objEquiv v)` for all $u, v \in V$. -/
@[ext] structure Iso (V : Type u₁) [Quiver.{v₁} V] (W : Type u₂) [Quiver.{v₂} W] where
  /-- Equivalence on vertices. -/
  objEquiv : V ≃ W
  /-- Equivalence on arrows between each pair of vertices. -/
  homEquiv : ∀ {u v : V}, (u ⟶ v) ≃ (objEquiv u ⟶ objEquiv v)

namespace Iso

@[expose] section BasicOps

variable {V : Type u₁} [Quiver.{v₁} V] {W : Type u₂} [Quiver.{v₂} W]
  {Z : Type u₃} [Quiver.{v₃} Z]

/-- Underlying prefunctor of a quiver isomorphism. -/
abbrev toPrefunctor (Φ : Iso V W) : V ⥤q W where
  obj := Φ.objEquiv
  map := Φ.homEquiv

/-- Identity quiver isomorphism on $V$. -/
@[simps] def refl (V : Type u₁) [Quiver.{v₁} V] : Iso V V where
  objEquiv := Equiv.refl V
  homEquiv := Equiv.refl _

/-- Composition of quiver isomorphisms. -/
@[simps] def trans (Φ : Iso V W) (Ψ : Iso W Z) : Iso V Z where
  objEquiv := Φ.objEquiv.trans Ψ.objEquiv
  homEquiv := Φ.homEquiv.trans Ψ.homEquiv

/-- Inverse of a quiver isomorphism. -/
@[simps objEquiv] def symm (Φ : Iso V W) : Iso W V where
  objEquiv := Φ.objEquiv.symm
  homEquiv {w₁ w₂} :=
    (homEquivOfEq (Φ.objEquiv.apply_symm_apply w₁).symm
      (Φ.objEquiv.apply_symm_apply w₂).symm).trans Φ.homEquiv.symm

/-- Transport $\xi \circ \varphi_1^{-1}$ of an $L$-valued arrow labelling $\xi$ on $V$ across
$\Phi : \mathrm{Iso}\, V\, W$ to an $L$-valued arrow labelling on $W$. -/
def pullbackLabelling (Φ : Iso V W) {L : Type*} (ξ : ∀ {u v : V}, (u ⟶ v) → L)
    {w₁ w₂ : W} (e : w₁ ⟶ w₂) : L :=
  ξ (Φ.homEquiv.symm
    (homOfEq e (Φ.objEquiv.apply_symm_apply w₁).symm (Φ.objEquiv.apply_symm_apply w₂).symm))

/-- Equational unfolding of `Quiver.Iso.pullbackLabelling`. -/
theorem pullbackLabelling_def (Φ : Iso V W) {L : Type*} (ξ : ∀ {u v : V}, (u ⟶ v) → L)
    {w₁ w₂ : W} (e : w₁ ⟶ w₂) :
    Φ.pullbackLabelling ξ e =
      ξ (Φ.homEquiv.symm (homOfEq e (Φ.objEquiv.apply_symm_apply w₁).symm
        (Φ.objEquiv.apply_symm_apply w₂).symm)) := rfl

private lemma apply_homEquiv_symm_homOfEq (Φ : Iso V W) {L : Type*}
    (ξ : ∀ {x y : V}, (x ⟶ y) → L) {u v u' v' : V}
    (h₁ : Φ.objEquiv u' = Φ.objEquiv u) (h₂ : Φ.objEquiv v' = Φ.objEquiv v) (e : u ⟶ v) :
    ξ (Φ.homEquiv.symm (homOfEq (Φ.homEquiv e) h₁.symm h₂.symm)) = ξ e := by
  obtain rfl : u' = u := Φ.objEquiv.injective h₁
  obtain rfl : v' = v := Φ.objEquiv.injective h₂
  cases h₁; cases h₂; simp

/-- Evaluating `Φ.pullbackLabelling ξ` on `Φ.homEquiv e` recovers `ξ e`. -/
@[simp, grind =] theorem pullbackLabelling_homEquiv (Φ : Iso V W) {L : Type*}
    (ξ : ∀ {u v : V}, (u ⟶ v) → L) {u v : V} (e : u ⟶ v) :
    Φ.pullbackLabelling ξ (Φ.homEquiv e) = ξ e :=
  apply_homEquiv_symm_homOfEq Φ ξ
    (Φ.objEquiv.apply_symm_apply _) (Φ.objEquiv.apply_symm_apply _) e

end BasicOps

section PathEquiv

variable {V : Type u₁} [Quiver.{v₁} V] {W : Type u₂} [Quiver.{v₂} W]

private def invPathAux (Φ : Iso V W) {u : V} :
    ∀ {w : W}, Path (Φ.toPrefunctor.obj u) w → ∀ {v : V}, Φ.toPrefunctor.obj v = w → Path u v
  | _, Path.nil, _, hv => Φ.objEquiv.injective hv ▸ Path.nil
  | _, Path.cons (b := w₁) q' e, _, hv =>
    let hw₁ : Φ.toPrefunctor.obj (Φ.objEquiv.symm w₁) = w₁ := Φ.objEquiv.apply_symm_apply w₁
    (invPathAux Φ q' hw₁).cons (Φ.homEquiv.symm (homOfEq e hw₁.symm hv.symm))

private lemma homEquiv_symm_homOfEq_eq (Φ : Iso V W) {b b' c : V}
    (hb : b' = b) (h₁ : Φ.objEquiv b' = Φ.objEquiv b) (h₂ : Φ.objEquiv c = Φ.objEquiv c)
    (e : b ⟶ c) :
    Φ.homEquiv.symm (homOfEq (Φ.homEquiv e) h₁.symm h₂.symm) = homOfEq e hb.symm rfl := by
  subst hb; cases h₁; cases h₂; simp

private lemma invPathAux_mapPath (Φ : Iso V W) {u v : V} (p : Path u v) :
    ∀ {v' : V} (hv : Φ.toPrefunctor.obj v' = Φ.toPrefunctor.obj v),
      invPathAux Φ (Φ.toPrefunctor.mapPath p) hv = Φ.objEquiv.injective hv ▸ p := by
  induction p with
  | nil => intro v' hv; obtain rfl : v' = u := Φ.objEquiv.injective hv; rfl
  | @cons b c p' e ih =>
    intro v' hv
    obtain rfl : v' = c := Φ.objEquiv.injective hv
    cases hv
    dsimp only [Prefunctor.mapPath, invPathAux]
    have hb : Φ.objEquiv.symm (Φ.objEquiv b) = b := Φ.objEquiv.symm_apply_apply b
    have h₁ : Φ.toPrefunctor.obj (Φ.objEquiv.symm (Φ.objEquiv b)) = Φ.toPrefunctor.obj b :=
      Φ.objEquiv.apply_symm_apply (Φ.objEquiv b)
    refine cons_eq_cons_of_eq hb ?_ (homEquiv_symm_homOfEq_eq Φ hb h₁ rfl e)
    simpa [Subsingleton.elim (Φ.objEquiv.injective h₁) hb] using ih h₁

private lemma mapPath_invPathAux (Φ : Iso V W) {u : V} {w : W}
    (q : Path (Φ.toPrefunctor.obj u) w) :
    ∀ {v : V} (hv : Φ.toPrefunctor.obj v = w),
      Φ.toPrefunctor.mapPath (invPathAux Φ q hv) = hv.symm ▸ q := by
  induction q with
  | nil => intro v hv; obtain rfl : v = u := Φ.objEquiv.injective hv; cases hv; rfl
  | @cons w₁ w₂ q' e ih =>
    intro v hv; subst hv
    dsimp only [invPathAux, Prefunctor.mapPath]
    have hw₁ : Φ.toPrefunctor.obj (Φ.objEquiv.symm w₁) = w₁ := Φ.objEquiv.apply_symm_apply w₁
    exact cons_eq_cons_of_eq hw₁ (ih hw₁) (Φ.homEquiv.apply_symm_apply _)

/-- Equivalence of directed paths $\mathrm{Path}\, u\, v \simeq \mathrm{Path}\, (\Phi(u))\,
(\Phi(v))$ induced by a quiver isomorphism $\Phi$. -/
def pathEquiv (Φ : Iso V W) (u v : V) : Path u v ≃ Path (Φ.objEquiv u) (Φ.objEquiv v) where
  toFun := Φ.toPrefunctor.mapPath
  invFun q := invPathAux Φ q rfl
  left_inv p := by exact invPathAux_mapPath Φ p rfl
  right_inv q := by exact mapPath_invPathAux Φ q rfl

/-- Forward application of `Quiver.Iso.pathEquiv` equals `Φ.toPrefunctor.mapPath`. -/
@[simp, grind =] theorem pathEquiv_apply (Φ : Iso V W) (u v : V) (p : Path u v) :
    Φ.pathEquiv u v p = Φ.toPrefunctor.mapPath p := by rfl

/-- Forward application of `Quiver.Iso.pathEquiv` preserves path length. -/
@[grind =] theorem length_pathEquiv (Φ : Iso V W) (u v : V) (p : Path u v) :
    (Φ.pathEquiv u v p).length = p.length := by
  rw [pathEquiv_apply, Prefunctor.length_mapPath]

/-- Inverse of `Quiver.Iso.pathEquiv` preserves path length. -/
@[simp, grind =] theorem length_pathEquiv_symm (Φ : Iso V W) (u v : V)
    (q : Path (Φ.objEquiv u) (Φ.objEquiv v)) : ((Φ.pathEquiv u v).symm q).length = q.length := by
  rw [← Φ.length_pathEquiv u v ((Φ.pathEquiv u v).symm q), (Φ.pathEquiv u v).apply_symm_apply]

end PathEquiv

@[expose] section RootedPathEquiv

variable {V : Type u₁} [Quiver.{v₁} V] {W : Type u₂} [Quiver.{v₂} W]

/-- Equivalence of rooted path spaces $\mathcal{P}(\mathcal{Q}; v_0) \simeq
\mathcal{P}(\mathcal{Q}'; \Phi(v_0))$ induced by a quiver isomorphism $\Phi$. -/
def rootedPathEquiv (Φ : Iso V W) (v₀ : V) : RootedPath v₀ ≃ RootedPath (Φ.objEquiv v₀) :=
  Equiv.sigmaCongr Φ.objEquiv fun v ↦ Φ.pathEquiv v₀ v

/-- Terminal-vertex component of `Quiver.Iso.rootedPathEquiv`. -/
@[simp, grind =] theorem rootedPathEquiv_apply_fst (Φ : Iso V W) (v₀ : V) (x : RootedPath v₀) :
    (Φ.rootedPathEquiv v₀ x).1 = Φ.objEquiv x.1 := rfl

/-- Path component of `Quiver.Iso.rootedPathEquiv`. -/
@[simp, grind =] theorem rootedPathEquiv_apply_snd (Φ : Iso V W) (v₀ : V) (x : RootedPath v₀) :
    (Φ.rootedPathEquiv v₀ x).2 = Φ.pathEquiv v₀ x.1 x.2 := rfl

/-- Length preservation of `Quiver.Iso.rootedPathEquiv`. -/
theorem length_rootedPathEquiv (Φ : Iso V W) (v₀ : V) (x : RootedPath v₀) :
    (Φ.rootedPathEquiv v₀ x).2.length = x.2.length := by simp

/-- Inverse of `Quiver.Iso.rootedPathEquiv` preserves path length. -/
@[simp, grind =] theorem length_rootedPathEquiv_symm (Φ : Iso V W) (v₀ : V)
    (y : RootedPath (Φ.objEquiv v₀)) : ((Φ.rootedPathEquiv v₀).symm y).2.length = y.2.length := by
  rw [← Φ.length_rootedPathEquiv v₀ ((Φ.rootedPathEquiv v₀).symm y),
    (Φ.rootedPathEquiv v₀).apply_symm_apply]

end RootedPathEquiv

@[expose] section WeightInvariance

variable {V : Type*} [Quiver V] {W : Type*} [Quiver W] {M : Type*} [Monoid M]

/-- Multiplicative path evaluation is preserved under `Quiver.Iso` and
`Quiver.Iso.pullbackLabelling`: $\Pi_{\xi \circ \varphi_1^{-1}}(\Phi(p)) = \Pi_\xi(p)$. -/
theorem weight_mapPath_pullbackLabelling (Φ : Iso V W) (ξ : ∀ {u v : V}, (u ⟶ v) → M)
    {u v : V} (p : Path u v) :
    (Φ.toPrefunctor.mapPath p).weight (Φ.pullbackLabelling ξ) = p.weight ξ := by
  induction p with
  | nil => simp
  | cons p' e ih =>
    rw [Prefunctor.mapPath_cons, Path.weight_cons, Path.weight_cons, ih]
    exact congrArg (p'.weight ξ * ·) (Φ.pullbackLabelling_homEquiv ξ e)

/-- Multiplicative weight invariance on `Quiver.Iso.pathEquiv`. -/
@[grind =] theorem weight_pathEquiv (Φ : Iso V W) (ξ : ∀ {u v : V}, (u ⟶ v) → M)
    (u v : V) (p : Path u v) :
    (Φ.pathEquiv u v p).weight (Φ.pullbackLabelling ξ) = p.weight ξ :=
  Φ.weight_mapPath_pullbackLabelling ξ p

/-- Multiplicative weight invariance on `Quiver.Iso.rootedPathEquiv`. -/
theorem weight_rootedPathEquiv (Φ : Iso V W) (ξ : ∀ {u v : V}, (u ⟶ v) → M)
    (v₀ : V) (x : RootedPath v₀) :
    (Φ.rootedPathEquiv v₀ x).2.weight (Φ.pullbackLabelling ξ) = x.2.weight ξ :=
  Φ.weight_mapPath_pullbackLabelling ξ x.2

/-- Multiplicative weight invariance on inverse `Quiver.Iso.rootedPathEquiv`. -/
theorem weight_rootedPathEquiv_symm (Φ : Iso V W) (ξ : ∀ {u v : V}, (u ⟶ v) → M)
    (v₀ : V) (y : RootedPath (Φ.objEquiv v₀)) :
    (((Φ.rootedPathEquiv v₀).symm y).2).weight ξ = y.2.weight (Φ.pullbackLabelling ξ) := by
  rw [← Φ.weight_rootedPathEquiv ξ v₀ ((Φ.rootedPathEquiv v₀).symm y),
    (Φ.rootedPathEquiv v₀).apply_symm_apply]

end WeightInvariance

@[expose] section FiniteSpheres

variable {V : Type*} [Quiver V] [Fintype V] [DecidableEq V]
  [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)]
  {W : Type*} [Quiver W] [Fintype W] [DecidableEq W]
  [∀ x y : W, Fintype (x ⟶ y)] [∀ x y : W, DecidableEq (x ⟶ y)]

/-- Length-$n$ rooted-path equivalence $\mathcal{P}_n(\mathcal{Q}; v_0) \simeq
\mathcal{P}_n(\mathcal{Q}'; \Phi(v_0))$ induced by a quiver isomorphism between finite quivers. -/
def rootedPathsOfLengthEquiv (Φ : Iso V W) (v₀ : V) (n : ℕ) :
    {x // x ∈ rootedPathsOfLength v₀ n} ≃
      {y // y ∈ rootedPathsOfLength (Φ.objEquiv v₀) n} :=
  (Φ.rootedPathEquiv v₀).subtypeEquiv fun x ↦ by simp

/-- Coercion of `Quiver.Iso.rootedPathsOfLengthEquiv` on elements. -/
@[simp, grind =] theorem rootedPathsOfLengthEquiv_apply_coe (Φ : Iso V W) (v₀ : V) (n : ℕ)
    (x : {x // x ∈ rootedPathsOfLength v₀ n}) :
    (Φ.rootedPathsOfLengthEquiv v₀ n x : RootedPath (Φ.objEquiv v₀)) =
      Φ.rootedPathEquiv v₀ x.1 := rfl

/-- Coercion of `(Quiver.Iso.rootedPathsOfLengthEquiv).symm` on elements. -/
@[simp, grind =] theorem rootedPathsOfLengthEquiv_symm_apply_coe (Φ : Iso V W) (v₀ : V) (n : ℕ)
    (y : {y // y ∈ rootedPathsOfLength (Φ.objEquiv v₀) n}) :
    ((Φ.rootedPathsOfLengthEquiv v₀ n).symm y : RootedPath v₀) =
      (Φ.rootedPathEquiv v₀).symm y.1 := rfl

/-- Cardinality invariance of `Quiver.rootedPathsOfLength` across a quiver isomorphism. -/
theorem card_rootedPathsOfLength (Φ : Iso V W) (v₀ : V) (n : ℕ) :
    (rootedPathsOfLength v₀ n).card = (rootedPathsOfLength (Φ.objEquiv v₀) n).card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (Φ.rootedPathsOfLengthEquiv v₀ n)

end FiniteSpheres

end Iso

@[expose] section FinReindex

variable {V : Type*} [Quiver V] [Fintype V] [∀ u v : V, Fintype (u ⟶ v)]

/-- Canonical vertex-type wrapper `Fin (Fintype.card V)` carrying the `Fin`-indexed quiver induced
by a vertex bijection `eV : V ≃ Fin (Fintype.card V)`. -/
@[nolint unusedArguments]
def FinReindex (_ : V ≃ Fin (Fintype.card V)) : Type := Fin (Fintype.card V)

/-- Finite vertex instance on `Quiver.FinReindex`. -/
instance instFintypeFinReindex (eV : V ≃ Fin (Fintype.card V)) : Fintype (FinReindex eV) :=
  inferInstanceAs (Fintype (Fin (Fintype.card V)))

/-- Decidable vertex equality on `Quiver.FinReindex`. -/
instance instDecidableEqFinReindex (eV : V ≃ Fin (Fintype.card V)) :
    DecidableEq (FinReindex eV) := inferInstanceAs (DecidableEq (Fin (Fintype.card V)))

/-- Canonical `Quiver.{0}` structure on `Quiver.FinReindex eV` with arrow types
`Fin (Fintype.card (eV.symm i ⟶ eV.symm j))`. -/
instance instQuiverFinReindex (eV : V ≃ Fin (Fintype.card V)) : Quiver.{0} (FinReindex eV) where
  Hom i j := Fin (Fintype.card (eV.symm i ⟶ eV.symm j))

/-- Finite arrow sets on `Quiver.FinReindex`. -/
instance instFintypeHomFinReindex (eV : V ≃ Fin (Fintype.card V)) (i j : FinReindex eV) :
    Fintype (i ⟶ j) := inferInstanceAs (Fintype (Fin (Fintype.card (eV.symm i ⟶ eV.symm j))))

/-- Decidable arrow equality on `Quiver.FinReindex`. -/
instance instDecidableEqHomFinReindex (eV : V ≃ Fin (Fintype.card V)) (i j : FinReindex eV) :
    DecidableEq (i ⟶ j) :=
  inferInstanceAs (DecidableEq (Fin (Fintype.card (eV.symm i ⟶ eV.symm j))))

/-- Bundled quiver isomorphism from any finite quiver $V$ onto `Quiver.FinReindex eV` induced by
`eV : V ≃ Fin (Fintype.card V)` and arrow bijections `eHom u v : (u ⟶ v) ≃ Fin (card (u ⟶ v))`. -/
def finReindexIso (eV : V ≃ Fin (Fintype.card V))
    (eHom : ∀ u v : V, (u ⟶ v) ≃ Fin (Fintype.card (u ⟶ v))) : Iso V (FinReindex eV) where
  objEquiv := eV
  homEquiv {u v} :=
    (eHom u v).trans (finCongr (by
      have hu : eV.symm (eV u) = u := eV.symm_apply_apply u
      have hv : eV.symm (eV v) = v := eV.symm_apply_apply v
      exact Fintype.card_congr (homEquivOfEq hu.symm hv.symm)))

end FinReindex

@[expose] section PathLabelList

variable {V : Type*} [Quiver V]

/-- The ordered list of arrow labels along a directed path $p : \mathrm{Path}\, u\, v$. -/
def Path.labelList {M : Type*} (ξ : ∀ {i j : V}, (i ⟶ j) → M) {u : V} :
    ∀ {v : V}, Path u v → List M
  | _, Path.nil => []
  | _, Path.cons p e => Path.labelList ξ p ++ [ξ e]

/-- Arrow-label list of the trivial path `Path.nil`. -/
@[simp, grind =] theorem Path.labelList_nil {M : Type*} (ξ : ∀ {i j : V}, (i ⟶ j) → M) (u : V) :
    (Path.nil : Path u u).labelList ξ = [] := rfl

/-- Arrow-label list of `p.cons e`. -/
@[simp, grind =] theorem Path.labelList_cons {M : Type*} (ξ : ∀ {i j : V}, (i ⟶ j) → M)
    {u v w : V} (p : Path u v) (e : v ⟶ w) : (p.cons e).labelList ξ = p.labelList ξ ++ [ξ e] := rfl

/-- Arrow-label list of a single-arrow path `e.toPath`. -/
@[simp, grind =] theorem Path.labelList_toPath {M : Type*} (ξ : ∀ {i j : V}, (i ⟶ j) → M)
    {u v : V} (e : u ⟶ v) : (e.toPath).labelList ξ = [ξ e] := rfl

/-- Arrow-label list of a composed path `p.comp q`. -/
@[simp, grind =] theorem Path.labelList_comp {M : Type*} (ξ : ∀ {i j : V}, (i ⟶ j) → M)
    {u v w : V} (p : Path u v) (q : Path v w) :
    (p.comp q).labelList ξ = p.labelList ξ ++ q.labelList ξ := by
  induction q with | nil => simp | cons q' e ih => simp [ih]

/-- Length of `Quiver.Path.labelList` equals path length. -/
@[simp, grind =] theorem Path.length_labelList {M : Type*} (ξ : ∀ {i j : V}, (i ⟶ j) → M)
    {u v : V} (p : Path u v) : (p.labelList ξ).length = p.length := by
  induction p with | nil => rfl | cons p' _ ih => simp [ih]

/-- Monoid product of `Quiver.Path.labelList` equals `Quiver.Path.weight`. -/
@[simp, grind =] theorem Path.prod_labelList {M : Type*} [Monoid M]
    (ξ : ∀ {i j : V}, (i ⟶ j) → M) {u v : V} (p : Path u v) :
    (p.labelList ξ).prod = p.weight ξ := by
  induction p with | nil => simp | cons p' e ih => simp [ih]

/-- Whenever every arrow label lies in $O \subseteq M$, `p.labelList ξ` is a word over $O$
representing `p.weight ξ`. -/
theorem Path.isWordOver_labelList {M : Type*} [Monoid M] {O : Set M}
    {ξ : ∀ {i j : V}, (i ⟶ j) → M} (hξ : ∀ {u v : V} (e : u ⟶ v), ξ e ∈ O)
    {u v : V} (p : Path u v) : Monoid.IsWordOver O (p.labelList ξ) (p.weight ξ) := by
  induction p with
  | nil => simp
  | cons p' e ih =>
    simpa [Path.labelList_cons, Path.weight_cons] using
      ih.append (Monoid.IsWordOver.singleton (hξ e))

/-- Whenever every arrow label lies in $O \subseteq M$, every path weight lies in
`Submonoid.closure O`. -/
theorem Path.weight_mem_closure {M : Type*} [Monoid M] {O : Set M}
    {ξ : ∀ {i j : V}, (i ⟶ j) → M} (hξ : ∀ {u v : V} (e : u ⟶ v), ξ e ∈ O)
    {u v : V} (p : Path u v) : p.weight ξ ∈ Submonoid.closure O :=
  (p.isWordOver_labelList hξ).mem_closure

end PathLabelList

end QuiverIso

end Quiver

namespace Monoid

@[expose] section MarkovCodingDefs

variable {Γ : Type*} [Monoid Γ]

/-- A triple $(\mathcal{Q}, v_0, \xi)$ consisting of a quiver on $V$, a root vertex $v_0 \in V$,
and an arrow labelling $\xi$ into a monoid $\Gamma$ is a Markov coding of $(\Gamma, O)$
($O \subseteq \Gamma$) if every arrow label lies in $O$, rooted path evaluation
$(v, p) \mapsto \Pi_\xi(p)$ from $v_0$ is bijective onto $\Gamma$, and every rooted path at $v_0$
satisfies $\ell_O^{\mathrm{mon}}(\Pi_\xi(p)) = |p|$. -/
def IsMarkovCoding (O : Set Γ) {V : Type*} [Quiver V]
    (v₀ : V) (ξ : ∀ {u v : V}, (u ⟶ v) → Γ) : Prop :=
  (∀ {u v : V} (e : u ⟶ v), ξ e ∈ O) ∧
    Function.Bijective (fun x : Quiver.RootedPath v₀ ↦ x.2.weight ξ) ∧
    ∀ x : Quiver.RootedPath v₀, setWordLength O (x.2.weight ξ) = x.2.length

/-- Equational unfolding of `Monoid.IsMarkovCoding`. -/
theorem isMarkovCoding_def (O : Set Γ) {V : Type*} [Quiver V]
    (v₀ : V) (ξ : ∀ {u v : V}, (u ⟶ v) → Γ) :
    IsMarkovCoding O v₀ ξ =
      ((∀ {u v : V} (e : u ⟶ v), ξ e ∈ O) ∧
        Function.Bijective (fun x : Quiver.RootedPath v₀ ↦ x.2.weight ξ) ∧
        ∀ x : Quiver.RootedPath v₀, setWordLength O (x.2.weight ξ) = x.2.length) := rfl

/-- A pair $(\Gamma, O)$ is a Markov semigroup if $O$ is finite and $(\Gamma, O)$ admits a Markov
coding on a finite quiver. -/
def IsMarkovSemigroup (O : Set Γ) : Prop :=
  O.Finite ∧ ∃ (V : Type) (_ : Quiver.{0} V) (_ : Fintype V) (_ : ∀ u v : V, Fintype (u ⟶ v))
    (v₀ : V) (ξ : ∀ {u v : V}, (u ⟶ v) → Γ), IsMarkovCoding O v₀ ξ

/-- Equational unfolding of `Monoid.IsMarkovSemigroup`. -/
theorem isMarkovSemigroup_def (O : Set Γ) :
    IsMarkovSemigroup O =
      (O.Finite ∧ ∃ (V : Type) (_ : Quiver.{0} V) (_ : Fintype V) (_ : ∀ u v : V, Fintype (u ⟶ v))
        (v₀ : V) (ξ : ∀ {u v : V}, (u ⟶ v) → Γ), IsMarkovCoding O v₀ ξ) := rfl

/-- Logical characterization of `Monoid.IsMarkovSemigroup`. -/
@[grind =] theorem isMarkovSemigroup_iff {O : Set Γ} :
    IsMarkovSemigroup O ↔
      O.Finite ∧ ∃ (V : Type) (_ : Quiver.{0} V) (_ : Fintype V) (_ : ∀ u v : V, Fintype (u ⟶ v))
        (v₀ : V) (ξ : ∀ {u v : V}, (u ⟶ v) → Γ), IsMarkovCoding O v₀ ξ := Iff.rfl

/-- Every Markov semigroup generating set is finite. -/
theorem IsMarkovSemigroup.finite {O : Set Γ} (h : IsMarkovSemigroup O) : O.Finite := h.1

section CodingProperties

variable {O : Set Γ} {V : Type*} [Quiver V] {v₀ : V} {ξ : ∀ {u v : V}, (u ⟶ v) → Γ}

/-- Logical characterization of `Monoid.IsMarkovCoding`. -/
@[grind =] theorem isMarkovCoding_iff :
    IsMarkovCoding O v₀ ξ ↔
      (∀ {u v : V} (e : u ⟶ v), ξ e ∈ O) ∧
        Function.Bijective (fun x : Quiver.RootedPath v₀ ↦ x.2.weight ξ) ∧
        ∀ x : Quiver.RootedPath v₀, setWordLength O (x.2.weight ξ) = x.2.length := Iff.rfl

/-- Every arrow label in a Markov coding belongs to $O$. -/
theorem IsMarkovCoding.label_mem (h : IsMarkovCoding O v₀ ξ) {u v : V} (e : u ⟶ v) : ξ e ∈ O :=
  h.1 e

/-- Rooted path evaluation in a Markov coding is bijective onto $\Gamma$. -/
theorem IsMarkovCoding.bijective (h : IsMarkovCoding O v₀ ξ) :
    Function.Bijective (fun x : Quiver.RootedPath v₀ ↦ x.2.weight ξ) := h.2.1

/-- Every rooted path in a Markov coding evaluates to an element whose $O$-word length equals its
path length. -/
theorem IsMarkovCoding.setWordLength_eq (h : IsMarkovCoding O v₀ ξ) (x : Quiver.RootedPath v₀) :
    setWordLength O (x.2.weight ξ) = x.2.length := h.2.2 x

/-- The arrow-label word of every rooted path in a Markov coding is $O$-geodesic. -/
theorem IsMarkovCoding.isGeodesicWord_labelList (h : IsMarkovCoding O v₀ ξ)
    (x : Quiver.RootedPath v₀) : IsGeodesicWord O (x.2.labelList ξ) :=
  ⟨(x.2.isWordOver_labelList h.1).1, by simp [h.setWordLength_eq x]⟩

/-- If $(\Gamma, O)$ admits a Markov coding, then $O$ generates $\Gamma$ as a monoid
(`Submonoid.closure O = ⊤`). -/
theorem IsMarkovCoding.closure_eq_top (h : IsMarkovCoding O v₀ ξ) : Submonoid.closure O = ⊤ :=
  eq_top_iff.mpr fun g _ ↦
    let ⟨x, hx⟩ := h.bijective.surjective g
    hx ▸ Quiver.Path.weight_mem_closure h.1 x.2

/-- Equivalence $\mathcal{P}(\mathcal{Q}; v_0) \simeq \Gamma$ induced by a Markov coding. -/
noncomputable def IsMarkovCoding.rootedPathEquiv (h : IsMarkovCoding O v₀ ξ) :
    Quiver.RootedPath v₀ ≃ Γ :=
  Equiv.ofBijective (fun x ↦ x.2.weight ξ) h.bijective

/-- Forward evaluation of `Monoid.IsMarkovCoding.rootedPathEquiv`. -/
@[simp, grind =] theorem IsMarkovCoding.rootedPathEquiv_apply (h : IsMarkovCoding O v₀ ξ)
    (x : Quiver.RootedPath v₀) : h.rootedPathEquiv x = x.2.weight ξ := rfl

/-- Weight of the inverse `Monoid.IsMarkovCoding.rootedPathEquiv` equals the target element. -/
@[simp, grind =] theorem IsMarkovCoding.weight_rootedPathEquiv_symm (h : IsMarkovCoding O v₀ ξ)
    (g : Γ) : (h.rootedPathEquiv.symm g).2.weight ξ = g :=
  h.rootedPathEquiv.apply_symm_apply g

/-- Path length of `h.rootedPathEquiv.symm g` equals `Monoid.setWordLength O g`. -/
@[simp, grind =] theorem IsMarkovCoding.length_rootedPathEquiv_symm (h : IsMarkovCoding O v₀ ξ)
    (g : Γ) : (h.rootedPathEquiv.symm g).2.length = setWordLength O g := by
  rw [← h.setWordLength_eq (h.rootedPathEquiv.symm g), h.weight_rootedPathEquiv_symm]

/-- Transport of a Markov coding across any quiver isomorphism `Φ : Quiver.Iso V W`. -/
theorem IsMarkovCoding.map_iso {W : Type*} [Quiver W] (h : IsMarkovCoding O v₀ ξ)
    (Φ : Quiver.Iso V W) : IsMarkovCoding O (Φ.objEquiv v₀) (Φ.pullbackLabelling ξ) := by
  refine ⟨fun _ ↦ h.1 _, ⟨?_, ?_⟩, fun y ↦ ?_⟩
  · intro y₁ y₂ hy
    apply (Φ.rootedPathEquiv v₀).symm.injective
    apply h.bijective.1
    simpa [Φ.weight_rootedPathEquiv_symm ξ v₀] using hy
  · intro g
    obtain ⟨x, hx⟩ := h.bijective.2 g
    exact ⟨Φ.rootedPathEquiv v₀ x, (Φ.weight_rootedPathEquiv ξ v₀ x).trans hx⟩
  · rw [← Φ.weight_rootedPathEquiv_symm ξ v₀ y, h.setWordLength_eq,
      Φ.length_rootedPathEquiv_symm v₀ y]

/-- Reindexing any finite-quiver Markov coding onto canonical `Fin`-indexed vertex and arrow sets
`Quiver.FinReindex eV`. -/
theorem IsMarkovCoding.finReindex [Fintype V] [∀ u v : V, Fintype (u ⟶ v)]
    (h : IsMarkovCoding O v₀ ξ) (eV : V ≃ Fin (Fintype.card V))
    (eHom : ∀ u v : V, (u ⟶ v) ≃ Fin (Fintype.card (u ⟶ v))) :
    IsMarkovCoding O ((Quiver.finReindexIso eV eHom).objEquiv v₀)
      ((Quiver.finReindexIso eV eHom).pullbackLabelling ξ) :=
  h.map_iso (Quiver.finReindexIso eV eHom)

/-- Any Markov coding of a finite subset $O \subseteq \Gamma$ on a finite quiver (in arbitrary
vertex and arrow universes) witnesses `Monoid.IsMarkovSemigroup O`. -/
theorem IsMarkovCoding.isMarkovSemigroup (hO : O.Finite) [Finite V] [∀ u v : V, Finite (u ⟶ v)]
    (h : IsMarkovCoding O v₀ ξ) : IsMarkovSemigroup O := by
  classical
  cases nonempty_fintype V
  have := fun u v : V ↦ Fintype.ofFinite (u ⟶ v)
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let eHom : ∀ u v : V, (u ⟶ v) ≃ Fin (Fintype.card (u ⟶ v)) :=
    fun u v ↦ Fintype.equivFin (u ⟶ v)
  exact ⟨hO, Quiver.FinReindex eV, inferInstance, inferInstance, inferInstance,
    (Quiver.finReindexIso eV eHom).objEquiv v₀,
    (Quiver.finReindexIso eV eHom).pullbackLabelling ξ, h.finReindex eV eHom⟩

end CodingProperties

/-- Every Markov semigroup generating set $O$ generates the ambient monoid $\Gamma$. -/
theorem IsMarkovSemigroup.closure_eq_top {O : Set Γ} (h : IsMarkovSemigroup O) :
    Submonoid.closure O = ⊤ := by
  obtain ⟨_, _, _, _, _, _, _, hcod⟩ := h; exact hcod.closure_eq_top

end MarkovCodingDefs

@[expose] section WordSphereGrowth

variable {Γ : Type*} [Monoid Γ] [DecidableEq Γ] {O : Finset Γ}
  {V : Type*} [Quiver V] [Fintype V] [DecidableEq V]
  [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)]
  {v₀ : V} {ξ : ∀ {u v : V}, (u ⟶ v) → Γ}

/-- Canonical restriction of a Markov coding to a bijection between length-$n$ rooted paths
$\mathcal{P}_n(\mathcal{Q}; v_0)$ and the monoid word sphere $\Sigma_O(n)$. -/
noncomputable def IsMarkovCoding.wordSphereEquiv
    (h : IsMarkovCoding (O : Set Γ) v₀ ξ) (n : ℕ) :
    {x // x ∈ Quiver.rootedPathsOfLength v₀ n} ≃ {g // g ∈ wordSphere O n} :=
  h.rootedPathEquiv.subtypeEquiv fun x ↦ by
    simp only [Quiver.mem_rootedPathsOfLength, mem_wordSphere_iff, rootedPathEquiv_apply]
    exact ⟨fun hlen ↦ ⟨Quiver.Path.weight_mem_closure h.1 x.2, (h.setWordLength_eq x).trans hlen⟩,
      fun ⟨_, hlen⟩ ↦ (h.setWordLength_eq x).symm.trans hlen⟩

/-- Forward evaluation of `Monoid.IsMarkovCoding.wordSphereEquiv`. -/
@[simp, grind =] theorem IsMarkovCoding.wordSphereEquiv_apply_coe
    (h : IsMarkovCoding (O : Set Γ) v₀ ξ) (n : ℕ)
    (x : {x // x ∈ Quiver.rootedPathsOfLength v₀ n}) :
    (h.wordSphereEquiv n x : Γ) = x.1.2.weight ξ := rfl

/-- Inverse evaluation of `Monoid.IsMarkovCoding.wordSphereEquiv`. -/
@[simp, grind =] theorem IsMarkovCoding.wordSphereEquiv_symm_apply_coe
    (h : IsMarkovCoding (O : Set Γ) v₀ ξ) (n : ℕ) (g : {g // g ∈ wordSphere O n}) :
    ((h.wordSphereEquiv n).symm g : Quiver.RootedPath v₀) = h.rootedPathEquiv.symm g.1 := rfl

/-- Spherical growth identity (rooted-path form): $|\Sigma_O(n)| = |\mathcal{P}_n(\mathcal{Q};
v_0)|$. -/
theorem IsMarkovCoding.card_wordSphere_eq_card_rootedPathsOfLength
    (h : IsMarkovCoding (O : Set Γ) v₀ ξ) (n : ℕ) :
    (wordSphere O n).card = (Quiver.rootedPathsOfLength v₀ n).card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (h.wordSphereEquiv n).symm

/-- Spherical growth identity (terminal-vertex sum form):
$|\Sigma_O(n)| = \sum_{v \in V} |\mathcal{P}_n(\mathcal{Q}; v_0, v)|$. -/
theorem IsMarkovCoding.card_wordSphere (h : IsMarkovCoding (O : Set Γ) v₀ ξ) (n : ℕ) :
    (wordSphere O n).card = ∑ v : V, (Quiver.pathsOfLength v₀ v n).card :=
  (h.card_wordSphere_eq_card_rootedPathsOfLength n).trans (Quiver.card_rootedPathsOfLength v₀ n)

end WordSphereGrowth

@[expose] section Witnesses

/-- Two-vertex quiver carrier $\{0, 1\}$ for the canonical Markov coding of
`(Multiplicative ℕ, {Multiplicative.ofAdd 1})`. -/
def NatMarkovQuiver : Type := Fin 2

/-- Finite vertex set instance on `Monoid.NatMarkovQuiver`. -/
instance instFintypeNatMarkovQuiver : Fintype NatMarkovQuiver := inferInstanceAs (Fintype (Fin 2))

/-- Decidable vertex equality on `Monoid.NatMarkovQuiver`. -/
instance instDecidableEqNatMarkovQuiver : DecidableEq NatMarkovQuiver :=
  inferInstanceAs (DecidableEq (Fin 2))

/-- Nontriviality of `Monoid.NatMarkovQuiver`. -/
instance instNontrivialNatMarkovQuiver : Nontrivial NatMarkovQuiver :=
  inferInstanceAs (Nontrivial (Fin 2))

/-- Root vertex $0$ of `Monoid.NatMarkovQuiver`. -/
def natMarkovRoot : NatMarkovQuiver := (0 : Fin 2)

/-- Equational unfolding of `Monoid.natMarkovRoot`. -/
theorem natMarkovRoot_def : natMarkovRoot = (0 : Fin 2) := rfl

/-- Loop vertex $1$ of `Monoid.NatMarkovQuiver`. -/
def natMarkovLoop : NatMarkovQuiver := (1 : Fin 2)

/-- Equational unfolding of `Monoid.natMarkovLoop`. -/
theorem natMarkovLoop_def : natMarkovLoop = (1 : Fin 2) := rfl

/-- Quiver structure on `Monoid.NatMarkovQuiver` with a single arrow $0 \to 1$ and a single loop
$1 \to 1$ (and no arrows targeting $0$). -/
instance instQuiverNatMarkovQuiver : Quiver.{0} NatMarkovQuiver where
  Hom _ j := { u : Unit // u = () ∧ j = natMarkovLoop }

/-- Finite arrow sets on `Monoid.NatMarkovQuiver`. -/
instance instFintypeHomNatMarkovQuiver (i j : NatMarkovQuiver) : Fintype (i ⟶ j) :=
  inferInstanceAs (Fintype { u : Unit // u = () ∧ j = natMarkovLoop })

/-- Decidable arrow equality on `Monoid.NatMarkovQuiver`. -/
instance instDecidableEqHomNatMarkovQuiver (i j : NatMarkovQuiver) : DecidableEq (i ⟶ j) :=
  inferInstanceAs (DecidableEq { u : Unit // u = () ∧ j = natMarkovLoop })

/-- Constant generator labelling $\xi(e) = \mathrm{ofAdd}(1)$ on `Monoid.NatMarkovQuiver`. -/
def natMarkovLabel {i j : NatMarkovQuiver} (_ : i ⟶ j) : Multiplicative ℕ :=
  Multiplicative.ofAdd 1

/-- Evaluation of `Monoid.natMarkovLabel` on any arrow. -/
@[simp, grind =] theorem natMarkovLabel_apply {i j : NatMarkovQuiver} (e : i ⟶ j) :
    natMarkovLabel e = Multiplicative.ofAdd 1 := rfl

private def natMarkovRootedPath : ℕ → Quiver.RootedPath natMarkovRoot
  | 0 => ⟨natMarkovRoot, Quiver.Path.nil⟩
  | n + 1 => ⟨natMarkovLoop, (natMarkovRootedPath n).2.cons ⟨(), rfl, rfl⟩⟩

private lemma weight_natMarkovRootedPath :
    ∀ n : ℕ, (natMarkovRootedPath n).2.weight natMarkovLabel = Multiplicative.ofAdd n
  | 0 => by simp [natMarkovRootedPath]
  | n + 1 => by
    rw [natMarkovRootedPath, Quiver.Path.weight_cons, weight_natMarkovRootedPath n,
      natMarkovLabel_apply, ← ofAdd_add]

private lemma eq_natMarkovRootedPath (x : Quiver.RootedPath natMarkovRoot) :
    x = natMarkovRootedPath x.2.length := by
  rcases x with ⟨v, p⟩
  induction p with
  | nil => rfl
  | @cons w z p' e ih =>
    rcases e with ⟨⟨⟩, -, hz⟩; subst hz
    dsimp only [Quiver.Path.length, natMarkovRootedPath]
    rw [← ih]

private lemma prod_eq_ofAdd_length_of_all_one :
    ∀ {w : List (Multiplicative ℕ)},
      (∀ a ∈ w, a = Multiplicative.ofAdd 1) → w.prod = Multiplicative.ofAdd w.length
  | [], _ => rfl
  | a :: l, hw => by
    rw [List.prod_cons, hw a List.mem_cons_self,
      prod_eq_ofAdd_length_of_all_one fun x hx ↦ hw x (List.mem_cons_of_mem a hx),
      ← ofAdd_add, List.length_cons, Nat.add_comm]

/-- Explicit 2-vertex Markov coding of `(Multiplicative ℕ, {Multiplicative.ofAdd 1})` on
`Monoid.NatMarkovQuiver`. -/
theorem isMarkovCoding_natMarkov :
    IsMarkovCoding ({Multiplicative.ofAdd 1} : Set (Multiplicative ℕ))
      natMarkovRoot natMarkovLabel := by
  refine ⟨fun _ ↦ Set.mem_singleton _, ⟨?_, ?_⟩, fun x ↦ ?_⟩
  · intro x₁ x₂ hx
    have h₁ : x₁.2.weight natMarkovLabel = Multiplicative.ofAdd x₁.2.length := by
      conv_lhs => rw [eq_natMarkovRootedPath x₁]; exact weight_natMarkovRootedPath _
    have h₂ : x₂.2.weight natMarkovLabel = Multiplicative.ofAdd x₂.2.length := by
      conv_lhs => rw [eq_natMarkovRootedPath x₂]; exact weight_natMarkovRootedPath _
    have hlen : x₁.2.length = x₂.2.length :=
      Multiplicative.ofAdd.injective (h₁.symm.trans (hx.trans h₂))
    rw [eq_natMarkovRootedPath x₁, eq_natMarkovRootedPath x₂, hlen]
  · intro g
    exact ⟨natMarkovRootedPath (Multiplicative.toAdd g),
      (weight_natMarkovRootedPath _).trans (ofAdd_toAdd g)⟩
  · have hwx : x.2.weight natMarkovLabel = Multiplicative.ofAdd x.2.length := by
      conv_lhs => rw [eq_natMarkovRootedPath x]; exact weight_natMarkovRootedPath _
    rw [hwx]
    refine le_antisymm ?_ ?_
    · have hw := x.2.isWordOver_labelList (O := {Multiplicative.ofAdd 1})
        (ξ := natMarkovLabel) fun _ ↦ Set.mem_singleton _
      rw [hwx] at hw
      exact (setWordLength_le_length hw).trans_eq (x.2.length_labelList natMarkovLabel)
    · have hcl : Multiplicative.ofAdd x.2.length ∈
          Submonoid.closure ({Multiplicative.ofAdd 1} : Set (Multiplicative ℕ)) :=
        hwx ▸ Quiver.Path.weight_mem_closure (fun _ ↦ Set.mem_singleton _) x.2
      obtain ⟨w, ⟨hwO, hprod⟩, hlen⟩ := exists_isWordOver_length_eq_setWordLength hcl
      have hall : ∀ a ∈ w, a = Multiplicative.ofAdd 1 :=
        fun a ha ↦ Set.mem_singleton_iff.mp (hwO a ha)
      have heq := Multiplicative.ofAdd.injective
        ((prod_eq_ofAdd_length_of_all_one hall).symm.trans hprod)
      omega

/-- `(Multiplicative ℕ, {Multiplicative.ofAdd 1})` is a Markov semigroup. -/
theorem isMarkovSemigroup_singleton_ofAdd_one :
    IsMarkovSemigroup ({Multiplicative.ofAdd 1} : Set (Multiplicative ℕ)) :=
  isMarkovCoding_natMarkov.isMarkovSemigroup (Set.finite_singleton _)

/-- No nontrivial monoid admits a Markov coding over the empty generating set $\varnothing$. -/
theorem not_isMarkovCoding_empty_of_nontrivial {Γ : Type*} [Monoid Γ] [Nontrivial Γ]
    {V : Type*} [Quiver V] (v₀ : V) (ξ : ∀ {u v : V}, (u ⟶ v) → Γ) :
    ¬ IsMarkovCoding (∅ : Set Γ) v₀ ξ := by
  intro h
  have htop : Submonoid.closure (∅ : Set Γ) = ⊤ := h.closure_eq_top
  rw [Submonoid.closure_empty] at htop
  obtain ⟨g, hg⟩ := exists_ne (1 : Γ)
  exact hg (Submonoid.mem_bot.mp (htop.symm ▸ Submonoid.mem_top g))

/-- Negative `[Nontrivial]` witness: `(Multiplicative ℕ, ∅)` admits no Markov coding on
`Monoid.NatMarkovQuiver`. -/
theorem not_isMarkovCoding_empty (ξ : ∀ {u v : NatMarkovQuiver}, (u ⟶ v) → Multiplicative ℕ) :
    ¬ IsMarkovCoding (∅ : Set (Multiplicative ℕ)) natMarkovRoot ξ :=
  not_isMarkovCoding_empty_of_nontrivial natMarkovRoot ξ

/-- No nontrivial monoid is a Markov semigroup with respect to the empty subset $\varnothing$. -/
theorem not_isMarkovSemigroup_empty_of_nontrivial {Γ : Type*} [Monoid Γ] [Nontrivial Γ] :
    ¬ IsMarkovSemigroup (∅ : Set Γ) := by
  rintro ⟨_, V, _, _, _, v₀, ξ, h⟩
  exact not_isMarkovCoding_empty_of_nontrivial v₀ ξ h

/-- Negative `[Nontrivial]` witness: `(Multiplicative ℕ, ∅)` is not a Markov semigroup. -/
theorem not_isMarkovSemigroup_empty : ¬ IsMarkovSemigroup (∅ : Set (Multiplicative ℕ)) :=
  not_isMarkovSemigroup_empty_of_nontrivial

/-- Positive existential `[Nontrivial]` witness for `Monoid.IsMarkovCoding`. -/
theorem exists_nontrivial_isMarkovCoding :
    ∃ (Γ : Type) (_ : Monoid Γ) (_ : Nontrivial Γ) (O : Set Γ) (V : Type) (_ : Quiver.{0} V)
      (_ : Fintype V) (_ : ∀ u v : V, Fintype (u ⟶ v)) (_ : Nontrivial V) (v₀ : V)
      (ξ : ∀ {u v : V}, (u ⟶ v) → Γ), IsMarkovCoding O v₀ ξ :=
  ⟨Multiplicative ℕ, inferInstance, inferInstance, {Multiplicative.ofAdd 1}, NatMarkovQuiver,
    inferInstance, inferInstance, inferInstance, inferInstance, natMarkovRoot, natMarkovLabel,
    isMarkovCoding_natMarkov⟩

/-- Negative existential `[Nontrivial]` witness for `Monoid.IsMarkovCoding`. -/
theorem exists_nontrivial_not_isMarkovCoding :
    ∃ (Γ : Type) (_ : Monoid Γ) (_ : Nontrivial Γ) (O : Set Γ) (V : Type) (_ : Quiver.{0} V)
      (_ : Fintype V) (_ : ∀ u v : V, Fintype (u ⟶ v)) (_ : Nontrivial V) (v₀ : V)
      (ξ : ∀ {u v : V}, (u ⟶ v) → Γ), ¬ IsMarkovCoding O v₀ ξ :=
  ⟨Multiplicative ℕ, inferInstance, inferInstance, ∅, NatMarkovQuiver, inferInstance,
    inferInstance, inferInstance, inferInstance, natMarkovRoot, natMarkovLabel,
    not_isMarkovCoding_empty natMarkovLabel⟩

/-- Positive existential `[Nontrivial]` witness for `Monoid.IsMarkovSemigroup`. -/
theorem exists_nontrivial_isMarkovSemigroup :
    ∃ (Γ : Type) (_ : Monoid Γ) (_ : Nontrivial Γ) (O : Set Γ), IsMarkovSemigroup O :=
  ⟨Multiplicative ℕ, inferInstance, inferInstance, {Multiplicative.ofAdd 1},
    isMarkovSemigroup_singleton_ofAdd_one⟩

/-- Negative existential `[Nontrivial]` witness for `Monoid.IsMarkovSemigroup`. -/
theorem exists_nontrivial_not_isMarkovSemigroup :
    ∃ (Γ : Type) (_ : Monoid Γ) (_ : Nontrivial Γ) (O : Set Γ), ¬ IsMarkovSemigroup O :=
  ⟨Multiplicative ℕ, inferInstance, inferInstance, ∅, not_isMarkovSemigroup_empty⟩

end Witnesses

end Monoid

end
