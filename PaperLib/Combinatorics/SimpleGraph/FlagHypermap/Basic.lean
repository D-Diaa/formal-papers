module

public import PaperLib.Combinatorics.Graph.Bipartite
public import TauCeti.Combinatorics.Enumerative.PerfectMatching

/-!
# Flag Hypermaps, Cell Quotients, Valences, Bipartiteness, Orientability, and Isomorphisms

A **flag hypermap** (the $\tau$-model of a combinatorial hypermap on a possibly non-orientable
surface) is a flag type `X` with three fixed-point-free involutions `tau0, tau1, tau2`
(`TauCeti.IsPerfectMatching`); vertices, hyperedges, and faces are the `⟨tau1, tau2⟩`,
`⟨tau0, tau2⟩`, and `⟨tau0, tau1⟩` orbits. All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.MulAction.decidableRelOrbitRelClosurePair`: computable decidability of the
  two-involution orbit relation on a finite type.
* `PaperLib.FlagHypermap`: a three-involution flag hypermap `(tau0, tau1, tau2)` on a flag type.
* `PaperLib.FlagHypermap.vertexGroup`, `PaperLib.FlagHypermap.edgeGroup`,
  `PaperLib.FlagHypermap.faceGroup`, `PaperLib.FlagHypermap.monodromyGroup`: cell-stabilizing
  subgroups and the full monodromy group.
* `PaperLib.FlagHypermap.Vertex`, `PaperLib.FlagHypermap.Hyperedge`, `PaperLib.FlagHypermap.Face`,
  `PaperLib.FlagHypermap.Tau0Edge`, `PaperLib.FlagHypermap.Tau1Edge`,
  `PaperLib.FlagHypermap.Tau2Edge`: cell orbit quotients and involution-pair edge quotients.
* `PaperLib.FlagHypermap.IsConnected`, `PaperLib.FlagHypermap.vertexValence`,
  `PaperLib.FlagHypermap.hyperedgeValence`, `PaperLib.FlagHypermap.faceValence`,
  `PaperLib.FlagHypermap.IsEulerian`, `PaperLib.FlagHypermap.eulerChar`: connectedness, valences,
  Eulerian condition, and Euler characteristic.
* `PaperLib.FlagHypermap.vertexAdjGraph`, `PaperLib.FlagHypermap.IsBipartite`,
  `PaperLib.FlagHypermap.IsOrientable`, `PaperLib.FlagHypermap.Iso`: vertex-adjacency multigraph,
  bipartiteness, orientability, and flag-hypermap isomorphisms.

## Main results

* `PaperLib.MulAction.orbitRel_closure_pair_iff`,
  `PaperLib.MulAction.orbitRel_closure_pair_permCongr`,
  `PaperLib.MulAction.even_card_orbit_of_isPerfectMatching`,
  `PaperLib.MulAction.card_orbit_eq_two_mul_minimalPeriod`: two-involution orbit characterization,
  even cardinality, and minimal-period formula.
* `PaperLib.IsPerfectMatching.two_mul_card_quotient_sameCycle`,
  `PaperLib.IsPerfectMatching.filter_sameCycle_eq_pair`,
  `PaperLib.IsPerfectMatching.card_filter_sameCycle_eq_two`: pair-orbit counting for perfect
  matchings.
* `PaperLib.FlagHypermap.sum_vertexValence`, `PaperLib.FlagHypermap.sum_hyperedgeValence`,
  `PaperLib.FlagHypermap.sum_faceValence`, `PaperLib.FlagHypermap.even_card_flags`: handshaking
  identities and flag-count parity.
* `PaperLib.FlagHypermap.isBipartite_iff_exists_sign`,
  `PaperLib.FlagHypermap.isEulerian_iff_four_dvd_vertexFlagCount`: sign characterization of
  bipartiteness and flag-count divisibility characterization of Eulerian hypermaps.
* `PaperLib.FlagHypermap.Iso.isConnected_iff`, `PaperLib.FlagHypermap.Iso.isBipartite_iff`,
  `PaperLib.FlagHypermap.Iso.isOrientable_iff`, `PaperLib.FlagHypermap.Iso.isEulerian_iff`,
  `PaperLib.FlagHypermap.Iso.eulerChar_eq`: isomorphism invariance of hypermap invariants.

## Implementation notes

The companion exposition and bibliographic annotations live at and
`annotations/PaperLib/Combinatorics/SimpleGraph/FlagHypermap/Basic.jsonl`.

## References

* T. R. S. Walsh, *Hypermaps versus bipartite maps*, J. Combin. Theory Ser. B **18** (1975),
  155–163, `doi:10.1016/0095-8956(75)90042-8`.
* G. A. Jones and D. Singerman, *Theory of maps on orientable surfaces*, Proc. London Math. Soc.
  **37** (1978), 273–307, `doi:10.1112/plms/s3-37.2.273`.
* R. P. Bryant and D. Singerman, *Foundations of the theory of maps on surfaces with boundary*,
  Quart. J. Math. **36** (1985), 17–41, `doi:10.1093/qmath/36.1.17`.
* B. Mohar and C. Thomassen, *Graphs on Surfaces*, Johns Hopkins University Press, 2001,
  `doi:10.56021/9780801866890`.
* S. K. Lando and A. K. Zvonkin, *Graphs on Surfaces and Their Applications*, Springer, 2004,
  `doi:10.1007/978-3-540-38361-1`.
* J. A. Ellis-Monaghan and I. Moffatt, *Graphs on Surfaces*, Springer, 2013,
  `doi:10.1007/978-1-4614-6971-1`.
-/

public section
namespace PaperLib
open TauCeti
open scoped Graph
universe u v w

/-! ### Two-involution orbit infrastructure -/
namespace MulAction

private theorem orbitRel_closure_pair_iff_eqvGen {X : Type*} {f g : Equiv.Perm X} {x y : X} :
    _root_.MulAction.orbitRel (Subgroup.closure {f, g}) X x y ↔
      Relation.EqvGen (fun a b ↦ b = g a ∨ b = f a) x y := by
  constructor
  · intro h; rw [_root_.MulAction.orbitRel_apply, _root_.MulAction.mem_orbit_iff] at h
    rcases h with ⟨⟨k, hk⟩, hkx⟩
    suffices ∀ m ∈ Subgroup.closure {f, g}, ∀ z : X,
        Relation.EqvGen (fun a b ↦ b = g a ∨ b = f a) (m z) z from hkx ▸ this k hk y
    intro m hm; induction hm using Subgroup.closure_induction with
    | mem z hz =>
      intro w; rcases Set.mem_insert_iff.mp hz with rfl | hz
      · exact (Relation.EqvGen.rel w (z w) (Or.inr rfl)).symm
      · rw [Set.mem_singleton_iff.mp hz]; exact (Relation.EqvGen.rel w (g w) (Or.inl rfl)).symm
    | one => exact fun w ↦ Relation.EqvGen.refl w
    | mul a b _ _ iha ihb =>
      intro w; rw [Equiv.Perm.mul_apply]; exact Relation.EqvGen.trans _ _ _ (iha (b w)) (ihb w)
    | inv a _ iha => intro w; simpa using (iha (a⁻¹ w)).symm
  · intro h; induction h with
    | rel _ _ hab =>
      rcases hab with rfl | rfl <;> exact Setoid.symm' (_root_.MulAction.orbitRel _ X)
        (_root_.MulAction.orbitRel_apply.mpr ⟨⟨_, Subgroup.subset_closure (by simp)⟩, rfl⟩)
    | refl a => exact Setoid.refl' (_root_.MulAction.orbitRel _ X) a
    | symm _ _ _ ih => exact Setoid.symm' (_root_.MulAction.orbitRel _ X) ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Setoid.trans' (_root_.MulAction.orbitRel _ X) ih₁ ih₂

/-- Two elements lie in the same orbit of `⟨f, g⟩` iff `y` lies in the `(f * g)`-cycle of `x` or
of `g x`. -/
theorem orbitRel_closure_pair_iff {X : Type*} {f g : Equiv.Perm X}
    (hf : Function.Involutive f) (hg : Function.Involutive g) {x y : X} :
    _root_.MulAction.orbitRel (Subgroup.closure {f, g}) X x y ↔
      (f * g).SameCycle x y ∨ (f * g).SameCycle (g x) y :=
  orbitRel_closure_pair_iff_eqvGen.trans (hf.eqvGen_iff_sameCycle hg)

/-- Transporting two involutions along an equivalence preserves their generated orbit relation. -/
theorem orbitRel_closure_pair_permCongr {X₁ X₂ : Type*} (e : X₁ ≃ X₂)
    {f₁ g₁ : Equiv.Perm X₁} {f₂ g₂ : Equiv.Perm X₂}
    (hf₁ : Function.Involutive f₁) (hg₁ : Function.Involutive g₁)
    (hf₂ : Function.Involutive f₂) (hg₂ : Function.Involutive g₂)
    (hf : e.permCongr f₁ = f₂) (hg : e.permCongr g₁ = g₂) (x y : X₁) :
    _root_.MulAction.orbitRel (Subgroup.closure {f₁, g₁}) X₁ x y ↔
      _root_.MulAction.orbitRel (Subgroup.closure {f₂, g₂}) X₂ (e x) (e y) := by
  have he : g₂ (e x) = e (g₁ x) := by rw [← hg, Equiv.permCongr_apply, e.symm_apply_apply]
  rw [orbitRel_closure_pair_iff hf₁ hg₁, orbitRel_closure_pair_iff hf₂ hg₂, he,
    ← hf, ← hg, ← e.permCongr_mul, Equiv.Perm.sameCycle_permCongr, Equiv.Perm.sameCycle_permCongr]

/-- Computable decidability of the orbit relation of `⟨f, g⟩` on a finite type. -/
@[expose, instance_reducible]
def decidableRelOrbitRelClosurePair {X : Type*} [Fintype X] [DecidableEq X]
    {f g : Equiv.Perm X} (hf : Function.Involutive f) (hg : Function.Involutive g) :
    DecidableRel (_root_.MulAction.orbitRel (Subgroup.closure {f, g}) X) :=
  fun x y ↦ decidable_of_iff
    ((f * g).SameCycle x y ∨ (f * g).SameCycle (g x) y) (orbitRel_closure_pair_iff hf hg).symm

/-- Every orbit of `⟨f, g⟩` when `f` is a perfect matching on a finite type has even size. -/
theorem even_card_orbit_of_isPerfectMatching {X : Type*} [Fintype X]
    {f g : Equiv.Perm X} (hf : IsPerfectMatching f)
    [DecidableRel (_root_.MulAction.orbitRel (Subgroup.closure {f, g}) X)] (x : X) :
    Even (Finset.univ.filter fun y : X ↦
      _root_.MulAction.orbitRel (Subgroup.closure {f, g}) X x y).card := by
  refine hf.even_card_of_mapsTo fun y hy ↦ ?_; rw [Finset.mem_filter] at hy ⊢
  exact ⟨Finset.mem_univ _, Setoid.trans' (_root_.MulAction.orbitRel _ X) hy.2
    (Setoid.symm' (_root_.MulAction.orbitRel _ X)
      (_root_.MulAction.orbitRel_apply.mpr ⟨⟨f, Subgroup.subset_closure (by simp)⟩, rfl⟩))⟩

/-- Every orbit of two fixed-point-free involutions `f` and `g` on a finite type `X` is an
alternating cycle of cardinality `2 * Function.minimalPeriod (f * g) x`. -/
theorem card_orbit_eq_two_mul_minimalPeriod {X : Type*} [Fintype X]
    {f g : Equiv.Perm X} (hf : IsPerfectMatching f) (hg : IsPerfectMatching g)
    [DecidableRel (_root_.MulAction.orbitRel (Subgroup.closure {f, g}) X)] (x : X) :
    (Finset.univ.filter fun y : X ↦
      _root_.MulAction.orbitRel (Subgroup.closure {f, g}) X x y).card =
      2 * Function.minimalPeriod (f * g) x := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Set.ncard_ofPred]
  have hset : {y : X | _root_.MulAction.orbitRel (Subgroup.closure {f, g}) X x y} =
      {y : X | (f * g).SameCycle x y} ∪ {y : X | (f * g).SameCycle (g x) y} :=
    Set.ext fun _ ↦ orbitRel_closure_pair_iff hf.involutive hg.involutive
  have hdisj : Disjoint {y : X | (f * g).SameCycle x y} {y : X | (f * g).SameCycle (g x) y} :=
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hf.not_sameCycle_self_apply hg x (h₁.trans h₂.symm)
  have hpair : {y : X | (f * g).SameCycle (g x) y}.ncard =
      {y : X | (f * g).SameCycle x y}.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    refine Nat.card_congr (Equiv.subtypeEquiv (g : X ≃ X) fun y ↦ ?_)
    have hiff := hf.involutive.sameCycle_apply_apply_iff hg.involutive (x := x) (y := g y)
    rwa [hg.apply_apply] at hiff
  rw [hset, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hpair,
    (f * g).ncard_setOf_sameCycle x, two_mul]

end MulAction

namespace IsPerfectMatching

/-- Twice the number of pair-orbits of a perfect matching equals the cardinality of `X`. -/
theorem two_mul_card_quotient_sameCycle {X : Type*} [Fintype X]
    {f : Equiv.Perm X} (hf : IsPerfectMatching f)
    [Fintype (Quotient (Equiv.Perm.SameCycle.setoid f))] :
    2 * Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid f)) = Fintype.card X := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card (α := X),
    ← orbitCount_def, hf.two_mul_orbitCount]

/-- The `f`-cycle of a point `x` under a perfect matching `f` is the two-element set `{x, f x}`. -/
theorem filter_sameCycle_eq_pair {X : Type*} [Fintype X] [DecidableEq X]
    {f : Equiv.Perm X} (hf : IsPerfectMatching f) (x : X) :
    (Finset.univ.filter fun y : X ↦ f.SameCycle x y) = {x, f x} := by
  ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]; rw [Equiv.Perm.sameCycle_comm, hf.involutive.sameCycle_iff]

/-- Every `f`-cycle of a perfect matching `f` on a finite type has cardinality `2`. -/
theorem card_filter_sameCycle_eq_two {X : Type*} [Fintype X]
    {f : Equiv.Perm X} (hf : IsPerfectMatching f) [DecidableRel f.SameCycle] (x : X) :
    (Finset.univ.filter fun y : X ↦ f.SameCycle x y).card = 2 := by
  classical
  convert congrArg Finset.card (filter_sameCycle_eq_pair hf x)
  rw [Finset.card_pair (hf.apply_ne x).symm]

end IsPerfectMatching

/-! ### Flag hypermaps and involution API -/

/-- A hypermap in the flag ($\tau$-)model on a flag type `X`, given by three fixed-point-free
involutions `tau0`, `tau1`, and `tau2` changing the vertex, hyperedge, and face components of a
flag respectively. -/
@[ext]
structure FlagHypermap (X : Type u) : Type u where
  /-- The `0`-involution changing the vertex component of a flag. -/
  tau0 : Equiv.Perm X
  /-- The `1`-involution changing the hyperedge component of a flag. -/
  tau1 : Equiv.Perm X
  /-- The `2`-involution changing the face component of a flag. -/
  tau2 : Equiv.Perm X
  /-- `tau0` is a fixed-point-free involution on flags. -/
  isPerfectMatching_tau0 : IsPerfectMatching tau0
  /-- `tau1` is a fixed-point-free involution on flags. -/
  isPerfectMatching_tau1 : IsPerfectMatching tau1
  /-- `tau2` is a fixed-point-free involution on flags. -/
  isPerfectMatching_tau2 : IsPerfectMatching tau2

namespace FlagHypermap
open _root_.PaperLib.MulAction
section BasicAPI
variable {X : Type u} (H : FlagHypermap X)

@[simp, grind =] theorem tau0_apply_tau0 (x : X) : H.tau0 (H.tau0 x) = x :=
  H.isPerfectMatching_tau0.apply_apply x

@[simp, grind =] theorem tau1_apply_tau1 (x : X) : H.tau1 (H.tau1 x) = x :=
  H.isPerfectMatching_tau1.apply_apply x

@[simp, grind =] theorem tau2_apply_tau2 (x : X) : H.tau2 (H.tau2 x) = x :=
  H.isPerfectMatching_tau2.apply_apply x

theorem involutive_tau0 : Function.Involutive H.tau0 := H.isPerfectMatching_tau0.involutive

theorem involutive_tau1 : Function.Involutive H.tau1 := H.isPerfectMatching_tau1.involutive

theorem involutive_tau2 : Function.Involutive H.tau2 := H.isPerfectMatching_tau2.involutive

@[simp] theorem tau0_ne (x : X) : H.tau0 x ≠ x := H.isPerfectMatching_tau0.apply_ne x

@[simp] theorem tau1_ne (x : X) : H.tau1 x ≠ x := H.isPerfectMatching_tau1.apply_ne x

@[simp] theorem tau2_ne (x : X) : H.tau2 x ≠ x := H.isPerfectMatching_tau2.apply_ne x

@[simp, grind =] theorem tau0_mul_tau0 : H.tau0 * H.tau0 = 1 := Equiv.ext H.tau0_apply_tau0

@[simp, grind =] theorem tau1_mul_tau1 : H.tau1 * H.tau1 = 1 := Equiv.ext H.tau1_apply_tau1

@[simp, grind =] theorem tau2_mul_tau2 : H.tau2 * H.tau2 = 1 := Equiv.ext H.tau2_apply_tau2

@[simp, grind =] theorem tau0_inv : H.tau0⁻¹ = H.tau0 := inv_eq_iff_mul_eq_one.mpr H.tau0_mul_tau0

@[simp, grind =] theorem tau1_inv : H.tau1⁻¹ = H.tau1 := inv_eq_iff_mul_eq_one.mpr H.tau1_mul_tau1

@[simp, grind =] theorem tau2_inv : H.tau2⁻¹ = H.tau2 := inv_eq_iff_mul_eq_one.mpr H.tau2_mul_tau2

@[simp, grind =] theorem tau0_symm : H.tau0.symm = H.tau0 := by ext x; simp [Equiv.symm_apply_eq]

@[simp, grind =] theorem tau1_symm : H.tau1.symm = H.tau1 := by ext x; simp [Equiv.symm_apply_eq]

@[simp, grind =] theorem tau2_symm : H.tau2.symm = H.tau2 := by ext x; simp [Equiv.symm_apply_eq]

/-! ### Subgroups, cell quotients, edge quotients, and connectedness -/

/-- The vertex-stabilizing subgroup `⟨tau1, tau2⟩` of `Equiv.Perm X`. -/
@[expose] def vertexGroup : Subgroup (Equiv.Perm X) := Subgroup.closure {H.tau1, H.tau2}

theorem vertexGroup_def : H.vertexGroup = Subgroup.closure {H.tau1, H.tau2} := (rfl)

/-- The hyperedge-stabilizing subgroup `⟨tau0, tau2⟩` of `Equiv.Perm X`. -/
@[expose] def edgeGroup : Subgroup (Equiv.Perm X) := Subgroup.closure {H.tau0, H.tau2}

theorem edgeGroup_def : H.edgeGroup = Subgroup.closure {H.tau0, H.tau2} := (rfl)

/-- The face-stabilizing subgroup `⟨tau0, tau1⟩` of `Equiv.Perm X`. -/
@[expose] def faceGroup : Subgroup (Equiv.Perm X) := Subgroup.closure {H.tau0, H.tau1}

theorem faceGroup_def : H.faceGroup = Subgroup.closure {H.tau0, H.tau1} := (rfl)

/-- The full monodromy group `⟨tau0, tau1, tau2⟩` acting on flags. -/
def monodromyGroup : Subgroup (Equiv.Perm X) := Subgroup.closure {H.tau0, H.tau1, H.tau2}

theorem monodromyGroup_def : H.monodromyGroup = Subgroup.closure {H.tau0, H.tau1, H.tau2} := (rfl)

@[simp] theorem tau1_mem_vertexGroup : H.tau1 ∈ H.vertexGroup := Subgroup.subset_closure (by simp)

@[simp] theorem tau2_mem_vertexGroup : H.tau2 ∈ H.vertexGroup := Subgroup.subset_closure (by simp)

@[simp] theorem tau0_mem_edgeGroup : H.tau0 ∈ H.edgeGroup := Subgroup.subset_closure (by simp)

@[simp] theorem tau2_mem_edgeGroup : H.tau2 ∈ H.edgeGroup := Subgroup.subset_closure (by simp)

@[simp] theorem tau0_mem_faceGroup : H.tau0 ∈ H.faceGroup := Subgroup.subset_closure (by simp)

@[simp] theorem tau1_mem_faceGroup : H.tau1 ∈ H.faceGroup := Subgroup.subset_closure (by simp)

@[simp] theorem tau0_mem_monodromyGroup : H.tau0 ∈ H.monodromyGroup :=
  Subgroup.subset_closure (by simp)

@[simp] theorem tau1_mem_monodromyGroup : H.tau1 ∈ H.monodromyGroup :=
  Subgroup.subset_closure (by simp)

@[simp] theorem tau2_mem_monodromyGroup : H.tau2 ∈ H.monodromyGroup :=
  Subgroup.subset_closure (by simp)

/-- A vertex of a flag hypermap is a `⟨tau1, tau2⟩`-orbit on flags. -/
@[expose] def Vertex : Type u := _root_.MulAction.orbitRel.Quotient H.vertexGroup X

/-- A hyperedge of a flag hypermap is a `⟨tau0, tau2⟩`-orbit on flags. -/
@[expose] def Hyperedge : Type u := _root_.MulAction.orbitRel.Quotient H.edgeGroup X

/-- A face of a flag hypermap is a `⟨tau0, tau1⟩`-orbit on flags. -/
@[expose] def Face : Type u := _root_.MulAction.orbitRel.Quotient H.faceGroup X

/-- Computable finiteness of `H.Vertex`. -/
instance instFintypeVertex [Fintype X] [DecidableEq X] : Fintype H.Vertex :=
  @Quotient.fintype _ _ _ (decidableRelOrbitRelClosurePair H.involutive_tau1 H.involutive_tau2)

/-- Computable decidable equality on `H.Vertex`. -/
instance instDecidableEqVertex [Fintype X] [DecidableEq X] : DecidableEq H.Vertex :=
  @Quotient.decidableEq _ _ (decidableRelOrbitRelClosurePair H.involutive_tau1 H.involutive_tau2)

/-- Computable finiteness of `H.Hyperedge`. -/
instance instFintypeHyperedge [Fintype X] [DecidableEq X] : Fintype H.Hyperedge :=
  @Quotient.fintype _ _ _ (decidableRelOrbitRelClosurePair H.involutive_tau0 H.involutive_tau2)

/-- Computable decidable equality on `H.Hyperedge`. -/
instance instDecidableEqHyperedge [Fintype X] [DecidableEq X] : DecidableEq H.Hyperedge :=
  @Quotient.decidableEq _ _ (decidableRelOrbitRelClosurePair H.involutive_tau0 H.involutive_tau2)

/-- Computable finiteness of `H.Face`. -/
instance instFintypeFace [Fintype X] [DecidableEq X] : Fintype H.Face :=
  @Quotient.fintype _ _ _ (decidableRelOrbitRelClosurePair H.involutive_tau0 H.involutive_tau1)

/-- Computable decidable equality on `H.Face`. -/
instance instDecidableEqFace [Fintype X] [DecidableEq X] : DecidableEq H.Face :=
  @Quotient.decidableEq _ _ (decidableRelOrbitRelClosurePair H.involutive_tau0 H.involutive_tau1)

/-- The vertex incident to a flag `x`. -/
@[expose] def vertexOf (x : X) : H.Vertex := Quotient.mk'' x

theorem vertexOf_def (x : X) : H.vertexOf x = Quotient.mk'' x := (rfl)

theorem vertexOf_surjective : Function.Surjective H.vertexOf := Quotient.mk''_surjective

@[simp, grind =] theorem vertexOf_tau1 (x : X) : H.vertexOf (H.tau1 x) = H.vertexOf x :=
  Quotient.sound' ⟨⟨H.tau1, H.tau1_mem_vertexGroup⟩, rfl⟩

@[simp, grind =] theorem vertexOf_tau2 (x : X) : H.vertexOf (H.tau2 x) = H.vertexOf x :=
  Quotient.sound' ⟨⟨H.tau2, H.tau2_mem_vertexGroup⟩, rfl⟩

theorem vertexOf_eq_iff_orbitRel {x y : X} :
    H.vertexOf x = H.vertexOf y ↔ _root_.MulAction.orbitRel H.vertexGroup X x y := Quotient.eq''

theorem vertexOf_eq_vertexOf_iff {x y : X} :
    H.vertexOf x = H.vertexOf y ↔
      (H.tau1 * H.tau2).SameCycle x y ∨ (H.tau1 * H.tau2).SameCycle (H.tau2 x) y :=
  H.vertexOf_eq_iff_orbitRel.trans (orbitRel_closure_pair_iff H.involutive_tau1 H.involutive_tau2)

/-- The hyperedge incident to a flag `x`. -/
@[expose] def hyperedgeOf (x : X) : H.Hyperedge := Quotient.mk'' x

theorem hyperedgeOf_def (x : X) : H.hyperedgeOf x = Quotient.mk'' x := (rfl)

theorem hyperedgeOf_surjective : Function.Surjective H.hyperedgeOf := Quotient.mk''_surjective

@[simp, grind =] theorem hyperedgeOf_tau0 (x : X) : H.hyperedgeOf (H.tau0 x) = H.hyperedgeOf x :=
  Quotient.sound' ⟨⟨H.tau0, H.tau0_mem_edgeGroup⟩, rfl⟩

@[simp, grind =] theorem hyperedgeOf_tau2 (x : X) : H.hyperedgeOf (H.tau2 x) = H.hyperedgeOf x :=
  Quotient.sound' ⟨⟨H.tau2, H.tau2_mem_edgeGroup⟩, rfl⟩

theorem hyperedgeOf_eq_iff_orbitRel {x y : X} :
    H.hyperedgeOf x = H.hyperedgeOf y ↔ _root_.MulAction.orbitRel H.edgeGroup X x y := Quotient.eq''

theorem hyperedgeOf_eq_hyperedgeOf_iff {x y : X} :
    H.hyperedgeOf x = H.hyperedgeOf y ↔
      (H.tau0 * H.tau2).SameCycle x y ∨ (H.tau0 * H.tau2).SameCycle (H.tau2 x) y :=
  H.hyperedgeOf_eq_iff_orbitRel.trans
    (orbitRel_closure_pair_iff H.involutive_tau0 H.involutive_tau2)

/-- The face incident to a flag `x`. -/
@[expose] def faceOf (x : X) : H.Face := Quotient.mk'' x

theorem faceOf_def (x : X) : H.faceOf x = Quotient.mk'' x := (rfl)

theorem faceOf_surjective : Function.Surjective H.faceOf := Quotient.mk''_surjective

@[simp, grind =] theorem faceOf_tau0 (x : X) : H.faceOf (H.tau0 x) = H.faceOf x :=
  Quotient.sound' ⟨⟨H.tau0, H.tau0_mem_faceGroup⟩, rfl⟩

@[simp, grind =] theorem faceOf_tau1 (x : X) : H.faceOf (H.tau1 x) = H.faceOf x :=
  Quotient.sound' ⟨⟨H.tau1, H.tau1_mem_faceGroup⟩, rfl⟩

theorem faceOf_eq_iff_orbitRel {x y : X} :
    H.faceOf x = H.faceOf y ↔ _root_.MulAction.orbitRel H.faceGroup X x y := Quotient.eq''

theorem faceOf_eq_faceOf_iff {x y : X} :
    H.faceOf x = H.faceOf y ↔
      (H.tau0 * H.tau1).SameCycle x y ∨ (H.tau0 * H.tau1).SameCycle (H.tau1 x) y :=
  H.faceOf_eq_iff_orbitRel.trans (orbitRel_closure_pair_iff H.involutive_tau0 H.involutive_tau1)

/-- A flag hypermap is connected when `monodromyGroup` acts pretransitively on flags. -/
def IsConnected : Prop := _root_.MulAction.IsPretransitive H.monodromyGroup X

theorem isConnected_def :
    H.IsConnected ↔ _root_.MulAction.IsPretransitive H.monodromyGroup X := Iff.rfl

@[grind =]
theorem isConnected_iff : H.IsConnected ↔ ∀ x y : X, ∃ g ∈ H.monodromyGroup, g x = y := by
  rw [H.isConnected_def]
  exact ⟨fun h x y ↦ let ⟨⟨g, hg⟩, hxy⟩ := h.exists_smul_eq x y; ⟨g, hg, hxy⟩,
    fun h ↦ _root_.MulAction.IsPretransitive.mk fun x y ↦
      let ⟨g, hg, hxy⟩ := h x y; ⟨⟨g, hg⟩, hxy⟩⟩

/-- A `0`-edge (unordered `tau0`-pair `{x, tau0 x}`) of a flag hypermap. -/
@[expose] def Tau0Edge : Type u := Quotient (Equiv.Perm.SameCycle.setoid H.tau0)

/-- A `1`-edge (unordered `tau1`-pair `{x, tau1 x}`) of a flag hypermap. -/
@[expose] def Tau1Edge : Type u := Quotient (Equiv.Perm.SameCycle.setoid H.tau1)

/-- A `2`-edge (unordered `tau2`-pair `{x, tau2 x}`) of a flag hypermap. -/
@[expose] def Tau2Edge : Type u := Quotient (Equiv.Perm.SameCycle.setoid H.tau2)

/-- Computable finiteness of `H.Tau0Edge`. -/
instance instFintypeTau0Edge [Fintype X] [DecidableEq X] : Fintype H.Tau0Edge :=
  @Quotient.fintype _ _ _ (inferInstanceAs (DecidableRel (Equiv.Perm.SameCycle H.tau0)))

/-- Computable decidable equality on `H.Tau0Edge`. -/
instance instDecidableEqTau0Edge [Fintype X] [DecidableEq X] : DecidableEq H.Tau0Edge :=
  @Quotient.decidableEq _ _ (inferInstanceAs (DecidableRel (Equiv.Perm.SameCycle H.tau0)))

/-- Computable finiteness of `H.Tau1Edge`. -/
instance instFintypeTau1Edge [Fintype X] [DecidableEq X] : Fintype H.Tau1Edge :=
  @Quotient.fintype _ _ _ (inferInstanceAs (DecidableRel (Equiv.Perm.SameCycle H.tau1)))

/-- Computable decidable equality on `H.Tau1Edge`. -/
instance instDecidableEqTau1Edge [Fintype X] [DecidableEq X] : DecidableEq H.Tau1Edge :=
  @Quotient.decidableEq _ _ (inferInstanceAs (DecidableRel (Equiv.Perm.SameCycle H.tau1)))

/-- Computable finiteness of `H.Tau2Edge`. -/
instance instFintypeTau2Edge [Fintype X] [DecidableEq X] : Fintype H.Tau2Edge :=
  @Quotient.fintype _ _ _ (inferInstanceAs (DecidableRel (Equiv.Perm.SameCycle H.tau2)))

/-- Computable decidable equality on `H.Tau2Edge`. -/
instance instDecidableEqTau2Edge [Fintype X] [DecidableEq X] : DecidableEq H.Tau2Edge :=
  @Quotient.decidableEq _ _ (inferInstanceAs (DecidableRel (Equiv.Perm.SameCycle H.tau2)))

/-- The `0`-edge containing a flag `x`. -/
@[expose] def tau0EdgeOf (x : X) : H.Tau0Edge := Quotient.mk (Equiv.Perm.SameCycle.setoid H.tau0) x

theorem tau0EdgeOf_def (x : X) : H.tau0EdgeOf x = Quotient.mk _ x := (rfl)

theorem tau0EdgeOf_surjective : Function.Surjective H.tau0EdgeOf := Quotient.mk_surjective

@[simp, grind =] theorem tau0EdgeOf_tau0 (x : X) : H.tau0EdgeOf (H.tau0 x) = H.tau0EdgeOf x :=
  Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl H.tau0 x))

theorem tau0EdgeOf_eq_tau0EdgeOf_iff {x y : X} :
    H.tau0EdgeOf x = H.tau0EdgeOf y ↔ x = y ∨ x = H.tau0 y :=
  Quotient.eq.trans (H.involutive_tau0.sameCycle_iff x y)

/-- The `1`-edge containing a flag `x`. -/
@[expose] def tau1EdgeOf (x : X) : H.Tau1Edge := Quotient.mk (Equiv.Perm.SameCycle.setoid H.tau1) x

theorem tau1EdgeOf_def (x : X) : H.tau1EdgeOf x = Quotient.mk _ x := (rfl)

theorem tau1EdgeOf_surjective : Function.Surjective H.tau1EdgeOf := Quotient.mk_surjective

@[simp, grind =] theorem tau1EdgeOf_tau1 (x : X) : H.tau1EdgeOf (H.tau1 x) = H.tau1EdgeOf x :=
  Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl H.tau1 x))

theorem tau1EdgeOf_eq_tau1EdgeOf_iff {x y : X} :
    H.tau1EdgeOf x = H.tau1EdgeOf y ↔ x = y ∨ x = H.tau1 y :=
  Quotient.eq.trans (H.involutive_tau1.sameCycle_iff x y)

/-- The `2`-edge containing a flag `x`. -/
@[expose] def tau2EdgeOf (x : X) : H.Tau2Edge := Quotient.mk (Equiv.Perm.SameCycle.setoid H.tau2) x

theorem tau2EdgeOf_def (x : X) : H.tau2EdgeOf x = Quotient.mk _ x := (rfl)

theorem tau2EdgeOf_surjective : Function.Surjective H.tau2EdgeOf := Quotient.mk_surjective

@[simp, grind =] theorem tau2EdgeOf_tau2 (x : X) : H.tau2EdgeOf (H.tau2 x) = H.tau2EdgeOf x :=
  Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl H.tau2 x))

theorem tau2EdgeOf_eq_tau2EdgeOf_iff {x y : X} :
    H.tau2EdgeOf x = H.tau2EdgeOf y ↔ x = y ∨ x = H.tau2 y :=
  Quotient.eq.trans (H.involutive_tau2.sameCycle_iff x y)

/-- Twice the number of `0`-edges equals the number of flags. -/
theorem two_mul_card_tau0Edge [Fintype X] [Fintype H.Tau0Edge] :
    2 * Fintype.card H.Tau0Edge = Fintype.card X := by
  rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
  change 2 * Nat.card (Quotient (Equiv.Perm.SameCycle.setoid H.tau0)) = Nat.card X
  rw [← orbitCount_def]; exact H.isPerfectMatching_tau0.two_mul_orbitCount

/-- Twice the number of `1`-edges equals the number of flags. -/
theorem two_mul_card_tau1Edge [Fintype X] [Fintype H.Tau1Edge] :
    2 * Fintype.card H.Tau1Edge = Fintype.card X := by
  rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
  change 2 * Nat.card (Quotient (Equiv.Perm.SameCycle.setoid H.tau1)) = Nat.card X
  rw [← orbitCount_def]; exact H.isPerfectMatching_tau1.two_mul_orbitCount

/-- Twice the number of `2`-edges equals the number of flags. -/
theorem two_mul_card_tau2Edge [Fintype X] [Fintype H.Tau2Edge] :
    2 * Fintype.card H.Tau2Edge = Fintype.card X := by
  rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
  change 2 * Nat.card (Quotient (Equiv.Perm.SameCycle.setoid H.tau2)) = Nat.card X
  rw [← orbitCount_def]; exact H.isPerfectMatching_tau2.two_mul_orbitCount

/-- The number of flags of any finite flag hypermap is even. -/
theorem even_card_flags [Fintype X] (H : FlagHypermap X) : Even (Fintype.card X) := by
  classical
  let _ : Fintype H.Tau0Edge := @Quotient.fintype _ _ _ (Classical.decRel _)
  exact ⟨Fintype.card H.Tau0Edge, H.two_mul_card_tau0Edge.symm.trans (two_mul _)⟩

/-! ### Flag counts, valences, Eulerian condition, and Euler characteristic -/

section Valences

private theorem sum_flagCount_of_def [Fintype X] {ι : Type*} [Fintype ι] (p : X → ι) (fc : ι → ℕ)
    (hfc : ∀ [DecidableEq ι] i, fc i = (Finset.univ.filter fun x : X ↦ p x = i).card) :
    ∑ i : ι, fc i = Fintype.card X := by
  classical
  simp_rw [hfc]; rw [← Finset.card_biUnion]
  · convert Finset.card_univ; ext x; simp
  · exact fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun _ hi hj ↦
      hij ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)

private theorem even_filter_orbit [Fintype X] {f g : Equiv.Perm X} (hf : IsPerfectMatching f)
    {ι : Type*} (p : X → ι)
    (hp : ∀ x y, p y = p x ↔ _root_.MulAction.orbitRel (Subgroup.closure {f, g}) X x y)
    (hp_surj : Function.Surjective p) (fc : ι → ℕ)
    (hfc : ∀ [DecidableEq ι] i, fc i = (Finset.univ.filter fun x : X ↦ p x = i).card) (i : ι) :
    Even (fc i) := by
  classical
  obtain ⟨x, rfl⟩ := hp_surj i; rw [hfc (p x)]
  have hfilt : (Finset.univ.filter fun y : X ↦ p y = p x) =
      Finset.univ.filter fun y : X ↦
        _root_.MulAction.orbitRel (Subgroup.closure {f, g}) X x y := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hp x y
  rw [hfilt]; exact even_card_orbit_of_isPerfectMatching hf x

private theorem valence_pos_of_surj [Fintype X] {ι : Type*} (p : X → ι)
    (hp_surj : Function.Surjective p) (fc val : ι → ℕ)
    (hfc : ∀ [DecidableEq ι] i, fc i = (Finset.univ.filter fun x : X ↦ p x = i).card)
    (h2 : ∀ i, 2 * val i = fc i) (i : ι) : 0 < val i := by
  classical
  obtain ⟨x, rfl⟩ := hp_surj i
  have hpos : 0 < fc (p x) := by
    rw [hfc (p x)]; exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hmul := h2 (p x); omega

private theorem sum_valence_eq_card_tau0Edge [Fintype X] {ι : Type*} [Fintype ι]
    [Fintype H.Tau0Edge] (val fc : ι → ℕ) (h2 : ∀ i, 2 * val i = fc i)
    (hsum : ∑ i : ι, fc i = Fintype.card X) : ∑ i : ι, val i = Fintype.card H.Tau0Edge := by
  have htwo : 2 * ∑ i : ι, val i = Fintype.card X := by
    rw [Finset.mul_sum]; simp_rw [h2]; exact hsum
  have hcard := H.two_mul_card_tau0Edge; omega

/-- The number of flags incident to a vertex `v`. -/
noncomputable def vertexFlagCount [Fintype X] (v : H.Vertex) : ℕ := by
  classical exact (Finset.univ.filter fun x : X ↦ H.vertexOf x = v).card

theorem vertexFlagCount_def [Fintype X] [DecidableEq H.Vertex] (v : H.Vertex) :
    H.vertexFlagCount v = (Finset.univ.filter fun x : X ↦ H.vertexOf x = v).card := by
  classical simp only [vertexFlagCount]; congr 1; ext x; simp

/-- Every vertex contains an even number of flags. -/
theorem even_vertexFlagCount [Fintype X] (v : H.Vertex) : Even (H.vertexFlagCount v) :=
  even_filter_orbit H.isPerfectMatching_tau1 H.vertexOf
    (fun _ _ ↦ H.vertexOf_eq_iff_orbitRel.trans ⟨Setoid.symm' _, Setoid.symm' _⟩)
    H.vertexOf_surjective H.vertexFlagCount H.vertexFlagCount_def v

/-- The valence of a vertex `v`, defined as half the number of flags incident to `v`. -/
noncomputable def vertexValence [Fintype X] (v : H.Vertex) : ℕ := H.vertexFlagCount v / 2

theorem vertexValence_def [Fintype X] (v : H.Vertex) :
    H.vertexValence v = H.vertexFlagCount v / 2 := (rfl)

/-- Twice the valence of a vertex equals its flag count. -/
theorem two_mul_vertexValence [Fintype X] (v : H.Vertex) :
    2 * H.vertexValence v = H.vertexFlagCount v :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (H.even_vertexFlagCount v))

theorem vertexValence_vertexOf [Fintype X] (x : X) :
    H.vertexValence (H.vertexOf x) = Function.minimalPeriod (H.tau1 * H.tau2) x := by
  classical
  have h := H.two_mul_vertexValence (H.vertexOf x); rw [H.vertexFlagCount_def] at h
  have hfilt : (Finset.univ.filter fun y : X ↦ H.vertexOf y = H.vertexOf x) = Finset.univ.filter
      fun y : X ↦ _root_.MulAction.orbitRel (Subgroup.closure {H.tau1, H.tau2}) X x y := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact H.vertexOf_eq_iff_orbitRel.trans ⟨Setoid.symm' _, Setoid.symm' _⟩
  rw [hfilt, card_orbit_eq_two_mul_minimalPeriod H.isPerfectMatching_tau1
    H.isPerfectMatching_tau2 x] at h; omega

/-- Every vertex has positive valence. -/
theorem vertexValence_pos [Fintype X] (v : H.Vertex) : 0 < H.vertexValence v :=
  valence_pos_of_surj H.vertexOf H.vertexOf_surjective H.vertexFlagCount
    H.vertexValence H.vertexFlagCount_def H.two_mul_vertexValence v

/-- The sum of vertex flag counts over all vertices equals the number of flags. -/
theorem sum_vertexFlagCount [Fintype X] [Fintype H.Vertex] :
    ∑ v : H.Vertex, H.vertexFlagCount v = Fintype.card X :=
  sum_flagCount_of_def H.vertexOf H.vertexFlagCount H.vertexFlagCount_def

/-- The sum of vertex valences equals the number of `0`-edges (`|X| / 2`). -/
theorem sum_vertexValence [Fintype X] [Fintype H.Vertex] [Fintype H.Tau0Edge] :
    ∑ v : H.Vertex, H.vertexValence v = Fintype.card H.Tau0Edge :=
  H.sum_valence_eq_card_tau0Edge H.vertexValence H.vertexFlagCount
    H.two_mul_vertexValence H.sum_vertexFlagCount

/-- The number of flags incident to a hyperedge `e`. -/
noncomputable def hyperedgeFlagCount [Fintype X] (e : H.Hyperedge) : ℕ := by
  classical exact (Finset.univ.filter fun x : X ↦ H.hyperedgeOf x = e).card

theorem hyperedgeFlagCount_def [Fintype X] [DecidableEq H.Hyperedge] (e : H.Hyperedge) :
    H.hyperedgeFlagCount e = (Finset.univ.filter fun x : X ↦ H.hyperedgeOf x = e).card := by
  classical simp only [hyperedgeFlagCount]; congr 1; ext x; simp

/-- Every hyperedge contains an even number of flags. -/
theorem even_hyperedgeFlagCount [Fintype X] (e : H.Hyperedge) : Even (H.hyperedgeFlagCount e) :=
  even_filter_orbit H.isPerfectMatching_tau0 H.hyperedgeOf
    (fun _ _ ↦ H.hyperedgeOf_eq_iff_orbitRel.trans ⟨Setoid.symm' _, Setoid.symm' _⟩)
    H.hyperedgeOf_surjective H.hyperedgeFlagCount H.hyperedgeFlagCount_def e

/-- The valence of a hyperedge `e`, defined as half the number of flags incident to `e`. -/
noncomputable def hyperedgeValence [Fintype X] (e : H.Hyperedge) : ℕ := H.hyperedgeFlagCount e / 2

theorem hyperedgeValence_def [Fintype X] (e : H.Hyperedge) :
    H.hyperedgeValence e = H.hyperedgeFlagCount e / 2 := (rfl)

/-- Twice the valence of a hyperedge equals its flag count. -/
theorem two_mul_hyperedgeValence [Fintype X] (e : H.Hyperedge) :
    2 * H.hyperedgeValence e = H.hyperedgeFlagCount e :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (H.even_hyperedgeFlagCount e))

/-- Every hyperedge has positive valence. -/
theorem hyperedgeValence_pos [Fintype X] (e : H.Hyperedge) : 0 < H.hyperedgeValence e :=
  valence_pos_of_surj H.hyperedgeOf H.hyperedgeOf_surjective H.hyperedgeFlagCount
    H.hyperedgeValence H.hyperedgeFlagCount_def H.two_mul_hyperedgeValence e

/-- The sum of hyperedge flag counts over all hyperedges equals the number of flags. -/
theorem sum_hyperedgeFlagCount [Fintype X] [Fintype H.Hyperedge] :
    ∑ e : H.Hyperedge, H.hyperedgeFlagCount e = Fintype.card X :=
  sum_flagCount_of_def H.hyperedgeOf H.hyperedgeFlagCount H.hyperedgeFlagCount_def

/-- The sum of hyperedge valences equals the number of `0`-edges (`|X| / 2`). -/
theorem sum_hyperedgeValence [Fintype X] [Fintype H.Hyperedge] [Fintype H.Tau0Edge] :
    ∑ e : H.Hyperedge, H.hyperedgeValence e = Fintype.card H.Tau0Edge :=
  H.sum_valence_eq_card_tau0Edge H.hyperedgeValence H.hyperedgeFlagCount
    H.two_mul_hyperedgeValence H.sum_hyperedgeFlagCount

/-- The number of flags incident to a face `f`. -/
noncomputable def faceFlagCount [Fintype X] (f : H.Face) : ℕ := by
  classical exact (Finset.univ.filter fun x : X ↦ H.faceOf x = f).card

theorem faceFlagCount_def [Fintype X] [DecidableEq H.Face] (f : H.Face) :
    H.faceFlagCount f = (Finset.univ.filter fun x : X ↦ H.faceOf x = f).card := by
  classical simp only [faceFlagCount]; congr 1; ext x; simp

/-- Every face contains an even number of flags. -/
theorem even_faceFlagCount [Fintype X] (f : H.Face) : Even (H.faceFlagCount f) :=
  even_filter_orbit H.isPerfectMatching_tau0 H.faceOf
    (fun _ _ ↦ H.faceOf_eq_iff_orbitRel.trans ⟨Setoid.symm' _, Setoid.symm' _⟩)
    H.faceOf_surjective H.faceFlagCount H.faceFlagCount_def f

/-- The valence of a face `f`, defined as half the number of flags incident to `f`. -/
noncomputable def faceValence [Fintype X] (f : H.Face) : ℕ := H.faceFlagCount f / 2

theorem faceValence_def [Fintype X] (f : H.Face) : H.faceValence f = H.faceFlagCount f / 2 := (rfl)

/-- Twice the valence of a face equals its flag count. -/
theorem two_mul_faceValence [Fintype X] (f : H.Face) : 2 * H.faceValence f = H.faceFlagCount f :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (H.even_faceFlagCount f))

/-- Every face has positive valence. -/
theorem faceValence_pos [Fintype X] (f : H.Face) : 0 < H.faceValence f :=
  valence_pos_of_surj H.faceOf H.faceOf_surjective H.faceFlagCount H.faceValence
    H.faceFlagCount_def H.two_mul_faceValence f

/-- The sum of face flag counts over all faces equals the number of flags. -/
theorem sum_faceFlagCount [Fintype X] [Fintype H.Face] :
    ∑ f : H.Face, H.faceFlagCount f = Fintype.card X :=
  sum_flagCount_of_def H.faceOf H.faceFlagCount H.faceFlagCount_def

/-- The sum of face valences equals the number of `0`-edges (`|X| / 2`). -/
theorem sum_faceValence [Fintype X] [Fintype H.Face] [Fintype H.Tau0Edge] :
    ∑ f : H.Face, H.faceValence f = Fintype.card H.Tau0Edge :=
  H.sum_valence_eq_card_tau0Edge H.faceValence H.faceFlagCount H.two_mul_faceValence
    H.sum_faceFlagCount

/-- A finite flag hypermap is **Eulerian** when every vertex has even valence. -/
def IsEulerian [Fintype X] : Prop := ∀ v : H.Vertex, Even (H.vertexValence v)

theorem isEulerian_def [Fintype X] :
    H.IsEulerian ↔ ∀ v : H.Vertex, Even (H.vertexValence v) := Iff.rfl

/-- A finite flag hypermap is Eulerian iff every vertex contains a multiple of `4` flags. -/
theorem isEulerian_iff_four_dvd_vertexFlagCount [Fintype X] :
    H.IsEulerian ↔ ∀ v : H.Vertex, 4 ∣ H.vertexFlagCount v := by
  rw [H.isEulerian_def]; refine forall_congr' fun v ↦ ?_
  rw [← H.two_mul_vertexValence v, even_iff_two_dvd]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by omega⟩, fun ⟨k, hk⟩ ↦ ⟨k, by omega⟩⟩

/-- The Euler characteristic `|V| + |E| + |F| - |Tau0Edge|` of a finite flag hypermap. -/
noncomputable def eulerChar [Fintype X] : ℤ := by
  classical exact (Fintype.card H.Vertex : ℤ) + Fintype.card H.Hyperedge + Fintype.card H.Face -
    Fintype.card H.Tau0Edge

theorem eulerChar_def [Fintype X] [Fintype H.Vertex] [Fintype H.Hyperedge] [Fintype H.Face]
    [Fintype H.Tau0Edge] :
    H.eulerChar = (Fintype.card H.Vertex : ℤ) + Fintype.card H.Hyperedge + Fintype.card H.Face -
      Fintype.card H.Tau0Edge := by
  classical simp only [eulerChar, Fintype.card_eq_nat_card]

end Valences

/-! ### Vertex-adjacency multigraph, bipartiteness, and orientability -/

/-- The vertex-adjacency multigraph of a flag hypermap, with vertex set `H.Vertex` and edge set
`H.Tau0Edge`, where each `0`-edge `tau0EdgeOf x` links `vertexOf x` and `vertexOf (tau0 x)`. -/
def vertexAdjGraph : Graph H.Vertex H.Tau0Edge where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e u v := ∃ x : X, H.tau0EdgeOf x = e ∧
    ((H.vertexOf x = u ∧ H.vertexOf (H.tau0 x) = v) ∨
      (H.vertexOf x = v ∧ H.vertexOf (H.tau0 x) = u))
  isLink_symm _ _ := ⟨fun _ _ ⟨x, hxe, h⟩ ↦ ⟨x, hxe, h.symm⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ := by
    rintro ⟨x, rfl, hx⟩ ⟨y, hy, hyab⟩
    rcases H.tau0EdgeOf_eq_tau0EdgeOf_iff.mp hy.symm with rfl | rfl
    · rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hyab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        first | exact Or.inl h1 | exact Or.inr h1 | exact Or.inr h2 | exact Or.inl h2
    · rw [H.tau0_apply_tau0] at hx
      rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hyab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        first | exact Or.inr h2 | exact Or.inl h2 | exact Or.inl h1 | exact Or.inr h1
  edge_mem_iff_exists_isLink e := ⟨fun _ ↦ let ⟨x, h⟩ := H.tau0EdgeOf_surjective e
    ⟨H.vertexOf x, H.vertexOf (H.tau0 x), x, h, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ Set.mem_univ e⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

@[simp] theorem vertexAdjGraph_vertexSet : V(H.vertexAdjGraph) = Set.univ := (rfl)

@[simp] theorem vertexAdjGraph_edgeSet : E(H.vertexAdjGraph) = Set.univ := (rfl)

/-- Unfolding characterization of `H.vertexAdjGraph.IsLink`. -/
theorem vertexAdjGraph_isLink_iff (e : H.Tau0Edge) (u v : H.Vertex) :
    H.vertexAdjGraph.IsLink e u v ↔ ∃ x : X, H.tau0EdgeOf x = e ∧
      ((H.vertexOf x = u ∧ H.vertexOf (H.tau0 x) = v) ∨
        (H.vertexOf x = v ∧ H.vertexOf (H.tau0 x) = u)) := Iff.rfl

/-- Every `0`-edge `H.tau0EdgeOf x` links `H.vertexOf x` and `H.vertexOf (H.tau0 x)`. -/
@[simp] theorem vertexAdjGraph_isLink_tau0EdgeOf (x : X) :
    H.vertexAdjGraph.IsLink (H.tau0EdgeOf x) (H.vertexOf x) (H.vertexOf (H.tau0 x)) :=
  ⟨x, rfl, Or.inl ⟨rfl, rfl⟩⟩

theorem vertexAdjGraph_isLink_tau0EdgeOf_iff (x : X) (u v : H.Vertex) :
    H.vertexAdjGraph.IsLink (H.tau0EdgeOf x) u v ↔
      (H.vertexOf x = u ∧ H.vertexOf (H.tau0 x) = v) ∨
        (H.vertexOf x = v ∧ H.vertexOf (H.tau0 x) = u) :=
  (H.vertexAdjGraph_isLink_tau0EdgeOf x).isLink_iff.trans <| by simp only [eq_comm]

/-- A flag hypermap is **bipartite** when its vertex-adjacency multigraph is bipartite. -/
def IsBipartite : Prop := H.vertexAdjGraph.IsBipartite

theorem isBipartite_def : H.IsBipartite ↔ H.vertexAdjGraph.IsBipartite := Iff.rfl

/-- A flag hypermap is bipartite iff there is a vertex sign assignment reversing sign across every
`tau0`-pair of flags. -/
theorem isBipartite_iff_exists_sign :
    H.IsBipartite ↔
      ∃ χ : H.Vertex → ℤˣ, ∀ x : X, χ (H.vertexOf x) = -χ (H.vertexOf (H.tau0 x)) := by
  classical
  rw [H.isBipartite_def, Graph.isBipartite_def]; constructor
  · rintro ⟨A, B, hAB⟩; refine ⟨fun v ↦ if v ∈ A then 1 else -1, fun x ↦ ?_⟩
    rcases hAB.mem_of_isLink (H.vertexAdjGraph_isLink_tau0EdgeOf x) with ⟨hA, hB⟩ | ⟨hB, hA⟩ <;>
      simp [hA, hB, Set.disjoint_right.mp hAB.disjoint]
  · rintro ⟨χ, hχ⟩
    refine ⟨{v | χ v = 1}, {v | χ v = -1}, ?_, fun v _ ↦ Int.units_eq_one_or (χ v), ?_⟩
    · rw [Set.disjoint_left]; intro v h1 hm1; exact (by decide : (1 : ℤˣ) ≠ -1) (h1.symm.trans hm1)
    · intro e u v he
      rcases (H.vertexAdjGraph_isLink_iff e u v).mp he with ⟨x, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
        have hx := hχ x
      · rcases Int.units_eq_one_or (χ (H.vertexOf x)) with h1 | hm1
        · have h2 := congrArg (-·) hx; rw [neg_neg, h1] at h2; exact Or.inl ⟨h1, h2.symm⟩
        · have h2 := congrArg (-·) hx; rw [neg_neg, hm1, neg_neg] at h2; exact Or.inr ⟨hm1, h2.symm⟩
      · rcases Int.units_eq_one_or (χ (H.vertexOf (H.tau0 x))) with h1 | hm1
        · rw [h1] at hx; exact Or.inl ⟨h1, hx⟩
        · rw [hm1, neg_neg] at hx; exact Or.inr ⟨hm1, hx⟩

/-- If some flag `x` and its `tau0`-partner share the same vertex, then `H` is not bipartite. -/
theorem not_isBipartite_of_vertexOf_tau0_eq {x : X}
    (hx : H.vertexOf (H.tau0 x) = H.vertexOf x) : ¬H.IsBipartite := by
  rw [H.isBipartite_iff_exists_sign]; rintro ⟨χ, hχ⟩; have h := hχ x; rw [hx] at h
  rcases Int.units_eq_one_or (χ (H.vertexOf x)) with h1 | hm1
  · rw [h1] at h; exact (by decide : (1 : ℤˣ) ≠ -1) h
  · rw [hm1, neg_neg] at h; exact (by decide : (-1 : ℤˣ) ≠ 1) h

/-- A flag hypermap is **orientable** when its flag graph admits a sign assignment `ω : X → ℤˣ`
reversing sign across every `tau0`, `tau1`, and `tau2` involution edge. -/
def IsOrientable : Prop :=
  ∃ ω : X → ℤˣ, ∀ x : X, ω (H.tau0 x) = -ω x ∧ ω (H.tau1 x) = -ω x ∧ ω (H.tau2 x) = -ω x

theorem isOrientable_def :
    H.IsOrientable ↔
      ∃ ω : X → ℤˣ, ∀ x : X, ω (H.tau0 x) = -ω x ∧ ω (H.tau1 x) = -ω x ∧ ω (H.tau2 x) = -ω x :=
  Iff.rfl

end BasicAPI

/-! ### Flag-hypermap isomorphisms -/

/-- An isomorphism between two flag hypermaps is a bijection on flags intertwining `tau0`, `tau1`,
and `tau2`. -/
structure Iso {X₁ : Type u} {X₂ : Type v} (H₁ : FlagHypermap X₁) (H₂ : FlagHypermap X₂) extends
    X₁ ≃ X₂ where
  /-- The `0`-involutions are intertwined. -/
  map_tau0' : ∀ x : X₁, toFun (H₁.tau0 x) = H₂.tau0 (toFun x)
  /-- The `1`-involutions are intertwined. -/
  map_tau1' : ∀ x : X₁, toFun (H₁.tau1 x) = H₂.tau1 (toFun x)
  /-- The `2`-involutions are intertwined. -/
  map_tau2' : ∀ x : X₁, toFun (H₁.tau2 x) = H₂.tau2 (toFun x)

namespace Iso

variable {X₁ : Type u} {X₂ : Type v} {X₃ : Type w} {X₄ : Type*}
variable {H₁ : FlagHypermap X₁} {H₂ : FlagHypermap X₂}
variable {H₃ : FlagHypermap X₃} {H₄ : FlagHypermap X₄}

instance : EquivLike (H₁.Iso H₂) X₁ X₂ where
  coe f := f.toFun; inv f := f.invFun; left_inv f := f.left_inv; right_inv f := f.right_inv
  coe_injective' f g h₁ _ := by cases f; cases g; congr; exact Equiv.coe_fn_injective h₁

instance : CoeFun (H₁.Iso H₂) fun _ ↦ X₁ → X₂ where coe f := f

/-- Two flag-hypermap isomorphisms with the same flag bijection are equal. -/
@[ext] theorem ext {f g : H₁.Iso H₂} (h : ∀ x : X₁, f x = g x) : f = g := DFunLike.ext f g h

@[simp] theorem coe_toEquiv (f : H₁.Iso H₂) : ⇑f.toEquiv = f := (rfl)

@[simp] theorem map_tau0 (f : H₁.Iso H₂) (x : X₁) : f (H₁.tau0 x) = H₂.tau0 (f x) := f.map_tau0' x

@[simp] theorem map_tau1 (f : H₁.Iso H₂) (x : X₁) : f (H₁.tau1 x) = H₂.tau1 (f x) := f.map_tau1' x

@[simp] theorem map_tau2 (f : H₁.Iso H₂) (x : X₁) : f (H₁.tau2 x) = H₂.tau2 (f x) := f.map_tau2' x

/-- The identity isomorphism of a flag hypermap. -/
@[refl] def refl (H : FlagHypermap X₁) : H.Iso H where
  toEquiv := Equiv.refl X₁; map_tau0' _ := rfl; map_tau1' _ := rfl; map_tau2' _ := rfl

/-- The inverse of a flag-hypermap isomorphism. -/
@[symm] def symm (f : H₁.Iso H₂) : H₂.Iso H₁ where
  toEquiv := f.toEquiv.symm
  map_tau0' y := EquivLike.injective f <| by
    simp only [Equiv.toFun_as_coe, ← f.coe_toEquiv, Equiv.apply_symm_apply, f.map_tau0]
  map_tau1' y := EquivLike.injective f <| by
    simp only [Equiv.toFun_as_coe, ← f.coe_toEquiv, Equiv.apply_symm_apply, f.map_tau1]
  map_tau2' y := EquivLike.injective f <| by
    simp only [Equiv.toFun_as_coe, ← f.coe_toEquiv, Equiv.apply_symm_apply, f.map_tau2]

/-- Composition of flag-hypermap isomorphisms. -/
@[trans] def trans (f : H₁.Iso H₂) (g : H₂.Iso H₃) : H₁.Iso H₃ where
  toEquiv := f.toEquiv.trans g.toEquiv
  map_tau0' x := by simp only [Equiv.toFun_as_coe, Equiv.trans_apply, coe_toEquiv, map_tau0]
  map_tau1' x := by simp only [Equiv.toFun_as_coe, Equiv.trans_apply, coe_toEquiv, map_tau1]
  map_tau2' x := by simp only [Equiv.toFun_as_coe, Equiv.trans_apply, coe_toEquiv, map_tau2]

@[simp] theorem coe_refl (H : FlagHypermap X₁) : ⇑(refl H) = id := (rfl)

@[simp] theorem trans_apply (f : H₁.Iso H₂) (g : H₂.Iso H₃) (x : X₁) :
    (f.trans g) x = g (f x) := (rfl)

@[simp] theorem symm_apply_apply (f : H₁.Iso H₂) (x : X₁) :
    f.symm (f x) = x := f.toEquiv.symm_apply_apply x

@[simp] theorem apply_symm_apply (f : H₁.Iso H₂) (y : X₂) :
    f (f.symm y) = y := f.toEquiv.apply_symm_apply y

@[simp] theorem symm_symm (f : H₁.Iso H₂) : f.symm.symm = f := by ext x; rfl

@[simp] theorem refl_trans (f : H₁.Iso H₂) : (refl H₁).trans f = f := by ext x; rfl

@[simp] theorem trans_refl (f : H₁.Iso H₂) : f.trans (refl H₂) = f := by ext x; rfl

@[simp] theorem symm_trans_self (f : H₁.Iso H₂) : f.symm.trans f = refl H₂ := by ext y; simp

@[simp] theorem trans_symm_self (f : H₁.Iso H₂) : f.trans f.symm = refl H₁ := by ext x; simp

theorem trans_assoc (f : H₁.Iso H₂) (g : H₂.Iso H₃) (h : H₃.Iso H₄) :
    (f.trans g).trans h = f.trans (g.trans h) := by ext x; rfl

@[simp] theorem permCongr_tau0 (f : H₁.Iso H₂) : f.toEquiv.permCongr H₁.tau0 = H₂.tau0 := by
  ext y; rw [Equiv.permCongr_apply, coe_toEquiv, f.map_tau0]
  exact congrArg H₂.tau0 (f.toEquiv.apply_symm_apply y)

@[simp] theorem permCongr_tau1 (f : H₁.Iso H₂) : f.toEquiv.permCongr H₁.tau1 = H₂.tau1 := by
  ext y; rw [Equiv.permCongr_apply, coe_toEquiv, f.map_tau1]
  exact congrArg H₂.tau1 (f.toEquiv.apply_symm_apply y)

@[simp] theorem permCongr_tau2 (f : H₁.Iso H₂) : f.toEquiv.permCongr H₁.tau2 = H₂.tau2 := by
  ext y; rw [Equiv.permCongr_apply, coe_toEquiv, f.map_tau2]
  exact congrArg H₂.tau2 (f.toEquiv.apply_symm_apply y)

@[simp] theorem map_monodromyGroup (f : H₁.Iso H₂) :
    H₁.monodromyGroup.map f.toEquiv.permCongrHom = H₂.monodromyGroup := by
  rw [H₁.monodromyGroup_def, H₂.monodromyGroup_def, MonoidHom.map_closure]; simp

/-- The group isomorphism `H₁.monodromyGroup ≃* H₂.monodromyGroup` induced by `f`. -/
def monodromyGroupEquiv (f : H₁.Iso H₂) : H₁.monodromyGroup ≃* H₂.monodromyGroup :=
  (f.toEquiv.permCongrHom.subgroupMap H₁.monodromyGroup).trans
    (MulEquiv.subgroupCongr f.map_monodromyGroup)

/-- The equivalence `H₁.Vertex ≃ H₂.Vertex` induced by a flag-hypermap isomorphism. -/
def vertexEquiv (f : H₁.Iso H₂) : H₁.Vertex ≃ H₂.Vertex :=
  Quotient.congr f.toEquiv fun x y ↦ orbitRel_closure_pair_permCongr f.toEquiv H₁.involutive_tau1
    H₁.involutive_tau2 H₂.involutive_tau1 H₂.involutive_tau2 f.permCongr_tau1 f.permCongr_tau2 x y

@[simp] theorem vertexEquiv_vertexOf (f : H₁.Iso H₂) (x : X₁) :
    f.vertexEquiv (H₁.vertexOf x) = H₂.vertexOf (f x) := (rfl)

@[simp] theorem vertexEquiv_symm_vertexOf (f : H₁.Iso H₂) (y : X₂) :
    f.vertexEquiv.symm (H₂.vertexOf y) = H₁.vertexOf (f.symm y) := (rfl)

/-- The equivalence `H₁.Hyperedge ≃ H₂.Hyperedge` induced by a flag-hypermap isomorphism. -/
def hyperedgeEquiv (f : H₁.Iso H₂) : H₁.Hyperedge ≃ H₂.Hyperedge :=
  Quotient.congr f.toEquiv fun x y ↦ orbitRel_closure_pair_permCongr f.toEquiv H₁.involutive_tau0
    H₁.involutive_tau2 H₂.involutive_tau0 H₂.involutive_tau2 f.permCongr_tau0 f.permCongr_tau2 x y

@[simp] theorem hyperedgeEquiv_hyperedgeOf (f : H₁.Iso H₂) (x : X₁) :
    f.hyperedgeEquiv (H₁.hyperedgeOf x) = H₂.hyperedgeOf (f x) := (rfl)

@[simp] theorem hyperedgeEquiv_symm_hyperedgeOf (f : H₁.Iso H₂) (y : X₂) :
    f.hyperedgeEquiv.symm (H₂.hyperedgeOf y) = H₁.hyperedgeOf (f.symm y) := (rfl)

/-- The equivalence `H₁.Face ≃ H₂.Face` induced by a flag-hypermap isomorphism. -/
def faceEquiv (f : H₁.Iso H₂) : H₁.Face ≃ H₂.Face :=
  Quotient.congr f.toEquiv fun x y ↦ orbitRel_closure_pair_permCongr f.toEquiv H₁.involutive_tau0
    H₁.involutive_tau1 H₂.involutive_tau0 H₂.involutive_tau1 f.permCongr_tau0 f.permCongr_tau1 x y

@[simp] theorem faceEquiv_faceOf (f : H₁.Iso H₂) (x : X₁) :
    f.faceEquiv (H₁.faceOf x) = H₂.faceOf (f x) := (rfl)

@[simp] theorem faceEquiv_symm_faceOf (f : H₁.Iso H₂) (y : X₂) :
    f.faceEquiv.symm (H₂.faceOf y) = H₁.faceOf (f.symm y) := (rfl)

/-- The equivalence `H₁.Tau0Edge ≃ H₂.Tau0Edge` induced by a flag-hypermap isomorphism. -/
def tau0EdgeEquiv (f : H₁.Iso H₂) : H₁.Tau0Edge ≃ H₂.Tau0Edge :=
  Quotient.congr f.toEquiv fun _ _ ↦ by
    rw [← f.permCongr_tau0]; exact (Equiv.Perm.sameCycle_permCongr H₁.tau0 f.toEquiv).symm

@[simp] theorem tau0EdgeEquiv_tau0EdgeOf (f : H₁.Iso H₂) (x : X₁) :
    f.tau0EdgeEquiv (H₁.tau0EdgeOf x) = H₂.tau0EdgeOf (f x) := (rfl)

@[simp] theorem tau0EdgeEquiv_symm_tau0EdgeOf (f : H₁.Iso H₂) (y : X₂) :
    f.tau0EdgeEquiv.symm (H₂.tau0EdgeOf y) = H₁.tau0EdgeOf (f.symm y) := (rfl)

/-- The multigraph isomorphism `H₁.vertexAdjGraph.Iso H₂.vertexAdjGraph` induced by `f`. -/
def vertexAdjGraphIso (f : H₁.Iso H₂) : H₁.vertexAdjGraph.Iso H₂.vertexAdjGraph where
  vertexEquiv := ⟨fun u ↦ ⟨f.vertexEquiv u.1, Set.mem_univ _⟩,
    fun v ↦ ⟨f.vertexEquiv.symm v.1, Set.mem_univ _⟩,
    fun u ↦ Subtype.ext (f.vertexEquiv.symm_apply_apply u.1),
    fun v ↦ Subtype.ext (f.vertexEquiv.apply_symm_apply v.1)⟩
  edgeEquiv := ⟨fun e ↦ ⟨f.tau0EdgeEquiv e.1, Set.mem_univ _⟩,
    fun e ↦ ⟨f.tau0EdgeEquiv.symm e.1, Set.mem_univ _⟩,
    fun e ↦ Subtype.ext (f.tau0EdgeEquiv.symm_apply_apply e.1),
    fun e ↦ Subtype.ext (f.tau0EdgeEquiv.apply_symm_apply e.1)⟩
  map_isLink_iff e u v := by
    rw [vertexAdjGraph_isLink_iff, vertexAdjGraph_isLink_iff]; dsimp only [Equiv.coe_fn_mk]
    refine ⟨fun ⟨y, hy, h⟩ ↦ ⟨f.symm y, f.tau0EdgeEquiv.injective (by simpa using hy),
        h.elim (fun ⟨hu, hv⟩ ↦ Or.inl ⟨f.vertexEquiv.injective (by simpa using hu),
          f.vertexEquiv.injective (by simpa using hv)⟩)
          (fun ⟨hv, hu⟩ ↦ Or.inr ⟨f.vertexEquiv.injective (by simpa using hv),
            f.vertexEquiv.injective (by simpa using hu)⟩)⟩,
      fun ⟨x, hx, h⟩ ↦ ⟨f x, by simpa using congrArg f.tau0EdgeEquiv hx,
        h.elim (fun ⟨hu, hv⟩ ↦ Or.inl ⟨by simpa using congrArg f.vertexEquiv hu,
          by simpa using congrArg f.vertexEquiv hv⟩)
          (fun ⟨hv, hu⟩ ↦ Or.inr ⟨by simpa using congrArg f.vertexEquiv hv,
            by simpa using congrArg f.vertexEquiv hu⟩)⟩⟩

private theorem isPretransitive_of_iso {X₁ : Type u} {X₂ : Type v}
    {H₁ : FlagHypermap X₁} {H₂ : FlagHypermap X₂} (f : H₁.Iso H₂)
    (h : _root_.MulAction.IsPretransitive H₁.monodromyGroup X₁) :
    _root_.MulAction.IsPretransitive H₂.monodromyGroup X₂ := by
  refine _root_.MulAction.IsPretransitive.mk fun y₁ y₂ ↦ ?_
  obtain ⟨g, hg⟩ := h.exists_smul_eq (f.symm y₁) (f.symm y₂)
  refine ⟨f.monodromyGroupEquiv g, ?_⟩
  change f.toEquiv.permCongr (g : Equiv.Perm X₁) y₁ = y₂
  rw [Equiv.permCongr_apply, coe_toEquiv]; exact (congrArg f hg).trans (f.apply_symm_apply y₂)

/-- Isomorphic flag hypermaps are simultaneously connected or disconnected. -/
theorem isConnected_iff (f : H₁.Iso H₂) : H₁.IsConnected ↔ H₂.IsConnected := by
  rw [H₁.isConnected_def, H₂.isConnected_def]
  exact ⟨isPretransitive_of_iso f, isPretransitive_of_iso f.symm⟩

/-- Isomorphic flag hypermaps are simultaneously bipartite or non-bipartite. -/
theorem isBipartite_iff (f : H₁.Iso H₂) : H₁.IsBipartite ↔ H₂.IsBipartite :=
  f.vertexAdjGraphIso.isBipartite_iff

/-- Isomorphic flag hypermaps are simultaneously orientable or non-orientable. -/
theorem isOrientable_iff (f : H₁.Iso H₂) : H₁.IsOrientable ↔ H₂.IsOrientable := by
  rw [H₁.isOrientable_def, H₂.isOrientable_def]
  refine ⟨fun ⟨ω, hω⟩ ↦ ⟨fun y ↦ ω (f.symm y), fun y ↦ ⟨by simpa [f.symm.map_tau0] using
      (hω (f.symm y)).1, by simpa [f.symm.map_tau1] using (hω (f.symm y)).2.1,
      by simpa [f.symm.map_tau2] using (hω (f.symm y)).2.2⟩⟩,
    fun ⟨ω, hω⟩ ↦ ⟨fun x ↦ ω (f x), fun x ↦ ⟨(congrArg ω (f.map_tau0 x)).trans (hω (f x)).1,
      (congrArg ω (f.map_tau1 x)).trans (hω (f x)).2.1,
      (congrArg ω (f.map_tau2 x)).trans (hω (f x)).2.2⟩⟩⟩
section Finite
variable [Fintype X₁] [Fintype X₂]

private theorem flagCount_eq_of_equiv {ι₁ ι₂ : Type*} (e : X₁ ≃ X₂) (q : ι₁ ≃ ι₂)
    {p₁ : X₁ → ι₁} {p₂ : X₂ → ι₂} (hp : ∀ y : X₂, q.symm (p₂ y) = p₁ (e.symm y))
    {fc₁ : ι₁ → ℕ} {fc₂ : ι₂ → ℕ}
    (hfc₁ : ∀ [DecidableEq ι₁] i, fc₁ i = (Finset.univ.filter fun x : X₁ ↦ p₁ x = i).card)
    (hfc₂ : ∀ [DecidableEq ι₂] j, fc₂ j = (Finset.univ.filter fun y : X₂ ↦ p₂ y = j).card)
    (a : ι₁) : fc₂ (q a) = fc₁ a := by
  classical
  rw [hfc₂ (q a), hfc₁ a]
  refine Finset.card_bij (fun y _ ↦ e.symm y) (fun y hy ↦ ?_)
    (fun _ _ _ _ h ↦ e.symm.injective h) fun x hx ↦ ?_
  · rw [Finset.mem_filter] at hy ⊢
    exact ⟨Finset.mem_univ _, by rw [← hp y, hy.2, q.symm_apply_apply]⟩
  · rw [Finset.mem_filter] at hx
    refine ⟨e x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.symm.injective ?_⟩,
      e.symm_apply_apply x⟩
    rw [hp, e.symm_apply_apply, hx.2, q.symm_apply_apply]

theorem card_flags_eq (f : H₁.Iso H₂) : Fintype.card X₁ = Fintype.card X₂ :=
  Fintype.card_congr f.toEquiv

@[simp] theorem vertexFlagCount_eq (f : H₁.Iso H₂) (v : H₁.Vertex) :
    H₂.vertexFlagCount (f.vertexEquiv v) = H₁.vertexFlagCount v :=
  flagCount_eq_of_equiv f.toEquiv f.vertexEquiv f.vertexEquiv_symm_vertexOf
    H₁.vertexFlagCount_def H₂.vertexFlagCount_def v

@[simp] theorem hyperedgeFlagCount_eq (f : H₁.Iso H₂) (e : H₁.Hyperedge) :
    H₂.hyperedgeFlagCount (f.hyperedgeEquiv e) = H₁.hyperedgeFlagCount e :=
  flagCount_eq_of_equiv f.toEquiv f.hyperedgeEquiv f.hyperedgeEquiv_symm_hyperedgeOf
    H₁.hyperedgeFlagCount_def H₂.hyperedgeFlagCount_def e

@[simp] theorem faceFlagCount_eq (f : H₁.Iso H₂) (q : H₁.Face) :
    H₂.faceFlagCount (f.faceEquiv q) = H₁.faceFlagCount q :=
  flagCount_eq_of_equiv f.toEquiv f.faceEquiv f.faceEquiv_symm_faceOf
    H₁.faceFlagCount_def H₂.faceFlagCount_def q

/-- An isomorphism preserves vertex valences. -/
@[simp] theorem vertexValence_eq (f : H₁.Iso H₂) (v : H₁.Vertex) : H₂.vertexValence
    (f.vertexEquiv v) = H₁.vertexValence v := by
  rw [H₂.vertexValence_def, H₁.vertexValence_def, f.vertexFlagCount_eq v]

/-- An isomorphism preserves hyperedge valences. -/
@[simp] theorem hyperedgeValence_eq (f : H₁.Iso H₂) (e : H₁.Hyperedge) : H₂.hyperedgeValence
    (f.hyperedgeEquiv e) = H₁.hyperedgeValence e := by
  rw [H₂.hyperedgeValence_def, H₁.hyperedgeValence_def, f.hyperedgeFlagCount_eq e]

/-- An isomorphism preserves face valences. -/
@[simp] theorem faceValence_eq (f : H₁.Iso H₂) (q : H₁.Face) : H₂.faceValence
    (f.faceEquiv q) = H₁.faceValence q := by
  rw [H₂.faceValence_def, H₁.faceValence_def, f.faceFlagCount_eq q]

/-- Isomorphic finite flag hypermaps are simultaneously Eulerian or non-Eulerian. -/
theorem isEulerian_iff (f : H₁.Iso H₂) : H₁.IsEulerian ↔ H₂.IsEulerian := by
  rw [H₁.isEulerian_def, H₂.isEulerian_def]
  exact f.vertexEquiv.forall_congr fun v ↦ by rw [f.vertexValence_eq v]

/-- Isomorphic finite flag hypermaps have the same Euler characteristic. -/
theorem eulerChar_eq (f : H₁.Iso H₂) : H₁.eulerChar = H₂.eulerChar := by
  classical
  rw [H₁.eulerChar_def, H₂.eulerChar_def, Fintype.card_congr f.vertexEquiv,
    Fintype.card_congr f.hyperedgeEquiv, Fintype.card_congr f.faceEquiv,
    Fintype.card_congr f.tau0EdgeEquiv]
end Finite
end Iso

/-! ### Four-flag non-vacuity and separation witnesses -/
section Witnesses

/-- A connected, Eulerian, non-bipartite, non-orientable four-flag hypermap (`ℝP²`, χ = 1). -/
@[expose] def projectiveLoop : FlagHypermap (Fin 4) :=
  ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3,
    Equiv.swap 0 3 * Equiv.swap 1 2, (isPerfectMatching_fin_four_iff _).mpr (Or.inl rfl),
    (isPerfectMatching_fin_four_iff _).mpr (Or.inr (Or.inl rfl)),
    (isPerfectMatching_fin_four_iff _).mpr (Or.inr (Or.inr rfl))⟩

/-- A connected, bipartite, orientable, non-Eulerian four-flag hypermap (spherical dipole). -/
@[expose] def sphericalDipole : FlagHypermap (Fin 4) :=
  ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3,
    Equiv.swap 0 2 * Equiv.swap 1 3, (isPerfectMatching_fin_four_iff _).mpr (Or.inl rfl),
    (isPerfectMatching_fin_four_iff _).mpr (Or.inr (Or.inl rfl)),
    (isPerfectMatching_fin_four_iff _).mpr (Or.inr (Or.inl rfl))⟩

/-- A disconnected four-flag hypermap (two disjoint spherical monogons). -/
@[expose] def disconnectedMonogonPair : FlagHypermap (Fin 4) :=
  ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 2 3,
    Equiv.swap 0 1 * Equiv.swap 2 3, (isPerfectMatching_fin_four_iff _).mpr (Or.inl rfl),
    (isPerfectMatching_fin_four_iff _).mpr (Or.inl rfl),
    (isPerfectMatching_fin_four_iff _).mpr (Or.inl rfl)⟩

private theorem isConnected_of_fin4_gen {H : FlagHypermap (Fin 4)}
    (reach : ∀ z : Fin 4, ∃ g ∈ H.monodromyGroup, g 0 = z) : H.IsConnected := by
  rw [H.isConnected_iff]; intro x y
  obtain ⟨gx, hgx, rfl⟩ := reach x; obtain ⟨gy, hgy, rfl⟩ := reach y
  exact ⟨gy * gx⁻¹, mul_mem hgy (inv_mem hgx), by simp⟩

/-- Four-flag witnesses separate connectedness, Eulerianness, bipartiteness, and orientability. -/
theorem four_flag_witness_properties :
    (projectiveLoop.IsConnected ∧ projectiveLoop.IsEulerian ∧
      ¬projectiveLoop.IsBipartite ∧ ¬projectiveLoop.IsOrientable) ∧
    (sphericalDipole.IsConnected ∧ ¬sphericalDipole.IsEulerian ∧
      sphericalDipole.IsBipartite ∧ sphericalDipole.IsOrientable) ∧
    ¬disconnectedMonogonPair.IsConnected := by
  have h01 : projectiveLoop.tau0 0 = 1 := by decide
  have h13 : projectiveLoop.tau1 1 = 3 := by decide
  have h30 : projectiveLoop.tau2 3 = 0 := by decide
  refine ⟨⟨isConnected_of_fin4_gen fun z ↦ by
    fin_cases z
    · exact ⟨1, one_mem _, rfl⟩
    · exact ⟨_, projectiveLoop.tau0_mem_monodromyGroup, h01⟩
    · exact ⟨_, projectiveLoop.tau1_mem_monodromyGroup, by decide⟩
    · exact ⟨_, projectiveLoop.tau2_mem_monodromyGroup, by decide⟩, ?_, ?_, ?_⟩,
    ⟨isConnected_of_fin4_gen fun z ↦ by
    fin_cases z
    · exact ⟨1, one_mem _, rfl⟩
    · exact ⟨_, sphericalDipole.tau0_mem_monodromyGroup, by decide⟩
    · exact ⟨_, sphericalDipole.tau1_mem_monodromyGroup, by decide⟩
    · exact ⟨_, mul_mem sphericalDipole.tau0_mem_monodromyGroup
        sphericalDipole.tau1_mem_monodromyGroup, by decide⟩, ?_, ?_, ?_⟩, ?_⟩
  · rw [projectiveLoop.isEulerian_def]; intro v
    obtain ⟨x, rfl⟩ := projectiveLoop.vertexOf_surjective v
    have h12 : projectiveLoop.tau1 * projectiveLoop.tau2 = projectiveLoop.tau0 := by
      ext z; fin_cases z <;> decide
    rw [projectiveLoop.vertexValence_vertexOf, h12]
    rcases (Nat.dvd_prime Nat.prime_two).mp (Function.isPeriodicPt_iff_minimalPeriod_dvd.mp
        (projectiveLoop.tau0_apply_tau0 x)) with h1 | h2
    · exact absurd h1 fun h ↦ projectiveLoop.tau0_ne x
        (Function.minimalPeriod_eq_one_iff_isFixedPt.mp h)
    · exact h2 ▸ even_two
  · refine projectiveLoop.not_isBipartite_of_vertexOf_tau0_eq (x := 0) ?_
    rw [h01, projectiveLoop.vertexOf_eq_vertexOf_iff]; left; exact ⟨1, by decide⟩
  · rw [projectiveLoop.isOrientable_def]; rintro ⟨ω, hω⟩
    have h1 := (hω 0).1; rw [h01] at h1; have h2 := (hω 1).2.1; rw [h13] at h2
    have h3 := (hω 3).2.2; rw [h30] at h3
    have hc : ω 0 = -ω 0 := by conv_lhs => rw [h3, h2, h1]; simp
    rcases Int.units_eq_one_or (ω 0) with h | h <;> simp [h] at hc
  · rw [sphericalDipole.isEulerian_def]; intro h; have hv := h (sphericalDipole.vertexOf 0)
    rw [sphericalDipole.vertexValence_vertexOf,
      show sphericalDipole.tau1 * sphericalDipole.tau2 = 1 from sphericalDipole.tau1_mul_tau1,
      Equiv.Perm.coe_one, Function.minimalPeriod_id] at hv; exact Nat.not_even_one hv
  · rw [sphericalDipole.isBipartite_iff_exists_sign]
    refine ⟨Quotient.lift (fun x : Fin 4 ↦ if x = 0 ∨ x = 2 then (1 : ℤˣ) else -1)
      fun x y hxy ↦ ?_, fun x ↦ ?_⟩
    · have h' := (orbitRel_closure_pair_iff sphericalDipole.involutive_tau1
        sphericalDipole.involutive_tau2).mp hxy
      rw [show sphericalDipole.tau1 * sphericalDipole.tau2 = 1 from sphericalDipole.tau1_mul_tau1,
        Equiv.Perm.sameCycle_one, Equiv.Perm.sameCycle_one] at h'
      rcases h' with rfl | hxy'
      · rfl
      · rw [← hxy']; fin_cases x <;> decide
    · change (if x = 0 ∨ x = 2 then (1 : ℤˣ) else -1) =
        -(if sphericalDipole.tau0 x = 0 ∨ sphericalDipole.tau0 x = 2 then (1 : ℤˣ) else -1)
      fin_cases x <;> decide
  · rw [sphericalDipole.isOrientable_def]
    refine ⟨fun x ↦ if x = 0 ∨ x = 3 then 1 else -1, fun x ↦ ?_⟩; fin_cases x <;> decide
  · rw [disconnectedMonogonPair.isConnected_iff]; intro h; obtain ⟨g, hg, h02⟩ := h 0 2
    have hinv : ∀ k ∈ disconnectedMonogonPair.monodromyGroup,
        ∀ x : Fin 4, (k x = 0 ∨ k x = 1) ↔ (x = 0 ∨ x = 1) := by
      intro k hk; induction hk using Subgroup.closure_induction with
      | mem z hz => rcases hz with rfl | rfl | rfl <;> intro x <;> fin_cases x <;> decide
      | one => exact fun _ ↦ Iff.rfl
      | mul a b _ _ iha ihb => exact fun x ↦ (iha (b x)).trans (ihb x)
      | inv a _ iha => intro x; simpa using (iha (a⁻¹ x)).symm
    have h01 := (hinv g hg 0).mpr (Or.inl rfl); rw [h02] at h01
    rcases h01 with hq | hq <;> cases hq
end Witnesses
end FlagHypermap
end PaperLib
