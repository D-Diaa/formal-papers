module

public import PaperLib.Combinatorics.Quiver.Noetherian.Decomposition
public import PaperLib.RepresentationTheory.Quiver.MonomialIdeal
public import PaperLib.RingTheory.SimpleModule.ExactAlgebra
public import TauCeti.Combinatorics.Quiver.UnderlyingGraph

/-!
# Connected Component Decomposition of Bound Quiver Algebras

This module decomposes path algebras `kQ` and bound quiver algebras `kQ ⧸ I` over the connected
components of the underlying simple graph `TauCeti.Quiver.underlyingGraph Q`:

- Full subquivers `Quiver.ComponentSubquiver Q c` on connected components, with connectedness of
  the underlying graph (`Quiver.ComponentSubquiver.connected_underlyingGraph`) and matching vertex
  in-degrees and out-degrees.
- Canonical algebra isomorphism `Quiver.pathAlgebraComponentEquiv`:
  $kQ \simeq_k \prod_c k Q_c$.
- Component decomposition `Quiver.boundQuiverComponentDecomposition`:
  $kQ / I \simeq_k \prod_c k Q_c / I_c$ preserving admissibility and monomiality of ideals.
- Ring-indecomposability criterion `Quiver.connected_underlyingGraph_of_isIndecomposableRing`: if
  `kQ / I` is ring-indecomposable over a field `k` with `I` admissible, then `underlyingGraph Q` is
  connected.

## Main declarations

* `Quiver.reachable_of_path`, `Quiver.ComponentSubquiver`,
  `Quiver.ComponentSubquiver.connected_underlyingGraph`,
  `Quiver.ComponentSubquiver.starEquiv`, `Quiver.ComponentSubquiver.costarEquiv`,
  `Quiver.ComponentSubquiver.outDegree_eq`, `Quiver.ComponentSubquiver.inDegree_eq`.
* `Quiver.pathAlgebraComponentEquiv`, `Quiver.boundQuiverComponentDecomposition`,
  `Quiver.connected_underlyingGraph_of_isIndecomposableRing`.
-/

public section

universe u v w

namespace Quiver

open TauCeti.PathAlgebra

/-- Directed paths connect vertices in the same connected component of the underlying graph. -/
theorem reachable_of_path {Q : Type u} [Quiver.{v} Q] {a b : Q} (p : Path a b) :
    (TauCeti.Quiver.underlyingGraph Q).Reachable a b := by
  induction p with
  | nil => exact .refl a
  | @cons x y _ e ih =>
    by_cases hxy : x = y
    · exact hxy ▸ ih
    · exact ih.trans (TauCeti.Quiver.underlyingGraph_adj_of_hom e hxy).reachable

/-- The full subquiver of `Q` on a connected component `c` of `TauCeti.Quiver.underlyingGraph Q`. -/
abbrev ComponentSubquiver (Q : Type u) [Quiver.{v} Q]
    (c : (TauCeti.Quiver.underlyingGraph Q).ConnectedComponent) : Type u :=
  {v : Q // (TauCeti.Quiver.underlyingGraph Q).connectedComponentMk v = c}

namespace ComponentSubquiver

variable {Q : Type u} [Quiver.{v} Q]
  {c : (TauCeti.Quiver.underlyingGraph Q).ConnectedComponent}

instance instQuiver : Quiver.{v} (ComponentSubquiver Q c) where Hom u v := u.1 ⟶ v.1

instance instFinite [Finite Q] : Finite (ComponentSubquiver Q c) := Subtype.finite

instance instFiniteHom [∀ u v : Q, Finite (u ⟶ v)] (u v : ComponentSubquiver Q c) :
    Finite (u ⟶ v) := ‹∀ u v : Q, Finite (u ⟶ v)› u.1 v.1

instance instNonempty : Nonempty (ComponentSubquiver Q c) :=
  let ⟨v, hv⟩ := c.nonempty_supp; ⟨⟨v, hv⟩⟩

/-- Each connected component subquiver has connected underlying graph. -/
theorem connected_underlyingGraph :
    (TauCeti.Quiver.underlyingGraph (ComponentSubquiver Q c)).Connected := ⟨fun u w ↦ by
  obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (u.2.trans w.2.symm)
  have hlift : ∀ {a b : Q} (ha : (TauCeti.Quiver.underlyingGraph Q).connectedComponentMk a = c)
      (q : (TauCeti.Quiver.underlyingGraph Q).Walk a b),
      (TauCeti.Quiver.underlyingGraph (ComponentSubquiver Q c)).Reachable ⟨a, ha⟩
        ⟨b, (SimpleGraph.ConnectedComponent.sound q.reachable.symm).trans ha⟩ := fun ha q ↦ by
    induction q with
    | nil => exact .refl _
    | @cons x y _ hxy _ ih =>
      exact (TauCeti.Quiver.underlyingGraph_adj.mpr ⟨fun h ↦ hxy.ne (congrArg Subtype.val h),
        (TauCeti.Quiver.underlyingGraph_adj.mp hxy).2⟩).reachable.trans
        (ih ((SimpleGraph.ConnectedComponent.sound hxy.reachable.symm).trans ha))
  exact hlift u.2 p⟩

/-- Outgoing stars in a component subquiver agree with those in the ambient quiver. -/
def starEquiv (u : ComponentSubquiver Q c) : Quiver.Star u ≃ Quiver.Star u.1 :=
  ⟨fun s ↦ ⟨s.1.1, s.2⟩, fun s ↦ ⟨⟨s.1, (SimpleGraph.ConnectedComponent.sound
    (reachable_of_path s.2.toPath).symm).trans u.2⟩, s.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Incoming costars in a component subquiver agree with those in the ambient quiver. -/
def costarEquiv (u : ComponentSubquiver Q c) : Quiver.Costar u ≃ Quiver.Costar u.1 :=
  ⟨fun s ↦ ⟨s.1.1, s.2⟩, fun s ↦ ⟨⟨s.1, (SimpleGraph.ConnectedComponent.sound
    (reachable_of_path s.2.toPath)).trans u.2⟩, s.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp] theorem outDegree_eq (u : ComponentSubquiver Q c) :
    outDegree (ComponentSubquiver Q c) u = outDegree Q u.1 := by
  rw [outDegree_def, outDegree_def]; exact Nat.card_congr (starEquiv u)

@[simp] theorem inDegree_eq (u : ComponentSubquiver Q c) :
    inDegree (ComponentSubquiver Q c) u = inDegree Q u.1 := by
  rw [inDegree_def, inDegree_def]; exact Nat.card_congr (costarEquiv u)

private def embedPrefunctor : ComponentSubquiver Q c ⥤q Q := ⟨Subtype.val, fun f ↦ f⟩

private def liftPath {a b : Q}
    (ha : (TauCeti.Quiver.underlyingGraph Q).connectedComponentMk a = c) :
    ∀ p : Path a b, Path (⟨a, ha⟩ : ComponentSubquiver Q c)
      ⟨b, (SimpleGraph.ConnectedComponent.sound (reachable_of_path p).symm).trans ha⟩
  | .nil => .nil
  | .cons p e => (liftPath ha p).cons e

private lemma liftPath_comp {a b d : Q}
    (ha : (TauCeti.Quiver.underlyingGraph Q).connectedComponentMk a = c)
    (p : Path a b) (q : Path b d) :
    (liftPath ha p).comp (liftPath _ q) = liftPath ha (p.comp q) := by
  induction q with | nil => rfl | cons _ _ ih => simp [Path.comp_cons, liftPath, ih]

private lemma mapPath_liftPath {a b : Q}
    (ha : (TauCeti.Quiver.underlyingGraph Q).connectedComponentMk a = c) (p : Path a b) :
    (embedPrefunctor (c := c)).mapPath (liftPath ha p) = p := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [liftPath, Prefunctor.mapPath_cons, ih]; rfl

private lemma liftPath_mapPath {u w : ComponentSubquiver Q c} (p : Path u w) :
    liftPath u.2 ((embedPrefunctor (c := c)).mapPath p) = p := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [Prefunctor.mapPath_cons, liftPath, ih]; rfl

private def liftTotalPath (x : TauCeti.Quiver.TotalPath Q)
    (hx : (TauCeti.Quiver.underlyingGraph Q).connectedComponentMk x.1 = c) :
    TauCeti.Quiver.TotalPath (ComponentSubquiver Q c) :=
  ⟨⟨x.1, hx⟩, ⟨x.2.1, (SimpleGraph.ConnectedComponent.sound
    (reachable_of_path x.2.2).symm).trans hx⟩, liftPath hx x.2.2⟩

private lemma mapTotalPath_liftTotalPath (x : TauCeti.Quiver.TotalPath Q)
    (hx : (TauCeti.Quiver.underlyingGraph Q).connectedComponentMk x.1 = c) :
    (embedPrefunctor (c := c)).mapTotalPath (liftTotalPath x hx) = x := by
  rcases x with ⟨a, b, p⟩
  simp only [liftTotalPath, Prefunctor.mapTotalPath_mk, mapPath_liftPath]; rfl

private lemma embed_mapTotalPath_fst (y : TauCeti.Quiver.TotalPath (ComponentSubquiver Q c)) :
    (TauCeti.Quiver.underlyingGraph Q).connectedComponentMk
      ((embedPrefunctor (c := c)).mapTotalPath y).1 = c :=
  (Prefunctor.mapTotalPath_fst (embedPrefunctor (c := c)) y).symm ▸ y.1.2

private lemma liftTotalPath_mapTotalPath (y : TauCeti.Quiver.TotalPath (ComponentSubquiver Q c)) :
    liftTotalPath ((embedPrefunctor (c := c)).mapTotalPath y) (embed_mapTotalPath_fst y) = y := by
  rcases y with ⟨⟨a, ha⟩, ⟨b, hb⟩, p⟩
  have h1 : (embedPrefunctor (c := c)).mapTotalPath ⟨⟨a, ha⟩, ⟨b, hb⟩, p⟩ =
      ⟨a, b, (embedPrefunctor (c := c)).mapPath p⟩ := Prefunctor.mapTotalPath_mk _ p
  generalize_proofs hp; revert hp; rw [h1]; intro hp
  exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (liftPath_mapPath p))))

end ComponentSubquiver

private lemma projComponent_hcomp {k : Type w} {Q : Type u} [CommSemiring k] [Quiver.{v} Q]
    [DecidableEq (TauCeti.Quiver.underlyingGraph Q).ConnectedComponent]
    (c : (TauCeti.Quiver.underlyingGraph Q).ConnectedComponent)
    {a b d : Q} (p : Path a b) (q : Path d a) :
    ((if hx : (TauCeti.Quiver.underlyingGraph Q).connectedComponentMk a = c
        then ofPath (ComponentSubquiver.liftTotalPath ⟨a, b, p⟩ hx)
        else (0 : TauCeti.pathAlgebra k (ComponentSubquiver Q c))) *
      if hx : (TauCeti.Quiver.underlyingGraph Q).connectedComponentMk d = c
        then ofPath (ComponentSubquiver.liftTotalPath ⟨d, a, q⟩ hx) else 0) =
      if hx : (TauCeti.Quiver.underlyingGraph Q).connectedComponentMk d = c
        then ofPath (ComponentSubquiver.liftTotalPath ⟨d, b, q.comp p⟩ hx) else 0 := by
  by_cases hc : (TauCeti.Quiver.underlyingGraph Q).connectedComponentMk d = c
  · have ha : (TauCeti.Quiver.underlyingGraph Q).connectedComponentMk a = c :=
      (SimpleGraph.ConnectedComponent.sound (reachable_of_path q).symm).trans hc
    simp only [ha, hc, ↓reduceDIte, ComponentSubquiver.liftTotalPath,
      ofPath_mul_ofPath_of_comp, ComponentSubquiver.liftPath_comp]
  · have ha : (TauCeti.Quiver.underlyingGraph Q).connectedComponentMk a ≠ c := fun h ↦
      hc ((SimpleGraph.ConnectedComponent.sound (reachable_of_path q)).trans h)
    simp only [ha, hc, ↓reduceDIte, mul_zero]

private lemma projComponent_hzero {k : Type w} {Q : Type u} [CommSemiring k] [Quiver.{v} Q]
    [DecidableEq (TauCeti.Quiver.underlyingGraph Q).ConnectedComponent]
    (c : (TauCeti.Quiver.underlyingGraph Q).ConnectedComponent)
    {x y : TauCeti.Quiver.TotalPath Q} (hne : y.2.1 ≠ x.1) :
    ((if hx : (TauCeti.Quiver.underlyingGraph Q).connectedComponentMk x.1 = c
        then ofPath (ComponentSubquiver.liftTotalPath x hx)
        else (0 : TauCeti.pathAlgebra k (ComponentSubquiver Q c))) *
      if hy : (TauCeti.Quiver.underlyingGraph Q).connectedComponentMk y.1 = c
        then ofPath (ComponentSubquiver.liftTotalPath y hy) else 0) = 0 := by
  by_cases hx : (TauCeti.Quiver.underlyingGraph Q).connectedComponentMk x.1 = c <;>
    by_cases hy : (TauCeti.Quiver.underlyingGraph Q).connectedComponentMk y.1 = c
  · simp only [hx, hy, ↓reduceDIte]
    exact ofPath_mul_ofPath_of_not_composable fun h ↦ hne (congrArg Subtype.val h)
  · simp [hx, hy]
  · simp [hx, hy]
  · simp [hx, hy]

private lemma projComponent_hone {k : Type w} {Q : Type u} [CommSemiring k] [Quiver.{v} Q]
    [Finite Q] [DecidableEq (TauCeti.Quiver.underlyingGraph Q).ConnectedComponent]
    (c : (TauCeti.Quiver.underlyingGraph Q).ConnectedComponent) :
    let _ := Fintype.ofFinite Q
    ∑ v : Q, (if hx : (TauCeti.Quiver.underlyingGraph Q).connectedComponentMk v = c
        then ofPath (ComponentSubquiver.liftTotalPath ⟨v, v, Path.nil⟩ hx)
        else (0 : TauCeti.pathAlgebra k (ComponentSubquiver Q c))) = 1 := by
  let _ := Fintype.ofFinite Q; let _ := Fintype.ofFinite (ComponentSubquiver Q c)
  dsimp only
  rw [TauCeti.PathAlgebra.one_def, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter
    fun v : Q ↦ (TauCeti.Quiver.underlyingGraph Q).connectedComponentMk v = c)) fun a _ ha ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha; simp [ha]]
  exact (Finset.sum_nbij Subtype.val (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun a ha ↦ ⟨⟨a, (Finset.mem_filter.mp ha).2⟩,
      Finset.mem_univ _, rfl⟩) fun u _ ↦ by
    simp only [u.2, ↓reduceDIte, vertexIdempotent_eq_ofPath]; rfl).symm

private noncomputable def projComponent (k : Type w) (Q : Type u) [CommSemiring k] [Quiver.{v} Q]
    [Finite Q] [DecidableEq (TauCeti.Quiver.underlyingGraph Q).ConnectedComponent]
    (c : (TauCeti.Quiver.underlyingGraph Q).ConnectedComponent) :
    TauCeti.pathAlgebra k Q →ₐ[k] TauCeti.pathAlgebra k (ComponentSubquiver Q c) :=
  liftAlgHom k (fun x ↦ if hx : (TauCeti.Quiver.underlyingGraph Q).connectedComponentMk x.1 = c
    then ofPath (ComponentSubquiver.liftTotalPath x hx) else 0)
    (projComponent_hcomp c) (projComponent_hzero c) (projComponent_hone c)

private lemma projComponent_ofPath {k : Type w} {Q : Type u} [CommSemiring k] [Quiver.{v} Q]
    [Finite Q] [DecidableEq (TauCeti.Quiver.underlyingGraph Q).ConnectedComponent]
    (c : (TauCeti.Quiver.underlyingGraph Q).ConnectedComponent) (x : TauCeti.Quiver.TotalPath Q) :
    projComponent k Q c (ofPath x) =
      if hx : (TauCeti.Quiver.underlyingGraph Q).connectedComponentMk x.1 = c
      then ofPath (ComponentSubquiver.liftTotalPath x hx) else 0 :=
  liftAlgHom_ofPath k _ (projComponent_hcomp c) (projComponent_hzero c) (projComponent_hone c) x

private noncomputable def inclComponent (k : Type w) (Q : Type u) [CommSemiring k] [Quiver.{v} Q]
    (c : (TauCeti.Quiver.underlyingGraph Q).ConnectedComponent) :
    TauCeti.pathAlgebra k (ComponentSubquiver Q c) →ₗ[k] TauCeti.pathAlgebra k Q :=
  liftLinear k fun y ↦ ofPath ((ComponentSubquiver.embedPrefunctor (c := c)).mapTotalPath y)

private lemma inclComponent_ofPath {k : Type w} {Q : Type u} [CommSemiring k] [Quiver.{v} Q]
    (c : (TauCeti.Quiver.underlyingGraph Q).ConnectedComponent)
    (y : TauCeti.Quiver.TotalPath (ComponentSubquiver Q c)) :
    inclComponent k Q c (ofPath y) =
      ofPath ((ComponentSubquiver.embedPrefunctor (c := c)).mapTotalPath y) :=
  liftLinear_ofPath k _ y

private lemma projComponent_inclComponent {k : Type w} {Q : Type u} [CommSemiring k] [Quiver.{v} Q]
    [Finite Q] [DecidableEq (TauCeti.Quiver.underlyingGraph Q).ConnectedComponent]
    (c c' : (TauCeti.Quiver.underlyingGraph Q).ConnectedComponent)
    (y : TauCeti.pathAlgebra k (ComponentSubquiver Q c)) :
    projComponent k Q c' (inclComponent k Q c y) = if h : c = c' then h ▸ y else 0 := by
  induction y using induction_linear with
  | zero => split_ifs with h <;> [subst h; skip] <;> simp
  | add _ _ ha hb => rw [map_add, map_add, ha, hb]; split_ifs with h <;> [subst h; skip] <;> simp
  | single p _ =>
    rw [single_eq_smul_ofPath, map_smul, map_smul, inclComponent_ofPath, projComponent_ofPath]
    by_cases hcc : c = c'
    · subst hcc; simp only [ComponentSubquiver.embed_mapTotalPath_fst, ↓reduceDIte,
        ComponentSubquiver.liftTotalPath_mapTotalPath]
    · have hne : (TauCeti.Quiver.underlyingGraph Q).connectedComponentMk
          ((ComponentSubquiver.embedPrefunctor (c := c)).mapTotalPath p).1 ≠ c' :=
        (ComponentSubquiver.embed_mapTotalPath_fst p).symm ▸ hcc
      simp only [hcc, hne, ↓reduceDIte, smul_zero]

private lemma eq_sum_repr' {k : Type w} {Q : Type u} [CommSemiring k] [Quiver.{v} Q] [Finite Q]
    (f : TauCeti.pathAlgebra k Q) :
    f = ∑ x ∈ ((TauCeti.pathAlgebraBasis k Q).repr f).support,
      (TauCeti.pathAlgebraBasis k Q).repr f x • (ofPath x : TauCeti.pathAlgebra k Q) := by
  conv_lhs => rw [← (TauCeti.pathAlgebraBasis k Q).linearCombination_repr f]
  simp [Finsupp.linearCombination_apply, Finsupp.sum, TauCeti.coe_pathAlgebraBasis]

private lemma isTwoSided_map_of_surjective' {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (hf : Function.Surjective f) (I : Ideal R) [I.IsTwoSided] : (I.map f).IsTwoSided :=
  ⟨fun b ha ↦ by
    obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective f hf).mp ha; obtain ⟨y, rfl⟩ := hf b
    exact (map_mul f x y) ▸ Ideal.mem_map_of_mem f (Ideal.mul_mem_right y I hx)⟩

/-- **Connected component decomposition of a path algebra**: for any finite quiver `Q`, `kQ` is
canonically isomorphic to the finite product of the path algebras of its connected components. -/
noncomputable def pathAlgebraComponentEquiv (k : Type w) (Q : Type u) [CommSemiring k]
    [Quiver.{v} Q] [Finite Q] :
    TauCeti.pathAlgebra k Q ≃ₐ[k]
      ∀ c : (TauCeti.Quiver.underlyingGraph Q).ConnectedComponent,
        TauCeti.pathAlgebra k (ComponentSubquiver Q c) := by
  classical
  have : Finite (TauCeti.Quiver.underlyingGraph Q).ConnectedComponent :=
    Finite.of_surjective _ (fun c ↦ let ⟨v, hv⟩ := c.nonempty_supp; ⟨v, hv⟩)
  let _ := Fintype.ofFinite (TauCeti.Quiver.underlyingGraph Q).ConnectedComponent
  let F : TauCeti.pathAlgebra k Q →ₐ[k] _ := AlgHom.pi (projComponent k Q)
  let G := fun g : ∀ c, TauCeti.pathAlgebra k (ComponentSubquiver Q c) ↦
    ∑ c, inclComponent k Q c (g c)
  have hleft : ∀ a : TauCeti.pathAlgebra k Q, G (F a) = a := fun a ↦ by
    induction a using induction_linear with
    | zero => simp [G, F]
    | add _ _ hx hy =>
      simpa only [G, F, AlgHom.pi_apply, map_add, Pi.add_apply, Finset.sum_add_distrib] using
        congrArg₂ (· + ·) hx hy
    | single x s =>
      have ht : ∀ c, inclComponent k Q c (F (single x s) c) =
          if c = (TauCeti.Quiver.underlyingGraph Q).connectedComponentMk x.1
          then s • ofPath x else 0 := fun c ↦ by
        rw [single_eq_smul_ofPath, map_smul, Pi.smul_apply, AlgHom.pi_apply, projComponent_ofPath]
        by_cases hc : (TauCeti.Quiver.underlyingGraph Q).connectedComponentMk x.1 = c
        · subst hc; simp only [↓reduceDIte, ↓reduceIte, map_smul, inclComponent_ofPath,
            ComponentSubquiver.mapTotalPath_liftTotalPath]
        · simp only [hc, Ne.symm hc, ↓reduceDIte, ↓reduceIte, smul_zero, map_zero]
      change ∑ c, inclComponent k Q c (F (single x s) c) = _
      rw [Finset.sum_congr rfl fun c _ ↦ ht c, Finset.sum_ite_eq', single_eq_smul_ofPath]
      simp only [Finset.mem_univ, ↓reduceIte]
  refine AlgEquiv.ofBijective F ⟨fun x y hxy ↦ by rw [← hleft x, ← hleft y, hxy],
    fun g ↦ ⟨G g, funext fun c ↦ by
      simp only [F, G, AlgHom.pi_apply, map_sum]
      rw [Finset.sum_congr rfl fun c' _ ↦ projComponent_inclComponent c' c (g c')]; simp⟩⟩

/-- **Connected component decomposition of a bound quiver algebra**: over a commutative ring `k`,
every bound quiver algebra `kQ ⧸ I` with `I` admissible decomposes as a product of bound quiver
algebras on the connected components of `Q`, preserving admissibility and monomiality. -/
theorem boundQuiverComponentDecomposition {k : Type w} {Q : Type u} [CommRing k] [Quiver.{v} Q]
    [Finite Q] (I : Ideal (TauCeti.pathAlgebra k Q)) [I.IsTwoSided]
    (hI : TauCeti.IsAdmissibleIdeal I) :
    ∃ (Ic : ∀ c : (TauCeti.Quiver.underlyingGraph Q).ConnectedComponent,
        Ideal (TauCeti.pathAlgebra k (ComponentSubquiver Q c)))
      (_ : ∀ c, (Ic c).IsTwoSided),
      (∀ c, TauCeti.IsAdmissibleIdeal (Ic c)) ∧
      (IsMonomialIdeal I → ∀ c, IsMonomialIdeal (Ic c)) ∧
      Nonempty ((TauCeti.pathAlgebra k Q ⧸ I) ≃ₐ[k]
        ∀ c, TauCeti.pathAlgebra k (ComponentSubquiver Q c) ⧸ Ic c) := by
  classical
  have : Finite (TauCeti.Quiver.underlyingGraph Q).ConnectedComponent :=
    Finite.of_surjective _ (fun c ↦ let ⟨v, hv⟩ := c.nonempty_supp; ⟨v, hv⟩)
  let _ := Fintype.ofFinite (TauCeti.Quiver.underlyingGraph Q).ConnectedComponent
  let Ic := fun c ↦ I.map (projComponent k Q c).toRingHom
  have hpsurj : ∀ c, Function.Surjective (projComponent k Q c) := fun c y ↦
    ⟨inclComponent k Q c y, by simpa using projComponent_inclComponent c c y⟩
  have h2s : ∀ c, (Ic c).IsTwoSided := fun c ↦ isTwoSided_map_of_surjective' _ (hpsurj c) I
  have hadm : ∀ c, TauCeti.IsAdmissibleIdeal (Ic c) := fun c ↦ by
    let _ := h2s c; rw [TauCeti.isAdmissibleIdeal_iff]; obtain ⟨N, hN⟩ := hI.exists_ofPath_mem
    refine ⟨⟨N, fun y hy ↦ ?_⟩, fun a ha ↦ ?_⟩
    · have himg : projComponent k Q c (inclComponent k Q c (ofPath y)) = ofPath y := by
        simpa using projComponent_inclComponent c c (ofPath y)
      rw [inclComponent_ofPath] at himg
      exact himg ▸ Ideal.mem_map_of_mem (projComponent k Q c).toRingHom (hN _ (by simpa using hy))
    · obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ (hpsurj c)).mp ha
      change projComponent k Q c x ∈ TauCeti.arrowIdeal k (ComponentSubquiver Q c) ^ 2
      rw [eq_sum_repr' x, map_sum]; refine Submodule.sum_mem _ fun p hp ↦ ?_
      rw [map_smul, projComponent_ofPath]; split_ifs with hpc
      · rw [Algebra.smul_def]
        refine (TauCeti.arrowIdeal k (ComponentSubquiver Q c) ^ 2).mul_mem_left _
          (TauCeti.mem_arrowIdeal_pow.mpr (TauCeti.ofPath_mem_pathSpan ?_))
        have hlen := TauCeti.mem_pathSpan_iff.mp
          (TauCeti.mem_arrowIdeal_pow.mp (hI.le_arrowIdeal_sq hx)) p (Finsupp.mem_support_iff.mp hp)
        have hleq : (ComponentSubquiver.liftTotalPath p hpc).2.2.length = p.2.2.length := by
          simpa using congrArg (fun z : TauCeti.Quiver.TotalPath Q ↦ z.2.2.length)
            (ComponentSubquiver.mapTotalPath_liftTotalPath p hpc)
        omega
      · rw [smul_zero]; exact Submodule.zero_mem _
  have hmon : IsMonomialIdeal I → ∀ c, IsMonomialIdeal (Ic c) := fun hI c ↦ by
    obtain ⟨S, hS⟩ := (isMonomialIdeal_def _).mp hI
    refine (isMonomialIdeal_def _).mpr
      ⟨{y | ∃ x ∈ S, ∃ hx : (TauCeti.Quiver.underlyingGraph Q).connectedComponentMk x.1 = c,
        ComponentSubquiver.liftTotalPath x hx = y}, ?_⟩
    rw [show Ic c = I.map (projComponent k Q c).toRingHom from rfl, hS, Ideal.map_span]
    refine le_antisymm (Ideal.span_le.mpr fun z hz ↦ ?_) (Ideal.span_le.mpr fun z hz ↦ ?_)
    · rcases hz with ⟨_, ⟨x, hxS, rfl⟩, rfl⟩
      change projComponent k Q c (ofPath x) ∈ _
      rw [projComponent_ofPath]; split_ifs with hxc
      · exact Ideal.subset_span ⟨_, ⟨x, hxS, hxc, rfl⟩, rfl⟩
      · exact Submodule.zero_mem _
    · rcases hz with ⟨_, ⟨x, hxS, hxc, rfl⟩, rfl⟩
      refine Ideal.subset_span ⟨ofPath x, ⟨x, hxS, rfl⟩, ?_⟩
      change projComponent k Q c (ofPath x) = _
      rw [projComponent_ofPath]; split_ifs; rfl
  let ψ : TauCeti.pathAlgebra k Q →ₐ[k]
      ∀ c, let _ := h2s c; TauCeti.pathAlgebra k (ComponentSubquiver Q c) ⧸ Ic c :=
    AlgHom.pi fun c ↦ let _ := h2s c; (Ideal.Quotient.mkₐ k (Ic c)).comp (projComponent k Q c)
  have hψsurj : Function.Surjective ψ := fun g ↦ by
    choose y hy using fun c ↦ let _ := h2s c; Ideal.Quotient.mk_surjective (g c)
    refine ⟨(pathAlgebraComponentEquiv k Q).symm y, funext fun c ↦ ?_⟩
    have hpy : projComponent k Q c ((pathAlgebraComponentEquiv k Q).symm y) = y c :=
      congrFun ((pathAlgebraComponentEquiv k Q).apply_symm_apply y) c
    simpa [ψ, hpy] using hy c
  have hker : RingHom.ker ψ.toRingHom = I := by
    refine le_antisymm (fun f hf ↦ ?_) (fun f hf ↦ by
      rw [RingHom.mem_ker]; ext c; let _ := h2s c
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hf))
    choose a ha haeq using fun c ↦
      (Ideal.mem_map_iff_of_surjective (projComponent k Q c).toRingHom (hpsurj c)).mp (by
        let _ := h2s c; exact Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hf c))
    have hfeq : f = ∑ c, inclComponent k Q c 1 * a c := by
      apply (pathAlgebraComponentEquiv k Q).injective; ext c
      change projComponent k Q c f = projComponent k Q c (∑ c', inclComponent k Q c' 1 * a c')
      have hterm : ∀ c', projComponent k Q c (inclComponent k Q c' 1 * a c') =
          if c' = c then projComponent k Q c (a c) else 0 := fun c' ↦ by
        rw [map_mul, projComponent_inclComponent]
        by_cases h : c' = c; · subst h; simp
        · simp [h]
      rw [map_sum, Finset.sum_congr rfl fun c' _ ↦ hterm c']; simpa using (haeq c).symm
    exact hfeq ▸ Submodule.sum_mem _ fun c _ ↦ I.mul_mem_left _ (ha c)
  exact ⟨Ic, h2s, hadm, hmon, ⟨(Ideal.quotientEquivAlgOfEq k hker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective hψsurj)⟩⟩

/-- If a bound quiver algebra `kQ ⧸ I` over a field `k` is ring-indecomposable, then the underlying
graph of `Q` is connected. -/
theorem connected_underlyingGraph_of_isIndecomposableRing {k : Type w} {Q : Type u} [Field k]
    [Quiver.{v} Q] [Finite Q] {I : Ideal (TauCeti.pathAlgebra k Q)} [I.IsTwoSided]
    (hI : TauCeti.IsAdmissibleIdeal I)
    (hind : IsIndecomposableRing (TauCeti.pathAlgebra k Q ⧸ I)) :
    (TauCeti.Quiver.underlyingGraph Q).Connected := by
  classical
  have : Nontrivial (TauCeti.pathAlgebra k Q ⧸ I) := hind.1
  have : Nonempty Q := by
    by_contra h; rw [not_nonempty_iff] at h
    have : Subsingleton (TauCeti.pathAlgebra k Q) := ⟨fun _ _ ↦
      (TauCeti.pathAlgebraBasis k Q).repr.injective (Finsupp.ext fun x ↦ isEmptyElim x.1)⟩
    exact absurd (Ideal.Quotient.mk_surjective (I := I)).subsingleton (not_subsingleton _)
  obtain ⟨Ic, h2s, hadm, _, ⟨edec⟩⟩ := boundQuiverComponentDecomposition I hI
  have hind' := edec.toRingEquiv.isIndecomposableRing_iff.mp hind
  have : Subsingleton (TauCeti.Quiver.underlyingGraph Q).ConnectedComponent := ⟨fun c₁ c₂ ↦ by
    by_contra hne
    let e : ∀ c, let _ := h2s c; TauCeti.pathAlgebra k (ComponentSubquiver Q c) ⧸ Ic c :=
      Pi.single c₁ 1
    have hcent : e ∈ Subsemiring.center _ :=
      Subsemiring.mem_center_iff.mpr fun _ ↦ funext fun c ↦ by
      by_cases h : c = c₁; · subst h; simp [e]
      · simp [e, h]
    have hidem : IsIdempotentElem e := funext fun c ↦ by
      by_cases h : c = c₁; · subst h; simp [e]
      · simp [e, h]
    rcases hind'.2 e hcent hidem with h0 | h1
    · let _ := h2s c₁; have := (hadm c₁).nontrivial_quotient
      have h0' : e c₁ = 0 := congrFun h0 c₁
      rw [show e c₁ = 1 from Pi.single_eq_same c₁ 1] at h0'
      exact (one_ne_zero (α := TauCeti.pathAlgebra k (ComponentSubquiver Q c₁) ⧸ Ic c₁)) h0'
    · let _ := h2s c₂; have := (hadm c₂).nontrivial_quotient
      have h2 : e c₂ = 1 := congrFun h1 c₂
      rw [show e c₂ = 0 from Pi.single_eq_of_ne (Ne.symm hne) 1] at h2
      exact (zero_ne_one (α := TauCeti.pathAlgebra k (ComponentSubquiver Q c₂) ⧸ Ic c₂)) h2⟩
  exact ⟨fun _ _ ↦ SimpleGraph.ConnectedComponent.exact (Subsingleton.elim _ _)⟩

end Quiver
