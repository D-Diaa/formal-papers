module

public import TauCeti.AlgebraicTopology.Homotopy.Relative.Group
public import TauCeti.Topology.Homotopy.HomotopyGroup.LoopSpace

/-!
# Splitting of Homotopy Groups for Retracts

Let $X = (X, A, a_0)$ be a based topological pair (`TauCeti.BasedTopPair`) admitting a continuous
retraction $r : X \to A$ satisfying $r(i(a)) = a$ for all $a \in A$, where $i : A \hookrightarrow X$
is the subspace embedding. From the long exact homotopy sequence of the pair $(X, A, a_0)$ we prove:

1. In every degree (for any index type `N`, including `N = Empty` for `π_0`), the induced map
   $i_* : \pi_N(A, a_0) \to \pi_N(X, a_0)$ is injective
   (`RelHomotopyGroup.injective_homotopyGroupMap_of_retract`), the connecting map
   $\partial : \pi_{N+1}(X, A, a_0) \to \pi_N(A, a_0)$ is constant
   (`RelHomotopyGroup.boundary_eq_const_of_retract`), and
   $j_* : \pi_{N+1}(X, a_0) \to \pi_{N+1}(X, A, a_0)$ is surjective
   (`RelHomotopyGroup.surjective_ofHomotopyGroup_of_retract`).
2. In group degrees `[DecidableEq N] [Nonempty N]` (i.e., $n = |N| + 1 \ge 2$), the boundary
   homomorphism vanishes (`RelHomotopyGroup.boundaryHom_eq_one_of_retract`), the relative
   homotopy group $\pi_{N+1}(X, A, a_0)$ is automatically abelian
   (`RelHomotopyGroup.mul_comm_of_retract`), and the homomorphism
   $(j_*, r_*) : \pi_{N+1}(X, a_0) \to \pi_{N+1}(X, A, a_0) \times \pi_{N+1}(A, a_0)$
   is a group isomorphism (`RelHomotopyGroup.retractMulEquiv`).
3. Specializing to a subspace $A \subseteq X$ with $x_0 \in A$ and $n \ge 2$ via `Fin n ≃ Option
   (Fin (n - 1))`, we obtain `RelHomotopyGroup.retractSubsetMulEquiv` and the bundled
   splitting theorem `RelHomotopyGroup.retract_homotopyGroup_splitting`.

## Main declarations

* `RelHomotopyGroup.injective_homotopyGroupMap_of_retract`: injectivity of $i_*$ in every
  degree.
* `RelHomotopyGroup.boundary_eq_const_of_retract`,
  `RelHomotopyGroup.boundaryHom_eq_one_of_retract`: vanishing of the boundary map $\partial$.
* `RelHomotopyGroup.surjective_ofHomotopyGroup_of_retract`: surjectivity of $j_*$.
* `RelHomotopyGroup.mul_comm_of_retract`: commutativity of $\pi_{N+1}(X, A, a_0)$ for a
  retract pair (even when $|N| = 1$).
* `RelHomotopyGroup.retractMulEquiv`, `RelHomotopyGroup.retractMulEquiv_def`,
  `RelHomotopyGroup.retractMulEquiv_apply`, `RelHomotopyGroup.retractMulEquiv_map_incl`,
  `RelHomotopyGroup.retractMulEquiv_symm_one_left`: canonical isomorphism
  $\pi_{N+1}(X, a_0) \cong \pi_{N+1}(X, A, a_0) \times \pi_{N+1}(A, a_0)$ and its API.
* `RelHomotopyGroup.basedPairOfSubset`, `RelHomotopyGroup.finEquivOptionPred`,
  `RelHomotopyGroup.retractSubsetMulEquiv`,
  `RelHomotopyGroup.retract_homotopyGroup_splitting`: subspace splitting for $n \ge 2$.
* `RelHomotopyGroup.retract_homotopyGroup_splitting_boolProd`,
  `RelHomotopyGroup.not_injective_homotopyGroupMap_unitInterval_endpoints`,
  `RelHomotopyGroup.not_exists_retract_unitInterval_endpoints`: positive and negative witnesses.
-/

public section

noncomputable section

universe u v

open CategoryTheory Set TauCeti TauCeti.RelHomotopyGroup
open scoped unitInterval Topology Topology.Homotopy

namespace RelHomotopyGroup

section GeneralPair

variable {N : Type v} {X : BasedTopPair.{u}}

/-- If `r : C(X.pair.fst, X.pair.snd)` is a retraction onto the subspace of a based pair `X`, then
`r_* ∘ i_* = id` on every homotopy set `π_N(A, a₀)`. -/
private theorem map_retract_map_incl (r : C(X.pair.fst, X.pair.snd))
    (hr : ∀ a, r (X.pair.map a) = a) (b : HomotopyGroup N X.pair.snd X.basepoint) :
    HomotopyGroup.map r (hr X.basepoint) (HomotopyGroup.map X.pair.map.hom rfl b) = b :=
  HomotopyGroup.map_map_of_comp_eq_id r X.pair.map.hom rfl (hr X.basepoint)
    (ContinuousMap.ext hr) b

/-- For a retract pair `(X, A, a₀)`, the inclusion-induced map `i_* : π_N(A, a₀) → π_N(X, a₀)` is
injective for every index type `N` (including `N = Empty`). -/
theorem injective_homotopyGroupMap_of_retract (r : C(X.pair.fst, X.pair.snd))
    (hr : ∀ a, r (X.pair.map a) = a) :
    Function.Injective (HomotopyGroup.map (N := N) (x := X.basepoint) X.pair.map.hom rfl) :=
  Function.HasLeftInverse.injective
    ⟨HomotopyGroup.map r (hr X.basepoint), map_retract_map_incl r hr⟩

/-- For a retract pair `(X, A, a₀)`, the boundary map `∂ : π_{N+1}(X, A, a₀) → π_N(A, a₀)` is
constant at the distinguished class `⟦GenLoop.const⟧`. -/
theorem boundary_eq_const_of_retract (r : C(X.pair.fst, X.pair.snd))
    (hr : ∀ a, r (X.pair.map a) = a) (a : TauCeti.RelHomotopyGroup N X) :
    boundary a = (⟦GenLoop.const⟧ : HomotopyGroup N X.pair.snd X.basepoint) :=
  injective_homotopyGroupMap_of_retract r hr <| by
    rw [homotopyGroupMap_boundary, HomotopyGroup.map_mk, GenLoop.map_const]

/-- For a retract pair `(X, A, a₀)`, the map `j_* : π_{N+1}(X, a₀) → π_{N+1}(X, A, a₀)` is
surjective in every degree. -/
theorem surjective_ofHomotopyGroup_of_retract (r : C(X.pair.fst, X.pair.snd))
    (hr : ∀ a, r (X.pair.map a) = a) :
    Function.Surjective (ofHomotopyGroup (N := N) (X := X)) :=
  fun a ↦ mem_range_ofHomotopyGroup_iff.2 (boundary_eq_const_of_retract r hr a)

section GroupDegrees

variable [DecidableEq N] [Nonempty N]

/-- For a retract pair `(X, A, a₀)` in degrees `|N| ≥ 1`, the boundary homomorphism
`∂ : π_{N+1}(X, A, a₀) →* π_N(A, a₀)` is trivial. -/
theorem boundaryHom_eq_one_of_retract (r : C(X.pair.fst, X.pair.snd))
    (hr : ∀ a, r (X.pair.map a) = a) :
    boundaryHom (N := N) (X := X) = 1 := by
  ext a
  rw [boundaryHom_apply, MonoidHom.one_apply, boundary_eq_const_of_retract r hr a,
    HomotopyGroup.mk_const_eq_one]

/-- For a retract pair `(X, A, a₀)` with `[Nonempty N]`, the relative homotopy group
`π_{N+1}(X, A, a₀)` is commutative (even when `|N| = 1`, i.e., for `π_2(X, A, a₀)`), since it is a
homomorphic image of the commutative group `π_{N+1}(X, a₀)`. -/
theorem mul_comm_of_retract (r : C(X.pair.fst, X.pair.snd)) (hr : ∀ a, r (X.pair.map a) = a)
    (a b : TauCeti.RelHomotopyGroup N X) : a * b = b * a := by
  obtain ⟨a', rfl⟩ := surjective_ofHomotopyGroup_of_retract r hr a
  obtain ⟨b', rfl⟩ := surjective_ofHomotopyGroup_of_retract r hr b
  rw [← ofHomotopyGroup_mul, ← ofHomotopyGroup_mul, mul_comm]

/-- **Retract splitting isomorphism.** For a based pair `X = (X, A, a₀)` with continuous retraction
`r : C(X, A)` and `[DecidableEq N] [Nonempty N]`, the product homomorphism
`(j_*, r_*) : π_{N+1}(X, a₀) →* π_{N+1}(X, A, a₀) × π_{N+1}(A, a₀)` is a group isomorphism. -/
def retractMulEquiv (r : C(X.pair.fst, X.pair.snd)) (hr : ∀ a, r (X.pair.map a) = a) :
    HomotopyGroup (Option N) X.pair.fst (X.pair.map X.basepoint) ≃*
      TauCeti.RelHomotopyGroup N X × HomotopyGroup (Option N) X.pair.snd X.basepoint :=
  MulEquiv.ofBijective
    ((ofHomotopyGroupHom (N := N) (X := X)).prod
      (HomotopyGroup.mapHom (N := Option N) r (hr X.basepoint)))
    ⟨by
      rw [injective_iff_map_eq_one]
      intro g hg
      have hg1 : ofHomotopyGroup g = (default : TauCeti.RelHomotopyGroup N X) := by
        rw [← one_eq_default, ← ofHomotopyGroupHom_apply]
        exact congrArg Prod.fst hg
      have hg2 : HomotopyGroup.map r (hr X.basepoint) g = 1 := congrArg Prod.snd hg
      obtain ⟨h, rfl⟩ := mem_range_homotopyGroupMap_iff.2 hg1
      rw [map_retract_map_incl r hr h] at hg2
      rw [hg2, HomotopyGroup.map_one],
     by
      rintro ⟨k, h⟩
      obtain ⟨g₀, rfl⟩ := surjective_ofHomotopyGroup_of_retract r hr k
      let iHom := HomotopyGroup.mapHom (N := Option N) (x := X.basepoint) X.pair.map.hom rfl
      let rHom := HomotopyGroup.mapHom (N := Option N) r (hr X.basepoint)
      refine ⟨g₀ * (iHom (rHom g₀))⁻¹ * iHom h, Prod.ext ?_ ?_⟩
      · change ofHomotopyGroupHom (g₀ * (iHom (rHom g₀))⁻¹ * iHom h) = ofHomotopyGroup g₀
        have hi (b : HomotopyGroup (Option N) X.pair.snd X.basepoint) :
            ofHomotopyGroupHom (iHom b) = 1 := by
          rw [ofHomotopyGroupHom_apply, one_eq_default]
          exact ofHomotopyGroup_homotopyGroupMap b
        rw [_root_.map_mul, _root_.map_mul, _root_.map_inv, hi, hi, inv_one, mul_one, mul_one,
          ofHomotopyGroupHom_apply]
      · change rHom (g₀ * (iHom (rHom g₀))⁻¹ * iHom h) = h
        have hri (b : HomotopyGroup (Option N) X.pair.snd X.basepoint) : rHom (iHom b) = b :=
          map_retract_map_incl r hr b
        rw [_root_.map_mul, _root_.map_mul, _root_.map_inv, hri, hri, mul_inv_cancel, one_mul]⟩

/-- The underlying monoid homomorphism of `retractMulEquiv` is `(j_*, r_*)`. -/
theorem retractMulEquiv_def (r : C(X.pair.fst, X.pair.snd)) (hr : ∀ a, r (X.pair.map a) = a) :
    (retractMulEquiv (N := N) r hr).toMonoidHom =
      (ofHomotopyGroupHom (N := N) (X := X)).prod
        (HomotopyGroup.mapHom (N := Option N) r (hr X.basepoint)) := by
  ext g <;> rfl

/-- Componentwise evaluation of `retractMulEquiv` as `(j_*(g), r_*(g))`. -/
@[simp, grind =]
theorem retractMulEquiv_apply (r : C(X.pair.fst, X.pair.snd)) (hr : ∀ a, r (X.pair.map a) = a)
    (g : HomotopyGroup (Option N) X.pair.fst (X.pair.map X.basepoint)) :
    retractMulEquiv (N := N) r hr g =
      (ofHomotopyGroup g, HomotopyGroup.map r (hr X.basepoint) g) := by
  change (retractMulEquiv (N := N) r hr).toMonoidHom g = _
  rw [retractMulEquiv_def]
  exact Prod.ext (ofHomotopyGroupHom_apply g) (HomotopyGroup.mapHom_apply r (hr X.basepoint) g)

/-- Under `retractMulEquiv`, the subspace inclusion `i_*` corresponds to `h ↦ (1, h)`. -/
theorem retractMulEquiv_map_incl (r : C(X.pair.fst, X.pair.snd)) (hr : ∀ a, r (X.pair.map a) = a)
    (h : HomotopyGroup (Option N) X.pair.snd X.basepoint) :
    retractMulEquiv (N := N) r hr (HomotopyGroup.map X.pair.map.hom rfl h) = (1, h) := by
  rw [retractMulEquiv_apply, ofHomotopyGroup_homotopyGroupMap, ← one_eq_default,
    map_retract_map_incl r hr h]

/-- Inverse of `retractMulEquiv` on `(1, h)` equals `i_*(h)`. -/
@[simp, grind =]
theorem retractMulEquiv_symm_one_left (r : C(X.pair.fst, X.pair.snd))
    (hr : ∀ a, r (X.pair.map a) = a) (h : HomotopyGroup (Option N) X.pair.snd X.basepoint) :
    (retractMulEquiv (N := N) r hr).symm (1, h) = HomotopyGroup.map X.pair.map.hom rfl h := by
  apply (retractMulEquiv (N := N) r hr).injective
  rw [MulEquiv.apply_symm_apply, retractMulEquiv_map_incl]

end GroupDegrees

end GeneralPair

section SubsetSpecialization

variable {X : Type u} [TopologicalSpace X]

/-- The based topological pair `(X, A, x₀)` associated to a subset `A : Set X` and a basepoint
`x₀ : A`. -/
@[expose] def basedPairOfSubset (A : Set X) (x₀ : A) : BasedTopPair.{u} :=
  ⟨TopPair.ofSubset (X := TopCat.of X) A, x₀⟩

/-- Coordinate reindexing `Fin n ≃ Option (Fin (n - 1))` for `n ≥ 1`. -/
def finEquivOptionPred (n : ℕ) (hn : 1 ≤ n) : Fin n ≃ Option (Fin (n - 1)) :=
  (finCongr (by omega : n = (n - 1) + 1)).trans (finSuccEquiv (n - 1))

/-- For a retract `A ⊆ X` with `x₀ : A`, retraction `r : C(X, A)`, and `n ≥ 2`, the canonical
splitting isomorphism
`π_ n X x₀.1 ≃* TauCeti.RelHomotopyGroup (Fin (n - 1)) (basedPairOfSubset A x₀) × π_ n A x₀`. -/
def retractSubsetMulEquiv {A : Set X} {x₀ : A} (r : C(X, A)) (hr : ∀ a : A, r a = a)
    (n : ℕ) (hn : 2 ≤ n) :
    let _ : NeZero n := ⟨by omega⟩
    let _ : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
    π_ n X x₀.1 ≃*
      TauCeti.RelHomotopyGroup (Fin (n - 1)) (basedPairOfSubset A x₀) × π_ n A x₀ :=
  let _ : NeZero n := ⟨by omega⟩
  let _ : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  let e : Fin n ≃ Option (Fin (n - 1)) := finEquivOptionPred n (by omega)
  (HomotopyGroup.congrMulEquiv (X := X) (x := x₀.1) e).trans <|
    (retractMulEquiv (N := Fin (n - 1)) (X := basedPairOfSubset A x₀) r hr).trans <|
      MulEquiv.prodCongr (MulEquiv.refl _)
        (HomotopyGroup.congrMulEquiv (X := A) (x := x₀) e).symm

/-- **Splitting of homotopy groups of a retract pair (`n ≥ 2`).** If `r : C(X, A)` is a continuous
retraction onto a subspace `A ⊆ X` with `x₀ : A`, then for every `n ≥ 2`:
1. `i_* : π_n(A, x₀) → π_n(X, x₀)` is injective;
2. `j_* : π_n(X, x₀) → π_n(X, A, x₀)` is surjective;
3. the boundary homomorphism `∂ : π_n(X, A, x₀) →* π_{n-1}(A, x₀)` is trivial;
4. `π_n(X, x₀) ≃* π_n(X, A, x₀) × π_n(A, x₀)`. -/
theorem retract_homotopyGroup_splitting {A : Set X} {x₀ : A} (r : C(X, A)) (hr : ∀ a : A, r a = a)
    (n : ℕ) (hn : 2 ≤ n) :
    let : NeZero n := ⟨by omega⟩
    let : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
    Function.Injective
        (HomotopyGroup.map (N := Fin n) (x := x₀) (basedPairOfSubset A x₀).pair.map.hom rfl) ∧
      Function.Surjective
        (ofHomotopyGroup (N := Fin (n - 1)) (X := basedPairOfSubset A x₀) ∘
          HomotopyGroup.congrEquiv (finEquivOptionPred n (by omega))) ∧
      boundaryHom (N := Fin (n - 1)) (X := basedPairOfSubset A x₀) = 1 ∧
      Nonempty (π_ n X x₀.1 ≃*
        TauCeti.RelHomotopyGroup (Fin (n - 1)) (basedPairOfSubset A x₀) × π_ n A x₀) := by
  let : NeZero n := ⟨by omega⟩
  let : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  refine ⟨injective_homotopyGroupMap_of_retract (X := basedPairOfSubset A x₀) r hr,
    (surjective_ofHomotopyGroup_of_retract (X := basedPairOfSubset A x₀) r hr).comp
      (HomotopyGroup.congrEquiv _).surjective,
    boundaryHom_eq_one_of_retract (X := basedPairOfSubset A x₀) r hr,
    ⟨retractSubsetMulEquiv r hr n hn⟩⟩

end SubsetSpecialization

section Witnesses

/-- Positive witness: projecting `Bool × Bool` onto the slice `A = {p | p.2 = false}` yields a
retract pair with nontrivial ambient space and nontrivial subspace satisfying the splitting theorem
in every degree `n ≥ 2`. -/
theorem retract_homotopyGroup_splitting_boolProd (n : ℕ) (hn : 2 ≤ n) :
    let A : Set (Bool × Bool) := {p | p.2 = false}
    let x₀ : A := ⟨(false, false), rfl⟩
    let : NeZero n := ⟨by omega⟩
    let : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
    Nontrivial A ∧
      Nonempty (π_ n (Bool × Bool) x₀.1 ≃*
        TauCeti.RelHomotopyGroup (Fin (n - 1)) (basedPairOfSubset A x₀) × π_ n A x₀) := by
  let A : Set (Bool × Bool) := {p | p.2 = false}
  let x₀ : A := ⟨(false, false), rfl⟩
  let r : C(Bool × Bool, A) := ⟨fun p ↦ ⟨(p.1, false), rfl⟩, continuous_of_discreteTopology⟩
  have hr : ∀ a : A, r a = a := by
    rintro ⟨⟨b₁, b₂⟩, hb₂⟩
    cases hb₂
    rfl
  refine ⟨⟨⟨⟨(false, false), rfl⟩, ⟨(true, false), rfl⟩, by decide⟩⟩,
    ⟨retractSubsetMulEquiv r hr n hn⟩⟩

/-- Negative witness: for the non-retract pair `(I, {0, 1}, 0)`, the inclusion-induced map on
`π_0` is not injective (and consequently `{0, 1}` is not a retract of `I`). -/
theorem not_injective_homotopyGroupMap_unitInterval_endpoints :
    let A : Set I := {0, 1}
    let x₀ : A := ⟨0, .inl rfl⟩
    ¬ Function.Injective
        (HomotopyGroup.map (N := Empty) (x := x₀) (basedPairOfSubset A x₀).pair.map.hom rfl) := by
  intro A x₀ hinj
  let P := basedPairOfSubset A x₀
  let c₀ : Ω^ Empty P.pair.snd P.basepoint :=
    ⟨ContinuousMap.const (I^Empty) (⟨0, .inl rfl⟩ : A), fun _ ⟨i, _⟩ ↦ i.elim⟩
  let c₁ : Ω^ Empty P.pair.snd P.basepoint :=
    ⟨ContinuousMap.const (I^Empty) (⟨1, .inr rfl⟩ : A), fun _ ⟨i, _⟩ ↦ i.elim⟩
  have hmap :
      HomotopyGroup.map P.pair.map.hom rfl (⟦c₀⟧ : HomotopyGroup Empty P.pair.snd P.basepoint) =
      HomotopyGroup.map P.pair.map.hom rfl (⟦c₁⟧ : HomotopyGroup Empty P.pair.snd P.basepoint) := by
    rw [HomotopyGroup.map_mk, HomotopyGroup.map_mk]
    refine Quotient.sound ⟨{
      toFun := fun p ↦ p.1
      continuous_toFun := continuous_fst
      map_zero_left := fun t ↦ (GenLoop.map_apply P.pair.map.hom rfl c₀ t).symm
      map_one_left := fun t ↦ (GenLoop.map_apply P.pair.map.hom rfl c₁ t).symm
      prop' := fun _ _ ⟨i, _⟩ ↦ i.elim }⟩
  have heq : (⟦c₀⟧ : HomotopyGroup Empty P.pair.snd P.basepoint) = ⟦c₁⟧ := hinj hmap
  obtain ⟨H⟩ := Quotient.exact heq
  let e₀ : I^Empty := fun i ↦ i.elim
  let γ : C(I, ℝ) := ⟨fun t ↦ ((H (t, e₀) : A).1 : ℝ),
    continuous_subtype_val.comp (continuous_subtype_val.comp
      (H.continuous.comp (continuous_id.prodMk continuous_const)))⟩
  have hγ0 : γ 0 = 0 := by
    change ((H (0, e₀) : A).1 : ℝ) = ((0 : I) : ℝ)
    exact congrArg (fun a : A ↦ (a.1 : ℝ)) (H.apply_zero e₀)
  have hγ1 : γ 1 = 1 := by
    change ((H (1, e₀) : A).1 : ℝ) = ((1 : I) : ℝ)
    exact congrArg (fun a : A ↦ (a.1 : ℝ)) (H.apply_one e₀)
  have hmid : (1 / 2 : ℝ) ∈ Set.Icc (γ 0) (γ 1) := by
    rw [hγ0, hγ1]
    constructor <;> norm_num
  have hconn : _root_.IsPreconnected (Set.univ : Set I) := isPreconnected_univ
  have hmem : (1 / 2 : ℝ) ∈ γ '' Set.univ :=
    hconn.intermediate_value (Set.mem_univ (0 : I)) (Set.mem_univ (1 : I)) γ.continuous.continuousOn
      hmid
  rcases hmem with ⟨t, -, ht⟩
  rcases (H (t, e₀) : A).2 with h0 | h1
  · have hval : γ t = 0 := by
      change ((H (t, e₀) : A).1 : ℝ) = ((0 : I) : ℝ)
      exact congrArg (fun x : I ↦ (x : ℝ)) h0
    linarith
  · have hval : γ t = 1 := by
      change ((H (t, e₀) : A).1 : ℝ) = ((1 : I) : ℝ)
      exact congrArg (fun x : I ↦ (x : ℝ)) h1
    linarith

/-- Corollary of `injective_homotopyGroupMap_of_retract` and the negative witness above: there is
no continuous retraction from the unit interval `I` onto its boundary `{0, 1}`. -/
theorem not_exists_retract_unitInterval_endpoints :
    ¬ ∃ r : C(I, ({(0 : I), 1} : Set I)), ∀ a : ({(0 : I), 1} : Set I), r a = a := by
  rintro ⟨r, hr⟩
  exact not_injective_homotopyGroupMap_unitInterval_endpoints
    (injective_homotopyGroupMap_of_retract (X := basedPairOfSubset ({(0 : I), 1} : Set I)
      ⟨0, .inl rfl⟩) r hr)

end Witnesses

end RelHomotopyGroup
