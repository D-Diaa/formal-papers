module

public import PaperLib.Algebra.HopfAlgebra.Antipode
public import PaperLib.Combinatorics.LabeledTree.RootedCanonLabel
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.MvPolynomial.Derivation

/-!
# Rooted Trees and the Connes–Kreimer Hopf Algebra

Unlabeled finite rooted trees via Edmonds' canonical nested sorted-list representation
(`PaperLib.ConnesKreimer.RootedTree`), the polynomial forest algebra
(`PaperLib.ConnesKreimer.Hopf`), the grafting operator `graftLinearMap`, the Hochschild 1-cocycle
coproduct, Takeuchi conilpotency from the connected weight grading, the grading biderivation, and
cocommutativity-failure / antipode witnesses.

## Main definitions

- `PaperLib.ConnesKreimer.RootedTree`: unlabeled finite rooted trees via canonical nested sorted
  lists (`SimpleGraph.CanonTree`), with `weight`, `graft`, `children`, `ofSimpleGraph`, `bullet`,
  `corolla`, and `ladder`.
- `PaperLib.ConnesKreimer.Hopf`: the Connes–Kreimer polynomial forest algebra over a commutative
  semiring `R`, with `equivMvPolynomial`, `gen`, `liftEquiv`, weight grading `grade`, and grafting
  operator `graftLinearMap`.
- `PaperLib.ConnesKreimer.counitMap`, `PaperLib.ConnesKreimer.comulMap`,
  `PaperLib.ConnesKreimer.instBialgebra`, `PaperLib.ConnesKreimer.instHopfAlgebra`: the Hochschild
  1-cocycle coproduct, bialgebra, and connected graded Hopf algebra structures.
- `PaperLib.ConnesKreimer.gradingDer`: the weight-grading derivation on `Hopf R`.

## Main results

- `PaperLib.ConnesKreimer.RootedTree.children_graft`,
  `PaperLib.ConnesKreimer.RootedTree.graft_children`,
  `PaperLib.ConnesKreimer.RootedTree.weight_graft`,
  `PaperLib.ConnesKreimer.RootedTree.inductionOn`,
  `PaperLib.ConnesKreimer.RootedTree.ofSimpleGraph_eq_iff`: grafting bijection, weight recursion,
  and rooted graph-isomorphism characterization.
- `PaperLib.ConnesKreimer.hom_ext`, `PaperLib.ConnesKreimer.graftLinearMap_corolla`,
  `PaperLib.ConnesKreimer.graftLinearMap_mem_grade_succ`: universal algebra-homomorphism property
  and degree-`1` weight shift of `graftLinearMap`.
- `PaperLib.ConnesKreimer.comul_gen_graft`, `PaperLib.ConnesKreimer.comul_graftLinearMap`,
  `PaperLib.ConnesKreimer.comul_corolla`, `PaperLib.ConnesKreimer.instIsConnectedGraded`,
  `PaperLib.ConnesKreimer.instIsTakeuchiConilpotent`: Hochschild 1-cocycle coproduct laws, corolla
  formula, connected weight grading, and Takeuchi conilpotency.
- `PaperLib.ConnesKreimer.comul_comp_gradingDer`, `PaperLib.ConnesKreimer.not_isCocomm`,
  `PaperLib.ConnesKreimer.antipode_gen_bullet`,
  `PaperLib.ConnesKreimer.antipode_gen_corolla_one`: coderivation identity, non-cocommutativity
  over any nontrivial semiring, and explicit antipode evaluations on small trees.

## References

- A. Connes and D. Kreimer, *Hopf Algebras, Renormalization and Noncommutative Geometry*,
  Communications in Mathematical Physics **199** (1998), 203–242,
  DOI `10.1007/s002200050499`.
- A. Connes and D. Kreimer, *Renormalization in quantum field theory and the Riemann–Hilbert
  problem I: the Hopf algebra structure of graphs and the main theorem*,
  Communications in Mathematical Physics **210** (2000), 249–273,
  DOI `10.1007/s002200050779`.
- I. Moerdijk, *On the Connes–Kreimer construction of Hopf Algebras*,
  arXiv:math-ph/9907010 (1999).
- F. Panaite, *Relating the Connes–Kreimer and Grossman–Larson Hopf Algebras Built on Rooted Trees*,
  Letters in Mathematical Physics **51** (2000), 211–219,
  DOI `10.1023/a:1007600216187`.
- C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics **155**, Springer-Verlag, New York
  (1995), ISBN 0-387-94370-6, DOI `10.1007/978-1-4612-0783-2`.
-/

public section

open scoped TensorProduct

namespace PaperLib.ConnesKreimer

/-! ### 1. Unlabeled Finite Rooted Trees -/

/-- An unlabeled finite rooted tree, represented by its canonical nested sorted-list shape
`SimpleGraph.CanonTree` together with the recursive sortedness invariant `IsCanon`. -/
@[ext]
structure RootedTree : Type where
  /-- Canonical nested sorted-list shape representing the rooted tree. -/
  canon : SimpleGraph.CanonTree
  /-- Recursive sortedness predicate ensuring unique canonical representation. -/
  isCanon : canon.IsCanon

namespace RootedTree

/-- The projection `RootedTree.canon` is injective. -/
theorem canon_injective : Function.Injective RootedTree.canon := fun _ _ h ↦ RootedTree.ext h

@[simp, grind =] theorem canon_inj {t₁ t₂ : RootedTree} : t₁.canon = t₂.canon ↔ t₁ = t₂ :=
  canon_injective.eq_iff

instance instLinearOrder : LinearOrder RootedTree :=
  LinearOrder.lift' RootedTree.canon canon_injective

@[grind =] theorem le_def {t₁ t₂ : RootedTree} : t₁ ≤ t₂ ↔ t₁.canon ≤ t₂.canon := Iff.rfl

@[grind =] theorem lt_def {t₁ t₂ : RootedTree} : t₁ < t₂ ↔ t₁.canon < t₂.canon := Iff.rfl

/-- Number of vertices of a rooted tree `t` (its combinatorial weight `|t|`). -/
def weight (t : RootedTree) : ℕ := t.canon.size

theorem weight_def (t : RootedTree) : t.weight = t.canon.size := by rfl

/-- Every rooted tree has at least one vertex (`0 < t.weight`). -/
theorem weight_pos (t : RootedTree) : 0 < t.weight := t.canon.size_pos

theorem weight_ne_zero (t : RootedTree) : t.weight ≠ 0 := t.weight_pos.ne'

/-- The grafting operator `B_+` on a multiset forest `F` of rooted trees. -/
def graft (F : Multiset RootedTree) : RootedTree where
  canon := .node (Multiset.sort (F.map RootedTree.canon) (· ≤ ·))
  isCanon := by
    rw [SimpleGraph.CanonTree.isCanon_node]
    refine ⟨Multiset.pairwise_sort _ _, fun c hc ↦ ?_⟩
    rw [Multiset.mem_sort, Multiset.mem_map] at hc; obtain ⟨t, _, rfl⟩ := hc; exact t.isCanon

@[simp, grind =] theorem canon_graft (F : Multiset RootedTree) :
    (graft F).canon = .node (Multiset.sort (F.map RootedTree.canon) (· ≤ ·)) := by rfl

/-- The multiset of immediate child subtrees of the root of `t`. -/
def children (t : RootedTree) : Multiset RootedTree :=
  match h : t.canon with
  | .node cs => ↑(cs.attach.map fun c ↦ ({ canon := c.1, isCanon :=
    (SimpleGraph.CanonTree.isCanon_node.mp (h ▸ t.isCanon)).2 c.1 c.2 } : RootedTree))

private lemma map_canon_children (t : RootedTree) :
    t.children.map RootedTree.canon = match t.canon with | .node cs => ↑cs := by
  cases h : t.canon with
  | node cs =>
    rw [children]; split
    next cs' h' =>
      have hcs : cs' = cs := SimpleGraph.CanonTree.node.inj (h'.symm.trans h)
      subst hcs; rw [Multiset.map_coe, List.map_map]; congr 1; simp

@[simp, grind =] theorem children_graft (F : Multiset RootedTree) : (graft F).children = F := by
  apply Multiset.map_injective canon_injective
  rw [map_canon_children, canon_graft]; dsimp only; rw [Multiset.sort_eq]

@[simp, grind =] theorem graft_children (t : RootedTree) : graft t.children = t := by
  apply RootedTree.ext; rw [canon_graft, map_canon_children]
  cases h : t.canon with
  | node cs =>
    have hpw : cs.Pairwise (· ≤ ·) := (SimpleGraph.CanonTree.isCanon_node.mp (h ▸ t.isCanon)).1
    have hperm : List.Perm (Multiset.sort (↑cs) (· ≤ ·)) cs := by
      rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
    rw [hperm.eq_of_pairwise' (Multiset.pairwise_sort _ _) hpw]

theorem graft_inj {F₁ F₂ : Multiset RootedTree} : graft F₁ = graft F₂ ↔ F₁ = F₂ :=
  ⟨fun h ↦ by rw [← children_graft F₁, h, children_graft], congrArg graft⟩

theorem children_inj {t₁ t₂ : RootedTree} : t₁.children = t₂.children ↔ t₁ = t₂ :=
  ⟨fun h ↦ by rw [← graft_children t₁, h, graft_children], congrArg children⟩

@[simp, grind =] theorem weight_graft (F : Multiset RootedTree) :
    (graft F).weight = 1 + (F.map weight).sum := by
  rw [weight_def, canon_graft, SimpleGraph.CanonTree.size_node]
  congr 1; rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.sort_eq, Multiset.map_map]; rfl

theorem weight_eq_succ_sum_children (t : RootedTree) :
    t.weight = 1 + (t.children.map weight).sum := by
  conv_lhs => rw [← graft_children t]; exact weight_graft t.children

/-- Every immediate child subtree of `t` has strictly smaller weight than `t`. -/
theorem weight_lt_of_mem_children {s t : RootedTree} (hs : s ∈ t.children) :
    s.weight < t.weight := by
  nth_rw 2 [weight_eq_succ_sum_children]
  have hle : s.weight ≤ (t.children.map weight).sum :=
    Multiset.le_sum_of_mem (Multiset.mem_map_of_mem weight hs)
  omega

/-- Strong weight induction on `RootedTree` via grafting `graft F`. -/
theorem inductionOn {motive : RootedTree → Prop}
    (graft : ∀ F : Multiset RootedTree, (∀ s ∈ F, motive s) → motive (graft F))
    (t : RootedTree) : motive t := by
  suffices ∀ n (u : RootedTree), u.weight ≤ n → motive u from this t.weight t le_rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hu; rw [← graft_children u]
    exact graft u.children fun s hs ↦
      ih s.weight (lt_of_lt_of_le (weight_lt_of_mem_children hs) hu) s le_rfl

/-- Canonical unlabeled rooted tree associated to a finite simple-graph tree `(T, r)`. -/
noncomputable def ofSimpleGraph {V : Type*} [Finite V] (T : SimpleGraph V) (hT : T.IsTree)
    (r : V) : RootedTree :=
  ⟨SimpleGraph.canonLabel T hT r r, SimpleGraph.isCanon_canonLabel T hT r r⟩

theorem canon_ofSimpleGraph {V : Type*} [Finite V] (T : SimpleGraph V) (hT : T.IsTree)
    (r : V) : (ofSimpleGraph T hT r).canon = SimpleGraph.canonLabel T hT r r := by rfl

/-- Two finite rooted graph trees determine equal `RootedTree`s iff they are rooted-isomorphic. -/
theorem ofSimpleGraph_eq_iff {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {T₁ : SimpleGraph V₁} (hT₁ : T₁.IsTree) (r₁ : V₁)
    {T₂ : SimpleGraph V₂} (hT₂ : T₂.IsTree) (r₂ : V₂) :
    ofSimpleGraph T₁ hT₁ r₁ = ofSimpleGraph T₂ hT₂ r₂ ↔
      Nonempty (SimpleGraph.RootedTreeIso T₁ r₁ T₂ r₂) := by
  rw [← canon_inj]; exact SimpleGraph.canonLabel_eq_iff_nonempty_rootedTreeIso hT₁ hT₂

/-- The single-vertex rooted tree `• = B_+(∅)`. -/
def bullet : RootedTree := graft 0

theorem bullet_def : bullet = graft 0 := by rfl

@[simp, grind =] theorem children_bullet : bullet.children = 0 := children_graft 0

@[simp, grind =] theorem weight_bullet : bullet.weight = 1 := by simp [bullet_def]

/-- The `n`-leaf corolla `C_n = B_+(•^n)` of weight `n + 1`. -/
def corolla (n : ℕ) : RootedTree := graft (Multiset.replicate n bullet)

theorem corolla_def (n : ℕ) : corolla n = graft (Multiset.replicate n bullet) := by rfl

@[simp, grind =] theorem children_corolla (n : ℕ) :
    (corolla n).children = Multiset.replicate n bullet := children_graft _

@[simp, grind =] theorem weight_corolla (n : ℕ) :
    (corolla n).weight = n + 1 := by simp [corolla_def, add_comm]

@[simp, grind =] theorem corolla_zero : corolla 0 = bullet := by rfl

/-- The corolla family `n ↦ corolla n` is injective. -/
theorem corolla_inj : Function.Injective corolla := by
  intro m n h; have hw := congrArg weight h; simp only [weight_corolla] at hw; omega

/-- The `(n + 1)`-vertex ladder (path) tree `l_n`, defined by `l_0 = •` and `l_{n+1} = B_+(l_n)`. -/
def ladder : ℕ → RootedTree | 0 => bullet | n + 1 => graft {ladder n}

@[simp, grind =] theorem ladder_zero : ladder 0 = bullet := by rfl

@[simp, grind =] theorem ladder_succ (n : ℕ) : ladder (n + 1) = graft {ladder n} := by rfl

@[simp, grind =] theorem weight_ladder (n : ℕ) : (ladder n).weight = n + 1 := by
  induction n with | zero => simp | succ n ih => simp [ih, add_comm]

theorem ladder_one : ladder 1 = corolla 1 := by simp [corolla_def]

/-- At weight `3`, the ladder tree `l_2` and the two-leaf corolla `C_2` are distinct. -/
theorem ladder_two_ne_corolla_two : ladder 2 ≠ corolla 2 := by
  intro h; have hc := congrArg (Multiset.card ∘ children) h; simp at hc
end RootedTree

/-! ### 2. The Connes–Kreimer Polynomial Algebra and Weight Grading -/

section HopfCarrier
variable (R : Type*)
/-- The Connes–Kreimer Hopf algebra over a commutative semiring `R`, carried by
`MvPolynomial RootedTree R`. -/
@[expose] def Hopf [CommSemiring R] : Type _ := MvPolynomial RootedTree R

noncomputable instance instCommSemiring [CommSemiring R] : CommSemiring (Hopf R) :=
  inferInstanceAs (CommSemiring (MvPolynomial RootedTree R))

noncomputable instance instCommRing [CommRing R] : CommRing (Hopf R) :=
  inferInstanceAs (CommRing (MvPolynomial RootedTree R))

noncomputable instance instAlgebra [CommSemiring R] : Algebra R (Hopf R) :=
  inferInstanceAs (Algebra R (MvPolynomial RootedTree R))

noncomputable instance instInhabited [CommSemiring R] : Inhabited (Hopf R) :=
  inferInstanceAs (Inhabited (MvPolynomial RootedTree R))

instance instNontrivial [CommSemiring R] [Nontrivial R] : Nontrivial (Hopf R) :=
  inferInstanceAs (Nontrivial (MvPolynomial RootedTree R))
end HopfCarrier

section PolyAPI
variable (R : Type*) [CommSemiring R]

/-- Canonical `R`-algebra isomorphism identifying `Hopf R` with `MvPolynomial RootedTree R`. -/
noncomputable def equivMvPolynomial : Hopf R ≃ₐ[R] MvPolynomial RootedTree R := AlgEquiv.refl

variable {R} in
/-- The polynomial indeterminate in `Hopf R` corresponding to a rooted tree `t`. -/
noncomputable def gen (t : RootedTree) : Hopf R := MvPolynomial.X t

@[simp, grind =] theorem equivMvPolynomial_gen (t : RootedTree) :
    equivMvPolynomial R (gen t) = MvPolynomial.X t := by rfl

@[simp, grind =] theorem equivMvPolynomial_symm_X (t : RootedTree) :
    (equivMvPolynomial R).symm (MvPolynomial.X t) = gen t := by rfl

/-- Universal mapping equivalence for `R`-algebra homomorphisms out of `Hopf R`. -/
noncomputable def liftEquiv {A : Type*} [CommSemiring A] [Algebra R A] :
    (RootedTree → A) ≃ (Hopf R →ₐ[R] A) where
  toFun f := (MvPolynomial.aeval f).comp (equivMvPolynomial R).toAlgHom
  invFun φ t := φ (gen t)
  left_inv f := funext fun t ↦ by simp
  right_inv φ := by
    apply AlgHom.ext; intro x
    let ψ : MvPolynomial RootedTree R →ₐ[R] A := φ.comp (equivMvPolynomial R).symm.toAlgHom
    have hψ : MvPolynomial.aeval (fun t ↦ φ (gen t)) = ψ :=
      MvPolynomial.algHom_ext fun t ↦ by simp [ψ]
    change (MvPolynomial.aeval (fun t ↦ φ (gen t))) (equivMvPolynomial R x) = φ x
    rw [hψ]; simp [ψ]

@[simp, grind =] theorem liftEquiv_apply_gen {A : Type*} [CommSemiring A] [Algebra R A]
    (f : RootedTree → A) (t : RootedTree) : liftEquiv R f (gen t) = f t := by simp [liftEquiv]

@[simp, grind =] theorem liftEquiv_symm_apply {A : Type*} [CommSemiring A] [Algebra R A]
    (φ : Hopf R →ₐ[R] A) (t : RootedTree) : (liftEquiv R).symm φ t = φ (gen t) := by rfl

/-- Two `R`-algebra homomorphisms out of `Hopf R` coincide iff they agree on all `gen t`. -/
@[ext high] theorem hom_ext {A : Type*} [CommSemiring A] [Algebra R A]
    {φ ψ : Hopf R →ₐ[R] A} (h : ∀ t : RootedTree, φ (gen t) = ψ (gen t)) : φ = ψ :=
  (liftEquiv R).symm.injective (funext h)

/-- Homogeneous weight-`n` submodule of `Hopf R` with respect to `RootedTree.weight`. -/
@[expose] noncomputable def grade (n : ℕ) : Submodule R (Hopf R) :=
  MvPolynomial.weightedHomogeneousSubmodule R RootedTree.weight n

theorem grade_def (n : ℕ) :
    grade R n = MvPolynomial.weightedHomogeneousSubmodule R RootedTree.weight n := rfl

theorem mem_grade_iff {n : ℕ} {x : Hopf R} :
    x ∈ grade R n ↔ MvPolynomial.IsWeightedHomogeneous RootedTree.weight
      (equivMvPolynomial R x) n := Iff.rfl

noncomputable instance instGradedAlgebra : GradedAlgebra (grade R) :=
  let _ := MvPolynomial.weightedGradedAlgebra R RootedTree.weight
  inferInstanceAs (GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule R RootedTree.weight))
variable {R}
theorem one_mem_grade_zero : (1 : Hopf R) ∈ grade R 0 :=
  MvPolynomial.isWeightedHomogeneous_one R RootedTree.weight

theorem algebraMap_mem_grade_zero (r : R) : algebraMap R (Hopf R) r ∈ grade R 0 :=
  MvPolynomial.isWeightedHomogeneous_C RootedTree.weight r

theorem gen_mem_grade (t : RootedTree) : gen t ∈ grade R t.weight :=
  MvPolynomial.isWeightedHomogeneous_X (R := R) RootedTree.weight t

theorem mul_mem_grade {m n : ℕ} {x y : Hopf R} (hx : x ∈ grade R m) (hy : y ∈ grade R n) :
    x * y ∈ grade R (m + n) := MvPolynomial.IsWeightedHomogeneous.mul hx hy

/-- Every degree-`0` element of `Hopf R` is a scalar multiple of `1`. -/
theorem grade_zero_le_range : grade R 0 ≤ LinearMap.range (Algebra.linearMap R (Hopf R)) := by
  intro x hx
  have hcomp := MvPolynomial.weightedHomogeneousComponent_zero
    (R := R) (w := RootedTree.weight) (equivMvPolynomial R x) RootedTree.weight_ne_zero
  have hsame := MvPolynomial.IsWeightedHomogeneous.weightedHomogeneousComponent_same
    ((mem_grade_iff R).mp hx)
  refine ⟨(equivMvPolynomial R x).coeff 0, ?_⟩
  apply (equivMvPolynomial R).injective; rw [Algebra.linearMap_apply, AlgEquiv.commutes]
  simpa [hsame] using hcomp.symm
end PolyAPI

/-! ### 3. The Grafting Linear Operator `B_+` -/

section GraftLinearMap
variable (R : Type*) [CommSemiring R]

private lemma sum_weight_toMultiset (m : RootedTree →₀ ℕ) :
    (m.toMultiset.map RootedTree.weight).sum = Finsupp.weight RootedTree.weight m := by
  induction m using Finsupp.induction with
  | zero => simp
  | single_add t k m _ _ ih =>
    rw [Finsupp.toMultiset_add, Finsupp.toMultiset_single, Multiset.map_add, Multiset.map_nsmul,
      Multiset.map_singleton, Multiset.sum_add, Multiset.sum_nsmul, Multiset.sum_singleton]
    have h1 : (Finsupp.weight RootedTree.weight) (Finsupp.single t k + m) =
        k • t.weight + (Finsupp.weight RootedTree.weight) m := by
      rw [map_add, Finsupp.weight_apply, Finsupp.sum_single_index (a := t) (zero_smul _ _)]
    rw [h1, ih]

private lemma prod_gen_toMultiset (m : RootedTree →₀ ℕ) :
    ((m.toMultiset.map (gen : RootedTree → Hopf R)).prod) =
      (equivMvPolynomial R).symm (MvPolynomial.monomial m 1) := by
  induction m using Finsupp.induction with
  | zero => simp [equivMvPolynomial]
  | single_add t k m _ _ ih =>
    rw [Finsupp.toMultiset_add, Finsupp.toMultiset_single, Multiset.map_add, Multiset.map_nsmul,
      Multiset.map_singleton, Multiset.prod_add, Multiset.prod_nsmul, Multiset.prod_singleton,
      ih, ← equivMvPolynomial_symm_X R t, ← map_pow, ← map_mul]
    congr 1; rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]

/-- The `R`-linear grafting operator `B_+ : Hopf R →ₗ[R] Hopf R`, sending each forest monomial
`∏ t ∈ F, gen t` to `gen (RootedTree.graft F)`. -/
noncomputable def graftLinearMap : Hopf R →ₗ[R] Hopf R :=
  (Finsupp.lsum R fun m : RootedTree →₀ ℕ ↦
    LinearMap.toSpanSingleton R (Hopf R) (gen (RootedTree.graft m.toMultiset))) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap ∘ₗ (equivMvPolynomial R).toLinearMap

@[simp, grind =] theorem graftLinearMap_monomial (m : RootedTree →₀ ℕ) (r : R) :
    graftLinearMap R ((equivMvPolynomial R).symm (MvPolynomial.monomial m r)) =
      r • gen (RootedTree.graft m.toMultiset) := by
  change (Finsupp.lsum R fun m : RootedTree →₀ ℕ ↦
    LinearMap.toSpanSingleton R (Hopf R) (gen (RootedTree.graft m.toMultiset)))
      ((AddMonoidAlgebra.coeffLinearEquiv R) (MvPolynomial.monomial m r)) = _
  have hsingle : (AddMonoidAlgebra.coeffLinearEquiv R)
      (MvPolynomial.monomial m r : MvPolynomial RootedTree R) = Finsupp.single m r := rfl
  rw [hsingle, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]

@[simp, grind =] theorem graftLinearMap_prod_gen (F : Multiset RootedTree) :
    graftLinearMap R (F.map gen).prod = gen (RootedTree.graft F) := by
  classical
  have hm : ((F.toFinsupp.toMultiset.map (gen : RootedTree → Hopf R)).prod) = (F.map gen).prod :=
    by simp
  rw [← hm, prod_gen_toMultiset, graftLinearMap_monomial, one_smul, Multiset.toFinsupp_toMultiset]

@[simp, grind =] theorem graftLinearMap_one :
    graftLinearMap R (1 : Hopf R) = gen RootedTree.bullet := by
  simpa [RootedTree.bullet_def] using graftLinearMap_prod_gen R 0

@[simp, grind =] theorem graftLinearMap_gen (t : RootedTree) :
    graftLinearMap R (gen t) = gen (RootedTree.graft {t}) := by
  simpa using graftLinearMap_prod_gen R {t}

@[simp, grind =] theorem graftLinearMap_corolla (n : ℕ) :
    graftLinearMap R (gen RootedTree.bullet ^ n) = gen (RootedTree.corolla n) := by
  simpa [RootedTree.corolla_def] using
    graftLinearMap_prod_gen R (Multiset.replicate n RootedTree.bullet)

private lemma grade_induction {n : ℕ} (P : Hopf R → Prop) (h0 : P 0)
    (hadd : ∀ a b, P a → P b → P (a + b))
    (hmul : ∀ (r : R) (m : RootedTree →₀ ℕ), Finsupp.weight RootedTree.weight m = n →
      P (r • (m.toMultiset.map (gen : RootedTree → Hopf R)).prod))
    {x : Hopf R} (hx : x ∈ grade R n) : P x := by
  have hx' : (equivMvPolynomial R x).IsWeightedHomogeneous RootedTree.weight n :=
    (mem_grade_iff R).mp hx
  have hind : ∀ p, p.IsWeightedHomogeneous RootedTree.weight n →
      P ((equivMvPolynomial R).symm p) := by
    intro p hp; induction hp using MvPolynomial.IsWeightedHomogeneous.induction_on with
    | zero => simpa using h0
    | add _ _ _ _ h1 h2 => simpa [map_add] using hadd _ _ h1 h2
    | monomial m r hr =>
      have hr1 : MvPolynomial.monomial m r = r • MvPolynomial.monomial m 1 := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hr1, map_smul, ← prod_gen_toMultiset]; exact hmul r m hr
  simpa using hind (equivMvPolynomial R x) hx'

/-- `graftLinearMap R` raises homogeneous weight degree by `1`. -/
theorem graftLinearMap_mem_grade_succ {n : ℕ} {x : Hopf R} (hx : x ∈ grade R n) :
    graftLinearMap R x ∈ grade R (n + 1) := by
  refine grade_induction R (fun y ↦ graftLinearMap R y ∈ grade R (n + 1))
    (by simp) (fun _ _ h1 h2 ↦ by rw [map_add]; exact Submodule.add_mem _ h1 h2)
    (fun r m hm ↦ ?_) hx
  rw [map_smul, graftLinearMap_prod_gen]; refine Submodule.smul_mem _ r ?_
  have hw : (RootedTree.graft m.toMultiset).weight = n + 1 := by
    rw [RootedTree.weight_graft, sum_weight_toMultiset, hm, add_comm]
  rw [← hw]; exact gen_mem_grade _
end GraftLinearMap

/-! ### 4. Hochschild 1-Cocycle Coproduct, Bialgebra, and Hopf Algebra Structure -/

section BialgebraHopf
variable (R : Type*) [CommSemiring R]

/-- The counit algebra homomorphism `ε : Hopf R →ₐ[R] R`, sending every tree generator to `0`. -/
noncomputable def counitMap : Hopf R →ₐ[R] R := liftEquiv R (fun _ ↦ 0)

@[simp, grind =] theorem counitMap_gen (t : RootedTree) : counitMap R (gen t) = 0 := by
  simp [counitMap]

private lemma linearMap_ext_monomial {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : Hopf R →ₗ[R] M}
    (h : ∀ m : RootedTree →₀ ℕ,
      f ((equivMvPolynomial R).symm (MvPolynomial.monomial m 1)) =
      g ((equivMvPolynomial R).symm (MvPolynomial.monomial m 1))) : f = g := by
  apply LinearMap.ext; intro x
  have hx : ∀ p : MvPolynomial RootedTree R,
      f ((equivMvPolynomial R).symm p) = g ((equivMvPolynomial R).symm p) := by
    intro p; induction p using MvPolynomial.induction_on' with
    | monomial m r =>
      have hr : MvPolynomial.monomial m r = r • MvPolynomial.monomial m 1 := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hr, map_smul, map_smul, map_smul, h m]
    | add _ _ hp hq => simp [hp, hq]
  simpa using hx (equivMvPolynomial R x)

theorem counitMap_comp_graftLinearMap : (counitMap R).toLinearMap ∘ₗ graftLinearMap R = 0 := by
  refine linearMap_ext_monomial R fun m ↦ ?_; simp

theorem counitMap_graftLinearMap (x : Hopf R) : counitMap R (graftLinearMap R x) = 0 :=
  LinearMap.congr_fun (counitMap_comp_graftLinearMap R) x

/-- Every homogeneous element of positive weight lies in the kernel of `counitMap R`. -/
theorem counitMap_eq_zero_of_mem_grade {n : ℕ} (hn : 1 ≤ n) {x : Hopf R} (hx : x ∈ grade R n) :
    counitMap R x = 0 := by
  refine grade_induction R (fun y ↦ counitMap R y = 0)
    (by simp) (fun _ _ h1 h2 ↦ by simp [h1, h2]) (fun r m hm ↦ ?_) hx
  have hmnz : m ≠ 0 := fun h0 ↦ by subst h0; simp at hm; omega
  obtain ⟨t, ht⟩ := Finsupp.ne_iff.mp hmnz
  obtain ⟨F', hF'⟩ := Multiset.exists_cons_of_mem
    (show t ∈ m.toMultiset by simpa using Finsupp.mem_support_iff.mpr ht)
  rw [map_smul, hF', Multiset.map_cons, Multiset.prod_cons, map_mul, counitMap_gen,
    zero_mul, smul_zero]

/-- The Connes–Kreimer coproduct algebra homomorphism `Δ : Hopf R →ₐ[R] Hopf R ⊗[R] Hopf R`,
determined on tree generators by well-founded recursion via the Hochschild 1-cocycle law. -/
noncomputable def comulMap : Hopf R →ₐ[R] Hopf R ⊗[R] Hopf R :=
  let step : (RootedTree → Hopf R ⊗[R] Hopf R) → RootedTree → Hopf R ⊗[R] Hopf R :=
    fun f t ↦
      gen t ⊗ₜ[R] 1 + LinearMap.lTensor (Hopf R) (graftLinearMap R) ((t.children.map f).prod)
  liftEquiv R fun t ↦ Nat.rec (fun u ↦ gen u ⊗ₜ[R] 1) (fun _ ih ↦ step ih) t.weight t

private lemma comulMap_gen_eq (t : RootedTree) :
    comulMap R (gen t) = gen t ⊗ₜ[R] 1 + LinearMap.lTensor (Hopf R) (graftLinearMap R)
      ((t.children.map fun s ↦ comulMap R (gen s)).prod) := by
  let step : (RootedTree → Hopf R ⊗[R] Hopf R) → RootedTree → Hopf R ⊗[R] Hopf R := fun f t ↦
    gen t ⊗ₜ[R] 1 + LinearMap.lTensor (Hopf R) (graftLinearMap R) ((t.children.map f).prod)
  let aux : ℕ → RootedTree → Hopf R ⊗[R] Hopf R :=
    Nat.rec (fun t ↦ gen t ⊗ₜ[R] 1) (fun _ ih ↦ step ih)
  have haux : ∀ n m u, u.weight ≤ n → u.weight ≤ m → aux n u = aux m u := by
    intro n; induction n with
    | zero => intro m u h0; exact absurd h0 (not_le_of_gt u.weight_pos)
    | succ n ih =>
      intro m u hn hm; cases m with
      | zero => exact absurd hm (not_le_of_gt u.weight_pos)
      | succ m =>
        change step (aux n) u = step (aux m) u; simp only [step]; congr 3
        exact Multiset.map_congr rfl fun s hs ↦
          ih m s (Nat.lt_succ_iff.mp (lt_of_lt_of_le (RootedTree.weight_lt_of_mem_children hs) hn))
            (Nat.lt_succ_iff.mp (lt_of_lt_of_le (RootedTree.weight_lt_of_mem_children hs) hm))
  have hgen : ∀ u, comulMap R (gen u) = aux u.weight u := fun u ↦ liftEquiv_apply_gen R _ u
  rw [hgen t, show t.weight = (t.weight - 1) + 1 from (Nat.sub_add_cancel t.weight_pos).symm]
  change step (aux (t.weight - 1)) t = _; simp only [step]; congr 3
  refine Multiset.map_congr rfl fun s hs ↦ ?_; rw [hgen s]
  exact haux (t.weight - 1) s.weight s
    (Nat.le_sub_one_of_lt (RootedTree.weight_lt_of_mem_children hs)) le_rfl

/-- **Hochschild 1-cocycle identity** for `comulMap` on a grafted tree `gen (graft F)`. -/
theorem comulMap_gen_graft (F : Multiset RootedTree) :
    comulMap R (gen (RootedTree.graft F)) =
      gen (RootedTree.graft F) ⊗ₜ[R] 1 +
        LinearMap.lTensor (Hopf R) (graftLinearMap R) (comulMap R (F.map gen).prod) := by
  rw [comulMap_gen_eq, RootedTree.children_graft, map_multiset_prod (comulMap R), Multiset.map_map]
  rfl

/-- **Hochschild 1-cocycle equation** on all forest polynomials `x : Hopf R`. -/
theorem comulMap_graftLinearMap (x : Hopf R) :
    comulMap R (graftLinearMap R x) = graftLinearMap R x ⊗ₜ[R] 1 +
      LinearMap.lTensor (Hopf R) (graftLinearMap R) (comulMap R x) := by
  let lhs : Hopf R →ₗ[R] Hopf R ⊗[R] Hopf R := (comulMap R).toLinearMap ∘ₗ graftLinearMap R
  let rhs : Hopf R →ₗ[R] Hopf R ⊗[R] Hopf R :=
    (TensorProduct.mk R (Hopf R) (Hopf R)).flip 1 ∘ₗ graftLinearMap R +
      LinearMap.lTensor (Hopf R) (graftLinearMap R) ∘ₗ (comulMap R).toLinearMap
  have heq : lhs = rhs := by
    refine linearMap_ext_monomial R fun m ↦ ?_
    change comulMap R (graftLinearMap R ((equivMvPolynomial R).symm (MvPolynomial.monomial m 1))) =
      graftLinearMap R ((equivMvPolynomial R).symm (MvPolynomial.monomial m 1)) ⊗ₜ[R] 1 +
        LinearMap.lTensor (Hopf R) (graftLinearMap R)
          (comulMap R ((equivMvPolynomial R).symm (MvPolynomial.monomial m 1)))
    rw [← prod_gen_toMultiset, graftLinearMap_prod_gen, comulMap_gen_graft]
  exact LinearMap.congr_fun heq x

private lemma coassoc_comulMap :
    (Algebra.TensorProduct.assoc R R R (Hopf R) (Hopf R) (Hopf R)).toAlgHom.comp
      ((Algebra.TensorProduct.map (comulMap R) (.id R (Hopf R))).comp (comulMap R)) =
    (Algebra.TensorProduct.map (.id R (Hopf R)) (comulMap R)).comp (comulMap R) := by
  ext t; induction t using RootedTree.inductionOn with
  | graft F ih =>
    let lhsHom := (Algebra.TensorProduct.assoc R R R (Hopf R) (Hopf R) (Hopf R)).toAlgHom.comp
      ((Algebra.TensorProduct.map (comulMap R) (.id R (Hopf R))).comp (comulMap R))
    let rhsHom := (Algebra.TensorProduct.map (.id R (Hopf R)) (comulMap R)).comp (comulMap R)
    have hp : lhsHom (F.map gen).prod = rhsHom (F.map gen).prod := by
      rw [map_multiset_prod, map_multiset_prod, Multiset.map_map, Multiset.map_map]
      exact congrArg Multiset.prod (Multiset.map_congr rfl fun s hs ↦ ih s hs)
    have hnat1 (z : Hopf R ⊗[R] Hopf R) :
        (Algebra.TensorProduct.assoc R R R (Hopf R) (Hopf R) (Hopf R))
          ((Algebra.TensorProduct.map (comulMap R) (.id R (Hopf R)))
            (LinearMap.lTensor (Hopf R) (graftLinearMap R) z)) =
        LinearMap.lTensor (Hopf R) (LinearMap.lTensor (Hopf R) (graftLinearMap R))
          ((Algebra.TensorProduct.assoc R R R (Hopf R) (Hopf R) (Hopf R))
            ((Algebra.TensorProduct.map (comulMap R) (.id R (Hopf R))) z)) := by
      induction z using TensorProduct.inductionOn with
      | tmul a _ =>
        simp only [LinearMap.lTensor_tmul, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq]
        induction (comulMap R a) using TensorProduct.inductionOn <;>
          simp [TensorProduct.add_tmul, map_add, *]
      | add _ _ hx hy => simp [map_add, hx, hy]
    have hnat2 (z : Hopf R ⊗[R] Hopf R) :
        (Algebra.TensorProduct.assoc R R R (Hopf R) (Hopf R) (Hopf R))
          (LinearMap.lTensor (Hopf R) (graftLinearMap R) z ⊗ₜ[R] (1 : Hopf R)) =
        LinearMap.lTensor (Hopf R) ((TensorProduct.mk R (Hopf R) (Hopf R)).flip 1 ∘ₗ
          graftLinearMap R) z := by
      induction z using TensorProduct.inductionOn <;> simp [TensorProduct.add_tmul, map_add, *]
    have hnat3 (z : Hopf R ⊗[R] Hopf R) :
        (Algebra.TensorProduct.map (.id R (Hopf R)) (comulMap R))
          (LinearMap.lTensor (Hopf R) (graftLinearMap R) z) =
        LinearMap.lTensor (Hopf R) ((TensorProduct.mk R (Hopf R) (Hopf R)).flip 1 ∘ₗ
          graftLinearMap R) z +
        LinearMap.lTensor (Hopf R) (LinearMap.lTensor (Hopf R) (graftLinearMap R))
          ((Algebra.TensorProduct.map (.id R (Hopf R)) (comulMap R)) z) := by
      induction z using TensorProduct.inductionOn with
      | tmul _ _ => simp [comulMap_graftLinearMap, TensorProduct.tmul_add]
      | add _ _ hx hy => simp only [map_add, hx, hy]; abel
    change lhsHom (gen (RootedTree.graft F)) = rhsHom (gen (RootedTree.graft F))
    dsimp only [lhsHom, rhsHom] at hp ⊢
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at hp ⊢
    rw [comulMap_gen_graft]
    simp only [map_add, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, map_one,
      Algebra.TensorProduct.one_def]
    rw [comulMap_gen_graft, TensorProduct.add_tmul, map_add, Algebra.TensorProduct.assoc_tmul,
      hnat2, hnat1, hp, hnat3]; abel

private lemma rTensor_counit_comulMap :
    (Algebra.TensorProduct.map (counitMap R) (.id R (Hopf R))).comp (comulMap R) =
      (Algebra.TensorProduct.lid R (Hopf R)).symm := by
  ext t; induction t using RootedTree.inductionOn with
  | graft F ih =>
    let lhsHom := (Algebra.TensorProduct.map (counitMap R) (.id R (Hopf R))).comp (comulMap R)
    let rhsHom := (Algebra.TensorProduct.lid R (Hopf R)).symm.toAlgHom
    have hp : lhsHom (F.map gen).prod = rhsHom (F.map gen).prod := by
      rw [map_multiset_prod, map_multiset_prod, Multiset.map_map, Multiset.map_map]
      exact congrArg Multiset.prod (Multiset.map_congr rfl fun s hs ↦ ih s hs)
    have hnat (z : Hopf R ⊗[R] Hopf R) :
        (Algebra.TensorProduct.map (counitMap R) (.id R (Hopf R)))
          (LinearMap.lTensor (Hopf R) (graftLinearMap R) z) =
        LinearMap.lTensor R (graftLinearMap R)
          ((Algebra.TensorProduct.map (counitMap R) (.id R (Hopf R))) z) := by
      induction z using TensorProduct.inductionOn <;> simp [map_add, *]
    change lhsHom (gen (RootedTree.graft F)) = 1 ⊗ₜ[R] gen (RootedTree.graft F)
    dsimp only [lhsHom, AlgHom.comp_apply] at hp ⊢
    have hp' : (Algebra.TensorProduct.map (counitMap R) (.id R (Hopf R)))
        (comulMap R (F.map gen).prod) = 1 ⊗ₜ[R] (F.map gen).prod := hp
    rw [comulMap_gen_graft, map_add, Algebra.TensorProduct.map_tmul, counitMap_gen,
      TensorProduct.zero_tmul, zero_add, hnat, hp', LinearMap.lTensor_tmul,
      graftLinearMap_prod_gen]

private lemma lTensor_counit_comulMap :
    (Algebra.TensorProduct.map (.id R (Hopf R)) (counitMap R)).comp (comulMap R) =
      (Algebra.TensorProduct.rid R R (Hopf R)).symm := by
  ext t
  have hvanish (z : Hopf R ⊗[R] Hopf R) :
      (Algebra.TensorProduct.map (.id R (Hopf R)) (counitMap R))
        (LinearMap.lTensor (Hopf R) (graftLinearMap R) z) = 0 := by
    induction z using TensorProduct.inductionOn <;> simp [counitMap_graftLinearMap, map_add, *]
  rw [← RootedTree.graft_children t]
  change (Algebra.TensorProduct.map (.id R (Hopf R)) (counitMap R))
      (comulMap R (gen (RootedTree.graft t.children))) =
    gen (RootedTree.graft t.children) ⊗ₜ[R] 1
  rw [comulMap_gen_graft, map_add, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
    map_one, hvanish, add_zero]

/-- Canonical `R`-bialgebra structure on the Connes–Kreimer polynomial algebra `Hopf R`. -/
noncomputable instance instBialgebra : Bialgebra R (Hopf R) :=
  Bialgebra.ofAlgHom (comulMap R) (counitMap R)
    (by exact coassoc_comulMap R) (by exact rTensor_counit_comulMap R)
    (by exact lTensor_counit_comulMap R)

theorem comul_def : Coalgebra.comul (R := R) (A := Hopf R) = (comulMap R).toLinearMap := by rfl

theorem counit_def : Coalgebra.counit (R := R) (A := Hopf R) = (counitMap R).toLinearMap := by rfl

@[simp, grind =] theorem counit_gen (t : RootedTree) :
    Coalgebra.counit (R := R) (gen t : Hopf R) = 0 := counitMap_gen R t

/-- **Hochschild 1-cocycle equation** on `gen (graft F)` for `Coalgebra.comul`. -/
theorem comul_gen_graft (F : Multiset RootedTree) :
    Coalgebra.comul (R := R) (gen (RootedTree.graft F) : Hopf R) =
      gen (RootedTree.graft F) ⊗ₜ[R] 1 +
        LinearMap.lTensor (Hopf R) (graftLinearMap R)
          (Coalgebra.comul (R := R) (F.map gen).prod) := comulMap_gen_graft R F

/-- **Hochschild 1-cocycle equation** on all elements `x : Hopf R` for `Coalgebra.comul`. -/
theorem comul_graftLinearMap (x : Hopf R) :
    Coalgebra.comul (R := R) (graftLinearMap R x) =
      graftLinearMap R x ⊗ₜ[R] 1 +
        LinearMap.lTensor (Hopf R) (graftLinearMap R) (Coalgebra.comul (R := R) x) :=
  comulMap_graftLinearMap R x

@[simp, grind =] theorem comul_gen_bullet :
    Coalgebra.comul (R := R) (gen RootedTree.bullet : Hopf R) =
      gen RootedTree.bullet ⊗ₜ[R] 1 + 1 ⊗ₜ[R] gen RootedTree.bullet := by
  rw [RootedTree.bullet_def, comul_gen_graft]
  simp [Algebra.TensorProduct.one_def, ← RootedTree.bullet_def]

/-- Explicit coproduct formula on corolla generators `gen (corolla n)`. -/
theorem comul_corolla (n : ℕ) :
    Coalgebra.comul (R := R) (gen (RootedTree.corolla n) : Hopf R) =
      (gen (RootedTree.corolla n) : Hopf R) ⊗ₜ[R] (1 : Hopf R) +
        ∑ ij ∈ Finset.antidiagonal n, n.choose ij.1 •
          (((gen RootedTree.bullet : Hopf R) ^ ij.1) ⊗ₜ[R]
            (gen (RootedTree.corolla ij.2) : Hopf R)) := by
  rw [RootedTree.corolla_def, comul_gen_graft]
  have hprod : ((Multiset.replicate n RootedTree.bullet).map (gen : RootedTree → Hopf R)).prod =
      (gen RootedTree.bullet : Hopf R) ^ n := by simp
  rw [hprod, TauCeti.Bialgebra.comul_pow_of_primitive (gen RootedTree.bullet : Hopf R)
    (comul_gen_bullet R) n, map_sum]
  congr 1; refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [map_nsmul, LinearMap.lTensor_tmul, graftLinearMap_corolla]

private lemma finset_sum_submodule_induction {ι M : Type*} [AddCommMonoid M] [Module R M]
    {s : Finset ι} {F : ι → Submodule R M} (P : M → Prop) (hzero : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y)) (hmem : ∀ i ∈ s, ∀ x ∈ F i, P x) :
    ∀ x ∈ ∑ i ∈ s, F i, P x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro x hx; simp only [Finset.sum_empty, Submodule.zero_eq_bot, Submodule.mem_bot] at hx
    exact hx ▸ hzero
  | insert a s ha ih =>
    intro x hx; rw [Finset.sum_insert ha, Submodule.add_eq_sup, Submodule.mem_sup] at hx
    obtain ⟨u, hu, v, hv, rfl⟩ := hx
    exact hadd u v (hmem a (Finset.mem_insert_self a s) u hu)
      (ih (fun i hi ↦ hmem i (Finset.mem_insert_of_mem hi)) v hv)

private noncomputable def antidiagSubmodule (n : ℕ) : Submodule R (Hopf R ⊗[R] Hopf R) :=
  ∑ ij ∈ Finset.antidiagonal n,
    LinearMap.range (_root_.TensorProduct.map (grade R ij.1).subtype (grade R ij.2).subtype)

private lemma tmul_mem_antidiagSubmodule {i j : ℕ} {u v : Hopf R}
    (hu : u ∈ grade R i) (hv : v ∈ grade R j) : u ⊗ₜ[R] v ∈ antidiagSubmodule R (i + j) :=
  (IsConcreteLE.le_iff.mp <| Finset.single_le_sum (a := (i, j))
    (f := fun kl : ℕ × ℕ ↦
      LinearMap.range (_root_.TensorProduct.map (grade R kl.1).subtype (grade R kl.2).subtype))
    (fun _ _ ↦ zero_le) (Finset.mem_antidiagonal.mpr rfl)) ⟨⟨u, hu⟩ ⊗ₜ[R] ⟨v, hv⟩, rfl⟩

private lemma mul_mem_antidiagSubmodule {m n : ℕ} {a b : Hopf R ⊗[R] Hopf R}
    (ha : a ∈ antidiagSubmodule R m) (hb : b ∈ antidiagSubmodule R n) :
    a * b ∈ antidiagSubmodule R (m + n) := by
  refine finset_sum_submodule_induction R (fun x ↦ ∀ y ∈ antidiagSubmodule R n,
    x * y ∈ antidiagSubmodule R (m + n)) (fun _ _ ↦ by simp)
    (fun _ _ h₁ h₂ y hy ↦ by rw [add_mul]; exact Submodule.add_mem _ (h₁ y hy) (h₂ y hy))
    (fun ij hij x hx y hy ↦ ?_) a ha b hb
  refine finset_sum_submodule_induction R (fun z ↦ x * z ∈ antidiagSubmodule R (m + n))
    (by simp) (fun _ _ h₁ h₂ ↦ by rw [mul_add]; exact Submodule.add_mem _ h₁ h₂)
    (fun kl hkl z hz ↦ ?_) y hy
  obtain ⟨t₁, rfl⟩ := hx; obtain ⟨t₂, rfl⟩ := hz
  rw [Finset.mem_antidiagonal] at hij hkl
  induction t₁ using TensorProduct.inductionOn with
  | tmul u₁ v₁ =>
    induction t₂ using TensorProduct.inductionOn with
    | tmul u₂ v₂ =>
      simp only [TensorProduct.map_tmul, Submodule.subtype_apply,
        Algebra.TensorProduct.tmul_mul_tmul]
      rw [show m + n = (ij.1 + kl.1) + (ij.2 + kl.2) by omega]
      exact tmul_mem_antidiagSubmodule R (mul_mem_grade u₁.2 u₂.2) (mul_mem_grade v₁.2 v₂.2)
    | add _ _ hu hv => rw [map_add, mul_add]; exact Submodule.add_mem _ hu hv
  | add _ _ hu hv => rw [map_add, add_mul]; exact Submodule.add_mem _ hu hv

private lemma prod_mem_antidiagSubmodule {ι : Type*} (F : Multiset ι) (w : ι → ℕ)
    (f : ι → Hopf R ⊗[R] Hopf R) (hf : ∀ i ∈ F, f i ∈ antidiagSubmodule R (w i)) :
    (F.map f).prod ∈ antidiagSubmodule R (F.map w).sum := by
  induction F using Multiset.induction_on with
  | empty =>
    simpa [Algebra.TensorProduct.one_def] using
      tmul_mem_antidiagSubmodule R one_mem_grade_zero one_mem_grade_zero
  | cons a F ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    exact mul_mem_antidiagSubmodule R (hf a (Multiset.mem_cons_self a F))
      (ih fun b hb ↦ hf b (Multiset.mem_cons_of_mem hb))

private lemma lTensor_graft_mem_antidiagSubmodule {n : ℕ} {a : Hopf R ⊗[R] Hopf R}
    (ha : a ∈ antidiagSubmodule R n) :
    LinearMap.lTensor (Hopf R) (graftLinearMap R) a ∈ antidiagSubmodule R (n + 1) := by
  refine finset_sum_submodule_induction R
    (fun z ↦ LinearMap.lTensor (Hopf R) (graftLinearMap R) z ∈ antidiagSubmodule R (n + 1))
    (by simp) (fun _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
    (fun ij hij x hx ↦ ?_) a ha
  obtain ⟨t, rfl⟩ := hx; rw [Finset.mem_antidiagonal] at hij
  induction t using TensorProduct.inductionOn with
  | tmul u v =>
    simp only [TensorProduct.map_tmul, Submodule.subtype_apply, LinearMap.lTensor_tmul]
    rw [show n + 1 = ij.1 + (ij.2 + 1) by omega]
    exact tmul_mem_antidiagSubmodule R u.2 (graftLinearMap_mem_grade_succ R v.2)
  | add _ _ hx hy => rw [map_add, map_add]; exact Submodule.add_mem _ hx hy

private lemma comul_gen_mem_antidiag (t : RootedTree) :
    Coalgebra.comul (R := R) (gen t) ∈ antidiagSubmodule R t.weight := by
  induction t using RootedTree.inductionOn with
  | graft F ih =>
    rw [comul_gen_graft]; refine Submodule.add_mem _ ?_ ?_
    · rw [← add_zero (RootedTree.graft F).weight]
      exact tmul_mem_antidiagSubmodule R (gen_mem_grade _) one_mem_grade_zero
    · rw [RootedTree.weight_graft, add_comm 1 _]
      refine lTensor_graft_mem_antidiagSubmodule R ?_
      change comulMap R (F.map gen).prod ∈ _
      rw [map_multiset_prod, Multiset.map_map]
      exact prod_mem_antidiagSubmodule R F RootedTree.weight (fun s ↦ comulMap R (gen s)) ih

/-- `Coalgebra.comul` preserves the weight grading into antidiagonal tensor components. -/
theorem comul_mem_antidiagonal {n : ℕ} {x : Hopf R} (hx : x ∈ grade R n) :
    Coalgebra.comul (R := R) x ∈ ∑ ij ∈ Finset.antidiagonal n, LinearMap.range
      (_root_.TensorProduct.map (grade R ij.1).subtype (grade R ij.2).subtype) := by
  change Coalgebra.comul (R := R) x ∈ antidiagSubmodule R n
  refine grade_induction R (fun y ↦ Coalgebra.comul (R := R) y ∈ antidiagSubmodule R n)
    (by simp) (fun _ _ h1 h2 ↦ by rw [map_add]; exact Submodule.add_mem _ h1 h2)
    (fun r m hm ↦ ?_) hx
  rw [map_smul]; refine Submodule.smul_mem _ r ?_
  change comulMap R (m.toMultiset.map gen).prod ∈ _
  rw [map_multiset_prod, Multiset.map_map, ← hm, ← sum_weight_toMultiset m]
  exact prod_mem_antidiagSubmodule R m.toMultiset RootedTree.weight
    (fun s ↦ comulMap R (gen s)) (fun s _ ↦ comul_gen_mem_antidiag R s)
end BialgebraHopf

section ConnectedGradedHopf
variable {R : Type*} [CommRing R]
/-- The Connes–Kreimer bialgebra `Hopf R` is connected `ℕ`-graded by `grade R`. -/
instance instIsConnectedGraded : Bialgebra.IsConnectedGraded R (grade R) where
  grade_zero_le_range := grade_zero_le_range
  counit_eq_zero_of_mem_pos _ hn _ hx := counitMap_eq_zero_of_mem_grade R hn hx
  comul_mem_antidiagonal _ _ hx := comul_mem_antidiagonal R hx

/-- By connectedness of the weight grading, `Hopf R` is Takeuchi conilpotent. -/
instance instIsTakeuchiConilpotent : Bialgebra.IsTakeuchiConilpotent R (Hopf R) :=
  Bialgebra.IsConnectedGraded.isTakeuchiConilpotent (grade R)

/-- Canonical `R`-Hopf algebra structure on `Hopf R` via Takeuchi's series. -/
noncomputable instance instHopfAlgebra : HopfAlgebra R (Hopf R) :=
  Bialgebra.hopfAlgebraOfConnectedGraded (grade R)
end ConnectedGradedHopf

/-! ### 5. The Grading Biderivation and Coderivation Identity -/

section GradingDerivation
variable (R : Type*) [CommSemiring R]

/-- The grading derivation `D_gr : Derivation R (Hopf R) (Hopf R)`, scaling homogeneous elements
of weight `n` by `n`. -/
noncomputable def gradingDer : Derivation R (Hopf R) (Hopf R) :=
  let D₀ := MvPolynomial.mkDerivation R (fun t : RootedTree ↦ (t.weight : R) • MvPolynomial.X t)
  { toLinearMap := (equivMvPolynomial R).symm.toLinearMap ∘ₗ D₀.toLinearMap ∘ₗ
      (equivMvPolynomial R).toLinearMap
    map_one_eq_zero' := by simp
    leibniz' := fun a b ↦ by
      have h := D₀.leibniz (equivMvPolynomial R a) (equivMvPolynomial R b)
      change (equivMvPolynomial R).symm (D₀ (equivMvPolynomial R (a * b))) =
        a • (equivMvPolynomial R).symm (D₀ (equivMvPolynomial R b)) +
          b • (equivMvPolynomial R).symm (D₀ (equivMvPolynomial R a))
      rw [map_mul, h, map_add, smul_eq_mul, smul_eq_mul]; simp [smul_eq_mul] }

@[simp, grind =] theorem gradingDer_gen (t : RootedTree) :
    gradingDer R (gen t) = (t.weight : R) • gen t := by
  change (equivMvPolynomial R).symm
    (MvPolynomial.mkDerivation R (fun s : RootedTree ↦ (s.weight : R) • MvPolynomial.X s)
      (MvPolynomial.X t)) = _
  simp [gen]

private lemma gradingDer_prod_gen (F : Multiset RootedTree) :
    gradingDer R (F.map gen).prod = ((F.map RootedTree.weight).sum : R) • (F.map gen).prod := by
  induction F using Multiset.induction_on with
  | empty => simp
  | cons t F ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, Derivation.leibniz,
      smul_eq_mul, gradingDer_gen, ih, Nat.cast_add, add_smul]
    rw [Algebra.mul_smul_comm, Algebra.mul_smul_comm, mul_comm (F.map gen).prod (gen t), add_comm]

/-- `gradingDer R` acts on weight-`n` homogeneous elements by scalar multiplication by `n`. -/
theorem gradingDer_of_mem_grade {n : ℕ} {x : Hopf R} (hx : x ∈ grade R n) :
    gradingDer R x = (n : R) • x := by
  refine grade_induction R (fun y ↦ gradingDer R y = (n : R) • y)
    (by simp) (fun _ _ h1 h2 ↦ by simp only [map_add, smul_add, h1, h2])
    (fun r m hm ↦ ?_) hx
  rw [Derivation.map_smul, gradingDer_prod_gen, sum_weight_toMultiset, hm, smul_comm]

/-- **Coderivation identity** for `gradingDer`: `Δ ∘ D_gr = (D_gr ⊗ id + id ⊗ D_gr) ∘ Δ`. -/
theorem comul_comp_gradingDer :
    Coalgebra.comul (R := R) (A := Hopf R) ∘ₗ (gradingDer R).toLinearMap =
      (LinearMap.rTensor (Hopf R) (gradingDer R).toLinearMap +
        LinearMap.lTensor (Hopf R) (gradingDer R).toLinearMap) ∘ₗ
        Coalgebra.comul (R := R) (A := Hopf R) := by
  classical
  apply LinearMap.ext; intro x
  have hgrade : ∀ n : ℕ, ∀ y ∈ grade R n,
      Coalgebra.comul (R := R) (gradingDer R y) =
        (LinearMap.rTensor (Hopf R) (gradingDer R).toLinearMap +
          LinearMap.lTensor (Hopf R) (gradingDer R).toLinearMap) (Coalgebra.comul (R := R) y) := by
    intro n y hy; rw [gradingDer_of_mem_grade R hy, map_smul]
    refine (finset_sum_submodule_induction R (fun z ↦
      (LinearMap.rTensor (Hopf R) (gradingDer R).toLinearMap +
        LinearMap.lTensor (Hopf R) (gradingDer R).toLinearMap) z = (n : R) • z)
      (by simp) (fun a b ha hb ↦ by simp only [map_add, smul_add] at ha hb ⊢; rw [ha, hb])
      (fun ij hij z hz ↦ ?_) (Coalgebra.comul (R := R) y) (comul_mem_antidiagonal R hy)).symm
    obtain ⟨t, rfl⟩ := hz; rw [Finset.mem_antidiagonal] at hij
    induction t using TensorProduct.inductionOn with
    | tmul u v =>
      simp only [TensorProduct.map_tmul, Submodule.subtype_apply, LinearMap.add_apply,
        LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, Derivation.coeFn_coe]
      rw [gradingDer_of_mem_grade R u.2, gradingDer_of_mem_grade R v.2, ← TensorProduct.smul_tmul',
        TensorProduct.tmul_smul, ← hij, Nat.cast_add, add_smul]
    | add _ _ hp hq => simp only [map_add, LinearMap.add_apply, smul_add] at hp hq ⊢; rw [hp, hq]
  rw [← DirectSum.sum_support_decompose (grade R) x, map_sum, map_sum]
  simp only [LinearMap.comp_apply, Derivation.coeFn_coe]
  exact Finset.sum_congr rfl fun n _ ↦ hgrade n _ (DirectSum.decompose (grade R) x n).2

/-- Pointwise coderivation identity for `gradingDer R`. -/
theorem comul_gradingDer (x : Hopf R) :
    Coalgebra.comul (R := R) (gradingDer R x) =
      LinearMap.rTensor (Hopf R) (gradingDer R).toLinearMap (Coalgebra.comul (R := R) x) +
        LinearMap.lTensor (Hopf R) (gradingDer R).toLinearMap (Coalgebra.comul (R := R) x) :=
  by simpa using LinearMap.congr_fun (comul_comp_gradingDer R) x
end GradingDerivation

/-! ### 6. Non-Cocommutativity and Explicit Antipode Witnesses -/

section Witnesses
/-- Over every nontrivial commutative semiring `R` (including characteristic `2`), `Hopf R` is
not cocommutative: `corolla 2` separates `Δ` from `τ ∘ Δ`. -/
theorem not_isCocomm {R : Type*} [CommSemiring R] [Nontrivial R] :
    ¬ Coalgebra.IsCocomm R (Hopf R) := by
  intro hcocomm
  let d₂ : RootedTree →₀ ℕ := Finsupp.single RootedTree.bullet 2
  let d₁ : RootedTree →₀ ℕ := Finsupp.single RootedTree.bullet 1
  let ψ : Hopf R ⊗[R] Hopf R →ₗ[R] R := TensorProduct.lid R R ∘ₗ _root_.TensorProduct.map
    (MvPolynomial.lcoeff R d₂ ∘ₗ (equivMvPolynomial R).toLinearMap)
    (MvPolynomial.lcoeff R d₁ ∘ₗ (equivMvPolynomial R).toLinearMap)
  have hcomm := congrArg ψ (Coalgebra.comm_comul R (gen (RootedTree.corolla 2) : Hopf R))
  have hanti : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  have hX_ne_d₂ (t : RootedTree) :
      (MvPolynomial.X t : MvPolynomial RootedTree R).coeff d₂ = 0 := by
    rw [MvPolynomial.coeff_X]; split_ifs with heq
    · have hval := DFunLike.congr_fun heq t
      simp only [d₂, Finsupp.single_apply] at hval; split_ifs at hval <;> omega
    · rfl
  have h1_d₁ : (1 : MvPolynomial RootedTree R).coeff d₁ = 0 := by
    rw [MvPolynomial.coeff_one]; split_ifs with heq
    · simpa [d₁] using DFunLike.congr_fun heq RootedTree.bullet
    · rfl
  have h1_d₂ : (1 : MvPolynomial RootedTree R).coeff d₂ = 0 := by
    rw [MvPolynomial.coeff_one]; split_ifs with heq
    · simpa [d₂] using DFunLike.congr_fun heq RootedTree.bullet
    · rfl
  have hXsq_d₂ : (MvPolynomial.X RootedTree.bullet ^ 2 : MvPolynomial RootedTree R).coeff d₂ = 1 :=
    by rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]; simp [d₂]
  have hX_d₁ : (MvPolynomial.X RootedTree.bullet : MvPolynomial RootedTree R).coeff d₁ = 1 := by
    rw [MvPolynomial.coeff_X]; simp [d₁]
  have hrhs : ψ (Coalgebra.comul (R := R) (gen (RootedTree.corolla 2) : Hopf R)) = 1 := by
    rw [comul_corolla, hanti]; simp [ψ, h1_d₁, h1_d₂, hX_ne_d₂, hXsq_d₂, hX_d₁, -nsmul_eq_mul]
  have hlhs : ψ (TensorProduct.comm R (Hopf R) (Hopf R)
      (Coalgebra.comul (R := R) (gen (RootedTree.corolla 2) : Hopf R))) = 0 := by
    rw [comul_corolla, hanti]; simp [ψ, h1_d₁, h1_d₂, hX_ne_d₂, -nsmul_eq_mul]
  rw [hlhs, hrhs] at hcomm; exact zero_ne_one hcomm
variable {R : Type*} [CommRing R]
/-- Antipode on the single-vertex primitive generator `•`: `S(•) = -•`. -/
@[grind =] theorem antipode_gen_bullet :
    HopfAlgebra.antipode R (gen RootedTree.bullet : Hopf R) = -gen RootedTree.bullet := by
  rw [Bialgebra.hopfAlgebraOfConnectedGraded_antipode]
  exact Bialgebra.takeuchiAntipode_of_mem_one (R := R) (ℬ := grade R)
    (RootedTree.weight_bullet ▸ gen_mem_grade RootedTree.bullet)

/-- Antipode on the two-vertex ladder/corolla generator `C_1 = B_+(•)`: `S(C_1) = -C_1 + •^2`. -/
@[grind =] theorem antipode_gen_corolla_one :
    HopfAlgebra.antipode R (gen (RootedTree.corolla 1) : Hopf R) =
      -gen (RootedTree.corolla 1) + gen RootedTree.bullet ^ 2 := by
  have h := HopfAlgebra.mul_antipode_lTensor_comul_apply (R := R)
    (gen (RootedTree.corolla 1) : Hopf R)
  have hanti : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  rw [counit_gen, map_zero, comul_corolla, hanti] at h
  simp only [Finset.sum_insert, Finset.mem_singleton, Prod.mk.injEq, zero_ne_one, one_ne_zero,
    and_self, not_false_eq_true, Finset.sum_singleton, Nat.choose_zero_right, one_smul, pow_zero,
    Nat.choose_self, pow_one, RootedTree.corolla_zero, map_add, LinearMap.lTensor_tmul,
    HopfAlgebra.antipode_one, LinearMap.mul'_apply, mul_one, one_mul, antipode_gen_bullet] at h
  have heq : (gen (RootedTree.corolla 1) : Hopf R) +
      HopfAlgebra.antipode R (gen (RootedTree.corolla 1)) - gen RootedTree.bullet ^ 2 = 0 := by
    simpa [pow_two, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h
  rw [show HopfAlgebra.antipode R (gen (RootedTree.corolla 1) : Hopf R) =
    gen RootedTree.bullet ^ 2 - gen (RootedTree.corolla 1) by
      rw [eq_sub_iff_add_eq, add_comm]; exact eq_of_sub_eq_zero heq]; ring
end Witnesses
end PaperLib.ConnesKreimer
