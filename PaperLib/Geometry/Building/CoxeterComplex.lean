/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Coxeter.ParabolicLattice
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure

/-!
# The Coxeter Poset and the Abstract Simplicial Coxeter Complex

Let `cs : CoxeterSystem M W` be a Coxeter system on a group `W` with simple reflections indexed
by `B`. This module develops the parabolic coset poset `PaperLib.CoxeterSystem.CoxeterPoset cs`
(`Σ(W, S)`, ordered by reverse coset inclusion as a bounded-below meet-semilattice with
conditional joins and left `W`-action) and the abstract simplicial Coxeter complex
`PaperLib.CoxeterSystem.coxeterComplex cs` (`Δ(W, S)` on colored vertices
`PaperLib.CoxeterSystem.CoxeterVertex cs`, `B`-colorable for arbitrary `B` and order-isomorphic
on faces to `{σ : CoxeterPoset cs // σ ≠ ⊥}` with pure chamber facets for `[Fintype B]`). All
results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.CoxeterSystem.parabolicCosetSetoid`, `PaperLib.CoxeterSystem.CoxeterPoset`,
  `PaperLib.CoxeterSystem.mkSimplex`: the parabolic coset poset `Σ(W, S)` ordered by reverse
  coset inclusion.
* `PaperLib.CoxeterSystem.CoxeterPoset.cotype`, `PaperLib.CoxeterSystem.CoxeterPoset.simplexType`,
  `PaperLib.CoxeterSystem.CoxeterPoset.cosetCarrier`: cotype, type, and underlying left coset of
  a simplex.
* `PaperLib.CoxeterSystem.coxeterPosetEquivSigma`,
  `PaperLib.CoxeterSystem.coxeterPosetEquivMinimalRep`: equivalences of `CoxeterPoset cs` with
  `Σ J : Set B, W ⧸ cs.parabolic J` and with minimal coset representatives.
* `PaperLib.CoxeterSystem.chamberSimplex`, `PaperLib.CoxeterSystem.panelSimplex`,
  `PaperLib.CoxeterSystem.vertexSimplex`, `PaperLib.CoxeterSystem.smulOrderIso`: chambers,
  `i`-panels, `i`-vertices, and left `W`-translation order automorphisms.
* `PaperLib.CoxeterSystem.CoxeterVertex`, `PaperLib.CoxeterSystem.vertexColor`,
  `PaperLib.CoxeterSystem.mkVertex`, `PaperLib.CoxeterSystem.vertexCoset`,
  `PaperLib.CoxeterSystem.coxeterComplex`: colored vertices and the abstract simplicial Coxeter
  complex `Δ(W, S)`.
* `PaperLib.CoxeterSystem.faceToPoset`, `PaperLib.CoxeterSystem.simplexVertices`,
  `PaperLib.CoxeterSystem.coxeterComplexFaceOrderIso`, `PaperLib.CoxeterSystem.chamberFacet`:
  face-poset isomorphism and chamber facets for `[Fintype B]`.

## Main results

* `PaperLib.CoxeterSystem.cosetCarrier_injective`,
  `PaperLib.CoxeterSystem.mkSimplex_le_mkSimplex_iff`,
  `PaperLib.CoxeterSystem.mkSimplex_le_iff_minimalCosetRep`: coset-carrier injectivity and
  algebraic characterizations of the reverse-inclusion face order.
* `PaperLib.CoxeterSystem.mkSimplex_inf_mkSimplex`,
  `PaperLib.CoxeterSystem.bddAbove_pair_iff_inter_nonempty`,
  `PaperLib.CoxeterSystem.isLUB_mkSimplex_inter`: global meet formula and conditional joins.
* `PaperLib.CoxeterSystem.isMax_iff_cotype_eq_empty`,
  `PaperLib.CoxeterSystem.panelSimplex_le_chamberSimplex_iff`,
  `PaperLib.CoxeterSystem.exists_smul_eq_of_cotype_eq`,
  `PaperLib.CoxeterSystem.stabilizer_mkSimplex`: maximal-chamber characterization, panel-chamber
  incidence, fiber transitivity, and conjugate parabolic stabilizers.
* `PaperLib.CoxeterSystem.vertexColor_injOn_of_mem_coxeterComplex`,
  `PaperLib.CoxeterSystem.isPure_coxeterComplex`,
  `PaperLib.CoxeterSystem.isMax_face_coxeterComplex_iff`,
  `PaperLib.CoxeterSystem.chamberFacet_ridge_eq_iff`,
  `PaperLib.CoxeterSystem.chamberFacet_filter_ne_eq_iff`: `B`-colorability, purity, maximal
  chamber facets, codimension-one ridge adjacency, and the `S₃` 6-cycle realization
  `PaperLib.CoxeterSystem.coxeterComplex_permFinThree_sixCycle`.

## References

* P. Abramenko and K. S. Brown, *Buildings*, Graduate Texts in Mathematics 248, Springer,
  New York, 2008, doi:10.1007/978-0-387-78835-7.
* K. S. Brown, *Buildings*, Springer-Verlag, New York, 1989, doi:10.1007/978-1-4612-1019-1.
* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, Cambridge Studies in Advanced
  Mathematics 29, Cambridge University Press, 1990, doi:10.1017/cbo9780511623646.
* J. Tits, *Buildings of Spherical Type and Finite BN-Pairs*, Lecture Notes in Mathematics 386,
  Springer-Verlag, Berlin, 1974, doi:10.1007/bfb0057391.

## Tags

Coxeter system, Coxeter complex, parabolic subgroup, simplicial complex, buildings
-/

public section

namespace PaperLib.CoxeterSystem

/-! ### 1. The parabolic coset poset `Σ(W, S)` -/

section ParabolicCosetPoset

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Equivalence relation on `Set B × W` identifying `(J, x)` and `(K, y)` when `J = K` and
`x⁻¹ * y ∈ cs.parabolic J`. -/
def parabolicCosetSetoid : Setoid (Set B × W) where
  r p q := p.1 = q.1 ∧ p.2⁻¹ * q.2 ∈ cs.parabolic p.1
  iseqv :=
    { refl := fun ⟨J, x⟩ ↦ ⟨rfl, by simp⟩
      symm := fun {_ _} ⟨hJK, hxy⟩ ↦ ⟨hJK.symm, hJK ▸ by simpa using inv_mem hxy⟩
      trans := fun {_ _ _} ⟨h₁, hxy⟩ ⟨h₂, hyz⟩ ↦
        ⟨h₁.trans h₂, by rw [← h₁] at hyz; simpa [mul_assoc] using mul_mem hxy hyz⟩ }

/-- Relation characterization for `parabolicCosetSetoid cs`. -/
theorem parabolicCosetSetoid_rel_iff {p q : Set B × W} :
    parabolicCosetSetoid cs p q ↔ p.1 = q.1 ∧ p.2⁻¹ * q.2 ∈ cs.parabolic p.1 := Iff.rfl

/-- The parabolic coset poset `Σ(W, S)` of `cs`, quotient of `Set B × W` by
`parabolicCosetSetoid cs`. -/
@[expose] def CoxeterPoset : Type _ := Quotient (parabolicCosetSetoid cs)

/-- Constructs the simplex in `CoxeterPoset cs` corresponding to `x · cs.parabolic J`. -/
@[expose] def mkSimplex (J : Set B) (x : W) : CoxeterPoset cs :=
  Quotient.mk (parabolicCosetSetoid cs) (J, x)

/-- Induction principle on `CoxeterPoset cs` via `mkSimplex cs`. -/
@[elab_as_elim] theorem CoxeterPoset.ind {motive : CoxeterPoset cs → Prop}
    (mk : ∀ (J : Set B) (x : W), motive (mkSimplex cs J x)) (σ : CoxeterPoset cs) : motive σ :=
  Quotient.ind (fun ⟨J, x⟩ ↦ mk J x) σ

/-- Equality criterion for simplices in `CoxeterPoset cs`. -/
@[grind =] theorem mkSimplex_eq_iff {J K : Set B} {x y : W} :
    mkSimplex cs J x = mkSimplex cs K y ↔ J = K ∧ x⁻¹ * y ∈ cs.parabolic J := Quotient.eq

/-- The cotype `J : Set B` of a simplex `x · cs.parabolic J` in `CoxeterPoset cs`. -/
def CoxeterPoset.cotype {cs : CoxeterSystem M W} (σ : CoxeterPoset cs) : Set B :=
  Quotient.liftOn σ Prod.fst fun _ _ h ↦ h.1

/-- The type `Jᶜ : Set B` of a simplex `x · cs.parabolic J`, complementary to its cotype. -/
@[expose] def CoxeterPoset.simplexType {cs : CoxeterSystem M W} (σ : CoxeterPoset cs) : Set B :=
  σ.cotypeᶜ

/-- The underlying left coset `{w : W | x⁻¹ * w ∈ cs.parabolic J}` of `σ : CoxeterPoset cs`. -/
def CoxeterPoset.cosetCarrier {cs : CoxeterSystem M W} (σ : CoxeterPoset cs) : Set W :=
  Quotient.liftOn σ (fun p ↦ {w : W | p.2⁻¹ * w ∈ cs.parabolic p.1})
    fun ⟨_, _⟩ ⟨_, _⟩ ⟨hJK, hxy⟩ ↦ by
      subst hJK; ext w; simp only [Set.mem_ofPred_eq]
      exact ⟨fun hxw ↦ by simpa [mul_assoc] using mul_mem (inv_mem hxy) hxw,
        fun hyw ↦ by simpa [mul_assoc] using mul_mem hxy hyw⟩

/-- The cotype of `mkSimplex cs J x` is `J`. -/
@[simp, grind =]
theorem cotype_mkSimplex (J : Set B) (x : W) : (mkSimplex cs J x).cotype = J := (rfl)

/-- The simplex type of `mkSimplex cs J x` is `Jᶜ`. -/
@[simp, grind =]
theorem simplexType_mkSimplex (J : Set B) (x : W) : (mkSimplex cs J x).simplexType = Jᶜ := (rfl)

/-- The coset carrier of `mkSimplex cs J x` is `{w : W | x⁻¹ * w ∈ cs.parabolic J}`. -/
@[simp, grind =] theorem cosetCarrier_mkSimplex (J : Set B) (x : W) :
    (mkSimplex cs J x).cosetCarrier = {w : W | x⁻¹ * w ∈ cs.parabolic J} := (rfl)

/-- Membership in `(mkSimplex cs J x).cosetCarrier` holds iff `x⁻¹ * w ∈ cs.parabolic J`. -/
@[grind =] theorem mem_cosetCarrier_mkSimplex {J : Set B} {x w : W} :
    w ∈ (mkSimplex cs J x).cosetCarrier ↔ x⁻¹ * w ∈ cs.parabolic J := Iff.rfl

/-- Every representative `x` belongs to the coset carrier of `mkSimplex cs J x`. -/
theorem self_mem_cosetCarrier_mkSimplex (J : Set B) (x : W) :
    x ∈ (mkSimplex cs J x).cosetCarrier := by simp

/-- Every simplex in `CoxeterPoset cs` has a nonempty underlying coset carrier. -/
theorem CoxeterPoset.nonempty_cosetCarrier {cs : CoxeterSystem M W} (σ : CoxeterPoset cs) :
    σ.cosetCarrier.Nonempty := by
  induction σ using CoxeterPoset.ind with
  | mk J x => exact ⟨x, self_mem_cosetCarrier_mkSimplex cs J x⟩

/-- Any element `w ∈ σ.cosetCarrier` represents `σ` as `mkSimplex cs σ.cotype w`. -/
theorem mkSimplex_eq_of_mem_cosetCarrier {σ : CoxeterPoset cs} {w : W}
    (hw : w ∈ σ.cosetCarrier) : mkSimplex cs σ.cotype w = σ := by
  induction σ using CoxeterPoset.ind with
  | mk J x =>
    refine (mkSimplex_eq_iff cs).mpr ⟨rfl, ?_⟩
    simpa using inv_mem ((mem_cosetCarrier_mkSimplex cs).mp hw)

/-- Explicit equivalence between `CoxeterPoset cs` and `Σ J : Set B, W ⧸ cs.parabolic J`. -/
def coxeterPosetEquivSigma : CoxeterPoset cs ≃ (Σ J : Set B, W ⧸ cs.parabolic J) where
  toFun := Quotient.lift (fun p ↦ ⟨p.1, QuotientGroup.mk p.2⟩) fun ⟨_, _⟩ ⟨_, _⟩ ⟨hJK, hxy⟩ ↦ by
    subst hJK; exact Sigma.ext rfl (heq_of_eq (QuotientGroup.eq.mpr hxy))
  invFun q := Quotient.liftOn' q.2 (fun x ↦ mkSimplex cs q.1 x) fun _ _ hxy ↦
    (mkSimplex_eq_iff cs).mpr ⟨rfl, QuotientGroup.leftRel_apply.mp hxy⟩
  left_inv σ := by induction σ using CoxeterPoset.ind with | mk J x => rfl
  right_inv := fun ⟨_, q⟩ ↦ Quotient.inductionOn' q fun _ ↦ rfl

/-- Evaluation of `coxeterPosetEquivSigma cs` on `mkSimplex cs J x`. -/
@[simp, grind =] theorem coxeterPosetEquivSigma_apply_mkSimplex (J : Set B) (x : W) :
    coxeterPosetEquivSigma cs (mkSimplex cs J x) = ⟨J, QuotientGroup.mk x⟩ := (rfl)

/-- The first component of `coxeterPosetEquivSigma cs σ` is `σ.cotype`. -/
@[simp, grind =] theorem fst_coxeterPosetEquivSigma (σ : CoxeterPoset cs) :
    (coxeterPosetEquivSigma cs σ).1 = σ.cotype := by
  induction σ using CoxeterPoset.ind with | mk J x => rfl

/-- Inverse evaluation of `coxeterPosetEquivSigma cs` on `⟨J, QuotientGroup.mk x⟩`. -/
@[simp, grind =] theorem coxeterPosetEquivSigma_symm_apply_mk (J : Set B) (x : W) :
    (coxeterPosetEquivSigma cs).symm ⟨J, QuotientGroup.mk x⟩ = mkSimplex cs J x := (rfl)

/-- Explicit equivalence between `CoxeterPoset cs` and minimal coset representatives
`{p : Set B × W // cs.IsMinimalCosetRep p.1 p.2}`. -/
noncomputable def coxeterPosetEquivMinimalRep :
    CoxeterPoset cs ≃ {p : Set B × W // cs.IsMinimalCosetRep p.1 p.2} where
  toFun := Quotient.lift
    (fun p ↦ ⟨(p.1, cs.minimalCosetRep p.1 p.2), cs.isMinimalCosetRep_minimalCosetRep p.1 p.2⟩)
    fun ⟨_, _⟩ ⟨_, _⟩ ⟨hJK, hxy⟩ ↦ by
      subst hJK
      exact Subtype.ext (Prod.ext rfl (cs.minimalCosetRep_eq_minimalCosetRep_iff.mpr hxy))
  invFun p := mkSimplex cs p.1.1 p.1.2
  left_inv σ := by
    induction σ using CoxeterPoset.ind with
    | mk J x =>
      change mkSimplex cs J (cs.minimalCosetRep J x) = mkSimplex cs J x
      exact (mkSimplex_eq_iff cs).mpr
        ⟨rfl, by simpa using inv_mem (cs.inv_mul_minimalCosetRep_mem J x)⟩
  right_inv := fun ⟨⟨_, _⟩, hu⟩ ↦ Subtype.ext (Prod.ext rfl (hu.minimalCosetRep_eq cs))

/-- Evaluation of `coxeterPosetEquivMinimalRep cs` on `mkSimplex cs J x`. -/
@[simp, grind =] theorem coxeterPosetEquivMinimalRep_apply_mkSimplex (J : Set B) (x : W) :
    (coxeterPosetEquivMinimalRep cs (mkSimplex cs J x) : Set B × W) =
      (J, cs.minimalCosetRep J x) := (rfl)

/-- Inverse evaluation of `coxeterPosetEquivMinimalRep cs` yields `mkSimplex cs p.1.1 p.1.2`. -/
@[simp, grind =] theorem coxeterPosetEquivMinimalRep_symm_apply
    (p : {p : Set B × W // cs.IsMinimalCosetRep p.1 p.2}) :
    (coxeterPosetEquivMinimalRep cs).symm p = mkSimplex cs p.1.1 p.1.2 := (rfl)

/-- The chamber simplex `w · cs.parabolic ∅ = {w}` of cotype `∅` attached to `w : W`. -/
@[expose] def chamberSimplex (w : W) : CoxeterPoset cs := mkSimplex cs ∅ w

/-- The `i`-panel simplex `w · cs.parabolic {i} = {w, w * cs.simple i}` of cotype `{i}`. -/
@[expose] def panelSimplex (i : B) (w : W) : CoxeterPoset cs := mkSimplex cs {i} w

/-- The `i`-colored vertex simplex `w · cs.parabolic {i}ᶜ` of cotype `{i}ᶜ` and type `{i}`. -/
@[expose] def vertexSimplex (i : B) (w : W) : CoxeterPoset cs := mkSimplex cs {i}ᶜ w

/-- Every chamber simplex has empty cotype `∅`. -/
@[simp, grind =] theorem cotype_chamberSimplex (w : W) : (chamberSimplex cs w).cotype = ∅ := (rfl)

/-- Every chamber simplex has full type `Set.univ`. -/
@[simp, grind =]
theorem simplexType_chamberSimplex (w : W) : (chamberSimplex cs w).simplexType = Set.univ := by
  rw [CoxeterPoset.simplexType, cotype_chamberSimplex, Set.compl_empty]

/-- The coset carrier of `chamberSimplex cs w` is the singleton `{w}`. -/
@[simp, grind =]
theorem cosetCarrier_chamberSimplex (w : W) : (chamberSimplex cs w).cosetCarrier = {w} := by
  ext u; simp [chamberSimplex, inv_mul_eq_one, eq_comm]

/-- The cotype of `panelSimplex cs i w` is `{i}`. -/
@[simp, grind =]
theorem cotype_panelSimplex (i : B) (w : W) : (panelSimplex cs i w).cotype = {i} := (rfl)

/-- The simplex type of `panelSimplex cs i w` is `{i}ᶜ`. -/
@[simp, grind =] theorem simplexType_panelSimplex (i : B) (w : W) :
    (panelSimplex cs i w).simplexType = {i}ᶜ := (rfl)

/-- The cotype of `vertexSimplex cs i w` is `{i}ᶜ`. -/
@[simp, grind =]
theorem cotype_vertexSimplex (i : B) (w : W) : (vertexSimplex cs i w).cotype = {i}ᶜ := (rfl)

/-- The simplex type of `vertexSimplex cs i w` is `{i}`. -/
@[simp, grind =] theorem simplexType_vertexSimplex (i : B) (w : W) :
    (vertexSimplex cs i w).simplexType = {i} := by
  rw [CoxeterPoset.simplexType, cotype_vertexSimplex, compl_compl]

end ParabolicCosetPoset

/-! ### 2. Reverse-inclusion order, meet-semilattice, conditional joins, and `W`-action -/

section PosetLatticeAndAction

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- `CoxeterPoset.cosetCarrier` is injective: `x · cs.parabolic J` uniquely determines both
`cs.parabolic J` and `J`. -/
theorem cosetCarrier_injective :
    Function.Injective (CoxeterPoset.cosetCarrier (cs := cs)) := by
  intro σ τ hEq
  induction σ using CoxeterPoset.ind with
  | mk J x => induction τ using CoxeterPoset.ind with | mk K y =>
    have hxK : y⁻¹ * x ∈ cs.parabolic K :=
      (mem_cosetCarrier_mkSimplex cs).mp (hEq ▸ self_mem_cosetCarrier_mkSimplex cs J x)
    have hsub : cs.parabolic J = cs.parabolic K := by
      ext g; refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
      · have hxg : x * g ∈ (mkSimplex cs J x).cosetCarrier := by simp [hg]
        rw [hEq] at hxg
        simpa [mul_assoc] using mul_mem (inv_mem hxK) ((mem_cosetCarrier_mkSimplex cs).mp hxg)
      · have hxg : x * g ∈ (mkSimplex cs K y).cosetCarrier := by
          simp only [mem_cosetCarrier_mkSimplex]; simpa [mul_assoc] using mul_mem hxK hg
        rw [← hEq] at hxg; simpa using (mem_cosetCarrier_mkSimplex cs).mp hxg
    obtain rfl : J = K := cs.parabolic_inj.mp hsub
    exact (mkSimplex_eq_iff cs).mpr ⟨rfl, by simpa using inv_mem hxK⟩

/-- Two simplices in `CoxeterPoset cs` coincide iff their coset carriers coincide. -/
@[simp, grind =]
theorem CoxeterPoset.cosetCarrier_inj {cs : CoxeterSystem M W} {σ τ : CoxeterPoset cs} :
    σ.cosetCarrier = τ.cosetCarrier ↔ σ = τ := (cosetCarrier_injective cs).eq_iff

/-- Reverse-inclusion partial order on `CoxeterPoset cs`:
`σ ≤ τ ↔ τ.cosetCarrier ⊆ σ.cosetCarrier`. -/
instance CoxeterPoset.instPartialOrder {cs : CoxeterSystem M W} :
    PartialOrder (CoxeterPoset cs) :=
  PartialOrder.lift (fun σ ↦ OrderDual.toDual σ.cosetCarrier) (cosetCarrier_injective cs)

/-- Order characterization in `CoxeterPoset cs`: `σ ≤ τ` iff `τ.cosetCarrier ⊆ σ.cosetCarrier`. -/
theorem CoxeterPoset.le_iff_cosetCarrier_subset {cs : CoxeterSystem M W}
    {σ τ : CoxeterPoset cs} : σ ≤ τ ↔ τ.cosetCarrier ⊆ σ.cosetCarrier := Iff.rfl

/-- Strict order characterization in `CoxeterPoset cs`: `σ < τ` iff
`τ.cosetCarrier ⊂ σ.cosetCarrier`. -/
theorem CoxeterPoset.lt_iff_cosetCarrier_ssubset {cs : CoxeterSystem M W}
    {σ τ : CoxeterPoset cs} : σ < τ ↔ τ.cosetCarrier ⊂ σ.cosetCarrier := Iff.rfl

/-- Face order in `CoxeterPoset cs`: `x W_J ≤ y W_K` iff `K ⊆ J` and `x⁻¹ * y ∈ cs.parabolic J`. -/
@[grind =] theorem mkSimplex_le_mkSimplex_iff {J K : Set B} {x y : W} :
    mkSimplex cs J x ≤ mkSimplex cs K y ↔ K ⊆ J ∧ x⁻¹ * y ∈ cs.parabolic J := by
  rw [CoxeterPoset.le_iff_cosetCarrier_subset]
  refine ⟨fun hsub ↦ ?_, fun ⟨hKJ, hxy⟩ w hw ↦ ?_⟩
  · have hyJ : x⁻¹ * y ∈ cs.parabolic J :=
      (mem_cosetCarrier_mkSimplex cs).mp (hsub (self_mem_cosetCarrier_mkSimplex cs K y))
    refine ⟨cs.parabolic_le_parabolic_iff.mp fun g hg ↦ ?_, hyJ⟩
    have hyg : y * g ∈ (mkSimplex cs K y).cosetCarrier := by simp [hg]
    simpa [mul_assoc] using mul_mem (inv_mem hyJ) ((mem_cosetCarrier_mkSimplex cs).mp (hsub hyg))
  · have hyw := cs.parabolic_mono hKJ ((mem_cosetCarrier_mkSimplex cs).mp hw)
    exact (mem_cosetCarrier_mkSimplex cs).mpr (by simpa [mul_assoc] using mul_mem hxy hyw)

/-- Minimal-coset-representative criterion for face order in `CoxeterPoset cs`:
`(J, x W_J) ≤ (K, y W_K)` iff `K ⊆ J` and `cs.minimalCosetRep J x` equals the `J`-minimal coset
representative of `cs.minimalCosetRep K y`. -/
theorem mkSimplex_le_iff_minimalCosetRep {J K : Set B} {x y : W} :
    mkSimplex cs J x ≤ mkSimplex cs K y ↔
      K ⊆ J ∧ cs.minimalCosetRep J x = cs.minimalCosetRep J (cs.minimalCosetRep K y) := by
  have hx : mkSimplex cs J x = mkSimplex cs J (cs.minimalCosetRep J x) :=
    (mkSimplex_eq_iff cs).mpr ⟨rfl, cs.inv_mul_minimalCosetRep_mem J x⟩
  have hy : mkSimplex cs K y = mkSimplex cs K (cs.minimalCosetRep K y) :=
    (mkSimplex_eq_iff cs).mpr ⟨rfl, cs.inv_mul_minimalCosetRep_mem K y⟩
  conv_lhs => rw [hx, hy]
  rw [mkSimplex_le_mkSimplex_iff cs, ← cs.minimalCosetRep_eq_minimalCosetRep_iff,
    cs.minimalCosetRep_minimalCosetRep]

/-- For `u ∈ W^J`, `(J, u W_J) ≤ (K, v W_K)` iff `K ⊆ J` and `u = cs.minimalCosetRep J v`. -/
theorem mkSimplex_le_iff_eq_minimalCosetRep {J K : Set B} {u v : W}
    (hu : cs.IsMinimalCosetRep J u) :
    mkSimplex cs J u ≤ mkSimplex cs K v ↔ K ⊆ J ∧ u = cs.minimalCosetRep J v := by
  rw [mkSimplex_le_mkSimplex_iff cs, ← cs.minimalCosetRep_eq_minimalCosetRep_iff,
    hu.minimalCosetRep_eq cs]

/-- Cotype is antitone with respect to the face order on `CoxeterPoset cs`. -/
@[gcongr] theorem cotype_anti {σ τ : CoxeterPoset cs} (h : σ ≤ τ) : τ.cotype ⊆ σ.cotype :=
  CoxeterPoset.ind cs (fun _ _ ↦ CoxeterPoset.ind cs
    (fun _ _ h ↦ ((mkSimplex_le_mkSimplex_iff cs).mp h).1) τ) σ h

/-- Simplex type is monotone with respect to the face order on `CoxeterPoset cs`. -/
@[gcongr] theorem simplexType_mono {σ τ : CoxeterPoset cs} (h : σ ≤ τ) :
    σ.simplexType ⊆ τ.simplexType := Set.compl_subset_compl.mpr (cotype_anti cs h)

/-- Bottom element `⊥ = 1 · cs.parabolic Set.univ = W` of `CoxeterPoset cs`. -/
instance CoxeterPoset.instOrderBot {cs : CoxeterSystem M W} :
    OrderBot (CoxeterPoset cs) where
  bot := mkSimplex cs Set.univ 1
  bot_le σ := by
    induction σ using CoxeterPoset.ind with
    | mk J x => exact (mkSimplex_le_mkSimplex_iff cs).mpr ⟨Set.subset_univ J, by simp⟩

/-- Definitional unfolding of `⊥ : CoxeterPoset cs` as `mkSimplex cs Set.univ 1`. -/
theorem bot_eq_mkSimplex_univ : (⊥ : CoxeterPoset cs) = mkSimplex cs Set.univ 1 := (rfl)

/-- The cotype of `⊥ : CoxeterPoset cs` is `Set.univ`. -/
@[simp, grind =] theorem bot_cotype : (⊥ : CoxeterPoset cs).cotype = Set.univ := (rfl)

/-- The simplex type of `⊥ : CoxeterPoset cs` is `∅`. -/
@[simp, grind =] theorem bot_simplexType : (⊥ : CoxeterPoset cs).simplexType = ∅ := by
  rw [CoxeterPoset.simplexType, bot_cotype, Set.compl_univ]

/-- The coset carrier of `⊥ : CoxeterPoset cs` is `Set.univ`. -/
@[simp, grind =] theorem cosetCarrier_bot : (⊥ : CoxeterPoset cs).cosetCarrier = Set.univ := by
  ext w; simp [bot_eq_mkSimplex_univ]

/-- A simplex in `CoxeterPoset cs` has cotype `Set.univ` iff it equals `⊥`. -/
@[simp, grind =]
theorem cotype_eq_univ_iff {σ : CoxeterPoset cs} : σ.cotype = Set.univ ↔ σ = ⊥ := by
  induction σ using CoxeterPoset.ind with
  | mk J x =>
    rw [cotype_mkSimplex, bot_eq_mkSimplex_univ, mkSimplex_eq_iff]
    exact ⟨fun hJ ↦ ⟨hJ, by simp [hJ]⟩, fun h ↦ h.1⟩

/-- `mkSimplex cs J x = ⊥` holds iff `J = Set.univ`. -/
@[simp, grind =]
theorem mkSimplex_eq_bot_iff {J : Set B} {x : W} : mkSimplex cs J x = ⊥ ↔ J = Set.univ := by
  rw [← cotype_eq_univ_iff cs, cotype_mkSimplex]

private lemma le_mkSimplex_and_le_mkSimplex_iff {L J K : Set B} {z x y : W} :
    (mkSimplex cs L z ≤ mkSimplex cs J x ∧ mkSimplex cs L z ≤ mkSimplex cs K y) ↔
      mkSimplex cs L z ≤ mkSimplex cs (J ∪ K ∪ cs.support (x⁻¹ * y)) x := by
  simp only [mkSimplex_le_mkSimplex_iff]
  refine ⟨fun ⟨⟨hJL, hzx⟩, ⟨hKL, hzy⟩⟩ ↦ ⟨?_, hzx⟩, fun ⟨hsub, hzx⟩ ↦ ?_⟩
  · refine Set.union_subset (Set.union_subset hJL hKL) ?_
    rw [← cs.mem_parabolic_iff_support_subset]
    simpa [mul_assoc] using mul_mem (inv_mem hzx) hzy
  · have hJL : J ⊆ L := (Set.subset_union_left.trans Set.subset_union_left).trans hsub
    have hKL : K ⊆ L := (Set.subset_union_right.trans Set.subset_union_left).trans hsub
    have hxy := cs.mem_parabolic_iff_support_subset.mpr (Set.subset_union_right.trans hsub)
    exact ⟨⟨hJL, hzx⟩, ⟨hKL, by simpa [mul_assoc] using mul_mem hzx hxy⟩⟩

private lemma mkSimplex_inf_le_left (J : Set B) (x : W) (K : Set B) (y : W) :
    mkSimplex cs (J ∪ K ∪ cs.support (x⁻¹ * y)) x ≤ mkSimplex cs J x :=
  ((le_mkSimplex_and_le_mkSimplex_iff cs).mpr le_rfl).1

private lemma mkSimplex_inf_le_right (J : Set B) (x : W) (K : Set B) (y : W) :
    mkSimplex cs (J ∪ K ∪ cs.support (x⁻¹ * y)) x ≤ mkSimplex cs K y :=
  ((le_mkSimplex_and_le_mkSimplex_iff cs).mpr le_rfl).2

private lemma le_mkSimplex_inf {σ : CoxeterPoset cs} {J K : Set B} {x y : W}
    (h₁ : σ ≤ mkSimplex cs J x) (h₂ : σ ≤ mkSimplex cs K y) :
    σ ≤ mkSimplex cs (J ∪ K ∪ cs.support (x⁻¹ * y)) x := by
  induction σ using CoxeterPoset.ind with
  | mk L z => exact (le_mkSimplex_and_le_mkSimplex_iff cs).mp ⟨h₁, h₂⟩

/-- Global meet-semilattice structure on `CoxeterPoset cs`, sending `(x W_J, y W_K)` to
`x W_{J ∪ K ∪ cs.support (x⁻¹ * y)}` without any finiteness hypothesis on `B` or `W`. -/
instance CoxeterPoset.instSemilatticeInf {cs : CoxeterSystem M W} :
    SemilatticeInf (CoxeterPoset cs) where
  inf := Quotient.lift₂
    (fun (p q : Set B × W) ↦ mkSimplex cs (p.1 ∪ q.1 ∪ cs.support (p.2⁻¹ * q.2)) p.2)
    fun ⟨J₁, x₁⟩ ⟨K₁, y₁⟩ ⟨J₂, x₂⟩ ⟨K₂, y₂⟩ h₁ h₂ ↦ by
      have heq₁ : mkSimplex cs J₁ x₁ = mkSimplex cs J₂ x₂ := Quotient.sound h₁
      have heq₂ : mkSimplex cs K₁ y₁ = mkSimplex cs K₂ y₂ := Quotient.sound h₂
      exact le_antisymm
        (le_mkSimplex_inf cs (heq₁ ▸ mkSimplex_inf_le_left cs J₁ x₁ K₁ y₁)
          (heq₂ ▸ mkSimplex_inf_le_right cs J₁ x₁ K₁ y₁))
        (le_mkSimplex_inf cs (heq₁.symm ▸ mkSimplex_inf_le_left cs J₂ x₂ K₂ y₂)
          (heq₂.symm ▸ mkSimplex_inf_le_right cs J₂ x₂ K₂ y₂))
  inf_le_left σ τ := by exact CoxeterPoset.ind cs (fun J x ↦ CoxeterPoset.ind cs
    (fun K y ↦ mkSimplex_inf_le_left cs J x K y) τ) σ
  inf_le_right σ τ := by exact CoxeterPoset.ind cs (fun J x ↦ CoxeterPoset.ind cs
    (fun K y ↦ mkSimplex_inf_le_right cs J x K y) τ) σ
  le_inf _ σ τ := by exact CoxeterPoset.ind cs (fun _ _ ↦ CoxeterPoset.ind cs
    (fun _ _ h₁ h₂ ↦ le_mkSimplex_inf cs h₁ h₂) τ) σ

/-- Explicit formula for binary meets in `CoxeterPoset cs`, valid for arbitrary `B` and `W`. -/
@[simp, grind =] theorem mkSimplex_inf_mkSimplex (J K : Set B) (x y : W) :
    mkSimplex cs J x ⊓ mkSimplex cs K y =
      mkSimplex cs (J ∪ K ∪ cs.support (x⁻¹ * y)) x := (rfl)

/-- Two simplices in `CoxeterPoset cs` admit a common upper bound iff their coset carriers
intersect. -/
theorem bddAbove_pair_iff_inter_nonempty {σ τ : CoxeterPoset cs} :
    BddAbove ({σ, τ} : Set (CoxeterPoset cs)) ↔ (σ.cosetCarrier ∩ τ.cosetCarrier).Nonempty := by
  refine ⟨fun ⟨υ, hυ⟩ ↦ ?_, fun ⟨z, hzσ, hzτ⟩ ↦ ?_⟩
  · obtain ⟨w, hw⟩ := υ.nonempty_cosetCarrier
    exact ⟨w, CoxeterPoset.le_iff_cosetCarrier_subset.mp (hυ (Set.mem_insert σ {τ})) hw,
      CoxeterPoset.le_iff_cosetCarrier_subset.mp
        (hυ (Set.mem_insert_of_mem σ (Set.mem_singleton τ))) hw⟩
  · refine ⟨mkSimplex cs (σ.cotype ∩ τ.cotype) z, ?_⟩
    rintro ρ (rfl | rfl)
    · rw [← mkSimplex_eq_of_mem_cosetCarrier cs hzσ, mkSimplex_le_mkSimplex_iff]
      exact ⟨Set.inter_subset_left, by simp⟩
    · rw [← mkSimplex_eq_of_mem_cosetCarrier cs hzτ, mkSimplex_le_mkSimplex_iff]
      exact ⟨Set.inter_subset_right, by simp⟩

/-- Conditional join formula: whenever `z` lies in `x W_J ∩ y W_K`, `z W_{J ∩ K}` is the least
upper bound of `{x W_J, y W_K}` in `CoxeterPoset cs`. -/
theorem isLUB_mkSimplex_inter {J K : Set B} {x y z : W}
    (hz : z ∈ (mkSimplex cs J x).cosetCarrier ∩ (mkSimplex cs K y).cosetCarrier) :
    IsLUB ({mkSimplex cs J x, mkSimplex cs K y} : Set (CoxeterPoset cs))
      (mkSimplex cs (J ∩ K) z) := by
  have hx : mkSimplex cs J z = mkSimplex cs J x := mkSimplex_eq_of_mem_cosetCarrier cs hz.1
  have hy : mkSimplex cs K z = mkSimplex cs K y := mkSimplex_eq_of_mem_cosetCarrier cs hz.2
  refine ⟨?_, fun υ hυ ↦ ?_⟩
  · rintro ρ (rfl | rfl)
    · rw [← hx, mkSimplex_le_mkSimplex_iff]; exact ⟨Set.inter_subset_left, by simp⟩
    · rw [← hy, mkSimplex_le_mkSimplex_iff]; exact ⟨Set.inter_subset_right, by simp⟩
  · induction υ using CoxeterPoset.ind with
    | mk L w =>
      obtain ⟨hLJ, hzwJ⟩ := (mkSimplex_le_mkSimplex_iff cs).mp (hx.symm ▸ hυ (Set.mem_insert _ _))
      obtain ⟨hLK, hzwK⟩ := (mkSimplex_le_mkSimplex_iff cs).mp
        (hy.symm ▸ hυ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      refine (mkSimplex_le_mkSimplex_iff cs).mpr ⟨Set.subset_inter hLJ hLK, ?_⟩
      rw [cs.parabolic_inf]; exact ⟨hzwJ, hzwK⟩

/-- When `z` belongs to `x W_J ∩ y W_K`, `z W_{J ∩ K}` has exact coset carrier `x W_J ∩ y W_K`. -/
theorem cosetCarrier_mkSimplex_inter {J K : Set B} {x y z : W}
    (hz : z ∈ (mkSimplex cs J x).cosetCarrier ∩ (mkSimplex cs K y).cosetCarrier) :
    (mkSimplex cs (J ∩ K) z).cosetCarrier =
      (mkSimplex cs J x).cosetCarrier ∩ (mkSimplex cs K y).cosetCarrier := by
  rw [← mkSimplex_eq_of_mem_cosetCarrier cs hz.1, ← mkSimplex_eq_of_mem_cosetCarrier cs hz.2]
  ext w; simp [cs.parabolic_inf]

/-- Maximal elements of `CoxeterPoset cs` are precisely the chambers (simplices of empty
cotype). -/
theorem isMax_iff_cotype_eq_empty {σ : CoxeterPoset cs} :
    IsMax σ ↔ σ.cotype = ∅ := by
  induction σ using CoxeterPoset.ind with
  | mk J x =>
    rw [cotype_mkSimplex, isMax_iff_forall_not_lt]
    refine ⟨fun hmax ↦ Set.eq_empty_iff_forall_notMem.mpr fun i hi ↦ ?_, fun hJ τ hlt ↦ ?_⟩
    · refine hmax (chamberSimplex cs x)
        (lt_of_le_of_ne ((mkSimplex_le_mkSimplex_iff cs).mpr ⟨Set.empty_subset J, by simp⟩)
          fun heq ↦ Set.notMem_empty i (((mkSimplex_eq_iff cs).mp heq).1 ▸ hi))
    · subst hJ; induction τ using CoxeterPoset.ind with | mk K y =>
      obtain ⟨hK, hxy⟩ := (mkSimplex_le_mkSimplex_iff cs).mp hlt.le
      obtain rfl : K = ∅ := Set.subset_empty_iff.mp hK
      exact hlt.ne ((mkSimplex_eq_iff cs).mpr ⟨rfl, hxy⟩)

/-- Every chamber simplex is maximal in `CoxeterPoset cs`. -/
theorem isMax_chamberSimplex (w : W) : IsMax (chamberSimplex cs w) :=
  (isMax_iff_cotype_eq_empty cs).mpr (cotype_chamberSimplex cs w)

/-- Every simplex of `CoxeterPoset cs` is bounded above by a chamber simplex. -/
theorem exists_le_chamberSimplex (σ : CoxeterPoset cs) :
    ∃ w : W, σ ≤ chamberSimplex cs w := by
  induction σ using CoxeterPoset.ind with
  | mk J x => exact ⟨x, (mkSimplex_le_mkSimplex_iff cs).mpr ⟨Set.empty_subset J, by simp⟩⟩

/-- A simplex `σ` lies below `chamberSimplex cs w` iff `w ∈ σ.cosetCarrier`. -/
@[simp, grind =] theorem le_chamberSimplex_iff {σ : CoxeterPoset cs} {w : W} :
    σ ≤ chamberSimplex cs w ↔ w ∈ σ.cosetCarrier := by
  induction σ using CoxeterPoset.ind with
  | mk J x => simp [chamberSimplex, mkSimplex_le_mkSimplex_iff]

/-- `chamberSimplex cs` embeds `W` injectively into `CoxeterPoset cs`. -/
theorem chamberSimplex_injective : Function.Injective (chamberSimplex cs) := by
  intro u v h
  have hmem : u⁻¹ * v ∈ cs.parabolic ∅ := ((mkSimplex_eq_iff cs).mp h).2
  rwa [cs.parabolic_empty, Subgroup.mem_bot, inv_mul_eq_one] at hmem

/-- Two chamber simplices coincide iff their group elements coincide. -/
@[simp, grind =]
theorem chamberSimplex_inj {u v : W} : chamberSimplex cs u = chamberSimplex cs v ↔ u = v :=
  (chamberSimplex_injective cs).eq_iff

private lemma wordProd_mem_one_or_simple (i : B) :
    ∀ {ω : List B}, (∀ j ∈ ω, j ∈ ({i} : Set B)) →
      cs.wordProd ω = 1 ∨ cs.wordProd ω = cs.simple i
  | [], _ => Or.inl cs.wordProd_nil
  | a :: ω, hω => by
    have ha : a = i := hω a List.mem_cons_self
    subst ha; rw [cs.wordProd_cons]
    rcases wordProd_mem_one_or_simple a (fun j hj ↦ hω j (List.mem_cons_of_mem a hj)) with h | h
    · exact Or.inr (by rw [h, mul_one])
    · exact Or.inl (by rw [h, cs.simple_mul_simple_self])

/-- Membership in `cs.parabolic {i}` holds iff the element is `1` or `cs.simple i`. -/
theorem mem_parabolic_singleton_iff {i : B} {w : W} :
    w ∈ cs.parabolic {i} ↔ w = 1 ∨ w = cs.simple i := by
  refine ⟨fun hw ↦ ?_, fun h ↦ h.elim (· ▸ one_mem _) (· ▸ cs.simple_mem_parabolic rfl)⟩
  obtain ⟨ω, hω, rfl⟩ := cs.exists_wordProd_eq_of_mem_parabolic hw
  exact wordProd_mem_one_or_simple cs i hω

/-- Panel–chamber incidence: `panelSimplex cs i u ≤ chamberSimplex cs v` iff `u⁻¹ * v = 1` or
`u⁻¹ * v = cs.simple i`. -/
@[grind =] theorem panelSimplex_le_chamberSimplex_iff {i : B} {u v : W} :
    panelSimplex cs i u ≤ chamberSimplex cs v ↔ u⁻¹ * v = 1 ∨ u⁻¹ * v = cs.simple i := by
  rw [panelSimplex, chamberSimplex, mkSimplex_le_mkSimplex_iff,
    and_iff_right (Set.empty_subset {i}), mem_parabolic_singleton_iff]

/-- Left action of `W` on `CoxeterPoset cs` by left translation of parabolic cosets. -/
instance CoxeterPoset.instMulAction {cs : CoxeterSystem M W} :
    MulAction W (CoxeterPoset cs) where
  smul g := Quotient.map' (fun p : Set B × W ↦ (p.1, g * p.2))
    (by rintro ⟨_, _⟩ ⟨_, _⟩ ⟨hJK, hxy⟩; subst hJK; exact ⟨rfl, by simpa [mul_assoc] using hxy⟩)
  one_smul σ := CoxeterPoset.ind cs (fun J x ↦ congrArg (mkSimplex cs J) (one_mul x)) σ
  mul_smul g h σ := CoxeterPoset.ind cs (fun J x ↦ congrArg (mkSimplex cs J) (mul_assoc g h x)) σ

/-- Left action of `g : W` on `mkSimplex cs J x` yields `mkSimplex cs J (g * x)`. -/
@[simp, grind =] theorem smul_mkSimplex (g : W) (J : Set B) (x : W) :
    g • mkSimplex cs J x = mkSimplex cs J (g * x) := (rfl)

/-- Left `W`-translation preserves the cotype of every simplex. -/
@[simp, grind =] theorem cotype_smul (g : W) (σ : CoxeterPoset cs) :
    (g • σ).cotype = σ.cotype := by
  induction σ using CoxeterPoset.ind with | mk J x => rfl

/-- Left `W`-translation preserves the simplex type of every simplex. -/
@[simp, grind =] theorem simplexType_smul (g : W) (σ : CoxeterPoset cs) :
    (g • σ).simplexType = σ.simplexType := by simp [CoxeterPoset.simplexType]

/-- Left action of `g : W` on `chamberSimplex cs w` yields `chamberSimplex cs (g * w)`. -/
@[simp, grind =] theorem smul_chamberSimplex (g w : W) :
    g • chamberSimplex cs w = chamberSimplex cs (g * w) := (rfl)

/-- Left action of `g : W` on `panelSimplex cs i w` yields `panelSimplex cs i (g * w)`. -/
@[simp, grind =] theorem smul_panelSimplex (g : W) (i : B) (w : W) :
    g • panelSimplex cs i w = panelSimplex cs i (g * w) := (rfl)

/-- Left action of `g : W` on `vertexSimplex cs i w` yields `vertexSimplex cs i (g * w)`. -/
@[simp, grind =] theorem smul_vertexSimplex (g : W) (i : B) (w : W) :
    g • vertexSimplex cs i w = vertexSimplex cs i (g * w) := (rfl)

/-- Left multiplication by `g : W` induces an order automorphism of `CoxeterPoset cs`. -/
def smulOrderIso (g : W) : CoxeterPoset cs ≃o CoxeterPoset cs where
  toEquiv := MulAction.toPerm g
  map_rel_iff' := fun {σ τ} ↦ CoxeterPoset.ind cs (fun J x ↦ CoxeterPoset.ind cs
    (fun K y ↦ by
      change mkSimplex cs J (g * x) ≤ mkSimplex cs K (g * y) ↔
        mkSimplex cs J x ≤ mkSimplex cs K y
      simp [mkSimplex_le_mkSimplex_iff, mul_assoc]) τ) σ

/-- Evaluation of `smulOrderIso cs g` at `σ` is `g • σ`. -/
@[simp, grind =]
theorem smulOrderIso_apply (g : W) (σ : CoxeterPoset cs) : smulOrderIso cs g σ = g • σ := (rfl)

/-- Inverse evaluation of `smulOrderIso cs g` at `σ` is `g⁻¹ • σ`. -/
@[simp, grind =] theorem smulOrderIso_symm_apply (g : W) (σ : CoxeterPoset cs) :
    (smulOrderIso cs g).symm σ = g⁻¹ • σ := (rfl)

/-- `W` acts transitively on each cotype fiber of `CoxeterPoset cs`. -/
theorem exists_smul_eq_of_cotype_eq {σ τ : CoxeterPoset cs} (h : σ.cotype = τ.cotype) :
    ∃ g : W, g • σ = τ := by
  induction σ using CoxeterPoset.ind with
  | mk J x => induction τ using CoxeterPoset.ind with | mk K y =>
    rw [cotype_mkSimplex, cotype_mkSimplex] at h; subst h
    exact ⟨y * x⁻¹, by simp⟩

/-- The stabilizer in `W` of `x W_J` is the conjugate parabolic subgroup
`x (cs.parabolic J) x⁻¹`. -/
@[simp, grind =] theorem stabilizer_mkSimplex (J : Set B) (x : W) :
    MulAction.stabilizer W (mkSimplex cs J x) =
      (cs.parabolic J).map (MulAut.conj x).toMonoidHom := by
  ext g
  rw [MulAction.mem_stabilizer_iff, smul_mkSimplex, mkSimplex_eq_iff, and_iff_right rfl,
    Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
  exact ⟨fun h ↦ by simpa [mul_assoc] using inv_mem h,
    fun h ↦ by simpa [mul_assoc] using inv_mem h⟩

end PosetLatticeAndAction

/-! ### 3. The abstract simplicial Coxeter complex `Δ(W, S)` -/

section SimplicialComplex

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Colored vertices of the abstract simplicial Coxeter complex `Δ(W, S)`. -/
abbrev CoxeterVertex : Type _ := Σ i : B, W ⧸ cs.parabolic {i}ᶜ

/-- The color `i : B` of a vertex in `CoxeterVertex cs`. -/
@[expose] def vertexColor (v : CoxeterVertex cs) : B := v.1

/-- Constructs the `i`-colored vertex `⟨i, w W_{{i}ᶜ}⟩` of `CoxeterVertex cs`. -/
@[expose] def mkVertex (i : B) (w : W) : CoxeterVertex cs := ⟨i, QuotientGroup.mk w⟩

/-- The underlying left coset `{w : W | QuotientGroup.mk w = v.2}` of a vertex `v` in `W`. -/
@[expose] def vertexCoset (v : CoxeterVertex cs) : Set W :=
  {w : W | (QuotientGroup.mk w : W ⧸ cs.parabolic {v.1}ᶜ) = v.2}

/-- The color of `mkVertex cs i w` is `i`. -/
@[simp, grind =]
theorem vertexColor_mkVertex (i : B) (w : W) : vertexColor cs (mkVertex cs i w) = i := (rfl)

/-- Equality criterion for vertices in `CoxeterVertex cs`. -/
@[grind =] theorem mkVertex_eq_iff {i j : B} {u v : W} :
    mkVertex cs i u = mkVertex cs j v ↔ i = j ∧ u⁻¹ * v ∈ cs.parabolic {i}ᶜ := by
  refine ⟨fun h ↦ ?_, fun ⟨hij, huv⟩ ↦ ?_⟩
  · obtain rfl : i = j := congrArg Sigma.fst h
    exact ⟨rfl, QuotientGroup.eq.mp (eq_of_heq (Sigma.mk.inj_iff.mp h).2)⟩
  · subst hij; exact Sigma.ext rfl (heq_of_eq (QuotientGroup.eq.mpr huv))

/-- Membership in `vertexCoset cs v` holds iff `QuotientGroup.mk w = v.2`. -/
@[simp, grind =] theorem mem_vertexCoset_iff {v : CoxeterVertex cs} {w : W} :
    w ∈ vertexCoset cs v ↔ (QuotientGroup.mk w : W ⧸ cs.parabolic {v.1}ᶜ) = v.2 := Iff.rfl

/-- Membership in `vertexCoset cs (mkVertex cs i x)` holds iff `x⁻¹ * w ∈ cs.parabolic {i}ᶜ`. -/
@[grind =] theorem mem_vertexCoset_mkVertex {i : B} {x w : W} :
    w ∈ vertexCoset cs (mkVertex cs i x) ↔ x⁻¹ * w ∈ cs.parabolic {i}ᶜ := by
  rw [mem_vertexCoset_iff, mkVertex, eq_comm, QuotientGroup.eq]

/-- Every element `w` belongs to `vertexCoset cs (mkVertex cs i w)`. -/
theorem self_mem_vertexCoset_mkVertex (i : B) (w : W) :
    w ∈ vertexCoset cs (mkVertex cs i w) := (mem_vertexCoset_mkVertex cs).mpr (by simp)

/-- Every vertex in `CoxeterVertex cs` has a nonempty underlying coset in `W`. -/
theorem nonempty_vertexCoset (v : CoxeterVertex cs) : (vertexCoset cs v).Nonempty := by
  rcases v with ⟨i, q⟩
  exact Quotient.inductionOn' q fun x ↦ ⟨x, self_mem_vertexCoset_mkVertex cs i x⟩

/-- Any `w ∈ vertexCoset cs v` reconstructs `v` as `mkVertex cs (vertexColor cs v) w`. -/
theorem eq_mkVertex_of_mem_vertexCoset {v : CoxeterVertex cs} {w : W}
    (hw : w ∈ vertexCoset cs v) : mkVertex cs (vertexColor cs v) w = v := by
  rcases v with ⟨_, _⟩; exact Sigma.ext rfl (heq_of_eq ((mem_vertexCoset_iff cs).mp hw))

/-- Two vertices of the same color whose cosets share a common element of `W` are equal. -/
theorem eq_of_vertexColor_eq_of_mem_vertexCoset {u v : CoxeterVertex cs} {w : W}
    (hcol : vertexColor cs u = vertexColor cs v)
    (hu : w ∈ vertexCoset cs u) (hv : w ∈ vertexCoset cs v) : u = v := by
  rw [← eq_mkVertex_of_mem_vertexCoset cs hu, ← eq_mkVertex_of_mem_vertexCoset cs hv, hcol]

private lemma eq_of_common_vertexCoset {s : Finset (CoxeterVertex cs)} {w₁ w₂ : W}
    (hw₁ : ∀ v ∈ s, w₁ ∈ vertexCoset cs v) (hw₂ : ∀ v ∈ s, w₂ ∈ vertexCoset cs v) :
    mkSimplex cs {i : B | ∀ v ∈ s, vertexColor cs v ≠ i} w₁ =
      mkSimplex cs {i : B | ∀ v ∈ s, vertexColor cs v ≠ i} w₂ := by
  refine (mkSimplex_eq_iff cs).mpr ⟨rfl, ?_⟩
  let J : Set B := {i : B | ∀ v ∈ s, vertexColor cs v ≠ i}
  have hinter : cs.parabolic J = ⨅ v : {v // v ∈ s}, cs.parabolic {vertexColor cs v.1}ᶜ := by
    rw [← cs.parabolic_iInf]; congr 1; ext i; simp [J, eq_comm]
  rw [hinter, Subgroup.mem_iInf]
  rintro ⟨v, hvs⟩
  have h₂ : w₂ ∈ vertexCoset cs (mkVertex cs (vertexColor cs v) w₁) :=
    eq_mkVertex_of_mem_vertexCoset cs (hw₁ v hvs) ▸ hw₂ v hvs
  exact (mem_vertexCoset_mkVertex cs).mp h₂

/-- The abstract simplicial Coxeter complex `Δ(W, S)` on `CoxeterVertex cs`, defined for
arbitrary `B` via nonempty common coset intersections in `W`. -/
def coxeterComplex : AbstractSimplicialComplex (CoxeterVertex cs) where
  faces := {s : Finset (CoxeterVertex cs) | s.Nonempty ∧ ∃ w : W, ∀ v ∈ s, w ∈ vertexCoset cs v}
  isRelLowerSet_faces := fun {_} ⟨hne, w, hw⟩ ↦
    ⟨hne, fun _ hts htne ↦ ⟨htne, w, fun v hv ↦ hw v (hts hv)⟩⟩
  singleton_mem v := let ⟨w, hw⟩ := nonempty_vertexCoset cs v
    ⟨Finset.singleton_nonempty v, w, fun _ hu ↦ Finset.mem_singleton.mp hu ▸ hw⟩

/-- Membership in `coxeterComplex cs`: `s` is a face iff `s` is nonempty and its vertex cosets
share a common element of `W`. -/
@[grind =] theorem mem_coxeterComplex_iff {s : Finset (CoxeterVertex cs)} :
    s ∈ coxeterComplex cs ↔ s.Nonempty ∧ ∃ w : W, ∀ v ∈ s, w ∈ vertexCoset cs v := Iff.rfl

/-- `B`-colorability of `coxeterComplex cs` for arbitrary `B`: `vertexColor cs` is injective on
every face of `coxeterComplex cs`. -/
theorem vertexColor_injOn_of_mem_coxeterComplex {s : Finset (CoxeterVertex cs)}
    (hs : s ∈ coxeterComplex cs) : Set.InjOn (vertexColor cs) (s : Set (CoxeterVertex cs)) := by
  obtain ⟨-, w, hw⟩ := (mem_coxeterComplex_iff cs).mp hs
  exact fun _ hu _ hv hcol ↦
    eq_of_vertexColor_eq_of_mem_vertexCoset cs hcol (hw _ hu) (hw _ hv)

/-- Reconstructs the non-bottom simplex in `CoxeterPoset cs` spanned by a face `s` of
`coxeterComplex cs`. -/
noncomputable def faceToPoset
    (s : {s : Finset (CoxeterVertex cs) // s ∈ coxeterComplex cs}) :
    {σ : CoxeterPoset cs // σ ≠ ⊥} :=
  let h := ((mem_coxeterComplex_iff cs).mp s.2).2
  ⟨mkSimplex cs {i : B | ∀ v ∈ s.1, vertexColor cs v ≠ i} h.choose, by
    obtain ⟨v, hvs⟩ := ((mem_coxeterComplex_iff cs).mp s.2).1
    rw [ne_eq, mkSimplex_eq_bot_iff]; intro huniv
    have hv : vertexColor cs v ∈ ({i : B | ∀ u ∈ s.1, vertexColor cs u ≠ i} : Set B) :=
      huniv ▸ Set.mem_univ _
    exact hv v hvs rfl⟩

/-- Explicit representative formula for `faceToPoset cs s` given any common witness `w`. -/
theorem faceToPoset_eq_of_forall_mem_vertexCoset
    {s : {s : Finset (CoxeterVertex cs) // s ∈ coxeterComplex cs}} {w : W}
    (hw : ∀ v ∈ s.1, w ∈ vertexCoset cs v) :
    (faceToPoset cs s).1 = mkSimplex cs {i : B | ∀ v ∈ s.1, vertexColor cs v ≠ i} w :=
  eq_of_common_vertexCoset cs ((mem_coxeterComplex_iff cs).mp s.2).2.choose_spec hw

/-! ### 4. Face-poset isomorphism, chamber facets, purity, and ridge adjacency for `[Fintype B]` -/

section FiniteRank

private lemma parabolic_eq_iInf_compl_singleton (J : Set B) :
    cs.parabolic J = ⨅ i : {i : B // i ∉ J}, cs.parabolic {i.1}ᶜ := by
  rw [← cs.parabolic_iInf]
  congr 1
  ext b
  simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_singleton_iff, Subtype.forall]
  exact ⟨fun hb _ hiJ hbi ↦ hiJ (hbi ▸ hb), fun h ↦ by by_contra hb; exact h b hb rfl⟩

private lemma cosetCarrier_subset_vertexCoset_mkVertex {J : Set B} {x : W} {i : B} (hi : i ∉ J) :
    (mkSimplex cs J x).cosetCarrier ⊆ vertexCoset cs (mkVertex cs i x) :=
  fun _ hw ↦ (mem_vertexCoset_mkVertex cs).mpr
    (cs.parabolic_mono (Set.subset_compl_singleton_iff.mpr hi)
      ((mem_cosetCarrier_mkSimplex cs).mp hw))

variable [Fintype B]

/-- For finite rank (`[Fintype B]`), the vertex set `{mkVertex cs i x | i ∉ J}` of a simplex
`σ : CoxeterPoset cs` in `CoxeterVertex cs`. -/
noncomputable def simplexVertices (σ : CoxeterPoset cs) : Finset (CoxeterVertex cs) :=
  Quotient.liftOn σ
    (fun p : Set B × W ↦ by
      classical
      exact (Finset.univ.filter (fun i : B ↦ i ∉ p.1)).image (fun i ↦ mkVertex cs i p.2))
    fun ⟨_, _⟩ ⟨_, _⟩ ⟨hJK, hxy⟩ ↦ by
      classical
      subst hJK
      exact Finset.image_congr fun _ hi ↦ (mkVertex_eq_iff cs).mpr
        ⟨rfl, cs.parabolic_mono
          (Set.subset_compl_singleton_iff.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2) hxy⟩

/-- Membership in `simplexVertices cs σ` holds iff `vertexColor cs v ∉ σ.cotype` and
`σ.cosetCarrier ⊆ vertexCoset cs v`. -/
theorem mem_simplexVertices_iff {σ : CoxeterPoset cs} {v : CoxeterVertex cs} :
    v ∈ simplexVertices cs σ ↔
      vertexColor cs v ∉ σ.cotype ∧ σ.cosetCarrier ⊆ vertexCoset cs v := by
  classical
  induction σ using CoxeterPoset.ind with
  | mk J x =>
    change v ∈ (Finset.univ.filter (fun i : B ↦ i ∉ J)).image (fun i ↦ mkVertex cs i x) ↔
      vertexColor cs v ∉ J ∧ (mkSimplex cs J x).cosetCarrier ⊆ vertexCoset cs v
    rw [Finset.mem_image]
    refine ⟨?_, fun ⟨hi, hsub⟩ ↦
      ⟨vertexColor cs v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩,
       eq_mkVertex_of_mem_vertexCoset cs (hsub (self_mem_cosetCarrier_mkSimplex cs J x))⟩⟩
    rintro ⟨i, hi, rfl⟩
    have hiJ : i ∉ J := (Finset.mem_filter.mp hi).2
    exact ⟨hiJ, cosetCarrier_subset_vertexCoset_mkVertex cs hiJ⟩

/-- The vertex `mkVertex cs i x` lies in `simplexVertices cs (mkSimplex cs J x)` iff `i ∉ J`. -/
@[simp, grind =] theorem mkVertex_mem_simplexVertices_mkSimplex_iff {J : Set B} {x : W} {i : B} :
    mkVertex cs i x ∈ simplexVertices cs (mkSimplex cs J x) ↔ i ∉ J := by
  rw [mem_simplexVertices_iff, vertexColor_mkVertex, cotype_mkSimplex]
  exact ⟨fun h ↦ h.1, fun hi ↦ ⟨hi, cosetCarrier_subset_vertexCoset_mkVertex cs hi⟩⟩

/-- The bottom simplex `⊥` has empty vertex set. -/
@[simp] theorem simplexVertices_bot : simplexVertices cs ⊥ = ∅ := by
  ext v; simp [mem_simplexVertices_iff]

/-- `simplexVertices cs σ` is nonempty iff `σ ≠ ⊥`. -/
@[simp] theorem simplexVertices_nonempty_iff {σ : CoxeterPoset cs} :
    (simplexVertices cs σ).Nonempty ↔ σ ≠ ⊥ := by
  refine ⟨fun hne hbot ↦ ?_, fun hne ↦ ?_⟩
  · rw [hbot, simplexVertices_bot] at hne; exact Finset.not_nonempty_empty hne
  · obtain ⟨i, hi⟩ : ∃ i : B, i ∉ σ.cotype := by
      by_contra hall; push Not at hall
      exact mt (cotype_eq_univ_iff cs).mp hne (Set.eq_univ_of_forall hall)
    obtain ⟨x, hx⟩ := σ.nonempty_cosetCarrier
    refine ⟨mkVertex cs i x, (mem_simplexVertices_iff cs).mpr ⟨hi, ?_⟩⟩
    rw [← mkSimplex_eq_of_mem_cosetCarrier cs hx]
    exact cosetCarrier_subset_vertexCoset_mkVertex cs hi

/-- The vertex set of any non-bottom simplex of `CoxeterPoset cs` is a face of
`coxeterComplex cs`. -/
theorem simplexVertices_mem_coxeterComplex {σ : CoxeterPoset cs} (hσ : σ ≠ ⊥) :
    simplexVertices cs σ ∈ coxeterComplex cs := by
  obtain ⟨w, hw⟩ := σ.nonempty_cosetCarrier
  exact (mem_coxeterComplex_iff cs).mpr
    ⟨(simplexVertices_nonempty_iff cs).mpr hσ, w,
      fun _ hv ↦ ((mem_simplexVertices_iff cs).mp hv).2 hw⟩

/-- Inclusion of vertex sets characterizes the face order on `CoxeterPoset cs`. -/
@[simp] theorem simplexVertices_subset_simplexVertices_iff {σ τ : CoxeterPoset cs} :
    simplexVertices cs σ ⊆ simplexVertices cs τ ↔ σ ≤ τ := by
  induction σ using CoxeterPoset.ind with
  | mk J x => induction τ using CoxeterPoset.ind with | mk K y =>
    refine ⟨fun hsub ↦ ?_, fun hle v hv ↦ ?_⟩
    · have hKJ : K ⊆ J := fun i hiK ↦ by
        by_contra hiJ
        exact ((mem_simplexVertices_iff cs).mp
          (hsub ((mkVertex_mem_simplexVertices_mkSimplex_iff cs).mpr hiJ))).1 hiK
      refine (mkSimplex_le_mkSimplex_iff cs).mpr ⟨hKJ, ?_⟩
      rw [parabolic_eq_iInf_compl_singleton cs J, Subgroup.mem_iInf]
      exact fun ⟨i, hiJ⟩ ↦ (mem_vertexCoset_mkVertex cs).mp
        (((mem_simplexVertices_iff cs).mp
          (hsub ((mkVertex_mem_simplexVertices_mkSimplex_iff cs).mpr hiJ))).2
          (self_mem_cosetCarrier_mkSimplex cs K y))
    · obtain ⟨hi, hcoset⟩ := (mem_simplexVertices_iff cs).mp hv
      exact (mem_simplexVertices_iff cs).mpr
        ⟨fun hiK ↦ hi (cotype_anti cs hle hiK),
         (CoxeterPoset.le_iff_cosetCarrier_subset.mp hle).trans hcoset⟩

/-- Applying `simplexVertices cs` to `(faceToPoset cs s).1` recovers the face `s.1`. -/
@[simp] theorem simplexVertices_faceToPoset
    (s : {s : Finset (CoxeterVertex cs) // s ∈ coxeterComplex cs}) :
    simplexVertices cs (faceToPoset cs s).1 = s.1 := by
  obtain ⟨-, w, hw⟩ := (mem_coxeterComplex_iff cs).mp s.2
  rw [faceToPoset_eq_of_forall_mem_vertexCoset cs hw]
  ext v; rw [mem_simplexVertices_iff, cotype_mkSimplex]
  refine ⟨fun ⟨hnot, hsub⟩ ↦ ?_, fun hvs ↦ ?_⟩
  · simp only [Set.mem_ofPred_eq, not_forall, not_not] at hnot
    obtain ⟨u, hus, hcol⟩ := hnot
    exact eq_of_vertexColor_eq_of_mem_vertexCoset cs hcol (hw u hus)
      (hsub (self_mem_cosetCarrier_mkSimplex cs _ w)) ▸ hus
  · have hnot : vertexColor cs v ∉ {i : B | ∀ u ∈ s.1, vertexColor cs u ≠ i} :=
      fun hall ↦ hall v hvs rfl
    refine ⟨hnot, fun _ hu ↦ ?_⟩
    rw [← eq_mkVertex_of_mem_vertexCoset cs (hw v hvs), mem_vertexCoset_mkVertex]
    exact cs.parabolic_mono (Set.subset_compl_singleton_iff.mpr hnot)
      ((mem_cosetCarrier_mkSimplex cs).mp hu)

/-- Explicit order isomorphism between `{s // s ∈ coxeterComplex cs}` (ordered by `⊆`) and
`{σ : CoxeterPoset cs // σ ≠ ⊥}` (ordered by `≤`). -/
noncomputable def coxeterComplexFaceOrderIso :
    {s : Finset (CoxeterVertex cs) // s ∈ coxeterComplex cs} ≃o
      {σ : CoxeterPoset cs // σ ≠ ⊥} where
  toFun := faceToPoset cs
  invFun σ := ⟨simplexVertices cs σ.1, simplexVertices_mem_coxeterComplex cs σ.2⟩
  left_inv s := Subtype.ext (simplexVertices_faceToPoset cs s)
  right_inv σ := Subtype.ext <| by
    refine ((simplexVertices_subset_simplexVertices_iff cs).mp ?_).antisymm
      ((simplexVertices_subset_simplexVertices_iff cs).mp ?_) <;>
    · rw [simplexVertices_faceToPoset]
  map_rel_iff' := fun {s t} ↦ by
    change (faceToPoset cs s).1 ≤ (faceToPoset cs t).1 ↔ s.1 ⊆ t.1
    rw [← simplexVertices_subset_simplexVertices_iff,
      simplexVertices_faceToPoset, simplexVertices_faceToPoset]

/-- Forward evaluation of `coxeterComplexFaceOrderIso cs` equals `faceToPoset cs`. -/
@[simp, grind =] theorem coxeterComplexFaceOrderIso_apply
    (s : {s : Finset (CoxeterVertex cs) // s ∈ coxeterComplex cs}) :
    coxeterComplexFaceOrderIso cs s = faceToPoset cs s := (rfl)

/-- Underlying vertex finset of `(coxeterComplexFaceOrderIso cs).symm σ` is
`simplexVertices cs σ.1`. -/
@[simp, grind =]
theorem coxeterComplexFaceOrderIso_symm_apply (σ : {σ : CoxeterPoset cs // σ ≠ ⊥}) :
    (((coxeterComplexFaceOrderIso cs).symm σ) : Finset (CoxeterVertex cs)) =
      simplexVertices cs σ.1 := (rfl)

/-- The chamber facet `{mkVertex cs i w | i : B}` in `CoxeterVertex cs` attached to `w : W`. -/
def chamberFacet (w : W) : Finset (CoxeterVertex cs) :=
  Finset.univ.map ⟨fun i ↦ mkVertex cs i w, fun _ _ h ↦ congrArg Sigma.fst h⟩

/-- Membership in `chamberFacet cs w` holds iff `v = mkVertex cs i w` for some `i : B`. -/
@[grind =] theorem mem_chamberFacet_iff {w : W} {v : CoxeterVertex cs} :
    v ∈ chamberFacet cs w ↔ ∃ i : B, mkVertex cs i w = v := by
  rw [chamberFacet, Finset.mem_map]
  exact ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_univ i, hi⟩⟩

/-- `mkVertex cs i u` belongs to `chamberFacet cs w` iff `w⁻¹ * u ∈ cs.parabolic {i}ᶜ`. -/
@[grind =] theorem mkVertex_mem_chamberFacet_iff {i : B} {u w : W} :
    mkVertex cs i u ∈ chamberFacet cs w ↔ w⁻¹ * u ∈ cs.parabolic {i}ᶜ := by
  rw [mem_chamberFacet_iff]
  refine ⟨?_, fun h ↦ ⟨i, (mkVertex_eq_iff cs).mpr ⟨rfl, h⟩⟩⟩
  rintro ⟨_, hj⟩; obtain ⟨rfl, hju⟩ := (mkVertex_eq_iff cs).mp hj; exact hju

/-- Each `mkVertex cs i w` lies in `chamberFacet cs w`. -/
@[simp] theorem mkVertex_self_mem_chamberFacet (i : B) (w : W) :
    mkVertex cs i w ∈ chamberFacet cs w := (mem_chamberFacet_iff cs).mpr ⟨i, rfl⟩

/-- Every chamber facet has cardinality `Fintype.card B`. -/
@[simp, grind =] theorem card_chamberFacet (w : W) :
    (chamberFacet cs w).card = Fintype.card B := by
  simp [chamberFacet]

/-- The vertex set of `chamberSimplex cs w` equals `chamberFacet cs w`. -/
@[simp] theorem simplexVertices_chamberSimplex (w : W) :
    simplexVertices cs (chamberSimplex cs w) = chamberFacet cs w := by
  ext v
  rw [mem_simplexVertices_iff, cotype_chamberSimplex, cosetCarrier_chamberSimplex,
    Set.singleton_subset_iff, mem_chamberFacet_iff]
  refine ⟨fun ⟨_, hw⟩ ↦ ⟨vertexColor cs v, eq_mkVertex_of_mem_vertexCoset cs hw⟩, ?_⟩
  rintro ⟨i, rfl⟩; exact ⟨Set.notMem_empty _, self_mem_vertexCoset_mkVertex cs i w⟩

/-- Every face of `coxeterComplex cs` is contained in at least one chamber facet. -/
theorem exists_subset_chamberFacet_of_mem_coxeterComplex {s : Finset (CoxeterVertex cs)}
    (hs : s ∈ coxeterComplex cs) : ∃ w : W, s ⊆ chamberFacet cs w := by
  obtain ⟨-, w, hw⟩ := (mem_coxeterComplex_iff cs).mp hs
  exact ⟨w, fun v hvs ↦ (mem_chamberFacet_iff cs).mpr
    ⟨vertexColor cs v, eq_mkVertex_of_mem_vertexCoset cs (hw v hvs)⟩⟩

/-- For `[Fintype B]`, `chamberFacet cs` is injective. -/
theorem chamberFacet_injective : Function.Injective (chamberFacet cs) := by
  intro u v hEq
  have hinter : (⊥ : Subgroup W) = ⨅ i : B, cs.parabolic {i}ᶜ := by
    rw [← cs.parabolic_empty, ← cs.parabolic_iInf]; congr 1; ext i; simp
  have hmem : v⁻¹ * u ∈ (⊥ : Subgroup W) := by
    rw [hinter, Subgroup.mem_iInf]
    exact fun i ↦
      (mkVertex_mem_chamberFacet_iff cs).mp (hEq ▸ mkVertex_self_mem_chamberFacet cs i u)
  exact (inv_mul_eq_one.mp (Subgroup.mem_bot.mp hmem)).symm

/-- Two chamber facets coincide iff their group elements coincide. -/
@[simp, grind =]
theorem chamberFacet_inj {u v : W} : chamberFacet cs u = chamberFacet cs v ↔ u = v :=
  (chamberFacet_injective cs).eq_iff

/-- When `B` is finite and nonempty, every chamber facet belongs to `coxeterComplex cs`. -/
theorem chamberFacet_mem_coxeterComplex [Nonempty B] (w : W) :
    chamberFacet cs w ∈ coxeterComplex cs := by
  obtain ⟨i₀⟩ := ‹Nonempty B›
  refine (mem_coxeterComplex_iff cs).mpr
    ⟨⟨mkVertex cs i₀ w, mkVertex_self_mem_chamberFacet cs i₀ w⟩, w, fun v hv ↦ ?_⟩
  obtain ⟨i, rfl⟩ := (mem_chamberFacet_iff cs).mp hv
  exact self_mem_vertexCoset_mkVertex cs i w

/-- Under `[Fintype B] [Nonempty B]`, `coxeterComplex cs` is pure of dimension
`Fintype.card B - 1`. -/
theorem isPure_coxeterComplex [Nonempty B] :
    PreAbstractSimplicialComplex.IsPure (coxeterComplex cs).toPreAbstractSimplicialComplex
      (Fintype.card B - 1) := by
  refine PreAbstractSimplicialComplex.isPure_iff.mpr fun s hs ↦ ?_
  obtain ⟨w, hsub⟩ := exists_subset_chamberFacet_of_mem_coxeterComplex cs hs
  have hpos : 0 < Fintype.card B := Fintype.card_pos
  refine ⟨chamberFacet cs w, chamberFacet_mem_coxeterComplex cs w, hsub, ?_⟩
  rw [card_chamberFacet]; omega

/-- Under `[Fintype B]`, maximal faces of `coxeterComplex cs` are precisely the chamber facets
`chamberFacet cs w`. -/
theorem isMax_face_coxeterComplex_iff
    {s : {s : Finset (CoxeterVertex cs) // s ∈ coxeterComplex cs}} :
    IsMax s ↔ ∃ w : W, s.1 = chamberFacet cs w := by
  refine ⟨fun hmax ↦ ?_, ?_⟩
  · have hmaxPoset : IsMax (coxeterComplexFaceOrderIso cs s).1 := by
      rw [isMax_iff_forall_not_lt] at hmax ⊢
      intro τ hlt
      have hτne : τ ≠ ⊥ := by rintro rfl; exact not_lt_bot hlt
      refine hmax ((coxeterComplexFaceOrderIso cs).symm ⟨τ, hτne⟩) ?_
      rwa [← (coxeterComplexFaceOrderIso cs).lt_iff_lt,
        (coxeterComplexFaceOrderIso cs).apply_symm_apply]
    have hcotype := (isMax_iff_cotype_eq_empty cs).mp hmaxPoset
    obtain ⟨w, hw⟩ := (coxeterComplexFaceOrderIso cs s).1.nonempty_cosetCarrier
    have hch : (coxeterComplexFaceOrderIso cs s).1 = chamberSimplex cs w := by
      rw [← mkSimplex_eq_of_mem_cosetCarrier cs hw, hcotype]
      rfl
    have hval : ((coxeterComplexFaceOrderIso cs).symm (coxeterComplexFaceOrderIso cs s) :
        Finset (CoxeterVertex cs)) = s.1 :=
      congrArg Subtype.val ((coxeterComplexFaceOrderIso cs).symm_apply_apply s)
    exact ⟨w, by rw [← hval, coxeterComplexFaceOrderIso_symm_apply, hch,
      simplexVertices_chamberSimplex]⟩
  · rintro ⟨w, hw⟩; rw [isMax_iff_forall_not_lt]; intro t hlt
    have hcard_lt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hlt.le, fun hval ↦ hlt.ne (Subtype.ext hval)⟩)
    obtain ⟨u, hu⟩ := exists_subset_chamberFacet_of_mem_coxeterComplex cs t.2
    have hcard_le := (Finset.card_le_card hu).trans_eq (card_chamberFacet cs u)
    rw [hw, card_chamberFacet] at hcard_lt; omega

/-- Set-level `i`-ridge sharing criterion (free of `[DecidableEq B]`): two chamber facets share the
same vertices of color `≠ i` iff `u⁻¹ * v = 1` or `u⁻¹ * v = cs.simple i`. -/
theorem chamberFacet_ridge_eq_iff {i : B} {u v : W} :
    {x ∈ (chamberFacet cs u : Set (CoxeterVertex cs)) | vertexColor cs x ≠ i} =
      {x ∈ (chamberFacet cs v : Set (CoxeterVertex cs)) | vertexColor cs x ≠ i} ↔
      u⁻¹ * v = 1 ∨ u⁻¹ * v = cs.simple i := by
  rw [← mem_parabolic_singleton_iff cs, parabolic_eq_iInf_compl_singleton cs {i},
    Subgroup.mem_iInf]
  refine ⟨fun hEq ⟨j, hji⟩ ↦ ?_, fun hall ↦ ?_⟩
  · have hmem_u : mkVertex cs j u ∈
        {x ∈ (chamberFacet cs u : Set (CoxeterVertex cs)) | vertexColor cs x ≠ i} :=
      ⟨mkVertex_self_mem_chamberFacet cs j u, hji⟩
    rw [hEq] at hmem_u
    simpa using inv_mem ((mkVertex_mem_chamberFacet_iff cs).mp hmem_u.1)
  · ext x; simp only [Set.mem_ofPred_eq, Finset.mem_coe]
    refine ⟨fun ⟨hxu, hxi⟩ ↦ ⟨?_, hxi⟩, fun ⟨hxv, hxi⟩ ↦ ⟨?_, hxi⟩⟩
    · obtain ⟨j, rfl⟩ := (mem_chamberFacet_iff cs).mp hxu
      exact (mkVertex_mem_chamberFacet_iff cs).mpr (by simpa using inv_mem (hall ⟨j, hxi⟩))
    · obtain ⟨j, rfl⟩ := (mem_chamberFacet_iff cs).mp hxv
      exact (mkVertex_mem_chamberFacet_iff cs).mpr (hall ⟨j, hxi⟩)

/-- `Finset.filter` form of the `i`-ridge sharing criterion under `[DecidableEq B]`. -/
theorem chamberFacet_filter_ne_eq_iff [DecidableEq B] {i : B} {u v : W} :
    (chamberFacet cs u).filter (fun x ↦ vertexColor cs x ≠ i) =
      (chamberFacet cs v).filter (fun x ↦ vertexColor cs x ≠ i) ↔
      u⁻¹ * v = 1 ∨ u⁻¹ * v = cs.simple i := by
  rw [← chamberFacet_ridge_eq_iff, ← Finset.coe_inj]
  have hcoe (w : W) : (((chamberFacet cs w).filter (fun x ↦ vertexColor cs x ≠ i) :
      Finset (CoxeterVertex cs)) : Set (CoxeterVertex cs)) =
      {x ∈ (chamberFacet cs w : Set (CoxeterVertex cs)) | vertexColor cs x ≠ i} := by ext x; simp
  rw [hcoe u, hcoe v]

end FiniteRank

end SimplicialComplex

/-! ### 5. The bipartite `6`-cycle realization on `S₃ = Equiv.Perm (Fin 3)` -/

section PermFinThreeSixCycle

private lemma permFinThree_simple_eq_swap (i : Fin 2) :
    (TauCeti.permCoxeterSystem 3).simple i =
      if i = 0 then Equiv.swap 0 1 else Equiv.swap 1 2 := by
  fin_cases i <;>
  · simp only [TauCeti.permCoxeterSystem_simple, TauCeti.BraidGroup.transposition_eq_swap]
    congr 1 <;> apply Fin.ext <;> simp [TauCeti.BraidGroup.val_strand,
      TauCeti.BraidGroup.val_strandSucc]

private lemma permFinThree_card_quotient_parabolic_compl (i : Fin 2) :
    Nat.card (Equiv.Perm (Fin 3) ⧸ (TauCeti.permCoxeterSystem 3).parabolic ({i}ᶜ : Set (Fin 2))) =
      3 := by
  let cs := TauCeti.permCoxeterSystem 3
  have hcomp : ({i}ᶜ : Set (Fin 2)) = {1 - i} := by
    ext j; fin_cases i <;> fin_cases j <;> decide
  have hpar_card : Nat.card (cs.parabolic ({i}ᶜ : Set (Fin 2))) = 2 := by
    rw [hcomp]
    let j : Fin 2 := 1 - i
    have hsj_ne : cs.simple j ≠ 1 := fun h ↦ by have hl := congrArg cs.length h; simp at hl
    let e2 : Bool ≃ cs.parabolic ({j} : Set (Fin 2)) :=
      { toFun := fun b ↦ if b then ⟨cs.simple j, cs.simple_mem_parabolic rfl⟩ else 1
        invFun := fun g ↦ decide (g.1 ≠ 1)
        left_inv := fun b ↦ by cases b <;> simp [hsj_ne]
        right_inv := fun ⟨g, hg⟩ ↦ by
          rcases (mem_parabolic_singleton_iff cs).mp hg with rfl | rfl
          · exact Subtype.ext (by simp)
          · exact Subtype.ext (by simp [hsj_ne]) }
    rw [← Nat.card_congr e2]; simp
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (cs.parabolic ({i}ᶜ : Set (Fin 2)))
  dsimp only [cs] at hlag
  rw [hpar_card, Nat.card_eq_fintype_card (α := Equiv.Perm (Fin 3))] at hlag
  have hs3 : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide
  omega

private lemma permFinThree_ridge_inter_singleton
    (c : Fin 6 → Equiv.Perm (Fin 3)) (k : Fin 6)
    (hadj : (c k)⁻¹ * c (k + 1) =
      (TauCeti.permCoxeterSystem 3).simple ⟨k.val % 2, Nat.mod_lt _ (by decide)⟩) :
    let cs := TauCeti.permCoxeterSystem 3
    let oidx : Fin 2 := ⟨(k.val + 1) % 2, Nat.mod_lt _ (by decide)⟩
    (chamberFacet cs (c k) : Set (CoxeterVertex cs)) ∩
      (chamberFacet cs (c (k + 1)) : Set (CoxeterVertex cs)) = {mkVertex cs oidx (c k)} := by
  let cs := TauCeti.permCoxeterSystem 3
  let idx : Fin 2 := ⟨k.val % 2, Nat.mod_lt _ (by decide)⟩
  let oidx : Fin 2 := ⟨(k.val + 1) % 2, Nat.mod_lt _ (by decide)⟩
  have hridge := (chamberFacet_ridge_eq_iff cs (i := idx) (u := c k) (v := c (k + 1))).mpr
    (Or.inr hadj)
  ext v; simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_singleton_iff]
  refine ⟨fun ⟨hv₁, hv₂⟩ ↦ ?_, fun hv ↦ ?_⟩
  · obtain ⟨j, rfl⟩ := (mem_chamberFacet_iff cs).mp hv₁
    by_cases hj : j = idx
    · subst hj; exfalso
      have hinv := inv_mem ((mkVertex_mem_chamberFacet_iff cs).mp hv₂)
      rw [mul_inv_rev, inv_inv, hadj, cs.mem_parabolic_iff_support_subset, cs.support_simple]
        at hinv
      exact hinv (Set.mem_singleton idx) (Set.mem_singleton idx)
    · have hjeq : j = oidx := by fin_cases k <;> fin_cases j <;> simp_all [idx, oidx]
      subst hjeq; rfl
  · subst hv; refine ⟨mkVertex_self_mem_chamberFacet cs oidx (c k), ?_⟩
    have hne : oidx ≠ idx := by fin_cases k <;> decide
    have hmem_f : mkVertex cs oidx (c k) ∈
        {x ∈ (chamberFacet cs (c k) : Set (CoxeterVertex cs)) | vertexColor cs x ≠ idx} :=
      ⟨mkVertex_self_mem_chamberFacet cs oidx (c k), hne⟩
    rw [hridge] at hmem_f; exact hmem_f.1

/-- On `S₃ = Equiv.Perm (Fin 3)` (`TauCeti.permCoxeterSystem 3`), `Δ(S₃, {s₀, s₁})` is a bipartite
`6`-cycle with `6` vertices (`3` of each color) and `6` chamber edges along
`1, s₀, s₀ s₁, s₀ s₁ s₀, s₁ s₀, s₁`. -/
theorem coxeterComplex_permFinThree_sixCycle :
    let cs := TauCeti.permCoxeterSystem 3
    let s₀ := cs.simple 0; let s₁ := cs.simple 1
    let c : Fin 6 → Equiv.Perm (Fin 3) := ![1, s₀, s₀ * s₁, s₀ * s₁ * s₀, s₁ * s₀, s₁]
    (∀ w : Equiv.Perm (Fin 3),
      chamberFacet cs w ∈ coxeterComplex cs ∧ (chamberFacet cs w).card = 2) ∧
    Function.Injective (chamberSimplex cs) ∧ Function.Injective (chamberFacet cs) ∧
    Fintype.card (Equiv.Perm (Fin 3)) = 6 ∧ Nat.card (CoxeterVertex cs) = 6 ∧
    (∀ i : Fin 2, Nat.card {v : CoxeterVertex cs // vertexColor cs v = i} = 3) ∧
    Function.Bijective c ∧
    (∀ k : Fin 6,
      ((chamberFacet cs (c k) : Set (CoxeterVertex cs)) ∩
        (chamberFacet cs (c (k + 1)) : Set (CoxeterVertex cs))).encard = 1 ∧
      ∃ v ∈ (chamberFacet cs (c k) : Set (CoxeterVertex cs)) ∩
          (chamberFacet cs (c (k + 1)) : Set (CoxeterVertex cs)),
        vertexColor cs v = ⟨(k.val + 1) % 2, Nat.mod_lt _ (by decide)⟩) := by
  classical
  let cs := TauCeti.permCoxeterSystem 3
  let s₀ := cs.simple 0; let s₁ := cs.simple 1
  let c : Fin 6 → Equiv.Perm (Fin 3) := ![1, s₀, s₀ * s₁, s₀ * s₁ * s₀, s₁ * s₀, s₁]
  -- Step 1: Total vertex count (6) and color-fiber cardinalities (3 each).
  have hquot_card := permFinThree_card_quotient_parabolic_compl
  have hv_card : Nat.card (CoxeterVertex cs) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    dsimp only [cs]
    simp only [← Nat.card_eq_fintype_card, hquot_card]; decide
  have hcol_card : ∀ i : Fin 2, Nat.card {v : CoxeterVertex cs // vertexColor cs v = i} = 3 :=
    fun i ↦ by
      let e : (Equiv.Perm (Fin 3) ⧸ cs.parabolic ({i}ᶜ : Set (Fin 2))) ≃
          {v : CoxeterVertex cs // vertexColor cs v = i} :=
        { toFun := fun q ↦ ⟨⟨i, q⟩, rfl⟩
          invFun := fun ⟨⟨_, q⟩, hj⟩ ↦ hj ▸ q
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, hj⟩ ↦ by subst hj; rfl }
      rw [← Nat.card_congr e, hquot_card i]
  -- Step 2: Bijectivity of the 6-cycle chamber enumeration `c : Fin 6 → S₃`.
  have hs₀_val : s₀ = Equiv.swap 0 1 := permFinThree_simple_eq_swap 0
  have hs₁_val : s₁ = Equiv.swap 1 2 := permFinThree_simple_eq_swap 1
  have hc_bij : Function.Bijective c := by
    rw [Fintype.bijective_iff_injective_and_card]; refine ⟨fun a b hab ↦ ?_, by decide⟩
    dsimp only [c] at hab; rw [hs₀_val, hs₁_val] at hab; revert a b hab; decide
  -- Step 3: Verify single-vertex ridge intersections along the 6-cycle `c`.
  refine ⟨fun w ↦ ⟨chamberFacet_mem_coxeterComplex cs w, card_chamberFacet cs w⟩,
    chamberSimplex_injective cs, chamberFacet_injective cs, by decide, hv_card, hcol_card,
    hc_bij, fun k ↦ ?_⟩
  let idx : Fin 2 := ⟨k.val % 2, Nat.mod_lt _ (by decide)⟩
  let oidx : Fin 2 := ⟨(k.val + 1) % 2, Nat.mod_lt _ (by decide)⟩
  have hsimple_idx : ∀ j : Fin 2, cs.simple j = if j = 0 then s₀ else s₁ := fun j ↦ by
    fin_cases j <;> rfl
  have hadj : (c k)⁻¹ * c (k + 1) = cs.simple idx := by
    rw [hsimple_idx idx]
    fin_cases k <;> dsimp only [c, idx] <;> rw [hs₀_val, hs₁_val] <;> decide
  rw [permFinThree_ridge_inter_singleton c k hadj, Set.encard_singleton]
  exact ⟨rfl, mkVertex cs oidx (c k), Set.mem_singleton _, vertexColor_mkVertex cs oidx (c k)⟩

-- Non-vacuity and poset-separation checks on `S₃ = Equiv.Perm (Fin 3)` (kept non-exported).
example :
    let cs := TauCeti.permCoxeterSystem 3
    Nontrivial (CoxeterPoset cs) ∧ Nontrivial (CoxeterVertex cs) ∧
    (∃ σ τ : CoxeterPoset cs, σ ≠ ⊥ ∧ σ < τ) ∧
    (∃ σ τ : CoxeterPoset cs,
      ¬ (σ ≤ τ) ∧ ¬ (τ ≤ σ) ∧ ¬ BddAbove ({σ, τ} : Set (CoxeterPoset cs))) := by
  let cs := TauCeti.permCoxeterSystem 3
  let s₀ := cs.simple 0
  have hs0_ne : s₀ ≠ 1 := fun h ↦ by have hl := congrArg cs.length h; simp [s₀] at hl
  have hposet_nontriv : Nontrivial (CoxeterPoset cs) := by
    refine ⟨⟨panelSimplex cs 0 1, chamberSimplex cs 1, fun h ↦ ?_⟩⟩
    have hc := congrArg CoxeterPoset.cotype h
    rw [cotype_panelSimplex, cotype_chamberSimplex] at hc
    exact Set.singleton_ne_empty (0 : Fin 2) hc
  have hvertex_nontriv : Nontrivial (CoxeterVertex cs) :=
    ⟨⟨mkVertex cs 0 1, mkVertex cs 1 1, fun h ↦
      absurd (by simpa using congrArg (vertexColor cs) h : (0 : Fin 2) = 1) (by decide)⟩⟩
  have hpanel_ne_bot : panelSimplex cs 0 1 ≠ ⊥ := by
    rw [panelSimplex, ne_eq, mkSimplex_eq_bot_iff]
    exact fun huniv ↦ absurd (Set.mem_singleton_iff.mp (huniv ▸ Set.mem_univ (1 : Fin 2)))
      (by decide)
  have hpanel_lt_chamber : panelSimplex cs 0 1 < chamberSimplex cs 1 := by
    refine lt_of_le_of_ne ((panelSimplex_le_chamberSimplex_iff cs).mpr (Or.inl (by simp)))
      fun h ↦ ?_
    have hc := congrArg CoxeterPoset.cotype h
    rw [cotype_panelSimplex, cotype_chamberSimplex] at hc
    exact Set.singleton_ne_empty (0 : Fin 2) hc
  have hch_ne : chamberSimplex cs 1 ≠ chamberSimplex cs s₀ :=
    fun h ↦ hs0_ne (chamberSimplex_injective cs h).symm
  have hnot_bdd :
      ¬ BddAbove ({chamberSimplex cs 1, chamberSimplex cs s₀} : Set (CoxeterPoset cs)) := by
    rw [bddAbove_pair_iff_inter_nonempty, cosetCarrier_chamberSimplex,
      cosetCarrier_chamberSimplex]
    rintro ⟨w, hw₁, hw₂⟩; rw [Set.mem_singleton_iff] at hw₁ hw₂; exact hs0_ne (hw₂.symm.trans hw₁)
  exact ⟨hposet_nontriv, hvertex_nontriv,
    ⟨panelSimplex cs 0 1, chamberSimplex cs 1, hpanel_ne_bot, hpanel_lt_chamber⟩,
    ⟨chamberSimplex cs 1, chamberSimplex cs s₀,
      fun hle ↦ hch_ne ((isMax_chamberSimplex cs 1).eq_of_le hle),
      fun hle ↦ hch_ne.symm ((isMax_chamberSimplex cs s₀).eq_of_le hle), hnot_bdd⟩⟩

end PermFinThreeSixCycle

end PaperLib.CoxeterSystem
