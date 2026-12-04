module

public import PaperLib.RingTheory.GradedAlgebra.MatrixGrading
public import TauCeti.RingTheory.Idempotents.Corner.Basic
public import Mathlib.RingTheory.Fintype

/-!
# Graded Wedderburn–Artin Theorem

This module proves the Graded Wedderburn–Artin theorem for finite-dimensional group-graded simple
algebras over an arbitrary field `K` and arbitrary group `G` (Elduque–Kochetov Theorem 2.6):

1. **Corner grading**: for an idempotent `e ∈ 𝒜 0` of a graded algebra `(A, 𝒜)`, the corner
   `e.Corner` (`e A e`) inherits a canonical `Additive G`-grading `cornerGrading 𝒜 he`,
   and for any graded division algebra `(D, 𝒟)` the grade-zero component `𝒟 0` carries a
   division ring instance `IsGradedDivision.instDivisionRingGradeZero`.
2. **Graded Wedderburn–Artin theorem** (`exists_gradedAlgEquiv_matrixGrading`,
   `exists_gradedAlgEquiv_matrixTensorGrading`): every finite-dimensional `G`-graded simple
   `K`-algebra `(A, 𝒜)` is graded-isomorphic to `M_t(D)` and `M_t(K) ⊗[K] D` for a positive
   integer `t` (`0 < t`), a finite-dimensional `G`-graded division algebra `(D, 𝒟)`, and a
   degree tuple `γ : Fin t → G`.

## Main declarations

- `GradedAlgebra.cornerGrading`, `GradedAlgebra.instGradedAlgebraCornerGrading`
- `GradedAlgebra.IsGradedDivision.instDivisionRingGradeZero`
- `GradedAlgebra.exists_gradedAlgEquiv_matrixGrading`
- `GradedAlgebra.exists_gradedAlgEquiv_matrixTensorGrading`
-/

@[expose] public section

namespace GradedAlgebra

/-! ### 1. Corner grading and grade-zero division ring -/

section CornerAndDivisionZero

/-- The induced `ι`-grading on the corner `he.Corner` (`e A e`) for an idempotent `e : A`,
whose degree-`g` component consists of elements of `he.Corner` lying in `𝒜 g`. -/
def cornerGrading {K ι A : Type*} [CommSemiring K] [Ring A] [Algebra K A]
    (𝒜 : ι → Submodule K A) {e : A} (he : IsIdempotentElem e)
    (g : ι) : Submodule K he.Corner where
  carrier := {x | x.1 ∈ 𝒜 g}
  zero_mem' := Submodule.zero_mem (𝒜 g)
  add_mem' hx hy := Submodule.add_mem (𝒜 g) hx hy
  smul_mem' c _ hx := Submodule.smul_mem (𝒜 g) c hx

@[simp]
theorem mem_cornerGrading_iff {K ι A : Type*} [CommSemiring K] [Ring A] [Algebra K A]
    (𝒜 : ι → Submodule K A) {e : A} (he : IsIdempotentElem e)
    {g : ι} {x : he.Corner} :
    x ∈ cornerGrading 𝒜 he g ↔ x.1 ∈ 𝒜 g := Iff.rfl

/-- `SetLike.GradedOne` instance for `cornerGrading 𝒜 he` when `e ∈ 𝒜 0`. -/
instance instGradedOneCornerGrading {K ι A : Type*} [CommSemiring K] [AddMonoid ι] [Ring A]
    [Algebra K A] (𝒜 : ι → Submodule K A) {e : A}
    (he : IsIdempotentElem e) [Fact (e ∈ 𝒜 0)] :
    SetLike.GradedOne (cornerGrading 𝒜 he) where
  one_mem := Fact.out (p := e ∈ 𝒜 0)

/-- `SetLike.GradedMul` instance for `cornerGrading 𝒜 he`. -/
instance instGradedMulCornerGrading {K ι A : Type*} [CommSemiring K] [Add ι] [Ring A]
    [Algebra K A] (𝒜 : ι → Submodule K A) [SetLike.GradedMul 𝒜] {e : A}
    (he : IsIdempotentElem e) :
    SetLike.GradedMul (cornerGrading 𝒜 he) where
  mul_mem _ _ _ _ hx hy := SetLike.mul_mem_graded (A := 𝒜) hx hy

/-- `SetLike.GradedMonoid` instance for `cornerGrading 𝒜 he` when `e ∈ 𝒜 0`. -/
instance instGradedMonoidCornerGrading {K ι A : Type*} [CommSemiring K] [AddMonoid ι] [Ring A]
    [Algebra K A] (𝒜 : ι → Submodule K A) [SetLike.GradedMonoid 𝒜] {e : A}
    (he : IsIdempotentElem e) [Fact (e ∈ 𝒜 0)] :
    SetLike.GradedMonoid (cornerGrading 𝒜 he) := {}

/-- Degree-`g` compression homomorphism `𝒜 g →+ cornerGrading 𝒜 he g`. -/
def cornerPieceMap {K ι A : Type*} [CommSemiring K] [AddMonoid ι] [Ring A]
    [Algebra K A] (𝒜 : ι → Submodule K A) [SetLike.GradedMonoid 𝒜] {e : A}
    (he : IsIdempotentElem e) (he0 : e ∈ 𝒜 0) (g : ι) :
    𝒜 g →+ cornerGrading 𝒜 he g where
  toFun z := ⟨he.compress z.1, by
    change (he.compress z.1).1 ∈ 𝒜 g
    rw [IsIdempotentElem.val_compress]
    have h1 := SetLike.mul_mem_graded he0 z.2
    have h2 := SetLike.mul_mem_graded h1 he0
    rwa [zero_add, add_zero] at h2⟩
  map_zero' := Subtype.ext (Subtype.ext (by simp))
  map_add' _ _ := Subtype.ext (Subtype.ext (by simp))

/-- Degree-`g` decomposition component inside `he.Corner`, obtained by compressing the ambient
degree-`g` component of `x.1`. -/
noncomputable def cornerDecompose {K ι A : Type*} [CommSemiring K] [DecidableEq ι] [AddMonoid ι]
    [Ring A] [Algebra K A] (𝒜 : ι → Submodule K A) [GradedAlgebra 𝒜] {e : A}
    (he : IsIdempotentElem e) (he0 : e ∈ 𝒜 0) (x : he.Corner) :
    DirectSum ι (fun g ↦ cornerGrading 𝒜 he g) :=
  DirectSum.map (cornerPieceMap 𝒜 he he0) (DirectSum.decompose 𝒜 x.1)

private lemma coe_sum_cornerDecompose {K ι A : Type*} [CommSemiring K] [DecidableEq ι]
    [AddMonoid ι] [Ring A] [Algebra K A] (𝒜 : ι → Submodule K A) [GradedAlgebra 𝒜] {e : A}
    (he : IsIdempotentElem e) (he0 : e ∈ 𝒜 0)
    (y : DirectSum ι (fun g ↦ 𝒜 g)) :
    (DirectSum.coeAddMonoidHom (cornerGrading 𝒜 he)
      (DirectSum.map (cornerPieceMap 𝒜 he he0) y)).1 =
      e * DirectSum.coeAddMonoidHom 𝒜 y * e := by
  induction y using DirectSum.induction_on with
  | zero => simp
  | of g z =>
    rw [DirectSum.map_of, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
    change (he.compress z.1).1 = _
    exact IsIdempotentElem.val_compress he z.1
  | add a b ha hb =>
    rw [map_add, map_add, map_add]
    change (DirectSum.coeAddMonoidHom (cornerGrading 𝒜 he)
        (DirectSum.map (cornerPieceMap 𝒜 he he0) a)).1 +
      (DirectSum.coeAddMonoidHom (cornerGrading 𝒜 he)
        (DirectSum.map (cornerPieceMap 𝒜 he he0) b)).1 = _
    rw [ha, hb, mul_add, add_mul]

/-- `DirectSum.Decomposition` instance for `cornerGrading 𝒜 he` when `e ∈ 𝒜 0`. -/
noncomputable instance instDecompositionCornerGrading {K ι A : Type*} [CommSemiring K]
    [DecidableEq ι] [AddMonoid ι] [Ring A] [Algebra K A] (𝒜 : ι → Submodule K A)
    [GradedAlgebra 𝒜] {e : A} (he : IsIdempotentElem e) [Fact (e ∈ 𝒜 0)] :
    DirectSum.Decomposition (cornerGrading 𝒜 he) where
  decompose' := cornerDecompose 𝒜 he Fact.out
  left_inv x := by
    apply Subtype.ext
    unfold cornerDecompose
    rw [coe_sum_cornerDecompose]
    have hleft : DirectSum.coeAddMonoidHom 𝒜 (DirectSum.decompose 𝒜 x.1) = x.1 :=
      DirectSum.Decomposition.left_inv (ℳ := 𝒜) x.1
    rw [hleft, he.mul_corner_val, he.corner_val_mul]
  right_inv y := by
    induction y using DirectSum.induction_on with
    | zero =>
      rw [map_zero]
      unfold cornerDecompose
      rw [IsIdempotentElem.Corner.val_zero, DirectSum.decompose_zero, map_zero]
    | of g z =>
      rw [DirectSum.coeAddMonoidHom_of]
      unfold cornerDecompose
      have hz : z.1.1 ∈ 𝒜 g := z.2
      rw [DirectSum.decompose_of_mem 𝒜 hz, DirectSum.map_of]
      congr 1
      apply Subtype.ext
      exact he.compress_val z.1
    | add a b ha hb =>
      rw [map_add]
      have hadd : cornerDecompose 𝒜 he Fact.out
          (DirectSum.coeAddMonoidHom (cornerGrading 𝒜 he) a +
            DirectSum.coeAddMonoidHom (cornerGrading 𝒜 he) b) =
          cornerDecompose 𝒜 he Fact.out (DirectSum.coeAddMonoidHom (cornerGrading 𝒜 he) a) +
            cornerDecompose 𝒜 he Fact.out (DirectSum.coeAddMonoidHom (cornerGrading 𝒜 he) b) := by
        unfold cornerDecompose
        rw [IsIdempotentElem.Corner.val_add, DirectSum.decompose_add, map_add]
      rw [hadd, ha, hb]

/-- `GradedAlgebra` instance for `cornerGrading 𝒜 he` when `e ∈ 𝒜 0`. -/
noncomputable instance instGradedAlgebraCornerGrading {K ι A : Type*} [CommSemiring K]
    [DecidableEq ι] [AddMonoid ι] [Ring A] [Algebra K A] (𝒜 : ι → Submodule K A)
    [GradedAlgebra 𝒜] {e : A} (he : IsIdempotentElem e) [Fact (e ∈ 𝒜 0)] :
    GradedAlgebra (cornerGrading 𝒜 he) := {}

/-- The degree-`0` subalgebra of a graded division algebra is a division ring. -/
@[instance_reducible]
noncomputable def IsGradedDivision.instDivisionRingGradeZero {K G D : Type*} [CommRing K]
    [Group G] [DecidableEq G] [Ring D] [Algebra K D] {𝒟 : Additive G → Submodule K D}
    [GradedAlgebra 𝒟] (hdiv : IsGradedDivision 𝒟) : DivisionRing ↥(𝒟 0) := by
  classical
  have := hdiv.nontrivial
  let invFun : ↥(𝒟 0) → ↥(𝒟 0) := fun x ↦
    if hx : x = 0 then 0
    else
      let u : Dˣ := (hdiv.isUnit_of_mem_ne_zero x.2 (fun h0 ↦ hx (Subtype.ext h0))).unit
      have hu : (u : D) = x.1 := IsUnit.unit_spec _
      ⟨((u⁻¹ : Dˣ) : D), by
        have hinv := u.val_inv_mem_graded (𝒜 := 𝒟) (d := (0 : Additive G)) (hu ▸ x.2)
        simpa using hinv⟩
  exact
    { inv := invFun
      exists_pair_ne := ⟨0, 1, fun h ↦ one_ne_zero (congrArg Subtype.val h).symm⟩
      inv_zero := by
        change invFun 0 = 0
        exact dite_eq_left_iff.mpr (fun h ↦ absurd rfl h)
      mul_inv_cancel := fun x hx ↦ by
        let u : Dˣ := (hdiv.isUnit_of_mem_ne_zero x.2 (fun h0 ↦ hx (Subtype.ext h0))).unit
        have hu : (u : D) = x.1 := IsUnit.unit_spec _
        have hinv : (invFun x).1 = ((u⁻¹ : Dˣ) : D) := by
          dsimp only [invFun]
          split_ifs with h0
          · exact absurd h0 hx
          · rfl
        apply Subtype.ext
        change x.1 * (invFun x).1 = (1 : D)
        rw [hinv, ← hu]
        exact Units.mul_inv u
      nnqsmul := _
      qsmul := _ }

end CornerAndDivisionZero

/-! ### 2. Graded Wedderburn–Artin Theorem (arbitrary group `G`) -/

section GradedWedderburnArtin

universe u

variable {K G : Type*} {A : Type u} [Field K] [Group G] [DecidableEq G] [Ring A] [Algebra K A]
  {𝒜 : Additive G → Submodule K A} [GradedAlgebra 𝒜]

private lemma mem_biSup_finset_iff_exists_sum {ι : Type*} (s : Finset ι)
    (M : ι → Ideal A) (x : A) :
    x ∈ (⨆ i ∈ s, M i) ↔ ∃ f : ι → A, (∀ i ∈ s, f i ∈ M i) ∧ ∑ i ∈ s, f i = x := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    simp only [Finset.notMem_empty, iSup_false, iSup_bot, Ideal.mem_bot, IsEmpty.forall_iff,
      implies_true, Finset.sum_empty, true_and, exists_const, eq_comm]
  | @insert a s ha ih =>
    rw [Finset.iSup_insert, Submodule.mem_sup]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      obtain ⟨f, hf, hsum⟩ := (ih v).mp hv
      refine ⟨fun i ↦ if i = a then u else f i, fun i hi ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp hi with rfl | his
        · simpa using hu
        · have hne : i ≠ a := fun h ↦ ha (h ▸ his)
          simpa [hne] using hf i his
      · rw [Finset.sum_insert ha, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        congr 1
        rw [← hsum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
        simp [hne]
    · rintro ⟨f, hf, rfl⟩
      rw [Finset.sum_insert ha]
      refine ⟨f a, hf a (Finset.mem_insert_self a s), ∑ i ∈ s, f i, ?_, rfl⟩
      exact (ih _).mpr ⟨f, fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), rfl⟩

private lemma mem_iSup_fin_iff_exists_sum {n : ℕ} (M : Fin n → Ideal A) (x : A) :
    x ∈ (⨆ i : Fin n, M i) ↔ ∃ f : Fin n → A, (∀ i, f i ∈ M i) ∧ ∑ i : Fin n, f i = x := by
  have h : (⨆ i : Fin n, M i) = ⨆ i ∈ (Finset.univ : Finset (Fin n)), M i := by simp
  rw [h, mem_biSup_finset_iff_exists_sum]
  simp

private def IsHomogeneousLeftIdeal (𝒜 : Additive G → Submodule K A) [DirectSum.Decomposition 𝒜]
    (L : Ideal A) : Prop :=
  ∀ x ∈ L, ∀ g : Additive G, (DirectSum.decompose 𝒜 x g : A) ∈ L

private lemma decompose_mul_right_of_mem {g : Additive G} {w : A} (hw : w ∈ 𝒜 g) (x : A)
    (k : Additive G) :
    (DirectSum.decompose 𝒜 (x * w) (k + g) : A) =
      (DirectSum.decompose 𝒜 x k : A) * w := by
  classical
  have hexp : x * w = ∑ i ∈ (DirectSum.decompose 𝒜 x).support,
      (DirectSum.decompose 𝒜 x i : A) * w := by
    conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 x]
    rw [Finset.sum_mul]
  rw [hexp, DirectSum.decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum,
    Finset.sum_eq_single k]
  · by_cases hk : k ∈ (DirectSum.decompose 𝒜 x).support
    · exact DirectSum.decompose_of_mem_same 𝒜
        (SetLike.mul_mem_graded (DirectSum.decompose 𝒜 x k).2 hw)
    · rw [DFinsupp.notMem_support_iff.mp hk, ZeroMemClass.coe_zero, zero_mul]
      have h0 : (0 : A) ∈ 𝒜 (k + g) := Submodule.zero_mem _
      exact DirectSum.decompose_of_mem_same 𝒜 h0
  · intro i _ hik
    have hii : (DirectSum.decompose 𝒜 x i : A) * w ∈ 𝒜 (i + g) :=
      SetLike.mul_mem_graded (DirectSum.decompose 𝒜 x i).2 hw
    rw [DirectSum.decompose_of_mem_ne 𝒜 hii (fun h ↦ hik (add_right_cancel h))]
  · intro hk
    rw [DFinsupp.notMem_support_iff.mp hk, ZeroMemClass.coe_zero, zero_mul]
    rw [DirectSum.decompose_zero, DFinsupp.zero_apply, ZeroMemClass.coe_zero]

private lemma isHomogeneousLeftIdeal_span_singleton {g : Additive G} {a : A} (ha : a ∈ 𝒜 g) :
    IsHomogeneousLeftIdeal 𝒜 (Ideal.span {a}) := by
  intro x hx k
  rw [Ideal.mem_span_singleton'] at hx
  obtain ⟨r, rfl⟩ := hx
  classical
  have hexp : r * a = ∑ i ∈ (DirectSum.decompose 𝒜 r).support,
      (DirectSum.decompose 𝒜 r i : A) * a := by
    conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 r]
    rw [Finset.sum_mul]
  rw [hexp, DirectSum.decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
  refine Ideal.sum_mem _ fun i _ ↦ ?_
  have hij : (DirectSum.decompose 𝒜 r i : A) * a ∈ 𝒜 (i + g) :=
    SetLike.mul_mem_graded (DirectSum.decompose 𝒜 r i).2 ha
  by_cases hdeg : i + g = k
  · subst hdeg; rw [DirectSum.decompose_of_mem_same 𝒜 hij]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  · rw [DirectSum.decompose_of_mem_ne 𝒜 hij hdeg]
    exact Ideal.zero_mem _

private def mulRightIdeal (L : Ideal A) (w : A) : Ideal A where
  carrier := {x | ∃ y ∈ L, y * w = x}
  zero_mem' := ⟨0, L.zero_mem, zero_mul w⟩
  add_mem' := fun ⟨y₁, hy₁, h₁⟩ ⟨y₂, hy₂, h₂⟩ ↦
    ⟨y₁ + y₂, L.add_mem hy₁ hy₂, by rw [add_mul, h₁, h₂]⟩
  smul_mem' := fun c _ ⟨y, hy, h⟩ ↦
    ⟨c * y, L.mul_mem_left c hy, by rw [← h]; exact mul_assoc c y w⟩

private lemma mem_mulRightIdeal_iff {L : Ideal A} {w x : A} :
    x ∈ mulRightIdeal L w ↔ ∃ y ∈ L, y * w = x := Iff.rfl

private lemma mul_mem_mulRightIdeal {L : Ideal A} {y : A} (hy : y ∈ L) (w : A) :
    y * w ∈ mulRightIdeal L w := ⟨y, hy, rfl⟩

private lemma isHomogeneousLeftIdeal_mul_right {L : Ideal A} (hL : IsHomogeneousLeftIdeal 𝒜 L)
    {g : Additive G} {w : A} (hw : w ∈ 𝒜 g) :
    IsHomogeneousLeftIdeal 𝒜 (mulRightIdeal L w) := by
  intro x hx k
  obtain ⟨y, hy, rfl⟩ := mem_mulRightIdeal_iff.mp hx
  classical
  have hexp : y * w = ∑ i ∈ (DirectSum.decompose 𝒜 y).support,
      (DirectSum.decompose 𝒜 y i : A) * w := by
    conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 y]
    rw [Finset.sum_mul]
  rw [hexp, DirectSum.decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
  refine Ideal.sum_mem _ fun i _ ↦ ?_
  have hij : (DirectSum.decompose 𝒜 y i : A) * w ∈ 𝒜 (i + g) :=
    SetLike.mul_mem_graded (DirectSum.decompose 𝒜 y i).2 hw
  by_cases hdeg : i + g = k
  · subst hdeg; rw [DirectSum.decompose_of_mem_same 𝒜 hij]
    exact mul_mem_mulRightIdeal (hL y hy i) w
  · rw [DirectSum.decompose_of_mem_ne 𝒜 hij hdeg]
    exact Ideal.zero_mem _

private def comapMulRightIdeal (S : Ideal A) (w : A) : Ideal A where
  carrier := {x | x * w ∈ S}
  zero_mem' := by simp
  add_mem' := fun hx hy ↦ by simpa [add_mul] using S.add_mem hx hy
  smul_mem' := fun c _ hx ↦ by simpa [smul_eq_mul, mul_assoc] using S.mul_mem_left c hx

private lemma isHomogeneousLeftIdeal_comap_mulRight {L : Ideal A}
    (hL : IsHomogeneousLeftIdeal 𝒜 L) {g : Additive G} {w : A} (hw : w ∈ 𝒜 g)
    {S : Ideal A} (hS : IsHomogeneousLeftIdeal 𝒜 S) :
    IsHomogeneousLeftIdeal 𝒜 (L ⊓ comapMulRightIdeal S w) := by
  intro x ⟨hxL, hxS⟩ k
  refine ⟨hL x hxL k, ?_⟩
  change (DirectSum.decompose 𝒜 x k : A) * w ∈ S
  rw [← decompose_mul_right_of_mem hw x k]
  exact hS (x * w) hxS (k + g)

private lemma exists_nonzero_homogeneous_mem {L : Ideal A} (hL : IsHomogeneousLeftIdeal 𝒜 L)
    (hne : L ≠ ⊥) : ∃ (g : Additive G) (x : A), x ∈ L ∧ x ∈ 𝒜 g ∧ x ≠ 0 := by
  classical
  by_contra hnone
  push Not at hnone
  apply hne
  rw [eq_bot_iff]
  intro y hy
  rw [Ideal.mem_bot, ← DirectSum.sum_support_decompose 𝒜 y]
  refine Finset.sum_eq_zero fun g _ ↦ ?_
  exact hnone g _ (hL y hy g) (DirectSum.decompose 𝒜 y g).2

private lemma exists_minimal_homogeneousLeftIdeal [FiniteDimensional K A] (hgs : IsGradedSimple 𝒜) :
    ∃ L : Ideal A, L ≠ ⊥ ∧ IsHomogeneousLeftIdeal 𝒜 L ∧
      ∀ I : Ideal A, I ≠ ⊥ → IsHomogeneousLeftIdeal 𝒜 I → I ≤ L → I = L := by
  classical
  have := hgs.nontrivial
  let P : Ideal A → Prop := fun I ↦ I ≠ ⊥ ∧ IsHomogeneousLeftIdeal 𝒜 I
  have hex : ∃ n : ℕ, ∃ I : Ideal A, P I ∧ Module.finrank K (I.restrictScalars K) = n :=
    ⟨Module.finrank K ((⊤ : Ideal A).restrictScalars K), ⊤,
      ⟨top_ne_bot, fun _ _ _ ↦ trivial⟩, rfl⟩
  let n := Nat.find hex
  obtain ⟨L, ⟨hLne, hLhom⟩, hLdim⟩ := Nat.find_spec hex
  refine ⟨L, hLne, hLhom, fun I hIne hIhom hIL ↦ ?_⟩
  by_contra hne
  have hlt : I < L := lt_of_le_of_ne hIL hne
  have hfin : Module.finrank K (I.restrictScalars K) < Module.finrank K (L.restrictScalars K) :=
    Submodule.finrank_lt_finrank_of_lt (show I.restrictScalars K < L.restrictScalars K from hlt)
  rw [hLdim] at hfin
  exact Nat.find_min hex hfin ⟨I, ⟨hIne, hIhom⟩, rfl⟩

private lemma exists_minimal_homogeneous_idempotent [FiniteDimensional K A]
    (hgs : IsGradedSimple 𝒜) :
    ∃ (L : Ideal A) (e : A),
      L ≠ ⊥ ∧ IsHomogeneousLeftIdeal 𝒜 L ∧
      (∀ I : Ideal A, I ≠ ⊥ → IsHomogeneousLeftIdeal 𝒜 I → I ≤ L → I = L) ∧
      IsIdempotentElem e ∧ e ∈ L ∧ e ∈ 𝒜 0 ∧ e ≠ 0 ∧ Ideal.span {e} = L := by
  classical
  obtain ⟨L, hLne, hLhom, hLmin⟩ := exists_minimal_homogeneousLeftIdeal hgs
  obtain ⟨g, x, hxL, hxg, hxne⟩ := exists_nonzero_homogeneous_mem hLhom hLne
  have hspan : TwoSidedIdeal.span ({x} : Set A) = ⊤ :=
    hgs.twoSidedIdeal_span_singleton_eq_top hxg hxne
  have h1 : (1 : A) ∈ TwoSidedIdeal.span ({x} : Set A) := hspan ▸ TwoSidedIdeal.mem_top _
  have hmul : ∃ y ∈ L, ∃ (h : Additive G), y ∈ 𝒜 h ∧ ∃ z ∈ L, z * y ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hLL0 : ∀ z ∈ L, ∀ w ∈ L, z * w = 0 := by
      intro z hz w hw
      rw [← DirectSum.sum_support_decompose 𝒜 w, Finset.mul_sum]
      exact Finset.sum_eq_zero fun i _ ↦
        hnone (DirectSum.decompose 𝒜 w i : A) (hLhom w hw i) i
          (DirectSum.decompose 𝒜 w i).2 z hz
    have hann : ∀ a ∈ TwoSidedIdeal.span ({x} : Set A), ∀ u ∈ L, a * u = 0 := by
      intro a ha
      induction ha using TwoSidedIdeal.span_induction with
      | mem s hs =>
        rw [Set.mem_singleton_iff.mp hs]
        intro u hu
        exact hLL0 x hxL u hu
      | zero => intro u _; simp
      | add a b _ _ iha ihb =>
        intro u hu
        rw [add_mul, iha u hu, ihb u hu, add_zero]
      | neg a _ iha =>
        intro u hu
        rw [neg_mul, iha u hu, neg_zero]
      | left_absorb c a _ iha =>
        intro u hu
        rw [mul_assoc, iha u hu, mul_zero]
      | right_absorb c a _ iha =>
        intro u hu
        rw [mul_assoc]
        exact iha (c * u) (L.mul_mem_left c hu)
    have h1x : (1 : A) * x = 0 := hann 1 h1 x hxL
    rw [one_mul] at h1x
    exact hxne h1x
  obtain ⟨y, hyL, h, hyh, z₀, hz₀L, hz₀y⟩ := hmul
  let Ly : Ideal A := mulRightIdeal L y
  have hLy_hom : IsHomogeneousLeftIdeal 𝒜 Ly := isHomogeneousLeftIdeal_mul_right hLhom hyh
  have hLy_le : Ly ≤ L := by
    intro w hw
    obtain ⟨a, _, rfl⟩ := mem_mulRightIdeal_iff.mp hw
    exact L.mul_mem_left a hyL
  have hLy_ne : Ly ≠ ⊥ := by
    intro hbot
    have hmem : z₀ * y ∈ (⊥ : Ideal A) := hbot ▸ mul_mem_mulRightIdeal hz₀L y
    exact hz₀y (Ideal.mem_bot.mp hmem)
  have hLy_eq : Ly = L := hLmin Ly hLy_ne hLy_hom hLy_le
  have hy_in_Ly : y ∈ Ly := hLy_eq ▸ hyL
  obtain ⟨e', he'L, he'y⟩ := mem_mulRightIdeal_iff.mp hy_in_Ly
  let e : A := (DirectSum.decompose 𝒜 e' 0 : A)
  have heL : e ∈ L := hLhom e' he'L 0
  have he0 : e ∈ 𝒜 0 := (DirectSum.decompose 𝒜 e' 0).2
  have hey : e * y = y := by
    have hy' : (DirectSum.decompose 𝒜 (e' * y) (0 + h) : A) = y := by
      rw [he'y, zero_add, DirectSum.decompose_of_mem_same 𝒜 hyh]
    have hcomp := decompose_mul_right_of_mem hyh e' 0
    exact hcomp.symm.trans hy'
  let K : Ideal A := L ⊓ comapMulRightIdeal (⊥ : Ideal A) y
  have hK_hom : IsHomogeneousLeftIdeal 𝒜 K :=
    isHomogeneousLeftIdeal_comap_mulRight hLhom hyh (fun x hx k ↦ by
      rw [Ideal.mem_bot.mp hx, DirectSum.decompose_zero, DFinsupp.zero_apply, ZeroMemClass.coe_zero]
      exact Ideal.zero_mem _)
  have hK_ne_top : K ≠ L := by
    intro hKL
    have heK : e ∈ K := hKL ▸ heL
    have : e * y = 0 := Ideal.mem_bot.mp heK.2
    rw [hey] at this
    exact hz₀y (by rw [this, mul_zero])
  have hK_bot : K = ⊥ := by
    by_contra hKne
    exact hK_ne_top (hLmin K hKne hK_hom inf_le_left)
  have he_idem : IsIdempotentElem e := by
    have hmem : e * e - e ∈ K := by
      refine ⟨L.sub_mem (L.mul_mem_left e heL) heL, ?_⟩
      change (e * e - e) * y = 0
      rw [sub_mul, mul_assoc, hey, hey, sub_self]
    rw [hK_bot, Ideal.mem_bot, sub_eq_zero] at hmem
    exact hmem
  have he_ne : e ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hey
    exact hz₀y (by rw [← hey, mul_zero])
  have hspan_e : Ideal.span ({e} : Set A) = L := by
    refine hLmin _ ?_ (isHomogeneousLeftIdeal_span_singleton he0) ?_
    · intro hbot
      exact he_ne (Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span rfl))
    · rw [Ideal.span_le, Set.singleton_subset_iff]; exact heL
  exact ⟨L, e, hLne, hLhom, hLmin, he_idem, heL, he0, he_ne, hspan_e⟩

private lemma isGradedDivision_corner
    {L : Ideal A} (hLmin : ∀ I : Ideal A, I ≠ ⊥ → IsHomogeneousLeftIdeal 𝒜 I → I ≤ L → I = L)
    {e : A} (he : IsIdempotentElem e) (heL : e ∈ L) [Fact (e ∈ 𝒜 0)] (hene : e ≠ 0)
    (hspan : Ideal.span ({e} : Set A) = L) :
    IsGradedDivision (cornerGrading 𝒜 he) := by
  have he0 : e ∈ 𝒜 0 := Fact.out
  refine ⟨⟨1, 0, fun h ↦ hene (congrArg Subtype.val h)⟩, fun {g x} hxg hxne ↦ ?_⟩
  have hxL : x.1 ∈ L := by
    rw [← hspan, Ideal.mem_span_singleton']
    exact ⟨x.1, he.corner_val_mul x⟩
  have hspan_x : Ideal.span ({x.1} : Set A) = L := by
    refine hLmin _ ?_ (isHomogeneousLeftIdeal_span_singleton hxg)
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxL))
    intro hbot
    exact hxne (Subtype.ext (Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span rfl)))
  have he_in_x : e ∈ Ideal.span ({x.1} : Set A) := hspan_x ▸ heL
  rw [Ideal.mem_span_singleton'] at he_in_x
  obtain ⟨r, hr⟩ := he_in_x
  let r' : A := (DirectSum.decompose 𝒜 r (-g) : A)
  have hr' : r' ∈ 𝒜 (-g) := (DirectSum.decompose 𝒜 r (-g)).2
  have hr'x : r' * x.1 = e := by
    have hr0 : (DirectSum.decompose 𝒜 (r * x.1) (-g + g) : A) = e := by
      rw [hr, neg_add_cancel, DirectSum.decompose_of_mem_same 𝒜 he0]
    exact (decompose_mul_right_of_mem ((mem_cornerGrading_iff _ _).mp hxg) r (-g)).symm.trans hr0
  let y : he.Corner := he.compress r'
  have hyg : y ∈ cornerGrading 𝒜 he (-g) := by
    rw [mem_cornerGrading_iff, IsIdempotentElem.val_compress]
    have h1 := SetLike.mul_mem_graded he0 hr'
    have h2 := SetLike.mul_mem_graded h1 he0
    rwa [zero_add, add_zero] at h2
  have hyx : y * x = 1 := by
    apply Subtype.ext
    rw [IsIdempotentElem.Corner.val_mul, IsIdempotentElem.val_compress,
      IsIdempotentElem.Corner.val_one]
    calc e * r' * e * x.1 = e * r' * (e * x.1) := by rw [mul_assoc]
      _ = e * r' * x.1 := by rw [he.mul_corner_val]
      _ = e * (r' * x.1) := by rw [mul_assoc]
      _ = e * e := by rw [hr'x]
      _ = e := he.eq
  have hyne : y ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hyx
    exact hene (congrArg Subtype.val hyx).symm
  have hyL : y.1 ∈ L := by
    rw [← hspan, Ideal.mem_span_singleton']
    exact ⟨y.1, he.corner_val_mul y⟩
  have hspan_y : Ideal.span ({y.1} : Set A) = L := by
    refine hLmin _ ?_ (isHomogeneousLeftIdeal_span_singleton hyg)
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hyL))
    intro hbot
    exact hyne (Subtype.ext (Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span rfl)))
  have he_in_y : e ∈ Ideal.span ({y.1} : Set A) := hspan_y ▸ heL
  rw [Ideal.mem_span_singleton'] at he_in_y
  obtain ⟨s, hs⟩ := he_in_y
  let s' : A := (DirectSum.decompose 𝒜 s g : A)
  have hs'y : s' * y.1 = e := by
    have hs0 : (DirectSum.decompose 𝒜 (s * y.1) (g + -g) : A) = e := by
      rw [hs, add_neg_cancel, DirectSum.decompose_of_mem_same 𝒜 he0]
    exact (decompose_mul_right_of_mem ((mem_cornerGrading_iff _ _).mp hyg) s g).symm.trans hs0
  let z : he.Corner := he.compress s'
  have hzy : z * y = 1 := by
    apply Subtype.ext
    rw [IsIdempotentElem.Corner.val_mul, IsIdempotentElem.val_compress,
      IsIdempotentElem.Corner.val_one]
    calc e * s' * e * y.1 = e * s' * (e * y.1) := by rw [mul_assoc]
      _ = e * s' * y.1 := by rw [he.mul_corner_val]
      _ = e * (s' * y.1) := by rw [mul_assoc]
      _ = e * e := by rw [hs'y]
      _ = e := he.eq
  have hzx : z = x := by
    calc z = z * 1 := (mul_one z).symm
      _ = z * (y * x) := by rw [hyx]
      _ = (z * y) * x := (mul_assoc z y x).symm
      _ = 1 * x := by rw [hzy]
      _ = x := one_mul x
  exact ⟨⟨x, y, by rw [← hzx, hzy], hyx⟩, rfl⟩

/-- **Graded Wedderburn–Artin Theorem (matrix form)**: every finite-dimensional `G`-graded simple
`K`-algebra `(A, 𝒜)` over a field `K` and group `G` is graded-isomorphic to `matrixGrading 𝒟 γ`
for some `0 < t`, finite-dimensional `G`-graded division `K`-algebra `(D, 𝒟)`, and degree tuple
`γ : Fin t → G`. -/
theorem exists_gradedAlgEquiv_matrixGrading [FiniteDimensional K A] (hgs : IsGradedSimple 𝒜) :
    ∃ (t : ℕ) (_ : 0 < t) (D : Type u) (_ : Ring D) (_ : Algebra K D) (_ : FiniteDimensional K D)
      (𝒟 : Additive G → Submodule K D) (_ : GradedAlgebra 𝒟) (_ : IsGradedDivision 𝒟)
      (γ : Fin t → G), Nonempty (𝒜 ≃ₐᵍ[K] matrixGrading 𝒟 γ) := by
  classical
  have := hgs.nontrivial
  obtain ⟨L, e, _, hLhom, hLmin, he, heL, he0, hene, hspan⟩ :=
    exists_minimal_homogeneous_idempotent hgs
  have : Fact (e ∈ 𝒜 0) := ⟨he0⟩
  have hdiv : IsGradedDivision (cornerGrading 𝒜 he) :=
    isGradedDivision_corner hLmin he heL hene hspan
  have hspan_tw : TwoSidedIdeal.span ({e} : Set A) = ⊤ :=
    hgs.twoSidedIdeal_span_singleton_eq_top he0 hene
  have h1_tw : (1 : A) ∈ TwoSidedIdeal.span ({e} : Set A) := hspan_tw ▸ TwoSidedIdeal.mem_top _
  have hex_fin : ∃ (m : ℕ) (w : Fin m → A) (δ : Fin m → Additive G),
      (∀ q, w q ∈ 𝒜 (δ q)) ∧ (∀ q, e * w q = w q) ∧
      (1 : A) ∈ ⨆ q : Fin m, mulRightIdeal L (w q) := by
    have hgen : ∀ a ∈ TwoSidedIdeal.span ({e} : Set A),
        ∃ (m : ℕ) (w : Fin m → A) (δ : Fin m → Additive G),
          (∀ q, w q ∈ 𝒜 (δ q)) ∧ (∀ q, e * w q = w q) ∧
          a ∈ ⨆ q : Fin m, mulRightIdeal L (w q) := by
      intro a ha
      induction ha using TwoSidedIdeal.span_induction with
      | mem s hs =>
        rw [Set.mem_singleton_iff.mp hs]
        refine ⟨1, fun _ ↦ e, fun _ ↦ 0, fun _ ↦ he0, fun _ ↦ he.eq, ?_⟩
        rw [iSup_unique]
        exact ⟨e, heL, he.eq⟩
      | zero =>
        refine ⟨0, Fin.elim0, Fin.elim0, fun q ↦ q.elim0, fun q ↦ q.elim0, ?_⟩
        exact Submodule.zero_mem _
      | add a b _ _ iha ihb =>
        obtain ⟨ma, wa, δa, hwa, hewa, ha⟩ := iha
        obtain ⟨mb, wb, δb, hwb, hewb, hb⟩ := ihb
        refine ⟨ma + mb, Fin.append wa wb, Fin.append δa δb, fun q ↦ ?_, fun q ↦ ?_, ?_⟩
        · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) q
          · simpa [Fin.append_left] using hwa i
          · simpa [Fin.append_right] using hwb j
        · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) q
          · simpa [Fin.append_left] using hewa i
          · simpa [Fin.append_right] using hewb j
        · have hle1 : (⨆ i : Fin ma, mulRightIdeal L (wa i)) ≤
              ⨆ q : Fin (ma + mb), mulRightIdeal L (Fin.append wa wb q) :=
            iSup_le fun i ↦ le_iSup_of_le (Fin.castAdd mb i) (by simp [Fin.append_left])
          have hle2 : (⨆ j : Fin mb, mulRightIdeal L (wb j)) ≤
              ⨆ q : Fin (ma + mb), mulRightIdeal L (Fin.append wa wb q) :=
            iSup_le fun j ↦ le_iSup_of_le (Fin.natAdd ma j) (by simp [Fin.append_right])
          exact Submodule.add_mem _ (hle1 ha) (hle2 hb)
      | neg a _ iha =>
        obtain ⟨m, w, δ, hw, hew, ha⟩ := iha
        exact ⟨m, w, δ, hw, hew, Submodule.neg_mem _ ha⟩
      | left_absorb c a _ iha =>
        obtain ⟨m, w, δ, hw, hew, ha⟩ := iha
        exact ⟨m, w, δ, hw, hew, Ideal.mul_mem_left _ c ha⟩
      | right_absorb c a _ iha =>
        obtain ⟨m, w, δ, hw, hew, ha⟩ := iha
        let supp := (DirectSum.decompose 𝒜 c).support
        let n := supp.card
        let e_supp := supp.equivFin
        refine ⟨m * n, fun q ↦ w (finProdFinEquiv.symm q).1 *
            (DirectSum.decompose 𝒜 c (e_supp.symm (finProdFinEquiv.symm q).2).1 : A),
          fun q ↦ δ (finProdFinEquiv.symm q).1 +
            (e_supp.symm (finProdFinEquiv.symm q).2).1, fun q ↦ ?_, fun q ↦ ?_, ?_⟩
        · exact SetLike.mul_mem_graded (hw _) (DirectSum.decompose 𝒜 c _).2
        · rw [← mul_assoc, hew _]
        · have hc : c = ∑ j : Fin n,
              (DirectSum.decompose 𝒜 c (e_supp.symm j).1 : A) := by
            conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 c]
            rw [← Finset.sum_coe_sort supp]
            exact (Equiv.sum_comp e_supp.symm (fun s ↦ (DirectSum.decompose 𝒜 c s.1 : A))).symm
          have hac : a * c = ∑ j : Fin n,
              a * (DirectSum.decompose 𝒜 c (e_supp.symm j).1 : A) := by
            conv_lhs => rw [hc]
            rw [Finset.mul_sum]
          rw [hac]
          refine Submodule.sum_mem _ fun j _ ↦ ?_
          let cj : A := (DirectSum.decompose 𝒜 c (e_supp.symm j).1 : A)
          obtain ⟨f, hf_mem, hf_sum⟩ := (mem_iSup_fin_iff_exists_sum _ a).mp ha
          have hfac : a * cj = ∑ i : Fin m, f i * cj := by
            rw [← hf_sum, Finset.sum_mul]
          rw [hfac]
          refine Ideal.sum_mem _ fun i _ ↦ ?_
          obtain ⟨y, hyL, hyi⟩ := mem_mulRightIdeal_iff.mp (hf_mem i)
          refine (le_iSup (fun q : Fin (m * n) ↦ mulRightIdeal L
            (w (finProdFinEquiv.symm q).1 *
              (DirectSum.decompose 𝒜 c (e_supp.symm (finProdFinEquiv.symm q).2).1 : A)))
            (finProdFinEquiv (i, j))) ?_
          rw [mem_mulRightIdeal_iff]
          refine ⟨y, hyL, ?_⟩
          rw [Equiv.symm_apply_apply]
          simp [cj, ← mul_assoc, hyi]
    exact hgen 1 h1_tw
  obtain ⟨m, w, δ, hw, hew, h1_sup⟩ := hex_fin
  have hLw_min : ∀ {δ' : Additive G} {w' : A}, w' ∈ 𝒜 δ' → e * w' = w' → w' ≠ 0 →
      ∀ (S : Ideal A), IsHomogeneousLeftIdeal 𝒜 S →
        mulRightIdeal L w' ≤ S ∨ Disjoint (mulRightIdeal L w') S := by
    intro δ' w' hw' _ _ S hS
    let J : Ideal A := L ⊓ comapMulRightIdeal S w'
    have hJ_hom : IsHomogeneousLeftIdeal 𝒜 J :=
      isHomogeneousLeftIdeal_comap_mulRight hLhom hw' hS
    by_cases hJe : J = ⊥
    · right
      rw [disjoint_iff]
      apply eq_bot_iff.mpr
      intro x hx
      rw [Ideal.mem_inf] at hx
      obtain ⟨⟨a, haL, rfl⟩, haS⟩ := And.imp_left mem_mulRightIdeal_iff.mp hx
      have haJ : a ∈ J := ⟨haL, haS⟩
      rw [hJe, Ideal.mem_bot] at haJ
      rw [haJ, zero_mul, Ideal.mem_bot]
    · left
      have hJL : J = L := hLmin J hJe hJ_hom inf_le_left
      intro x hx
      obtain ⟨a, haL, rfl⟩ := mem_mulRightIdeal_iff.mp hx
      exact (hJL ▸ haL).2
  let Q (n : ℕ) : Prop := ∃ S : Finset (Fin m), (∀ q ∈ S, w q ≠ 0) ∧
    S.SupIndep (fun q ↦ mulRightIdeal L (w q)) ∧ S.card = n
  have hQ0 : Q 0 := ⟨∅, fun _ h ↦ absurd h (Finset.notMem_empty _), Finset.supIndep_empty _, rfl⟩
  let maxCard := Nat.findGreatest Q m
  have hQ_max : Q maxCard := Nat.findGreatest_spec (m := 0) (Nat.zero_le m) hQ0
  obtain ⟨S, hSw, hSind, hScard⟩ := hQ_max
  let M_sup : Ideal A := ⨆ q ∈ S, mulRightIdeal L (w q)
  have hM_hom : IsHomogeneousLeftIdeal 𝒜 M_sup := by
    intro x hx k
    have hsub : ∀ (T : Finset (Fin m)), (∀ q ∈ T, w q ∈ 𝒜 (δ q)) →
        ∀ z ∈ ⨆ q ∈ T, mulRightIdeal L (w q),
          (DirectSum.decompose 𝒜 z k : A) ∈ ⨆ q ∈ T, mulRightIdeal L (w q) := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro _ z hz
        simp only [Finset.notMem_empty, iSup_false, iSup_bot, Ideal.mem_bot] at hz ⊢
        rw [hz, DirectSum.decompose_zero, DFinsupp.zero_apply, ZeroMemClass.coe_zero]
      | @insert a T _ ih =>
        intro hwT z hz
        rw [Finset.iSup_insert] at hz ⊢
        rw [Submodule.mem_sup] at hz
        obtain ⟨u, hu, v, hv, rfl⟩ := hz
        rw [DirectSum.decompose_add, DFinsupp.add_apply, AddMemClass.coe_add]
        refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
        · exact isHomogeneousLeftIdeal_mul_right hLhom (hwT a (Finset.mem_insert_self _ _)) u hu k
        · exact ih (fun q hq ↦ hwT q (Finset.mem_insert_of_mem hq)) v hv
    exact hsub S (fun q _ ↦ hw q) x hx
  have h_le_M : ∀ q : Fin m, mulRightIdeal L (w q) ≤ M_sup := by
    intro q
    by_cases hqw : w q = 0
    · intro x hx
      obtain ⟨a, _, rfl⟩ := mem_mulRightIdeal_iff.mp hx
      rw [hqw, mul_zero]
      exact Submodule.zero_mem _
    · rcases hLw_min (hw q) (hew q) hqw M_sup hM_hom with hle | hdisj
      · exact hle
      · exfalso
        have hqnot : q ∉ S := by
          intro hqS
          have hle : mulRightIdeal L (w q) ≤ M_sup :=
            le_biSup (fun i ↦ mulRightIdeal L (w i)) hqS
          have hbot := hdisj.eq_bot_of_le hle
          have hmem : e * w q ∈ mulRightIdeal L (w q) := mul_mem_mulRightIdeal heL (w q)
          rw [hbot, Ideal.mem_bot, hew q] at hmem
          exact hqw hmem
        have hsup_eq : S.sup (fun i ↦ mulRightIdeal L (w i)) = M_sup :=
          Finset.sup_eq_iSup S (fun i ↦ mulRightIdeal L (w i))
        have hind' : (insert q S).SupIndep (fun i ↦ mulRightIdeal L (w i)) :=
          hSind.insert (by rw [hsup_eq]; exact hdisj)
        have hQ' : Q (insert q S).card := ⟨insert q S, fun r hr ↦ by
          rcases Finset.mem_insert.mp hr with rfl | hrS
          · exact hqw
          · exact hSw r hrS, hind', rfl⟩
        have hgt : maxCard < (insert q S).card := by
          rw [Finset.card_insert_of_notMem hqnot, hScard]
          exact Nat.lt_succ_self _
        have hle_m : (insert q S).card ≤ m :=
          (insert q S).card_le_univ.trans_eq (Fintype.card_fin m)
        exact (Nat.findGreatest_eq_iff.mp (rfl : maxCard = Nat.findGreatest Q m)).2.2 hgt hle_m hQ'
  have hM_top : M_sup = ⊤ :=
    Ideal.eq_top_of_isUnit_mem M_sup ((iSup_le h_le_M) h1_sup) isUnit_one
  -- Index `S` by `Fin t` and extract homogeneous dual vectors `z : Fin t → L`.
  let t := S.card
  let eS : Fin t ≃ S := (S.equivFin).symm
  let y : Fin t → A := fun k ↦ w (eS k).1
  let γ : Fin t → G := fun k ↦ (Additive.toMul (δ (eS k).1))⁻¹
  have hy_mem : ∀ k : Fin t, y k ∈ 𝒜 (Additive.ofMul (γ k)⁻¹) := fun k ↦ by
    simpa [y, γ, inv_inv] using hw (eS k).1
  have hey_eq : ∀ k : Fin t, e * y k = y k := fun k ↦ hew (eS k).1
  have hy_ne : ∀ k : Fin t, y k ≠ 0 := fun k ↦ hSw (eS k).1 (eS k).2
  have hL_indep : iSupIndep (fun k : Fin t ↦ mulRightIdeal L (y k)) := by
    have h1 : iSupIndep (fun i : S ↦ mulRightIdeal L (w i.1)) :=
      iSupIndep_comp_coe_iff_supIndep.mpr hSind
    have h2 : iSupIndep ((fun i : S ↦ mulRightIdeal L (w i.1)) ∘ eS) :=
      h1.comp eS.injective
    exact h2
  have hL_sup : (⨆ k : Fin t, mulRightIdeal L (y k)) = ⊤ := by
    have h1 : (⨆ k : Fin t, mulRightIdeal L (y k)) =
        ⨆ i : S, mulRightIdeal L (w i.1) :=
      eS.iSup_comp (g := fun i : S ↦ mulRightIdeal L (w i.1))
    have h2 : (⨆ i : S, mulRightIdeal L (w i.1)) = M_sup := by
      simp only [M_sup, iSup_subtype']
    exact (h1.trans h2).trans hM_top
  have ht_pos : 0 < t := by
    by_contra ht0
    have h0 : t = 0 := Nat.eq_zero_of_not_pos ht0
    have hbot : (⨆ k : Fin t, mulRightIdeal L (y k)) = ⊥ := by
      refine eq_bot_iff.mpr (iSup_le fun k ↦ ?_)
      exact absurd (lt_of_lt_of_eq k.isLt h0) (Nat.not_lt_zero _)
    rw [hL_sup] at hbot
    exact one_ne_zero (Ideal.mem_bot.mp (hbot ▸ Submodule.mem_top))
  have h1_mem_sup : (1 : A) ∈ ⨆ k : Fin t, mulRightIdeal L (y k) :=
    hL_sup ▸ Submodule.mem_top
  obtain ⟨f', hf'_mem, hf'_sum⟩ := (mem_iSup_fin_iff_exists_sum _ 1).mp h1_mem_sup
  have hz'_ex : ∀ k : Fin t, ∃ a : A, a ∈ L ∧ a * y k = f' k := fun k ↦
    mem_mulRightIdeal_iff.mp (hf'_mem k)
  choose z' hz'L hz'mul using hz'_ex
  have h1_z' : ∑ k : Fin t, z' k * y k = 1 := by
    simpa [hz'mul] using hf'_sum
  -- Take degree-`γ k` component of `z' k` to get homogeneous `z k ∈ L ∩ 𝒜 (ofMul (γ k))`.
  let z : Fin t → A := fun k ↦ (DirectSum.decompose 𝒜 (z' k) (Additive.ofMul (γ k)) : A)
  have hzL : ∀ k : Fin t, z k ∈ L := fun k ↦ hLhom (z' k) (hz'L k) _
  have hz_mem : ∀ k : Fin t, z k ∈ 𝒜 (Additive.ofMul (γ k)) := fun k ↦
    (DirectSum.decompose 𝒜 (z' k) (Additive.ofMul (γ k))).2
  have h1_z : ∑ k : Fin t, z k * y k = 1 := by
    have hcomp : (DirectSum.decompose 𝒜 (1 : A) 0 : A) =
        ∑ k : Fin t, z k * y k := by
      conv_lhs => rw [← h1_z']
      rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hdeg0 : Additive.ofMul (γ k) + Additive.ofMul (γ k)⁻¹ = 0 := by
        rw [← ofMul_mul, mul_inv_cancel]; rfl
      have hmul := decompose_mul_right_of_mem (hy_mem k) (z' k) (Additive.ofMul (γ k))
      rwa [hdeg0] at hmul
    rw [DirectSum.decompose_of_mem_same 𝒜 (SetLike.one_mem_graded 𝒜)] at hcomp
    exact hcomp.symm
  have hz_right_e : ∀ k : Fin t, z k * e = z k := fun k ↦ by
    have hmem := hzL k
    rw [← hspan, Ideal.mem_span_singleton'] at hmem
    obtain ⟨a, ha⟩ := hmem
    rw [← ha, mul_assoc, he.eq]
  have hy_mul_z : ∀ j k : Fin t, y j * z k = if j = k then e else 0 := by
    intro j k
    have hyj : y j = ∑ l : Fin t, (y j * z l) * y l := by
      calc y j = y j * 1 := (mul_one _).symm
        _ = y j * ∑ l : Fin t, z l * y l := by rw [h1_z]
        _ = ∑ l : Fin t, (y j * z l) * y l := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ (mul_assoc _ _ _).symm
    have hyj_in : y j ∈ mulRightIdeal L (y j) := ⟨e, heL, hey_eq j⟩
    have hcoeff : ∀ l : Fin t, (y j * z l) * y l ∈ mulRightIdeal L (y l) := fun l ↦
      ⟨y j * z l, L.mul_mem_left (y j) (hzL l), rfl⟩
    have hk_eq : (if k = j then y j else 0) = (y j * z k) * y k := by
      let g_fn : Fin t → A := fun l ↦ (if l = j then y j else 0) - (y j * z l) * y l
      have hsum0 : ∑ l : Fin t, g_fn l = 0 := by
        simp only [g_fn, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [← hyj, sub_self]
      have hmem0 : ∀ l : Fin t, g_fn l ∈ mulRightIdeal L (y l) := fun l ↦ by
        by_cases hlj : l = j
        · subst hlj; simp only [g_fn, ↓reduceIte]; exact Submodule.sub_mem _ hyj_in (hcoeff l)
        · simp only [g_fn, hlj, ↓reduceIte, zero_sub]; exact Submodule.neg_mem _ (hcoeff l)
      have hmem_other : g_fn k ∈ ⨆ (l : Fin t) (_ : l ≠ k), mulRightIdeal L (y l) := by
        have hneg : g_fn k = -∑ l ∈ Finset.univ.erase k, g_fn l := by
          apply eq_neg_of_add_eq_zero_left
          rw [Finset.add_sum_erase _ _ (Finset.mem_univ k)]
          exact hsum0
        rw [hneg]
        refine Submodule.neg_mem _ (Submodule.sum_mem _ fun l hl ↦ ?_)
        have hlk : l ≠ k := (Finset.mem_erase.mp hl).1
        have hle : mulRightIdeal L (y l) ≤ ⨆ (l' : Fin t) (_ : l' ≠ k), mulRightIdeal L (y l') :=
          le_iSup_of_le l (le_iSup_of_le hlk le_rfl)
        exact hle (hmem0 l)
      have hdisj := hL_indep k
      have hbot : g_fn k ∈ (⊥ : Ideal A) :=
        (disjoint_iff.mp hdisj) ▸ Submodule.mem_inf.mpr ⟨hmem0 k, hmem_other⟩
      exact sub_eq_zero.mp (Ideal.mem_bot.mp hbot)
    let diff : A := y j * z k - if j = k then e else 0
    have hdiffL : diff ∈ L := by
      refine L.sub_mem (L.mul_mem_left (y j) (hzL k)) ?_
      split_ifs
      · exact heL
      · exact L.zero_mem
    have hdiff_mul : diff * y k = 0 := by
      rw [sub_mul, ← hk_eq]
      by_cases hjk : j = k
      · subst hjk; simp [hey_eq j]
      · simp [hjk, Ne.symm hjk]
    let Kk : Ideal A := L ⊓ comapMulRightIdeal (⊥ : Ideal A) (y k)
    have hKk_hom : IsHomogeneousLeftIdeal 𝒜 Kk :=
      isHomogeneousLeftIdeal_comap_mulRight hLhom (hy_mem k) (fun x hx d ↦ by
        rw [Ideal.mem_bot.mp hx, DirectSum.decompose_zero, DFinsupp.zero_apply,
          ZeroMemClass.coe_zero]
        exact Ideal.zero_mem _)
    have hKk_ne_L : Kk ≠ L := by
      intro hKL
      have heK : e ∈ Kk := hKL ▸ heL
      have : e * y k = 0 := Ideal.mem_bot.mp heK.2
      rw [hey_eq k] at this
      exact hy_ne k this
    have hKk_bot : Kk = ⊥ := by
      by_contra hne
      exact hKk_ne_L (hLmin Kk hne hKk_hom inf_le_left)
    have hdiffK : diff ∈ Kk := ⟨hdiffL, Ideal.mem_bot.mpr hdiff_mul⟩
    rw [hKk_bot, Ideal.mem_bot] at hdiffK
    exact sub_eq_zero.mp hdiffK
  -- Build the graded `K`-algebra isomorphism `A ≃ₐᵍ[K] matrixGrading (cornerGrading 𝒜 he) γ`.
  let 𝒟 := cornerGrading 𝒜 he
  let Φ : A →ₐ[K] Matrix (Fin t) (Fin t) he.Corner :=
    { toFun := fun a i j ↦ he.compress (y i * a * z j)
      map_one' := by
        ext i j
        apply Subtype.ext
        rw [Matrix.one_apply, mul_one, IsIdempotentElem.val_compress, hy_mul_z i j]
        by_cases hij : i = j
        · subst hij; simp [he.eq]
        · simp [hij]
      map_mul' := fun a b ↦ by
        ext i j
        apply Subtype.ext
        have hsum_val :
            (∑ k : Fin t, he.compress (y i * a * z k) * he.compress (y k * b * z j)).1 =
              ∑ k : Fin t, (he.compress (y i * a * z k) * he.compress (y k * b * z j)).1 := by
          let fAdd : he.Corner →+ A :=
            { toFun := Subtype.val
              map_zero' := rfl
              map_add' := fun _ _ ↦ rfl }
          exact map_sum fAdd _ Finset.univ
        change (he.compress (y i * (a * b) * z j)).1 =
          (∑ k : Fin t, he.compress (y i * a * z k) * he.compress (y k * b * z j)).1
        rw [hsum_val, IsIdempotentElem.val_compress]
        have hterm : ∀ k : Fin t,
            (he.compress (y i * a * z k) * he.compress (y k * b * z j)).1 =
              e * (y i * a) * (z k * y k) * (b * z j * e) := fun k ↦ by
          rw [IsIdempotentElem.Corner.val_mul, IsIdempotentElem.val_compress,
            IsIdempotentElem.val_compress]
          calc e * (y i * a * z k) * e * (e * (y k * b * z j) * e)
              = e * (y i * a) * (z k * e) * ((e * y k) * (b * z j * e)) := by simp only [mul_assoc]
            _ = e * (y i * a) * z k * (y k * (b * z j * e)) := by rw [hz_right_e k, hey_eq k]
            _ = e * (y i * a) * (z k * y k) * (b * z j * e) := by simp only [mul_assoc]
        simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, h1_z, mul_one]
        simp only [mul_assoc]
      map_zero' := by ext i j; simp
      map_add' := fun a b ↦ by
        ext i j
        apply Subtype.ext
        change (he.compress (y i * (a + b) * z j)).1 =
          (he.compress (y i * a * z j)).1 + (he.compress (y i * b * z j)).1
        simp only [IsIdempotentElem.val_compress, mul_add, add_mul]
      commutes' := fun c ↦ by
        ext i j
        apply Subtype.ext
        change (he.compress (y i * algebraMap K A c * z j)).1 =
          (algebraMap K (Matrix (Fin t) (Fin t) he.Corner) c i j).1
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply,
          Matrix.one_apply, mul_smul_comm, smul_mul_assoc, mul_one, IsIdempotentElem.val_compress,
          hy_mul_z i j]
        by_cases hij : i = j
        · subst hij
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
            ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), IsIdempotentElem.Corner.val_smul,
            IsIdempotentElem.Corner.val_one, mul_smul_comm, smul_mul_assoc, he.eq, he.eq]
        · simp [hij] }
  let Ψ : Matrix (Fin t) (Fin t) he.Corner → A :=
    fun M ↦ ∑ i : Fin t, ∑ j : Fin t, z i * (M i j).1 * y j
  have hΨΦ : ∀ a : A, Ψ (Φ a) = a := fun a ↦ by
    have hsimp : ∀ i j : Fin t,
        z i * (Φ a i j).1 * y j = (z i * y i) * a * (z j * y j) :=
      fun i j ↦ by
        change z i * (he.compress (y i * a * z j)).1 * y j = (z i * y i) * a * (z j * y j)
        rw [IsIdempotentElem.val_compress]
        calc z i * (e * (y i * a * z j) * e) * y j
            = (z i * e) * y i * a * (z j * e) * y j := by simp only [mul_assoc]
          _ = z i * y i * a * z j * y j := by rw [hz_right_e i, hz_right_e j]
          _ = (z i * y i) * a * (z j * y j) := by simp only [mul_assoc]
    change ∑ i : Fin t, ∑ j : Fin t, z i * (Φ a i j).1 * y j = a
    simp_rw [hsimp, ← Finset.mul_sum, h1_z, mul_one, ← Finset.sum_mul, h1_z, one_mul]
  have hΦΨ : ∀ M : Matrix (Fin t) (Fin t) he.Corner, Φ (Ψ M) = M := fun M ↦ by
    ext a b
    apply Subtype.ext
    change (he.compress (y a * (∑ i : Fin t, ∑ j : Fin t, z i * (M i j).1 * y j) * z b)).1 =
      (M a b).1
    rw [IsIdempotentElem.val_compress]
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_eq_single a]
    · rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_eq_single b]
      · have hya : y a * z a = e := by rw [hy_mul_z a a, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        have hyb : y b * z b = e := by rw [hy_mul_z b b, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        calc e * (y a * (z a * (M a b).1 * y b) * z b) * e
            = e * ((y a * z a) * (M a b).1 * (y b * z b)) * e := by simp only [mul_assoc]
          _ = e * (e * (M a b).1 * e) * e := by rw [hya, hyb]
          _ = (M a b).1 := by
            rw [he.mul_corner_val, he.corner_val_mul, he.mul_corner_val, he.corner_val_mul]
      · intro j _ hjb
        have h0 : y j * z b = 0 := by rw [hy_mul_z j b, ite_eq_right_iff.mpr (fun h ↦ absurd h hjb)]
        calc e * (y a * (z a * (M a j).1 * y j) * z b) * e
            = e * (y a * z a * (M a j).1 * (y j * z b)) * e := by simp only [mul_assoc]
          _ = 0 := by rw [h0, mul_zero, mul_zero, zero_mul]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · intro i _ hia
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have h0 : y a * z i = 0 := by
        rw [hy_mul_z a i, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hia)]
      calc e * (y a * (z i * (M i j).1 * y j) * z b) * e
          = e * ((y a * z i) * (M i j).1 * y j * z b) * e := by simp only [mul_assoc]
        _ = 0 := by rw [h0, zero_mul, zero_mul, zero_mul, mul_zero, zero_mul]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  let eAlg : A ≃ₐ[K] Matrix (Fin t) (Fin t) he.Corner := AlgEquiv.ofBijective Φ
    ⟨fun a₁ a₂ h ↦ by rw [← hΨΦ a₁, ← hΨΦ a₂, h], fun M ↦ ⟨Ψ M, hΦΨ M⟩⟩
  let eGraded : 𝒜 ≃ₐᵍ[K] matrixGrading 𝒟 γ :=
    { eAlg, eAlg.toAlgHom with
      map_mem := fun {g a} ha i j ↦ by
        change he.compress (y i * a * z j) ∈ 𝒟 (Additive.ofMul ((γ i)⁻¹ * Additive.toMul g * γ j))
        rw [mem_cornerGrading_iff, IsIdempotentElem.val_compress]
        have hmem1 := SetLike.mul_mem_graded (hy_mem i) ha
        have hmem2 := SetLike.mul_mem_graded hmem1 (hz_mem j)
        have hmem3 := SetLike.mul_mem_graded he0 hmem2
        have hmem4 := SetLike.mul_mem_graded hmem3 he0
        have hdeg : 0 + (Additive.ofMul (γ i)⁻¹ + g + Additive.ofMul (γ j)) + 0 =
            Additive.ofMul ((γ i)⁻¹ * Additive.toMul g * γ j) := by
          apply Additive.toMul.injective
          simp only [zero_add, add_zero, toMul_add, toMul_ofMul, mul_assoc]
        rwa [hdeg] at hmem4 }
  have hNoeth : IsNoetherian K he.Corner := IsIdempotentElem.isNoetherian_corner (R := K) he
  have hFD : FiniteDimensional K he.Corner := IsNoetherian.iff_fg.mp hNoeth
  exact ⟨t, ht_pos, he.Corner, inferInstance, inferInstance, hFD, 𝒟, inferInstance, hdiv, γ,
    ⟨eGraded⟩⟩

/-- **Graded Wedderburn–Artin Theorem (matrix-tensor form)**: every finite-dimensional `G`-graded
simple `K`-algebra `(A, 𝒜)` over a field `K` and group `G` is graded-isomorphic to
`matrixTensorGrading 𝒟 γ` for some `0 < t`, finite-dimensional `G`-graded division `K`-algebra
`(D, 𝒟)`, and degree tuple `γ : Fin t → G`. -/
theorem exists_gradedAlgEquiv_matrixTensorGrading [FiniteDimensional K A]
    (hgs : IsGradedSimple 𝒜) :
    ∃ (t : ℕ) (_ : 0 < t) (D : Type u) (_ : Ring D) (_ : Algebra K D) (_ : FiniteDimensional K D)
      (𝒟 : Additive G → Submodule K D) (_ : GradedAlgebra 𝒟) (_ : IsGradedDivision 𝒟)
      (γ : Fin t → G), Nonempty (𝒜 ≃ₐᵍ[K] matrixTensorGrading 𝒟 γ) := by
  obtain ⟨t, ht, D, _, _, _, 𝒟, _, hdiv, γ, ⟨e⟩⟩ := exists_gradedAlgEquiv_matrixGrading hgs
  exact ⟨t, ht, D, inferInstance, inferInstance, inferInstance, 𝒟, inferInstance, hdiv, γ,
    ⟨e.trans (matrixTensorGradingEquiv 𝒟 γ).symm⟩⟩

end GradedWedderburnArtin

end GradedAlgebra
