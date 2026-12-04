module

public import PaperLib.Algebra.GraphAlgebra.Grading
public import PaperLib.RingTheory.Noncommutative.LeavittPathAlgebra.ReturnPath

import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Grading

/-!
# Anti-Involution, Internal `ℤ`-Grading, and Path Bases of Leavitt Path Algebras

Over an arbitrary commutative ring `k` and an arbitrary quiver `V` (without `[Finite V]`), this
module establishes the involution, normal-form spanning, internal `ℤ`-grading, and free
`TotalPath V`-bases of the pure-real and pure-ghost path submodules in
`PaperLib.Quiver.NonUnitalLeavittPathAlgebra k V`:

1. **Canonical `k`-linear anti-involution and normal-form spanning (`Section 1`)**:
   `IsNonUnitalCuntzKriegerFamily.mulOpposite`, the involutive `k`-linear anti-automorphism
   `NonUnitalLeavittPathAlgebra.invol` exchanging `arrow k e ↔ ghostArrow k e` and
   `realPath k α ↔ ghostPath k α`, common-head normal-form monomials `normalFormMonomial k α β =
   ghostPath k β * realPath k α`, multiplicative closure `normalFormMonomial_mul_eq_zero_or_mem`,
   and full `k`-linear spanning `span_normalFormSet_eq_top`.
2. **Internal `ℤ`-grading without vertex finiteness (`Section 2`)**:
   homogeneity of `cuntzKriegerIdeal k V` under homogeneous projections (`doubledProj_mem_ckIdeal`),
   descended homogeneous projections `gradeProj k V n`, homogeneous pieces `grade k V n`,
   `isInternal_grade : DirectSum.IsInternal (grade k V)`, and the degree-`0` path-orthogonality
   projection identity `gradeProj_zero_realPath_mul_ghostPath`.
3. **Linear independence and `TotalPath V`-bases (`Section 3`)**:
   `linearIndependent_ghostPath` and `linearIndependent_realPath` over arbitrary `CommRing k` and
   arbitrary `V`, canonical `k`-bases `ghostPathBasis k V` on `ghostPathSpan k V` and
   `realPathBasis k V` on `realPathSpan k V`, the coordinate extraction formula
   `gradeProj_zero_realPath_mul_eq_repr_smul_vertex`, and canonical polynomial degree functions
   `ghostPathSubdeg` and `realPathSubdeg`. All results are proved under standard Lean axioms.

## Main declarations

* `PaperLib.Quiver.IsNonUnitalCuntzKriegerFamily.mulOpposite`,
  `PaperLib.Quiver.NonUnitalLeavittPathAlgebra.invol`,
  `PaperLib.Quiver.NonUnitalLeavittPathAlgebra.normalFormMonomial`,
  `PaperLib.Quiver.NonUnitalLeavittPathAlgebra.normalFormSet`,
  `PaperLib.Quiver.NonUnitalLeavittPathAlgebra.span_normalFormSet_eq_top`.
* `PaperLib.Quiver.NonUnitalLeavittPathAlgebra.grade`,
  `PaperLib.Quiver.NonUnitalLeavittPathAlgebra.gradeProj`,
  `PaperLib.Quiver.NonUnitalLeavittPathAlgebra.isInternal_grade`,
  `PaperLib.Quiver.NonUnitalLeavittPathAlgebra.gradeProj_zero_realPath_mul_ghostPath`.
* `PaperLib.Quiver.NonUnitalLeavittPathAlgebra.linearIndependent_ghostPath`,
  `PaperLib.Quiver.NonUnitalLeavittPathAlgebra.linearIndependent_realPath`,
  `PaperLib.Quiver.NonUnitalLeavittPathAlgebra.ghostPathSpan`,
  `PaperLib.Quiver.NonUnitalLeavittPathAlgebra.realPathSpan`,
  `PaperLib.Quiver.NonUnitalLeavittPathAlgebra.ghostPathBasis`,
  `PaperLib.Quiver.NonUnitalLeavittPathAlgebra.realPathBasis`,
  `PaperLib.Quiver.NonUnitalLeavittPathAlgebra.gradeProj_zero_realPath_mul_eq_repr_smul_vertex`,
  `PaperLib.Quiver.NonUnitalLeavittPathAlgebra.ghostPathSubdeg`,
  `PaperLib.Quiver.NonUnitalLeavittPathAlgebra.realPathSubdeg`.

## References

* Gene D. Abrams and Gonzalo Aranda Pino, *The Leavitt path algebras of arbitrary graphs* (2008).
* Gene D. Abrams, Pere Ara, and Mercedes Siles Molina, *Leavitt Path Algebras*, Springer-Verlag,
  London (2017), doi:10.1007/978-1-4471-7344-1.
-/

public section

open scoped BigOperators DirectSum

universe u v w

namespace PaperLib.Quiver

open _root_.Quiver

/-! ### 1. Opposite Cuntz–Krieger families, canonical anti-involution, and normal-form spanning -/

section MulOppositeCK

variable {V : Type u} [_root_.Quiver.{v} V] {A : Type w} [NonUnitalSemiring A]

/-- Swapping `s ↔ t` in the opposite ring `Aᵐᵒᵖ` preserves `IsNonUnitalCuntzKriegerFamily`. -/
theorem IsNonUnitalCuntzKriegerFamily.mulOpposite
    {p : V → A} {s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A}
    (hF : IsNonUnitalCuntzKriegerFamily p s t) :
    IsNonUnitalCuntzKriegerFamily (fun u ↦ MulOpposite.op (p u))
      (fun _ _ e ↦ MulOpposite.op (t e)) (fun _ _ e ↦ MulOpposite.op (s e)) := by
  refine ⟨fun u ↦ by rw [← MulOpposite.op_mul, hF.1 u],
    fun {u v} h ↦ by rw [← MulOpposite.op_mul, hF.2.1 h.symm, MulOpposite.op_zero],
    fun {u v} e ↦ ⟨by rw [← MulOpposite.op_mul, (hF.2.2.1 e).2.2.2],
      by rw [← MulOpposite.op_mul, (hF.2.2.1 e).2.2.1],
      by rw [← MulOpposite.op_mul, (hF.2.2.1 e).2.1],
      by rw [← MulOpposite.op_mul, (hF.2.2.1 e).1]⟩,
    fun {u v} e ↦ by rw [← MulOpposite.op_mul, hF.2.2.2.1 e],
    fun {u v₁ v₂} e f h ↦ by
      rw [← MulOpposite.op_mul, hF.2.2.2.2.1 f e h.symm, MulOpposite.op_zero],
    fun u hu ↦ ?_⟩
  have _ : Finite (Star u) := (isRegularVertex_iff_nonempty_star.mp hu).2
  let _ := Fintype.ofFinite (Star u)
  change MulOpposite.op (p u) = ∑ᶠ x : Star u, MulOpposite.op (t x.2 * s x.2)
  have hsum := hF.2.2.2.2.2 u hu
  rw [finsum_eq_sum_of_fintype] at hsum ⊢
  rw [hsum]
  classical
  generalize (Finset.univ : Finset (Star u)) = S
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S' ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, MulOpposite.op_add, ih]

end MulOppositeCK

namespace NonUnitalLeavittPathAlgebra

section InvolutionAndNormalForm

variable (k : Type w) [CommRing k] {V : Type u} [_root_.Quiver.{v} V]

private noncomputable def revHom :
    NonUnitalLeavittPathAlgebra k V →ₙₐ[k] (NonUnitalLeavittPathAlgebra k V)ᵐᵒᵖ :=
  lift k (fun u ↦ MulOpposite.op (vertex k u))
    (fun _ _ e ↦ MulOpposite.op (ghostArrow k e))
    (fun _ _ e ↦ MulOpposite.op (arrow k e))
    (isNonUnitalCuntzKriegerFamily_universal k V).mulOpposite

private noncomputable def involLin :
    NonUnitalLeavittPathAlgebra k V →ₗ[k] NonUnitalLeavittPathAlgebra k V where
  toFun x := (revHom k x).unop
  map_add' x y := congrArg MulOpposite.unop (map_add (revHom k) x y)
  map_smul' r x := by
    change (revHom k (r • x)).unop = r • (revHom k x).unop
    rw [map_smul]; rfl

private theorem involLin_apply (x : NonUnitalLeavittPathAlgebra k V) :
    involLin k x = (revHom k x).unop := rfl

private theorem involLin_mul (x y : NonUnitalLeavittPathAlgebra k V) :
    involLin k (x * y) = involLin k y * involLin k x :=
  congrArg MulOpposite.unop (map_mul (revHom k (V := V)) x y)

private theorem involLin_involLin (x : NonUnitalLeavittPathAlgebra k V) :
    involLin k (involLin k x) = x := by
  let sq : NonUnitalLeavittPathAlgebra k V →ₙₐ[k] NonUnitalLeavittPathAlgebra k V :=
    { toFun := fun z ↦ involLin k (involLin k z)
      map_smul' := fun r z ↦ by simp only [map_smul, MonoidHom.id_apply]
      map_zero' := by simp only [map_zero]
      map_add' := fun a b ↦ by simp only [map_add]
      map_mul' := fun a b ↦ by rw [involLin_mul, involLin_mul] }
  have hsq : sq = NonUnitalAlgHom.id k (NonUnitalLeavittPathAlgebra k V) :=
    nonUnitalAlgHom_ext
      (fun u ↦ by
        change involLin k (involLin k (vertex k u)) = vertex k u
        simp [involLin_apply, revHom])
      (fun e ↦ by
        change involLin k (involLin k (arrow k e)) = arrow k e
        simp [involLin_apply, revHom])
      (fun e ↦ by
        change involLin k (involLin k (ghostArrow k e)) = ghostArrow k e
        simp [involLin_apply, revHom])
  exact DFunLike.congr_fun hsq x

variable (V) in
/-- **Canonical `k`-linear anti-involution** `x ↦ x*` on `NonUnitalLeavittPathAlgebra k V` fixing
every `vertex k u` and exchanging `arrow k e ↔ ghostArrow k e` without finiteness assumptions on
`V`. -/
noncomputable def invol : NonUnitalLeavittPathAlgebra k V ≃ₗ[k] NonUnitalLeavittPathAlgebra k V :=
  LinearEquiv.ofLinearMap (involLin k) (involLin k)
    (LinearMap.ext (involLin_involLin k)) (LinearMap.ext (involLin_involLin k))

private theorem invol_apply_eq (x : NonUnitalLeavittPathAlgebra k V) :
    invol k V x = (revHom k x).unop := rfl

/-- Applying `invol k V` twice is the identity. -/
@[simp] theorem invol_invol (x : NonUnitalLeavittPathAlgebra k V) :
    invol k V (invol k V x) = x := involLin_involLin k x

/-- `invol k V` reverses multiplication: `invol (x * y) = invol y * invol x`. -/
@[simp] theorem invol_mul (x y : NonUnitalLeavittPathAlgebra k V) :
    invol k V (x * y) = invol k V y * invol k V x := involLin_mul k x y

/-- `invol k V` fixes `vertex k u`. -/
@[simp] theorem invol_vertex (u : V) : invol k V (vertex k u) = vertex k u := by
  rw [invol_apply_eq]; simp [revHom]

/-- `invol k V` sends `arrow k e` to `ghostArrow k e`. -/
@[simp] theorem invol_arrow {u v : V} (e : u ⟶ v) :
    invol k V (arrow k e) = ghostArrow k e := by
  rw [invol_apply_eq]; simp [revHom]

/-- `invol k V` sends `ghostArrow k e` to `arrow k e`. -/
@[simp] theorem invol_ghostArrow {u v : V} (e : u ⟶ v) :
    invol k V (ghostArrow k e) = arrow k e := by
  rw [invol_apply_eq]; simp [revHom]

/-- `invol k V` sends `realPath k α` to `ghostPath k α`. -/
@[simp] theorem invol_realPath {u w : V} (α : Path u w) :
    invol k V (realPath k α) = ghostPath k α := by
  induction α with
  | nil => simp
  | cons α' e ih => rw [realPath_cons, invol_mul, invol_arrow, ih, ghostPath_cons]

/-- `invol k V` sends `ghostPath k α` to `realPath k α`. -/
@[simp] theorem invol_ghostPath {u w : V} (α : Path u w) :
    invol k V (ghostPath k α) = realPath k α := by
  rw [← invol_realPath k α, invol_invol]

/-- Common-head normal-form monomial `τ(β) * σ(α) = ghostPath k β * realPath k α` in
`NonUnitalLeavittPathAlgebra k V`. -/
@[expose] noncomputable def normalFormMonomial {u v w : V} (α : Path u w) (β : Path v w) :
    NonUnitalLeavittPathAlgebra k V :=
  ghostPath k β * realPath k α

/-- Definitional product formula `normalFormMonomial k α β = ghostPath k β * realPath k α`. -/
theorem normalFormMonomial_def {u v w : V} (α : Path u w) (β : Path v w) :
    normalFormMonomial k α β = ghostPath k β * realPath k α := rfl

/-- `invol` swaps the path arguments of `normalFormMonomial`. -/
@[simp] theorem invol_normalFormMonomial {u v w : V} (α : Path u w) (β : Path v w) :
    invol k V (normalFormMonomial k α β) = normalFormMonomial k β α := by
  simp [normalFormMonomial]

variable (V) in
/-- Set of all common-head normal-form monomials in `NonUnitalLeavittPathAlgebra k V`. -/
@[expose] def normalFormSet : Set (NonUnitalLeavittPathAlgebra k V) :=
  {x | ∃ (u v w : V) (α : Path u w) (β : Path v w), x = normalFormMonomial k α β}

variable (V) in
/-- Definitional characterization of `normalFormSet k V`. -/
theorem normalFormSet_def :
    normalFormSet k V =
      {x | ∃ (u v w : V) (α : Path u w) (β : Path v w), x = normalFormMonomial k α β} := rfl

/-- Every `vertex k u` lies in `normalFormSet k V`. -/
theorem vertex_mem_normalFormSet (u : V) : vertex k u ∈ normalFormSet k V :=
  ⟨u, u, u, .nil, .nil, by simp [normalFormMonomial]⟩

/-- Every `arrow k e` lies in `normalFormSet k V`. -/
theorem arrow_mem_normalFormSet {u v : V} (e : u ⟶ v) : arrow k e ∈ normalFormSet k V :=
  ⟨u, v, v, e.toPath, .nil, by simp [normalFormMonomial]⟩

/-- Every `ghostArrow k e` lies in `normalFormSet k V`. -/
theorem ghostArrow_mem_normalFormSet {u v : V} (e : u ⟶ v) : ghostArrow k e ∈ normalFormSet k V :=
  ⟨v, u, v, .nil, e.toPath, by simp [normalFormMonomial]⟩

/-- Every product of two normal-form monomials either vanishes or belongs to `normalFormSet k V`. -/
theorem normalFormMonomial_mul_eq_zero_or_mem {u₁ v₁ w₁ u₂ v₂ w₂ : V}
    (α₁ : Path u₁ w₁) (β₁ : Path v₁ w₁) (α₂ : Path u₂ w₂) (β₂ : Path v₂ w₂) :
    normalFormMonomial k α₁ β₁ * normalFormMonomial k α₂ β₂ = 0 ∨
      normalFormMonomial k α₁ β₁ * normalFormMonomial k α₂ β₂ ∈ normalFormSet k V := by
  have hassoc : normalFormMonomial k α₁ β₁ * normalFormMonomial k α₂ β₂ =
      ghostPath k β₁ * (realPath k α₁ * ghostPath k β₂) * realPath k α₂ := by
    simp only [normalFormMonomial, mul_assoc]
  classical
  by_cases huv : u₁ = v₂
  · subst huv
    by_cases h1 : TauCeti.Quiver.TotalPath.IsPrefix ⟨u₁, w₂, β₂⟩ ⟨u₁, w₁, α₁⟩
    · obtain ⟨γ, rfl⟩ := totalPath_isPrefix_mk_iff.mp h1
      refine Or.inr ⟨u₂, v₁, w₁, α₂.comp γ, β₁, ?_⟩
      rw [hassoc, realPath_comp_mul_ghostPath, mul_assoc, ← realPath_comp]; rfl
    · by_cases h2 : TauCeti.Quiver.TotalPath.IsPrefix ⟨u₁, w₁, α₁⟩ ⟨u₁, w₂, β₂⟩
      · obtain ⟨δ, rfl⟩ := totalPath_isPrefix_mk_iff.mp h2
        refine Or.inr ⟨u₂, v₁, w₂, α₂, β₁.comp δ, ?_⟩
        rw [hassoc, realPath_mul_ghostPath_comp, ← ghostPath_comp]; rfl
      · refine Or.inl ?_
        rw [hassoc, realPath_mul_ghostPath_eq_zero_of_not_isPrefix k α₁ β₂ h2 h1, mul_zero,
          zero_mul]
  · refine Or.inl ?_
    rw [hassoc, realPath_mul_ghostPath_of_source_ne k α₁ β₂ huv, mul_zero, zero_mul]

variable (V) in
/-- **Normal-form monomial spanning** for arbitrary (possibly infinite) quivers `V`:
`NonUnitalLeavittPathAlgebra k V` is spanned over `k` by `normalFormSet k V`. -/
theorem span_normalFormSet_eq_top : Submodule.span k (normalFormSet k V) = ⊤ := by
  set S := Submodule.span k (normalFormSet k V)
  have hmul : ∀ {x y : NonUnitalLeavittPathAlgebra k V}, x ∈ S → y ∈ S → x * y ∈ S := by
    intro x y hx hy
    induction hx using Submodule.span_induction with
    | mem a ha =>
      induction hy using Submodule.span_induction with
      | mem b hb =>
        obtain ⟨u₁, v₁, w₁, α₁, β₁, rfl⟩ := ha
        obtain ⟨u₂, v₂, w₂, α₂, β₂, rfl⟩ := hb
        rcases normalFormMonomial_mul_eq_zero_or_mem k α₁ β₁ α₂ β₂ with h0 | hmem
        exacts [h0 ▸ S.zero_mem, Submodule.subset_span hmem]
      | zero => rw [mul_zero]; exact S.zero_mem
      | add _ _ _ _ ih₁ ih₂ => rw [mul_add]; exact S.add_mem ih₁ ih₂
      | smul r _ _ ih => rw [mul_smul_comm]; exact S.smul_mem r ih
    | zero => rw [zero_mul]; exact S.zero_mem
    | add _ _ _ _ ih₁ ih₂ => rw [add_mul]; exact S.add_mem ih₁ ih₂
    | smul r _ _ ih => rw [smul_mul_assoc]; exact S.smul_mem r ih
  have hpath : ∀ x : TauCeti.Quiver.TotalPath (Symmetrify V),
      mk k V (TauCeti.PathAlgebra.ofPath x) ∈ S := by
    rintro ⟨a, b, q⟩
    induction q with
    | nil =>
      obtain ⟨u, rfl⟩ := TauCeti.symmetrify_of_obj_bijective.2 a
      rw [← TauCeti.PathAlgebra.vertexIdempotent_eq_ofPath, ← TauCeti.doubledVertexIdempotent_def]
      exact Submodule.subset_span (vertex_mem_normalFormSet k u)
    | @cons x y q' b' ih =>
      have hcons : (⟨a, y, q'.cons b'⟩ : TauCeti.Quiver.TotalPath (Symmetrify V)) =
          ⟨a, y, q'.comp b'.toPath⟩ := rfl
      rw [hcons, ← TauCeti.PathAlgebra.ofPath_mul_ofPath_of_comp b'.toPath q',
        ← TauCeti.PathAlgebra.ofArrow_eq_ofPath, map_mul]
      refine hmul ?_ ih
      obtain ⟨u, rfl⟩ := TauCeti.symmetrify_of_obj_bijective.2 x
      obtain ⟨v, rfl⟩ := TauCeti.symmetrify_of_obj_bijective.2 y
      rcases b' with e | e
      exacts [Submodule.subset_span (arrow_mem_normalFormSet k e),
        Submodule.subset_span (ghostArrow_mem_normalFormSet k e)]
  have hmk_mem : ∀ x : TauCeti.pathAlgebra k (Symmetrify V), mk k V x ∈ S := by
    intro x
    induction x using TauCeti.PathAlgebra.induction_linear with
    | zero => rw [map_zero]; exact S.zero_mem
    | add f g ihf ihg => rw [map_add]; exact S.add_mem ihf ihg
    | single x c =>
      rw [TauCeti.PathAlgebra.single_eq_smul_ofPath, map_smul]
      exact S.smul_mem c (hpath x)
  rw [eq_top_iff]; intro z _
  obtain ⟨x, rfl⟩ := mk_surjective k V z
  exact hmk_mem x

end InvolutionAndNormalForm

/-! ### 2. Internal `ℤ`-grading without `[Finite V]` -/

section Grading

variable (k : Type w) [CommRing k] (V : Type u) [_root_.Quiver.{v} V]

/-- `mk k V` bundled as a `k`-linear map on `TauCeti.pathAlgebra k (Symmetrify V)`. -/
@[expose] noncomputable def mkLinearMap :
    TauCeti.pathAlgebra k (Symmetrify V) →ₗ[k] NonUnitalLeavittPathAlgebra k V where
  toAddHom := (mk k V).toAddHom
  map_smul' := (mk k V).map_smul'

private noncomputable def doubledDecomp :
    TauCeti.pathAlgebra k (Symmetrify V) ≃ₗ[k]
      ⨁ n : ℤ, TauCeti.PathAlgebra.gradeBy k (signedArrowWeight (V := V)) n :=
  (LinearEquiv.ofBijective
    (DirectSum.coeLinearMap (TauCeti.PathAlgebra.gradeBy k (signedArrowWeight (V := V))))
    (TauCeti.PathAlgebra.isInternal_gradeBy k (signedArrowWeight (V := V)))).symm

private noncomputable def doubledProj (n : ℤ) :
    TauCeti.pathAlgebra k (Symmetrify V) →ₗ[k] TauCeti.pathAlgebra k (Symmetrify V) :=
  (TauCeti.PathAlgebra.gradeBy k (signedArrowWeight (V := V)) n).subtype.comp
    (DirectSum.component k ℤ
      (fun m ↦ TauCeti.PathAlgebra.gradeBy k (signedArrowWeight (V := V)) m) n ∘ₗ
        (doubledDecomp k V).toLinearMap)

private theorem doubledProj_of_mem {m : ℤ} {y : TauCeti.pathAlgebra k (Symmetrify V)}
    (hy : y ∈ TauCeti.PathAlgebra.gradeBy k (signedArrowWeight (V := V)) m) (n : ℤ) :
    doubledProj k V n y = if n = m then y else 0 := by
  let 𝒜 := TauCeti.PathAlgebra.gradeBy k (signedArrowWeight (V := V))
  have hdec : doubledDecomp k V y = DirectSum.lof k ℤ (fun i ↦ 𝒜 i) m ⟨y, hy⟩ := by
    apply (doubledDecomp k V).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    exact (DirectSum.coeLinearMap_of 𝒜 m ⟨y, hy⟩).symm
  change ((doubledDecomp k V y n) : TauCeti.pathAlgebra k (Symmetrify V)) = _
  rw [hdec]
  by_cases hnm : n = m
  · subst hnm; simp
  · rw [ite_eq_right hnm, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne m n _ hnm]
    rfl

private theorem doubledProj_mul_of_mem {d : ℤ} {a : TauCeti.pathAlgebra k (Symmetrify V)}
    (ha : a ∈ TauCeti.PathAlgebra.gradeBy k (signedArrowWeight (V := V)) d)
    (x : TauCeti.pathAlgebra k (Symmetrify V)) (n : ℤ) :
    doubledProj k V n (a * x) = a * doubledProj k V (n - d) x ∧
      doubledProj k V n (x * a) = doubledProj k V (n - d) x * a := by
  have hmul_mem : ∀ {i j : ℤ} {u v : TauCeti.pathAlgebra k (Symmetrify V)},
      u ∈ TauCeti.PathAlgebra.gradeBy k (signedArrowWeight (V := V)) i →
      v ∈ TauCeti.PathAlgebra.gradeBy k (signedArrowWeight (V := V)) j →
      u * v ∈ TauCeti.PathAlgebra.gradeBy k (signedArrowWeight (V := V)) (i + j) := by
    intro i j u v hu hv
    rw [TauCeti.PathAlgebra.gradeBy_eq_span_range] at hu hv
    induction hu using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨xp, rfl⟩ := hp
      induction hv using Submodule.span_induction with
      | mem q hq =>
        obtain ⟨xq, rfl⟩ := hq
        have h := TauCeti.PathAlgebra.ofPath_mul_ofPath_mem_gradeBy
          (k := k) (wt := signedArrowWeight (V := V)) xp.1 xq.1
        rwa [xp.2, xq.2] at h
      | zero => simp
      | add _ _ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
      | smul r _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ih
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
    | smul r _ _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ih
  induction x using TauCeti.PathAlgebra.induction_linear with
  | zero => simp
  | add f g ihf ihg =>
    simp only [mul_add, add_mul, map_add, ihf.1, ihg.1, ihf.2, ihg.2, true_and]
  | single y c =>
    rw [TauCeti.PathAlgebra.single_eq_smul_ofPath]
    set m := y.2.2.addWeight (signedArrowWeight (V := V))
    have hy : c • TauCeti.PathAlgebra.ofPath y ∈
        TauCeti.PathAlgebra.gradeBy k (signedArrowWeight (V := V)) m :=
      Submodule.smul_mem _ c
        (TauCeti.PathAlgebra.ofPath_mem_gradeBy (k := k) (wt := signedArrowWeight (V := V)) y)
    have hL := hmul_mem ha hy
    have hR := hmul_mem hy ha
    rw [doubledProj_of_mem k V hL n, doubledProj_of_mem k V hR n,
      doubledProj_of_mem k V hy (n - d)]
    by_cases hnd : n - d = m
    · have h1 : n = d + m := by omega
      have h2 : n = m + d := by omega
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left hnd]
      exact ⟨rfl, rfl⟩
    · have h1 : n ≠ d + m := by omega
      have h2 : n ≠ m + d := by omega
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hnd, mul_zero, zero_mul]
      exact ⟨rfl, rfl⟩

private theorem doubledProj_mem_ckIdeal {x : TauCeti.pathAlgebra k (Symmetrify V)}
    (hx : x ∈ cuntzKriegerIdeal k V) (n : ℤ) :
    doubledProj k V n x ∈ cuntzKriegerIdeal k V := by
  rw [cuntzKriegerIdeal_eq_span] at hx ⊢
  suffices ∀ m : ℤ, doubledProj k V m x ∈ TwoSidedIdeal.span (cuntzKriegerRelatorSet k V) from
    this n
  induction hx using TwoSidedIdeal.span_induction with
  | mem r hr =>
    intro m
    have hr0 := cuntzKriegerRelatorSet_subset_gradeBy_zero k V hr
    rw [doubledProj_of_mem k V hr0 m]
    split_ifs
    · exact TwoSidedIdeal.subset_span hr
    · exact TwoSidedIdeal.zero_mem _
  | zero => intro m; rw [map_zero]; exact TwoSidedIdeal.zero_mem _
  | add a b _ _ iha ihb => intro m; rw [map_add]; exact TwoSidedIdeal.add_mem _ (iha m) (ihb m)
  | neg a _ iha => intro m; rw [map_neg]; exact TwoSidedIdeal.neg_mem _ (iha m)
  | left_absorb a y _ ihy =>
    intro m
    induction a using TauCeti.PathAlgebra.induction_linear with
    | zero => rw [zero_mul, map_zero]; exact TwoSidedIdeal.zero_mem _
    | add f g ihf ihg => rw [add_mul, map_add]; exact TwoSidedIdeal.add_mem _ ihf ihg
    | single z c =>
      rw [TauCeti.PathAlgebra.single_eq_smul_ofPath]
      have hz := Submodule.smul_mem _ c
        (TauCeti.PathAlgebra.ofPath_mem_gradeBy (k := k)
          (wt := signedArrowWeight (V := V)) z)
      rw [(doubledProj_mul_of_mem k V hz y m).1]
      exact TwoSidedIdeal.mul_mem_left _ _ _ (ihy _)
  | right_absorb b y _ ihy =>
    intro m
    induction b using TauCeti.PathAlgebra.induction_linear with
    | zero => rw [mul_zero, map_zero]; exact TwoSidedIdeal.zero_mem _
    | add f g ihf ihg => rw [mul_add, map_add]; exact TwoSidedIdeal.add_mem _ ihf ihg
    | single z c =>
      rw [TauCeti.PathAlgebra.single_eq_smul_ofPath]
      have hz := Submodule.smul_mem _ c
        (TauCeti.PathAlgebra.ofPath_mem_gradeBy (k := k)
          (wt := signedArrowWeight (V := V)) z)
      rw [(doubledProj_mul_of_mem k V hz y m).2]
      exact TwoSidedIdeal.mul_mem_right _ _ _ (ihy _)

/-- Degree-`n` homogeneous `k`-submodule `L_k(V)_n` of `NonUnitalLeavittPathAlgebra k V` (with
`vertex k u` in degree `0`, `arrow k e` in degree `+1`, and `ghostArrow k e` in degree `-1`). -/
@[expose] noncomputable def grade (n : ℤ) : Submodule k (NonUnitalLeavittPathAlgebra k V) :=
  (TauCeti.PathAlgebra.gradeBy k (signedArrowWeight (V := V)) n).map (mkLinearMap k V)

/-- Definitional quotient-image formula for `grade k V n`. -/
theorem grade_def (n : ℤ) :
    grade k V n =
      (TauCeti.PathAlgebra.gradeBy k (signedArrowWeight (V := V)) n).map (mkLinearMap k V) := by
  rfl

/-- Canonical `k`-linear projection `NonUnitalLeavittPathAlgebra k V →ₗ[k]
NonUnitalLeavittPathAlgebra k V` onto `grade k V n`. -/
noncomputable def gradeProj (n : ℤ) :
    NonUnitalLeavittPathAlgebra k V →ₗ[k] NonUnitalLeavittPathAlgebra k V where
  toFun := @Quotient.lift _ _ (cuntzKriegerIdeal k V).ringCon.toSetoid
    (fun x ↦ mk k V (doubledProj k V n x)) fun x y hxy ↦ by
      rw [mk_eq_mk_iff, ← map_sub]
      exact doubledProj_mem_ckIdeal k V (((cuntzKriegerIdeal k V).rel_iff x y).mp hxy) n
  map_add' := Quotient.ind₂' fun x y ↦ by
    change mk k V (doubledProj k V n (x + y)) =
      mk k V (doubledProj k V n x) + mk k V (doubledProj k V n y)
    rw [map_add, map_add]
  map_smul' r := Quotient.ind' fun x ↦ by
    change mk k V (doubledProj k V n (r • x)) = r • mk k V (doubledProj k V n x)
    rw [map_smul, map_smul]

/-- On a homogeneous element `x ∈ grade k V m`, `gradeProj k V n x = if n = m then x else 0`. -/
theorem gradeProj_of_mem {m : ℤ} {x : NonUnitalLeavittPathAlgebra k V}
    (hx : x ∈ grade k V m) (n : ℤ) :
    gradeProj k V n x = if n = m then x else 0 := by
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
  have hmk : mkLinearMap k V y = mk k V y := rfl
  rw [hmk]
  change mk k V (doubledProj k V n y) = if n = m then mk k V y else 0
  rw [doubledProj_of_mem k V hy n]
  split_ifs <;> simp

/-- **Internal `ℤ`-grading of `NonUnitalLeavittPathAlgebra k V`** for arbitrary (possibly infinite)
quivers `V`. -/
theorem isInternal_grade : DirectSum.IsInternal (grade k V) := by
  have hleft : ∀ (x : ⨁ n : ℤ, grade k V n) (n : ℤ),
      gradeProj k V n (DirectSum.coeAddMonoidHom (grade k V) x) =
        (x n : NonUnitalLeavittPathAlgebra k V) := by
    intro x n
    induction x using DirectSum.induction_on with
    | zero => simp
    | of m z =>
      rw [DirectSum.coeAddMonoidHom_of, gradeProj_of_mem k V z.2 n]
      by_cases hnm : n = m
      · subst hnm; simp
      · rw [ite_eq_right hnm, DirectSum.of_eq_of_ne m n _ hnm]; rfl
    | add a b iha ihb =>
      simp only [map_add, DirectSum.add_apply, Submodule.coe_add, iha, ihb]
  refine ⟨fun x y hxy ↦ ?_, fun z ↦ ?_⟩
  · ext n; rw [← hleft x n, ← hleft y n, hxy]
  · obtain ⟨y, rfl⟩ := mk_surjective k V z
    obtain ⟨w, hw⟩ := (TauCeti.PathAlgebra.isInternal_gradeBy k
      (signedArrowWeight (V := V))).2 y
    let fMap : ∀ n : ℤ, TauCeti.PathAlgebra.gradeBy k (signedArrowWeight (V := V)) n →ₗ[k]
        grade k V n :=
      fun n ↦ (mkLinearMap k V).restrict (fun _ h ↦ Submodule.mem_map_of_mem h)
    refine ⟨DirectSum.lmap fMap w, ?_⟩
    have hval : ∀ u : ⨁ n : ℤ, TauCeti.PathAlgebra.gradeBy k (signedArrowWeight (V := V)) n,
        DirectSum.coeAddMonoidHom (grade k V) (DirectSum.lmap fMap u) =
          mk k V (DirectSum.coeAddMonoidHom
            (TauCeti.PathAlgebra.gradeBy k (signedArrowWeight (V := V))) u) := by
      intro u
      induction u using DirectSum.induction_on with
      | zero => simp
      | of m v => simp [fMap, mkLinearMap]
      | add a b iha ihb => simp only [map_add, iha, ihb]
    rw [hval w, hw]

variable {V}

/-- Every `vertex k u` lies in `grade k V 0`. -/
theorem vertex_mem_grade_zero (u : V) : vertex k u ∈ grade k V 0 :=
  Submodule.mem_map.mpr ⟨_, doubledVertexIdempotent_mem_gradeBy_signedArrowWeight_zero k u, rfl⟩

/-- Every `arrow k e` lies in `grade k V 1`. -/
theorem arrow_mem_grade_one {u v : V} (e : u ⟶ v) : arrow k e ∈ grade k V 1 :=
  Submodule.mem_map.mpr ⟨_, by
    simpa only [signedArrowWeight_of_map] using
      TauCeti.PathAlgebra.ofArrow_mem_gradeBy (k := k) (signedArrowWeight (V := V))
        (Symmetrify.of.map e), rfl⟩

/-- Every `ghostArrow k e` lies in `grade k V (-1)`. -/
theorem ghostArrow_mem_grade_neg_one {u v : V} (e : u ⟶ v) : ghostArrow k e ∈ grade k V (-1) :=
  Submodule.mem_map.mpr ⟨_, by
    simpa only [signedArrowWeight_reverse_of_map] using
      TauCeti.PathAlgebra.ofArrow_mem_gradeBy (k := k) (signedArrowWeight (V := V))
        (_root_.Quiver.reverse (Symmetrify.of.map e)), rfl⟩

/-- Multiplication in `NonUnitalLeavittPathAlgebra k V` adds `ℤ`-degrees. -/
theorem mul_mem_grade {m n : ℤ} {x y : NonUnitalLeavittPathAlgebra k V}
    (hx : x ∈ grade k V m) (hy : y ∈ grade k V n) :
    x * y ∈ grade k V (m + n) := by
  obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.mp hy
  refine Submodule.mem_map.mpr ⟨a * b, ?_, map_mul (mk k V) a b⟩
  have h0 := (doubledProj_mul_of_mem k V ha b (m + n)).1
  have hb_eq : doubledProj k V (m + n - m) b = b := by
    rw [add_sub_cancel_left, doubledProj_of_mem k V hb n, ite_eq_left rfl]
  rw [hb_eq] at h0; rw [← h0]
  exact (TauCeti.PathAlgebra.gradeBy k (signedArrowWeight (V := V)) (m + n)).coe_mem _

/-- `realPath k α` lies in `grade k V α.length`. -/
theorem realPath_mem_grade {u w : V} (α : Path u w) :
    realPath k α ∈ grade k V (α.length : ℤ) := by
  induction α with
  | nil => simpa using vertex_mem_grade_zero k u
  | cons α' e ih =>
    rw [realPath_cons, Path.length_cons, Nat.cast_add, Nat.cast_one, add_comm]
    exact mul_mem_grade k (arrow_mem_grade_one k e) ih

/-- `ghostPath k α` lies in `grade k V (-α.length)`. -/
theorem ghostPath_mem_grade {u w : V} (α : Path u w) :
    ghostPath k α ∈ grade k V (-(α.length : ℤ)) := by
  induction α with
  | nil => simpa using vertex_mem_grade_zero k u
  | cons α' e ih =>
    rw [ghostPath_cons, Path.length_cons, Nat.cast_add, Nat.cast_one, neg_add]
    exact mul_mem_grade k ih (ghostArrow_mem_grade_neg_one k e)

/-- **Degree-`0` path-orthogonality projection identity**: for any `p₀, q : TotalPath V`,
`gradeProj k V 0 (realPath k p₀.2.2 * ghostPath k q.2.2)` equals `vertex k p₀.2.1` when `q = p₀`
and `0` otherwise. -/
theorem gradeProj_zero_realPath_mul_ghostPath
    (p₀ q : TauCeti.Quiver.TotalPath V) [Decidable (q = p₀)] :
    gradeProj k V 0 (realPath k p₀.2.2 * ghostPath k q.2.2) =
      if q = p₀ then vertex k p₀.2.1 else 0 := by
  rcases p₀ with ⟨u₀, w₀, α₀⟩
  rcases q with ⟨u, w, α⟩
  by_cases heq : (⟨u, w, α⟩ : TauCeti.Quiver.TotalPath V) = ⟨u₀, w₀, α₀⟩
  · obtain ⟨rfl, h1⟩ := Sigma.mk.inj heq
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj (eq_of_heq h1)
    obtain rfl := eq_of_heq h2
    rw [ite_eq_left rfl, realPath_mul_ghostPath_self,
      gradeProj_of_mem k V (vertex_mem_grade_zero k w) 0, ite_eq_left rfl]
  · rw [ite_eq_right heq]
    by_cases hu : u₀ = u
    · subst hu
      classical
      by_cases h1 : TauCeti.Quiver.TotalPath.IsPrefix ⟨u₀, w, α⟩ ⟨u₀, w₀, α₀⟩
      · obtain ⟨γ, rfl⟩ := totalPath_isPrefix_mk_iff.mp h1
        have hγ_pos : 0 < γ.length := by
          by_contra h0
          cases γ with
          | nil => rw [Path.comp_nil] at heq; exact heq rfl
          | cons γ' e => simp at h0
        rw [realPath_comp_mul_ghostPath,
          gradeProj_of_mem k V (realPath_mem_grade k γ) 0, ite_eq_right (by omega)]
      · by_cases h2 : TauCeti.Quiver.TotalPath.IsPrefix ⟨u₀, w₀, α₀⟩ ⟨u₀, w, α⟩
        · obtain ⟨δ, rfl⟩ := totalPath_isPrefix_mk_iff.mp h2
          have hδ_pos : 0 < δ.length := by
            by_contra h0
            cases δ with
            | nil => rw [Path.comp_nil] at heq; exact heq rfl
            | cons δ' e => simp at h0
          rw [realPath_mul_ghostPath_comp,
            gradeProj_of_mem k V (ghostPath_mem_grade k δ) 0, ite_eq_right (by omega)]
        · rw [realPath_mul_ghostPath_eq_zero_of_not_isPrefix k α₀ α h2 h1, map_zero]
    · rw [realPath_mul_ghostPath_of_source_ne k α₀ α hu, map_zero]

end Grading

/-! ### 3. Linear independence and `TotalPath V`-bases of `ghostPathSpan` and `realPathSpan` -/

section PathBases

variable (k : Type w) [CommRing k] (V : Type u) [_root_.Quiver.{v} V]

/-- **Linear independence of `{ghostPath k q.2.2}`** over any commutative ring `k` and arbitrary
quiver `V`. -/
theorem linearIndependent_ghostPath :
    LinearIndependent k (fun q : TauCeti.Quiver.TotalPath V ↦ ghostPath k q.2.2) := by
  classical
  rw [linearIndependent_iff']
  intro s c hsum p₀ hp₀
  have hmul : realPath k p₀.2.2 * (∑ q ∈ s, c q • ghostPath k q.2.2) = 0 := by
    rw [hsum, mul_zero]
  have hproj := congrArg (gradeProj k V 0) hmul
  rw [map_zero, Finset.mul_sum, map_sum] at hproj
  have hsingle : ∑ q ∈ s, gradeProj k V 0 (realPath k p₀.2.2 * (c q • ghostPath k q.2.2)) =
      c p₀ • vertex k p₀.2.1 := by
    rw [Finset.sum_eq_single p₀]
    · rw [mul_smul_comm, map_smul, gradeProj_zero_realPath_mul_ghostPath k p₀ p₀, ite_eq_left rfl]
    · intro q _ hqp
      rw [mul_smul_comm, map_smul, gradeProj_zero_realPath_mul_ghostPath k p₀ q,
        ite_eq_right hqp, smul_zero]
    · intro habs; exact absurd hp₀ habs
  rw [hsingle] at hproj
  exact (smul_vertex_eq_zero_iff k (c p₀) p₀.2.1).mp hproj

/-- **Linear independence of `{realPath k q.2.2}`** over any commutative ring `k` and arbitrary
quiver `V`. -/
theorem linearIndependent_realPath :
    LinearIndependent k (fun q : TauCeti.Quiver.TotalPath V ↦ realPath k q.2.2) := by
  have hcomp : (fun q : TauCeti.Quiver.TotalPath V ↦ realPath k q.2.2) =
      (invol k V) ∘ (fun q : TauCeti.Quiver.TotalPath V ↦ ghostPath k q.2.2) := by
    ext q; simp
  rw [hcomp]
  exact (linearIndependent_ghostPath k V).map' (invol k V).toLinearMap (invol k V).ker

/-- `k`-submodule `ghostPathSpan k V` of `NonUnitalLeavittPathAlgebra k V` spanned by all
`ghostPath k q.2.2` (`q : TotalPath V`). -/
@[expose] noncomputable def ghostPathSpan : Submodule k (NonUnitalLeavittPathAlgebra k V) :=
  Submodule.span k (Set.range fun q : TauCeti.Quiver.TotalPath V ↦ ghostPath k q.2.2)

/-- Definitional span formula for `ghostPathSpan k V`. -/
theorem ghostPathSpan_def :
    ghostPathSpan k V =
      Submodule.span k (Set.range fun q : TauCeti.Quiver.TotalPath V ↦ ghostPath k q.2.2) := rfl

/-- `k`-submodule `realPathSpan k V` of `NonUnitalLeavittPathAlgebra k V` spanned by all
`realPath k q.2.2` (`q : TotalPath V`). -/
@[expose] noncomputable def realPathSpan : Submodule k (NonUnitalLeavittPathAlgebra k V) :=
  Submodule.span k (Set.range fun q : TauCeti.Quiver.TotalPath V ↦ realPath k q.2.2)

/-- Definitional span formula for `realPathSpan k V`. -/
theorem realPathSpan_def :
    realPathSpan k V =
      Submodule.span k (Set.range fun q : TauCeti.Quiver.TotalPath V ↦ realPath k q.2.2) := rfl

/-- Canonical `TotalPath V`-indexed `k`-basis of `ghostPathSpan k V`. -/
noncomputable def ghostPathBasis :
    Module.Basis (TauCeti.Quiver.TotalPath V) k (ghostPathSpan k V) :=
  Module.Basis.span (linearIndependent_ghostPath k V)

/-- Canonical `TotalPath V`-indexed `k`-basis of `realPathSpan k V`. -/
noncomputable def realPathBasis :
    Module.Basis (TauCeti.Quiver.TotalPath V) k (realPathSpan k V) :=
  Module.Basis.span (linearIndependent_realPath k V)

/-- Underlying element of `ghostPathBasis k V q` is `ghostPath k q.2.2`. -/
@[simp] theorem coe_ghostPathBasis (q : TauCeti.Quiver.TotalPath V) :
    ((ghostPathBasis k V q : ghostPathSpan k V) : NonUnitalLeavittPathAlgebra k V) =
      ghostPath k q.2.2 :=
  Module.Basis.coe_span_apply (linearIndependent_ghostPath k V) q

/-- Underlying element of `realPathBasis k V q` is `realPath k q.2.2`. -/
@[simp] theorem coe_realPathBasis (q : TauCeti.Quiver.TotalPath V) :
    ((realPathBasis k V q : realPathSpan k V) : NonUnitalLeavittPathAlgebra k V) =
      realPath k q.2.2 :=
  Module.Basis.coe_span_apply (linearIndependent_realPath k V) q

/-- Expansion of any `x : ghostPathSpan k V` over `(ghostPathBasis k V).repr x`. -/
theorem coe_eq_sum_ghostPathBasis_repr (x : ghostPathSpan k V) :
    x.1 = ∑ q ∈ ((ghostPathBasis k V).repr x).support,
      ((ghostPathBasis k V).repr x q) • ghostPath k q.2.2 := by
  have hlin := congrArg Subtype.val ((ghostPathBasis k V).linearCombination_repr x)
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum] at hlin
  rw [← hlin]
  exact Finset.sum_congr rfl fun q _ ↦ by
    rw [Submodule.coe_smul_of_tower, coe_ghostPathBasis]

/-- Expansion of any `x : realPathSpan k V` over `(realPathBasis k V).repr x`. -/
theorem coe_eq_sum_realPathBasis_repr (x : realPathSpan k V) :
    x.1 = ∑ q ∈ ((realPathBasis k V).repr x).support,
      ((realPathBasis k V).repr x q) • realPath k q.2.2 := by
  have hlin := congrArg Subtype.val ((realPathBasis k V).linearCombination_repr x)
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum] at hlin
  rw [← hlin]
  exact Finset.sum_congr rfl fun q _ ↦ by
    rw [Submodule.coe_smul_of_tower, coe_realPathBasis]

/-- **Coordinate extraction formula on `ghostPathSpan k V`**: for any `x : ghostPathSpan k V` and
`p₀ : TotalPath V`, `gradeProj k V 0 (realPath k p₀.2.2 * x.1) =
((ghostPathBasis k V).repr x p₀) • vertex k p₀.2.1`. -/
theorem gradeProj_zero_realPath_mul_eq_repr_smul_vertex
    (x : ghostPathSpan k V) (p₀ : TauCeti.Quiver.TotalPath V) :
    gradeProj k V 0 (realPath k p₀.2.2 * x.1) =
      ((ghostPathBasis k V).repr x p₀) • vertex k p₀.2.1 := by
  classical
  set f := (ghostPathBasis k V).repr x
  rw [coe_eq_sum_ghostPathBasis_repr k V x, Finset.mul_sum, map_sum]
  by_cases hp₀ : p₀ ∈ f.support
  · rw [Finset.sum_eq_single p₀]
    · rw [mul_smul_comm, map_smul, gradeProj_zero_realPath_mul_ghostPath k p₀ p₀, ite_eq_left rfl]
    · intro q _ hqp
      rw [mul_smul_comm, map_smul, gradeProj_zero_realPath_mul_ghostPath k p₀ q,
        ite_eq_right hqp, smul_zero]
    · intro habs; exact absurd hp₀ habs
  · have hf0 : f p₀ = 0 := Finsupp.notMem_support_iff.mp hp₀
    rw [hf0, zero_smul, Finset.sum_eq_zero]
    intro q hq
    have hqp : q ≠ p₀ := fun h ↦ hp₀ (h ▸ hq)
    rw [mul_smul_comm, map_smul, gradeProj_zero_realPath_mul_ghostPath k p₀ q, ite_eq_right hqp,
      smul_zero]

variable {V}

/-- Every `ghostPath k p` belongs to `ghostPathSpan k V`. -/
theorem ghostPath_mem_ghostPathSpan {u w : V} (p : Path u w) :
    ghostPath k p ∈ ghostPathSpan k V :=
  Submodule.subset_span ⟨⟨u, w, p⟩, rfl⟩

/-- Every `realPath k p` belongs to `realPathSpan k V`. -/
theorem realPath_mem_realPathSpan {u w : V} (p : Path u w) :
    realPath k p ∈ realPathSpan k V :=
  Submodule.subset_span ⟨⟨u, w, p⟩, rfl⟩

/-- Every `vertex k u` belongs to `ghostPathSpan k V`. -/
theorem vertex_mem_ghostPathSpan (u : V) : vertex k u ∈ ghostPathSpan k V :=
  ghostPath_mem_ghostPathSpan k (.nil : Path u u)

/-- Every `vertex k u` belongs to `realPathSpan k V`. -/
theorem vertex_mem_realPathSpan (u : V) : vertex k u ∈ realPathSpan k V :=
  realPath_mem_realPathSpan k (.nil : Path u u)

/-- `invol k V` maps `realPathSpan k V` into `ghostPathSpan k V`. -/
theorem invol_mem_ghostPathSpan {x : NonUnitalLeavittPathAlgebra k V}
    (hx : x ∈ realPathSpan k V) : invol k V x ∈ ghostPathSpan k V := by
  induction hx using Submodule.span_induction with
  | mem _ h => obtain ⟨p, rfl⟩ := h; rw [invol_realPath]; exact ghostPath_mem_ghostPathSpan k p.2.2
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
  | smul r _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ r ih

/-- `invol k V` maps `ghostPathSpan k V` into `realPathSpan k V`. -/
theorem invol_mem_realPathSpan {x : NonUnitalLeavittPathAlgebra k V}
    (hx : x ∈ ghostPathSpan k V) : invol k V x ∈ realPathSpan k V := by
  induction hx using Submodule.span_induction with
  | mem _ h => obtain ⟨p, rfl⟩ := h; rw [invol_ghostPath]; exact realPath_mem_realPathSpan k p.2.2
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
  | smul r _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ r ih

variable (V)

/-- Canonical polynomial path-length degree on the subtype `ghostPathSpan k V`. -/
@[expose] noncomputable def ghostPathSubdeg (x : ghostPathSpan k V) : ℕ :=
  ((ghostPathBasis k V).repr x).support.sup fun p ↦ p.2.2.length

/-- Definitional support-supremum formula for `ghostPathSubdeg k V x`. -/
theorem ghostPathSubdeg_def (x : ghostPathSpan k V) :
    ghostPathSubdeg k V x =
      ((ghostPathBasis k V).repr x).support.sup fun p ↦ p.2.2.length := rfl

/-- Canonical polynomial path-length degree on the subtype `realPathSpan k V`. -/
@[expose] noncomputable def realPathSubdeg (x : realPathSpan k V) : ℕ :=
  ((realPathBasis k V).repr x).support.sup fun p ↦ p.2.2.length

/-- Definitional support-supremum formula for `realPathSubdeg k V x`. -/
theorem realPathSubdeg_def (x : realPathSpan k V) :
    realPathSubdeg k V x =
      ((realPathBasis k V).repr x).support.sup fun p ↦ p.2.2.length := rfl

/-- `invol` preserves polynomial degree from `realPathSpan` to `ghostPathSpan`. -/
theorem ghostPathSubdeg_invol (x : realPathSpan k V) :
    ghostPathSubdeg k V ⟨invol k V x.1, invol_mem_ghostPathSpan k x.2⟩ =
      realPathSubdeg k V x := by
  have hrepr : (ghostPathBasis k V).repr ⟨invol k V x.1, invol_mem_ghostPathSpan k x.2⟩ =
      (realPathBasis k V).repr x := by
    apply (ghostPathBasis k V).repr.symm.injective
    apply Subtype.ext
    rw [LinearEquiv.symm_apply_apply]
    rw [Module.Basis.repr_symm_apply]
    change invol k V x.1 =
      (Finsupp.linearCombination k (ghostPathBasis k V) ((realPathBasis k V).repr x)).1
    rw [coe_eq_sum_realPathBasis_repr k V x, map_sum, Finsupp.linearCombination_apply,
      Finsupp.sum, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by
      rw [map_smul, invol_realPath, Submodule.coe_smul_of_tower, coe_ghostPathBasis]
  rw [ghostPathSubdeg, realPathSubdeg, hrepr]

/-- `invol` preserves polynomial degree from `ghostPathSpan` to `realPathSpan`. -/
theorem realPathSubdeg_invol (x : ghostPathSpan k V) :
    realPathSubdeg k V ⟨invol k V x.1, invol_mem_realPathSpan k x.2⟩ =
      ghostPathSubdeg k V x := by
  let y : realPathSpan k V := ⟨invol k V x.1, invol_mem_realPathSpan k x.2⟩
  have hx : x = ⟨invol k V y.1, invol_mem_ghostPathSpan k y.2⟩ :=
    Subtype.ext (invol_invol k x.1).symm
  rw [← ghostPathSubdeg_invol k V y, ← hx]

/-- Upper-bound characterization of `ghostPathSubdeg`: `ghostPathSubdeg k V x ≤ d` iff `x.1` lies
in the `k`-span of `ghostPath k p` with `p.length ≤ d`. -/
theorem ghostPathSubdeg_le_iff (x : ghostPathSpan k V) (d : ℕ) :
    ghostPathSubdeg k V x ≤ d ↔
      x.1 ∈ Submodule.span k
        {z | ∃ (u w : V) (p : Path u w), p.length ≤ d ∧ z = ghostPath k p} := by
  rw [ghostPathSubdeg, Finset.sup_le_iff]
  constructor
  · intro hle
    rw [coe_eq_sum_ghostPathBasis_repr k V x]
    refine Submodule.sum_mem _ fun p hp ↦ ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p.1, p.2.1, p.2.2, hle p hp, rfl⟩)
  · intro hmem p hp
    have hc : (ghostPathBasis k V).repr x p ≠ 0 := Finsupp.mem_support_iff.mp hp
    by_contra hgt
    have hd_lt : d < p.2.2.length := Nat.lt_of_not_ge hgt
    have hzero : ∀ z ∈ Submodule.span k
        {z | ∃ (u w : V) (q : Path u w), q.length ≤ d ∧ z = ghostPath k q},
        gradeProj k V 0 (realPath k p.2.2 * z) = 0 := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨u, w, q, hqd, rfl⟩ := h
        classical
        have hne : (⟨u, w, q⟩ : TauCeti.Quiver.TotalPath V) ≠ p := by
          rintro rfl
          dsimp only at hd_lt
          omega
        rw [gradeProj_zero_realPath_mul_ghostPath k p ⟨u, w, q⟩, ite_eq_right hne]
      | zero => rw [mul_zero, map_zero]
      | add _ _ _ _ ih₁ ih₂ => rw [mul_add, map_add, ih₁, ih₂, add_zero]
      | smul r _ _ ih => rw [mul_smul_comm, map_smul, ih, smul_zero]
    have h1 := hzero x.1 hmem
    rw [gradeProj_zero_realPath_mul_eq_repr_smul_vertex k V x p] at h1
    exact hc ((smul_vertex_eq_zero_iff k _ p.2.1).mp h1)

/-- Any basis path in the support of `x : ghostPathSpan k V` has length at most
`ghostPathSubdeg k V x`. -/
theorem length_le_ghostPathSubdeg_of_mem_support {x : ghostPathSpan k V}
    {p : TauCeti.Quiver.TotalPath V} (hp : p ∈ ((ghostPathBasis k V).repr x).support) :
    p.2.2.length ≤ ghostPathSubdeg k V x :=
  Finset.le_sup (f := fun t : TauCeti.Quiver.TotalPath V ↦ t.2.2.length) hp

end PathBases

end NonUnitalLeavittPathAlgebra

end PaperLib.Quiver
