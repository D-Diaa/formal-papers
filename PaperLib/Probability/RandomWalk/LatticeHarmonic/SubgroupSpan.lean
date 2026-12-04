module

public import PaperLib.Probability.RandomWalk.LatticeHarmonic.Rigidity

import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Additive Subgroup Real-Span Bases and Continuous Linear Character Extensions

This module constructs an `ℝ`-basis inside any `H : AddSubgroup (Fin d → ℤ)` for its real linear
span `latticeSpanSubmodule H` and defines a continuous `ℝ`-linear section `addMonoidHomToVec H`
that realizes every additive homomorphism `H →+ ℝ` as a dot product with a vector in
`latticeSpanSubmodule H`.

## Main declarations

- `ProbabilityTheory.latticeSpanSubmodule`, `ProbabilityTheory.latticeSpanSubmodule_def`,
  `ProbabilityTheory.mem_latticeSpanSubmodule_cast`: the real subspace `span_ℝ(H) ⊆ Fin d → ℝ`.
- `ProbabilityTheory.exists_pos_norm_le_sum_abs_dot_of_basis`,
  `ProbabilityTheory.exists_basis_in_addSubgroup`: extraction of a finite basis `b : Fin r → H`
  for `latticeSpanSubmodule H` together with a quantitative `ℓ^∞`-to-dot-product norm bound.
- `ProbabilityTheory.addMonoidHomToVec`, `ProbabilityTheory.addMonoidHomToVec_mem`,
  `ProbabilityTheory.continuous_addMonoidHomToVec`, `ProbabilityTheory.sum_mul_addMonoidHomToVec`,
  `ProbabilityTheory.exists_mem_latticeSpanSubmodule_dot_eq_of_addMonoidHom`,
  `ProbabilityTheory.eq_addMonoidHomToVec_of_mem`: explicit continuous linear section representing
  additive homomorphisms `H →+ ℝ` by unique vectors in `latticeSpanSubmodule H`.
-/

public section

namespace ProbabilityTheory

/-- Real linear span of an additive subgroup `H : AddSubgroup (Fin d → ℤ)` inside `Fin d → ℝ`. -/
def latticeSpanSubmodule {d : ℕ} (H : AddSubgroup (Fin d → ℤ)) : Submodule ℝ (Fin d → ℝ) :=
  Submodule.span ℝ ((fun x : Fin d → ℤ ↦ fun i : Fin d ↦ (x i : ℝ)) '' (H : Set (Fin d → ℤ)))

/-- Definitional expansion of `latticeSpanSubmodule`. -/
theorem latticeSpanSubmodule_def {d : ℕ} (H : AddSubgroup (Fin d → ℤ)) :
    latticeSpanSubmodule H =
      Submodule.span ℝ
        ((fun x : Fin d → ℤ ↦ fun i : Fin d ↦ (x i : ℝ)) '' (H : Set (Fin d → ℤ))) :=
  (rfl)

/-- The real cast of every element of `H` lies in `latticeSpanSubmodule H`. -/
theorem mem_latticeSpanSubmodule_cast {d : ℕ} (H : AddSubgroup (Fin d → ℤ)) (h : H) :
    (fun i : Fin d ↦ (h.1 i : ℝ)) ∈ latticeSpanSubmodule H :=
  Submodule.subset_span ⟨h.1, h.2, rfl⟩

private lemma exists_linearIndependent_in_addSubgroup {d : ℕ} (H : AddSubgroup (Fin d → ℤ)) :
    ∃ (r : ℕ) (b : Fin r → H),
      LinearIndependent ℝ (fun j : Fin r ↦ fun i : Fin d ↦ ((b j).1 i : ℝ)) ∧
        Submodule.span ℝ (Set.range (fun j : Fin r ↦ fun i : Fin d ↦ ((b j).1 i : ℝ))) =
          latticeSpanSubmodule H := by
  let castVec : (Fin d → ℤ) → Fin d → ℝ := fun x i ↦ (x i : ℝ)
  obtain ⟨t, ht_sub, ht_span, ht_indep⟩ :=
    exists_linearIndependent ℝ (castVec '' (H : Set (Fin d → ℤ)))
  have hfin : Finite t := ht_indep.finite
  let _ : Fintype t := Fintype.ofFinite t
  let e : t ≃ Fin (Fintype.card t) := Fintype.equivFin t
  have hex : ∀ j : Fin (Fintype.card t), ∃ h : H, castVec h.1 = (e.symm j).1 := fun j ↦ by
    obtain ⟨x, hxH, hxeq⟩ := ht_sub (e.symm j).2
    exact ⟨⟨x, hxH⟩, hxeq⟩
  let b : Fin (Fintype.card t) → H := fun j ↦ (hex j).choose
  have hb_eq : ∀ j, castVec (b j).1 = (e.symm j).1 := fun j ↦ (hex j).choose_spec
  refine ⟨Fintype.card t, b, ?_, ?_⟩
  · have hcomp : (fun j : Fin (Fintype.card t) ↦ castVec (b j).1) =
        ((↑) : t → Fin d → ℝ) ∘ e.symm := funext hb_eq
    rw [hcomp]; exact ht_indep.comp e.symm e.symm.injective
  · have hrange : Set.range (fun j : Fin (Fintype.card t) ↦ castVec (b j).1) = t := by
      ext v; constructor
      · rintro ⟨j, rfl⟩; change castVec (b j).1 ∈ t; rw [hb_eq j]; exact (e.symm j).2
      · intro hv; refine ⟨e ⟨v, hv⟩, ?_⟩; change castVec (b (e ⟨v, hv⟩)).1 = v; rw [hb_eq]; simp
    rw [hrange]; exact ht_span

private noncomputable def chosenRank {d : ℕ} (H : AddSubgroup (Fin d → ℤ)) : ℕ :=
  (exists_linearIndependent_in_addSubgroup H).choose

private noncomputable def chosenVecs {d : ℕ} (H : AddSubgroup (Fin d → ℤ)) :
    Fin (chosenRank H) → H :=
  (exists_linearIndependent_in_addSubgroup H).choose_spec.choose

private lemma chosenVecs_linearIndependent {d : ℕ} (H : AddSubgroup (Fin d → ℤ)) :
    LinearIndependent ℝ (fun j : Fin (chosenRank H) ↦ fun i : Fin d ↦ ((chosenVecs H j).1 i : ℝ)) :=
  (exists_linearIndependent_in_addSubgroup H).choose_spec.choose_spec.1

private lemma chosenVecs_span {d : ℕ} (H : AddSubgroup (Fin d → ℤ)) :
    Submodule.span ℝ
        (Set.range (fun j : Fin (chosenRank H) ↦ fun i : Fin d ↦ ((chosenVecs H j).1 i : ℝ))) =
      latticeSpanSubmodule H :=
  (exists_linearIndependent_in_addSubgroup H).choose_spec.choose_spec.2

private noncomputable def chosenBasis {d : ℕ} (H : AddSubgroup (Fin d → ℤ)) :
    Module.Basis (Fin (chosenRank H)) ℝ (latticeSpanSubmodule H) :=
  (Module.Basis.span (chosenVecs_linearIndependent H)).map
    (LinearEquiv.ofEq _ _ (chosenVecs_span H))

private lemma chosenBasis_apply {d : ℕ} (H : AddSubgroup (Fin d → ℤ))
    (j : Fin (chosenRank H)) (i : Fin d) :
    (chosenBasis H j : Fin d → ℝ) i = ((chosenVecs H j).1 i : ℝ) := by
  simp [chosenBasis]

private noncomputable def chosenDualVec {d : ℕ} (H : AddSubgroup (Fin d → ℤ))
    (j : Fin (chosenRank H)) : Fin d → ℝ :=
  let eL : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] (Fin d → ℝ) :=
    (EuclideanSpace.equiv (Fin d) ℝ).toLinearEquiv
  let W₂ : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    (latticeSpanSubmodule H).map eL.symm.toLinearMap
  let eW : latticeSpanSubmodule H ≃ₗ[ℝ] W₂ := eL.symm.submoduleMap (latticeSpanSubmodule H)
  let B₂ : Module.Basis (Fin (chosenRank H)) ℝ W₂ := (chosenBasis H).map eW
  let d₂ : W₂ := (InnerProductSpace.toDual ℝ W₂).symm
    ⟨B₂.coord j, (B₂.coord j).continuous_of_finiteDimensional⟩
  eL (d₂ : EuclideanSpace ℝ (Fin d))

private lemma chosenDualVec_mem {d : ℕ} (H : AddSubgroup (Fin d → ℤ))
    (j : Fin (chosenRank H)) : chosenDualVec H j ∈ latticeSpanSubmodule H := by
  dsimp only [chosenDualVec]
  set eL : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] (Fin d → ℝ) :=
    (EuclideanSpace.equiv (Fin d) ℝ).toLinearEquiv
  set W₂ : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    (latticeSpanSubmodule H).map eL.symm.toLinearMap
  set eW : latticeSpanSubmodule H ≃ₗ[ℝ] W₂ := eL.symm.submoduleMap (latticeSpanSubmodule H)
  set B₂ : Module.Basis (Fin (chosenRank H)) ℝ W₂ := (chosenBasis H).map eW
  set d₂ : W₂ := (InnerProductSpace.toDual ℝ W₂).symm
    ⟨B₂.coord j, (B₂.coord j).continuous_of_finiteDimensional⟩
  rcases d₂.2 with ⟨w, hw, hweq⟩
  rw [← hweq]
  change eL (eL.symm w) ∈ latticeSpanSubmodule H
  rw [eL.apply_symm_apply]
  exact hw

private lemma sum_chosenVecs_mul_chosenDualVec {d : ℕ} (H : AddSubgroup (Fin d → ℤ))
    (k j : Fin (chosenRank H)) :
    ∑ i : Fin d, ((chosenVecs H k).1 i : ℝ) * chosenDualVec H j i = if k = j then 1 else 0 := by
  dsimp only [chosenDualVec]
  set eL : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] (Fin d → ℝ) :=
    (EuclideanSpace.equiv (Fin d) ℝ).toLinearEquiv
  set W₂ : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    (latticeSpanSubmodule H).map eL.symm.toLinearMap
  set eW : latticeSpanSubmodule H ≃ₗ[ℝ] W₂ := eL.symm.submoduleMap (latticeSpanSubmodule H)
  set B₂ : Module.Basis (Fin (chosenRank H)) ℝ W₂ := (chosenBasis H).map eW
  set d₂ : W₂ := (InnerProductSpace.toDual ℝ W₂).symm
    ⟨B₂.coord j, (B₂.coord j).continuous_of_finiteDimensional⟩
  have hinner : inner ℝ d₂ (B₂ k) = B₂.coord j (B₂ k) :=
    InnerProductSpace.toDual_symm_apply
  have hcoord : B₂.coord j (B₂ k) = if k = j then 1 else 0 := by
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  have hdot : inner ℝ d₂ (B₂ k) =
      ∑ i : Fin d, ((chosenVecs H k).1 i : ℝ) * (eL (d₂ : EuclideanSpace ℝ (Fin d))) i := by
    change inner ℝ (d₂ : EuclideanSpace ℝ (Fin d)) (B₂ k : EuclideanSpace ℝ (Fin d)) = _
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    have hBk : ((B₂ k : EuclideanSpace ℝ (Fin d)) i) = ((chosenVecs H k).1 i : ℝ) := by
      have h1 : (B₂ k : EuclideanSpace ℝ (Fin d)) = eL.symm (chosenBasis H k : Fin d → ℝ) := rfl
      rw [h1]
      exact chosenBasis_apply H k i
    rw [hBk]
    rfl
  rw [← hdot, hinner, hcoord]

/-- Given a basis `b : Fin r → H` whose real casts form a `Module.Basis` of
`latticeSpanSubmodule H`, every vector `v ∈ latticeSpanSubmodule H` satisfies a quantitative
`ℓ^∞`-to-dot-product norm bound. -/
theorem exists_pos_norm_le_sum_abs_dot_of_basis {d r : ℕ} (H : AddSubgroup (Fin d → ℤ))
    (b : Fin r → H) (B : Module.Basis (Fin r) ℝ (latticeSpanSubmodule H))
    (hB : ∀ j i, (B j : Fin d → ℝ) i = ((b j).1 i : ℝ)) :
    ∃ C > 0, ∀ v ∈ latticeSpanSubmodule H,
      ‖v‖ ≤ C * ∑ j : Fin r, |∑ i : Fin d, ((b j).1 i : ℝ) * v i| := by
  let N : Seminorm ℝ (latticeSpanSubmodule H) :=
    { toFun := fun v ↦ ∑ j : Fin r, |∑ i : Fin d, ((b j).1 i : ℝ) * (v : Fin d → ℝ) i|
      map_zero' := by simp
      add_le' := fun u v ↦ by
        simp only [Submodule.coe_add, Pi.add_apply]
        calc ∑ j : Fin r, |∑ i : Fin d, ((b j).1 i : ℝ) * ((u : Fin d → ℝ) i + (v : Fin d → ℝ) i)|
            = ∑ j : Fin r, |(∑ i : Fin d, ((b j).1 i : ℝ) * (u : Fin d → ℝ) i) +
                (∑ i : Fin d, ((b j).1 i : ℝ) * (v : Fin d → ℝ) i)| :=
              Finset.sum_congr rfl fun _ _ ↦ by simp_rw [mul_add, Finset.sum_add_distrib]
          _ ≤ ∑ j : Fin r, (|∑ i : Fin d, ((b j).1 i : ℝ) * (u : Fin d → ℝ) i| +
                |∑ i : Fin d, ((b j).1 i : ℝ) * (v : Fin d → ℝ) i|) :=
              Finset.sum_le_sum fun _ _ ↦ abs_add_le _ _
          _ = _ := Finset.sum_add_distrib
      neg' := fun v ↦ by
        simp only [Submodule.coe_neg, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, abs_neg]
      smul' := fun a v ↦ by
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hmul : ∑ i : Fin d, ((b j).1 i : ℝ) * (a * (v : Fin d → ℝ) i) =
            a * ∑ i : Fin d, ((b j).1 i : ℝ) * (v : Fin d → ℝ) i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hmul, abs_mul] }
  have hN_def : ∀ v : latticeSpanSubmodule H, N v = 0 → v = 0 := fun v hv ↦ by
    have hj0 : ∀ j : Fin r, ∑ i : Fin d, ((b j).1 i : ℝ) * (v : Fin d → ℝ) i = 0 := fun j ↦
      abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hv
        j (Finset.mem_univ j))
    have hexp : (v : Fin d → ℝ) = ∑ j : Fin r, (B.repr v j) • (B j : Fin d → ℝ) := by
      have hval : ((∑ j : Fin r, (B.repr v j) • B j : latticeSpanSubmodule H) : Fin d → ℝ) =
          ∑ j : Fin r, (B.repr v j) • (B j : Fin d → ℝ) := by
        simp only [Submodule.coe_sum, SetLike.val_smul]
      rw [← hval]
      exact congrArg Subtype.val (B.sum_repr v).symm
    have hsq : ∑ i : Fin d, (v : Fin d → ℝ) i * (v : Fin d → ℝ) i = 0 := by
      calc ∑ i : Fin d, (v : Fin d → ℝ) i * (v : Fin d → ℝ) i
          = ∑ i : Fin d, (∑ j : Fin r, B.repr v j * (B j : Fin d → ℝ) i) *
              (v : Fin d → ℝ) i := Finset.sum_congr rfl fun i _ ↦ by
            have := congrFun hexp i
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
            rw [this]
        _ = ∑ i : Fin d, ∑ j : Fin r, B.repr v j * (((b j).1 i : ℝ) * (v : Fin d → ℝ) i) :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hB j i]; ring
        _ = ∑ j : Fin r, B.repr v j * (∑ i : Fin d, ((b j).1 i : ℝ) * (v : Fin d → ℝ) i) := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum]
        _ = 0 := by simp [hj0]
    ext i
    exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      mul_self_nonneg _).mp hsq i (Finset.mem_univ i))
  obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_mul_norm_le_seminorm_of_finiteDimensional N hN_def
  refine ⟨c⁻¹, inv_pos.mpr hc_pos, fun v hv ↦ ?_⟩
  have hle : c * ‖v‖ ≤ N ⟨v, hv⟩ := hc_le ⟨v, hv⟩
  rw [← div_eq_inv_mul, le_div_iff₀' hc_pos]
  exact hle

/-- Every additive subgroup `H : AddSubgroup (Fin d → ℤ)` admits a finite family `b : Fin r → H`
whose real casts form a `Module.Basis (Fin r) ℝ (latticeSpanSubmodule H)`, yielding a
quantitative dot-product norm bound on `latticeSpanSubmodule H`. -/
theorem exists_basis_in_addSubgroup {d : ℕ} (H : AddSubgroup (Fin d → ℤ)) :
    ∃ (r : ℕ) (b : Fin r → H) (B : Module.Basis (Fin r) ℝ (latticeSpanSubmodule H)),
      (∀ j i, (B j : Fin d → ℝ) i = ((b j).1 i : ℝ)) ∧
      ∃ C > 0, ∀ v ∈ latticeSpanSubmodule H,
        ‖v‖ ≤ C * ∑ j : Fin r, |∑ i : Fin d, ((b j).1 i : ℝ) * v i| :=
  ⟨chosenRank H, chosenVecs H, chosenBasis H, chosenBasis_apply H,
    exists_pos_norm_le_sum_abs_dot_of_basis H (chosenVecs H) (chosenBasis H) (chosenBasis_apply H)⟩

/-- Explicit continuous `ℝ`-linear section `(H → ℝ) →ₗ[ℝ] (Fin d → ℝ)` mapping into
`latticeSpanSubmodule H` and evaluating additive homomorphisms `H →+ ℝ` as dot products. -/
noncomputable def addMonoidHomToVec {d : ℕ} (H : AddSubgroup (Fin d → ℤ)) :
    (H → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun f := ∑ j : Fin (chosenRank H), (f (chosenVecs H j)) • chosenDualVec H j
  map_add' f g := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

private lemma addMonoidHomToVec_apply {d : ℕ} (H : AddSubgroup (Fin d → ℤ)) (f : H → ℝ) :
    addMonoidHomToVec H f =
      ∑ j : Fin (chosenRank H), (f (chosenVecs H j)) • chosenDualVec H j := rfl

/-- Every image of `addMonoidHomToVec H` lies in `latticeSpanSubmodule H`. -/
theorem addMonoidHomToVec_mem {d : ℕ} (H : AddSubgroup (Fin d → ℤ)) (f : H → ℝ) :
    addMonoidHomToVec H f ∈ latticeSpanSubmodule H := by
  rw [addMonoidHomToVec_apply]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (chosenDualVec_mem H j)

/-- `addMonoidHomToVec H` is continuous with respect to the product topology on `H → ℝ`. -/
theorem continuous_addMonoidHomToVec {d : ℕ} (H : AddSubgroup (Fin d → ℤ)) :
    Continuous (addMonoidHomToVec H) :=
  continuous_finsetSum Finset.univ fun j _ ↦
    (continuous_apply (chosenVecs H j)).smul continuous_const

private lemma exists_rat_proj_one : ∃ φ : ℝ →ₗ[ℚ] ℚ, φ 1 = 1 := by
  let L₁ : Submodule ℚ ℝ := Submodule.span ℚ {(1 : ℝ)}
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl L₁
  have hex : ∀ x : L₁, ∃ q : ℚ, (q : ℝ) = x.1 := fun x ↦ by
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp x.2
    exact ⟨q, by simpa [Rat.smul_def] using hq⟩
  let extract : L₁ → ℚ := fun x ↦ (hex x).choose
  have hextract : ∀ x : L₁, (extract x : ℝ) = x.1 := fun x ↦ (hex x).choose_spec
  let e : ℚ ≃ₗ[ℚ] L₁ :=
    { toFun := fun q ↦ ⟨(q : ℝ), Submodule.mem_span_singleton.mpr ⟨q, by simp⟩⟩
      map_add' := fun a b ↦ by ext; simp
      map_smul' := fun a b ↦ by ext; simp [Rat.smul_def]
      invFun := extract
      left_inv := fun q ↦ Rat.cast_injective (hextract ⟨(q : ℝ), _⟩)
      right_inv := fun x ↦ Subtype.ext (hextract x) }
  let φ : ℝ →ₗ[ℚ] ℚ := e.symm.toLinearMap.comp (L₁.projectionOnto Q hQ)
  refine ⟨φ, ?_⟩
  have hproj : L₁.projectionOnto Q hQ (1 : ℝ) = ⟨1, Submodule.subset_span rfl⟩ :=
    L₁.projectionOnto_apply_of_mem_left hQ (Submodule.subset_span rfl)
  have he1 : e 1 = ⟨1, Submodule.subset_span rfl⟩ := by ext; simp [e]
  calc φ 1 = e.symm (L₁.projectionOnto Q hQ 1) := rfl
    _ = e.symm (e 1) := by rw [hproj, ← he1]
    _ = 1 := e.symm_apply_apply 1

/-- Every additive homomorphism `L : H →+ ℝ` is represented by `addMonoidHomToVec H L` via the
standard dot product. -/
theorem sum_mul_addMonoidHomToVec {d : ℕ} (H : AddSubgroup (Fin d → ℤ))
    (L : AddMonoidHom H ℝ) (h : H) :
    ∑ i : Fin d, (h.1 i : ℝ) * addMonoidHomToVec H L i = L h := by
  have hbasis : ∀ k : Fin (chosenRank H),
      ∑ i : Fin d, ((chosenVecs H k).1 i : ℝ) * addMonoidHomToVec H L i =
        L (chosenVecs H k) := fun k ↦ by
    rw [addMonoidHomToVec_apply]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ j : Fin (chosenRank H),
        ∑ i : Fin d, ((chosenVecs H k).1 i : ℝ) * (L (chosenVecs H j) * chosenDualVec H j i) =
          L (chosenVecs H j) * (if k = j then 1 else 0) := fun j ↦ by
      calc ∑ i : Fin d, ((chosenVecs H k).1 i : ℝ) * (L (chosenVecs H j) * chosenDualVec H j i)
          = L (chosenVecs H j) *
              ∑ i : Fin d, ((chosenVecs H k).1 i : ℝ) * chosenDualVec H j i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = L (chosenVecs H j) * (if k = j then 1 else 0) := by
            rw [sum_chosenVecs_mul_chosenDualVec]
    simp_rw [hterm]; simp
  let B := chosenBasis H
  let hv_mem : (fun i : Fin d ↦ (h.1 i : ℝ)) ∈ latticeSpanSubmodule H :=
    mem_latticeSpanSubmodule_cast H h
  let c : Fin (chosenRank H) → ℝ := fun k ↦ B.coord k ⟨fun i ↦ (h.1 i : ℝ), hv_mem⟩
  have h_real_rep : ∀ i : Fin d,
      (h.1 i : ℝ) = ∑ k : Fin (chosenRank H), c k * ((chosenVecs H k).1 i : ℝ) := fun i ↦ by
    have hv_eq : (⟨fun i ↦ (h.1 i : ℝ), hv_mem⟩ : latticeSpanSubmodule H) =
        ∑ k : Fin (chosenRank H), c k • B k := by
      simp_rw [c, Module.Basis.coord_apply, B.sum_repr]
    have hi := congrFun (congrArg Subtype.val hv_eq) i
    simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      at hi
    rw [hi]; exact Finset.sum_congr rfl fun k _ ↦ by rw [chosenBasis_apply]
  obtain ⟨φ, hφ1⟩ := exists_rat_proj_one
  let q : Fin (chosenRank H) → ℚ := fun k ↦ φ (c k)
  have h_rat_rep : ∀ i : Fin d,
      (h.1 i : ℚ) = ∑ k : Fin (chosenRank H), q k * ((chosenVecs H k).1 i : ℚ) := fun i ↦ by
    have hi_q : ((h.1 i : ℚ) • (1 : ℝ)) =
        ∑ k : Fin (chosenRank H), (((chosenVecs H k).1 i : ℚ) • c k) := by
      simpa [Rat.smul_def, mul_comm] using h_real_rep i
    have hphi := congrArg φ hi_q
    simp only [map_sum, map_smul, smul_eq_mul, hφ1, mul_one] at hphi
    rw [hphi]; exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm]
  let D : ℕ := ∏ k : Fin (chosenRank H), (q k).den
  have hD_pos : 0 < D := Finset.prod_pos fun k _ ↦ (q k).pos
  let m : Fin (chosenRank H) → ℤ := fun k ↦ (q k).num * ((D / (q k).den : ℕ) : ℤ)
  have hm_rat : ∀ k : Fin (chosenRank H), (m k : ℚ) = (D : ℚ) * q k := fun k ↦ by
    have hdvd : (q k).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
    have hden_ne : ((q k).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q k).den_nz
    have hmul : (m k : ℚ) * ((q k).den : ℚ) = (D : ℚ) * (q k).num := by
      dsimp only [m]
      rw [Int.cast_mul, Int.cast_natCast, mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel hdvd,
        mul_comm ((q k).num : ℚ)]
    apply mul_right_cancel₀ hden_ne
    calc (m k : ℚ) * ((q k).den : ℚ) = (D : ℚ) * (q k).num := hmul
      _ = (D : ℚ) * (q k * ((q k).den : ℚ)) := by rw [Rat.mul_den_eq_num]
      _ = ((D : ℚ) * q k) * ((q k).den : ℚ) := by ring
  have hcoe_sum : ∀ i : Fin d, (↑(∑ k : Fin (chosenRank H), m k • chosenVecs H k) : Fin d → ℤ) i =
      ∑ k : Fin (chosenRank H), m k * (chosenVecs H k).1 i := fun i ↦ by
    change (H.subtype (∑ k : Fin (chosenRank H), m k • chosenVecs H k)) i = _
    rw [map_sum]
    simp [Finset.sum_apply]
  have h_int_comb : (D : ℤ) • h = ∑ k : Fin (chosenRank H), m k • chosenVecs H k := by
    apply Subtype.ext; ext i
    rw [AddSubgroup.coe_zsmul, Pi.smul_apply, smul_eq_mul, hcoe_sum i]
    apply Int.cast_injective (α := ℚ)
    have hqi := congrArg (fun z : ℚ ↦ (D : ℚ) * z) (h_rat_rep i)
    simp only [Finset.mul_sum] at hqi
    push_cast
    rw [hqi]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hm_rat k]; ring
  have hL_comb : (D : ℝ) * L h = ∑ k : Fin (chosenRank H), (m k : ℝ) * L (chosenVecs H k) := by
    have hL := congrArg L h_int_comb
    simp only [map_zsmul, map_sum, zsmul_eq_mul, Int.cast_natCast] at hL
    exact hL
  have hdot_comb :
      (D : ℝ) * (∑ i : Fin d, (h.1 i : ℝ) * addMonoidHomToVec H L i) =
        ∑ k : Fin (chosenRank H), (m k : ℝ) * L (chosenVecs H k) := by
    have h_int_i : ∀ i : Fin d,
        (D : ℝ) * (h.1 i : ℝ) = ∑ k : Fin (chosenRank H), (m k : ℝ) * ((chosenVecs H k).1 i : ℝ) :=
      fun i ↦ by
        have hcomp := congrArg (fun z : H ↦ (z.1 i : ℝ)) h_int_comb
        rw [AddSubgroup.coe_zsmul, Pi.smul_apply, smul_eq_mul, hcoe_sum i] at hcomp
        simpa using hcomp
    calc (D : ℝ) * (∑ i : Fin d, (h.1 i : ℝ) * addMonoidHomToVec H L i)
        = ∑ i : Fin d, ((D : ℝ) * (h.1 i : ℝ)) * addMonoidHomToVec H L i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ i : Fin d, (∑ k : Fin (chosenRank H), (m k : ℝ) * ((chosenVecs H k).1 i : ℝ)) *
            addMonoidHomToVec H L i :=
          Finset.sum_congr rfl fun i _ ↦ by rw [h_int_i i]
      _ = ∑ i : Fin d, ∑ k : Fin (chosenRank H),
            (m k : ℝ) * (((chosenVecs H k).1 i : ℝ) * addMonoidHomToVec H L i) :=
          Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ k : Fin (chosenRank H),
            (m k : ℝ) * (∑ i : Fin d, ((chosenVecs H k).1 i : ℝ) * addMonoidHomToVec H L i) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.mul_sum]
      _ = ∑ k : Fin (chosenRank H), (m k : ℝ) * L (chosenVecs H k) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hbasis k]
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hD_pos.ne') (hdot_comb.trans hL_comb.symm)

/-- Existence of a representative vector `v ∈ latticeSpanSubmodule H` for any additive homomorphism
`L : H →+ ℝ`. -/
theorem exists_mem_latticeSpanSubmodule_dot_eq_of_addMonoidHom {d : ℕ}
    (H : AddSubgroup (Fin d → ℤ)) (L : AddMonoidHom H ℝ) :
    ∃ v ∈ latticeSpanSubmodule H, ∀ h : H, ∑ i : Fin d, (h.1 i : ℝ) * v i = L h :=
  ⟨addMonoidHomToVec H L, addMonoidHomToVec_mem H L, sum_mul_addMonoidHomToVec H L⟩

/-- Uniqueness of the representative in `latticeSpanSubmodule H` for an additive homomorphism
`L : H →+ ℝ`. -/
theorem eq_addMonoidHomToVec_of_mem {d : ℕ} (H : AddSubgroup (Fin d → ℤ))
    (L : AddMonoidHom H ℝ) {v : Fin d → ℝ} (hv : v ∈ latticeSpanSubmodule H)
    (hdot : ∀ h : H, ∑ i : Fin d, (h.1 i : ℝ) * v i = L h) :
    v = addMonoidHomToVec H L := by
  obtain ⟨r, b, B, hB, C, -, hbound⟩ := exists_basis_in_addSubgroup H
  have hdiff_mem : v - addMonoidHomToVec H L ∈ latticeSpanSubmodule H :=
    Submodule.sub_mem _ hv (addMonoidHomToVec_mem H L)
  have hzero : ∀ j : Fin r, ∑ i : Fin d, ((b j).1 i : ℝ) * (v - addMonoidHomToVec H L) i = 0 :=
    fun j ↦ by
      simp_rw [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hdot (b j),
        sum_mul_addMonoidHomToVec H L (b j), sub_self]
  have hle := hbound (v - addMonoidHomToVec H L) hdiff_mem
  simp only [hzero, abs_zero, Finset.sum_const_zero, mul_zero] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

end ProbabilityTheory
