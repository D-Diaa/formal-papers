module

public import PaperLib.Algebra.NonAssociative.BiHomTrialgebra.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Trace

/-!
# Isomorphism Invariants of BiHom-Associative Trialgebras

Linear-algebraic isomorphism invariants of BiHom-associative trialgebras over a field `K`:
preservation under `PaperLib.BiHomTrialgebraEquiv` of range ranks and traces of `α`, `β`, `α ∘ β`,
equality of the two twisting maps `α = β`, equality `⊣ = ⊢`, operation commutativity
(`OpCommutative`), product image span dimensions (`opImageSpan`), and left/right annihilator
dimensions (`leftAnnihilator`, `rightAnnihilator`).

## Main definitions

- `PaperLib.BiHomTrialgebraEquiv.OpCommutative`: commutativity predicate for a bilinear operation.
- `PaperLib.BiHomTrialgebraEquiv.opImageSpan`: submodule spanned by the image of a bilinear
  operation.
- `PaperLib.BiHomTrialgebraEquiv.leftAnnihilator`,
  `PaperLib.BiHomTrialgebraEquiv.rightAnnihilator`: left and right annihilator submodules of a
  bilinear operation.

## Main results

- `PaperLib.BiHomTrialgebraEquiv.finrank_range_alpha_eq`,
  `PaperLib.BiHomTrialgebraEquiv.finrank_range_beta_eq`,
  `PaperLib.BiHomTrialgebraEquiv.finrank_range_alpha_comp_beta_eq`,
  `PaperLib.BiHomTrialgebraEquiv.trace_alpha_eq`,
  `PaperLib.BiHomTrialgebraEquiv.trace_beta_eq`,
  `PaperLib.BiHomTrialgebraEquiv.trace_alpha_comp_beta_eq`,
  `PaperLib.BiHomTrialgebraEquiv.alpha_eq_beta_iff`,
  `PaperLib.BiHomTrialgebraEquiv.dashv_eq_vdash_iff`: invariance of twisting-map ranks, traces,
  twist equality, and operation coincidence.
- `PaperLib.BiHomTrialgebraEquiv.finrank_opImageSpan_dashv_eq`,
  `PaperLib.BiHomTrialgebraEquiv.finrank_opImageSpan_vdash_eq`,
  `PaperLib.BiHomTrialgebraEquiv.finrank_opImageSpan_bot_eq`: invariance of product image span
  dimensions.
- `PaperLib.BiHomTrialgebraEquiv.finrank_leftAnnihilator_dashv_eq`,
  `PaperLib.BiHomTrialgebraEquiv.finrank_leftAnnihilator_vdash_eq`,
  `PaperLib.BiHomTrialgebraEquiv.finrank_leftAnnihilator_bot_eq`,
  `PaperLib.BiHomTrialgebraEquiv.finrank_rightAnnihilator_dashv_eq`,
  `PaperLib.BiHomTrialgebraEquiv.finrank_rightAnnihilator_vdash_eq`,
  `PaperLib.BiHomTrialgebraEquiv.finrank_rightAnnihilator_bot_eq`: invariance of left and right
  annihilator dimensions.
- `PaperLib.BiHomTrialgebraEquiv.dashv_comm_iff`,
  `PaperLib.BiHomTrialgebraEquiv.vdash_comm_iff`,
  `PaperLib.BiHomTrialgebraEquiv.bot_comm_iff`: preservation and reflection of operation
  commutativity.

## References

- J.-L. Loday and M. Ronco, *Trialgebras and families of polytopes*, Contemp. Math. 346 (2004),
  369–398, DOI `10.1090/conm/346/06296`.
- G. Graziani, A. Makhlouf, C. Menini, and F. Panaite, *BiHom-Associative Algebras, BiHom-Lie
  Algebras and BiHom-Bialgebras*, SIGMA 11 (2015), 086, DOI `10.3842/sigma.2015.086`.
- R. García-Delgado, G. Salgado, and O. A. Sánchez-Valenzuela, *On 3-dimensional complex Hom-Lie
  algebras*, J. Algebra 555 (2020), 361–385, DOI `10.1016/j.jalgebra.2020.03.005`.
- S. Lang, *Algebra*, 3rd ed., Springer, New York, 2002, DOI `10.1007/978-1-4613-0041-0`.
-/

public section

universe u v w

namespace PaperLib

namespace BiHomTrialgebraEquiv

section OpSubmodules

/-- Commutativity of an `R`-bilinear operation `op`. -/
def OpCommutative {R : Type u} [CommRing R] {V : Type v} [AddCommGroup V] [Module R V]
    (op : V →ₗ[R] V →ₗ[R] V) : Prop :=
  ∀ x y : V, op x y = op y x

@[grind =]
theorem opCommutative_iff {R : Type u} [CommRing R] {V : Type v} [AddCommGroup V] [Module R V]
    {op : V →ₗ[R] V →ₗ[R] V} :
    OpCommutative op ↔ ∀ x y : V, op x y = op y x := by
  exact Iff.rfl

/-- Submodule spanned by the image of a bilinear operation `op`. -/
def opImageSpan (R : Type u) [CommRing R] {V : Type v} [AddCommGroup V] [Module R V]
    (op : V →ₗ[R] V →ₗ[R] V) : Submodule R V :=
  Submodule.span R (Set.range fun p : V × V ↦ op p.1 p.2)

/-- Definitional unfolding of `opImageSpan`. -/
theorem opImageSpan_def (R : Type u) [CommRing R] {V : Type v} [AddCommGroup V] [Module R V]
    (op : V →ₗ[R] V →ₗ[R] V) :
    opImageSpan R op = Submodule.span R (Set.range fun p : V × V ↦ op p.1 p.2) := by
  rfl

/-- Left annihilator submodule `{x | ∀ y, op x y = 0}` of a bilinear operation `op`. -/
def leftAnnihilator (R : Type u) [CommRing R] {V : Type v} [AddCommGroup V] [Module R V]
    (op : V →ₗ[R] V →ₗ[R] V) : Submodule R V where
  carrier := {x | ∀ y : V, op x y = 0}
  zero_mem' y := by simp
  add_mem' ha hb y := by simp [ha y, hb y]
  smul_mem' r a ha y := by simp [ha y]

@[grind =]
theorem mem_leftAnnihilator_iff {R : Type u} [CommRing R] {V : Type v} [AddCommGroup V]
    [Module R V] {op : V →ₗ[R] V →ₗ[R] V} {x : V} :
    x ∈ leftAnnihilator R op ↔ ∀ y : V, op x y = 0 := by
  exact Iff.rfl

/-- Right annihilator submodule `{y | ∀ x, op x y = 0}` of a bilinear operation `op`. -/
def rightAnnihilator (R : Type u) [CommRing R] {V : Type v} [AddCommGroup V] [Module R V]
    (op : V →ₗ[R] V →ₗ[R] V) : Submodule R V where
  carrier := {y | ∀ x : V, op x y = 0}
  zero_mem' x := by simp
  add_mem' ha hb x := by simp [ha x, hb x]
  smul_mem' r a ha x := by simp [ha x]

@[grind =]
theorem mem_rightAnnihilator_iff {R : Type u} [CommRing R] {V : Type v} [AddCommGroup V]
    [Module R V] {op : V →ₗ[R] V →ₗ[R] V} {y : V} :
    y ∈ rightAnnihilator R op ↔ ∀ x : V, op x y = 0 := by
  exact Iff.rfl

end OpSubmodules

section Invariants

variable {K : Type u} [Field K]
variable {A : Type v} [AddCommGroup A] [Module K A]
variable {B : Type w} [AddCommGroup B] [Module K B]
variable {T₁ : BiHomTrialgebra K A} {T₂ : BiHomTrialgebra K B}

private theorem conj_alpha (e : BiHomTrialgebraEquiv T₁ T₂) :
    e.toLinearEquiv.conj T₁.alpha = T₂.alpha := by
  ext y; simp [LinearEquiv.conj_apply_apply, e.coe_toLinearEquiv_symm]

private theorem conj_beta (e : BiHomTrialgebraEquiv T₁ T₂) :
    e.toLinearEquiv.conj T₁.beta = T₂.beta := by
  ext y; simp [LinearEquiv.conj_apply_apply, e.coe_toLinearEquiv_symm]

private theorem conj_alpha_comp_beta (e : BiHomTrialgebraEquiv T₁ T₂) :
    e.toLinearEquiv.conj (T₁.alpha.comp T₁.beta) = T₂.alpha.comp T₂.beta := by
  ext y; simp [LinearEquiv.conj_apply_apply, e.coe_toLinearEquiv_symm]

private theorem finrank_range_conj (e : A ≃ₗ[K] B) (f : A →ₗ[K] A) :
    Module.finrank K (LinearMap.range (e.conj f)) = Module.finrank K (LinearMap.range f) := by
  have hr : LinearMap.range (e.conj f) = (LinearMap.range f).map e.toLinearMap := by
    ext y
    simp only [LinearMap.mem_range, Submodule.mem_map, LinearEquiv.coe_coe,
      LinearEquiv.conj_apply_apply]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨f (e.symm x), ⟨e.symm x, rfl⟩, hx⟩,
      fun ⟨z, ⟨w, hw⟩, hz⟩ ↦ ⟨e w, by simpa [← hw] using hz⟩⟩
  rw [hr, LinearEquiv.finrank_map_eq]

/-- Range dimension of `α` is an isomorphism invariant. -/
theorem finrank_range_alpha_eq (e : BiHomTrialgebraEquiv T₁ T₂) :
    Module.finrank K (LinearMap.range T₁.alpha) =
      Module.finrank K (LinearMap.range T₂.alpha) := by
  rw [← e.conj_alpha, finrank_range_conj]

/-- Range dimension of `β` is an isomorphism invariant. -/
theorem finrank_range_beta_eq (e : BiHomTrialgebraEquiv T₁ T₂) :
    Module.finrank K (LinearMap.range T₁.beta) =
      Module.finrank K (LinearMap.range T₂.beta) := by
  rw [← e.conj_beta, finrank_range_conj]

/-- Range dimension of `α ∘ β` is an isomorphism invariant. -/
theorem finrank_range_alpha_comp_beta_eq (e : BiHomTrialgebraEquiv T₁ T₂) :
    Module.finrank K (LinearMap.range (T₁.alpha.comp T₁.beta)) =
      Module.finrank K (LinearMap.range (T₂.alpha.comp T₂.beta)) := by
  rw [← e.conj_alpha_comp_beta, finrank_range_conj]

/-- Trace of `α` is an isomorphism invariant. -/
theorem trace_alpha_eq (e : BiHomTrialgebraEquiv T₁ T₂) :
    LinearMap.trace K A T₁.alpha = LinearMap.trace K B T₂.alpha := by
  rw [← e.conj_alpha]
  exact (LinearMap.trace_conj' T₁.alpha e.toLinearEquiv).symm

/-- Trace of `β` is an isomorphism invariant. -/
theorem trace_beta_eq (e : BiHomTrialgebraEquiv T₁ T₂) :
    LinearMap.trace K A T₁.beta = LinearMap.trace K B T₂.beta := by
  rw [← e.conj_beta]
  exact (LinearMap.trace_conj' T₁.beta e.toLinearEquiv).symm

/-- Trace of `α ∘ β` is an isomorphism invariant. -/
theorem trace_alpha_comp_beta_eq (e : BiHomTrialgebraEquiv T₁ T₂) :
    LinearMap.trace K A (T₁.alpha.comp T₁.beta) =
      LinearMap.trace K B (T₂.alpha.comp T₂.beta) := by
  rw [← e.conj_alpha_comp_beta]
  exact (LinearMap.trace_conj' (T₁.alpha.comp T₁.beta) e.toLinearEquiv).symm

/-- Equality `α = β` is preserved and reflected by isomorphisms. -/
theorem alpha_eq_beta_iff (e : BiHomTrialgebraEquiv T₁ T₂) :
    T₁.alpha = T₁.beta ↔ T₂.alpha = T₂.beta := by
  rw [← e.conj_alpha, ← e.conj_beta]
  exact ⟨fun h ↦ h ▸ rfl, fun h ↦ e.toLinearEquiv.conj.injective h⟩

/-- Equality `dashv = vdash` is preserved and reflected by isomorphisms. -/
theorem dashv_eq_vdash_iff (e : BiHomTrialgebraEquiv T₁ T₂) :
    T₁.dashv = T₁.vdash ↔ T₂.dashv = T₂.vdash := by
  constructor
  · intro h
    ext x y
    apply e.symm.toLinearEquiv.injective
    have hs : e.symm (T₂.dashv x y) = T₁.dashv (e.symm x) (e.symm y) := e.symm.map_dashv x y
    have hv : e.symm (T₂.vdash x y) = T₁.vdash (e.symm x) (e.symm y) := e.symm.map_vdash x y
    rw [coe_toLinearEquiv, coe_toLinearEquiv, hs, hv, h]
  · intro h
    ext x y
    apply e.toLinearEquiv.injective
    simp [h]

private theorem finrank_opImageSpan_congr (op₁ : A →ₗ[K] A →ₗ[K] A)
    (op₂ : B →ₗ[K] B →ₗ[K] B) (e : A ≃ₗ[K] B)
    (hop : ∀ x y : A, e (op₁ x y) = op₂ (e x) (e y)) :
    Module.finrank K (opImageSpan K op₁) = Module.finrank K (opImageSpan K op₂) := by
  have hm : (opImageSpan K op₁).map e.toLinearMap = opImageSpan K op₂ := by
    rw [opImageSpan, opImageSpan, Submodule.map_span]
    congr 1
    ext z
    simp only [Set.mem_image, Set.mem_range, Prod.exists, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨w, ⟨x, y, rfl⟩, rfl⟩
      exact ⟨e x, e y, (hop x y).symm⟩
    · rintro ⟨u, v, rfl⟩
      refine ⟨op₁ (e.symm u) (e.symm v), ⟨e.symm u, e.symm v, rfl⟩, ?_⟩
      simp [hop]
  rw [← hm, LinearEquiv.finrank_map_eq]

private theorem finrank_leftAnnihilator_congr (op₁ : A →ₗ[K] A →ₗ[K] A)
    (op₂ : B →ₗ[K] B →ₗ[K] B) (e : A ≃ₗ[K] B)
    (hop : ∀ x y : A, e (op₁ x y) = op₂ (e x) (e y)) :
    Module.finrank K (leftAnnihilator K op₁) = Module.finrank K (leftAnnihilator K op₂) := by
  have hm : (leftAnnihilator K op₁).map e.toLinearMap = leftAnnihilator K op₂ := by
    ext b
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_leftAnnihilator_iff]
    constructor
    · rintro ⟨a, ha, rfl⟩ v
      have h0 := hop a (e.symm v)
      rw [ha (e.symm v), map_zero, e.apply_symm_apply] at h0
      exact h0.symm
    · intro hb
      refine ⟨e.symm b, fun y ↦ e.injective ?_, e.apply_symm_apply b⟩
      rw [hop, e.apply_symm_apply, map_zero]
      exact hb (e y)
  rw [← hm, LinearEquiv.finrank_map_eq]

private theorem finrank_rightAnnihilator_congr (op₁ : A →ₗ[K] A →ₗ[K] A)
    (op₂ : B →ₗ[K] B →ₗ[K] B) (e : A ≃ₗ[K] B)
    (hop : ∀ x y : A, e (op₁ x y) = op₂ (e x) (e y)) :
    Module.finrank K (rightAnnihilator K op₁) = Module.finrank K (rightAnnihilator K op₂) := by
  have hm : (rightAnnihilator K op₁).map e.toLinearMap = rightAnnihilator K op₂ := by
    ext b
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_rightAnnihilator_iff]
    constructor
    · rintro ⟨a, ha, rfl⟩ u
      have h0 := hop (e.symm u) a
      rw [ha (e.symm u), map_zero, e.apply_symm_apply] at h0
      exact h0.symm
    · intro hb
      refine ⟨e.symm b, fun x ↦ e.injective ?_, e.apply_symm_apply b⟩
      rw [hop, e.apply_symm_apply, map_zero]
      exact hb (e x)
  rw [← hm, LinearEquiv.finrank_map_eq]

/-- Product image span dimension of `⊣` is an isomorphism invariant. -/
theorem finrank_opImageSpan_dashv_eq (e : BiHomTrialgebraEquiv T₁ T₂) :
    Module.finrank K (opImageSpan K T₁.dashv) = Module.finrank K (opImageSpan K T₂.dashv) :=
  finrank_opImageSpan_congr T₁.dashv T₂.dashv e.toLinearEquiv e.map_dashv

/-- Product image span dimension of `⊢` is an isomorphism invariant. -/
theorem finrank_opImageSpan_vdash_eq (e : BiHomTrialgebraEquiv T₁ T₂) :
    Module.finrank K (opImageSpan K T₁.vdash) = Module.finrank K (opImageSpan K T₂.vdash) :=
  finrank_opImageSpan_congr T₁.vdash T₂.vdash e.toLinearEquiv e.map_vdash

/-- Product image span dimension of `⊥` is an isomorphism invariant. -/
theorem finrank_opImageSpan_bot_eq (e : BiHomTrialgebraEquiv T₁ T₂) :
    Module.finrank K (opImageSpan K T₁.bot) = Module.finrank K (opImageSpan K T₂.bot) :=
  finrank_opImageSpan_congr T₁.bot T₂.bot e.toLinearEquiv e.map_bot

/-- Left annihilator dimension of `⊣` is an isomorphism invariant. -/
theorem finrank_leftAnnihilator_dashv_eq (e : BiHomTrialgebraEquiv T₁ T₂) :
    Module.finrank K (leftAnnihilator K T₁.dashv) =
      Module.finrank K (leftAnnihilator K T₂.dashv) :=
  finrank_leftAnnihilator_congr T₁.dashv T₂.dashv e.toLinearEquiv e.map_dashv

/-- Left annihilator dimension of `⊢` is an isomorphism invariant. -/
theorem finrank_leftAnnihilator_vdash_eq (e : BiHomTrialgebraEquiv T₁ T₂) :
    Module.finrank K (leftAnnihilator K T₁.vdash) =
      Module.finrank K (leftAnnihilator K T₂.vdash) :=
  finrank_leftAnnihilator_congr T₁.vdash T₂.vdash e.toLinearEquiv e.map_vdash

/-- Left annihilator dimension of `⊥` is an isomorphism invariant. -/
theorem finrank_leftAnnihilator_bot_eq (e : BiHomTrialgebraEquiv T₁ T₂) :
    Module.finrank K (leftAnnihilator K T₁.bot) =
      Module.finrank K (leftAnnihilator K T₂.bot) :=
  finrank_leftAnnihilator_congr T₁.bot T₂.bot e.toLinearEquiv e.map_bot

/-- Right annihilator dimension of `⊣` is an isomorphism invariant. -/
theorem finrank_rightAnnihilator_dashv_eq (e : BiHomTrialgebraEquiv T₁ T₂) :
    Module.finrank K (rightAnnihilator K T₁.dashv) =
      Module.finrank K (rightAnnihilator K T₂.dashv) :=
  finrank_rightAnnihilator_congr T₁.dashv T₂.dashv e.toLinearEquiv e.map_dashv

/-- Right annihilator dimension of `⊢` is an isomorphism invariant. -/
theorem finrank_rightAnnihilator_vdash_eq (e : BiHomTrialgebraEquiv T₁ T₂) :
    Module.finrank K (rightAnnihilator K T₁.vdash) =
      Module.finrank K (rightAnnihilator K T₂.vdash) :=
  finrank_rightAnnihilator_congr T₁.vdash T₂.vdash e.toLinearEquiv e.map_vdash

/-- Right annihilator dimension of `⊥` is an isomorphism invariant. -/
theorem finrank_rightAnnihilator_bot_eq (e : BiHomTrialgebraEquiv T₁ T₂) :
    Module.finrank K (rightAnnihilator K T₁.bot) =
      Module.finrank K (rightAnnihilator K T₂.bot) :=
  finrank_rightAnnihilator_congr T₁.bot T₂.bot e.toLinearEquiv e.map_bot

/-- Commutativity of `⊣` is preserved and reflected by isomorphisms. -/
theorem dashv_comm_iff (e : BiHomTrialgebraEquiv T₁ T₂) :
    OpCommutative T₁.dashv ↔ OpCommutative T₂.dashv := by
  constructor
  · intro h x y
    simpa [← e.map_dashv] using congrArg e (h (e.symm x) (e.symm y))
  · intro h x y
    exact e.toLinearEquiv.injective (by simpa [e.map_dashv] using h (e x) (e y))

/-- Commutativity of `⊢` is preserved and reflected by isomorphisms. -/
theorem vdash_comm_iff (e : BiHomTrialgebraEquiv T₁ T₂) :
    OpCommutative T₁.vdash ↔ OpCommutative T₂.vdash := by
  constructor
  · intro h x y
    simpa [← e.map_vdash] using congrArg e (h (e.symm x) (e.symm y))
  · intro h x y
    exact e.toLinearEquiv.injective (by simpa [e.map_vdash] using h (e x) (e y))

/-- Commutativity of `⊥` is preserved and reflected by isomorphisms. -/
theorem bot_comm_iff (e : BiHomTrialgebraEquiv T₁ T₂) :
    OpCommutative T₁.bot ↔ OpCommutative T₂.bot := by
  constructor
  · intro h x y
    simpa [← e.map_bot] using congrArg e (h (e.symm x) (e.symm y))
  · intro h x y
    exact e.toLinearEquiv.injective (by simpa [e.map_bot] using h (e x) (e y))

end Invariants

end BiHomTrialgebraEquiv

end PaperLib
