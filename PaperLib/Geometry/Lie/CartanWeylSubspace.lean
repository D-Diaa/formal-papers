/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lie.HadamardSymmetricSpace

/-!
# Cartan Subspaces, Weyl Groups, and Weyl Chamber Cross-Sections

For a matrix Lie subgroup `G ≤ GL n ℂ`, let `K = G ⊓ U(n)` (`Matrix.hadamardSymmetricMaxCompact G`)
and `𝔭 = Lie G ∩ Herm(n)` (`Matrix.hadamardSymmetricHermLieAlg G`). This module formalizes:

* **Hermitian congruence action** (`Matrix.hermConjGL`, `Matrix.hermConjLinearEquiv`): the linear
  isometric action `X ↦ g * X * gᴴ` of `g : GL n ℂ` on `HermMatrix n`.
* **Cartan subspaces** (`Matrix.IsCartanSubspace`): maximal pairwise-commuting real subspaces
  `AA ≤ 𝔭`, finite-dimensional existence (`Matrix.exists_isCartanSubspace`), and a concrete
  sharpness witness (`Matrix.not_isCartanSubspace_bot_fin_two`).
* **Weyl groups** (`Matrix.weylNormalizer`, `Matrix.weylCentralizerSubgroup`,
  `Matrix.weylCentralizer`, `Matrix.WeylGroup`, `Matrix.weylGroupActHom`): the quotient
  `N_K(AA) / Z_K(AA)` acting faithfully on `AA`.
* **Weyl chamber cross-sections** (`Matrix.WeylChamberCrossSection`): closed convex cones
  `C ⊆ AA` equipped with continuous `K`-orbit selectors `s : 𝔭 → C`, together with orbit
  invariance (`Matrix.WeylChamberCrossSection.map_hermConj`), idempotence on `C`
  (`Matrix.WeylChamberCrossSection.map_eq_self_of_mem`), and norm preservation
  (`Matrix.WeylChamberCrossSection.norm_map_eq`).

All proofs use only standard Lean axioms.

## Main declarations

* `Matrix.hermConjGL`, `Matrix.hermConjLinearEquiv`, `Matrix.continuous_hermConjGL`,
  `Matrix.norm_hermConjGL_of_mem_unitary`.
* `Matrix.IsCartanSubspace`, `Matrix.exists_isCartanSubspace`,
  `Matrix.not_isCartanSubspace_bot_fin_two`.
* `Matrix.weylNormalizer`, `Matrix.weylCentralizerSubgroup`, `Matrix.weylCentralizer`,
  `Matrix.WeylGroup`, `Matrix.weylGroupActHom`.
* `Matrix.WeylChamberCrossSection`, `Matrix.WeylChamberCrossSection.exists_unitary_eq_map`,
  `Matrix.WeylChamberCrossSection.map_hermConj`,
  `Matrix.WeylChamberCrossSection.map_eq_self_of_mem`,
  `Matrix.WeylChamberCrossSection.norm_map_eq`,
  `Matrix.WeylChamberCrossSection.map_surjective_onto_chamber`.

## Formalization notes

None.
-/

public section

noncomputable section

open Matrix Set TopologicalSpace PaperLib.Matrix
open scoped ComplexOrder MatrixOrder Topology

namespace Matrix

/-! ### 1. Hermitian Conjugation Action and Cartan Subspaces -/

section CartanAndWeyl

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Congruence action `X ↦ g * X * gᴴ` of `g : GL n ℂ` on `HermMatrix n`. -/
def hermConjGL (g : GL n ℂ) (X : HermMatrix n) : HermMatrix n :=
  ⟨(g : Matrix n n ℂ) * X.val * (g : Matrix n n ℂ)ᴴ, isHermitian_gl_conj X.isHerm⟩

/-- Definitional unfolding of `Matrix.hermConjGL`. -/
theorem hermConjGL_def (g : GL n ℂ) (X : HermMatrix n) :
    hermConjGL g X =
      ⟨(g : Matrix n n ℂ) * X.val * (g : Matrix n n ℂ)ᴴ, isHermitian_gl_conj X.isHerm⟩ := by
  rw [hermConjGL]

/-- Underlying matrix of `Matrix.hermConjGL g X`. -/
@[simp]
theorem val_hermConjGL (g : GL n ℂ) (X : HermMatrix n) :
    (hermConjGL g X).val = (g : Matrix n n ℂ) * X.val * (g : Matrix n n ℂ)ᴴ := by
  rw [hermConjGL_def]

/-- Congruence by `1 : GL n ℂ` acts as the identity on `HermMatrix n`. -/
@[simp]
theorem hermConjGL_one (X : HermMatrix n) : hermConjGL (1 : GL n ℂ) X = X :=
  HermMatrix.ext (by simp)

/-- Congruence action `Matrix.hermConjGL` satisfies `(g * h) • X = g • (h • X)`. -/
theorem hermConjGL_mul (g h : GL n ℂ) (X : HermMatrix n) :
    hermConjGL (g * h) X = hermConjGL g (hermConjGL h X) := by
  ext i j
  simp only [val_hermConjGL, Units.val_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Congruence action `Matrix.hermConjGL g` distributes over addition. -/
@[simp]
theorem hermConjGL_add (g : GL n ℂ) (X Y : HermMatrix n) :
    hermConjGL g (X + Y) = hermConjGL g X + hermConjGL g Y := by
  ext i j
  simp [Matrix.mul_add, Matrix.add_mul]

/-- Congruence action `Matrix.hermConjGL g` commutes with real scalar multiplication. -/
@[simp]
theorem hermConjGL_smul (g : GL n ℂ) (c : ℝ) (X : HermMatrix n) :
    hermConjGL g (c • X) = c • hermConjGL g X := by
  ext i j
  simp

/-- The linear automorphism `X ↦ g * X * gᴴ` on `HermMatrix n`. -/
def hermConjLinearEquiv (g : GL n ℂ) : HermMatrix n ≃ₗ[ℝ] HermMatrix n where
  toFun := hermConjGL g
  map_add' := hermConjGL_add g
  map_smul' := hermConjGL_smul g
  invFun := hermConjGL g⁻¹
  left_inv X := by
    rw [← hermConjGL_mul, inv_mul_cancel, hermConjGL_one]
  right_inv X := by
    rw [← hermConjGL_mul, mul_inv_cancel, hermConjGL_one]

/-- Definitional unfolding of `Matrix.hermConjLinearEquiv`. -/
theorem hermConjLinearEquiv_def (g : GL n ℂ) :
    (hermConjLinearEquiv g : HermMatrix n → HermMatrix n) = hermConjGL g := by
  rw [hermConjLinearEquiv]; rfl

/-- Coercion of `Matrix.hermConjLinearEquiv g` to a function equals `Matrix.hermConjGL g`. -/
@[simp]
theorem coe_hermConjLinearEquiv (g : GL n ℂ) :
    ⇑(hermConjLinearEquiv g) = hermConjGL g :=
  hermConjLinearEquiv_def g

/-- Coercion of `(Matrix.hermConjLinearEquiv g).symm` equals `Matrix.hermConjGL g⁻¹`. -/
@[simp]
theorem coe_hermConjLinearEquiv_symm (g : GL n ℂ) :
    ⇑(hermConjLinearEquiv g).symm = hermConjGL g⁻¹ := by
  rw [hermConjLinearEquiv]; rfl

/-- Left inverse identity `hermConjGL g⁻¹ (hermConjGL g X) = X`. -/
theorem hermConjGL_inv_hermConjGL (g : GL n ℂ) (X : HermMatrix n) :
    hermConjGL g⁻¹ (hermConjGL g X) = X :=
  (hermConjLinearEquiv g).left_inv X

/-- Right inverse identity `hermConjGL g (hermConjGL g⁻¹ X) = X`. -/
theorem hermConjGL_hermConjGL_inv (g : GL n ℂ) (X : HermMatrix n) :
    hermConjGL g (hermConjGL g⁻¹ X) = X :=
  (hermConjLinearEquiv g).right_inv X

/-- For every `g : GL n ℂ`, `Matrix.hermConjGL g` is continuous on `HermMatrix n`. -/
theorem continuous_hermConjGL (g : GL n ℂ) : Continuous (hermConjGL g) := by
  have heq : hermConjGL g = fun X : HermMatrix n ↦
      HermMatrix.hermitianizeCLM (fun i j ↦ (hermConjGL g X).val i j) := by
    funext X
    apply HermMatrix.ext
    rw [HermMatrix.hermitianizeCLM_apply,
      show Matrix.of (fun i j ↦ (hermConjGL g X).val i j) = (hermConjGL g X).val from
        Matrix.ext fun _ _ ↦ rfl,
      HermMatrix.val_hermitianize_of_isHermitian (hermConjGL g X).isHerm]
  rw [heq]
  refine HermMatrix.hermitianizeCLM.continuous.comp
    (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
  simp only [val_hermConjGL]
  have hmat : Continuous (fun X : HermMatrix n ↦
      (g : Matrix n n ℂ) * X.val * (g : Matrix n n ℂ)ᴴ) :=
    (continuous_const.mul HermMatrix.continuous_val).mul continuous_const
  exact (continuous_apply j).comp ((continuous_apply i).comp hmat)

/-- For `u ∈ unitaryMatrixSubgroup n`, the inverse matrix equals `uᴴ`. -/
theorem coe_inv_eq_conjTranspose_of_mem_unitary {u : GL n ℂ}
    (hu : u ∈ unitaryMatrixSubgroup n) :
    ((u⁻¹ : GL n ℂ) : Matrix n n ℂ) = (u : Matrix n n ℂ)ᴴ := by
  rw [mem_unitaryMatrixSubgroup_iff, star_eq_conjTranspose] at hu
  rw [Matrix.coe_units_inv]
  exact Matrix.inv_eq_left_inv hu

/-- For `u ∈ unitaryMatrixSubgroup n`, `uᴴ * u = 1`. -/
theorem conjTranspose_mul_self_of_mem_unitary {u : GL n ℂ}
    (hu : u ∈ unitaryMatrixSubgroup n) :
    (u : Matrix n n ℂ)ᴴ * (u : Matrix n n ℂ) = 1 := by
  rw [mem_unitaryMatrixSubgroup_iff, star_eq_conjTranspose] at hu
  exact hu

/-- For `u ∈ unitaryMatrixSubgroup n`, `u * uᴴ = 1`. -/
theorem self_mul_conjTranspose_of_mem_unitary {u : GL n ℂ}
    (hu : u ∈ unitaryMatrixSubgroup n) :
    (u : Matrix n n ℂ) * (u : Matrix n n ℂ)ᴴ = 1 := by
  rw [← coe_inv_eq_conjTranspose_of_mem_unitary hu, ← Units.val_mul, mul_inv_cancel, Units.val_one]

/-- Conjugation by `k ∈ hadamardSymmetricMaxCompact G` preserves `hadamardSymmetricHermLieAlg G`. -/
theorem hermConjGL_mem_hadamardSymmetricHermLieAlg {G : Subgroup (GL n ℂ)} [IsMatrixLieGroup G]
    {k : GL n ℂ} (hk : k ∈ hadamardSymmetricMaxCompact G) {X : HermMatrix n}
    (hX : X ∈ hadamardSymmetricHermLieAlg G) :
    hermConjGL k X ∈ hadamardSymmetricHermLieAlg G := by
  rw [hermConjGL_def]
  exact conj_mem_hadamardSymmetricHermLieAlg hk hX

/-- Unitary congruence preserves the Frobenius norm on `HermMatrix n`. -/
theorem norm_hermConjGL_of_mem_unitary {u : GL n ℂ} (hu : u ∈ unitaryMatrixSubgroup n)
    (X : HermMatrix n) : ‖hermConjGL u X‖ = ‖X‖ := by
  have hsq : ‖hermConjGL u X‖ ^ 2 = ‖X‖ ^ 2 := by
    rw [HermMatrix.norm_sq_eq_sum_normSq, HermMatrix.norm_sq_eq_sum_normSq,
      ← HermMatrix.frobNormSq_def, ← HermMatrix.frobNormSq_def,
      HermMatrix.frobNormSq_eq_re_trace_conjTranspose_mul,
      HermMatrix.frobNormSq_eq_re_trace_conjTranspose_mul, val_hermConjGL]
    have h1 : ((u : Matrix n n ℂ) * X.val * (u : Matrix n n ℂ)ᴴ)ᴴ *
        ((u : Matrix n n ℂ) * X.val * (u : Matrix n n ℂ)ᴴ) =
        (u : Matrix n n ℂ) * (X.valᴴ * X.val) * (u : Matrix n n ℂ)ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      congr 1; congr 1
      calc (u : Matrix n n ℂ)ᴴ * ((u : Matrix n n ℂ) * (X.val * (u : Matrix n n ℂ)ᴴ))
          = ((u : Matrix n n ℂ)ᴴ * (u : Matrix n n ℂ)) * (X.val * (u : Matrix n n ℂ)ᴴ) := by
              rw [← Matrix.mul_assoc]
        _ = X.val * (u : Matrix n n ℂ)ᴴ := by
              rw [conjTranspose_mul_self_of_mem_unitary hu, Matrix.one_mul]
    rw [h1, Matrix.trace_mul_cycle, conjTranspose_mul_self_of_mem_unitary hu, Matrix.one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- A **Cartan subspace** of `hadamardSymmetricHermLieAlg G` is a maximal pairwise-commuting
real subspace `AA ≤ hadamardSymmetricHermLieAlg G`. -/
@[expose] def IsCartanSubspace (G : Subgroup (GL n ℂ)) [IsMatrixLieGroup G]
    (AA : Submodule ℝ (HermMatrix n)) : Prop :=
  AA ≤ hadamardSymmetricHermLieAlg G ∧
    (∀ X ∈ AA, ∀ Y ∈ AA, Commute X.val Y.val) ∧
    (∀ Z ∈ hadamardSymmetricHermLieAlg G, (∀ X ∈ AA, Commute Z.val X.val) → Z ∈ AA)

/-- Definitional unfolding of `Matrix.IsCartanSubspace`. -/
theorem isCartanSubspace_def (G : Subgroup (GL n ℂ)) [IsMatrixLieGroup G]
    (AA : Submodule ℝ (HermMatrix n)) :
    IsCartanSubspace G AA ↔
      AA ≤ hadamardSymmetricHermLieAlg G ∧
        (∀ X ∈ AA, ∀ Y ∈ AA, Commute X.val Y.val) ∧
        (∀ Z ∈ hadamardSymmetricHermLieAlg G, (∀ X ∈ AA, Commute Z.val X.val) → Z ∈ AA) := by
  rw [IsCartanSubspace]

/-- Every matrix Lie subgroup `G ≤ GL n ℂ` admits a Cartan subspace inside
`hadamardSymmetricHermLieAlg G`. -/
theorem exists_isCartanSubspace (G : Subgroup (GL n ℂ)) [IsMatrixLieGroup G] :
    ∃ AA : Submodule ℝ (HermMatrix n), IsCartanSubspace G AA := by
  let IsComm (A : Submodule ℝ (HermMatrix n)) : Prop :=
    A ≤ hadamardSymmetricHermLieAlg G ∧ ∀ X ∈ A, ∀ Y ∈ A, Commute X.val Y.val
  let S : Set ℕ := { d : ℕ | ∃ A : Submodule ℝ (HermMatrix n), IsComm A ∧ Module.finrank ℝ A = d }
  have hS_ne : S.Nonempty :=
    ⟨0, ⊥, ⟨bot_le, fun _ hX _ _ ↦ by simp only [Submodule.mem_bot] at hX; simp [hX]⟩, by simp⟩
  have hS_bdd : BddAbove S := by
    refine ⟨Module.finrank ℝ (HermMatrix n), ?_⟩
    rintro d ⟨A, _, rfl⟩
    exact Submodule.finrank_le A
  obtain ⟨AA, hAA_comm, hAA_dim⟩ := Nat.sSup_mem hS_ne hS_bdd
  refine ⟨AA, hAA_comm.1, hAA_comm.2, fun Z hZ hcommZ ↦ ?_⟩
  let AA' : Submodule ℝ (HermMatrix n) := AA ⊔ Submodule.span ℝ {Z}
  have hAA'_le : AA' ≤ hadamardSymmetricHermLieAlg G :=
    sup_le hAA_comm.1 (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hZ))
  have hAA'_comm : ∀ U ∈ AA', ∀ V ∈ AA', Commute U.val V.val := by
    intro U hU V hV
    rcases Submodule.mem_sup.mp hU with ⟨X₁, hX₁, Y₁, hY₁, rfl⟩
    rcases Submodule.mem_sup.mp hV with ⟨X₂, hX₂, Y₂, hY₂, rfl⟩
    rcases Submodule.mem_span_singleton.mp hY₁ with ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.mp hY₂ with ⟨b, rfl⟩
    simp only [HermMatrix.val_add, HermMatrix.val_smul]
    refine Commute.add_left (Commute.add_right (hAA_comm.2 X₁ hX₁ X₂ hX₂) ?_)
      (Commute.add_right ?_ ?_)
    · exact Commute.smul_right (hcommZ X₁ hX₁).symm b
    · exact Commute.smul_left (hcommZ X₂ hX₂) a
    · exact Commute.smul_left (Commute.smul_right (Commute.refl Z.val) b) a
  have hdim_mem : Module.finrank ℝ AA' ∈ S := ⟨AA', ⟨hAA'_le, hAA'_comm⟩, rfl⟩
  have hdim_le : Module.finrank ℝ AA' ≤ Module.finrank ℝ AA := by
    rw [hAA_dim]
    exact le_csSup hS_bdd hdim_mem
  have hAA_eq : AA = AA' :=
    Submodule.eq_of_le_of_finrank_eq le_sup_left
      (le_antisymm (Submodule.finrank_mono le_sup_left) hdim_le)
  rw [hAA_eq]
  exact Submodule.mem_sup_right (Submodule.subset_span rfl)

/-- Sharpness witness: the zero subspace `⊥` is not a Cartan subspace of `GL (Fin 2) ℂ` (`⊤`),
since the identity matrix `1 : HermMatrix (Fin 2)` commutes with `⊥` without lying in `⊥`. -/
theorem not_isCartanSubspace_bot_fin_two :
    ¬ IsCartanSubspace (⊤ : Subgroup (GL (Fin 2) ℂ)) ⊥ := by
  intro h
  have h1_lie : (1 : HermMatrix (Fin 2)) ∈ hadamardSymmetricHermLieAlg
      (⊤ : Subgroup (GL (Fin 2) ℂ)) :=
    (mem_hadamardSymmetricHermLieAlg_iff).mpr fun _ ↦ Subgroup.mem_top _
  have h1_comm : ∀ X ∈ (⊥ : Submodule ℝ (HermMatrix (Fin 2))),
      Commute (1 : HermMatrix (Fin 2)).val X.val := by
    intro X hX
    rw [Submodule.mem_bot] at hX
    subst hX
    simp [Commute, SemiconjBy]
  have h1_bot : (1 : HermMatrix (Fin 2)) ∈ (⊥ : Submodule ℝ (HermMatrix (Fin 2))) :=
    h.2.2 1 h1_lie h1_comm
  rw [Submodule.mem_bot] at h1_bot
  have h00 := congrArg (fun M : HermMatrix (Fin 2) ↦ M.val 0 0) h1_bot
  simp at h00

/-! ### 2. Normalizer, Centralizer, Weyl Group, and Weyl Chamber Cross-Sections -/

/-- The normalizer `N_K(AA) = {u ∈ K | u AA u† = AA}` inside `K = hadamardSymmetricMaxCompact G`. -/
def weylNormalizer (G : Subgroup (GL n ℂ)) (AA : Submodule ℝ (HermMatrix n)) :
    Subgroup (hadamardSymmetricMaxCompact G) where
  carrier := { u : hadamardSymmetricMaxCompact G |
    (∀ X : HermMatrix n, X ∈ AA → hermConjGL u.1 X ∈ AA) ∧
      (∀ X : HermMatrix n, X ∈ AA → hermConjGL u⁻¹.1 X ∈ AA) }
  one_mem' := ⟨fun _ hX ↦ by simpa, fun _ hX ↦ by simpa⟩
  mul_mem' {u v} hu hv := by
    refine ⟨fun X hX ↦ ?_, fun X hX ↦ ?_⟩
    · rw [Subgroup.coe_mul, hermConjGL_mul]
      exact hu.1 _ (hv.1 _ hX)
    · change hermConjGL (u.1 * v.1)⁻¹ X ∈ AA
      rw [_root_.mul_inv_rev, hermConjGL_mul]
      exact hv.2 _ (hu.2 _ hX)
  inv_mem' {u} hu := by
    refine ⟨fun X hX ↦ hu.2 X hX, fun X hX ↦ ?_⟩
    rw [inv_inv]
    exact hu.1 X hX

/-- Definitional unfolding of `Matrix.weylNormalizer`. -/
theorem weylNormalizer_def (G : Subgroup (GL n ℂ)) (AA : Submodule ℝ (HermMatrix n)) :
    (weylNormalizer G AA : Set (hadamardSymmetricMaxCompact G)) =
      { u : hadamardSymmetricMaxCompact G |
        (∀ X : HermMatrix n, X ∈ AA → hermConjGL u.1 X ∈ AA) ∧
          (∀ X : HermMatrix n, X ∈ AA → hermConjGL u⁻¹.1 X ∈ AA) } := by
  rw [weylNormalizer]; rfl

/-- Membership in `Matrix.weylNormalizer` holds iff conjugation by `u` preserves `AA`
(since `AA` is finite-dimensional, forward inclusion already forces invertibility). -/
@[simp]
theorem mem_weylNormalizer_iff {G : Subgroup (GL n ℂ)} {AA : Submodule ℝ (HermMatrix n)}
    {u : hadamardSymmetricMaxCompact G} :
    u ∈ weylNormalizer G AA ↔ ∀ X : HermMatrix n, X ∈ AA → hermConjGL u.1 X ∈ AA := by
  refine ⟨fun hu ↦ hu.1, fun hu ↦ ⟨hu, fun X hX ↦ ?_⟩⟩
  let φ : AA →ₗ[ℝ] AA :=
    { toFun := fun Y ↦ ⟨hermConjGL u.1 Y.1, hu Y.1 Y.2⟩
      map_add' := fun Y₁ Y₂ ↦ Subtype.ext (hermConjGL_add u.1 Y₁.1 Y₂.1)
      map_smul' := fun c Y ↦ Subtype.ext (hermConjGL_smul u.1 c Y.1) }
  have hinj : Function.Injective φ := by
    intro Y₁ Y₂ hY
    have hval : hermConjGL u.1 Y₁.1 = hermConjGL u.1 Y₂.1 := congrArg Subtype.val hY
    exact Subtype.ext ((hermConjLinearEquiv u.1).injective hval)
  have hsurj : Function.Surjective φ := LinearMap.surjective_of_injective hinj
  obtain ⟨Y, hY⟩ := hsurj ⟨X, hX⟩
  have hYq : hermConjGL u.1 Y.1 = X := congrArg Subtype.val hY
  have hinv : hermConjGL u⁻¹.1 X = Y.1 := by
    change hermConjGL (u.1⁻¹) X = Y.1
    rw [← hYq]
    exact hermConjGL_inv_hermConjGL u.1 Y.1
  rw [hinv]
  exact Y.2

/-- The centralizer `Z_K(AA) = {u ∈ K | ∀ X ∈ AA, u X u† = X}` as a subgroup of `K`. -/
def weylCentralizerSubgroup (G : Subgroup (GL n ℂ)) (AA : Submodule ℝ (HermMatrix n)) :
    Subgroup (hadamardSymmetricMaxCompact G) where
  carrier := { u : hadamardSymmetricMaxCompact G |
    ∀ X : HermMatrix n, X ∈ AA → hermConjGL u.1 X = X }
  one_mem' _ _ := hermConjGL_one _
  mul_mem' {u v} hu hv X hX := by
    rw [Subgroup.coe_mul, hermConjGL_mul, hv X hX, hu X hX]
  inv_mem' {u} hu X hX := by
    change hermConjGL u.1⁻¹ X = X
    calc hermConjGL u.1⁻¹ X = hermConjGL u.1⁻¹ (hermConjGL u.1 X) := by rw [hu X hX]
      _ = X := hermConjGL_inv_hermConjGL u.1 X

/-- Definitional unfolding of `Matrix.weylCentralizerSubgroup`. -/
theorem weylCentralizerSubgroup_def (G : Subgroup (GL n ℂ))
    (AA : Submodule ℝ (HermMatrix n)) :
    (weylCentralizerSubgroup G AA : Set (hadamardSymmetricMaxCompact G)) =
      { u : hadamardSymmetricMaxCompact G |
        ∀ X : HermMatrix n, X ∈ AA → hermConjGL u.1 X = X } := by
  rw [weylCentralizerSubgroup]; rfl

/-- Membership characterization for `Matrix.weylCentralizerSubgroup`. -/
@[simp]
theorem mem_weylCentralizerSubgroup_iff {G : Subgroup (GL n ℂ)}
    {AA : Submodule ℝ (HermMatrix n)} {u : hadamardSymmetricMaxCompact G} :
    u ∈ weylCentralizerSubgroup G AA ↔ ∀ X : HermMatrix n, X ∈ AA → hermConjGL u.1 X = X := by
  rw [← SetLike.mem_coe, weylCentralizerSubgroup_def]; rfl

/-- The centralizer `weylCentralizerSubgroup G AA` is contained in `weylNormalizer G AA`. -/
theorem weylCentralizerSubgroup_le_weylNormalizer (G : Subgroup (GL n ℂ))
    (AA : Submodule ℝ (HermMatrix n)) :
    weylCentralizerSubgroup G AA ≤ weylNormalizer G AA :=
  fun _ hu ↦ mem_weylNormalizer_iff.mpr fun X hX ↦ by
    rw [(mem_weylCentralizerSubgroup_iff.mp hu) X hX]
    exact hX

/-- The centralizer `Z_K(AA)` viewed as a subgroup of the normalizer `N_K(AA)`. -/
def weylCentralizer (G : Subgroup (GL n ℂ)) (AA : Submodule ℝ (HermMatrix n)) :
    Subgroup (weylNormalizer G AA) :=
  (weylCentralizerSubgroup G AA).subgroupOf (weylNormalizer G AA)

/-- Definitional unfolding of `Matrix.weylCentralizer`. -/
theorem weylCentralizer_def (G : Subgroup (GL n ℂ)) (AA : Submodule ℝ (HermMatrix n)) :
    weylCentralizer G AA = (weylCentralizerSubgroup G AA).subgroupOf (weylNormalizer G AA) := by
  rw [weylCentralizer]

/-- Membership characterization for `Matrix.weylCentralizer`. -/
@[simp]
theorem mem_weylCentralizer_iff {G : Subgroup (GL n ℂ)} {AA : Submodule ℝ (HermMatrix n)}
    {u : weylNormalizer G AA} :
    u ∈ weylCentralizer G AA ↔ ∀ X : HermMatrix n, X ∈ AA → hermConjGL u.1.1 X = X := by
  rw [weylCentralizer_def, Subgroup.mem_subgroupOf, mem_weylCentralizerSubgroup_iff]

/-- The centralizer `weylCentralizer G AA` is a normal subgroup of `weylNormalizer G AA`. -/
instance normal_weylCentralizer (G : Subgroup (GL n ℂ)) (AA : Submodule ℝ (HermMatrix n)) :
    (weylCentralizer G AA).Normal := by
  refine ⟨fun u hu k ↦ mem_weylCentralizer_iff.mpr fun X hX ↦ ?_⟩
  have hu' := mem_weylCentralizer_iff.mp hu
  have hkinv : hermConjGL k⁻¹.1.1 X ∈ AA := k.2.2 X hX
  have hmul : ((k * u * k⁻¹ : weylNormalizer G AA).1.1) = k.1.1 * u.1.1 * k⁻¹.1.1 := rfl
  rw [hmul, hermConjGL_mul, hermConjGL_mul, hu' _ hkinv]
  change hermConjGL k.1.1 (hermConjGL k.1.1⁻¹ X) = X
  exact hermConjGL_hermConjGL_inv k.1.1 X

/-- The **Weyl group** `W = N_K(AA) / Z_K(AA)` of a Cartan subspace `AA`. -/
abbrev WeylGroup (G : Subgroup (GL n ℂ)) (AA : Submodule ℝ (HermMatrix n)) : Type _ :=
  weylNormalizer G AA ⧸ weylCentralizer G AA

private def weylNormalizerActHom (G : Subgroup (GL n ℂ)) (AA : Submodule ℝ (HermMatrix n)) :
    weylNormalizer G AA →* (AA ≃ₗ[ℝ] AA) where
  toFun u :=
    { toFun := fun X ↦ ⟨hermConjGL u.1.1 X.1, u.2.1 X.1 X.2⟩
      map_add' := fun X Y ↦ Subtype.ext (hermConjGL_add u.1.1 X.1 Y.1)
      map_smul' := fun c X ↦ Subtype.ext (hermConjGL_smul u.1.1 c X.1)
      invFun := fun X ↦ ⟨hermConjGL u⁻¹.1.1 X.1, u.2.2 X.1 X.2⟩
      left_inv := fun X ↦ Subtype.ext (by
        change hermConjGL u.1.1⁻¹ (hermConjGL u.1.1 X.1) = X.1
        exact hermConjGL_inv_hermConjGL u.1.1 X.1)
      right_inv := fun X ↦ Subtype.ext (by
        change hermConjGL u.1.1 (hermConjGL u.1.1⁻¹ X.1) = X.1
        exact hermConjGL_hermConjGL_inv u.1.1 X.1) }
  map_one' := LinearEquiv.ext fun X ↦ Subtype.ext (hermConjGL_one X.1)
  map_mul' u v := LinearEquiv.ext fun X ↦ Subtype.ext (by
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      mul_apply_eq_comp, Subgroup.coe_mul, hermConjGL_mul])

private lemma ker_weylNormalizerActHom (G : Subgroup (GL n ℂ))
    (AA : Submodule ℝ (HermMatrix n)) :
    (weylNormalizerActHom G AA).ker = weylCentralizer G AA := by
  ext u
  rw [MonoidHom.mem_ker, LinearEquiv.ext_iff, mem_weylCentralizer_iff]
  refine ⟨fun h X hX ↦ congrArg Subtype.val (h ⟨X, hX⟩),
    fun h ⟨X, hX⟩ ↦ Subtype.ext (h X hX)⟩

/-- Faithful linear action `WeylGroup G AA →* (AA ≃ₗ[ℝ] AA)` induced by conjugation. -/
def weylGroupActHom (G : Subgroup (GL n ℂ)) (AA : Submodule ℝ (HermMatrix n)) :
    WeylGroup G AA →* (AA ≃ₗ[ℝ] AA) :=
  QuotientGroup.lift (weylCentralizer G AA) (weylNormalizerActHom G AA)
    (le_of_eq (ker_weylNormalizerActHom G AA).symm)

/-- Evaluation of `Matrix.weylGroupActHom` on a quotient coset `QuotientGroup.mk u`. -/
@[simp]
theorem weylGroupActHom_mk (G : Subgroup (GL n ℂ)) (AA : Submodule ℝ (HermMatrix n))
    (u : weylNormalizer G AA) (X : AA) :
    (weylGroupActHom G AA (QuotientGroup.mk u) X : HermMatrix n) = hermConjGL u.1.1 X.1 := by
  simp [weylGroupActHom, weylNormalizerActHom]

/-- Pointwise evaluation unfolding for `Matrix.weylGroupActHom`. -/
theorem weylGroupActHom_eq (G : Subgroup (GL n ℂ)) (AA : Submodule ℝ (HermMatrix n))
    (w : WeylGroup G AA) (X : AA) :
    ∃ u : weylNormalizer G AA,
      w = QuotientGroup.mk u ∧
        (weylGroupActHom G AA w X : HermMatrix n) = hermConjGL u.1.1 X.1 := by
  induction w using QuotientGroup.induction_on with
  | H u => exact ⟨u, rfl, weylGroupActHom_mk G AA u X⟩

/-- The Weyl group representation `Matrix.weylGroupActHom G AA` is injective. -/
theorem weylGroupActHom_injective (G : Subgroup (GL n ℂ)) (AA : Submodule ℝ (HermMatrix n)) :
    Function.Injective (weylGroupActHom G AA) := by
  intro w₁ w₂ h
  induction w₁ using QuotientGroup.induction_on with | H u₁ =>
  induction w₂ using QuotientGroup.induction_on with | H u₂ =>
  have hker : u₁⁻¹ * u₂ ∈ weylCentralizer G AA := by
    rw [← ker_weylNormalizerActHom G AA, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
    simpa only [weylGroupActHom, QuotientGroup.lift_mk] using h
  exact QuotientGroup.eq.mpr hker

/-- A **Weyl chamber cross-section** for `(G, AA)`: a closed convex cone `chamber ⊆ AA` together
with a continuous map `map : hadamardSymmetricHermLieAlg G → chamber` picking out the unique
intersection of each `K`-conjugation orbit with `chamber`. -/
structure WeylChamberCrossSection (G : Subgroup (GL n ℂ)) [IsMatrixLieGroup G]
    (AA : Submodule ℝ (HermMatrix n)) where
  /-- The closed Weyl chamber `C ⊆ AA`. -/
  chamber : Set (HermMatrix n)
  /-- Inclusion of the Weyl chamber into the Cartan subspace `AA`. -/
  subset_cartan : chamber ⊆ (AA : Set (HermMatrix n))
  /-- Topological closedness of `C`. -/
  isClosed : IsClosed chamber
  /-- Convexity of `C`. -/
  isConvex : Convex ℝ chamber
  /-- Nonnegative cone scaling closure of `C`. -/
  cone_smul : ∀ {t : ℝ}, 0 ≤ t → ∀ {X : HermMatrix n}, X ∈ chamber → t • X ∈ chamber
  /-- The continuous `K`-orbit selector `s : 𝔭 → HermMatrix n`. -/
  map : hadamardSymmetricHermLieAlg G → HermMatrix n
  /-- `map` lands inside `chamber`. -/
  map_mem : ∀ X : hadamardSymmetricHermLieAlg G, map X ∈ chamber
  /-- Continuity of `map`. -/
  continuous_map : Continuous map
  /-- Every `K`-orbit meets `chamber` solely at `map X`. -/
  orbit_unique : ∀ (X : hadamardSymmetricHermLieAlg G) (Y : HermMatrix n),
    Y ∈ chamber →
      ((∃ u ∈ hadamardSymmetricMaxCompact G, Y = hermConjGL u X.1) ↔ Y = map X)

namespace WeylChamberCrossSection

variable {G : Subgroup (GL n ℂ)} [IsMatrixLieGroup G] {AA : Submodule ℝ (HermMatrix n)}
variable (s : WeylChamberCrossSection G AA)

/-- `s.map X` lies in the `K`-orbit of `X`. -/
theorem exists_unitary_eq_map (X : hadamardSymmetricHermLieAlg G) :
    ∃ u ∈ hadamardSymmetricMaxCompact G, s.map X = hermConjGL u X.1 :=
  (s.orbit_unique X (s.map X) (s.map_mem X)).mpr rfl

/-- `s.map` is invariant under the conjugation action of `K = hadamardSymmetricMaxCompact G`. -/
theorem map_hermConj {u : GL n ℂ} (hu : u ∈ hadamardSymmetricMaxCompact G)
    (X : hadamardSymmetricHermLieAlg G) :
    s.map ⟨hermConjGL u X.1, hermConjGL_mem_hadamardSymmetricHermLieAlg hu X.2⟩ = s.map X := by
  obtain ⟨v, hv, hvs⟩ := s.exists_unitary_eq_map X
  have horb : ∃ w ∈ hadamardSymmetricMaxCompact G,
      s.map X = hermConjGL w (hermConjGL u X.1) := by
    refine ⟨v * u⁻¹, (hadamardSymmetricMaxCompact G).mul_mem hv
      ((hadamardSymmetricMaxCompact G).inv_mem hu), ?_⟩
    rw [hermConjGL_mul, hermConjGL_inv_hermConjGL, hvs]
  exact ((s.orbit_unique ⟨hermConjGL u X.1, hermConjGL_mem_hadamardSymmetricHermLieAlg hu X.2⟩
    (s.map X) (s.map_mem X)).mp horb).symm

/-- `s.map` restricts to the identity on `chamber`. -/
theorem map_eq_self_of_mem {X : hadamardSymmetricHermLieAlg G} (hX : X.1 ∈ s.chamber) :
    s.map X = X.1 :=
  ((s.orbit_unique X X.1 hX).mp ⟨1, (hadamardSymmetricMaxCompact G).one_mem, by simp⟩).symm

/-- `s.map` preserves the Frobenius norm (`‖s(X)‖ = ‖X‖`). -/
theorem norm_map_eq (X : hadamardSymmetricHermLieAlg G) : ‖s.map X‖ = ‖X.1‖ := by
  obtain ⟨u, hu, heq⟩ := s.exists_unitary_eq_map X
  rw [heq]
  exact norm_hermConjGL_of_mem_unitary ((mem_hadamardSymmetricMaxCompact_iff G u).mp hu).2 X.1

/-- `s.map` is surjective onto `s.chamber` whenever `AA ≤ 𝔭`. -/
theorem map_surjective_onto_chamber (hAA : AA ≤ hadamardSymmetricHermLieAlg G)
    {Y : HermMatrix n} (hY : Y ∈ s.chamber) :
    ∃ X : hadamardSymmetricHermLieAlg G, s.map X = Y :=
  ⟨⟨Y, hAA (s.subset_cartan hY)⟩, s.map_eq_self_of_mem hY⟩

end WeylChamberCrossSection

end CartanAndWeyl

end Matrix

end
