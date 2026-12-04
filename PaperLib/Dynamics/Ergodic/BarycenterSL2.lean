module

public import PaperLib.Dynamics.Ergodic.PlanarCocycle
public import PaperLib.LinearAlgebra.Projectivization.FurstenbergStabilizer
public import PaperLib.Topology.GeometricManifolds.LorentzGeometry
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# $\mathrm{SL}^{\pm}(2, \mathbb{R})$, Hyperbolic Representation, and Furstenberg's Lemma

This module develops the real unimodular group `Dynamics.slPm2Subgroup`
($\mathrm{SL}^\pm(2, \mathbb{R}) = \{g \in \mathrm{GL}(2, \mathbb{R}) \mid |\det g| = 1\}$), its
continuous Lorentz representation on $\mathbb{H}^2$, the equivariant projective-to-boundary
homeomorphism $\mathbb{P}^1(\mathbb{R}) \simeq_t S^1$, and Furstenberg's lemma on
$\mathbb{P}^1(\mathbb{R})$:

1. **The topological and Borel group $\mathrm{SL}^{\pm}(2, \mathbb{R})$**: `Dynamics.slPm2Subgroup`
   as a closed subgroup of $\mathrm{GL}(2, \mathbb{R})$, inheriting `TopologicalSpace`,
   `IsTopologicalGroup`, `T2Space`, `SecondCountableTopology`, and `BorelSpace`, together with
   compactness of closed entry-bounded subsets
   (`Dynamics.isCompact_slPm2Subgroup_of_isClosed_bounded`).
2. **Continuous Lorentz representation and equivariant boundary homeomorphism**:
   `Dynamics.symTwoRep : slPm2Subgroup →* LorentzGroup 1` acting on
   $S(t, x_0, x_1) = \begin{pmatrix} t + x_0 & x_1 \\ x_1 & t - x_0 \end{pmatrix}$ by
   $S \mapsto g S g^T$, its hyperbolic displacement identity
   $\cosh d_{\mathbb{H}^2}(o, \rho_2(g) \cdot o) = \frac{1}{2}\sum_{i,j} g_{ij}^2$, compactness of
   closed subgroups fixing a point in $\mathbb{H}^2$, and the equivariant boundary homeomorphism
   `Dynamics.projHomeoHypSphere : ℙ ℝ (Fin 2 → ℝ) ≃ₜ HypSphere 1` with explicit conformal factor
   `lorentzFactor`.
3. **Furstenberg's lemma and finite invariant subsets**: equivalence between projective
   non-degeneracy and atomlessness on $\mathbb{P}^1(\mathbb{R})$, finiteness (hence compactness) of
   any closed subgroup preserving a finite subset of size $\ge 3$, and Furstenberg's dichotomy
   (`Dynamics.isCompact_or_exists_invariant_finset_of_map_eq`) for closed subgroups preserving a
   Borel probability measure on $\mathbb{P}^1(\mathbb{R})$.

## Main declarations

- `Dynamics.slPm2Subgroup`, `Dynamics.isClosed_slPm2Subgroup`,
  `Dynamics.isCompact_slPm2Subgroup_of_isClosed_bounded`: the closed topological and Borel subgroup
  $\mathrm{SL}^\pm(2, \mathbb{R}) \le \mathrm{GL}(2, \mathbb{R})$ and its compactness criterion.
- `Dynamics.symTwoMat`, `Dynamics.symTwoVec`, `Dynamics.symTwoRep`,
  `Dynamics.continuous_symTwoRep`, `Dynamics.cosh_hypDist_hypOrigin_symTwoRep`,
  `Dynamics.isCompact_of_isClosed_stabilizes_hypSpace`: symmetric-matrix identification, continuous
  representation into `LorentzGroup 1`, and compact point stabilizers.
- `Dynamics.projHomeoHypSphere`, `Dynamics.projHomeoHypSphere_smul`,
  `Dynamics.lorentzFactor_symTwoRep_projHomeoHypSphere`: equivariant homeomorphism
  $\mathbb{P}^1(\mathbb{R}) \simeq_t S^1$ and conformal factor formula.
- `Dynamics.isNonDegenerate_iff_nullSingletonClass`,
  `Dynamics.finite_of_preserves_finset_three`,
  `Dynamics.isCompact_or_exists_invariant_finset_of_map_eq`: non-degeneracy equivalence, finite
  stabilizers of triples, and Furstenberg's lemma on $\mathrm{SL}^\pm(2, \mathbb{R})$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology TauCeti.Mostow
open scoped ENNReal InnerProductSpace LinearAlgebra.Projectivization Matrix MatrixGroups

namespace Dynamics

/-! ### 1. Topological and Borel group `SL^{±}(2, ℝ)` -/

section SLPm2Group

private lemma isOpenEmbedding_gl_fin_two_val :
    IsOpenEmbedding (Units.val : GL (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap Units.continuous_val
    Units.val_injective ?_
  intro U hU
  have hcont_inv : ContinuousOn
      (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M.det⁻¹ • M.adjugate)
      {M : Matrix (Fin 2) (Fin 2) ℝ | M.det ≠ 0} :=
    (continuous_id.matrix_det.continuousOn.inv₀ fun _ hM ↦ hM).smul
      continuous_id.matrix_adjugate.continuousOn
  have hcont_embed : ContinuousOn
      (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ (M, MulOpposite.op (M.det⁻¹ • M.adjugate)))
      {M : Matrix (Fin 2) (Fin 2) ℝ | M.det ≠ 0} :=
    continuousOn_id.prodMk (MulOpposite.continuous_op.comp_continuousOn hcont_inv)
  obtain ⟨V, hV_open, hV_eq⟩ := Units.isInducing_embedProduct.isOpen_iff.mp hU
  have hinv_eq : ∀ g : GL (Fin 2) ℝ,
      ((g⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
        (g : Matrix (Fin 2) (Fin 2) ℝ).det⁻¹ • (g : Matrix (Fin 2) (Fin 2) ℝ).adjugate := by
    intro g
    rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv']
  have hEq_img : Units.val '' U =
      {M : Matrix (Fin 2) (Fin 2) ℝ | M.det ≠ 0} ∩
        (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦
          (M, MulOpposite.op (M.det⁻¹ • M.adjugate))) ⁻¹' V := by
    ext M
    constructor
    · rintro ⟨g, hg, rfl⟩
      have hdet : (g : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 :=
        isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit)
      refine ⟨hdet, ?_⟩
      have hmem : ((g : Matrix (Fin 2) (Fin 2) ℝ),
          MulOpposite.op ((g⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) ∈ V := by
        rw [← hV_eq] at hg
        exact hg
      simpa [hinv_eq g] using hmem
    · rintro ⟨hdet, hMV⟩
      have hu : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet)
      obtain ⟨g, rfl⟩ := hu
      refine ⟨g, ?_, rfl⟩
      rw [← hV_eq]
      change ((g : Matrix (Fin 2) (Fin 2) ℝ),
        MulOpposite.op ((g⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) ∈ V
      simpa [hinv_eq g] using hMV
  rw [hEq_img]
  exact hcont_embed.isOpen_inter_preimage (isOpen_ne.preimage continuous_id.matrix_det) hV_open

/-- `GL (Fin 2) ℝ` is a Borel measurable space under the `Units.val`-comap measurable structure. -/
scoped instance instBorelSpaceGLFinTwoReal : BorelSpace (GL (Fin 2) ℝ) := by
  refine ⟨?_⟩
  change MeasurableSpace.comap Units.val
      (inferInstance : MeasurableSpace (Matrix (Fin 2) (Fin 2) ℝ)) =
    borel (GL (Fin 2) ℝ)
  rw [BorelSpace.measurable_eq (α := Matrix (Fin 2) (Fin 2) ℝ), ← borel_comap,
    ← isOpenEmbedding_gl_fin_two_val.isInducing.eq_induced]

/-- `GL (Fin 2) ℝ` is second countable (inherited from `Matrix (Fin 2) (Fin 2) ℝ`). -/
scoped instance instSecondCountableGLFinTwoReal : SecondCountableTopology (GL (Fin 2) ℝ) :=
  isOpenEmbedding_gl_fin_two_val.isInducing.secondCountableTopology

/-- The real unimodular subgroup `SL^{±}(2, ℝ) = {g ∈ GL (Fin 2) ℝ | |det g| = 1}`. -/
def slPm2Subgroup : Subgroup (GL (Fin 2) ℝ) where
  carrier := {g : GL (Fin 2) ℝ | |(g : Matrix (Fin 2) (Fin 2) ℝ).det| = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq] at ha hb ⊢
    rw [Units.val_mul, Matrix.det_mul, abs_mul, ha, hb, mul_one]
  inv_mem' {a} ha := by
    rw [Set.mem_ofPred_eq] at ha ⊢
    have hmul : |((a⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det| *
        |(a : Matrix (Fin 2) (Fin 2) ℝ).det| = 1 := by
      rw [← abs_mul, ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        Matrix.det_one, abs_one]
    rw [ha, mul_one] at hmul
    exact hmul

/-- Definitional expansion of `slPm2Subgroup`. -/
lemma slPm2Subgroup_def :
    (slPm2Subgroup : Set (GL (Fin 2) ℝ)) =
      {g : GL (Fin 2) ℝ | |(g : Matrix (Fin 2) (Fin 2) ℝ).det| = 1} :=
  rfl

/-- Membership in `slPm2Subgroup` means `|det g| = 1`. -/
@[simp, grind =]
lemma mem_slPm2Subgroup_iff {g : GL (Fin 2) ℝ} :
    g ∈ slPm2Subgroup ↔ |(g : Matrix (Fin 2) (Fin 2) ℝ).det| = 1 :=
  Iff.rfl

/-- `slPm2Subgroup` is closed in `GL (Fin 2) ℝ`. -/
theorem isClosed_slPm2Subgroup : IsClosed (slPm2Subgroup : Set (GL (Fin 2) ℝ)) := by
  have hcont : Continuous (fun g : GL (Fin 2) ℝ ↦ |(g : Matrix (Fin 2) (Fin 2) ℝ).det|) :=
    continuous_abs.comp (continuous_id.matrix_det.comp Units.continuous_val)
  exact isClosed_eq hcont continuous_const

/-- Every closed, entry-bounded subset of `slPm2Subgroup` is compact. -/
theorem isCompact_slPm2Subgroup_of_isClosed_bounded {S : Set slPm2Subgroup} (hS : IsClosed S)
    (hbdd : ∃ C : ℝ, ∀ g ∈ S, ∀ i j : Fin 2,
      |((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ C) :
    IsCompact S := by
  obtain ⟨C, hC⟩ := hbdd
  let K : Set (Matrix (Fin 2) (Fin 2) ℝ) := {M | ∀ i j : Fin 2, M i j ∈ Set.Icc (-C) C}
  have hK_cpt : IsCompact K := by
    have heq : K = Matrix.of ''
        (Set.pi Set.univ fun _ : Fin 2 ↦ Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (-C) C) := by
      ext M
      constructor
      · intro hM
        exact ⟨fun i j ↦ M i j, fun i _ j _ ↦ hM i j, rfl⟩
      · rintro ⟨f, hf, rfl⟩ i j
        exact hf i (mem_univ i) j (mem_univ j)
    rw [heq]
    exact (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).image continuous_id
  let f : slPm2Subgroup → Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ :=
    fun g ↦ (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ),
      (((g⁻¹ : slPm2Subgroup) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ))
  have hf_emb : Topology.IsClosedEmbedding f := by
    let g1 : slPm2Subgroup → GL (Fin 2) ℝ := Subtype.val
    let g2 : GL (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ × (Matrix (Fin 2) (Fin 2) ℝ)ᵐᵒᵖ :=
      ⇑(Units.embedProduct (Matrix (Fin 2) (Fin 2) ℝ))
    let hpair : Matrix (Fin 2) (Fin 2) ℝ × (Matrix (Fin 2) (Fin 2) ℝ)ᵐᵒᵖ ≃ₜ
        Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ :=
      { toFun := fun p ↦ (p.1, p.2.unop)
        invFun := fun p ↦ (p.1, MulOpposite.op p.2)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl
        continuous_toFun := continuous_fst.prodMk (MulOpposite.continuous_unop.comp continuous_snd)
        continuous_invFun := continuous_fst.prodMk (MulOpposite.continuous_op.comp continuous_snd) }
    have hf_eq : f = ⇑hpair ∘ g2 ∘ g1 := funext fun _ ↦ rfl
    have hg2 : Topology.IsClosedEmbedding g2 := by
      refine ⟨⟨Units.isInducing_embedProduct, Units.embedProduct_injective _⟩, ?_⟩
      have hr : range g2 = {p | p.1 * p.2.unop = 1 ∧ p.2.unop * p.1 = 1} := by
        ext ⟨a, b⟩
        simp only [mem_range, mem_ofPred_eq, g2]
        constructor
        · rintro ⟨u, hu⟩
          have h1 : (u : Matrix (Fin 2) (Fin 2) ℝ) = a := congrArg Prod.fst hu
          have h2 : ((u⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = b.unop :=
            congrArg (fun p ↦ p.2.unop) hu
          rw [← h1, ← h2]
          exact ⟨by rw [← Units.val_mul, mul_inv_cancel, Units.val_one],
            by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]⟩
        · rintro ⟨h1, h2⟩
          refine ⟨⟨a, b.unop, h1, h2⟩, Prod.ext rfl (MulOpposite.unop_injective rfl)⟩
      rw [hr]
      exact (isClosed_eq
          (continuous_fst.matrix_mul (MulOpposite.continuous_unop.comp continuous_snd))
          continuous_const).inter
        (isClosed_eq
          ((MulOpposite.continuous_unop.comp continuous_snd).matrix_mul continuous_fst)
          continuous_const)
    have hg1 : Topology.IsClosedEmbedding g1 := isClosed_slPm2Subgroup.isClosedEmbedding_subtypeVal
    rw [hf_eq]
    exact hpair.isClosedEmbedding.comp (hg2.comp hg1)
  have himg_sub : f '' S ⊆ K ×ˢ K := by
    rintro _ ⟨g, hgS, rfl⟩
    have hdet : |((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det| = 1 := g.2
    have hinv_eq : (((g⁻¹ : slPm2Subgroup) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
        ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det⁻¹ •
          ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).adjugate := by
      change ((g.1⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = _
      rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv']
    refine ⟨fun i j ↦ abs_le.mp (hC g hgS i j), fun i j ↦ abs_le.mp ?_⟩
    dsimp only [f]
    rw [hinv_eq, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_inv, hdet, inv_one, one_mul]
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, abs_neg]
    · exact hC g hgS 1 1
    · exact hC g hgS 0 1
    · exact hC g hgS 1 0
    · exact hC g hgS 0 0
  have hfS_closed : IsClosed (f '' S) := hf_emb.isClosedMap _ hS
  have hfS_cpt : IsCompact (f '' S) := (hK_cpt.prod hK_cpt).of_isClosed_subset hfS_closed himg_sub
  exact hf_emb.isCompact_iff.mpr hfS_cpt

end SLPm2Group

/-! ### 2. Continuous Lorentz representation `symTwoRep : slPm2Subgroup →* LorentzGroup 1` -/

section SymTwoRep

/-- Canonical topological space structure on `LorentzGroup m` induced by its embedding into
continuous linear endomorphisms of `ℝ × EuclideanSpace ℝ (Fin (m + 1))`. -/
scoped instance instTopologicalSpaceLorentzGroup {m : ℕ} :
    TopologicalSpace (LorentzGroup m) :=
  TopologicalSpace.induced
    (fun A : LorentzGroup m ↦
      (A.toContinuousLinearEquiv :
        (ℝ × EuclideanSpace ℝ (Fin (m + 1))) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin (m + 1)))))
    inferInstance

/-- Identification of `(t, (x₀, x₁)) ∈ ℝ × EuclideanSpace ℝ (Fin 2)` with the $2 \times 2$ real
symmetric matrix $S(t, x_0, x_1) = \begin{pmatrix} t + x_0 & x_1 \\ x_1 & t - x_0 \end{pmatrix}$
satisfying $\det S(t, x_0, x_1) = t^2 - x_0^2 - x_1^2$. -/
def symTwoMat (u : ℝ × EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![u.1 + u.2 0, u.2 1], ![u.2 1, u.1 - u.2 0]]

/-- Inverse identification of a $2 \times 2$ symmetric matrix `M` with
`((M 0 0 + M 1 1) / 2, WithLp.toLp 2 ![(M 0 0 - M 1 1) / 2, M 0 1])`. -/
def symTwoVec (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ × EuclideanSpace ℝ (Fin 2) :=
  ((M 0 0 + M 1 1) / 2, WithLp.toLp 2 ![(M 0 0 - M 1 1) / 2, M 0 1])

private lemma symTwoVec_symTwoMat (u : ℝ × EuclideanSpace ℝ (Fin 2)) :
    symTwoVec (symTwoMat u) = u := by
  ext i
  · simp [symTwoVec, symTwoMat]
  · fin_cases i <;> simp [symTwoVec, symTwoMat]

private lemma symTwoMat_symTwoVec {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : Mᵀ = M) :
    symTwoMat (symTwoVec M) = M := by
  have h10 : M 1 0 = M 0 1 := by
    have := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℝ ↦ N 0 1) hM
    simpa [Matrix.transpose_apply] using this
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symTwoMat, symTwoVec, h10]
  · ring
  · ring

private lemma symTwoMat_det (u : ℝ × EuclideanSpace ℝ (Fin 2)) :
    (symTwoMat u).det = -TauCeti.lorentzForm u u := by
  rw [TauCeti.lorentzForm_apply, neg_sub, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two]
  simp only [star_trivial, symTwoMat, Matrix.det_fin_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma symTwoMat_add (u v : ℝ × EuclideanSpace ℝ (Fin 2)) :
    symTwoMat (u + v) = symTwoMat u + symTwoMat v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symTwoMat] <;> ring

private lemma symTwoMat_smul (c : ℝ) (u : ℝ × EuclideanSpace ℝ (Fin 2)) :
    symTwoMat (c • u) = c • symTwoMat u := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symTwoMat]
  · ring
  · ring

private lemma symTwoVec_add (M N : Matrix (Fin 2) (Fin 2) ℝ) :
    symTwoVec (M + N) = symTwoVec M + symTwoVec N := by
  ext i
  · simp [symTwoVec]; ring
  · fin_cases i <;> simp [symTwoVec]
    ring

private lemma symTwoVec_smul (c : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    symTwoVec (c • M) = c • symTwoVec M := by
  ext i
  · simp [symTwoVec]; ring
  · fin_cases i <;> simp [symTwoVec]
    ring

private lemma symTwoMat_transpose (u : ℝ × EuclideanSpace ℝ (Fin 2)) :
    (symTwoMat u)ᵀ = symTwoMat u := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symTwoMat]

private lemma symTwoMat_mul_transpose_symm (g : Matrix (Fin 2) (Fin 2) ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin 2)) :
    (g * symTwoMat u * gᵀ)ᵀ = g * symTwoMat u * gᵀ := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    symTwoMat_transpose, Matrix.mul_assoc]

/-- The continuous Lorentz representation `symTwoRep : slPm2Subgroup →* LorentzGroup 1` acting on
$S(t, x_0, x_1) = \begin{pmatrix} t + x_0 & x_1 \\ x_1 & t - x_0 \end{pmatrix}$ by
$S \mapsto g S g^T$. -/
def symTwoRep : slPm2Subgroup →* LorentzGroup 1 where
  toFun g :=
    { toLinearEquiv :=
        { toFun := fun u ↦ symTwoVec (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
            symTwoMat u * ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ)
          map_add' := fun u v ↦ by
            rw [symTwoMat_add, Matrix.mul_add, Matrix.add_mul, symTwoVec_add]
          map_smul' := fun c u ↦ by
            rw [symTwoMat_smul, Matrix.mul_smul, Matrix.smul_mul, symTwoVec_smul]; rfl
          invFun := fun u ↦ symTwoVec
            ((((g⁻¹ : slPm2Subgroup) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * symTwoMat u *
              (((g⁻¹ : slPm2Subgroup) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ)
          left_inv := fun u ↦ by
            have hmul : (((g⁻¹ : slPm2Subgroup) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
                ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
              change ((g.1⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * (g.1 : _) = 1
              rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
            dsimp only
            rw [symTwoMat_symTwoVec (symTwoMat_mul_transpose_symm _ _)]
            calc symTwoVec ((((g⁻¹ : slPm2Subgroup) : GL (Fin 2) ℝ) :
                    Matrix (Fin 2) (Fin 2) ℝ) *
                  (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * symTwoMat u *
                    ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) *
                  (((g⁻¹ : slPm2Subgroup) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ)
                = symTwoVec (((((g⁻¹ : slPm2Subgroup) : GL (Fin 2) ℝ) :
                      Matrix (Fin 2) (Fin 2) ℝ) *
                    ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) * symTwoMat u *
                    ((((g⁻¹ : slPm2Subgroup) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
                      ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ))ᵀ) := by
                  rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
              _ = symTwoVec (symTwoMat u) := by
                  rw [hmul, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
              _ = u := symTwoVec_symTwoMat u
          right_inv := fun u ↦ by
            have hmul : ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
                (((g⁻¹ : slPm2Subgroup) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
              change (g.1 : Matrix (Fin 2) (Fin 2) ℝ) * ((g.1⁻¹ : GL (Fin 2) ℝ) : _) = 1
              rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
            dsimp only
            rw [symTwoMat_symTwoVec (symTwoMat_mul_transpose_symm _ _)]
            calc symTwoVec (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
                  ((((g⁻¹ : slPm2Subgroup) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
                      symTwoMat u *
                    (((g⁻¹ : slPm2Subgroup) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) *
                  ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ)
                = symTwoVec ((((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
                    (((g⁻¹ : slPm2Subgroup) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) *
                    symTwoMat u *
                    (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
                      (((g⁻¹ : slPm2Subgroup) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ))ᵀ) := by
                  rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
              _ = symTwoVec (symTwoMat u) := by
                  rw [hmul, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
              _ = u := symTwoVec_symTwoMat u }
      map_lorentzForm' := fun u v ↦ by
        have hdiag : ∀ w : ℝ × EuclideanSpace ℝ (Fin 2),
            TauCeti.lorentzForm (symTwoVec (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
              symTwoMat w * ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ))
              (symTwoVec (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * symTwoMat w *
                ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ)) =
              TauCeti.lorentzForm w w := fun w ↦ by
          have hdet_sq : ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det ^ 2 = 1 := by
            rw [← sq_abs, g.2, one_pow]
          have h1 : symTwoMat (symTwoVec (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
                symTwoMat w * ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ)) =
              ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * symTwoMat w *
                ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ :=
            symTwoMat_symTwoVec (symTwoMat_mul_transpose_symm _ _)
          have hdet := congrArg Matrix.det h1
          rw [symTwoMat_det, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdet
          have hmul : ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det * (symTwoMat w).det *
              ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det =
              ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det ^ 2 * (symTwoMat w).det := by
            ring
          rw [hmul, hdet_sq, one_mul, symTwoMat_det] at hdet
          linarith
        change TauCeti.lorentzForm (symTwoVec (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
            symTwoMat u * ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ))
          (symTwoVec (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * symTwoMat v *
            ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ)) = TauCeti.lorentzForm u v
        have hpol := hdiag (u + v)
        rw [symTwoMat_add, Matrix.mul_add, Matrix.add_mul, symTwoVec_add] at hpol
        simp only [map_add, add_apply] at hpol
        rw [TauCeti.lorentzForm_comm (symTwoVec (_ * symTwoMat v * _)),
          TauCeti.lorentzForm_comm v, hdiag u, hdiag v] at hpol
        linarith
      time_pos' := by
        have hS : symTwoMat (1, (0 : EuclideanSpace ℝ (Fin 2))) = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [symTwoMat]
        have hval : (symTwoVec (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
              symTwoMat (1, (0 : EuclideanSpace ℝ (Fin 2))) *
              ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ)).1 =
            (1 / 2 : ℝ) * ∑ i : Fin 2, ∑ j : Fin 2,
              (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j) ^ 2 := by
          rw [hS, Matrix.mul_one]
          simp only [symTwoVec, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
          ring
        change 0 < (symTwoVec (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
          symTwoMat (1, (0 : EuclideanSpace ℝ (Fin 2))) *
          ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ)).1
        rw [hval]
        have hne0 : ∃ i j : Fin 2,
            (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j) ≠ 0 := by
          by_contra hall
          push Not at hall
          have hdet0 : ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det = 0 := by
            rw [Matrix.det_fin_two, hall 0 0, hall 1 1, hall 0 1, hall 1 0]
            ring
          have h1 : |(0 : ℝ)| = 1 := hdet0 ▸ g.2
          norm_num at h1
        obtain ⟨i₀, j₀, hij⟩ := hne0
        have hsum_pos : 0 < ∑ i : Fin 2, ∑ j : Fin 2,
            (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j) ^ 2 := by
          have hle : (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i₀ j₀) ^ 2 ≤
              ∑ i : Fin 2, ∑ j : Fin 2,
                (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j) ^ 2 := by
            refine le_trans ?_ (Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦
              sq_nonneg _) (Finset.mem_univ i₀))
            exact Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ j₀)
          exact lt_of_lt_of_le (sq_pos_of_ne_zero hij) hle
        positivity }
  map_one' := by
    apply LorentzGroup.ext
    refine LinearEquiv.ext fun u ↦ ?_
    change symTwoVec (1 * symTwoMat u * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) = u
    simp [symTwoVec_symTwoMat]
  map_mul' a b := by
    apply LorentzGroup.ext
    refine LinearEquiv.ext fun u ↦ ?_
    have hB : symTwoMat (symTwoVec (((b : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
          symTwoMat u * ((b : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ)) =
        ((b : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * symTwoMat u *
          ((b : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ :=
      symTwoMat_symTwoVec (symTwoMat_mul_transpose_symm _ _)
    have hmul : (((a * b : slPm2Subgroup) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
        ((a : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
          ((b : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) := rfl
    change symTwoVec ((((a * b : slPm2Subgroup) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
        symTwoMat u *
        (((a * b : slPm2Subgroup) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) =
      symTwoVec (((a : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
        symTwoMat (symTwoVec (((b : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * symTwoMat u *
          ((b : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ)) *
        ((a : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ)
    rw [hB, hmul, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]

/-- Coordinate evaluation of `symTwoRep g`. -/
lemma symTwoRep_eq_symTwoVec (g : slPm2Subgroup) (u : ℝ × EuclideanSpace ℝ (Fin 2)) :
    symTwoRep g u = symTwoVec (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * symTwoMat u *
      ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) :=
  rfl

/-- Action of `symTwoRep g` in symmetric-matrix coordinates: $S \mapsto g S g^T$. -/
@[simp, grind =]
lemma symTwoRep_apply (g : slPm2Subgroup) (u : ℝ × EuclideanSpace ℝ (Fin 2)) :
    symTwoMat (symTwoRep g u) =
      ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * symTwoMat u *
        ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
  rw [symTwoRep_eq_symTwoVec]
  exact symTwoMat_symTwoVec (symTwoMat_mul_transpose_symm _ _)

/-- `symTwoRep : slPm2Subgroup →* LorentzGroup 1` is continuous. -/
theorem continuous_symTwoRep : Continuous symTwoRep := by
  rw [continuous_induced_rng]
  have hcont_ev : ∀ v : ℝ × EuclideanSpace ℝ (Fin 2),
      Continuous (fun g : slPm2Subgroup ↦ symTwoRep g v) := by
    intro v
    have hg : Continuous (fun g : slPm2Subgroup ↦
        ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) :=
      Units.continuous_val.comp continuous_subtype_val
    have hM : Continuous (fun g : slPm2Subgroup ↦
        ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * symTwoMat v *
          ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) :=
      (hg.matrix_mul continuous_const).matrix_mul hg.matrix_transpose
    have hfun : (fun g : slPm2Subgroup ↦ symTwoRep g v) = fun g : slPm2Subgroup ↦
        symTwoVec (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * symTwoMat v *
          ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) :=
      funext fun g ↦ symTwoRep_eq_symTwoVec g v
    rw [hfun]
    refine Continuous.prodMk ?_ ?_
    · exact ((hM.matrix_elem 0 0).add (hM.matrix_elem 1 1)).div_const 2
    · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
      fin_cases i
      · exact ((hM.matrix_elem 0 0).sub (hM.matrix_elem 1 1)).div_const 2
      · exact hM.matrix_elem 0 1
  let e0 : ℝ × EuclideanSpace ℝ (Fin 2) := (1, 0)
  let e1 : ℝ × EuclideanSpace ℝ (Fin 2) := (0, EuclideanSpace.single 0 1)
  let e2 : ℝ × EuclideanSpace ℝ (Fin 2) := (0, EuclideanSpace.single 1 1)
  let c0 : (ℝ × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
    ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))
  let c1 : (ℝ × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj 0).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2)))
  let c2 : (ℝ × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj 1).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2)))
  have hexpand : ∀ v : ℝ × EuclideanSpace ℝ (Fin 2),
      v = c0 v • e0 + c1 v • e1 + c2 v • e2 := fun v ↦ by
    ext i
    · simp [c0, c1, c2, e0, e1, e2]
    · fin_cases i <;> simp [c0, c1, c2, e0, e1, e2, EuclideanSpace.single]
  have hclm_eq : (fun g : slPm2Subgroup ↦
      ((symTwoRep g).toContinuousLinearEquiv :
        (ℝ × EuclideanSpace ℝ (Fin 2)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin 2)))) =
      fun g ↦ c0.smulRight (symTwoRep g e0) + c1.smulRight (symTwoRep g e1) +
        c2.smulRight (symTwoRep g e2) := by
    funext g
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [ContinuousLinearEquiv.coe_coe, LorentzGroup.coe_toContinuousLinearEquiv,
      add_apply, add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply]
    conv_lhs => rw [hexpand v, map_add, map_add, map_smul, map_smul, map_smul]
  change Continuous (fun g : slPm2Subgroup ↦
    ((symTwoRep g).toContinuousLinearEquiv :
      (ℝ × EuclideanSpace ℝ (Fin 2)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin 2))))
  rw [hclm_eq]
  exact (((ContinuousLinearMap.smulRightL ℝ _ _ c0).continuous.comp (hcont_ev e0)).add
    ((ContinuousLinearMap.smulRightL ℝ _ _ c1).continuous.comp (hcont_ev e1))).add
    ((ContinuousLinearMap.smulRightL ℝ _ _ c2).continuous.comp (hcont_ev e2))

/-- Exact hyperbolic displacement identity for `symTwoRep g` acting on `hypOrigin 1`. -/
theorem cosh_hypDist_hypOrigin_symTwoRep (g : slPm2Subgroup) :
    Real.cosh (hypDist (hypOrigin 1) (symTwoRep g • hypOrigin 1)) =
      (1 / 2 : ℝ) * ∑ i : Fin 2, ∑ j : Fin 2,
        ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j ^ 2 := by
  have h0 : hypLift (hypOrigin 1).ofWithMetric = (1, (0 : EuclideanSpace ℝ (Fin 2))) :=
    Prod.ext (by rw [hypLift_fst, ofWithMetric_hypOrigin, hypTime_zero])
      (by rw [hypLift_snd, ofWithMetric_hypOrigin])
  rw [cosh_hypDist, LorentzGroup.hypLift_smul, h0, TauCeti.lorentzForm_apply]
  have hS : symTwoMat (1, (0 : EuclideanSpace ℝ (Fin 2))) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [symTwoMat]
  simp only [inner_zero_left, zero_sub, one_mul, neg_neg]
  change (symTwoRep g (1, (0 : EuclideanSpace ℝ (Fin 2)))).1 = _
  rw [symTwoRep_eq_symTwoVec, hS, Matrix.mul_one]
  simp only [symTwoVec, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  ring

/-- Any closed subgroup of `slPm2Subgroup` fixing a point `y₀ : HypSpace 1` under `symTwoRep`
is compact. -/
theorem isCompact_of_isClosed_stabilizes_hypSpace (H : Subgroup slPm2Subgroup)
    (hH : IsClosed (H : Set slPm2Subgroup)) (y₀ : HypSpace 1)
    (hstab : ∀ h ∈ H, symTwoRep h • y₀ = y₀) :
    IsCompact (H : Set slPm2Subgroup) := by
  refine isCompact_slPm2Subgroup_of_isClosed_bounded hH
    ⟨Real.sqrt (2 * Real.cosh (2 * hypDist (hypOrigin 1) y₀)), fun h hh i j ↦ ?_⟩
  have htri : hypDist (hypOrigin 1) (symTwoRep h • hypOrigin 1) ≤
      2 * hypDist (hypOrigin 1) y₀ := by
    calc hypDist (hypOrigin 1) (symTwoRep h • hypOrigin 1)
        ≤ hypDist (hypOrigin 1) y₀ + hypDist y₀ (symTwoRep h • hypOrigin 1) :=
          hypDist_triangle _ _ _
      _ = hypDist (hypOrigin 1) y₀ +
            hypDist (symTwoRep h • y₀) (symTwoRep h • hypOrigin 1) := by rw [hstab h hh]
      _ = hypDist (hypOrigin 1) y₀ + hypDist y₀ (hypOrigin 1) := by rw [hypDist_smul]
      _ = 2 * hypDist (hypOrigin 1) y₀ := by rw [hypDist_comm y₀ (hypOrigin 1)]; ring
  have hcosh : Real.cosh (hypDist (hypOrigin 1) (symTwoRep h • hypOrigin 1)) ≤
      Real.cosh (2 * hypDist (hypOrigin 1) y₀) :=
    Real.cosh_le_cosh.mpr (by
      rw [abs_of_nonneg (hypDist_nonneg _ _),
        abs_of_nonneg (mul_nonneg zero_le_two (hypDist_nonneg _ _))]
      exact htri)
  rw [cosh_hypDist_hypOrigin_symTwoRep h] at hcosh
  have hsq : ((h : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j ^ 2 ≤
      2 * Real.cosh (2 * hypDist (hypOrigin 1) y₀) := by
    have hle : ((h : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j ^ 2 ≤
        ∑ a : Fin 2, ∑ b : Fin 2,
          ((h : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) a b ^ 2 := by
      refine le_trans ?_ (Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦
        sq_nonneg _) (Finset.mem_univ i))
      exact Finset.single_le_sum (fun b _ ↦ sq_nonneg _) (Finset.mem_univ j)
    linarith
  simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq

end SymTwoRep

/-! ### 3. Equivariant boundary homeomorphism `ℙ ℝ (Fin 2 → ℝ) ≃ₜ HypSphere 1` -/

section BoundaryHomeo

private lemma e2_norm_sq_eq (w : EuclideanSpace ℝ (Fin 2)) :
    ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma eq_zero_of_sum_sq_eq_zero {v : Fin 2 → ℝ} (h : v 0 ^ 2 + v 1 ^ 2 = 0) :
    v = 0 := by
  have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  exact funext fun i ↦ by fin_cases i <;> [exact h0; exact h1]

private lemma sum_sq_ne_zero {v : Fin 2 → ℝ} (hv : v ≠ 0) : v 0 ^ 2 + v 1 ^ 2 ≠ 0 :=
  fun h0 ↦ hv (eq_zero_of_sum_sq_eq_zero h0)

/-- Underlying Veronese map `ℙ ℝ (Fin 2 → ℝ) → HypSphere 1`. -/
def projToHypSphereFun : ℙ ℝ (Fin 2 → ℝ) → LorentzGroup.HypSphere 1 :=
  Projectivization.lift
    (fun v : {w : Fin 2 → ℝ // w ≠ 0} ↦
      ⟨(v.1 0 ^ 2 + v.1 1 ^ 2)⁻¹ • WithLp.toLp 2 ![v.1 0 ^ 2 - v.1 1 ^ 2, 2 * v.1 0 * v.1 1], by
        have hr : 0 < v.1 0 ^ 2 + v.1 1 ^ 2 :=
          lt_of_le_of_ne (by positivity) (sum_sq_ne_zero v.2).symm
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
        have hsq : ‖(WithLp.toLp 2 ![v.1 0 ^ 2 - v.1 1 ^ 2, 2 * v.1 0 * v.1 1] :
            EuclideanSpace ℝ (Fin 2))‖ ^ 2 = (v.1 0 ^ 2 + v.1 1 ^ 2) ^ 2 := by
          rw [e2_norm_sq_eq]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
        have hnorm : ‖(WithLp.toLp 2 ![v.1 0 ^ 2 - v.1 1 ^ 2, 2 * v.1 0 * v.1 1] :
            EuclideanSpace ℝ (Fin 2))‖ = v.1 0 ^ 2 + v.1 1 ^ 2 := by
          have h := congrArg Real.sqrt hsq
          rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hr.le] at h
        rw [hnorm, inv_mul_cancel₀ hr.ne']⟩)
    (fun a b t hab ↦ by
      have ht : t ≠ 0 := fun h0 ↦ a.2 (by simp [hab, h0])
      apply Subtype.ext
      refine PiLp.ext fun i ↦ ?_
      have h0 : a.1 0 = t * b.1 0 := congrFun hab 0
      have h1 : a.1 1 = t * b.1 1 := congrFun hab 1
      have hden : (t * b.1 0) ^ 2 + (t * b.1 1) ^ 2 = t ^ 2 * (b.1 0 ^ 2 + b.1 1 ^ 2) := by ring
      fin_cases i
      · simp only [PiLp.smul_apply, smul_eq_mul, h0, h1, Fin.zero_eta, Matrix.cons_val_zero, hden]
        field_simp [ht]
      · simp only [PiLp.smul_apply, smul_eq_mul, h0, h1, Fin.mk_one, Matrix.cons_val_zero,
          Matrix.cons_val_one, hden]
        field_simp [ht])

/-- Equivariant Veronese homeomorphism `ℙ ℝ (Fin 2 → ℝ) ≃ₜ HypSphere 1`. -/
def projHomeoHypSphere : ℙ ℝ (Fin 2 → ℝ) ≃ₜ LorentzGroup.HypSphere 1 :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective projToHypSphereFun (by
      refine ⟨fun p q hpq ↦ ?_, fun θ ↦ ?_⟩
      · induction p using Projectivization.ind with | h v hv =>
        induction q using Projectivization.ind with | h w hw =>
        have h0 := congrArg (fun θ : LorentzGroup.HypSphere 1 ↦
          (θ : EuclideanSpace ℝ (Fin 2)) 0) hpq
        have h1 := congrArg (fun θ : LorentzGroup.HypSphere 1 ↦
          (θ : EuclideanSpace ℝ (Fin 2)) 1) hpq
        simp only [projToHypSphereFun, Projectivization.lift_mk, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
        set rv := v 0 ^ 2 + v 1 ^ 2
        set rw_ := w 0 ^ 2 + w 1 ^ 2
        have hrv : rv ≠ 0 := sum_sq_ne_zero hv
        have hrw : rw_ ≠ 0 := sum_sq_ne_zero hw
        have hc0 : (v 0 ^ 2 - v 1 ^ 2) * rw_ = (w 0 ^ 2 - w 1 ^ 2) * rv := by
          field_simp [hrv, hrw] at h0; linarith
        have hc1 : (2 * v 0 * v 1) * rw_ = (2 * w 0 * w 1) * rv := by
          field_simp [hrv, hrw] at h1; linarith
        have hdet : Projectivization.detFinTwo v w = 0 := by
          have hid : 2 * (v 0 * w 1 - v 1 * w 0) ^ 2 =
              (rv * rw_ - (v 0 ^ 2 - v 1 ^ 2) * (w 0 ^ 2 - w 1 ^ 2)) -
                (2 * v 0 * v 1) * (2 * w 0 * w 1) := by
            change 2 * (v 0 * w 1 - v 1 * w 0) ^ 2 =
              ((v 0 ^ 2 + v 1 ^ 2) * (w 0 ^ 2 + w 1 ^ 2) -
                (v 0 ^ 2 - v 1 ^ 2) * (w 0 ^ 2 - w 1 ^ 2)) -
                (2 * v 0 * v 1) * (2 * w 0 * w 1)
            ring
          have hsub1 : (v 0 ^ 2 - v 1 ^ 2) * (w 0 ^ 2 - w 1 ^ 2) +
              (2 * v 0 * v 1) * (2 * w 0 * w 1) = rv * rw_ := by
            have hp := congrArg (fun x ↦ x * (w 0 ^ 2 - w 1 ^ 2)) hc0
            have hq := congrArg (fun x ↦ x * (2 * w 0 * w 1)) hc1
            have hrw_sq : (w 0 ^ 2 - w 1 ^ 2) ^ 2 + (2 * w 0 * w 1) ^ 2 = rw_ ^ 2 := by
              change (w 0 ^ 2 - w 1 ^ 2) ^ 2 + (2 * w 0 * w 1) ^ 2 = (w 0 ^ 2 + w 1 ^ 2) ^ 2
              ring
            have hmul : ((v 0 ^ 2 - v 1 ^ 2) * (w 0 ^ 2 - w 1 ^ 2) +
                (2 * v 0 * v 1) * (2 * w 0 * w 1)) * rw_ = rv * rw_ * rw_ := by
              linear_combination hp + hq - rv * hrw_sq
            exact mul_right_cancel₀ hrw hmul
          have hsq0 : (v 0 * w 1 - v 1 * w 0) ^ 2 = 0 := by linarith
          rw [Projectivization.detFinTwo_def]
          exact sq_eq_zero_iff.mp hsq0
        exact (Projectivization.mk_eq_mk_iff_detFinTwo_eq_zero hv hw).mpr hdet
      · have hθ : (θ : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 +
            (θ : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 = 1 := by
          have hn := LorentzGroup.hypSphere_norm θ
          have hsq : ‖(θ : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by rw [hn, one_pow]
          rwa [e2_norm_sq_eq] at hsq
        set a := (θ : EuclideanSpace ℝ (Fin 2)) 0
        set b := (θ : EuclideanSpace ℝ (Fin 2)) 1
        by_cases ha : a = -1
        · have hb : b = 0 := by nlinarith
          have hne : (![(0 : ℝ), 1] : Fin 2 → ℝ) ≠ 0 := by
            intro h; have := congrFun h 1; norm_num at this
          refine ⟨Projectivization.mk ℝ ![0, 1] hne, Subtype.ext (PiLp.ext fun i ↦ ?_)⟩
          fin_cases i <;> simp [projToHypSphereFun, a, b, ha, hb]
        · have h1a : 1 + a ≠ 0 := fun h ↦ ha (by linarith)
          have hne : (![1 + a, b] : Fin 2 → ℝ) ≠ 0 := by
            intro h; exact h1a (by simpa using congrFun h 0)
          refine ⟨Projectivization.mk ℝ ![1 + a, b] hne, Subtype.ext (PiLp.ext fun i ↦ ?_)⟩
          have hden : (1 + a) ^ 2 + b ^ 2 = 2 * (1 + a) := by linear_combination hθ
          fin_cases i
          · simp only [projToHypSphereFun, Projectivization.lift_mk, PiLp.smul_apply, smul_eq_mul,
              Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, hden]
            have hnum : (1 + a) ^ 2 - b ^ 2 = 2 * (1 + a) * a := by
              calc (1 + a) ^ 2 - b ^ 2 = (1 - b ^ 2) + 2 * a + a ^ 2 := by ring
                _ = ((a ^ 2 + b ^ 2) - b ^ 2) + 2 * a + a ^ 2 := by rw [hθ]
                _ = 2 * (1 + a) * a := by ring
            rw [hnum]
            field_simp [h1a]
            rfl
          · simp only [projToHypSphereFun, Projectivization.lift_mk, PiLp.smul_apply, smul_eq_mul,
              Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, hden]
            field_simp [h1a]
            rfl))
    (by
      rw [Projectivization.isQuotientMap_mk'.continuous_iff]
      have hc0 : Continuous (fun v : {w : Fin 2 → ℝ // w ≠ 0} ↦ v.1 0) :=
        (continuous_apply 0).comp continuous_subtype_val
      have hc1 : Continuous (fun v : {w : Fin 2 → ℝ // w ≠ 0} ↦ v.1 1) :=
        (continuous_apply 1).comp continuous_subtype_val
      have hden : Continuous (fun v : {w : Fin 2 → ℝ // w ≠ 0} ↦ v.1 0 ^ 2 + v.1 1 ^ 2) :=
        (hc0.pow 2).add (hc1.pow 2)
      have hne : ∀ v : {w : Fin 2 → ℝ // w ≠ 0}, v.1 0 ^ 2 + v.1 1 ^ 2 ≠ 0 :=
        fun v ↦ sum_sq_ne_zero v.2
      have hvec : Continuous (fun v : {w : Fin 2 → ℝ // w ≠ 0} ↦
          (v.1 0 ^ 2 + v.1 1 ^ 2)⁻¹ •
            WithLp.toLp 2 ![v.1 0 ^ 2 - v.1 1 ^ 2, 2 * v.1 0 * v.1 1]) :=
        (hden.inv₀ hne).smul ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
          fin_cases i
          · exact (hc0.pow 2).sub (hc1.pow 2)
          · exact (continuous_const.mul hc0).mul hc1))
      exact hvec.subtype_mk _)

/-- Coordinate evaluation of `projHomeoHypSphere` on `Projectivization.mk ℝ v hv`. -/
@[simp, grind =]
theorem projHomeoHypSphere_mk {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    (projHomeoHypSphere (Projectivization.mk ℝ v hv) : EuclideanSpace ℝ (Fin 2)) =
      (v 0 ^ 2 + v 1 ^ 2)⁻¹ • WithLp.toLp 2 ![v 0 ^ 2 - v 1 ^ 2, 2 * v 0 * v 1] :=
  rfl

private lemma symTwoMat_null_proj (v : Fin 2 → ℝ) (hv : v ≠ 0) :
    symTwoMat (1, (projHomeoHypSphere (Projectivization.mk ℝ v hv) :
        EuclideanSpace ℝ (Fin 2))) =
      (2 / (v 0 ^ 2 + v 1 ^ 2)) • Matrix.of (fun i j : Fin 2 ↦ v i * v j) := by
  have hr : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := sum_sq_ne_zero hv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [symTwoMat, projHomeoHypSphere_mk, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, PiLp.smul_apply, smul_eq_mul, Matrix.smul_apply, Fin.zero_eta,
      Fin.mk_one]
  · field_simp [hr]; ring
  · field_simp [hr]
  · field_simp [hr]
  · field_simp [hr]; ring

private lemma mulVec_gl_ne_zero (g : GL (Fin 2) ℝ) {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    (g : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v ≠ 0 :=
  fun h0 ↦ hv (Matrix.eq_zero_of_mulVec_eq_zero
    (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit)) h0)

private lemma symTwoRep_null_proj (g : slPm2Subgroup) {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    let w : Fin 2 → ℝ := ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v
    have hw : w ≠ 0 := mulVec_gl_ne_zero (g : GL (Fin 2) ℝ) hv
    symTwoRep g (1, (projHomeoHypSphere (Projectivization.mk ℝ v hv) :
        EuclideanSpace ℝ (Fin 2))) =
      ((w 0 ^ 2 + w 1 ^ 2) / (v 0 ^ 2 + v 1 ^ 2)) •
        (1, (projHomeoHypSphere (Projectivization.mk ℝ w hw) : EuclideanSpace ℝ (Fin 2))) := by
  intro w hw
  have hrv : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := sum_sq_ne_zero hv
  have hrw : w 0 ^ 2 + w 1 ^ 2 ≠ 0 := sum_sq_ne_zero hw
  have hconj : ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
      Matrix.of (fun i j : Fin 2 ↦ v i * v j) *
      ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ =
      Matrix.of (fun i j : Fin 2 ↦ w i * w j) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, w, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]
    ring
  have hM : ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
      symTwoMat (1, (projHomeoHypSphere (Projectivization.mk ℝ v hv) :
        EuclideanSpace ℝ (Fin 2))) *
      ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ =
      symTwoMat (((w 0 ^ 2 + w 1 ^ 2) / (v 0 ^ 2 + v 1 ^ 2)) •
        (1, (projHomeoHypSphere (Projectivization.mk ℝ w hw) : EuclideanSpace ℝ (Fin 2)))) := by
    rw [symTwoMat_null_proj v hv, Matrix.mul_smul, Matrix.smul_mul, hconj, symTwoMat_smul,
      symTwoMat_null_proj w hw, smul_smul]
    congr 1
    field_simp [hrv, hrw]
  rw [symTwoRep_eq_symTwoVec, hM, symTwoVec_symTwoMat]

/-- Conformal factor formula for `symTwoRep g` at `projHomeoHypSphere (mk ℝ v hv)`. -/
theorem lorentzFactor_symTwoRep_projHomeoHypSphere (g : slPm2Subgroup) {v : Fin 2 → ℝ}
    (hv : v ≠ 0) :
    LorentzGroup.lorentzFactor (symTwoRep g)
        (projHomeoHypSphere (Projectivization.mk ℝ v hv)) =
      ‖WithLp.toLp 2 (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v)‖ ^ 2 /
        ‖WithLp.toLp 2 v‖ ^ 2 := by
  have hnull := LorentzGroup.lorentz_apply_null (symTwoRep g)
    (projHomeoHypSphere (Projectivization.mk ℝ v hv))
  have hfst : (symTwoRep g (1, (projHomeoHypSphere (Projectivization.mk ℝ v hv) :
      EuclideanSpace ℝ (Fin 2)))).1 =
      LorentzGroup.lorentzFactor (symTwoRep g)
        (projHomeoHypSphere (Projectivization.mk ℝ v hv)) := by
    simpa using congrArg Prod.fst hnull
  have h := congrArg Prod.fst (symTwoRep_null_proj g hv)
  rw [hfst] at h
  have h1 : LorentzGroup.lorentzFactor (symTwoRep g)
      (projHomeoHypSphere (Projectivization.mk ℝ v hv)) =
      ((((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) 0 ^ 2 +
          (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) 1 ^ 2) /
        (v 0 ^ 2 + v 1 ^ 2) := by
    simpa using h
  rw [h1, e2_norm_sq_eq, e2_norm_sq_eq]

/-- Equivariance of `projHomeoHypSphere` with respect to `symTwoRep`. -/
@[simp, grind =]
theorem projHomeoHypSphere_smul (g : slPm2Subgroup) (p : ℙ ℝ (Fin 2 → ℝ)) :
    projHomeoHypSphere ((g : GL (Fin 2) ℝ) • p) =
      symTwoRep g • projHomeoHypSphere p := by
  induction p using Projectivization.ind with | h v hv =>
  have h0 : ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v ≠ 0 :=
    mulVec_gl_ne_zero (g : GL (Fin 2) ℝ) hv
  have hsmul : (g : GL (Fin 2) ℝ) • Projectivization.mk ℝ v hv =
      Projectivization.mk ℝ (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) h0 := rfl
  rw [hsmul]
  apply Subtype.ext
  rw [LorentzGroup.smul_sphere_coe]
  have hnull := symTwoRep_null_proj g hv
  have hsnd := congrArg Prod.snd hnull
  have hnull2 := LorentzGroup.lorentz_apply_null (symTwoRep g)
    (projHomeoHypSphere (Projectivization.mk ℝ v hv))
  have hfst : LorentzGroup.lorentzFactor (symTwoRep g)
      (projHomeoHypSphere (Projectivization.mk ℝ v hv)) =
      ((((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) 0 ^ 2 +
          (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) 1 ^ 2) /
        (v 0 ^ 2 + v 1 ^ 2) := by
    have ha : (symTwoRep g (1, (projHomeoHypSphere (Projectivization.mk ℝ v hv) :
        EuclideanSpace ℝ (Fin 2)))).1 =
        LorentzGroup.lorentzFactor (symTwoRep g)
          (projHomeoHypSphere (Projectivization.mk ℝ v hv)) := by
      simpa using congrArg Prod.fst hnull2
    rw [← ha]
    simpa using congrArg Prod.fst hnull
  have hpos : 0 < LorentzGroup.lorentzFactor (symTwoRep g)
      (projHomeoHypSphere (Projectivization.mk ℝ v hv)) :=
    LorentzGroup.lorentzFactor_pos _ _
  have hsnd' : (symTwoRep g (1, (projHomeoHypSphere (Projectivization.mk ℝ v hv) :
      EuclideanSpace ℝ (Fin 2)))).2 =
      (((((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) 0 ^ 2 +
          (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) 1 ^ 2) /
        (v 0 ^ 2 + v 1 ^ 2)) •
        (projHomeoHypSphere (Projectivization.mk ℝ
          (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) h0) :
          EuclideanSpace ℝ (Fin 2)) := by
    simpa using hsnd
  rw [hsnd', ← hfst, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]

end BoundaryHomeo

/-! ### 4. Furstenberg's lemma and finite invariant subsets in `SL^{±}(2, ℝ)` -/

section FurstenbergLemma

/-- On `ℙ ℝ (Fin 2 → ℝ)`, projective non-degeneracy is equivalent to atomlessness. -/
theorem isNonDegenerate_iff_nullSingletonClass (μ : Measure (ℙ ℝ (Fin 2 → ℝ))) :
    Projectivization.IsNonDegenerate μ ↔ NullSingletonClass μ := by
  constructor
  · intro hnd
    refine ⟨fun p ↦ ?_⟩
    let W : Submodule ℝ (Fin 2 → ℝ) := Submodule.span ℝ {p.rep}
    have hW_ne : W ≠ ⊤ := by
      intro htop
      have hle : Module.finrank ℝ W ≤ 1 := by
        simpa using finrank_span_le_card ({p.rep} : Set (Fin 2 → ℝ))
      rw [htop, finrank_top, Module.finrank_fin_fun] at hle
      omega
    have hpW : ({p} : Set (ℙ ℝ (Fin 2 → ℝ))) ⊆ (W.projectivization : Set (ℙ ℝ (Fin 2 → ℝ))) := by
      intro q hq
      rw [mem_singleton_iff] at hq
      rw [hq, ← Projectivization.mk_rep p]
      exact (Submodule.mk_mem_projectivization_iff W (Projectivization.rep_ne_zero p)).mpr
        (Submodule.subset_span (mem_singleton _))
    exact measure_mono_null hpW (hnd W hW_ne)
  · intro hns W hW_ne
    by_cases hbot : W = ⊥
    · have hemp : (W.projectivization : Set (ℙ ℝ (Fin 2 → ℝ))) = ∅ := by
        ext p
        induction p using Projectivization.ind with | h v hv =>
        rw [SetLike.mem_coe, Submodule.mk_mem_projectivization_iff, hbot, Submodule.mem_bot]
        simp [hv]
      rw [hemp, measure_empty]
    · obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have hlt : Module.finrank ℝ W < 2 := by
        have hle := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hW_ne)
        simpa [Module.finrank_fin_fun] using hle
      have hpos : 0 < Module.finrank ℝ W :=
        Nat.pos_of_ne_zero fun h0 ↦ by
          have hbot' : W = ⊥ := Submodule.finrank_eq_zero.mp h0
          rw [hbot', Submodule.mem_bot] at hvW
          exact hv0 hvW
      have hrank1 : Module.finrank ℝ W = 1 := by omega
      have hspan : Submodule.span ℝ {v} = W := by
        refine Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (singleton_subset_iff.mpr hvW)) ?_
        rw [hrank1, finrank_span_singleton hv0]
      have hset : (W.projectivization : Set (ℙ ℝ (Fin 2 → ℝ))) =
          {Projectivization.mk ℝ v hv0} := by
        ext p
        induction p using Projectivization.ind with | h w hw =>
        simp only [SetLike.mem_coe, Submodule.mk_mem_projectivization_iff, ← hspan,
          Submodule.mem_span_singleton, mem_singleton_iff]
        constructor
        · rintro ⟨c, rfl⟩
          have hc : c ≠ 0 := fun hc0 ↦ hw (by simp [hc0])
          exact (Projectivization.mk_eq_mk_iff' ℝ (c • v) v (by simp [hc, hv0]) hv0).mpr
            ⟨c, rfl⟩
        · intro heq
          obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℝ w v hw hv0).mp heq
          exact ⟨(c : ℝ), by rw [← hc, Units.smul_def]⟩
      rw [hset]
      exact hns.measure_singleton _

/-- Any subgroup `H ≤ slPm2Subgroup` preserving a finite subset `F ⊆ ℙ ℝ (Fin 2 → ℝ)` of
cardinality at least `3` is finite. -/
theorem finite_of_preserves_finset_three (H : Subgroup slPm2Subgroup)
    {F : Finset (ℙ ℝ (Fin 2 → ℝ))} (hF : 3 ≤ F.card)
    (hinv : ∀ h ∈ H, ((h : GL (Fin 2) ℝ) • ·) '' (F : Set (ℙ ℝ (Fin 2 → ℝ))) = F) :
    (H : Set slPm2Subgroup).Finite := by
  classical
  have hmem : ∀ h ∈ H, ∀ p ∈ F, (h : GL (Fin 2) ℝ) • p ∈ F := by
    intro h hh p hp
    have heq := hinv h hh
    rw [← Finset.mem_coe, ← heq]
    exact ⟨p, hp, rfl⟩
  let act : H →* Equiv.Perm F :=
    { toFun := fun h ↦ Equiv.ofBijective
        (fun p ↦ ⟨(h.1 : GL (Fin 2) ℝ) • p.1, hmem h.1 h.2 p.1 p.2⟩)
        (Finite.injective_iff_bijective.mp fun p q hpq ↦
          Subtype.ext (MulAction.injective (h.1 : GL (Fin 2) ℝ) (congrArg Subtype.val hpq)))
      map_one' := by
        ext ⟨p, hp⟩
        simp
      map_mul' := fun a b ↦ by
        ext ⟨p, hp⟩
        simp [mul_smul] }
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
  have hcard1 : 2 ≤ (F.erase p₀).card := by rw [Finset.card_erase_of_mem hp₀]; omega
  obtain ⟨p₁, hp₁_er⟩ := Finset.card_pos.mp (by omega : 0 < (F.erase p₀).card)
  have hp₁ : p₁ ∈ F := (Finset.mem_erase.mp hp₁_er).2
  have h01 : p₀ ≠ p₁ := (Finset.mem_erase.mp hp₁_er).1.symm
  have hcard2 : 1 ≤ ((F.erase p₀).erase p₁).card := by rw [Finset.card_erase_of_mem hp₁_er]; omega
  obtain ⟨p₂, hp₂_er⟩ := Finset.card_pos.mp (by omega : 0 < ((F.erase p₀).erase p₁).card)
  have h12 : p₁ ≠ p₂ := (Finset.mem_erase.mp hp₂_er).1.symm
  have hp₂_er0 := (Finset.mem_erase.mp hp₂_er).2
  have h02 : p₀ ≠ p₂ := (Finset.mem_erase.mp hp₂_er0).1.symm
  have hp₂ : p₂ ∈ F := (Finset.mem_erase.mp hp₂_er0).2
  have hker_scalar : ∀ h ∈ act.ker, h = 1 ∨
      ((h.1 : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = -1 := by
    intro h hh
    have hfix : ∀ p ∈ F, (h.1 : GL (Fin 2) ℝ) • p = p := fun p hp ↦ by
      have happ := Equiv.Perm.ext_iff.mp (MonoidHom.mem_ker.mp hh) ⟨p, hp⟩
      exact congrArg Subtype.val happ
    have hmk : Matrix.ProjGenLinGroup.mk (h.1 : GL (Fin 2) ℝ) = 1 := by
      refine (Projectivization.existsUnique_pgl_smul_three h01 h02 h12 h01 h02 h12).unique
        ⟨?_, ?_, ?_⟩ ⟨one_smul _ _, one_smul _ _, one_smul _ _⟩
      · simpa [Projectivization.pgl_mk_smul] using hfix p₀ hp₀
      · simpa [Projectivization.pgl_mk_smul] using hfix p₁ hp₁
      · simpa [Projectivization.pgl_mk_smul] using hfix p₂ hp₂
    have hcen : (h.1 : GL (Fin 2) ℝ) ∈ Subgroup.center (GL (Fin 2) ℝ) :=
      (QuotientGroup.eq_one_iff _).mp hmk
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hcen
    obtain ⟨c, hc⟩ := hcen
    have hc_sq : (c : ℝ) ^ 2 = 1 := by
      have hdet := (h.1 : slPm2Subgroup).2
      change |((h.1 : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det| = 1 at hdet
      rw [← hc, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
        Matrix.det_diagonal, Finset.prod_const, Finset.card_fin, abs_pow, sq_abs] at hdet
      exact hdet
    rcases sq_eq_one_iff.mp hc_sq with hc1 | hcm1
    · left
      apply Subtype.ext
      apply Subtype.ext
      apply Units.ext
      rw [← hc, Matrix.GeneralLinearGroup.coe_scalar]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hc1]
    · right
      rw [← hc, Matrix.GeneralLinearGroup.coe_scalar]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hcm1]
  have hker_fin : Finite act.ker := by
    refine Finite.of_injective (fun h : act.ker ↦
        decide ((h.1.1 : slPm2Subgroup) = 1)) fun a b hab ↦ ?_
    have heq : (a.1.1 : slPm2Subgroup) = 1 ↔ (b.1.1 : slPm2Subgroup) = 1 := by
      simpa only [decide_eq_decide] using hab
    rcases hker_scalar a.1 a.2 with ha1 | ham1 <;> rcases hker_scalar b.1 b.2 with hb1 | hbm1
    · exact Subtype.ext (ha1.trans hb1.symm)
    · have ha' : (a.1.1 : slPm2Subgroup) = 1 := congrArg Subtype.val ha1
      have hb' : (b.1.1 : slPm2Subgroup) = 1 := heq.mp ha'
      have h0 : ((1 : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = -1 := by
        rw [← hbm1, hb']
        rfl
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0
      norm_num at h00
    · have hb' : (b.1.1 : slPm2Subgroup) = 1 := congrArg Subtype.val hb1
      have ha' : (a.1.1 : slPm2Subgroup) = 1 := heq.mpr hb'
      have h0 : ((1 : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = -1 := by
        rw [← ham1, ha']
        rfl
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0
      norm_num at h00
    · apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      apply Units.ext
      exact ham1.trans hbm1.symm
  have hquot_fin : Finite (H ⧸ act.ker) :=
    Finite.of_equiv act.range (QuotientGroup.quotientKerEquivRange act).toEquiv.symm
  have hH_fin : Finite H :=
    Finite.of_equiv ((H ⧸ act.ker) × act.ker)
      (Subgroup.groupEquivQuotientProdSubgroup (s := act.ker)).symm
  exact Set.finite_coe_iff.mp hH_fin

/-- Any subgroup `H ≤ slPm2Subgroup` preserving a finite subset `F ⊆ ℙ ℝ (Fin 2 → ℝ)` of
cardinality at least `3` is compact. -/
theorem isCompact_of_preserves_finset_three (H : Subgroup slPm2Subgroup)
    {F : Finset (ℙ ℝ (Fin 2 → ℝ))} (hF : 3 ≤ F.card)
    (hinv : ∀ h ∈ H, ((h : GL (Fin 2) ℝ) • ·) '' (F : Set (ℙ ℝ (Fin 2 → ℝ))) = F) :
    IsCompact (H : Set slPm2Subgroup) :=
  (finite_of_preserves_finset_three H hF hinv).isCompact

private lemma gl_smul_eq_toLin_smul (g : GL (Fin 2) ℝ) (p : ℙ ℝ (Fin 2 → ℝ)) :
    g • p = Matrix.GeneralLinearGroup.toLin g • p := by
  induction p using Projectivization.ind with | h v hv =>
  rfl

private lemma continuous_det_fin_two_clm :
    Continuous (fun L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) ↦
      LinearMap.det (L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))) := by
  have heq : (fun L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) ↦
        LinearMap.det (L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))) =
      fun L ↦ (Matrix.of fun i j ↦ L (Pi.single j 1) i).det := by
    ext L
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2))]
    congr 1
  rw [heq]
  refine Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)
  exact (continuous_apply i).comp
    (isBoundedBilinearMap_apply.continuous.comp (continuous_id.prodMk continuous_const))

/-- **Furstenberg's lemma for `slPm2Subgroup`**: if a closed subgroup `H ≤ slPm2Subgroup` preserves
a Borel probability measure `μ` on `ℙ ℝ (Fin 2 → ℝ)`, then either `H` is compact or `H` preserves
a nonempty finite subset `F ⊆ ℙ ℝ (Fin 2 → ℝ)` of cardinality at most `2`. -/
theorem isCompact_or_exists_invariant_finset_of_map_eq (H : Subgroup slPm2Subgroup)
    (hH : IsClosed (H : Set slPm2Subgroup)) (μ : Measure (ℙ ℝ (Fin 2 → ℝ)))
    [IsProbabilityMeasure μ]
    (hμ : ∀ h ∈ H, Measure.map (fun p ↦ (h : GL (Fin 2) ℝ) • p) μ = μ) :
    IsCompact (H : Set slPm2Subgroup) ∨
      ∃ F : Finset (ℙ ℝ (Fin 2 → ℝ)), F.Nonempty ∧ F.card ≤ 2 ∧
        ∀ h ∈ H, ((h : GL (Fin 2) ℝ) • ·) '' (F : Set (ℙ ℝ (Fin 2 → ℝ))) = F := by
  classical
  by_cases hns : NullSingletonClass μ
  · left
    have hnd : Projectivization.IsNonDegenerate μ :=
      (isNonDegenerate_iff_nullSingletonClass μ).mpr hns
    by_contra hnc
    have hunb : ∀ n : ℕ, ∃ h ∈ H, ∃ i j : Fin 2,
        (n + 1 : ℝ) < |((h : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j| := by
      intro n
      by_contra hle
      push Not at hle
      exact hnc (isCompact_slPm2Subgroup_of_isClosed_bounded hH ⟨n + 1, hle⟩)
    choose h hhH hi hj hbound using hunb
    let g : ℕ → LinearMap.GeneralLinearGroup ℝ (Fin 2 → ℝ) :=
      fun n ↦ Matrix.GeneralLinearGroup.toLin (h n : GL (Fin 2) ℝ)
    have hg_stab : ∀ n, g n ∈ Projectivization.glStabilizer μ := fun n ↦ by
      rw [Projectivization.mem_glStabilizer_iff]
      have hfun : (fun p : ℙ ℝ (Fin 2 → ℝ) ↦ g n • p) = fun p ↦ (h n : GL (Fin 2) ℝ) • p :=
        funext fun p ↦ (gl_smul_eq_toLin_smul (h n : GL (Fin 2) ℝ) p).symm
      rw [hfun]
      exact hμ (h n) (hhH n)
    obtain ⟨e, φ, hφ_mono, -, -, hlim⟩ :=
      Projectivization.exists_subseq_tendsto_mem_glStabilizer_of_isNonDegenerate hnd hg_stab
    let T : ℕ → (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
      fun n ↦ (g n : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)).toContinuousLinearMap
    let E : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
      (e : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)).toContinuousLinearMap
    have hnorm_ge : ∀ n : ℕ, (n + 1 : ℝ) < ‖T n‖ := fun n ↦ by
      let ej : Fin 2 → ℝ := Pi.single (hj n) (1 : ℝ)
      have heval : |((h n : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) (hi n) (hj n)| ≤
          ‖T n ej‖ := by
        have hcomp : ((h n : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) (hi n) (hj n) =
            T n ej (hi n) := by
          change ((h n : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) (hi n) (hj n) =
            (Matrix.GeneralLinearGroup.toLin (h n : GL (Fin 2) ℝ) :
              (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) ej (hi n)
          rw [Matrix.GeneralLinearGroup.toLin_apply, Matrix.mulVecLin_apply]
          simp [ej, Matrix.mulVec_single]
        rw [hcomp]
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (T n ej) (hi n)
      have h1 : ‖ej‖ = 1 := by simp only [ej, Pi.norm_single, norm_one]
      have hop := (T n).le_opNorm ej
      rw [h1, mul_one] at hop
      exact (hbound n).trans_le (heval.trans hop)
    have hnorm_tend : Tendsto (fun k : ℕ ↦ ‖T (φ k)‖⁻¹ ^ 2) atTop (𝓝 0) := by
      have hinv : Tendsto (fun k : ℕ ↦ ‖T (φ k)‖⁻¹) atTop (𝓝 0) := by
        refine tendsto_inv_atTop_zero.comp ?_
        rw [tendsto_atTop_atTop]
        intro b
        obtain ⟨N, hN⟩ := exists_nat_gt b
        refine ⟨N, fun k hk ↦ ?_⟩
        have hlt : b < (N : ℝ) := hN
        have hle1 : (N : ℝ) ≤ (φ k + 1 : ℝ) := by
          have : N ≤ φ k := hk.trans (hφ_mono.id_le k)
          exact_mod_cast Nat.le_succ_of_le this
        exact (hlt.le.trans hle1).trans (hnorm_ge (φ k)).le
      simpa using hinv.pow 2
    have hdet_seq : ∀ k : ℕ,
        |LinearMap.det ((‖T (φ k)‖⁻¹ • T (φ k) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) :
          (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))| = ‖T (φ k)‖⁻¹ ^ 2 := fun k ↦ by
      have hlin : ((‖T (φ k)‖⁻¹ • T (φ k) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) :
          (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = ‖T (φ k)‖⁻¹ • (T (φ k) : (Fin 2 → ℝ) →ₗ[ℝ] _) := rfl
      rw [hlin, LinearMap.det_smul, Module.finrank_fin_fun, abs_mul, abs_pow,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      have hdet1 : |LinearMap.det (T (φ k) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))| = 1 := by
        have hmat : LinearMap.det (T (φ k) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) =
            ((h (φ k) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det := by
          change LinearMap.det (Matrix.GeneralLinearGroup.toLin (h (φ k) : GL (Fin 2) ℝ) :
            (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = _
          rw [Matrix.GeneralLinearGroup.coe_toLin, ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2))]
          congr 1
          ext i j
          simp
        rw [hmat]
        exact (h (φ k)).2
      rw [hdet1, mul_one]
    have hdet_lim : Tendsto (fun k ↦
        |LinearMap.det ((‖T (φ k)‖⁻¹ • T (φ k) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) :
          (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))|) atTop
        (𝓝 |LinearMap.det (E : (Fin 2 → ℝ) →ₗ[ℝ] _)|) :=
      (continuous_abs.comp continuous_det_fin_two_clm).continuousAt.tendsto.comp hlim
    have hdet_eq0 : |LinearMap.det (E : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))| = 0 :=
      tendsto_nhds_unique hdet_lim (hnorm_tend.congr fun k ↦ (hdet_seq k).symm)
    have hdet_prod : LinearMap.det (E : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) *
        LinearMap.det ((e⁻¹ : LinearMap.GeneralLinearGroup ℝ (Fin 2 → ℝ)) :
          (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = 1 := by
      rw [← LinearMap.det_comp]
      change LinearMap.det ((e * e⁻¹ : LinearMap.GeneralLinearGroup ℝ (Fin 2 → ℝ)) :
        (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = 1
      simp
    rw [abs_eq_zero.mp hdet_eq0, zero_mul] at hdet_prod
    norm_num at hdet_prod
  · obtain ⟨p₀, hp₀⟩ : ∃ p₀ : ℙ ℝ (Fin 2 → ℝ), μ {p₀} ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hns ⟨hall⟩
    have hc_pos : 0 < μ {p₀} := pos_iff_ne_zero.mpr hp₀
    have hc_ne_top : μ {p₀} ≠ ⊤ := measure_ne_top μ {p₀}
    let A₀ : Set (ℙ ℝ (Fin 2 → ℝ)) := {q | μ {p₀} ≤ μ {q}}
    have hA₀_fin : A₀.Finite := by
      by_contra hinf
      let N : ℕ := Nat.floor (1 / (μ {p₀}).toReal) + 1
      obtain ⟨T, hTA, hTcard⟩ := Set.Infinite.exists_subset_card_eq hinf N
      have hsum : (N : ℝ≥0∞) * μ {p₀} ≤ μ (T : Set (ℙ ℝ (Fin 2 → ℝ))) := by
        calc (N : ℝ≥0∞) * μ {p₀}
            = ∑ _ ∈ T, μ {p₀} := by rw [Finset.sum_const, hTcard, nsmul_eq_mul]
          _ ≤ ∑ q ∈ T, μ {q} := Finset.sum_le_sum fun q hq ↦ hTA hq
          _ = μ (T : Set (ℙ ℝ (Fin 2 → ℝ))) := by
              rw [← measure_biUnion_finset (fun a _ b _ hab ↦ disjoint_singleton.mpr hab)
                fun _ _ ↦ measurableSet_singleton _]
              congr 1
              ext x
              simp
      have hle1 : (N : ℝ≥0∞) * μ {p₀} ≤ 1 := hsum.trans prob_le_one
      have hle1_real : (N : ℝ) * (μ {p₀}).toReal ≤ 1 := by
        have := ENNReal.toReal_mono ENNReal.one_ne_top hle1
        simpa [ENNReal.toReal_mul] using this
      have hc_real_pos : 0 < (μ {p₀}).toReal := ENNReal.toReal_pos hc_pos.ne' hc_ne_top
      have hlt : 1 < (N : ℝ) * (μ {p₀}).toReal := by
        rw [← div_lt_iff₀ hc_real_pos]
        dsimp only [N]
        push_cast
        exact Nat.lt_floor_add_one (1 / (μ {p₀}).toReal)
      linarith
    let F₀ : Finset (ℙ ℝ (Fin 2 → ℝ)) := hA₀_fin.toFinset
    have hp₀_F₀ : p₀ ∈ F₀ := hA₀_fin.mem_toFinset.mpr (by simp [A₀])
    have hF₀_ne : F₀.Nonempty := ⟨p₀, hp₀_F₀⟩
    let cmax : ℝ≥0∞ := F₀.sup' hF₀_ne fun q ↦ μ {q}
    let F : Finset (ℙ ℝ (Fin 2 → ℝ)) := F₀.filter fun q ↦ μ {q} = cmax
    obtain ⟨q₀, hq₀_mem, hq₀_eq⟩ := Finset.exists_mem_eq_sup' hF₀_ne (fun q ↦ μ {q})
    have hF_ne : F.Nonempty := ⟨q₀, Finset.mem_filter.mpr ⟨hq₀_mem, hq₀_eq.symm⟩⟩
    have hc_le_max : μ {p₀} ≤ cmax := Finset.le_sup' (fun q ↦ μ {q}) hp₀_F₀
    have hF_iff : ∀ q : ℙ ℝ (Fin 2 → ℝ), q ∈ F ↔ μ {q} = cmax := fun q ↦ by
      simp only [F, Finset.mem_filter]
      rw [hA₀_fin.mem_toFinset]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hc_le_max.trans_eq h.symm, h⟩⟩
    have hF_inv : ∀ h ∈ H, ((h : GL (Fin 2) ℝ) • ·) '' (F : Set (ℙ ℝ (Fin 2 → ℝ))) = F := by
      intro h hh
      have hmeas_eq : ∀ q : ℙ ℝ (Fin 2 → ℝ), μ {(h : GL (Fin 2) ℝ) • q} = μ {q} := fun q ↦ by
        have hcont : Continuous (fun p : ℙ ℝ (Fin 2 → ℝ) ↦ (h : GL (Fin 2) ℝ) • p) :=
          continuous_const_smul (h : GL (Fin 2) ℝ)
        have hpre : ((h : GL (Fin 2) ℝ) • ·) ⁻¹' {(h : GL (Fin 2) ℝ) • q} = {q} := by
          ext p
          exact (MulAction.injective (h : GL (Fin 2) ℝ)).eq_iff
        conv_lhs => rw [← hμ h hh]
        rw [Measure.map_apply hcont.measurable (measurableSet_singleton _), hpre]
      ext q
      simp only [mem_image, Finset.mem_coe, hF_iff]
      constructor
      · rintro ⟨p, hp, rfl⟩
        rwa [hmeas_eq p]
      · intro hq
        refine ⟨((h⁻¹ : slPm2Subgroup) : GL (Fin 2) ℝ) • q, ?_, ?_⟩
        · have hinv_eq : ((h⁻¹ : slPm2Subgroup) : GL (Fin 2) ℝ) = (h : GL (Fin 2) ℝ)⁻¹ := rfl
          rw [hinv_eq]
          have h1 := hmeas_eq ((h : GL (Fin 2) ℝ)⁻¹ • q)
          rw [smul_inv_smul] at h1
          exact h1.symm.trans hq
        · change (h : GL (Fin 2) ℝ) • ((h : GL (Fin 2) ℝ)⁻¹ • q) = q
          exact smul_inv_smul _ _
    by_cases hcard : F.card ≤ 2
    · exact Or.inr ⟨F, hF_ne, hcard, hF_inv⟩
    · exact Or.inl (isCompact_of_preserves_finset_three H (by omega) hF_inv)

end FurstenbergLemma

end Dynamics
