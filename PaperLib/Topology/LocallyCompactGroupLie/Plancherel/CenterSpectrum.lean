module

public import PaperLib.Topology.LocallyCompactGroupLie.Plancherel.HilbertAlgebra
public import PaperLib.Topology.LocallyCompactGroupLie.Plancherel.TypeIDecomp

/-!
# Right-Side Involution Transfer, Corner Cyclic Vectors, and Plancherel Data

This module develops the bimodule corner geometry over the center $Z(\mathcal{L}(G))$ of the left
regular von Neumann algebra of a second-countable unimodular locally compact Hausdorff group $G$
equipped with a left Haar measure $\mu$ and a central Type I decomposition
`D : TypeIDecomp (leftRegularVNA μ)`.

## Main declarations

- `TopologicalGroup.Plancherel.rightProj`, `TopologicalGroup.Plancherel.rightIso`,
  `TopologicalGroup.Plancherel.cornerProj`, `TopologicalGroup.Plancherel.cornerSpace`,
  `TopologicalGroup.Plancherel.biIso`: $J$-transferred right regular projections and partial
  isometries, the $(0, 0)$-corner Hilbert space $H_{d,0,0}$, Parseval norm-square identities, and
  left/right matrix-coordinate action formulas.
- `TopologicalGroup.Plancherel.leftConvOp_leftRegularRep_ccToL2_eq`: exact bimodule intertwining
  identity $L_b \lambda(g) \iota(c) = R_c \rho(g^{-1}) \iota(b)$ in $L^2(G, \mu)$.
- `TopologicalGroup.Plancherel.exists_cyclic_cornerVector`: maximal abelianness of
  $Z(\mathcal{L}(G))$ on $H_{d,0,0}$ and existence of a cyclic vector $\zeta_d \in H_{d,0,0}$ with
  a countable central approximating sequence.
- `TopologicalGroup.Plancherel.PlancherelFrame`,
  `TopologicalGroup.Plancherel.exists_plancherelFrame`: countable dense group subgroup, approximate
  identity, countable $L^1 \cap L^2$-dense $C_c(G, \mathbb{C})$-family, and corner cyclic vectors.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped CompactlySupported ENNReal InnerProductSpace ComplexConjugate Pointwise

namespace TopologicalGroup

namespace Plancherel

universe u

section RightSideTransfer

private lemma mul_apply_eq_comp_l2 {G : Type u} [MeasurableSpace G] {μ : Measure G}
    (A B : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (x : Lp ℂ 2 μ) :
    (A * B) x = A (B x) := rfl

private lemma inner_star_apply_l2 {G : Type u} [MeasurableSpace G] {μ : Measure G}
    (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (x y : Lp ℂ 2 μ) :
    ⟪x, (star A) y⟫_ℂ = ⟪A x, y⟫_ℂ := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] [μ.IsInvInvariant]
  (D : TypeIDecomp (leftRegularVNA μ))

/-- Right-side abelian projections $q_{d,j} = J p_{d,j} J \in \mathcal{R}(G)$. -/
noncomputable def rightProj (d : Option ℕ) (j : DimIdx d) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  conjJ μ (D.p d j)

/-- Right-side partial isometries $v_{d,j} = J u_{d,j} J \in \mathcal{R}(G)$. -/
noncomputable def rightIso (d : Option ℕ) (j : DimIdx d) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  conjJ μ (D.u d j)

/-- The $(0, 0)$-corner projection $P_{d,0,0} = p_{d,0} q_{d,0}$ on the Type $\mathrm{I}_d$
summand. -/
noncomputable def cornerProj (d : Option ℕ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  D.p d (dimIdxZero d) * rightProj μ D d (dimIdxZero d)

/-- The closed $(0, 0)$-corner Hilbert subspace $H_{d,0,0} = \mathrm{ran}(P_{d,0,0})$. -/
noncomputable def cornerSpace (d : Option ℕ) : Submodule ℂ (Lp ℂ 2 μ) :=
  LinearMap.range (cornerProj μ D d).toLinearMap

/-- Two-sided partial isometry $W_{d,i,j} = u_{d,i} v_{d,j}$. -/
noncomputable def biIso (d : Option ℕ) (i j : DimIdx d) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  D.u d i * rightIso μ D d j

/-- Two-sided orthogonal projection $P_{d,i,j} = p_{d,i} q_{d,j}$. -/
noncomputable def biProj (d : Option ℕ) (i j : DimIdx d) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  D.p d i * rightProj μ D d j

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
lemma rightProj_mem_rightRegularVNA (d : Option ℕ) (j : DimIdx d) :
    rightProj μ D d j ∈ rightRegularVNA μ :=
  conjJ_mem_rightRegularVNA μ (D.p_mem d j)

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
lemma rightIso_mem_rightRegularVNA (d : Option ℕ) (j : DimIdx d) :
    rightIso μ D d j ∈ rightRegularVNA μ :=
  conjJ_mem_rightRegularVNA μ (D.u_mem d j)

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
lemma comm_rightProj_of_mem_left {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hT : T ∈ leftRegularVNA μ)
    (d : Option ℕ) (j : DimIdx d) :
    T * rightProj μ D d j = rightProj μ D d j * T := by
  have hcomm := leftRegularVNA_le_commutant_rightRegularVNA μ hT
  exact (VonNeumannAlgebra.mem_commutant_iff.mp hcomm _
    (rightProj_mem_rightRegularVNA μ D d j)).symm

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
lemma comm_rightIso_of_mem_left {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hT : T ∈ leftRegularVNA μ)
    (d : Option ℕ) (j : DimIdx d) :
    T * rightIso μ D d j = rightIso μ D d j * T := by
  have hcomm := leftRegularVNA_le_commutant_rightRegularVNA μ hT
  exact (VonNeumannAlgebra.mem_commutant_iff.mp hcomm _ (rightIso_mem_rightRegularVNA μ D d j)).symm

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
lemma comm_star_rightIso_of_mem_left {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hT : T ∈ leftRegularVNA μ)
    (d : Option ℕ) (j : DimIdx d) :
    T * star (rightIso μ D d j) = star (rightIso μ D d j) * T := by
  have hcomm := leftRegularVNA_le_commutant_rightRegularVNA μ hT
  exact (VonNeumannAlgebra.mem_commutant_iff.mp hcomm _
    (star_mem (rightIso_mem_rightRegularVNA μ D d j))).symm

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [μ.IsMulRightInvariant] in
lemma isStarProjection_rightProj (d : Option ℕ) (j : DimIdx d) :
    IsStarProjection (rightProj μ D d j) := by
  rw [isStarProjection_iff_clm]
  refine ⟨?_, ?_⟩
  · rw [rightProj, ← conjJ_mul, (D.p_proj d j).isIdempotentElem.eq]
  · rw [rightProj, ← conjJ_star, (D.p_proj d j).isSelfAdjoint.star_eq]

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [μ.IsMulRightInvariant] in
lemma rightProj_orth (d : Option ℕ) :
    Pairwise fun i j ↦ rightProj μ D d i * rightProj μ D d j = 0 := fun i j hij ↦ by
  simp only [rightProj]
  rw [← conjJ_mul, D.p_orth d hij]
  ext1 ξ; simp only [conjJ_apply, zero_apply, map_zero]

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [μ.IsMulRightInvariant] in
@[simp]
lemma rightIso_init (d : Option ℕ) (j : DimIdx d) :
    star (rightIso μ D d j) * rightIso μ D d j = rightProj μ D d (dimIdxZero d) := by
  rw [rightIso, rightProj, ← conjJ_star, ← conjJ_mul, D.u_init d j]

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [μ.IsMulRightInvariant] in
@[simp]
lemma rightIso_fin (d : Option ℕ) (j : DimIdx d) :
    rightIso μ D d j * star (rightIso μ D d j) = rightProj μ D d j := by
  rw [rightIso, rightProj, ← conjJ_star, ← conjJ_mul, D.u_fin d j]

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [μ.IsMulRightInvariant] in
@[simp]
lemma rightIso_zero (d : Option ℕ) :
    rightIso μ D d (dimIdxZero d) = rightProj μ D d (dimIdxZero d) := by
  rw [rightIso, rightProj, D.u_zero d]

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [μ.IsMulRightInvariant] in
lemma rightIso_mul_q0 (d : Option ℕ) (j : DimIdx d) :
    rightIso μ D d j * rightProj μ D d (dimIdxZero d) = rightIso μ D d j :=
  partialIsometry_mul_init (isStarProjection_rightProj μ D d (dimIdxZero d))
    (rightIso_init μ D d j)

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [μ.IsMulRightInvariant] in
lemma q0_mul_star_rightIso (d : Option ℕ) (j : DimIdx d) :
    rightProj μ D d (dimIdxZero d) * star (rightIso μ D d j) = star (rightIso μ D d j) := by
  have h := congrArg star (rightIso_mul_q0 μ D d j)
  rwa [star_mul, (isStarProjection_rightProj μ D d (dimIdxZero d)).isSelfAdjoint.star_eq] at h

lemma z_mul_rightIso (huni : MeasureTheory.IsUnimodularGroup G) (d : Option ℕ) (j : DimIdx d) :
    D.z d * rightIso μ D d j = rightIso μ D d j := by
  have hJz : conjJ μ (D.z d) = D.z d := by
    rw [conjJ_eq_star_of_mem_center μ huni (D.z_mem_center d), (D.z_proj d).isSelfAdjoint.star_eq]
  rw [← hJz, rightIso, ← conjJ_mul, D.z_mul_u d j]

lemma star_rightIso_mul_z (huni : MeasureTheory.IsUnimodularGroup G) (d : Option ℕ)
    (j : DimIdx d) :
    star (rightIso μ D d j) * D.z d = star (rightIso μ D d j) := by
  have h := congrArg star (z_mul_rightIso μ D huni d j)
  rwa [star_mul, (D.z_proj d).isSelfAdjoint.star_eq] at h

lemma rightProj_sup (huni : MeasureTheory.IsUnimodularGroup G) (d : Option ℕ) :
    projSup (rightProj μ D d) = D.z d := by
  have hJz : conjJ μ (D.z d) = D.z d := by
    rw [conjJ_eq_star_of_mem_center μ huni (D.z_mem_center d), (D.z_proj d).isSelfAdjoint.star_eq]
  ext1 ξ
  have h1 : HasSum (fun j : DimIdx d ↦ rightProj μ D d j ξ) (projSup (rightProj μ D d) ξ) :=
    (hasSum_projSup_of_orth (isStarProjection_rightProj μ D d) (rightProj_orth μ D d) ξ).1
  have h2 : HasSum (fun j : DimIdx d ↦ D.p d j (invConj μ ξ)) (D.z d (invConj μ ξ)) := by
    simpa only [D.p_sup d] using
      (hasSum_projSup_of_orth (fun j ↦ D.p_proj d j) (D.p_orth d) (invConj μ ξ)).1
  have h3 : HasSum (fun j : DimIdx d ↦ rightProj μ D d j ξ) (conjJ μ (D.z d) ξ) := by
    simpa only [Function.comp_def, rightProj, conjJ_apply] using
      h2.map (invConj μ) (invConj μ).continuous
  rw [hJz] at h3
  exact h1.unique h3

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
lemma isStarProjection_cornerProj (d : Option ℕ) : IsStarProjection (cornerProj μ D d) :=
  isStarProjection_mul_comm (D.p_proj d (dimIdxZero d))
    (isStarProjection_rightProj μ D d (dimIdxZero d))
    (comm_rightProj_of_mem_left μ D (D.p_mem d (dimIdxZero d)) d (dimIdxZero d))

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
lemma isStarProjection_biProj (d : Option ℕ) (i j : DimIdx d) :
    IsStarProjection (biProj μ D d i j) :=
  isStarProjection_mul_comm (D.p_proj d i) (isStarProjection_rightProj μ D d j)
    (comm_rightProj_of_mem_left μ D (D.p_mem d i) d j)

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
lemma biProj_orth (d : Option ℕ) :
    Pairwise fun p₁ p₂ : DimIdx d × DimIdx d ↦
      biProj μ D d p₁.1 p₁.2 * biProj μ D d p₂.1 p₂.2 = 0 := fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hne ↦ by
  have hcomm := comm_rightProj_of_mem_left μ D (D.p_mem d i₂) d j₁
  calc biProj μ D d i₁ j₁ * biProj μ D d i₂ j₂
      = D.p d i₁ * (rightProj μ D d j₁ * D.p d i₂) * rightProj μ D d j₂ := by
        simp only [biProj, mul_assoc]
    _ = (D.p d i₁ * D.p d i₂) * (rightProj μ D d j₁ * rightProj μ D d j₂) := by
        rw [← hcomm]; simp only [mul_assoc]
    _ = 0 := by
        by_cases hi : i₁ = i₂
        · have hj : j₁ ≠ j₂ := fun h ↦ hne (Prod.ext hi h)
          rw [rightProj_orth μ D d hj, mul_zero]
        · rw [D.p_orth d hi, zero_mul]

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
@[simp]
lemma biIso_init (d : Option ℕ) (i j : DimIdx d) :
    star (biIso μ D d i j) * biIso μ D d i j = cornerProj μ D d := by
  have hcomm := comm_rightIso_of_mem_left μ D (star_mem (D.u_mem d i)) d j
  calc star (biIso μ D d i j) * biIso μ D d i j
      = star (rightIso μ D d j) * (star (D.u d i) * D.u d i) * rightIso μ D d j := by
        simp only [biIso, star_mul, mul_assoc]
    _ = star (rightIso μ D d j) * (D.p d (dimIdxZero d) * rightIso μ D d j) := by
        rw [D.u_init d i]; simp only [mul_assoc]
    _ = (star (rightIso μ D d j) * rightIso μ D d j) * D.p d (dimIdxZero d) := by
        rw [comm_rightIso_of_mem_left μ D (D.p_mem d (dimIdxZero d)) d j]
        rw [← mul_assoc]
    _ = rightProj μ D d (dimIdxZero d) * D.p d (dimIdxZero d) := by rw [rightIso_init]
    _ = cornerProj μ D d :=
        (comm_rightProj_of_mem_left μ D (D.p_mem d (dimIdxZero d)) d (dimIdxZero d)).symm

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
@[simp]
lemma biIso_fin (d : Option ℕ) (i j : DimIdx d) :
    biIso μ D d i j * star (biIso μ D d i j) = biProj μ D d i j := by
  calc biIso μ D d i j * star (biIso μ D d i j)
      = D.u d i * (rightIso μ D d j * star (rightIso μ D d j)) * star (D.u d i) := by
        simp only [biIso, star_mul, mul_assoc]
    _ = D.u d i * (rightProj μ D d j * star (D.u d i)) := by
        rw [rightIso_fin]; simp only [mul_assoc]
    _ = (D.u d i * star (D.u d i)) * rightProj μ D d j := by
        rw [← comm_rightProj_of_mem_left μ D (star_mem (D.u_mem d i)) d j, ← mul_assoc]
    _ = biProj μ D d i j := by rw [D.u_fin d i]; rfl

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
lemma biIso_mul_cornerProj (d : Option ℕ) (i j : DimIdx d) :
    biIso μ D d i j * cornerProj μ D d = biIso μ D d i j :=
  partialIsometry_mul_init (isStarProjection_cornerProj μ D d) (biIso_init μ D d i j)

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
lemma cornerProj_mul_star_biIso (d : Option ℕ) (i j : DimIdx d) :
    cornerProj μ D d * star (biIso μ D d i j) = star (biIso μ D d i j) := by
  have h := congrArg star (biIso_mul_cornerProj μ D d i j)
  rwa [star_mul, (isStarProjection_cornerProj μ D d).isSelfAdjoint.star_eq] at h

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
lemma star_biIso_apply_mem_cornerSpace (d : Option ℕ) (i j : DimIdx d) (ξ : Lp ℂ 2 μ) :
    star (biIso μ D d i j) ξ ∈ cornerSpace μ D d :=
  ⟨star (biIso μ D d i j) ξ, congrArg (fun T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ T ξ)
    (cornerProj_mul_star_biIso μ D d i j)⟩

lemma biProj_sup (huni : MeasureTheory.IsUnimodularGroup G) (d : Option ℕ) :
    projSup (fun p : DimIdx d × DimIdx d ↦ biProj μ D d p.1 p.2) = D.z d := by
  have hp_sup : projSup (fun p : DimIdx d × DimIdx d ↦ biProj μ D d p.1 p.2) * D.z d =
      projSup (fun p : DimIdx d × DimIdx d ↦ biProj μ D d p.1 p.2) := by
    refine projSup_le (fun p ↦ isStarProjection_biProj μ D d p.1 p.2) (D.z_proj d) fun ⟨i, j⟩ ↦ ?_
    have hz_q : rightProj μ D d j * D.z d = rightProj μ D d j := by
      rw [← rightProj_sup μ D huni d]
      exact projLe_projSup (isStarProjection_rightProj μ D d) j
    rw [biProj, mul_assoc, hz_q]
  have hz_le : D.z d * projSup (fun p : DimIdx d × DimIdx d ↦ biProj μ D d p.1 p.2) = D.z d := by
    rw [← D.p_sup d]
    refine projSup_le (fun i ↦ D.p_proj d i) (isStarProjection_projSup _) fun i ↦ ?_
    have hleft : projSup (fun p : DimIdx d × DimIdx d ↦ biProj μ D d p.1 p.2) * D.p d i =
        D.p d i := by
      ext1 ξ
      have hq : HasSum (fun j : DimIdx d ↦ rightProj μ D d j (D.p d i ξ)) (D.z d (D.p d i ξ)) := by
        simpa only [rightProj_sup μ D huni d] using
          (hasSum_projSup_of_orth (isStarProjection_rightProj μ D d) (rightProj_orth μ D d)
            (D.p d i ξ)).1
      have hfix : D.z d (D.p d i ξ) = D.p d i ξ := by
        have h0 : D.p d i * D.z d = D.p d i := D.p_le_z d i
        exact congrArg (fun T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ T ξ)
          (proj_mul_eq_right (D.p_proj d i) (D.z_proj d) h0)
      rw [hfix] at hq
      have hmap := hq.map (projSup (fun p : DimIdx d × DimIdx d ↦ biProj μ D d p.1 p.2))
        (projSup _).continuous
      have hterm : ∀ j : DimIdx d,
          projSup (fun p : DimIdx d × DimIdx d ↦ biProj μ D d p.1 p.2)
            (rightProj μ D d j (D.p d i ξ)) = rightProj μ D d j (D.p d i ξ) := fun j ↦ by
        have hcomm := comm_rightProj_of_mem_left μ D (D.p_mem d i) d j
        have hle : biProj μ D d i j *
            projSup (fun p : DimIdx d × DimIdx d ↦ biProj μ D d p.1 p.2) = biProj μ D d i j :=
          projLe_projSup (p := fun p : DimIdx d × DimIdx d ↦ biProj μ D d p.1 p.2)
            (fun p ↦ isStarProjection_biProj μ D d p.1 p.2) (i, j)
        have hle' := proj_mul_eq_right (isStarProjection_biProj μ D d i j)
          (isStarProjection_projSup _) hle
        have happ := congrArg (fun T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ T ξ) hle'
        simpa only [biProj, hcomm, mul_apply_eq_comp_l2] using happ
      simp only [Function.comp_def] at hmap
      simp_rw [hterm] at hmap
      exact hmap.unique hq
    exact (proj_mul_iff_right (D.p_proj d i) (isStarProjection_projSup _)).mpr hleft
  exact hp_sup.symm.trans (proj_mul_eq_right (D.z_proj d) (isStarProjection_projSup _) hz_le)

lemma hasSum_norm_sq_star_biIso (huni : MeasureTheory.IsUnimodularGroup G) (d : Option ℕ)
    (ξ : Lp ℂ 2 μ) :
    HasSum (fun p : DimIdx d × DimIdx d ↦ ‖star (biIso μ D d p.1 p.2) ξ‖ ^ 2)
      (‖D.z d ξ‖ ^ 2) := by
  have h := (hasSum_projSup_of_orth
    (fun p : DimIdx d × DimIdx d ↦ isStarProjection_biProj μ D d p.1 p.2)
    (biProj_orth μ D d) ξ).2
  rw [biProj_sup μ D huni d] at h
  have hterm : ∀ p : DimIdx d × DimIdx d,
      ‖biProj μ D d p.1 p.2 ξ‖ ^ 2 = ‖star (biIso μ D d p.1 p.2) ξ‖ ^ 2 := fun ⟨i, j⟩ ↦ by
    have hnorm := norm_partialIsometry_apply (by rw [star_star]; exact biIso_fin μ D d i j)
      (isStarProjection_biProj μ D d i j) ξ
    rw [hnorm]
  simpa only [hterm] using h

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [μ.IsMulRightInvariant] [μ.IsInvInvariant] in
lemma hasSum_norm_sq_z (ξ : Lp ℂ 2 μ) :
    HasSum (fun d : Option ℕ ↦ ‖D.z d ξ‖ ^ 2) (‖ξ‖ ^ 2) := by
  have h := (hasSum_projSup_of_orth D.z_proj D.z_orth ξ).2
  rw [D.z_sup] at h
  simpa using h

/-- Left action of $T \in \mathcal{L}(G)$ on the $(i, j)$ corner coordinates via matrix
coordinates of $T$. -/
lemma hasSum_star_biIso_left_mul (huni : MeasureTheory.IsUnimodularGroup G) (d : Option ℕ)
    (i j : DimIdx d) {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hT : T ∈ leftRegularVNA μ)
    (ξ : Lp ℂ 2 μ) :
    HasSum (fun k : DimIdx d ↦ D.matrixCoord d i k T (star (biIso μ D d k j) ξ))
      (star (biIso μ D d i j) (T ξ)) := by
  let η : Lp ℂ 2 μ := star (rightIso μ D d j) ξ
  have hη_z : D.z d η = η := by
    have h0 : D.z d * star (rightIso μ D d j) = star (rightIso μ D d j) := by
      have hcomm := VonNeumannAlgebra.mem_commutant_iff.mp
        (leftRegularVNA_le_commutant_rightRegularVNA μ
          ((leftRegularVNA μ).center_le (D.z_mem_center d)))
        _ (star_mem (rightIso_mem_rightRegularVNA μ D d j))
      rw [← hcomm, star_rightIso_mul_z μ D huni d j]
    exact congrArg (fun S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ S ξ) h0
  have hsum_η : HasSum (fun k : DimIdx d ↦ D.p d k η) η := by
    have h := (hasSum_projSup_of_orth (fun k ↦ D.p_proj d k) (D.p_orth d) η).1
    rwa [D.p_sup d, hη_z] at h
  have hmap := hsum_η.map (star (D.u d i) * T) (star (D.u d i) * T).continuous
  have htarget : (star (D.u d i) * T) η = star (biIso μ D d i j) (T ξ) := by
    have hcomm := comm_star_rightIso_of_mem_left μ D hT d j
    have hcomm_u := comm_star_rightIso_of_mem_left μ D (star_mem (D.u_mem d i)) d j
    have h0 : (star (D.u d i) * T) * star (rightIso μ D d j) = star (biIso μ D d i j) * T := by
      calc (star (D.u d i) * T) * star (rightIso μ D d j)
          = star (D.u d i) * (star (rightIso μ D d j) * T) := by rw [mul_assoc, hcomm]
        _ = (star (rightIso μ D d j) * star (D.u d i)) * T := by rw [← mul_assoc, hcomm_u]
        _ = star (biIso μ D d i j) * T := by rw [biIso, star_mul]
    exact congrArg (fun S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ S ξ) h0
  have hterm : ∀ k : DimIdx d,
      (star (D.u d i) * T) (D.p d k η) = D.matrixCoord d i k T (star (biIso μ D d k j) ξ) := by
    intro k
    have hcomm_u := comm_star_rightIso_of_mem_left μ D (star_mem (D.u_mem d k)) d j
    have h0 : (star (D.u d i) * T) * D.p d k * star (rightIso μ D d j) =
        D.matrixCoord d i k T * star (biIso μ D d k j) := by
      calc (star (D.u d i) * T) * D.p d k * star (rightIso μ D d j)
          = (star (D.u d i) * T * D.u d k) * (star (D.u d k) * star (rightIso μ D d j)) := by
            rw [← D.u_fin d k]; simp only [mul_assoc]
        _ = (D.matrixCoord d i k T * D.p d (dimIdxZero d)) *
              (star (D.u d k) * star (rightIso μ D d j)) := by
            rw [D.matrixCoord_mul_p0 d i k T]
        _ = D.matrixCoord d i k T * (star (D.u d k) * star (rightIso μ D d j)) := by
            rw [mul_assoc, ← mul_assoc (D.p d (dimIdxZero d)), D.p0_mul_star_u d k]
        _ = D.matrixCoord d i k T * star (biIso μ D d k j) := by
            rw [hcomm_u, biIso, star_mul]
    exact congrArg (fun S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ S ξ) h0
  simp only [Function.comp_def] at hmap
  simpa only [hterm, htarget] using hmap

/-- Right action of $J A J \in \mathcal{R}(G)$ ($A \in \mathcal{L}(G)$) on the $(i, j)$ corner
coordinates via matrix coordinates of $A^*$. -/
lemma hasSum_star_biIso_right_mul (huni : MeasureTheory.IsUnimodularGroup G) (d : Option ℕ)
    (i j : DimIdx d) {A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hA : A ∈ leftRegularVNA μ)
    (ξ : Lp ℂ 2 μ) :
    HasSum (fun k : DimIdx d ↦ D.matrixCoord d k j (star A) (star (biIso μ D d i k) ξ))
      (star (biIso μ D d i j) (conjJ μ A ξ)) := by
  let S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := conjJ μ A
  have hS : S ∈ rightRegularVNA μ := conjJ_mem_rightRegularVNA μ hA
  let η : Lp ℂ 2 μ := star (D.u d i) ξ
  have hη_z : D.z d η = η := by
    have h0 : D.z d * star (D.u d i) = star (D.u d i) := by
      rw [(leftRegularVNA μ).mul_comm_of_mem_center (D.z_mem_center d) (star_mem (D.u_mem d i))]
      have h := congrArg star (D.z_mul_u d i)
      rwa [star_mul, (D.z_proj d).isSelfAdjoint.star_eq] at h
    exact congrArg (fun T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ T ξ) h0
  have hsum_η : HasSum (fun k : DimIdx d ↦ rightProj μ D d k η) η := by
    have h := (hasSum_projSup_of_orth (isStarProjection_rightProj μ D d)
      (rightProj_orth μ D d) η).1
    rwa [rightProj_sup μ D huni d, hη_z] at h
  have hmap := hsum_η.map (star (rightIso μ D d j) * S) (star (rightIso μ D d j) * S).continuous
  have htarget : (star (rightIso μ D d j) * S) η = star (biIso μ D d i j) (S ξ) := by
    have hcommS : star (D.u d i) * S = S * star (D.u d i) := by
      have hc := leftRegularVNA_le_commutant_rightRegularVNA μ (star_mem (D.u_mem d i))
      exact (VonNeumannAlgebra.mem_commutant_iff.mp hc _ hS).symm
    have h0 : (star (rightIso μ D d j) * S) * star (D.u d i) = star (biIso μ D d i j) * S := by
      rw [mul_assoc, ← hcommS, ← mul_assoc, biIso, star_mul]
    exact congrArg (fun T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ T ξ) h0
  have hterm : ∀ k : DimIdx d,
      (star (rightIso μ D d j) * S) (rightProj μ D d k η) =
        D.matrixCoord d k j (star A) (star (biIso μ D d i k) ξ) := by
    intro k
    have hcoord_conj :
        star (rightIso μ D d j) * S * rightIso μ D d k =
          D.matrixCoord d k j (star A) * rightProj μ D d (dimIdxZero d) := by
      calc star (rightIso μ D d j) * S * rightIso μ D d k
          = conjJ μ (star (D.u d j) * A * D.u d k) := by
            simp only [S, rightIso, ← conjJ_star, ← conjJ_mul]
        _ = conjJ μ (D.matrixCoord d j k A * D.p d (dimIdxZero d)) := by
            rw [D.matrixCoord_mul_p0 d j k A]
        _ = conjJ μ (D.matrixCoord d j k A) * rightProj μ D d (dimIdxZero d) := by
            rw [conjJ_mul]; rfl
        _ = star (D.matrixCoord d j k A) * rightProj μ D d (dimIdxZero d) := by
            rw [conjJ_eq_star_of_mem_center μ huni (D.matrixCoord_mem_center d j k hA)]
        _ = D.matrixCoord d k j (star A) * rightProj μ D d (dimIdxZero d) := by
            rw [D.matrixCoord_star d k j A]
    have h0 : (star (rightIso μ D d j) * S) * rightProj μ D d k * star (D.u d i) =
        D.matrixCoord d k j (star A) * star (biIso μ D d i k) := by
      calc (star (rightIso μ D d j) * S) * rightProj μ D d k * star (D.u d i)
          = (star (rightIso μ D d j) * S * rightIso μ D d k) *
              (star (rightIso μ D d k) * star (D.u d i)) := by
            rw [← rightIso_fin μ D d k]; simp only [mul_assoc]
        _ = (D.matrixCoord d k j (star A) * rightProj μ D d (dimIdxZero d)) *
              (star (rightIso μ D d k) * star (D.u d i)) := by
            rw [hcoord_conj]
        _ = D.matrixCoord d k j (star A) * (star (rightIso μ D d k) * star (D.u d i)) := by
            rw [mul_assoc, ← mul_assoc (rightProj μ D d (dimIdxZero d)),
              q0_mul_star_rightIso μ D d k]
        _ = D.matrixCoord d k j (star A) * star (biIso μ D d i k) := by
            rw [biIso, star_mul]
    exact congrArg (fun T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ T ξ) h0
  simp only [Function.comp_def] at hmap
  simpa only [hterm, htarget] using hmap

/-- **Exact bimodule intertwining identity in $L^2(G, \mu)$**: for all $b, c \in C_c(G, \mathbb{C})$
and $g \in G$, $L_b(\lambda(g)\iota(c)) = R_c(\rho(g^{-1})\iota(b))$. -/
theorem leftConvOp_leftRegularRep_ccToL2_eq (huni : MeasureTheory.IsUnimodularGroup G)
    (b c : C_c(G, ℂ)) (g : G) :
    leftConvOp μ b (leftRegularRep μ g (ccToL2 μ c)) =
      rightConvOp μ c (rightRegularRep μ g⁻¹ (ccToL2 μ b)) := by
  let cL : C_c(G, ℂ) :=
    ⟨⟨fun x ↦ c (g⁻¹ * x), c.continuous.comp (continuous_const.mul continuous_id)⟩,
      c.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft g⁻¹)⟩
  let bR : C_c(G, ℂ) :=
    ⟨⟨fun x ↦ b (x * g⁻¹), b.continuous.comp (continuous_id.mul continuous_const)⟩,
      b.hasCompactSupport.comp_homeomorph (Homeomorph.mulRight g⁻¹)⟩
  have hcL : leftRegularRep μ g (ccToL2 μ c) = ccToL2 μ cL := by
    refine Lp.ext ?_
    have h1 : (leftRegularRep μ g (ccToL2 μ c) : G → ℂ) =ᵐ[μ] fun x ↦ (ccToL2 μ c) (g⁻¹ * x) :=
      μ.coeFn_leftRegular 2 g (ccToL2 μ c)
    have h2 := (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae_eq_comp
      (coeFn_ccToL2 μ c)
    have h3 := coeFn_ccToL2 μ cL
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    simp only [Function.comp_apply] at hx2
    rw [hx1, hx2, hx3]; rfl
  have hbR : rightRegularRep μ g⁻¹ (ccToL2 μ b) = ccToL2 μ bR := by
    refine Lp.ext ?_
    have h1 := coeFn_rightRegularRep μ g⁻¹ (ccToL2 μ b)
    have h2 := (measurePreserving_mul_right μ g⁻¹).quasiMeasurePreserving.ae_eq_comp
      (coeFn_ccToL2 μ b)
    have h3 := coeFn_ccToL2 μ bR
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    simp only [Function.comp_apply] at hx2
    rw [hx1, hx2, hx3]; rfl
  rw [hcL, hbR, leftConvOp_ccToL2, rightConvOp_ccToL2 μ huni]
  congr 1
  ext x
  rw [MeasureTheory.haarConv_apply, MeasureTheory.haarConv_apply]
  change ∫ y, b y * c (g⁻¹ * (y⁻¹ * x)) ∂μ = ∫ z, b (z * g⁻¹) * c (z⁻¹ * x) ∂μ
  have hmp := measurePreserving_mul_right μ g⁻¹
  have hcomp := hmp.integral_comp (Homeomorph.mulRight g⁻¹).measurableEmbedding
    (fun y ↦ b y * c (g⁻¹ * (y⁻¹ * x)))
  rw [← hcomp]
  congr 1
  ext z
  simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]

end RightSideTransfer

section CyclicCornerVector

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] [μ.IsInvInvariant]
  (D : TypeIDecomp (leftRegularVNA μ))

/-- If a central operator $c \in Z(\mathcal{L}(G))$ kills the corner projection $P_{d,0,0}$, then
it kills the entire central summand $z_d$. -/
lemma central_mul_z_eq_zero_of_mul_cornerProj_eq_zero
    (huni : MeasureTheory.IsUnimodularGroup G) (d : Option ℕ)
    {c : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hc : c ∈ (leftRegularVNA μ).center)
    (h0 : c * cornerProj μ D d = 0) :
    c * D.z d = 0 := by
  have hbi : ∀ p : DimIdx d × DimIdx d, c * biProj μ D d p.1 p.2 = 0 := fun ⟨i, j⟩ ↦ by
    have hcM := (leftRegularVNA μ).center_le hc
    have hcomm_u := (leftRegularVNA μ).mul_comm_of_mem_center hc (D.u_mem d i)
    have hcomm_v := comm_rightIso_of_mem_left μ D hcM d j
    calc c * biProj μ D d i j
        = c * (biIso μ D d i j * star (biIso μ D d i j)) := by rw [biIso_fin]
      _ = (biIso μ D d i j * c) * star (biIso μ D d i j) := by
          rw [biIso, ← mul_assoc, ← mul_assoc c, hcomm_u, mul_assoc (D.u d i), hcomm_v,
            ← mul_assoc]
      _ = biIso μ D d i j * (c * (cornerProj μ D d * star (biIso μ D d i j))) := by
          rw [cornerProj_mul_star_biIso, mul_assoc]
      _ = biIso μ D d i j * ((c * cornerProj μ D d) * star (biIso μ D d i j)) := by
          rw [mul_assoc c]
      _ = 0 := by rw [h0, zero_mul, mul_zero]
  ext1 ξ
  have hsum : HasSum (fun p : DimIdx d × DimIdx d ↦ biProj μ D d p.1 p.2 ξ) (D.z d ξ) := by
    simpa only [biProj_sup μ D huni d] using
      (hasSum_projSup_of_orth (fun p : DimIdx d × DimIdx d ↦ isStarProjection_biProj μ D d p.1 p.2)
        (biProj_orth μ D d) ξ).1
  have hmap := hsum.map c c.continuous
  have hzero : ∀ p : DimIdx d × DimIdx d, c (biProj μ D d p.1 p.2 ξ) = 0 := fun p ↦ by
    simpa only [mul_apply_eq_comp_l2, zero_apply] using
      congrArg (fun T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ T ξ) (hbi p)
  simp only [Function.comp_def, hzero] at hmap
  exact (hmap.unique hasSum_zero)

/-- Every star projection $Q \le P_{d,0,0}$ commuting with $Z(\mathcal{L}(G))$ is the restriction
$E P_{d,0,0}$ of a central projection $E \in Z(\mathcal{L}(G))$ with $E \le z_d$. -/
lemma exists_central_proj_mul_cornerProj_eq (huni : MeasureTheory.IsUnimodularGroup G)
    (d : Option ℕ) {Q : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hQ_proj : IsStarProjection Q)
    (hQ_le : Q * cornerProj μ D d = Q)
    (hQ_comm : ∀ c ∈ (leftRegularVNA μ).center, c * Q = Q * c) :
    ∃ E : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ,
      E ∈ (leftRegularVNA μ).center ∧ IsStarProjection E ∧ E * D.z d = E ∧
        E * cornerProj μ D d = Q := by
  let Eij : DimIdx d × DimIdx d → (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :=
    fun p ↦ biIso μ D d p.1 p.2 * Q * star (biIso μ D d p.1 p.2)
  have hQ_left : cornerProj μ D d * Q = Q :=
    proj_mul_eq_right hQ_proj (isStarProjection_cornerProj μ D d) hQ_le
  have hEij_proj : ∀ p, IsStarProjection (Eij p) := fun ⟨i, j⟩ ↦ by
    rw [isStarProjection_iff_clm]
    refine ⟨?_, ?_⟩
    · calc (biIso μ D d i j * Q * star (biIso μ D d i j)) *
            (biIso μ D d i j * Q * star (biIso μ D d i j))
          = biIso μ D d i j * Q * ((star (biIso μ D d i j) * biIso μ D d i j) * Q) *
              star (biIso μ D d i j) := by simp only [mul_assoc]
        _ = biIso μ D d i j * (Q * Q) * star (biIso μ D d i j) := by
            rw [biIso_init, hQ_left]; simp only [mul_assoc]
        _ = biIso μ D d i j * Q * star (biIso μ D d i j) := by rw [hQ_proj.isIdempotentElem.eq]
    · simp only [Eij, star_mul, star_star, hQ_proj.isSelfAdjoint.star_eq, mul_assoc]
  have hEij_le_bi : ∀ p, Eij p * biProj μ D d p.1 p.2 = Eij p := fun ⟨i, j⟩ ↦ by
    calc Eij (i, j) * biProj μ D d i j
        = (biIso μ D d i j * Q * star (biIso μ D d i j)) *
            (biIso μ D d i j * star (biIso μ D d i j)) := by rw [biIso_fin]
      _ = biIso μ D d i j * Q * (star (biIso μ D d i j) * biIso μ D d i j) *
            star (biIso μ D d i j) := by simp only [mul_assoc]
      _ = biIso μ D d i j * (Q * cornerProj μ D d) * star (biIso μ D d i j) := by
          rw [biIso_init]; simp only [mul_assoc]
      _ = Eij (i, j) := by rw [hQ_le]
  have hEij_orth : Pairwise fun p₁ p₂ ↦ Eij p₁ * Eij p₂ = 0 := fun p₁ p₂ hne ↦ by
    have h2 : biProj μ D d p₂.1 p₂.2 * Eij p₂ = Eij p₂ :=
      proj_mul_eq_right (hEij_proj p₂) (isStarProjection_biProj μ D d p₂.1 p₂.2) (hEij_le_bi p₂)
    calc Eij p₁ * Eij p₂
        = (Eij p₁ * biProj μ D d p₁.1 p₁.2) * (biProj μ D d p₂.1 p₂.2 * Eij p₂) := by
          rw [hEij_le_bi p₁, h2]
      _ = Eij p₁ * (biProj μ D d p₁.1 p₁.2 * biProj μ D d p₂.1 p₂.2) * Eij p₂ := by
          simp only [mul_assoc]
      _ = 0 := by rw [biProj_orth μ D d hne, mul_zero, zero_mul]
  let E : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := projSup Eij
  have hE_proj : IsStarProjection E := isStarProjection_projSup Eij
  have hE_le_z : E * D.z d = E := by
    rw [← biProj_sup μ D huni d]
    refine projSup_le hEij_proj (isStarProjection_projSup _) fun p ↦ ?_
    rw [← hEij_le_bi p, mul_assoc,
      projLe_projSup (p := fun q : DimIdx d × DimIdx d ↦ biProj μ D d q.1 q.2)
        (fun q ↦ isStarProjection_biProj μ D d q.1 q.2) p]
  have hE_mul_bi : ∀ p, E * biProj μ D d p.1 p.2 = Eij p := fun p ↦ by
    ext1 ξ
    have h1 := (hasSum_projSup_of_orth hEij_proj hEij_orth (biProj μ D d p.1 p.2 ξ)).1
    have h2 : HasSum (fun q ↦ Eij q (biProj μ D d p.1 p.2 ξ)) (Eij p ξ) := by
      have hself : Eij p (biProj μ D d p.1 p.2 ξ) = Eij p ξ :=
        congrArg (fun T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ T ξ) (hEij_le_bi p)
      rw [← hself]
      refine hasSum_single p fun q hqp ↦ ?_
      have h0 : Eij q * biProj μ D d p.1 p.2 = 0 := by
        calc Eij q * biProj μ D d p.1 p.2
            = (Eij q * biProj μ D d q.1 q.2) * biProj μ D d p.1 p.2 := by rw [hEij_le_bi q]
          _ = Eij q * (biProj μ D d q.1 q.2 * biProj μ D d p.1 p.2) := by rw [mul_assoc]
          _ = 0 := by rw [biProj_orth μ D d hqp, mul_zero]
      exact congrArg (fun T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ T ξ) h0
    exact h1.unique h2
  have hbi_mul_E : ∀ p, biProj μ D d p.1 p.2 * E = Eij p := fun p ↦ by
    have h := congrArg star (hE_mul_bi p)
    rwa [star_mul, hE_proj.isSelfAdjoint.star_eq,
      (isStarProjection_biProj μ D d p.1 p.2).isSelfAdjoint.star_eq,
      (hEij_proj p).isSelfAdjoint.star_eq] at h
  have hE_corner : E * cornerProj μ D d = Q := by
    have h := hE_mul_bi (dimIdxZero d, dimIdxZero d)
    have hbi0 : biIso μ D d (dimIdxZero d) (dimIdxZero d) = cornerProj μ D d := by
      rw [biIso, D.u_zero d, rightIso_zero]; rfl
    change E * cornerProj μ D d = Eij (dimIdxZero d, dimIdxZero d) at h
    rw [h]
    simp only [Eij, hbi0, (isStarProjection_cornerProj μ D d).isSelfAdjoint.star_eq, hQ_left, hQ_le]
  have hcomm_of_block : ∀ T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ,
      (∀ p₁ p₂ : DimIdx d × DimIdx d,
        biProj μ D d p₁.1 p₁.2 * (E * T) * biProj μ D d p₂.1 p₂.2 =
          biProj μ D d p₁.1 p₁.2 * (T * E) * biProj μ D d p₂.1 p₂.2) →
      D.z d * T = T * D.z d → E * T = T * E := by
    intro T hblk hTz
    have hcol : ∀ p₂ : DimIdx d × DimIdx d,
        (E * T) * biProj μ D d p₂.1 p₂.2 = (T * E) * biProj μ D d p₂.1 p₂.2 := by
      intro p₂; ext1 ξ
      have hL : HasSum (fun p₁ : DimIdx d × DimIdx d ↦
            biProj μ D d p₁.1 p₁.2 (((E * T) * biProj μ D d p₂.1 p₂.2) ξ))
          (D.z d (((E * T) * biProj μ D d p₂.1 p₂.2) ξ)) := by
        simpa only [biProj_sup μ D huni d] using
          (hasSum_projSup_of_orth
            (fun p : DimIdx d × DimIdx d ↦ isStarProjection_biProj μ D d p.1 p.2)
            (biProj_orth μ D d) _).1
      have hR : HasSum (fun p₁ : DimIdx d × DimIdx d ↦
            biProj μ D d p₁.1 p₁.2 (((T * E) * biProj μ D d p₂.1 p₂.2) ξ))
          (D.z d (((T * E) * biProj μ D d p₂.1 p₂.2) ξ)) := by
        simpa only [biProj_sup μ D huni d] using
          (hasSum_projSup_of_orth
            (fun p : DimIdx d × DimIdx d ↦ isStarProjection_biProj μ D d p.1 p.2)
            (biProj_orth μ D d) _).1
      have hterm : ∀ p₁ : DimIdx d × DimIdx d,
          biProj μ D d p₁.1 p₁.2 (((E * T) * biProj μ D d p₂.1 p₂.2) ξ) =
            biProj μ D d p₁.1 p₁.2 (((T * E) * biProj μ D d p₂.1 p₂.2) ξ) := fun p₁ ↦
        congrArg (fun S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ S ξ)
          (by simpa only [mul_assoc] using hblk p₁ p₂)
      simp_rw [hterm] at hL
      have heq := hL.unique hR
      have hfixL : D.z d * (E * T) = E * T := by
        rw [← mul_assoc, proj_mul_eq_right hE_proj (D.z_proj d) hE_le_z]
      have hfixR : D.z d * (T * E) = T * E := by
        rw [← mul_assoc, hTz, mul_assoc, proj_mul_eq_right hE_proj (D.z_proj d) hE_le_z]
      have hL_eq : D.z d (((E * T) * biProj μ D d p₂.1 p₂.2) ξ) =
          ((E * T) * biProj μ D d p₂.1 p₂.2) ξ :=
        congrArg (fun S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ S (biProj μ D d p₂.1 p₂.2 ξ)) hfixL
      have hR_eq : D.z d (((T * E) * biProj μ D d p₂.1 p₂.2) ξ) =
          ((T * E) * biProj μ D d p₂.1 p₂.2) ξ :=
        congrArg (fun S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ S (biProj μ D d p₂.1 p₂.2 ξ)) hfixR
      exact hL_eq.symm.trans (heq.trans hR_eq)
    ext1 ξ
    have h1 : HasSum (fun p₂ : DimIdx d × DimIdx d ↦ (E * T) (biProj μ D d p₂.1 p₂.2 ξ))
        ((E * T) (D.z d ξ)) := by
      simpa only [Function.comp_def, biProj_sup μ D huni d] using
        ((hasSum_projSup_of_orth
          (fun p : DimIdx d × DimIdx d ↦ isStarProjection_biProj μ D d p.1 p.2)
          (biProj_orth μ D d) ξ).1).map (E * T) (E * T).continuous
    have h2 : HasSum (fun p₂ : DimIdx d × DimIdx d ↦ (T * E) (biProj μ D d p₂.1 p₂.2 ξ))
        ((T * E) (D.z d ξ)) := by
      simpa only [Function.comp_def, biProj_sup μ D huni d] using
        ((hasSum_projSup_of_orth
          (fun p : DimIdx d × DimIdx d ↦ isStarProjection_biProj μ D d p.1 p.2)
          (biProj_orth μ D d) ξ).1).map (T * E) (T * E).continuous
    have hterm : ∀ p₂ : DimIdx d × DimIdx d,
        (E * T) (biProj μ D d p₂.1 p₂.2 ξ) = (T * E) (biProj μ D d p₂.1 p₂.2 ξ) :=
      fun p₂ ↦ congrArg (fun S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ S ξ) (hcol p₂)
    simp_rw [hterm] at h1
    have heq := h1.unique h2
    have hfixL : (E * T) * D.z d = E * T := by rw [mul_assoc, ← hTz, ← mul_assoc, hE_le_z]
    have hfixR : (T * E) * D.z d = T * E := by rw [mul_assoc, hE_le_z]
    exact (congrArg (fun S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ S ξ) hfixL).symm.trans
      (heq.trans (congrArg (fun S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ S ξ) hfixR))
  have hE_comm_left : E ∈ (leftRegularVNA μ).commutant := by
    rw [VonNeumannAlgebra.mem_commutant_iff]
    intro x hx
    symm
    refine hcomm_of_block x (fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ↦ ?_)
      ((leftRegularVNA μ).mul_comm_of_mem_center (D.z_mem_center d) hx)
    rw [← mul_assoc (biProj μ D d i₁ j₁), hbi_mul_E (i₁, j₁), mul_assoc (biProj μ D d i₁ j₁),
      mul_assoc x, hE_mul_bi (i₂, j₂)]
    by_cases hj : j₁ = j₂
    · subst hj
      have hmid : star (biIso μ D d i₁ j₁) * x * biIso μ D d i₂ j₁ =
          D.matrixCoord d i₁ i₂ x * cornerProj μ D d := by
        have hx_v := comm_rightIso_of_mem_left μ D hx d j₁
        have hu_v := comm_rightIso_of_mem_left μ D (star_mem (D.u_mem d i₁)) d j₁
        have hc_q := comm_rightProj_of_mem_left μ D
          ((leftRegularVNA μ).center_le (D.matrixCoord_mem_center d i₁ i₂ hx)) d (dimIdxZero d)
        calc star (biIso μ D d i₁ j₁) * x * biIso μ D d i₂ j₁
            = star (rightIso μ D d j₁) * (star (D.u d i₁) * x * D.u d i₂) * rightIso μ D d j₁ := by
              simp only [biIso, star_mul, mul_assoc]
          _ = star (rightIso μ D d j₁) * (D.matrixCoord d i₁ i₂ x * D.p d (dimIdxZero d)) *
                rightIso μ D d j₁ := by rw [D.matrixCoord_mul_p0 d i₁ i₂ x]
          _ = (star (rightIso μ D d j₁) * rightIso μ D d j₁) *
                (D.matrixCoord d i₁ i₂ x * D.p d (dimIdxZero d)) := by
              rw [mul_assoc (star (rightIso μ D d j₁)),
                comm_rightIso_of_mem_left μ D
                  (mul_mem ((leftRegularVNA μ).center_le (D.matrixCoord_mem_center d i₁ i₂ hx))
                    (D.p_mem d (dimIdxZero d))) d j₁, ← mul_assoc]
          _ = rightProj μ D d (dimIdxZero d) *
                (D.matrixCoord d i₁ i₂ x * D.p d (dimIdxZero d)) := by
              rw [rightIso_init]
          _ = D.matrixCoord d i₁ i₂ x * cornerProj μ D d := by
              rw [← mul_assoc, ← hc_q, mul_assoc,
                ← comm_rightProj_of_mem_left μ D (D.p_mem d (dimIdxZero d)) d (dimIdxZero d)]; rfl
      calc Eij (i₁, j₁) * x * biProj μ D d i₂ j₁
          = biIso μ D d i₁ j₁ * (Q * (star (biIso μ D d i₁ j₁) * x * biIso μ D d i₂ j₁)) *
              star (biIso μ D d i₂ j₁) := by rw [← biIso_fin]; simp only [Eij, mul_assoc]
        _ = biIso μ D d i₁ j₁ * (Q * D.matrixCoord d i₁ i₂ x * cornerProj μ D d) *
              star (biIso μ D d i₂ j₁) := by rw [hmid]; simp only [mul_assoc]
        _ = biIso μ D d i₁ j₁ * ((D.matrixCoord d i₁ i₂ x * cornerProj μ D d) * Q) *
              star (biIso μ D d i₂ j₁) := by
            have hmidQ : Q * D.matrixCoord d i₁ i₂ x * cornerProj μ D d =
                (D.matrixCoord d i₁ i₂ x * cornerProj μ D d) * Q := by
              calc Q * D.matrixCoord d i₁ i₂ x * cornerProj μ D d
                  = D.matrixCoord d i₁ i₂ x * (Q * cornerProj μ D d) := by
                    rw [← hQ_comm _ (D.matrixCoord_mem_center d i₁ i₂ hx), mul_assoc]
                _ = D.matrixCoord d i₁ i₂ x * Q := by rw [hQ_le]
                _ = D.matrixCoord d i₁ i₂ x * (cornerProj μ D d * Q) := by rw [hQ_left]
                _ = (D.matrixCoord d i₁ i₂ x * cornerProj μ D d) * Q := by rw [← mul_assoc]
            rw [hmidQ]
        _ = biProj μ D d i₁ j₁ * (x * Eij (i₂, j₁)) := by
            rw [← hmid, ← biIso_fin]; simp only [Eij, mul_assoc]
    · have h0L : Eij (i₁, j₁) * x * biProj μ D d i₂ j₂ = 0 := by
        calc Eij (i₁, j₁) * x * biProj μ D d i₂ j₂
            = (Eij (i₁, j₁) * biProj μ D d i₁ j₁) * x * biProj μ D d i₂ j₂ := by
              rw [hEij_le_bi (i₁, j₁)]
          _ = Eij (i₁, j₁) * D.p d i₁ * (rightProj μ D d j₁ * x * D.p d i₂) *
                rightProj μ D d j₂ := by simp only [biProj, mul_assoc]
          _ = Eij (i₁, j₁) * D.p d i₁ * (x * D.p d i₂) *
                (rightProj μ D d j₁ * rightProj μ D d j₂) := by
              rw [← comm_rightProj_of_mem_left μ D hx d j₁, mul_assoc x,
                ← comm_rightProj_of_mem_left μ D (D.p_mem d i₂) d j₁]; simp only [mul_assoc]
          _ = 0 := by rw [rightProj_orth μ D d hj, mul_zero]
      have h0R : biProj μ D d i₁ j₁ * (x * Eij (i₂, j₂)) = 0 := by
        have h2 : biProj μ D d i₂ j₂ * Eij (i₂, j₂) = Eij (i₂, j₂) :=
          proj_mul_eq_right (hEij_proj (i₂, j₂)) (isStarProjection_biProj μ D d i₂ j₂)
            (hEij_le_bi (i₂, j₂))
        calc biProj μ D d i₁ j₁ * (x * Eij (i₂, j₂))
            = biProj μ D d i₁ j₁ * x * (biProj μ D d i₂ j₂ * Eij (i₂, j₂)) := by
              rw [h2, mul_assoc]
          _ = D.p d i₁ * (rightProj μ D d j₁ * x * D.p d i₂) *
                rightProj μ D d j₂ * Eij (i₂, j₂) := by simp only [biProj, mul_assoc]
          _ = D.p d i₁ * (x * D.p d i₂) * (rightProj μ D d j₁ * rightProj μ D d j₂) *
                Eij (i₂, j₂) := by
              rw [← comm_rightProj_of_mem_left μ D hx d j₁, mul_assoc x,
                ← comm_rightProj_of_mem_left μ D (D.p_mem d i₂) d j₁]; simp only [mul_assoc]
          _ = 0 := by rw [rightProj_orth μ D d hj, mul_zero, zero_mul]
      rw [h0L, h0R]
  have hE_comm_right : E ∈ (rightRegularVNA μ).commutant := by
    rw [VonNeumannAlgebra.mem_commutant_iff]
    intro y hy
    symm
    have hA_mem : conjJ μ y ∈ leftRegularVNA μ := conjJ_mem_leftRegularVNA μ hy
    have hzy : D.z d * y = y * D.z d := by
      have hc := leftRegularVNA_le_commutant_rightRegularVNA μ
        ((leftRegularVNA μ).center_le (D.z_mem_center d))
      exact (VonNeumannAlgebra.mem_commutant_iff.mp hc _ hy).symm
    refine hcomm_of_block y (fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ↦ ?_) hzy
    rw [← mul_assoc (biProj μ D d i₁ j₁), hbi_mul_E (i₁, j₁), mul_assoc (biProj μ D d i₁ j₁),
      mul_assoc y, hE_mul_bi (i₂, j₂)]
    have hy_p : ∀ k, D.p d k * y = y * D.p d k := fun k ↦
      (VonNeumannAlgebra.mem_commutant_iff.mp
        (leftRegularVNA_le_commutant_rightRegularVNA μ (D.p_mem d k)) _ hy).symm
    have hy_u : ∀ k, D.u d k * y = y * D.u d k := fun k ↦
      (VonNeumannAlgebra.mem_commutant_iff.mp
        (leftRegularVNA_le_commutant_rightRegularVNA μ (D.u_mem d k)) _ hy).symm
    by_cases hi : i₁ = i₂
    · subst hi
      let A := conjJ μ y
      have hmid : star (biIso μ D d i₁ j₁) * y * biIso μ D d i₁ j₂ =
          D.matrixCoord d j₂ j₁ (star A) * cornerProj μ D d := by
        have hcoord : star (rightIso μ D d j₁) * y * rightIso μ D d j₂ =
            D.matrixCoord d j₂ j₁ (star A) * rightProj μ D d (dimIdxZero d) := by
          calc star (rightIso μ D d j₁) * y * rightIso μ D d j₂
              = conjJ μ (star (D.u d j₁) * A * D.u d j₂) := by
                simp only [A, rightIso, conjJ_mul, conjJ_star, conjJ_conjJ]
            _ = conjJ μ (D.matrixCoord d j₁ j₂ A * D.p d (dimIdxZero d)) := by
                rw [D.matrixCoord_mul_p0 d j₁ j₂ A]
            _ = star (D.matrixCoord d j₁ j₂ A) * rightProj μ D d (dimIdxZero d) := by
                rw [conjJ_mul, conjJ_eq_star_of_mem_center μ huni
                  (D.matrixCoord_mem_center d j₁ j₂ hA_mem)]; rfl
            _ = D.matrixCoord d j₂ j₁ (star A) * rightProj μ D d (dimIdxZero d) := by
                rw [D.matrixCoord_star d j₂ j₁ A]
        have hsu_y : star (D.u d i₁) * y = y * star (D.u d i₁) :=
          (VonNeumannAlgebra.mem_commutant_iff.mp
            (leftRegularVNA_le_commutant_rightRegularVNA μ (star_mem (D.u_mem d i₁))) _ hy).symm
        calc star (biIso μ D d i₁ j₁) * y * biIso μ D d i₁ j₂
            = (star (rightIso μ D d j₁) * y) * (star (D.u d i₁) * D.u d i₁) *
                rightIso μ D d j₂ := by
              simp only [biIso, star_mul]; rw [mul_assoc (star (rightIso μ D d j₁)), hsu_y]
              simp only [mul_assoc]
          _ = (star (rightIso μ D d j₁) * y * rightIso μ D d j₂) * D.p d (dimIdxZero d) := by
              rw [D.u_init d i₁, mul_assoc (star (rightIso μ D d j₁) * y),
                comm_rightIso_of_mem_left μ D (D.p_mem d (dimIdxZero d)) d j₂, ← mul_assoc]
          _ = D.matrixCoord d j₂ j₁ (star A) * cornerProj μ D d := by
              rw [hcoord, mul_assoc,
                ← comm_rightProj_of_mem_left μ D (D.p_mem d (dimIdxZero d)) d (dimIdxZero d)]; rfl
      calc Eij (i₁, j₁) * y * biProj μ D d i₁ j₂
          = biIso μ D d i₁ j₁ * (Q * (star (biIso μ D d i₁ j₁) * y * biIso μ D d i₁ j₂)) *
              star (biIso μ D d i₁ j₂) := by rw [← biIso_fin]; simp only [Eij, mul_assoc]
        _ = biIso μ D d i₁ j₁ * (Q * D.matrixCoord d j₂ j₁ (star A) * cornerProj μ D d) *
              star (biIso μ D d i₁ j₂) := by rw [hmid]; simp only [mul_assoc]
        _ = biIso μ D d i₁ j₁ * ((D.matrixCoord d j₂ j₁ (star A) * cornerProj μ D d) * Q) *
              star (biIso μ D d i₁ j₂) := by
            have hmidQ : Q * D.matrixCoord d j₂ j₁ (star A) * cornerProj μ D d =
                (D.matrixCoord d j₂ j₁ (star A) * cornerProj μ D d) * Q := by
              calc Q * D.matrixCoord d j₂ j₁ (star A) * cornerProj μ D d
                  = D.matrixCoord d j₂ j₁ (star A) * (Q * cornerProj μ D d) := by
                    rw [← hQ_comm _ (D.matrixCoord_mem_center d j₂ j₁ (star_mem hA_mem)), mul_assoc]
                _ = D.matrixCoord d j₂ j₁ (star A) * Q := by rw [hQ_le]
                _ = D.matrixCoord d j₂ j₁ (star A) * (cornerProj μ D d * Q) := by rw [hQ_left]
                _ = (D.matrixCoord d j₂ j₁ (star A) * cornerProj μ D d) * Q := by rw [← mul_assoc]
            rw [hmidQ]
        _ = biProj μ D d i₁ j₁ * (y * Eij (i₁, j₂)) := by
            rw [← hmid, ← biIso_fin]; simp only [Eij, mul_assoc]
    · have h0L : Eij (i₁, j₁) * y * biProj μ D d i₂ j₂ = 0 := by
        calc Eij (i₁, j₁) * y * biProj μ D d i₂ j₂
            = (Eij (i₁, j₁) * biProj μ D d i₁ j₁) * y * biProj μ D d i₂ j₂ := by
              rw [hEij_le_bi (i₁, j₁)]
          _ = Eij (i₁, j₁) * (D.p d i₁ * rightProj μ D d j₁) * (y * D.p d i₂) *
                rightProj μ D d j₂ := by simp only [biProj, mul_assoc]
          _ = Eij (i₁, j₁) * rightProj μ D d j₁ * (D.p d i₁ * D.p d i₂) * y *
                rightProj μ D d j₂ := by
              rw [comm_rightProj_of_mem_left μ D (D.p_mem d i₁) d j₁, ← hy_p i₂]
              simp only [mul_assoc]
          _ = 0 := by rw [D.p_orth d hi, mul_zero, zero_mul, zero_mul]
      have h0R : biProj μ D d i₁ j₁ * (y * Eij (i₂, j₂)) = 0 := by
        have h2 : biProj μ D d i₂ j₂ * Eij (i₂, j₂) = Eij (i₂, j₂) :=
          proj_mul_eq_right (hEij_proj (i₂, j₂)) (isStarProjection_biProj μ D d i₂ j₂)
            (hEij_le_bi (i₂, j₂))
        calc biProj μ D d i₁ j₁ * (y * Eij (i₂, j₂))
            = biProj μ D d i₁ j₁ * y * (biProj μ D d i₂ j₂ * Eij (i₂, j₂)) := by
              rw [h2, mul_assoc]
          _ = rightProj μ D d j₁ * (D.p d i₁ * (y * D.p d i₂)) *
                rightProj μ D d j₂ * Eij (i₂, j₂) := by
              rw [biProj, comm_rightProj_of_mem_left μ D (D.p_mem d i₁) d j₁]
              simp only [biProj, mul_assoc]
          _ = rightProj μ D d j₁ * (D.p d i₁ * D.p d i₂) * y *
                rightProj μ D d j₂ * Eij (i₂, j₂) := by
              rw [← hy_p i₂]; simp only [mul_assoc]
          _ = 0 := by rw [D.p_orth d hi, mul_zero, zero_mul, zero_mul, zero_mul]
      rw [h0L, h0R]
  have hE_left : E ∈ leftRegularVNA μ := by
    rwa [← commutant_rightRegularVNA μ huni]
  refine ⟨E, VonNeumannAlgebra.mem_center_iff.mpr ⟨hE_left, hE_comm_left⟩,
    hE_proj, hE_le_z, hE_corner⟩

/-- **Existence of a cyclic corner vector and countable central approximating family**: for each
Type $\mathrm{I}_d$ component, there exist $\zeta_d \in H_{d,0,0}$ and a sequence
$(c_n) \subset Z(\mathcal{L}(G))$ whose orbit $\{c_n \zeta_d\}$ is dense in $H_{d,0,0}$. -/
theorem exists_cyclic_cornerVector (huni : MeasureTheory.IsUnimodularGroup G) (d : Option ℕ) :
    ∃ (ζ : Lp ℂ 2 μ) (cApprox : ℕ → (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)),
      cornerProj μ D d ζ = ζ ∧
      (∀ n, cApprox n ∈ (leftRegularVNA μ).center) ∧
      ∀ ξ ∈ cornerSpace μ D d, ∀ ε > 0, ∃ n, ‖cApprox n ζ - ξ‖ < ε := by
  have _ : TopologicalSpace.SeparableSpace (Lp ℂ 2 μ) := separableSpace_L2 μ
  let cyclicSub (η : Lp ℂ 2 μ) : Submodule ℂ (Lp ℂ 2 μ) :=
    (Submodule.span ℂ {x | ∃ c ∈ (leftRegularVNA μ).center, x = c η}).topologicalClosure
  let cyclicProj (η : Lp ℂ 2 μ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
    let K := cyclicSub η
    have _ : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    K.starProjection
  have hK_le_corner : ∀ η, cornerProj μ D d η = η → cyclicSub η ≤ cornerSpace μ D d := by
    intro η hη
    refine Submodule.topologicalClosure_minimal (s := _) (t := _) (Submodule.span_le.mpr ?_)
      (isClosed_range_of_isStarProjection (isStarProjection_cornerProj μ D d))
    rintro x ⟨c, hc, rfl⟩
    refine ⟨c η, ?_⟩
    have hcomm : cornerProj μ D d * c = c * cornerProj μ D d := by
      have hcM := (leftRegularVNA μ).center_le hc
      have hc_p := (leftRegularVNA μ).mul_comm_of_mem_center hc (D.p_mem d (dimIdxZero d))
      have hc_q := comm_rightProj_of_mem_left μ D hcM d (dimIdxZero d)
      rw [cornerProj, mul_assoc, ← hc_q, ← mul_assoc, ← hc_p, mul_assoc]
    calc cornerProj μ D d (c η) = (cornerProj μ D d * c) η := rfl
      _ = (c * cornerProj μ D d) η := by rw [hcomm]
      _ = c (cornerProj μ D d η) := rfl
      _ = c η := by rw [hη]
  have hQ_props : ∀ η, cornerProj μ D d η = η →
      IsStarProjection (cyclicProj η) ∧
      cyclicProj η * cornerProj μ D d = cyclicProj η ∧
      (∀ c ∈ (leftRegularVNA μ).center, c * cyclicProj η = cyclicProj η * c) ∧
      cyclicProj η η = η := by
    intro η hη
    let K := cyclicSub η
    have _ : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    have hproj : IsStarProjection (cyclicProj η) := isStarProjection_starProjection K
    have hle : cyclicProj η * cornerProj μ D d = cyclicProj η := by
      refine (proj_mul_iff_right hproj (isStarProjection_cornerProj μ D d)).mpr ?_
      ext1 x
      have hmem : cyclicProj η x ∈ cornerSpace μ D d :=
        hK_le_corner η hη (Submodule.starProjection_apply_mem K x)
      obtain ⟨y, hy⟩ := hmem
      change cornerProj μ D d (cyclicProj η x) = cyclicProj η x
      rw [← hy]
      exact proj_apply_self (isStarProjection_cornerProj μ D d) y
    have hinv : ∀ c ∈ (leftRegularVNA μ).center, ∀ v ∈ K, c v ∈ K := by
      intro c hc v hv
      have hmap : c '' (Submodule.span ℂ {x | ∃ a ∈ (leftRegularVNA μ).center, x = a η} :
          Set (Lp ℂ 2 μ)) ⊆ K := by
        rintro _ ⟨w, hw, rfl⟩
        refine Submodule.le_topologicalClosure _ ?_
        refine Submodule.span_induction ?_ (by simp)
          (fun a b _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
          (fun r a _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hw
        rintro _ ⟨a, ha, rfl⟩
        exact Submodule.subset_span ⟨c * a, mul_mem hc ha, rfl⟩
      have hcl := image_closure_subset_closure_image c.continuous (Set.mem_image_of_mem c hv)
      exact (closure_minimal hmap (Submodule.isClosed_topologicalClosure _)) hcl
    have hcomm : ∀ c ∈ (leftRegularVNA μ).center, c * cyclicProj η = cyclicProj η * c := by
      intro c hc
      have hZ : cyclicProj η ∈ (leftRegularVNA μ).center.commutant := by
        refine starProjection_mem_of_invariant (M := (leftRegularVNA μ).center.commutant)
          fun a ha v hv ↦ ?_
        rw [(leftRegularVNA μ).center.commutant_commutant] at ha
        exact hinv a ha v hv
      exact VonNeumannAlgebra.mem_commutant_iff.mp hZ c hc
    have hfix : cyclicProj η η = η := by
      refine Submodule.starProjection_eq_self_iff.mpr ?_
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1, one_mem _, by simp⟩)
    exact ⟨hproj, hle, hcomm, hfix⟩
  -- Zorn on unit vectors in `cornerSpace μ D d` with pairwise orthogonal cyclic subspaces
  let P_fam : Set (Set (Lp ℂ 2 μ)) :=
    {S | (∀ η ∈ S, cornerProj μ D d η = η ∧ ‖η‖ = 1) ∧
      S.Pairwise fun η₁ η₂ ↦ cyclicProj η₁ * cyclicProj η₂ = 0}
  have hchain : ∀ ch ⊆ P_fam, IsChain (· ⊆ ·) ch → ∃ ub ∈ P_fam, ∀ s ∈ ch, s ⊆ ub := by
    intro ch hch hchain
    refine ⟨⋃₀ ch, ⟨?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · rintro η ⟨s, hs, hη⟩; exact (hch hs).1 η hη
    · rintro η₁ ⟨s₁, hs₁, hη₁⟩ η₂ ⟨s₂, hs₂, hη₂⟩ hne
      rcases hchain.total hs₁ hs₂ with h12 | h21
      · exact (hch hs₂).2 (h12 hη₁) hη₂ hne
      · exact (hch hs₁).2 hη₁ (h21 hη₂) hne
  obtain ⟨S, hS_mem, hS_max⟩ := zorn_subset P_fam hchain
  have hS_cnt : S.Countable := by
    have hcnt := countable_of_orth_nonzero_proj (p := fun η : S ↦ cyclicProj η.1)
      (fun η ↦ (hQ_props η.1 (hS_mem.1 η.1 η.2).1).1)
      (fun η h0 ↦ by
        have h1 := (hQ_props η.1 (hS_mem.1 η.1 η.2).1).2.2.2
        rw [h0, zero_apply] at h1
        have hn := (hS_mem.1 η.1 η.2).2
        rw [← h1, norm_zero] at hn
        exact zero_ne_one hn)
      (fun η₁ η₂ hne ↦ hS_mem.2 η₁.2 η₂.2 (fun h ↦ hne (Subtype.ext h)))
    exact Set.countable_coe_iff.mp hcnt
  have hE_ex : ∀ η : S, ∃ E : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ,
      E ∈ (leftRegularVNA μ).center ∧ IsStarProjection E ∧ E * D.z d = E ∧
        E * cornerProj μ D d = cyclicProj η.1 := fun η ↦
    exists_central_proj_mul_cornerProj_eq μ D huni d
      (hQ_props η.1 (hS_mem.1 η.1 η.2).1).1
      (hQ_props η.1 (hS_mem.1 η.1 η.2).1).2.1
      (hQ_props η.1 (hS_mem.1 η.1 η.2).1).2.2.1
  choose E hE_center hE_proj hE_le_z hE_corner using hE_ex
  have hE_orth : Pairwise fun η₁ η₂ : S ↦ E η₁ * E η₂ = 0 := fun η₁ η₂ hne ↦ by
    have hmul0 : (E η₁ * E η₂) * cornerProj μ D d = 0 := by
      have hcomm := (leftRegularVNA μ).mul_comm_of_mem_center (hE_center η₂)
        (D.p_mem d (dimIdxZero d))
      have hcomm_c : E η₂ * cornerProj μ D d = cornerProj μ D d * E η₂ := by
        have hcM := (leftRegularVNA μ).center_le (hE_center η₂)
        rw [cornerProj, ← mul_assoc, hcomm, mul_assoc,
          comm_rightProj_of_mem_left μ D hcM d (dimIdxZero d), ← mul_assoc]
      calc (E η₁ * E η₂) * cornerProj μ D d
          = (E η₁ * E η₂) * (cornerProj μ D d * cornerProj μ D d) := by
              rw [(isStarProjection_cornerProj μ D d).isIdempotentElem.eq]
        _ = E η₁ * (E η₂ * cornerProj μ D d) * cornerProj μ D d := by simp only [mul_assoc]
        _ = E η₁ * (cornerProj μ D d * E η₂) * cornerProj μ D d := by rw [hcomm_c]
        _ = (E η₁ * cornerProj μ D d) * (E η₂ * cornerProj μ D d) := by simp only [mul_assoc]
        _ = cyclicProj η₁.1 * cyclicProj η₂.1 := by rw [hE_corner η₁, hE_corner η₂]
        _ = 0 := hS_mem.2 η₁.2 η₂.2 (fun h ↦ hne (Subtype.ext h))
    have hkill := central_mul_z_eq_zero_of_mul_cornerProj_eq_zero μ D huni d
      (mul_mem (hE_center η₁) (hE_center η₂)) hmul0
    rwa [mul_assoc, hE_le_z η₂] at hkill
  -- Enumerate S into ℕ via an injection `enum : S → ℕ`
  have _ : Countable S := Set.countable_coe_iff.mpr hS_cnt
  obtain ⟨enum, henum_inj⟩ := exists_injective_nat S
  classical
  let term : ℕ → Lp ℂ 2 μ := fun n ↦
    if h : ∃ η : S, enum η = n then ((1 / 2 : ℝ) ^ n : ℂ) • h.choose.1 else 0
  have hterm_norm : ∀ n, ‖term n‖ ≤ (1 / 2 : ℝ) ^ n := fun n ↦ by
    dsimp only [term]
    split_ifs with h
    · rw [norm_smul, Complex.norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
        (hS_mem.1 h.choose.1 h.choose.2).2, mul_one]
    · rw [norm_zero]; positivity
  have hterm_summable : Summable term :=
    Summable.of_norm_bounded summable_geometric_two hterm_norm
  let ζ : Lp ℂ 2 μ := ∑' n : ℕ, term n
  have hζ_hasSum : HasSum term ζ := hterm_summable.hasSum
  have hζ_corner : cornerProj μ D d ζ = ζ := by
    have hmap := hζ_hasSum.map (cornerProj μ D d) (cornerProj μ D d).continuous
    have hfix : ∀ n, cornerProj μ D d (term n) = term n := fun n ↦ by
      dsimp only [term]
      split_ifs with h
      · rw [map_smul, (hS_mem.1 h.choose.1 h.choose.2).1]
      · simp
    simp only [Function.comp_def, hfix] at hmap
    exact hmap.unique hζ_hasSum
  have hE_ζ : ∀ η : S, E η ζ = ((1 / 2 : ℝ) ^ (enum η) : ℂ) • η.1 := fun η ↦ by
    have hmap := hζ_hasSum.map (E η) (E η).continuous
    have hsingle : HasSum (fun n : ℕ ↦ E η (term n)) (((1 / 2 : ℝ) ^ (enum η) : ℂ) • η.1) := by
      have hself : E η (term (enum η)) = ((1 / 2 : ℝ) ^ (enum η) : ℂ) • η.1 := by
        have hex : ∃ η' : S, enum η' = enum η := ⟨η, rfl⟩
        have hch : hex.choose = η := henum_inj hex.choose_spec
        simp only [term, hex, ↓reduceDIte, hch, map_smul]
        congr 1
        have h0 : E η η.1 = (E η * cornerProj μ D d) η.1 := by
          change E η η.1 = E η (cornerProj μ D d η.1)
          rw [(hS_mem.1 η.1 η.2).1]
        rw [h0, hE_corner η, (hQ_props η.1 (hS_mem.1 η.1 η.2).1).2.2.2]
      rw [← hself]
      refine hasSum_single (enum η) fun n hn ↦ ?_
      dsimp only [term]
      split_ifs with h
      · rw [map_smul]
        have hne : η ≠ h.choose := fun heq ↦ hn (by rw [← h.choose_spec, heq])
        have h0 : E η h.choose.1 = 0 := by
          have h1 : E h.choose h.choose.1 = h.choose.1 := by
            have h' : E h.choose h.choose.1 = (E h.choose * cornerProj μ D d) h.choose.1 := by
              change E h.choose h.choose.1 = E h.choose (cornerProj μ D d h.choose.1)
              rw [(hS_mem.1 h.choose.1 h.choose.2).1]
            rw [h', hE_corner h.choose,
              (hQ_props h.choose.1 (hS_mem.1 h.choose.1 h.choose.2).1).2.2.2]
          calc E η h.choose.1 = E η (E h.choose h.choose.1) := by rw [h1]
            _ = (E η * E h.choose) h.choose.1 := rfl
            _ = 0 := by rw [hE_orth hne, zero_apply]
        rw [h0, smul_zero]
      · simp
    simp only [Function.comp_def] at hmap
    exact hmap.unique hsingle
  have hζ_cyclic : cyclicSub ζ = cornerSpace μ D d := by
    refine le_antisymm (hK_le_corner ζ hζ_corner) ?_
    let K := cyclicSub ζ
    have _ : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    intro ξ hξ
    have hsplit : ξ = K.starProjection ξ + (ξ - K.starProjection ξ) := (add_sub_cancel _ _).symm
    let w : Lp ℂ 2 μ := ξ - K.starProjection ξ
    have hw_orth : w ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal ξ
    have hw_corner : cornerProj μ D d w = w := by
      have hξ_fix : cornerProj μ D d ξ = ξ := by
        obtain ⟨y, rfl⟩ := hξ; exact proj_apply_self (isStarProjection_cornerProj μ D d) y
      have hp_fix : cornerProj μ D d (K.starProjection ξ) = K.starProjection ξ := by
        obtain ⟨y, hy⟩ := hK_le_corner ζ hζ_corner (Submodule.starProjection_apply_mem K ξ)
        rw [← hy]; exact proj_apply_self (isStarProjection_cornerProj μ D d) y
      simp only [w, map_sub, hξ_fix, hp_fix]
    have hS_sub_K : ∀ η : S, cyclicSub η.1 ≤ K := fun η ↦ by
      refine Submodule.topologicalClosure_minimal (s := _) (t := _) (Submodule.span_le.mpr ?_)
        (Submodule.isClosed_topologicalClosure _)
      rintro _ ⟨c, hc, rfl⟩
      have hη_eq : η.1 = (((2 : ℝ) ^ (enum η) : ℂ) • E η) ζ := by
        rw [smul_apply, hE_ζ η, smul_smul]
        have hpow : ((2 : ℝ) ^ (enum η) : ℂ) * ((1 / 2 : ℝ) ^ (enum η) : ℂ) = 1 := by
          rw [← mul_pow]; norm_num
        rw [hpow, one_smul]
      rw [hη_eq]
      refine Submodule.le_topologicalClosure _ (Submodule.subset_span ?_)
      exact ⟨c * (((2 : ℝ) ^ (enum η) : ℂ) • E η),
        mul_mem hc (SMulMemClass.smul_mem _ (hE_center η)), rfl⟩
    have hw_zero : w = 0 := by
      by_contra hw_ne
      let w0 : Lp ℂ 2 μ := ((‖w‖⁻¹ : ℝ) : ℂ) • w
      have hw0_norm : ‖w0‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
      have hw0_corner : cornerProj μ D d w0 = w0 := by
        simp only [w0, map_smul, hw_corner]
      have hw0_orth_K : ∀ x ∈ K, ⟪x, w0⟫_ℂ = 0 := fun x hx ↦ by
        rw [inner_smul_right, (Submodule.mem_orthogonal K w).mp hw_orth x hx, mul_zero]
      have hw0_orth_S : ∀ η ∈ S, cyclicProj w0 * cyclicProj η = 0 := fun η hη ↦ by
        have hinner : ∀ u ∈ cyclicSub w0, ∀ v ∈ cyclicSub η, ⟪v, u⟫_ℂ = 0 := by
          intro u hu v hv
          have hvK : v ∈ K := hS_sub_K ⟨η, hη⟩ hv
          have hzero_on_span : ∀ x ∈ Submodule.span ℂ {y | ∃ c ∈ (leftRegularVNA μ).center,
              y = c w0}, ⟪v, x⟫_ℂ = 0 := by
            intro x hx
            refine Submodule.span_induction ?_ (by simp)
              (fun a b _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
              (fun r a _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hx
            rintro _ ⟨c, hc, rfl⟩
            rw [← star_star c, inner_star_apply_l2]
            have hsvK : (star c) v ∈ K := by
              have hinv_c : ∀ a ∈ (leftRegularVNA μ).center, ∀ z ∈ K, a z ∈ K := by
                intro a ha z hz
                have hmap : a '' (Submodule.span ℂ {y | ∃ b ∈ (leftRegularVNA μ).center,
                    y = b ζ} : Set (Lp ℂ 2 μ)) ⊆ K := by
                  rintro _ ⟨t, ht, rfl⟩
                  refine Submodule.le_topologicalClosure _ ?_
                  refine Submodule.span_induction ?_ (by simp)
                    (fun x₁ x₂ _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
                    (fun r x₁ _ h₁ ↦ by rw [map_smul]; exact Submodule.smul_mem _ r h₁) ht
                  rintro _ ⟨b, hb, rfl⟩
                  exact Submodule.subset_span ⟨a * b, mul_mem ha hb, rfl⟩
                exact (closure_minimal hmap (Submodule.isClosed_topologicalClosure _))
                  (image_closure_subset_closure_image a.continuous (Set.mem_image_of_mem a hz))
              exact hinv_c (star c) (star_mem hc) v hvK
            exact hw0_orth_K _ hsvK
          have hcl_zero : ∀ x ∈ (cyclicSub w0 : Set (Lp ℂ 2 μ)), ⟪v, x⟫_ℂ = 0 := by
            have hclosed : IsClosed {x : Lp ℂ 2 μ | ⟪v, x⟫_ℂ = 0} :=
              isClosed_eq (continuous_const.inner continuous_id) continuous_const
            exact closure_minimal (fun x hx ↦ hzero_on_span x hx) hclosed
          exact hcl_zero u hu
        ext1 x
        have hproj_zero : cyclicProj w0 (cyclicProj η x) = 0 := by
          have _ : CompleteSpace (cyclicSub w0) :=
            (Submodule.isClosed_topologicalClosure _).completeSpace_coe
          have _ : CompleteSpace (cyclicSub η) :=
            (Submodule.isClosed_topologicalClosure _).completeSpace_coe
          have hv : cyclicProj η x ∈ cyclicSub η := Submodule.starProjection_apply_mem _ x
          exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := cyclicSub w0)
            (u := cyclicProj η x) (zero_mem _) fun u hu ↦ by
              rw [sub_zero]; exact hinner u hu (cyclicProj η x) hv
        exact hproj_zero
      have hw0_not_mem : w0 ∉ S := fun hmem ↦ by
        have h0 := hw0_orth_S w0 hmem
        have h1 := congrArg (fun T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ T w0) h0
        simp only [mul_apply_eq_comp_l2, (hQ_props w0 hw0_corner).2.2.2, zero_apply] at h1
        rw [h1, norm_zero] at hw0_norm
        exact zero_ne_one hw0_norm
      have hS'_mem : insert w0 S ∈ P_fam := by
        refine ⟨?_, ?_⟩
        · rintro x (rfl | hx)
          · exact ⟨hw0_corner, hw0_norm⟩
          · exact hS_mem.1 x hx
        · refine Set.pairwise_insert.mpr ⟨hS_mem.2, fun η hη _ ↦ ⟨hw0_orth_S η hη, ?_⟩⟩
          exact proj_orth_symm (hQ_props w0 hw0_corner).1 (hQ_props η (hS_mem.1 η hη).1).1
            (hw0_orth_S η hη)
      have hsub := hS_max hS'_mem (Set.subset_insert w0 S)
      exact hw0_not_mem (hsub (Set.mem_insert w0 S))
    have hξ_eq : ξ = K.starProjection ξ := by
      have : ξ - K.starProjection ξ = 0 := hw_zero
      exact sub_eq_zero.mp this
    rw [hξ_eq]
    exact Submodule.starProjection_apply_mem K ξ
  -- Extract a countable dense subset of `{c ζ | c ∈ center}` using second-countability of L^2
  let orbit : Set (Lp ℂ 2 μ) := {x | ∃ c ∈ (leftRegularVNA μ).center, x = c ζ}
  have horbit_sub : orbit = (Submodule.span ℂ orbit : Set (Lp ℂ 2 μ)) := by
    refine Set.Subset.antisymm Submodule.subset_span ?_
    intro x hx
    refine Submodule.span_induction (fun y hy ↦ hy) ⟨0, zero_mem _, by simp⟩
      (fun a b _ _ ⟨c₁, hc₁, h₁⟩ ⟨c₂, hc₂, h₂⟩ ↦ ⟨c₁ + c₂, add_mem hc₁ hc₂, by simp [h₁, h₂]⟩)
      (fun r a _ ⟨c, hc, h⟩ ↦ ⟨r • c, SMulMemClass.smul_mem r hc, by simp [h]⟩) hx
  have horbit_dense : ∀ ξ ∈ cornerSpace μ D d, ∀ ε > 0, ∃ x ∈ orbit, ‖x - ξ‖ < ε := by
    intro ξ hξ ε hε
    rw [← hζ_cyclic] at hξ
    change ξ ∈ ((Submodule.span ℂ orbit).topologicalClosure : Set (Lp ℂ 2 μ)) at hξ
    rw [Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hξ
    obtain ⟨x, hx_span, hx_dist⟩ := hξ ε hε
    rw [← horbit_sub] at hx_span
    exact ⟨x, hx_span, by rwa [dist_comm, dist_eq_norm] at hx_dist⟩
  have _ : SecondCountableTopology (Lp ℂ 2 μ) := by
    have _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
    exact secondCountableTopology_Lp μ 2
  have _ : TopologicalSpace.SeparableSpace orbit := inferInstance
  have hne_orbit : Nonempty orbit := ⟨⟨0, 0, zero_mem _, by simp⟩⟩
  obtain ⟨seq, hseq_dense⟩ := TopologicalSpace.exists_dense_seq orbit
  choose cApprox hcApprox_mem hcApprox_eq using fun n ↦ (seq n).2
  refine ⟨ζ, cApprox, hζ_corner, hcApprox_mem, fun ξ hξ ε hε ↦ ?_⟩
  obtain ⟨x, hx_orb, hx_close⟩ := horbit_dense ξ hξ (ε / 2) (half_pos hε)
  have hcl : (⟨x, hx_orb⟩ : orbit) ∈ closure (Set.range seq) := hseq_dense ⟨x, hx_orb⟩
  rw [Metric.mem_closure_iff] at hcl
  obtain ⟨y, ⟨n, rfl⟩, hy_dist⟩ := hcl (ε / 2) (half_pos hε)
  refine ⟨n, ?_⟩
  have h1 : ‖(seq n).1 - x‖ < ε / 2 := by
    change dist (⟨x, hx_orb⟩ : orbit) (seq n) < ε / 2 at hy_dist
    rwa [Subtype.dist_eq, dist_comm, dist_eq_norm] at hy_dist
  rw [← hcApprox_eq n]
  calc ‖(seq n).1 - ξ‖ = ‖((seq n).1 - x) + (x - ξ)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖(seq n).1 - x‖ + ‖x - ξ‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 hx_close
    _ = ε := add_halves ε

end CyclicCornerVector

section PlancherelFrameSection

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] [μ.IsInvInvariant]

/-- Canonical $\mathbb{C}$-linear embedding $C_c(G, \mathbb{C}) \to L^1(G, \mu)$. -/
noncomputable def ccToL1 : C_c(G, ℂ) →ₗ[ℂ] Lp ℂ 1 μ where
  toFun f :=
    ((f.continuous.memLp_of_hasCompactSupport (p := 1) (μ := μ) f.hasCompactSupport :
      MemLp (f : G → ℂ) 1 μ)).toLp (f : G → ℂ)
  map_add' f g := by
    refine Lp.ext ?_
    have hmem : ∀ u : C_c(G, ℂ), MemLp (u : G → ℂ) 1 μ := fun u ↦
      u.continuous.memLp_of_hasCompactSupport (p := 1) (μ := μ) u.hasCompactSupport
    filter_upwards [(hmem (f + g)).coeFn_toLp, (hmem f).coeFn_toLp, (hmem g).coeFn_toLp,
      Lp.coeFn_add ((hmem f).toLp (f : G → ℂ)) ((hmem g).toLp (g : G → ℂ))] with x h1 h2 h3 h4
    rw [h1, h4, Pi.add_apply, h2, h3]; rfl
  map_smul' c f := by
    refine Lp.ext ?_
    have hmem : ∀ u : C_c(G, ℂ), MemLp (u : G → ℂ) 1 μ := fun u ↦
      u.continuous.memLp_of_hasCompactSupport (p := 1) (μ := μ) u.hasCompactSupport
    filter_upwards [(hmem (c • f)).coeFn_toLp, (hmem f).coeFn_toLp,
      Lp.coeFn_smul c ((hmem f).toLp (f : G → ℂ))] with x h1 h2 h3
    rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h2]; rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [μ.IsMulRightInvariant] [μ.IsInvInvariant] in
lemma coeFn_ccToL1 (f : C_c(G, ℂ)) : ccToL1 μ f =ᵐ[μ] f :=
  MemLp.coeFn_toLp (f.continuous.memLp_of_hasCompactSupport (p := 1) (μ := μ) f.hasCompactSupport)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [μ.IsMulRightInvariant] [μ.IsInvInvariant] in
lemma norm_ccToL1 (f : C_c(G, ℂ)) : ‖ccToL1 μ f‖ = ∫ g : G, ‖f g‖ ∂μ := by
  rw [L1.norm_eq_integral_norm]
  exact integral_congr_ae ((coeFn_ccToL1 μ f).mono fun _ hg ↦ congrArg norm hg)

/-- Bundled countable dense data for constructing the central Plancherel disintegration: a
countable dense subgroup `G0`, an approximate identity `uApprox`, a countable `L¹ ∩ L²`-dense
sequence `A0` in `C_c(G, ℂ)` containing `uApprox`, and cyclic corner vectors `ζ d` with central
approximants `cApprox d`. -/
structure PlancherelFrame (D : TypeIDecomp (leftRegularVNA μ)) where
  /-- Countable dense subgroup of `G`. -/
  G0 : Subgroup G
  /-- Countability of `G0`. -/
  G0_countable : Countable G0
  /-- Density of `G0` in `G`. -/
  G0_dense : Dense (G0 : Set G)
  /-- Approximate identity sequence in `C_c(G, ℂ)`. -/
  uApprox : ℕ → C_c(G, ℂ)
  /-- Nonnegativity of the approximate identity. -/
  uApprox_nonneg : ∀ n g, 0 ≤ (uApprox n g).re ∧ (uApprox n g).im = 0
  /-- Unit integral of the approximate identity. -/
  uApprox_integral : ∀ n, ∫ g, uApprox n g ∂μ = 1
  /-- Unit `L¹` norm of the approximate identity. -/
  uApprox_norm : ∀ n, ∫ g, ‖uApprox n g‖ ∂μ = 1
  /-- Shrinking support of the approximate identity. -/
  uApprox_supp : ∀ U ∈ 𝓝 (1 : G), ∀ᶠ n in atTop, tsupport (uApprox n : G → ℂ) ⊆ U
  /-- Countable `L¹ ∩ L²`-dense sequence in `C_c(G, ℂ)` containing `uApprox`. -/
  A0 : ℕ → C_c(G, ℂ)
  /-- Every approximate identity element appears at even indices of `A0`. -/
  A0_even : ∀ n, A0 (2 * n) = uApprox n
  /-- Simultaneous `L¹ ∩ L²` density of `A0` in `C_c(G, ℂ)`. -/
  A0_dense : ∀ (f : C_c(G, ℂ)), ∀ ε > 0,
    ∃ k : ℕ, (∫ g, ‖A0 k g - f g‖ ∂μ) < ε ∧ (∫ g, ‖A0 k g - f g‖ ^ 2 ∂μ) < ε
  /-- Cyclic corner vector `ζ d ∈ cornerSpace μ D d` for each Type `I_d` summand. -/
  ζ : Option ℕ → Lp ℂ 2 μ
  /-- Corner-projection invariance of `ζ d`. -/
  ζ_corner : ∀ d, cornerProj μ D d (ζ d) = ζ d
  /-- Countable central family whose orbit on `ζ d` is dense in `cornerSpace μ D d`. -/
  cApprox : Option ℕ → ℕ → (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
  /-- Membership of `cApprox d n` in the center of `leftRegularVNA μ`. -/
  cApprox_center : ∀ d n, cApprox d n ∈ (leftRegularVNA μ).center
  /-- Density of `{cApprox d n (ζ d)}` in `cornerSpace μ D d`. -/
  cApprox_dense : ∀ d, ∀ ξ ∈ cornerSpace μ D d, ∀ ε > 0, ∃ n, ‖cApprox d n (ζ d) - ξ‖ < ε

/-- Existence of `PlancherelFrame` for any unimodular second-countable locally compact Hausdorff
group with a Type I decomposition `D`. -/
theorem exists_plancherelFrame (huni : MeasureTheory.IsUnimodularGroup G)
    (D : TypeIDecomp (leftRegularVNA μ)) : Nonempty (PlancherelFrame μ D) := by
  obtain ⟨S, hS_cnt, hS_dense⟩ := TopologicalSpace.exists_countable_dense G
  let G0 : Subgroup G := Subgroup.closure S
  have hG0_cnt : Countable G0 := by
    have _ : Countable S := Set.countable_coe_iff.mpr hS_cnt
    let evalWord : List (S ⊕ S) → G := fun l ↦
      (l.map fun x ↦ Sum.elim (fun s : S ↦ s.1) (fun s : S ↦ (s.1)⁻¹) x).prod
    have hsub : (G0 : Set G) ⊆ Set.range evalWord := by
      intro g hg
      refine Subgroup.closure_induction (p := fun x _ ↦ x ∈ Set.range evalWord)
        (fun x hx ↦ ⟨[Sum.inl ⟨x, hx⟩], by simp [evalWord]⟩)
        ⟨[], by simp [evalWord]⟩
        (fun x y _ _ ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ ↦ ⟨l₁ ++ l₂, by simp [evalWord, hl₁, hl₂]⟩)
        (fun x _ ⟨l, hl⟩ ↦ ⟨l.reverse.map Sum.swap, by
          simp only [evalWord, List.map_map, List.map_reverse]
          rw [← hl, List.prod_inv_reverse, List.map_map]
          congr 2; apply List.map_congr_left; intro a _; cases a <;> simp⟩) hg
    exact Set.countable_coe_iff.mpr ((Set.countable_range evalWord).mono hsub)
  have hG0_dense : Dense (G0 : Set G) := hS_dense.mono Subgroup.subset_closure
  obtain ⟨u, hu_nn, hu_int, hu_norm, hu_supp⟩ := exists_approxIdentity μ
  have _ : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  have _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have _ : SecondCountableTopology (Lp ℂ 1 μ) := secondCountableTopology_Lp μ 1
  have _ : SecondCountableTopology (Lp ℂ 2 μ) := secondCountableTopology_Lp μ 2
  let embed : C_c(G, ℂ) → Lp ℂ 1 μ × Lp ℂ 2 μ := fun f ↦ (ccToL1 μ f, ccToL2 μ f)
  let R : Set (Lp ℂ 1 μ × Lp ℂ 2 μ) := Set.range embed
  have _ : TopologicalSpace.SeparableSpace R := inferInstance
  have hR_ne : Nonempty R := ⟨⟨embed 0, 0, rfl⟩⟩
  obtain ⟨rseq, hrseq_dense⟩ := TopologicalSpace.exists_dense_seq R
  choose fseq hfseq using fun n ↦ (rseq n).2
  let A0 : ℕ → C_c(G, ℂ) := fun n ↦ if n % 2 = 0 then u (n / 2) else fseq (n / 2)
  have hA0_even : ∀ n, A0 (2 * n) = u n := fun n ↦ by
    simp only [A0, Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_cancel_left n (by decide : 0 < 2)]
  have hA0_odd : ∀ n, A0 (2 * n + 1) = fseq n := fun n ↦ by
    simp only [A0]
    have hmod : (2 * n + 1) % 2 = 1 := by omega
    have hdiv : (2 * n + 1) / 2 = n := by omega
    simp only [hmod, one_ne_zero, ↓reduceIte, hdiv]
  have hA0_dense : ∀ (f : C_c(G, ℂ)), ∀ ε > 0,
      ∃ k : ℕ, (∫ g, ‖A0 k g - f g‖ ∂μ) < ε ∧ (∫ g, ‖A0 k g - f g‖ ^ 2 ∂μ) < ε := by
    intro f ε hε
    let δ : ℝ := min ε (Real.sqrt ε)
    have hδ_pos : 0 < δ := lt_min hε (Real.sqrt_pos.mpr hε)
    have hcl : (⟨embed f, f, rfl⟩ : R) ∈ closure (Set.range rseq) := hrseq_dense ⟨embed f, f, rfl⟩
    rw [Metric.mem_closure_iff] at hcl
    obtain ⟨y, ⟨n, rfl⟩, hdist⟩ := hcl δ hδ_pos
    refine ⟨2 * n + 1, ?_, ?_⟩
    · rw [hA0_odd n]
      have h1 : dist (ccToL1 μ (fseq n)) (ccToL1 μ f) < δ := by
        change dist (embed f) (rseq n) < δ at hdist
        rw [dist_comm, ← hfseq n] at hdist
        exact (le_max_left _ _).trans_lt hdist
      rw [dist_eq_norm, ← map_sub, norm_ccToL1] at h1
      exact h1.trans_le (min_le_left _ _)
    · rw [hA0_odd n]
      have h2 : dist (ccToL2 μ (fseq n)) (ccToL2 μ f) < δ := by
        change dist (embed f) (rseq n) < δ at hdist
        rw [dist_comm, ← hfseq n] at hdist
        exact (le_max_right _ _).trans_lt hdist
      rw [dist_eq_norm, ← map_sub] at h2
      have hsq : ‖ccToL2 μ (fseq n - f)‖ ^ 2 < ε := by
        have hlt : ‖ccToL2 μ (fseq n - f)‖ < Real.sqrt ε := h2.trans_le (min_le_right _ _)
        calc ‖ccToL2 μ (fseq n - f)‖ ^ 2 < (Real.sqrt ε) ^ 2 :=
              sq_lt_sq' (by linarith [norm_nonneg (ccToL2 μ (fseq n - f)), Real.sqrt_nonneg ε]) hlt
          _ = ε := Real.sq_sqrt hε.le
      rwa [norm_ccToL2_sq] at hsq
  choose ζ cApprox hζ_corner hcApprox_center hcApprox_dense using
    fun d ↦ exists_cyclic_cornerVector μ D huni d
  exact ⟨⟨G0, hG0_cnt, hG0_dense, u, hu_nn, hu_int, hu_norm, hu_supp,
    A0, hA0_even, hA0_dense, ζ, hζ_corner, cApprox, hcApprox_center, hcApprox_dense⟩⟩

end PlancherelFrameSection

end Plancherel

end TopologicalGroup

