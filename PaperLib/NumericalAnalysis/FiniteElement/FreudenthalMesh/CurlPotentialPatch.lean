module

public import PaperLib.NumericalAnalysis.FiniteElement.FreudenthalMesh.CurlPotential

/-!
# Vertex-Star Curl-Potential Submodules, Support Preservation, and Local-Basis Conjecture

Develops vertex-star localized curl-potential submodules and the 3D Pavarino–Arnold–Falk–Winther
kernel-decomposition bridge on uniform Freudenthal–Kuhn triangulations of $(0, 1)^3$:

1. **Vertex-star curl-potential submodules**: `freudenthalCurlPotentialVertexStarSubmodule` and
   `freudenthalCurlPotentialDirichletVertexStarSubmodule`, with exact curl support preservation
   (`sobolevH1CurlOpL_mem_vertexStar_of_mem_freudenthalCurlPotentialVertexStarSubmodule` and
   `exists_sobolevH1CurlOpL_mem_cg0VecVertexStar`).
2. **Local-basis predicates and Conjecture 2**: `FreudenthalCurlPotentialLocalBasisAt`,
   `FreudenthalCurlPotentialDirichletLocalBasisAt`, `freudenthalDivKernelSubmodule`,
   `FreudenthalDivKernelVertexStarDecompAt`, `FreudenthalDivKernelStableDecompAt`, and the open
   conjecture `FreudenthalCurlPotentialVertexStarConjecture`.
3. **PAFW 3D bridge, $N = 1$ base cases, and non-vacuity**:
   `freudenthalDivKernelVertexStarDecompAt_of_dirichletLocalBasis`, unconditional $N = 1$
   vertex-star spanning and sharp constant-$1$ kernel stability
   (`freudenthalCurlPotentialLocalBasisAt_one`, `freudenthalDivKernelVertexStarDecompAt_one`,
   `exists_stable_vertexStar_decomp_one`), and the rigid-rotation non-vacuity witness
   $(-x_1, x_0, 0) \in \Sigma_h^k$ (`exists_freudenthalCurlPotential_rotation_witness`).

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace FiniteElement

open MeasureTheory MvPolynomial Set Filter TopologicalSpace TauCeti TauCeti.PDE
open scoped ENNReal Gradient InnerProductSpace NNReal Topology

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

private theorem piLp3_ext {Y : Type*} {u v : PiLp 2 (fun _ : Fin 3 ↦ Y)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v :=
  PiLp.ext fun i ↦ by fin_cases i <;> assumption

section VertexStarCurlPotential

private def curlValToCGVec (N : ℕ) (hN : 1 ≤ N) (k : ℕ) :
    ↥(freudenthalCurlPotentialSubmodule N hN k) →ₗ[ℝ]
      ↥(freudenthalCGVecSubmodule 3 N hN (k + 1)) where
  toFun u := ⟨sobolevH1CurlValL u.1, (mem_freudenthalCurlPotentialSubmodule_iff.mp u.2).1⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- Vertex-star localized curl-potential submodule of $\Sigma_h^k$ consisting of potentials whose
continuous field representative vanishes outside `vertexStar ν`. -/
def freudenthalCurlPotentialVertexStarSubmodule (N : ℕ) (hN : 1 ≤ N) (k : ℕ)
    (ν : EuclideanSpace ℝ (Fin 3)) :
    Submodule ℝ ↥(freudenthalCurlPotentialSubmodule N hN k) :=
  (freudenthalCGVecVertexStarSubmodule 3 N hN (k + 1) ν).comap (curlValToCGVec N hN k)

@[simp, grind =]
theorem mem_freudenthalCurlPotentialVertexStarSubmodule_iff {N : ℕ} (hN : 1 ≤ N) {k : ℕ}
    {ν : EuclideanSpace ℝ (Fin 3)} {u : ↥(freudenthalCurlPotentialSubmodule N hN k)} :
    u ∈ freudenthalCurlPotentialVertexStarSubmodule N hN k ν ↔
      (⟨sobolevH1CurlValL u.1,
        (mem_freudenthalCurlPotentialSubmodule_iff.mp u.2).1⟩ :
        ↥(freudenthalCGVecSubmodule 3 N hN (k + 1))) ∈
      freudenthalCGVecVertexStarSubmodule 3 N hN (k + 1) ν := by rfl

attribute [local irreducible] freudenthalCurlPotentialVertexStarSubmodule

private def curlDirichletValToCGVec (N : ℕ) (hN : 1 ≤ N) (k : ℕ) :
    ↥(freudenthalCurlPotentialDirichletSubmodule N hN k) →ₗ[ℝ]
      ↥(freudenthalCGVecSubmodule 3 N hN (k + 1)) where
  toFun u :=
    ⟨sobolevH1CurlValL u.1,
      (mem_freudenthalCurlPotentialSubmodule_iff.mp
        (freudenthalCurlPotentialDirichletSubmodule_le N hN k u.2)).1⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- Vertex-star localized Dirichlet curl-potential submodule of $\Sigma_{h,0}^k$. -/
def freudenthalCurlPotentialDirichletVertexStarSubmodule (N : ℕ) (hN : 1 ≤ N) (k : ℕ)
    (ν : EuclideanSpace ℝ (Fin 3)) :
    Submodule ℝ ↥(freudenthalCurlPotentialDirichletSubmodule N hN k) :=
  (freudenthalCGVecVertexStarSubmodule 3 N hN (k + 1) ν).comap
    (curlDirichletValToCGVec N hN k)

@[simp, grind =]
theorem mem_freudenthalCurlPotentialDirichletVertexStarSubmodule_iff {N : ℕ} (hN : 1 ≤ N) {k : ℕ}
    {ν : EuclideanSpace ℝ (Fin 3)} {u : ↥(freudenthalCurlPotentialDirichletSubmodule N hN k)} :
    u ∈ freudenthalCurlPotentialDirichletVertexStarSubmodule N hN k ν ↔
      (⟨sobolevH1CurlValL u.1,
        (mem_freudenthalCurlPotentialSubmodule_iff.mp
          (freudenthalCurlPotentialDirichletSubmodule_le N hN k u.2)).1⟩ :
        ↥(freudenthalCGVecSubmodule 3 N hN (k + 1))) ∈
      freudenthalCGVecVertexStarSubmodule 3 N hN (k + 1) ν := by rfl

attribute [local irreducible] freudenthalCurlPotentialDirichletVertexStarSubmodule

private lemma lp_sub_ae_zero_of_compl {N : ℕ} (hN : 1 ≤ N) {ν : Euc 3}
    {f g h : Lp ℝ 2 (volume.restrict (unitCubeOpen 3))}
    (heq : f = g - h)
    (hg : ∀ᵐ x ∂volume.restrict (unitCubeOpen 3),
      x ∉ (freudenthalSimplicialComplex 3 N hN).vertexStar ν → g x = 0)
    (hh : ∀ᵐ x ∂volume.restrict (unitCubeOpen 3),
      x ∉ (freudenthalSimplicialComplex 3 N hN).vertexStar ν → h x = 0) :
    ∀ᵐ x ∂volume.restrict (unitCubeOpen 3),
      x ∉ (freudenthalSimplicialComplex 3 N hN).vertexStar ν → f x = 0 := by
  subst heq
  filter_upwards [Lp.coeFn_sub g h, hg, hh] with x hsub hgx hhx hnot
  calc ((g - h : Lp ℝ 2 (volume.restrict (unitCubeOpen 3))) : Euc 3 → ℝ) x
      = g x - h x := by rw [hsub, Pi.sub_apply]
    _ = 0 - 0 := by rw [hgx hnot, hhx hnot]
    _ = 0 := sub_zero 0

private lemma ae_curlOp_eq_zero_of_vertexStar {N : ℕ} (hN : 1 ≤ N) (k : ℕ) {ν : Euc 3}
    (u : ↥(freudenthalCurlPotentialSubmodule N hN k))
    (hu : (⟨sobolevH1CurlValL u.1, (mem_freudenthalCurlPotentialSubmodule_iff.mp u.2).1⟩ :
      ↥(freudenthalCGVecSubmodule 3 N hN (k + 1))) ∈
      freudenthalCGVecVertexStarSubmodule 3 N hN (k + 1) ν)
    (r : Fin 3) :
    ∀ᵐ x ∂volume.restrict (unitCubeOpen 3),
      x ∉ (freudenthalSimplicialComplex 3 N hN).vertexStar ν →
        W1p.value (sobolevH1CurlOpL u.1 r) x = 0 := by
  have hu_comp := (mem_freudenthalCGVecVertexStarSubmodule_iff_forall hN).mp hu
  have hpd (a b : Fin 3) : ∀ᵐ x ∂volume.restrict (unitCubeOpen 3),
      x ∉ (freudenthalSimplicialComplex 3 N hN).vertexStar ν →
        w1pPartialDerivL (Ω := unitCubeOpens 3) a (sobolevH1CurlValL u.1 b) x = 0 :=
    ae_w1pPartialDerivL_eq_zero_of_mem_freudenthalScalarCGVertexStarSubmodule hN (hu_comp b) a
  have hval (i : Fin 3) : W1p.value (sobolevH1CurlOpL u.1 i) =
      (sobolevCurlL (sobolevH1CurlValL u.1)) i :=
    (sobolevH1VecValueL_apply (sobolevH1CurlOpL u.1) i).symm.trans
      (congrArg (fun z ↦ z i) (sobolevH1VecValueL_sobolevH1CurlOpL u.1))
  rcases r with ⟨r, hr⟩
  match r, hr with
  | 0, _ =>
    exact lp_sub_ae_zero_of_compl hN ((hval 0).trans (sobolevCurlL_apply_zero _))
      (hpd 1 2) (hpd 2 1)
  | 1, _ =>
    exact lp_sub_ae_zero_of_compl hN ((hval 1).trans (sobolevCurlL_apply_one _))
      (hpd 2 0) (hpd 0 2)
  | 2, _ =>
    exact lp_sub_ae_zero_of_compl hN ((hval 2).trans (sobolevCurlL_apply_two _))
      (hpd 0 1) (hpd 1 0)

private lemma eq_zero_of_ae_zero_compl_vertexStar {N : ℕ} (hN : 1 ≤ N) {ν : Euc 3}
    {g : Euc 3 → ℝ} (hg_cont : ContinuousOn g (unitCubeClosed 3))
    (h_ae : ∀ᵐ x ∂volume.restrict (unitCubeOpen 3),
      x ∉ (freudenthalSimplicialComplex 3 N hN).vertexStar ν → g x = 0) :
    ∀ x : unitCubeClosed 3,
      x.1 ∉ (freudenthalSimplicialComplex 3 N hN).vertexStar ν → g x.1 = 0 := by
  let U : Set (Euc 3) := unitCubeOpen 3 ∩ ((freudenthalSimplicialComplex 3 N hN).vertexStar ν)ᶜ
  have hU_open : IsOpen U := (isOpen_unitCubeOpen 3).inter
    (isClosed_vertexStar_freudenthalSimplicialComplex 3 N hN ν).isOpen_compl
  have hg_ae_U : g =ᵐ[volume.restrict U] (0 : Euc 3 → ℝ) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left h_ae,
      ae_restrict_mem hU_open.measurableSet] with x hxw hxU
    exact hxw hxU.2
  have hg_eq_U : Set.EqOn g (0 : Euc 3 → ℝ) U :=
    MeasureTheory.Measure.eqOn_open_of_ae_eq hg_ae_U hU_open
      (hg_cont.mono (Set.inter_subset_left.trans (unitCubeOpen_subset_unitCubeClosed 3)))
      continuousOn_const
  intro ⟨x, hx_cl⟩ hnot
  have hx_mem_closure : x ∈ closure U := by
    have hx_cl_op : x ∈ closure (unitCubeOpen 3) := by rwa [closure_unitCubeOpen 3]
    rw [Metric.mem_closure_iff] at hx_cl_op ⊢
    have hV_open : IsOpen ((freudenthalSimplicialComplex 3 N hN).vertexStar ν)ᶜ :=
      (isClosed_vertexStar_freudenthalSimplicialComplex 3 N hN ν).isOpen_compl
    rcases Metric.isOpen_iff.mp hV_open x hnot with ⟨δ, hδ, hball⟩
    intro ε hε
    rcases hx_cl_op (min ε δ) (lt_min hε hδ) with ⟨y, hy_op, hy_dist⟩
    refine ⟨y, ⟨hy_op, hball ?_⟩, hy_dist.trans_le (min_le_left _ _)⟩
    rw [Metric.mem_ball, dist_comm]
    exact hy_dist.trans_le (min_le_right _ _)
  have hseq : ∀ ε > 0, ∃ y : unitCubeClosed 3, g y.1 = 0 ∧ dist x y.1 < ε := fun ε hε ↦ by
    rcases Metric.mem_closure_iff.mp hx_mem_closure ε hε with ⟨y, hyU, hyd⟩
    exact ⟨⟨y, unitCubeOpen_subset_unitCubeClosed 3 hyU.1⟩, hg_eq_U hyU, hyd⟩
  by_contra hne
  have hcont_at : ContinuousWithinAt g (unitCubeClosed 3) x := hg_cont x hx_cl
  rcases Metric.continuousWithinAt_iff.mp hcont_at (|g x| / 2)
    (half_pos (abs_pos.mpr hne)) with ⟨δ, hδ, hball⟩
  rcases hseq δ hδ with ⟨y, hgy, hyd⟩
  have hlt := hball y.2 (by rwa [dist_comm])
  rw [hgy, Real.dist_eq, zero_sub, abs_neg] at hlt
  linarith [abs_pos.mpr hne]

private lemma mem_scalarCGVertexStar_of_ae_zero {N : ℕ} (hN : 1 ≤ N) {k : ℕ} {ν : Euc 3}
    (wr : ↥(freudenthalScalarCGSubmodule 3 N hN k))
    (hwr_ae : ∀ᵐ x ∂volume.restrict (unitCubeOpen 3),
      x ∉ (freudenthalSimplicialComplex 3 N hN).vertexStar ν → W1p.value wr.1 x = 0) :
    wr ∈ freudenthalScalarCGVertexStarSubmodule 3 N hN k ν := by
  rw [mem_freudenthalScalarCGVertexStarSubmodule_iff hN]
  rcases mem_freudenthalScalarCGSubmodule_iff.mp wr.2 with ⟨g, hg_cg, hg_ae⟩
  have hg_ae_zero : ∀ᵐ x ∂volume.restrict (unitCubeOpen 3),
      x ∉ (freudenthalSimplicialComplex 3 N hN).vertexStar ν → g x = 0 := by
    filter_upwards [hg_ae, hwr_ae] with x hxg hxw hnot
    exact hxg.symm.trans (hxw hnot)
  have hg_zero := eq_zero_of_ae_zero_compl_vertexStar hN hg_cg.continuousOn hg_ae_zero
  intro x hnot
  rw [freudenthalScalarCGRep_apply_of_ae_eq wr hg_cg.continuousOn hg_ae x]
  exact hg_zero x hnot

/-- **Vertex-star curl support preservation**: if $u \in \Sigma_h^k$ has field representative
supported in `vertexStar ν`, then its lifted curl `sobolevH1CurlOpL u ∈ [CG_k]^3` is also
supported in `vertexStar ν`. -/
theorem sobolevH1CurlOpL_mem_vertexStar_of_mem_freudenthalCurlPotentialVertexStarSubmodule
    {N : ℕ} (hN : 1 ≤ N) {k : ℕ} {ν : EuclideanSpace ℝ (Fin 3)}
    {u : ↥(freudenthalCurlPotentialSubmodule N hN k)}
    (hu : u ∈ freudenthalCurlPotentialVertexStarSubmodule N hN k ν) :
    (⟨sobolevH1CurlOpL u.1, (mem_freudenthalCurlPotentialSubmodule_iff.mp u.2).2⟩ :
      ↥(freudenthalCGVecSubmodule 3 N hN k)) ∈
      freudenthalCGVecVertexStarSubmodule 3 N hN k ν := by
  have hu' := (mem_freudenthalCurlPotentialVertexStarSubmodule_iff hN).mp hu
  refine (mem_freudenthalCGVecVertexStarSubmodule_iff_forall hN).mpr fun r ↦ ?_
  exact mem_scalarCGVertexStar_of_ae_zero hN
    ⟨sobolevH1CurlOpL u.1 r,
      mem_freudenthalCGVecSubmodule_iff.mp (mem_freudenthalCurlPotentialSubmodule_iff.mp u.2).2 r⟩
    (ae_curlOp_eq_zero_of_vertexStar hN k u hu' r)

/-- Dirichlet variant of curl support preservation: if $u \in \Sigma_{h,0}^k$ is supported in
`vertexStar ν`, then its lifted divergence-free velocity in $[CG_{k,0}]^3$ is supported in
`vertexStar ν`. -/
theorem exists_sobolevH1CurlOpL_mem_cg0VecVertexStar {N : ℕ} (hN : 1 ≤ N) {k : ℕ}
    {ν : EuclideanSpace ℝ (Fin 3)} {u : ↥(freudenthalCurlPotentialDirichletSubmodule N hN k)}
    (hu : u ∈ freudenthalCurlPotentialDirichletVertexStarSubmodule N hN k ν) :
    ∃ v : ↥(freudenthalCG0VecSubmodule 3 N hN k),
      sobolevH10VecInclL v.1 = sobolevH1CurlOpL u.1 ∧
      sobolevDivH10L v.1 = 0 ∧
      v ∈ freudenthalCG0VecVertexStarSubmodule 3 N hN k ν := by
  have hex := existsUnique_sobolevH1CurlOpL_mem_freudenthalCG0Vec_ker_div hN k u.2
  obtain ⟨v, ⟨hveq, hdiv⟩, -⟩ := hex
  have hu' : (⟨u.1, freudenthalCurlPotentialDirichletSubmodule_le N hN k u.2⟩ :
      ↥(freudenthalCurlPotentialSubmodule N hN k)) ∈
      freudenthalCurlPotentialVertexStarSubmodule N hN k ν :=
    (mem_freudenthalCurlPotentialVertexStarSubmodule_iff hN).mpr
      ((mem_freudenthalCurlPotentialDirichletVertexStarSubmodule_iff hN).mp hu)
  have hcurl_vs :=
    sobolevH1CurlOpL_mem_vertexStar_of_mem_freudenthalCurlPotentialVertexStarSubmodule hN hu'
  refine ⟨v, hveq, hdiv, (mem_freudenthalCG0VecVertexStarSubmodule_iff hN).mpr fun x hx ↦ ?_⟩
  rw [freudenthalCG0VecRep_apply]
  have hsub : (⟨sobolevH10VecInclL v.1, sobolevH10VecInclL_mem_freudenthalCGVecSubmodule v.2⟩ :
      ↥(freudenthalCGVecSubmodule 3 N hN k)) =
    ⟨sobolevH1CurlOpL u.1,
      (mem_freudenthalCurlPotentialSubmodule_iff.mp
        (freudenthalCurlPotentialDirichletSubmodule_le N hN k u.2)).2⟩ := Subtype.ext hveq
  rw [hsub]
  exact (mem_freudenthalCGVecVertexStarSubmodule_iff hN).mp hcurl_vs x hx

/-- Predicate asserting that the 3D discrete curl-potential space $\Sigma_h^k$ on the $N \times N
\times N$ Freudenthal mesh is spanned by its vertex-star localized submodules (i.e., admits a
vertex-star local basis). -/
def FreudenthalCurlPotentialLocalBasisAt (N : ℕ) (hN : 1 ≤ N) (k : ℕ) : Prop :=
  ⨆ ν ∈ cubeGridFinset 3 N,
    freudenthalCurlPotentialVertexStarSubmodule N hN k (freudenthalGridPoint 3 N ν) = ⊤

theorem freudenthalCurlPotentialLocalBasisAt_def (N : ℕ) (hN : 1 ≤ N) (k : ℕ) :
    FreudenthalCurlPotentialLocalBasisAt N hN k ↔
      ⨆ ν ∈ cubeGridFinset 3 N, freudenthalCurlPotentialVertexStarSubmodule N hN k
        (freudenthalGridPoint 3 N ν) = ⊤ := by rfl

@[simp, grind =]
theorem freudenthalCurlPotentialLocalBasisAt_iff {N : ℕ} {hN : 1 ≤ N} {k : ℕ} :
    FreudenthalCurlPotentialLocalBasisAt N hN k ↔
      ⨆ ν ∈ cubeGridFinset 3 N, freudenthalCurlPotentialVertexStarSubmodule N hN k
        (freudenthalGridPoint 3 N ν) = ⊤ := by rfl

/-- Predicate asserting that the 3D Dirichlet curl-potential space $\Sigma_{h,0}^k$ surjects onto
the discrete divergence-free velocity kernel $[CG_{k,0}]^3 \cap \ker(\mathrm{div})$ and is spanned
by its vertex-star localized submodules. -/
def FreudenthalCurlPotentialDirichletLocalBasisAt (N : ℕ) (hN : 1 ≤ N) (k : ℕ) : Prop :=
  (∀ v : ↥(freudenthalCG0VecSubmodule 3 N hN k), sobolevDivH10L v.1 = 0 →
    ∃ u ∈ freudenthalCurlPotentialDirichletSubmodule N hN k,
      sobolevH1CurlOpL u = sobolevH10VecInclL v.1) ∧
  ⨆ ν ∈ cubeGridFinset 3 N,
    freudenthalCurlPotentialDirichletVertexStarSubmodule N hN k (freudenthalGridPoint 3 N ν) = ⊤

theorem freudenthalCurlPotentialDirichletLocalBasisAt_def (N : ℕ) (hN : 1 ≤ N) (k : ℕ) :
    FreudenthalCurlPotentialDirichletLocalBasisAt N hN k ↔
      (∀ v : ↥(freudenthalCG0VecSubmodule 3 N hN k), sobolevDivH10L v.1 = 0 →
        ∃ u ∈ freudenthalCurlPotentialDirichletSubmodule N hN k,
          sobolevH1CurlOpL u = sobolevH10VecInclL v.1) ∧
      ⨆ ν ∈ cubeGridFinset 3 N,
        freudenthalCurlPotentialDirichletVertexStarSubmodule N hN k (freudenthalGridPoint 3 N ν) =
          ⊤ := by rfl

@[simp, grind =]
theorem freudenthalCurlPotentialDirichletLocalBasisAt_iff {N : ℕ} {hN : 1 ≤ N} {k : ℕ} :
    FreudenthalCurlPotentialDirichletLocalBasisAt N hN k ↔
      (∀ v : ↥(freudenthalCG0VecSubmodule 3 N hN k), sobolevDivH10L v.1 = 0 →
        ∃ u ∈ freudenthalCurlPotentialDirichletSubmodule N hN k,
          sobolevH1CurlOpL u = sobolevH10VecInclL v.1) ∧
      ⨆ ν ∈ cubeGridFinset 3 N,
        freudenthalCurlPotentialDirichletVertexStarSubmodule N hN k (freudenthalGridPoint 3 N ν) =
          ⊤ := by rfl

/-- Divergence-free kernel submodule $\mathcal{N}_h = \{v \in [CG_{k,0}]^d : \mathrm{div}\, v = 0\}$
inside `↥(freudenthalCG0VecSubmodule d N hN k)`. -/
def freudenthalDivKernelSubmodule (d N : ℕ) (hN : 1 ≤ N) (k : ℕ) :
    Submodule ℝ ↥(freudenthalCG0VecSubmodule d N hN k) :=
  ((sobolevDivH10L (Ω := unitCubeOpens d)).comp
    (freudenthalCG0VecSubmodule d N hN k).subtypeL).ker

@[simp, grind =]
theorem mem_freudenthalDivKernelSubmodule_iff {d N : ℕ} {hN : 1 ≤ N} {k : ℕ}
    {v : ↥(freudenthalCG0VecSubmodule d N hN k)} :
    v ∈ freudenthalDivKernelSubmodule d N hN k ↔ sobolevDivH10L v.1 = 0 := by
  change ((sobolevDivH10L (Ω := unitCubeOpens d)).comp
    (freudenthalCG0VecSubmodule d N hN k).subtypeL) v = 0 ↔ _
  rfl

attribute [local irreducible] freudenthalDivKernelSubmodule

/-- Assumption `(A1)` (vertex-star kernel decomposition) for the discrete divergence-free velocity
kernel $\mathcal{N}_h$ on the $(d, N, k)$ Freudenthal mesh:
$\mathcal{N}_h = \sum_{\nu} (\mathcal{N}_h \cap V_\nu)$. -/
def FreudenthalDivKernelVertexStarDecompAt (d N : ℕ) (hN : 1 ≤ N) (k : ℕ) : Prop :=
  freudenthalDivKernelSubmodule d N hN k ≤
    ⨆ ν ∈ cubeGridFinset d N,
      freudenthalDivKernelSubmodule d N hN k ⊓
        freudenthalCG0VecVertexStarSubmodule d N hN k (freudenthalGridPoint d N ν)

theorem freudenthalDivKernelVertexStarDecompAt_def (d N : ℕ) (hN : 1 ≤ N) (k : ℕ) :
    FreudenthalDivKernelVertexStarDecompAt d N hN k ↔
      freudenthalDivKernelSubmodule d N hN k ≤
        ⨆ ν ∈ cubeGridFinset d N,
          freudenthalDivKernelSubmodule d N hN k ⊓
            freudenthalCG0VecVertexStarSubmodule d N hN k (freudenthalGridPoint d N ν) := by rfl

@[simp, grind =]
theorem freudenthalDivKernelVertexStarDecompAt_iff {d N : ℕ} {hN : 1 ≤ N} {k : ℕ} :
    FreudenthalDivKernelVertexStarDecompAt d N hN k ↔
      freudenthalDivKernelSubmodule d N hN k ≤
        ⨆ ν ∈ cubeGridFinset d N,
          freudenthalDivKernelSubmodule d N hN k ⊓
            freudenthalCG0VecVertexStarSubmodule d N hN k (freudenthalGridPoint d N ν) := by rfl

/-- Uniformly stable vertex-star kernel decomposition predicate at dimension $d$ and degree $k$:
there exists a mesh-independent constant $C > 0$ such that every divergence-free
$v \in [CG_{k,0}]^d$ decomposes into vertex-star divergence-free pieces $v_\nu$ with
$\sum_\nu \|\nabla v_\nu\|^2 \le C \|\nabla v\|^2$. -/
def FreudenthalDivKernelStableDecompAt (d k : ℕ) : Prop :=
  ∃ C > 0, ∀ (N : ℕ) (hN : 1 ≤ N) (v : ↥(freudenthalCG0VecSubmodule d N hN k)),
    sobolevDivH10L v.1 = 0 →
      ∃ w : ↥(cubeGridFinset d N) → ↥(freudenthalCG0VecSubmodule d N hN k),
        (∀ ν, sobolevDivH10L (w ν).1 = 0 ∧
          w ν ∈ freudenthalCG0VecVertexStarSubmodule d N hN k (freudenthalGridPoint d N ν.1)) ∧
        (∑ ν, w ν) = v ∧
        ∑ ν, ‖sobolevGradL (sobolevH10VecInclL (w ν).1)‖ ^ 2 ≤
          C * ‖sobolevGradL (sobolevH10VecInclL v.1)‖ ^ 2

theorem freudenthalDivKernelStableDecompAt_def (d k : ℕ) :
    FreudenthalDivKernelStableDecompAt d k ↔
      ∃ C > 0, ∀ (N : ℕ) (hN : 1 ≤ N) (v : ↥(freudenthalCG0VecSubmodule d N hN k)),
        sobolevDivH10L v.1 = 0 →
          ∃ w : ↥(cubeGridFinset d N) → ↥(freudenthalCG0VecSubmodule d N hN k),
            (∀ ν, sobolevDivH10L (w ν).1 = 0 ∧
              w ν ∈ freudenthalCG0VecVertexStarSubmodule d N hN k (freudenthalGridPoint d N ν.1)) ∧
            (∑ ν, w ν) = v ∧
            ∑ ν, ‖sobolevGradL (sobolevH10VecInclL (w ν).1)‖ ^ 2 ≤
              C * ‖sobolevGradL (sobolevH10VecInclL v.1)‖ ^ 2 := by rfl

@[simp, grind =]
theorem freudenthalDivKernelStableDecompAt_iff {d k : ℕ} :
    FreudenthalDivKernelStableDecompAt d k ↔
      ∃ C > 0, ∀ (N : ℕ) (hN : 1 ≤ N) (v : ↥(freudenthalCG0VecSubmodule d N hN k)),
        sobolevDivH10L v.1 = 0 →
          ∃ w : ↥(cubeGridFinset d N) → ↥(freudenthalCG0VecSubmodule d N hN k),
            (∀ ν, sobolevDivH10L (w ν).1 = 0 ∧
              w ν ∈ freudenthalCG0VecVertexStarSubmodule d N hN k (freudenthalGridPoint d N ν.1)) ∧
            (∑ ν, w ν) = v ∧
            ∑ ν, ‖sobolevGradL (sobolevH10VecInclL (w ν).1)‖ ^ 2 ≤
              C * ‖sobolevGradL (sobolevH10VecInclL v.1)‖ ^ 2 := by rfl

/-- **Open Conjecture (Vertex-Star Local Basis for 3D Freudenthal Curl Potentials)**: for every
polynomial degree $k \ge 5$ and every resolution $N \ge 1$ of the 3D Freudenthal mesh, the discrete
curl-potential space $\Sigma_h^k$ admits a local basis supported on the stars of vertices. -/
def FreudenthalCurlPotentialVertexStarConjecture : Prop :=
  ∀ (k : ℕ), 5 ≤ k → ∀ (N : ℕ) (hN : 1 ≤ N), FreudenthalCurlPotentialLocalBasisAt N hN k

theorem freudenthalCurlPotentialVertexStarConjecture_def :
    FreudenthalCurlPotentialVertexStarConjecture ↔ ∀ (k : ℕ), 5 ≤ k →
      ∀ (N : ℕ) (hN : 1 ≤ N), FreudenthalCurlPotentialLocalBasisAt N hN k := by rfl

@[simp, grind =]
theorem freudenthalCurlPotentialVertexStarConjecture_iff :
    FreudenthalCurlPotentialVertexStarConjecture ↔ ∀ (k : ℕ), 5 ≤ k →
      ∀ (N : ℕ) (hN : 1 ≤ N), FreudenthalCurlPotentialLocalBasisAt N hN k := by rfl

section PAFWAndBaseCases

private lemma cg0Vec_eq_of_incl_eq {N : ℕ} {hN : 1 ≤ N} {k : ℕ}
    {y₁ y₂ : ↥(freudenthalCG0VecSubmodule 3 N hN k)}
    (h : sobolevH10VecInclL y₁.1 = sobolevH10VecInclL y₂.1) : y₁ = y₂ :=
  Subtype.ext <| PiLp.ext fun r ↦ Subtype.ext <| by
    have hr := congrArg (fun f : SobolevH1Vec (unitCubeOpens 3) ↦ f r) h
    simpa only [sobolevH10VecInclL_apply] using hr

private lemma mem_target_of_rel_span {ι M N W : Type*}
    [AddCommMonoid M] [Module ℝ M]
    (I : Finset ι) (S : ι → Submodule ℝ M) (Q : N → Prop)
    (z0 : N) (zadd : N → N → N) (zsmul : ℝ → N → N)
    (hQ0 : Q z0) (hQadd : ∀ a b, Q a → Q b → Q (zadd a b))
    (hQsmul : ∀ (c : ℝ) a, Q a → Q (zsmul c a))
    (f : M → W) (g : N → W)
    (hrel0 : g z0 = f 0)
    (hrel_add : ∀ x₁ x₂ y₁ y₂, g y₁ = f x₁ → g y₂ = f x₂ → g (zadd y₁ y₂) = f (x₁ + x₂))
    (hrel_smul : ∀ (c : ℝ) x y, g y = f x → g (zsmul c y) = f (c • x))
    (hg_inj : Function.Injective g) (hspan : ⨆ i ∈ I, S i = ⊤)
    (hgen : ∀ i ∈ I, ∀ u ∈ S i, ∃ v : N, Q v ∧ g v = f u)
    {u : M} {v : N} (huv : f u = g v) : Q v := by
  let P : Submodule ℝ M :=
    { carrier := {x | ∃ w : N, Q w ∧ g w = f x}
      add_mem' := fun ⟨w₁, hw₁, h1⟩ ⟨w₂, hw₂, h2⟩ ↦
        ⟨zadd w₁ w₂, hQadd _ _ hw₁ hw₂, hrel_add _ _ _ _ h1 h2⟩
      zero_mem' := ⟨z0, hQ0, hrel0⟩
      smul_mem' := fun c _ ⟨w, hw, h⟩ ↦ ⟨zsmul c w, hQsmul c _ hw, hrel_smul c _ _ h⟩ }
  have htop : (⊤ : Submodule ℝ M) ≤ P := by
    rw [← hspan]
    exact iSup₂_le fun i hi x hx ↦ hgen i hi x hx
  exact (htop (Submodule.mem_top (x := u))).elim fun w ⟨hw, hgw⟩ ↦ hg_inj (hgw.trans huv) ▸ hw

private lemma curlDirichlet_rel_zero {N : ℕ} {hN : 1 ≤ N} {k : ℕ} :
    sobolevH10VecInclL ((0 : ↥(freudenthalCG0VecSubmodule 3 N hN k)).1) =
      sobolevH1CurlOpL ((0 : ↥(freudenthalCurlPotentialDirichletSubmodule N hN k)).1) :=
  ((congrArg sobolevH10VecInclL Submodule.coe_zero).trans sobolevH10VecInclL.map_zero).trans
    ((congrArg sobolevH1CurlOpL Submodule.coe_zero).trans sobolevH1CurlOpL.map_zero).symm

private lemma curlDirichlet_rel_add {N : ℕ} {hN : 1 ≤ N} {k : ℕ}
    (x₁ x₂ : ↥(freudenthalCurlPotentialDirichletSubmodule N hN k))
    (y₁ y₂ : ↥(freudenthalCG0VecSubmodule 3 N hN k))
    (h1 : sobolevH10VecInclL y₁.1 = sobolevH1CurlOpL x₁.1)
    (h2 : sobolevH10VecInclL y₂.1 = sobolevH1CurlOpL x₂.1) :
    sobolevH10VecInclL (y₁ + y₂).1 = sobolevH1CurlOpL (x₁ + x₂).1 :=
  ((congrArg sobolevH10VecInclL (Submodule.coe_add y₁ y₂)).trans
    ((sobolevH10VecInclL.map_add y₁.1 y₂.1).trans (congrArg₂ (· + ·) h1 h2))).trans
    ((congrArg sobolevH1CurlOpL (Submodule.coe_add x₁ x₂)).trans
      (sobolevH1CurlOpL.map_add x₁.1 x₂.1)).symm

private lemma curlDirichlet_rel_smul {N : ℕ} {hN : 1 ≤ N} {k : ℕ} (c : ℝ)
    (x : ↥(freudenthalCurlPotentialDirichletSubmodule N hN k))
    (y : ↥(freudenthalCG0VecSubmodule 3 N hN k))
    (h : sobolevH10VecInclL y.1 = sobolevH1CurlOpL x.1) :
    sobolevH10VecInclL (c • y).1 = sobolevH1CurlOpL (c • x).1 :=
  ((congrArg sobolevH10VecInclL (Submodule.coe_smul c y)).trans
    ((sobolevH10VecInclL.map_smul c y.1).trans (congrArg (c • ·) h))).trans
    ((congrArg sobolevH1CurlOpL (Submodule.coe_smul c x)).trans
      (sobolevH1CurlOpL.map_smul c x.1)).symm

private def inDivKernelVertexStarSpan (d N : ℕ) (hN : 1 ≤ N) (k : ℕ)
    (v : ↥(freudenthalCG0VecSubmodule d N hN k)) : Prop :=
  v ∈ ⨆ μ ∈ cubeGridFinset d N,
    freudenthalDivKernelSubmodule d N hN k ⊓
      freudenthalCG0VecVertexStarSubmodule d N hN k (freudenthalGridPoint d N μ)

private lemma inDivKernelVertexStarSpan_zero (d N : ℕ) (hN : 1 ≤ N) (k : ℕ) :
    inDivKernelVertexStarSpan d N hN k 0 :=
  Submodule.zero_mem _

private lemma inDivKernelVertexStarSpan_add (d N : ℕ) (hN : 1 ≤ N) (k : ℕ)
    (a b : ↥(freudenthalCG0VecSubmodule d N hN k))
    (ha : inDivKernelVertexStarSpan d N hN k a) (hb : inDivKernelVertexStarSpan d N hN k b) :
    inDivKernelVertexStarSpan d N hN k (a + b) :=
  Submodule.add_mem _ ha hb

private lemma inDivKernelVertexStarSpan_smul (d N : ℕ) (hN : 1 ≤ N) (k : ℕ) (c : ℝ)
    (a : ↥(freudenthalCG0VecSubmodule d N hN k))
    (ha : inDivKernelVertexStarSpan d N hN k a) :
    inDivKernelVertexStarSpan d N hN k (c • a) :=
  Submodule.smul_mem _ c ha

private lemma freudenthalDivKernelVertexStarDecompAt_of_inSpan {d N k : ℕ} {hN : 1 ≤ N}
    (h : ∀ v : ↥(freudenthalCG0VecSubmodule d N hN k),
      sobolevDivH10L v.1 = 0 → inDivKernelVertexStarSpan d N hN k v) :
    FreudenthalDivKernelVertexStarDecompAt d N hN k :=
  fun v hv ↦ h v (mem_freudenthalDivKernelSubmodule_iff.mp hv)

private lemma mem_inDivKernelVertexStarSpan {d N k : ℕ} {hN : 1 ≤ N}
    {ν : Fin d → ℤ} (hν : ν ∈ cubeGridFinset d N)
    (z : ↥(freudenthalCG0VecSubmodule d N hN k))
    (hzvs : z ∈ freudenthalCG0VecVertexStarSubmodule d N hN k (freudenthalGridPoint d N ν))
    (hzdiv : sobolevDivH10L z.1 = 0) :
    inDivKernelVertexStarSpan d N hN k z :=
  Submodule.mem_iSup_of_mem ν (Submodule.mem_iSup_of_mem hν
    ⟨mem_freudenthalDivKernelSubmodule_iff.mpr hzdiv, hzvs⟩)

private lemma curlDirichlet_vertexStar_gen {N : ℕ} (hN : 1 ≤ N) (k : ℕ)
    (ν : Fin 3 → ℤ) (hν : ν ∈ cubeGridFinset 3 N)
    (x : ↥(freudenthalCurlPotentialDirichletSubmodule N hN k))
    (hx : x ∈ freudenthalCurlPotentialDirichletVertexStarSubmodule N hN k
      (freudenthalGridPoint 3 N ν)) :
    ∃ z : ↥(freudenthalCG0VecSubmodule 3 N hN k),
      inDivKernelVertexStarSpan 3 N hN k z ∧
        sobolevH10VecInclL z.1 = sobolevH1CurlOpL x.1 := by
  have h1 :=
    @exists_sobolevH1CurlOpL_mem_cg0VecVertexStar N hN k (freudenthalGridPoint 3 N ν) x hx
  rcases h1 with ⟨z, hzeq, hzdiv, hzvs⟩
  have h2 := @mem_inDivKernelVertexStarSpan 3 N k hN ν hν z hzvs hzdiv
  exact ⟨z, h2, hzeq⟩

/-- **PAFW bridge in 3D**: a vertex-star local basis for the Dirichlet curl-potential space
$\Sigma_{h,0}^k$ implies Assumption `(A1)` (`FreudenthalDivKernelVertexStarDecompAt 3 N hN k`)
for the discrete divergence-free velocity kernel $[CG_{k,0}]^3 \cap \ker(\mathrm{div})$. -/
theorem freudenthalDivKernelVertexStarDecompAt_of_dirichletLocalBasis {N : ℕ} (hN : 1 ≤ N) (k : ℕ)
    (hbasis : FreudenthalCurlPotentialDirichletLocalBasisAt N hN k) :
    FreudenthalDivKernelVertexStarDecompAt 3 N hN k := by
  obtain ⟨hsurj, hspan⟩ := (@freudenthalCurlPotentialDirichletLocalBasisAt_iff N hN k).mp hbasis
  refine @freudenthalDivKernelVertexStarDecompAt_of_inSpan 3 N k hN fun v hv ↦ ?_
  obtain ⟨u, hu_mem, hu_eq⟩ := hsurj v hv
  exact @mem_target_of_rel_span (Fin 3 → ℤ)
    ↥(freudenthalCurlPotentialDirichletSubmodule N hN k)
    ↥(freudenthalCG0VecSubmodule 3 N hN k)
    (SobolevH1Vec (unitCubeOpens 3)) _ _
    (cubeGridFinset 3 N)
    (fun ν ↦ freudenthalCurlPotentialDirichletVertexStarSubmodule N hN k
      (freudenthalGridPoint 3 N ν))
    (inDivKernelVertexStarSpan 3 N hN k)
    0 (· + ·) (· • ·)
    (inDivKernelVertexStarSpan_zero 3 N hN k)
    (inDivKernelVertexStarSpan_add 3 N hN k)
    (inDivKernelVertexStarSpan_smul 3 N hN k)
    (fun x ↦ sobolevH1CurlOpL x.1) (fun y ↦ sobolevH10VecInclL y.1)
    (@curlDirichlet_rel_zero N hN k)
    (@curlDirichlet_rel_add N hN k)
    (@curlDirichlet_rel_smul N hN k)
    (fun _ _ h ↦ @cg0Vec_eq_of_incl_eq N hN k _ _ h) hspan
    (@curlDirichlet_vertexStar_gen N hN k)
    ⟨u, hu_mem⟩ v hu_eq

/-- **Unconditional $N = 1$ vertex-star base case for $\Sigma_h^k$**: on the single-cube Freudenthal
mesh ($N = 1$), every potential in $\Sigma_h^k$ is supported in `vertexStar 0`. -/
theorem freudenthalCurlPotentialVertexStarSubmodule_one_zero_eq_top (k : ℕ) :
    freudenthalCurlPotentialVertexStarSubmodule 1 le_rfl k 0 = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦
    (mem_freudenthalCurlPotentialVertexStarSubmodule_iff le_rfl).mpr
      ((mem_freudenthalCGVecVertexStarSubmodule_iff le_rfl).mpr fun ⟨_, hx⟩ hnot ↦
        False.elim (hnot (by rw [vertexStar_zero_freudenthalSimplicialComplex_one 3]; exact hx)))

private lemma freudenthalCurlPotentialVertexStarSubmodule_one_eq_top (k : ℕ)
    {ν : EuclideanSpace ℝ (Fin 3)} (hν : ν = 0) :
    freudenthalCurlPotentialVertexStarSubmodule 1 le_rfl k ν = ⊤ := by
  subst hν; exact freudenthalCurlPotentialVertexStarSubmodule_one_zero_eq_top k

/-- **Unconditional $N = 1$ local basis**: `FreudenthalCurlPotentialLocalBasisAt 1 le_rfl k` holds
for every degree $k \ge 0$. -/
theorem freudenthalCurlPotentialLocalBasisAt_one (k : ℕ) :
    FreudenthalCurlPotentialLocalBasisAt 1 le_rfl k := by
  rw [freudenthalCurlPotentialLocalBasisAt_iff, eq_top_iff]
  have h0_mem : (0 : Fin 3 → ℤ) ∈ cubeGridFinset 3 1 := by
    rw [mem_cubeGridFinset_iff]; intro r; exact ⟨le_rfl, by norm_num⟩
  have htop :
      freudenthalCurlPotentialVertexStarSubmodule 1 le_rfl k (freudenthalGridPoint 3 1 0) = ⊤ :=
    freudenthalCurlPotentialVertexStarSubmodule_one_eq_top k (freudenthalGridPoint_zero 3 1)
  calc (⊤ : Submodule ℝ ↥(freudenthalCurlPotentialSubmodule 1 le_rfl k))
      = freudenthalCurlPotentialVertexStarSubmodule 1 le_rfl k (freudenthalGridPoint 3 1 0) :=
          htop.symm
    _ ≤ ⨆ ν ∈ cubeGridFinset 3 1,
          freudenthalCurlPotentialVertexStarSubmodule 1 le_rfl k (freudenthalGridPoint 3 1 ν) :=
          le_biSup (fun ν ↦ freudenthalCurlPotentialVertexStarSubmodule 1 le_rfl k
            (freudenthalGridPoint 3 1 ν)) h0_mem

private lemma mem_freudenthalCG0VecVertexStarSubmodule_one_of_eq_zero {d k : ℕ}
    (v : ↥(freudenthalCG0VecSubmodule d 1 le_rfl k))
    {ν : EuclideanSpace ℝ (Fin d)} (hν : ν = 0) :
    v ∈ freudenthalCG0VecVertexStarSubmodule d 1 le_rfl k ν := by
  subst hν; rw [mem_freudenthalCG0VecVertexStarSubmodule_iff le_rfl]
  exact fun ⟨_, hx⟩ hnot ↦
    False.elim (hnot (by rw [vertexStar_zero_freudenthalSimplicialComplex_one d]; exact hx))

/-- **Unconditional $N = 1$ divergence-kernel vertex-star decomposition** for all $d$ and $k$. -/
theorem freudenthalDivKernelVertexStarDecompAt_one (d k : ℕ) :
    FreudenthalDivKernelVertexStarDecompAt d 1 le_rfl k := by
  rw [freudenthalDivKernelVertexStarDecompAt_iff]
  have h0_mem : (0 : Fin d → ℤ) ∈ cubeGridFinset d 1 := by
    rw [mem_cubeGridFinset_iff]; intro r; exact ⟨le_rfl, by norm_num⟩
  intro v hv
  exact Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem h0_mem
    ⟨hv, mem_freudenthalCG0VecVertexStarSubmodule_one_of_eq_zero v (freudenthalGridPoint_zero d 1)⟩)

private lemma exists_single_ite_decomp {ι M : Type*} [Fintype ι] [AddCommMonoid M]
    (P : ι → M → Prop) (f : M → ℝ) (hf0 : f 0 = 0) (i₀ : ι) (x : M) (h0 : ∀ i, P i 0)
    (hx : P i₀ x) :
    ∃ w : ι → M, (∀ i, P i (w i)) ∧ (∑ i, w i) = x ∧ (∑ i, f (w i)) ≤ 1 * f x := by
  classical
  refine ⟨fun i ↦ if i = i₀ then x else 0, fun i ↦ ?_, by simp, ?_⟩
  · dsimp only; split_ifs with hi
    · exact hi ▸ hx
    · exact h0 i
  · rw [one_mul, Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [hi, hf0])
      (fun h ↦ (h (Finset.mem_univ i₀)).elim)]; simp

private lemma zero_mem_cubeGridFinset_one (d : ℕ) : (0 : Fin d → ℤ) ∈ cubeGridFinset d 1 := by
  rw [mem_cubeGridFinset_iff]; intro r; exact ⟨le_rfl, by norm_num⟩

private lemma grad_norm_sq_zero_cg0Vec (d k : ℕ) :
    ‖sobolevGradL (sobolevH10VecInclL
      ((0 : ↥(freudenthalCG0VecSubmodule d 1 le_rfl k)).1))‖ ^ 2 = 0 := by
  rw [Submodule.coe_zero, map_zero, map_zero, norm_zero, zero_pow two_ne_zero]

private lemma div_zero_and_vs_zero_cg0Vec (d k : ℕ) (ν : ↥(cubeGridFinset d 1)) :
    sobolevDivH10L ((0 : ↥(freudenthalCG0VecSubmodule d 1 le_rfl k)).1) = 0 ∧
      (0 : ↥(freudenthalCG0VecSubmodule d 1 le_rfl k)) ∈
        freudenthalCG0VecVertexStarSubmodule d 1 le_rfl k (freudenthalGridPoint d 1 ν.1) :=
  ⟨by rw [Submodule.coe_zero, map_zero], Submodule.zero_mem _⟩

/-- **Unconditional $N = 1$ stable kernel decomposition witness** with sharp stability constant $1$:
every divergence-free $v \in [CG_{k,0}]^d$ concentrates on the origin vertex star with zero energy
amplification. -/
theorem exists_stable_vertexStar_decomp_one (d k : ℕ)
    (v : ↥(freudenthalCG0VecSubmodule d 1 le_rfl k)) (hv : sobolevDivH10L v.1 = 0) :
    ∃ w : ↥(cubeGridFinset d 1) → ↥(freudenthalCG0VecSubmodule d 1 le_rfl k),
      (∀ ν, sobolevDivH10L (w ν).1 = 0 ∧
        w ν ∈ freudenthalCG0VecVertexStarSubmodule d 1 le_rfl k (freudenthalGridPoint d 1 ν.1)) ∧
      (∑ ν, w ν) = v ∧
      ∑ ν, ‖sobolevGradL (sobolevH10VecInclL (w ν).1)‖ ^ 2 ≤
        1 * ‖sobolevGradL (sobolevH10VecInclL v.1)‖ ^ 2 :=
  exists_single_ite_decomp
    (fun (ν : ↥(cubeGridFinset d 1)) (u : ↥(freudenthalCG0VecSubmodule d 1 le_rfl k)) ↦
      sobolevDivH10L u.1 = 0 ∧
      u ∈ freudenthalCG0VecVertexStarSubmodule d 1 le_rfl k (freudenthalGridPoint d 1 ν.1))
    (fun u ↦ ‖sobolevGradL (sobolevH10VecInclL u.1)‖ ^ 2)
    (grad_norm_sq_zero_cg0Vec d k)
    ⟨0, zero_mem_cubeGridFinset_one d⟩ v
    (div_zero_and_vs_zero_cg0Vec d k)
    ⟨hv, mem_freudenthalCG0VecVertexStarSubmodule_one_of_eq_zero v (freudenthalGridPoint_zero d 1)⟩

end PAFWAndBaseCases

private lemma isBounded_unitCubeOpens3 :
    Bornology.IsBounded (unitCubeOpens 3 : Set (EuclideanSpace ℝ (Fin 3))) :=
  isBounded_unitCubeOpen 3

private lemma value_cubeConstW1p_zero {hfin : volume (unitCubeOpens 3 : Set (Euc 3)) < ⊤} :
    W1p.value (constW1p hfin 0) = 0 := by
  apply Lp.ext
  filter_upwards [value_constW1p_ae hfin 0, Lp.coeFn_zero ℝ 2 _] with x h1 h2
  rw [h1, h2]; rfl

private lemma value_cubeConstW1p_add (a b : ℝ) :
    W1p.value (constW1p (volume_unitCubeOpens_lt_top 3) a) +
      W1p.value (constW1p (volume_unitCubeOpens_lt_top 3) b) =
      W1p.value (constW1p (volume_unitCubeOpens_lt_top 3) (a + b)) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (W1p.value (constW1p (volume_unitCubeOpens_lt_top 3) a))
      (W1p.value (constW1p (volume_unitCubeOpens_lt_top 3) b)),
    value_constW1p_ae (volume_unitCubeOpens_lt_top 3) a,
    value_constW1p_ae (volume_unitCubeOpens_lt_top 3) b,
    value_constW1p_ae (volume_unitCubeOpens_lt_top 3) (a + b)] with x hx ha hb hab
  rw [hx, Pi.add_apply, ha, hb, hab]

private def cubeRotVec : SobolevH1Vec (unitCubeOpens 3) :=
  WithLp.toLp 2 ![-coordW1p isBounded_unitCubeOpens3 1, coordW1p isBounded_unitCubeOpens3 0, 0]

private theorem cubeRotVec_zero :
    cubeRotVec 0 = -coordW1p isBounded_unitCubeOpens3 1 := rfl

private theorem cubeRotVec_one :
    cubeRotVec 1 = coordW1p isBounded_unitCubeOpens3 0 := rfl

private theorem cubeRotVec_two : cubeRotVec 2 = 0 := rfl

private def cubeRotCurl : SobolevH1Vec (unitCubeOpens 3) :=
  constW1pVec (volume_unitCubeOpens_lt_top 3) (EuclideanSpace.single (2 : Fin 3) (2 : ℝ))

private lemma pd_cube3_eq {i j : Fin 3} (hij : i ≠ j) :
    w1pPartialDerivL (Ω := unitCubeOpens 3) i (coordW1p isBounded_unitCubeOpens3 j) = 0 := by
  simp only [w1pPartialDerivL_coordW1p isBounded_unitCubeOpens3 i j, hij, ↓reduceIte]
  exact value_cubeConstW1p_zero

private lemma pd_cube3_self (i : Fin 3) :
    w1pPartialDerivL (Ω := unitCubeOpens 3) i (coordW1p isBounded_unitCubeOpens3 i) =
      W1p.value (constW1p (volume_unitCubeOpens_lt_top 3) 1) := by
  simp only [w1pPartialDerivL_coordW1p isBounded_unitCubeOpens3 i i, ↓reduceIte]

private theorem sobolevCurlL_cubeRotVec_zero :
    sobolevCurlL cubeRotVec 0 = sobolevH1VecValueL cubeRotCurl 0 := by
  have hs0 : (EuclideanSpace.single (2 : Fin 3) (2 : ℝ)) 0 = 0 := by simp
  rw [sobolevCurlL_apply_zero, cubeRotVec_two, cubeRotVec_one,
    (w1pPartialDerivL (Ω := unitCubeOpens 3) 1).map_zero, pd_cube3_eq (by decide), sub_self,
    sobolevH1VecValueL_apply, cubeRotCurl, constW1pVec_apply, hs0, value_cubeConstW1p_zero]

private theorem sobolevCurlL_cubeRotVec_one :
    sobolevCurlL cubeRotVec 1 = sobolevH1VecValueL cubeRotCurl 1 := by
  have hs1 : (EuclideanSpace.single (2 : Fin 3) (2 : ℝ)) 1 = 0 := by simp
  rw [sobolevCurlL_apply_one, cubeRotVec_zero, cubeRotVec_two,
    (w1pPartialDerivL (Ω := unitCubeOpens 3) 2).map_neg, pd_cube3_eq (by decide),
    (w1pPartialDerivL (Ω := unitCubeOpens 3) 0).map_zero, neg_zero, sub_self,
    sobolevH1VecValueL_apply, cubeRotCurl, constW1pVec_apply, hs1, value_cubeConstW1p_zero]

private theorem sobolevCurlL_cubeRotVec_two :
    sobolevCurlL cubeRotVec 2 = sobolevH1VecValueL cubeRotCurl 2 := by
  have hs2 : (EuclideanSpace.single (2 : Fin 3) (2 : ℝ)) 2 = 2 := by simp
  rw [sobolevCurlL_apply_two, cubeRotVec_one, cubeRotVec_zero,
    (w1pPartialDerivL (Ω := unitCubeOpens 3) 1).map_neg, sub_neg_eq_add,
    pd_cube3_self 0, pd_cube3_self 1, value_cubeConstW1p_add 1 1, one_add_one_eq_two,
    sobolevH1VecValueL_apply, cubeRotCurl, constW1pVec_apply, hs2]

private theorem sobolevCurlL_cubeRotVec :
    sobolevCurlL cubeRotVec = sobolevH1VecValueL cubeRotCurl :=
  piLp3_ext sobolevCurlL_cubeRotVec_zero sobolevCurlL_cubeRotVec_one sobolevCurlL_cubeRotVec_two

/-- **Non-vacuity witness on $(0, 1)^3$**: the linear rigid-rotation field $(-x_1, x_0, 0)$ lifts
to an element of $\Sigma_h^k$ on every 3D Freudenthal mesh ($N \ge 1, k \ge 0$) with nonzero
constant curl $(0, 0, 2)$. -/
theorem exists_freudenthalCurlPotential_rotation_witness {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    ∃ u ∈ freudenthalCurlPotentialSubmodule N hN k,
      sobolevH1CurlOpL u = constW1pVec (volume_unitCubeOpens_lt_top 3)
        (EuclideanSpace.single (2 : Fin 3) (2 : ℝ)) ∧
      sobolevH1CurlOpL u ≠ 0 := by
  have hgraph : WithLp.toLp 2 (cubeRotVec, cubeRotCurl) ∈
      sobolevH1CurlSubmodule (unitCubeOpens 3) :=
    (mem_sobolevH1CurlSubmodule_iff _).mpr sobolevCurlL_cubeRotVec
  let u : SobolevH1Curl (unitCubeOpens 3) := ⟨WithLp.toLp 2 (cubeRotVec, cubeRotCurl), hgraph⟩
  have hv_mem : cubeRotVec ∈ freudenthalCGVecSubmodule 3 N hN (k + 1) := by
    rw [mem_freudenthalCGVecSubmodule_iff]
    intro r
    have hcoord (j : Fin 3) : coordW1p (isBounded_unitCubeOpen 3) j ∈
        freudenthalScalarCGSubmodule 3 N hN (k + 1) :=
      mem_freudenthalScalarCGSubmodule_iff.mpr ⟨fun x ↦ x j,
        isFreudenthalCGFun_of_mem_polyFunSubmodule hN
          (Module.mem_polyFunSubmodule_euclidean_iff.mpr
            ⟨MvPolynomial.X j,
              by rw [MvPolynomial.mem_restrictTotalDegree, MvPolynomial.totalDegree_X]
                 exact Nat.le_add_left 1 k,
              fun _ ↦ by simp⟩),
        value_coordW1p_ae (isBounded_unitCubeOpen 3) j⟩
    rcases r with ⟨r, hr⟩
    match r, hr with
    | 0, _ => exact Submodule.neg_mem _ (hcoord 1)
    | 1, _ => exact hcoord 0
    | 2, _ => exact Submodule.zero_mem _
  have hw_mem : cubeRotCurl ∈ freudenthalCGVecSubmodule 3 N hN k := by
    rw [mem_freudenthalCGVecSubmodule_iff]
    intro r
    refine mem_freudenthalScalarCGSubmodule_iff.mpr
      ⟨fun _ ↦ EuclideanSpace.single (2 : Fin 3) (2 : ℝ) r,
        isFreudenthalCGFun_const 3 N hN k (EuclideanSpace.single (2 : Fin 3) (2 : ℝ) r), ?_⟩
    simpa only [cubeRotCurl, constW1pVec_apply, coe_unitCubeOpens] using
      value_constW1p_ae (volume_unitCubeOpens_lt_top 3)
        (EuclideanSpace.single (2 : Fin 3) (2 : ℝ) r)
  refine ⟨u, mem_freudenthalCurlPotentialSubmodule_iff.mpr
      ⟨(sobolevH1CurlValL_mk cubeRotVec cubeRotCurl hgraph).symm ▸ hv_mem,
        (sobolevH1CurlOpL_mk cubeRotVec cubeRotCurl hgraph).symm ▸ hw_mem⟩,
    sobolevH1CurlOpL_mk cubeRotVec cubeRotCurl hgraph, ?_⟩
  rw [sobolevH1CurlOpL_mk]
  exact constW1pVec_ne_zero (volume_unitCubeOpens_lt_top 3) (nonempty_unitCubeOpen 3)
    (by intro h0; have := congrArg (fun z : Euc 3 ↦ z 2) h0; simp at this)

end VertexStarCurlPotential

end FiniteElement

end
